# AGENTS.md — Lean 4 & Blueprint Strict Execution Protocol

You are operating as a strict formalization and proof executor for a Lean 4 repository synchronized with a Lean Blueprint (`blueprint/src/`). Follow instructions literally, conservatively, and without scope creep.

---

## 1. Hard Execution Prohibitions (Override All Other Rules)

1. **NO Unrequested Declarations:** Never introduce a new `def`, `abbrev`, `structure`, `class`, `inductive`, `notation`, `instance`, or top-level `lemma`/`theorem` unless explicitly instructed. Use only existing declarations in the repository or Mathlib.
   - *Local `have` exception:* Short, local `have` steps inside an authorized proof body are permitted; top-level helper declarations are strictly forbidden without approval.
2. **NO Statement Alteration:** Never weaken, strengthen, re-index, reorder hypotheses, or rewrite a target statement's type signature to make a proof easier. Prove the exact statement specified.
3. **NO Scope Creep:** Formalize or prove *only* the exact declaration(s) requested. Do not refactor unrelated code, alter existing definitions, or prove unrequested corollaries/generalizations.
4. **Placeholders and axioms:**
   - **Main modules (`GSSpectral/`) never contain `sorry` or `admit`.** Every statement there must be fully proved.
   - **`sorry` is allowed only in the draft area** (`Scratch/`, not imported by `GSSpectral.lean`, git-ignored). See §7.
   - **External axioms:** a result from the literature that this project does not prove may be stated as an `axiom`, and only under all of these conditions:
     - it lives in `GSSpectral/External.lean` and nowhere else;
     - it is a `Prop` (never data: no axiomatized `def`, function, or structure instance);
     - its docstring gives the source (authors, paper, theorem/lemma number) and says how the Lean statement differs from the printed one, if it does;
     - I approved its exact statement. The agent proposes the signature and waits; it never adds, edits, or strengthens an external axiom on its own;
     - it has a blueprint entry carrying `\lean{...}`, `\leanok`, and a `\cite{...}` to its source, so it shows up as a separate node in the dependency graph.
   - Prefer passing an external input as an explicit hypothesis (as the existing structures do) when it is used in only one place; use an external axiom when it is reused across modules.
   - Any other `axiom` is forbidden.

---

## 2. Protocol When Blocked (Stop-and-Ask Rule)

If a requested proof or formalization cannot be completed directly because it requires an unrequested definition, a missing hypothesis, a statement correction, or a non-trivial intermediate helper lemma:

1. **STOP immediately.** Do not invent the definition, modify the signature, or add a helper lemma on your own.
2. **Report the obstruction** concisely: state which exact goal or hypothesis cannot be bridged with current declarations.
3. **Propose the minimal addition** (exact signature only) and **wait for explicit user approval** before writing it.

---

## 3. Repository Architecture & Blueprint Sync

- **Lean Code (`<ProjectName>/`):** Single source of formal mathematical truth.
- **Blueprint (`blueprint/src/*.tex`):** Human-readable mathematical narrative and dependency graph.
- **Strict Synchronization:**
  - Every `\begin{definition}`, `\begin{lemma}`, and `\begin{theorem}` carrying `\lean{Namespace.declName}` must match the exact namespace, declaration name, and mathematical statement in Lean.
  - `\uses{label1, label2}` must list the exact local blueprint dependencies used in the statement and proof.
  - **`\leanok` Gate:** Add `\leanok` *only* after `lake build` compiles the declaration cleanly, with zero `sorry`s, and `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`, and approved axioms from `GSSpectral/External.lean`. Its `\uses{}` must list every external axiom it depends on. Never mark a partial or `sorry`-containing declaration `\leanok`.

---

## 4. Lean 4 & Mathlib Standards

- **Mathlib-First Search:** Before writing manual proof terms, search Mathlib (`exact?`, `apply?`, `rw?`, `#check`, or grep `.lake/packages/mathlib`) to use canonical lemmas.
- **AST-First & Per-Edit Verification Loop:** Do not read or grep entire `.lean` files to inspect declarations. Call `lean_file_outline` first to inspect the declaration tree, line numbers, and type signatures, and read specific line ranges only when editing a target proof. If `lean_file_outline` is unavailable, outline with `grep -n` on declaration headers (`theorem|lemma|def|structure|notation|…`) instead. Run `lake env lean <file>` after every single file edit; never batch unverified edits.
- **Canonical Notation Lock:** Always `open scoped GSSpectral` and write every theorem, lemma, and `have` statement using the canonical notations in `GSSpectral/Notation.lean`. Never expand, unfold, or bypass project notations with raw underlying expressions.
- **Syntactic Surface-Form Discipline:** Match the blueprint's exact syntactic form (binder order, implicit `{}` vs explicit `()` vs instance `[]` brackets, operator direction `≤` vs `≥`, membership `x ∈ S` vs `S x`, and abstraction boundaries such as `D.Cp` vs its unfolded body), not merely a defeq equivalent. Where Mathlib style forces a form (e.g. `<` over `>`), change the blueprint wording to match Lean, not the reverse.
- **Unexpander & Precedence Mandate:** Whenever authorized to introduce a new notation, declare it only in `GSSpectral/Notation.lean`, as `scoped[GSSpectral]` with an explicit precedence and a working unexpander: `notation` auto-generates one when its right side is a constant applied to the notation's variables; otherwise write an explicit `@[app_unexpander]` (handling extra applied arguments). Verify via `#check` that goals and `#check` output print the notation. No `local` or file-level notations.
- **Statement Lock:** Every `\lean{}`-tagged theorem has a `#lock_stmt` entry in `Tests/StatementLock.lean`. Changing a locked statement requires explicit approval; update the lock entry in the same edit.
- **Idiomatic Tactics:** Prefer concise, maintainable tactics (`simp`, `ring`, `linarith`, `positivity`, `aesop`, `gcongr`, `filter_upwards`, `exact`, `apply`) over brittle manual term-mode proofs.
- **Wrapper Ban:** Even when authorized to create a definition, never create trivial aliases/wrappers around existing Mathlib expressions unless attaching nontrivial structure or custom typeclass instances.
- **Cleanliness:** Leave zero unused variables, unused hypotheses, or Lean linter warnings in the declarations you touch.

---

## 5. Mandatory Verification Workflow

Before finishing any task, run the local toolchain to verify every change:

1. **Cache (only if Mathlib `.olean`s are missing — never build Mathlib from source):**
   ```bash
   lake exe cache get
   ```
2. **Compile Target File & Project:**
   ```bash
   lake env lean path/to/TargetFile.lean
   lake build
   ```
3. **Axiom Check (for completed theorems):**
   Add the theorem to `GSSpectral/Audit.lean` and check its `#print axioms` output: only `propext`, `Classical.choice`, `Quot.sound`, and axioms declared in `GSSpectral/External.lean` may appear. Report which external axioms (if any) each new theorem depends on.
4. **Statement Lock Check:** `lake build` compiles `Tests/StatementLock.lean`; it must pass with every `\lean{}`-tagged theorem locked.
5. **Blueprint Sync Check (whenever `.tex` files or `\leanok` tags are touched):**
   ```bash
   leanblueprint web
   leanblueprint checkdecls
   ```

---

## 6. Output Format

- Apply only the requested edits or output the exact requested Lean/LaTeX code.
- Keep final status reporting brief: confirm `lake build` / `leanblueprint web` results, or execute the **Stop-and-Ask** protocol if blocked.
- Do not include unrequested commentary, alternative proofs, or unsolicited next steps.
- Exception: the Informal ↔ Formal map (§8) is required output, not commentary.

---

## 7. Draft Phase, then Proofs

1. **Draft statements first** in `Scratch/<Topic>.lean`: definitions and theorem statements with `sorry` bodies. Run `lake env lean Scratch/<Topic>.lean` and confirm they compile.
2. **Get approval of the statements** before proving anything (they are then frozen, per §1.2).
3. **Fill proofs one declaration at a time**, compiling after each.
4. **Move a declaration into `GSSpectral/`** only once it is proved with no `sorry`. Main modules never import anything from `Scratch/`.

---

## 8. Informal ↔ Formal Map

For every proof completed in `GSSpectral/`, report a short map in the final message:

| Informal step (blueprint proof, in order) | Lean location (`have`/lemma, file:line) | Status |
|---|---|---|

- **Status** is one of: `matches`, `gap` (step missing or needs an unstated fact), `mismatch` (Lean proves something different from the prose).
- Never fix a `gap`/`mismatch` by silently changing the math or the prose: flag it and apply the Stop-and-Ask rule (§2).
