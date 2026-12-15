# AGENTS.md — Lean 4 & Blueprint Strict Execution Protocol

You are operating as a strict formalization and proof executor for a Lean 4 repository synchronized with a Lean Blueprint (`blueprint/src/`). Follow instructions literally, conservatively, and without scope creep.

---

## 1. Hard Execution Prohibitions (Override All Other Rules)

1. **NO Unrequested Declarations:** Never introduce a new `def`, `abbrev`, `structure`, `class`, `inductive`, `notation`, `instance`, or top-level `lemma`/`theorem` unless explicitly instructed. Use only existing declarations in the repository or Mathlib.
   - *Local `have` exception:* Short, local `have` steps inside an authorized proof body are permitted; top-level helper declarations are strictly forbidden without approval.
2. **NO Statement Alteration:** Never weaken, strengthen, re-index, reorder hypotheses, or rewrite a target statement's type signature to make a proof easier. Prove the exact statement specified.
3. **NO Scope Creep:** Formalize or prove *only* the exact declaration(s) requested. Do not refactor unrelated code, alter existing definitions, or prove unrequested corollaries/generalizations.
4. **NO Silent Placeholders:** Never insert `sorry`, `admit`, or custom `axiom` declarations to bypass a proof step unless I explicitly ask you to stub out statements first.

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
  - **`\leanok` Gate:** Add `\leanok` *only* after `lake build` compiles the declaration cleanly with zero `sorry`s and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Never mark a partial or `sorry`-containing declaration `\leanok`.

---

## 4. Lean 4 & Mathlib Standards

- **Mathlib-First Search:** Before writing manual proof terms, search Mathlib (`exact?`, `apply?`, `rw?`, `#check`, or grep `.lake/packages/mathlib`) to use canonical lemmas.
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
   Verify via `#print axioms <Namespace.declName>` (without leaving `#print` in committed code) that only `propext`, `Classical.choice`, and `Quot.sound` appear.
4. **Blueprint Sync Check (whenever `.tex` files or `\leanok` tags are touched):**
   ```bash
   leanblueprint web
   leanblueprint checkdecls
   ```

---

## 6. Output Format

- Apply only the requested edits or output the exact requested Lean/LaTeX code.
- Keep final status reporting brief: confirm `lake build` / `leanblueprint web` results, or execute the **Stop-and-Ask** protocol if blocked.
- Do not include unrequested commentary, alternative proofs, or unsolicited next steps.
