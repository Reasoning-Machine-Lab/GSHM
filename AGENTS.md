AGENTS.md — Lean 4 & Blueprint Formalization Protocol


1. Project Architecture & Source of Truth

This repository formalizes mathematical results in Lean 4 synchronized with a Lean Blueprint (blueprint/src/).
• Lean Code (<ProjectName>/): The single source of formal mathematical truth.
• Blueprint (blueprint/src/*.tex): The human-readable dependency graph and mathematical narrative.
• Synchronization Rule: Every \begin{definition}, \begin{lemma}, and \begin{theorem} in the blueprint that carries a \lean{...} tag must match the exact namespace, declaration name, and mathematical statement in Lean. Never mark a declaration \leanok unless it compiles cleanly with zero sorrys and zero custom axioms.

2. Build & Verification Commands

Before concluding any task or modifying blueprint status tags, execute the local toolchain to verify state:
• Fetch Mathlib Cache (never build Mathlib from source): lake exe cache get
• Build Lean Project: lake build
• Verify Specific File: lake env lean path/to/File.lean
• Build Blueprint (Web & Dependency Graph): leanblueprint web
• Check Blueprint-Lean Sync: leanblueprint checkdecls (if configured) or verify all \lean{...} identifiers resolve to compiled declarations.

3. Definition & Notation Discipline (Anti-Bloat Rules)

Prevent API surface bloat and unnecessary @[simp] boilerplate by obeying strict abstraction limits:
1. The Rule of Three: Do not introduce a new def, abbrev, structure, or custom notation unless it is referenced at least 3 distinct times across lemmas/theorems or represents a canonical mathematical object in the blueprint. Inline one-off expressions directly into theorem statements.
2. No Wrapper Definitions: Never create an auxiliary def merely to rename an existing Mathlib expression (e.g., do not wrap Finset.sum or Metric.ball unless attaching nontrivial structure or custom instances).
3. Mathlib-First Search: Before defining any concept or proving a helper lemma, search Mathlib (#check, exact?, apply?, or local Mathlib grep) to verify it does not already exist under canonical naming.
4. Blueprint Alignment: Do not invent helper defs in Lean that are absent from the blueprint unless they are marked private implementation details strictly local to a single proof.

4. Mathematical & Formalization Rigor

• Zero Hand-Waving: Never bridge gaps with unverified axioms, admit, or sorry in completed tasks. If a proof cannot be closed, leave a single localized sorry at the exact mathematical obstruction, document the missing subgoal in a comment, and do not add \leanok to the blueprint.
• Axiom Hygiene: Only standard Lean axioms (propext, Classical.choice, Quot.sound) are permitted. Verify non-trivial theorems with #print axioms <theorem_name> during review.
• Quantifier & Typeclass Precision: Prefer variable declarations for shared ambient spaces and typeclasses ([MeasurableSpace α], [NormedAddCommGroup E]) rather than repeating binders on every lemma. Keep hypotheses minimal—if a typeclass or hypothesis is unused by the Lean linter, remove it.
• Blueprint LaTeX Macros: Use standard leanblueprint macros accurately:
	• \lean{Namespace.declName}: Links the LaTeX node to the Lean declaration.
	• \uses{label1, label2}: Declares explicit mathematical dependencies so the dependency graph reflects true logical flow.
	• \leanok: Add only after lake build succeeds on the declaration without sorry.
	• \proves{...} / \mathlibok: Use according to project conventions.

5. Step-by-Step Agent Workflow

1. Inspect & Map: Read the target section of blueprint/src/ and the corresponding .lean file. Check existing \uses{...} dependencies to ensure upstream definitions are already formalized.
2. Formalize Statements First: Translate definitions and theorem statements into Lean 4 using sorry for proof bodies. Run lake build and leanblueprint web to verify type-checking and blueprint node linkage before writing proofs.
3. Prove Incrementally: Fill in proofs bottom-up (leaves of the dependency graph first). Prefer concise, idiomatic Mathlib tactics (simp, ring, linarith, positivity, aesop, gcongr, filter_upwards) over brittle manual term-mode gymnastics.
4. Prune & Lint: Inline any helper definition used fewer than 3 times, remove unused variables/imports, and verify zero linter warnings.
5. Final Gate: Run lake build and leanblueprint web one final time. Report any remaining sorrys or blueprint mismatches explicitly.