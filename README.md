# GSSpectral

Lean 4 checks for the note *The Grafakos–Slavíková endpoint estimate via spectral calculus
and Fourier structures* (`blueprint/src/content.tex` = the paper; `blueprint/print/print.pdf`
= its compiled PDF).

The Main Theorem bounds a Fourier multiplier `A` on `L^p(𝓜)`, `1 < p < ∞`, in a semifinite von
Neumann algebra with no group. Everything is derived from approved, cited axioms
(`GSSpectral/External.lean`) plus TauCeti and Mathlib; the paper's hypotheses are `Prop`s, not
axioms. Read `CLAUDE.md` for the strict formalization protocol before contributing.

## Repository layout (map for manual navigation)

```
GSSpectral.lean            entry point: imports the whole library
GSSpectral/
  Defs.lean                core spectral / Fourier data structures          (locked)
  Notation.lean            canonical scoped notations                       (locked)
  External.lean            the ONLY place literature inputs enter as axioms (locked)
  Audit.lean               #print axioms for every main result
  Elementary/              fully proved elementary lemmas (reproducing id, weights, exponents)
  Operator/                LIVE route — the paper's proofs live here
    Setting.lean           concrete operator setting (traces, semigroups, Mikhlin)   (locked)
    LittlewoodPaley.lean   spectral Littlewood–Paley bounds (two-sided, r ≥ 2)
    LpBound / OneScale / OneScaleBound / QuadraticForm / MainBound
    HeatBands.lean         heat-band Littlewood–Paley from martingales
    SignBound.lean         heat-band sign sum bound (kernel route)
    KernelMain.lean        kernel-route Main Theorem (heat bands + ring condition)
  Skeleton/                EARLIER ROUTE: classical-mirror formalization, kept on record
    Endpoint / Correlation / LittlewoodPaley / SchwarzDomination
  Classical/               EARLIER ROUTE: the actual Grafakos–Slavíková proof on ℝⁿ (reference)
    Lemma21.lean (GS Lemma 2.1, proved) / Endpoint.lean (GS Thm 2.2 as deduction)
Tests/
  StatementLock.lean       locks the statement of every \lean{}-tagged theorem   (locked)
  Verify.lean              fingerprints of definitions + axiom-check gate       (locked)
Scratch/                   git-ignored draft area (sorry allowed); see Scratch/README.md
blueprint/                 leanblueprint sources (see below) + build outputs
docs/                      VERIFICATION.md (audit log), PROSE_STYLE.md, references/ (papers)
scripts/                   audit.sh, archive.sh, check_locked_files.py
```

**Which files to read first:** `blueprint/src/content.tex` for the math; `GSSpectral.lean` +
`GSSpectral/Audit.lean` for what Lean checks; `GSSpectral/External.lean` for the axioms;
`Scratch/README.md` for the draft area.

### The two earlier routes (annotated, not moved)

`GSSpectral/Skeleton/` formalizes an *earlier draft of this note* that mirrored the classical
Grafakos–Slavíková proof step by step (a bilinear estimate over all scales, Minkowski over base
points, Fefferman–Stein, Littlewood–Paley by duality). That route provably cannot work for
general noncommutative 𝓜 (`R:Cpfails` in the blueprint), so the paper now bounds square functions
directly at exponents ≥ 2. `GSSpectral/Classical/` holds the actual GS proof on ℝⁿ, kept as a
self-contained classical reference. Both are still compiled and marked "earlier route" in the
blueprint's status table.

## Blueprint

Three LaTeX documents in `blueprint/src/`:

- `content.tex` — the main paper, in the order of the argument;
- `examples.tex` — the companion (ℝⁿ, stratified groups);
- `classical.tex` — the classical GS proof, the reference for the Fourier-route sections.

Every checked result carries `\lean{...}` + `\leanok`; analytic inputs carry no `\leanok`, so each
dependency graph shows exactly what Lean checks. The compiled paper is `blueprint/print/print.pdf`.

### Map of the paper (from the blueprint)

The Main Theorem proof is one chain, with `X_j = Θ_j x`:

```
‖Ax‖_p ≲ ‖(Ψ_jAx)‖_{c∩r} = ‖(Ψ_jAX_j)‖_{c∩r} ≲ [smoothness of A]·‖(X_j)‖_{c∩r} ≲ [smoothness]·‖x‖_p
```

| Section | Role |
|---|---|
| §1 Introduction | The question, Main Theorem, the chain, the maximal operator, the matrix-example obstruction, dictionary with GS. |
| §2 Fourier structure | The stage: two algebras, Fourier transform, abelian subalgebra, length operator and ball projections. |
| §3 Maximal inequalities | Maximal tools needing no translations (maximal operator at the origin, Lemma 2.1 at the origin), and the majorant + Fefferman–Stein substitute from the maximal ergodic theorem. |
| §4 Spectral Littlewood–Paley theory | Decomposition, LP bounds, one-scale estimate, square functions of the pieces, and the L^p bound. |
| §5 The Main Theorem | Derives the abstract properties from conditions on one generator; examples; the newer kernel route. |
| §6 Open problems | Mikhlin calculus and Cauchy–Schwarz for correlations — now only about the Fourier route. |
| Status + appendices | Proof/Lean status, glossary, Lean correspondence, comparison with GS, extra material. |

## Setup (macOS)

```bash
brew install graphviz pkgconf pdf2svg     # once; MacTeX provides xelatex + latexmk
make setup                                 # blueprint/.venv with leanblueprint (uv), prebuilt Mathlib
```

## Daily use

```bash
make lean          # lake build (Audit.lean prints the axiom list)
make pdf           # blueprint/print/print.pdf
make web           # blueprint/web/, blueprint/web-examples/, blueprint/web-classical/
make blueprint     # pdf + web + checkdecls
make serve         # browse the web versions at http://localhost:8000/web/
make audit         # regenerate docs/VERIFICATION.md
make audit + release-check   # before a release (see Makefile)
```

## Docs

- `docs/VERIFICATION.md` — regenerated by `make audit`: axioms, `sorry` scan, kernel replay.
- `docs/PROSE_STYLE.md` — required prose style for every `.tex` file (CLAUDE.md §10).
- `docs/references/` (git-ignored) — third-party paper sources used to write the axioms.

Publishing (GitHub release, Zenodo DOI, arXiv): see the `release-check` target and
`scripts/archive.sh` in the Makefile.
