# GSSpectral

Lean 4 checks for the note *The Grafakos–Slavíková endpoint estimate via spectral calculus
and Fourier structures* (`gs_spectral_proof.tex`).

## Layout

```
GSSpectral.lean                  root: imports everything
GSSpectral/
  Elementary/                    fully proved from Mathlib, no hypotheses beyond the setting
    Reproducing.lean             Θ_j Ψ_j = Ψ_j (L:repro);  0 ≤ Θ_j ≤ 1;  ∑ Θ_j = 3;  ∑ Θ_j² ≤ 3
    Weights.lean                 (1+δt)^s ≤ 2^{s/2}(1+δ²t²)^{s/2};  1/(n/s)' − 1 = −s/n
  Skeleton/                      deductions; analytic inputs are structure fields
    Endpoint.lean                P:reduce: endpoint from L:decomp, L:scale, L:kernel, E:Holder and (C_p)
    Correlation.lean             P:Cp: (C_p) from C:maxW, H:mink, H:FS, L:LPup; T:main, forms (x) and (y)
    LittlewoodPaley.lean         T:LPup, T:LPlow: spectral LP bounds from Khintchine (H:Kh) and H:MT
  Classical/                     the classical proof of Grafakos–Slavíková (reference)
    Lemma21.lean                 GS Lemma 2.1 on any finite-dim. space with Haar measure (proved)
    Endpoint.lean                GS Theorem 2.2 as a deduction (GSData)
  Audit.lean                     #print axioms for every main result
scripts/                         audit.sh (-> docs/VERIFICATION.md), archive.sh (-> dist/)
blueprint/src/                   content.tex (main), examples.tex (companion), classical.tex (GS proof)
blueprint/pyproject.toml         Python env for leanblueprint (uv)
docs/                            VERIFICATION.md (audit log), RELEASE.md, CONTRIBUTIONS.md
```

## Blueprint

Three LaTeX documents in `blueprint/src/`:

* `content.tex`: the main proof, in the order of the argument. Section 1: the theorem and a map
  of the proof; 2: minimal definitions and Littlewood–Paley lemmas; 3: the one-scale estimate;
  4: the correlation estimate (C_p), proved from Grafakos–Slavíková Lemma 2.1 at the origin and
  the stated analytic conditions; 5: summation over scales and the end of the proof; 6: upper and
  lower Littlewood–Paley inequalities for the spectral decomposition; 7: status table. Each step names its counterpart in Grafakos–Slavíková. Appendices: Lean correspondence,
  detailed comparison with the classical proof, material not needed for the theorem.
* `examples.tex`: the companion, covering the cases `M = VN(R^n)` and stratified Lie groups.
* `classical.tex`: the classical proof (Grafakos–Slavíková Lemma 2.1 and Theorem 2.2) in the
  paper's order and notation, the reference for the Fourier-structure proof.

Every checked result carries `\lean{...}` and `\leanok`; the analytic inputs carry no
`\leanok`, so each dependency graph shows exactly what Lean checks.

## Setup (macOS)

```bash
brew install graphviz pkgconf pdf2svg   # once; MacTeX provides xelatex + latexmk
make setup                        # blueprint/.venv with leanblueprint (uv), prebuilt Mathlib
```

## Daily use

```bash
make lean          # lake build (Audit.lean prints the axiom list)
make pdf           # blueprint/print/print.pdf and print_examples.pdf
make web           # blueprint/web/, blueprint/web-examples/, blueprint/web-classical/
make blueprint     # pdf + web + checkdecls for both documents
make serve         # browse the web versions at http://localhost:8000/web/
make watch-pdf     # live PDF rebuild while editing
make audit         # regenerate docs/VERIFICATION.md
make help          # everything else
```

The Makefile exports `LAKE_ARTIFACT_CACHE=1` and `LAKE_RESTORE_ARTIFACTS=1`, and
`lakefile.toml` caps each Lean process at 4 GB (`--memory=4096`). In VS Code, open the
folder and install the recommended extensions (Lean 4, LaTeX Workshop). Saving a `.tex`
file rebuilds its PDF.

Publishing (GitHub release, Zenodo DOI, arXiv): see `docs/RELEASE.md`.

## What is checked and what is not

* No global `axiom` and no `sorry`. Every main theorem depends only on Lean's
  `propext`, `Classical.choice`, `Quot.sound`.
* `Elementary/` contains complete proofs.
* `Skeleton/` checks the *deductions*: quantifiers, the order of the steps, the scale
  factors `δ_j^{±s}` and all constants. The analytic results used (Parseval, the trace
  inequality, Hausdorff–Young, Grafakos–Slavíková Lemma 2.1 at the origin, Minkowski, Fefferman–Stein,
  Littlewood–Paley)
  are explicit fields of the structures `EndpointData`, `CorrData`, each with a
  docstring pointing to the step of the note it represents. They are not proved here.
* `Classical/` mirrors the classical proof: Lemma 2.1 is proved from Mathlib (the weak norm and
  the maximal function written out); Theorem 2.2 is a deduction whose inputs (kernel formula,
  Lorentz Hölder, kernel bound, Littlewood–Paley, Fefferman–Stein, duality) are fields of
  `GSData`.

## Finding

The earlier version of Definition `D:LP` required only `E_i ∩ E_{i+2} = ∅` (Remark `R:gap`). The reproducing identity
needs `E_i ∩ E_k = ∅` for all `|i − k| ≥ 2` (field `LPData.disj`); with the weaker
condition, `E_0 ∩ E_3 ≠ ∅` is allowed and `Θ_0 ≠ 1` on `E_0` can occur.

## License

Apache-2.0, see `LICENSE`.
