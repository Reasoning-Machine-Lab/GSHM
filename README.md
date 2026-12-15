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
    CTwo.lean                    P:C2: (C_2) with constant 3·C_vol^{s/n}
    Correlation.lean             P:Cp: (C_p) from C:maxW + H:mink, H:FS, L:LPup; T:main (deductions)
  Audit.lean                     #print axioms for every main result
scripts/                         audit.sh (-> docs/VERIFICATION.md), archive.sh (-> dist/)
blueprint/src/                   content.tex (main), examples.tex (companion)
blueprint/pyproject.toml         Python env for leanblueprint (uv)
docs/                            VERIFICATION.md (audit log), RELEASE.md, CONTRIBUTIONS.md
```

## Blueprint

Two LaTeX documents in `blueprint/src/`:

* `content.tex`: the main proof. A: main theorem `T:main` and roadmap; B: framework and
  Littlewood–Paley identities; C: scale-localized estimates; D: proof of the correlation
  estimate `(C_p)` (and `(C_2)`); E: one-scale bound and summation; F: examples, interpolation,
  noncommutative case. Appendices: Lean status table, comparison with Grafakos–Slavíková.
* `examples.tex`: the companion, covering the cases `M = VN(R^n)` and stratified Lie groups.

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
make web           # blueprint/web/ and blueprint/web-examples/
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
  are explicit fields of the structures `EndpointData`, `C2Data`, `CorrData`, each with a
  docstring pointing to the step of the note it represents. They are not proved here.

## Finding

The earlier version of Definition `D:LP` required only `E_i ∩ E_{i+2} = ∅` (Remark `R:gap`). The reproducing identity
needs `E_i ∩ E_k = ∅` for all `|i − k| ≥ 2` (field `LPData.disj`); with the weaker
condition, `E_0 ∩ E_3 ≠ ∅` is allowed and `Θ_0 ≠ 1` on `E_0` can occur.

## License

Apache-2.0, see `LICENSE`.
