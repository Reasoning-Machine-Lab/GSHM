# Release and publication checklist

The local half is scripted (`make release-check`). The outward steps are manual, because each
one publishes something.

## 0. Before the first release (once)

- [x] LICENSE: Apache-2.0.
- [ ] Fill in the TODOs in `CITATION.cff`, `.zenodo.json`, `docs/CONTRIBUTIONS.md`.
- [ ] Create the GitHub repo and push. Enable the repo in Zenodo → GitHub integration.

## 1. Same-day bundle

| Artifact | Produced by | Where it goes |
|---|---|---|
| Paper + interactive blueprint | `make blueprint` → `blueprint/print/*.pdf`, `blueprint/web*/` | arXiv (PDF/LaTeX); blueprint web via GitHub Pages or as release asset |
| Source archive | `make archive` → `dist/*-src.tar.gz` | GitHub release → Zenodo DOI |
| Compiled oleans | `make archive` → `dist/*-oleans.tar.zst` (project `.lake/build` only; Mathlib is restored by `lake exe cache get` from the pinned rev) | GitHub release → Zenodo |
| Audit log | `make audit` → `docs/VERIFICATION.md` (axioms, sorry scan, `leanchecker` kernel replay); re-run in CI by `.github/workflows/ci.yml` | committed in `docs/` |
| Checksums | `dist/SHA256SUMS` | release asset |

Steps:
1. `make release-check` (green), then commit `docs/VERIFICATION.md`.
2. `git tag v0.1.0 && git push --tags`. `release.yml` rebuilds, re-audits and attaches `dist/*`.
3. Publish the GitHub release. Zenodo archives it and mints a DOI (version DOI + concept DOI).
4. Put the DOI in `CITATION.cff`, the README and the paper; submit to arXiv.

What this gives: a dated, public, citable record whose contents are fixed by the git commit
hash and `SHA256SUMS`. It is a timestamp, not a proof of authorship. The audit shows the
deductions are kernel-checked with standard axioms only; the analytic inputs remain explicit
hypotheses (see the Scope section of `docs/VERIFICATION.md`). Say exactly that wherever you claim verification.

## 2. Credit and review

- **Reservoir**: indexed automatically from public GitHub repos with a lakefile and a license
  (check current criteria at reservoir.lean-lang.org).
- **Mathlib**: candidates are the elementary lemmas (`Elementary/`), if they generalize
  (e.g. the `(1+δt)^s` comparison). The `Skeleton/` structures are project-specific.
- **Venues**: choose by the mathematics. The formalization is a supplement that lets referees
  skip checking the deduction chain. State its scope precisely in the cover letter: checked
  deductions, with the analytic lemmas as hypotheses. A separate formalization write-up fits ITP/CPP.
- **Contributions**: keep `docs/CONTRIBUTIONS.md` and the Zenodo description consistent with it.

## 3. Pitfalls

- **Statement priority**: Hypothesis (C_p) for noncommutative M is stated as open in the
  blueprint, and its Lean statement is `GSSpectral.EndpointData.Cp`. To stake the problem
  formulation, release this repo (DOI) before posting it anywhere AI provers harvest problems.
- **Pinning**: `lean-toolchain` + `lake-manifest.json` (Mathlib `e241a39e…`) are in every
  archive; `docs/VERIFICATION.md` records both. Never `lake update` on a release branch.
