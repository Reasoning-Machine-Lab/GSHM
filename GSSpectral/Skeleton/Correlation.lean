module

public import GSSpectral.Skeleton.Endpoint

/-!
# The correlation estimate `(C_p)` from Lemma 2.1 at the origin, Minkowski, Fefferman–Stein and Littlewood–Paley

The proof of `(C_p)` follows the proof of Grafakos–Slavíková Theorem 2.2. Its steps are the
fields of `CorrData`, named after the blueprint nodes:

* `max_step` — Corollary `C:maxW` composed with Hypothesis `H:mink`:
  `δ_j^s ‖W_j‖ ≤ C_q 𝔐_q(𝒢_j(x,y)^*) ≤ C_q C₂ τ(|Y_j| 𝔐 X_j)`, so `C₁ = C_q C₂`.
  The first inequality is Grafakos–Slavíková Lemma 2.1 at the origin (Lemma `L:GS21`), proved
  in the blueprint for every semifinite `𝓜` from (A5); `𝔐_q` is the maximal operator at the
  origin (Definition `D:maxo`). The second is Minkowski's inequality over base points, the
  only step that needs translations;
* `colHolder` — Lemma `L:colHolder`: Cauchy–Schwarz in `j` and Hölder in the trace,
  `∑_j τ(|Y_j| 𝔐 X_j) ≤ ‖(Y_j)‖_{L^{p'}(ℓ²_c)} ‖(𝔐 X_j)‖_{L^p(ℓ²_c)}`;
* `fs` — Hypothesis `H:FS` (Fefferman–Stein): `‖(𝔐 X_j)‖_{L^p(ℓ²_c)} ≤ C_FS ‖(X_j)‖_{L^p(ℓ²_c)}`;
* `lpX`, `lpY` — Lemma `L:LPup` (upper Littlewood–Paley bound) on `L^p` and on `L^{p'}`.

This is the case `p ≥ 2`. For `p < 2` the blueprint exchanges the roles of `x` and `y`: the
maximal function, and with it Fefferman–Stein, acts on the `y` side. The fields `fs` and `lpX`
are stated on the `x` side, so this case is represented by instantiating the same structure with
`I j x y = τ(|X_j| · 𝔐 Y_j)`, `SqMX = SqX = ‖(X_j)‖_{L^p(ℓ²_c)}`, `CFS = 1`,
`SqY y = ‖(𝔐 Y_j)‖_{L^{p'}(ℓ²_c)}`, and `lpY` the composition of Fefferman–Stein with the
Littlewood–Paley bound on `L^{p'}`, so `CLPY = C_FS · C_LP(p')`. The constant
`C₁ · CFS · CLPX · CLPY` is the same as in the blueprint. No separate Lean statement for
`p < 2` is given.

`max_step` bundles a result proved in the blueprint for every `𝓜` (Corollary `C:maxW`) with a
hypothesis (Hypothesis `H:mink`); Lean does not separate them.

On stratified Lie groups (and on `ℝⁿ`) every field is a known theorem; see the companion
blueprint.
-/

@[expose] public section

namespace GSSpectral

/-- Inputs of Proposition `P:Cp` for a fixed exponent `p`. -/
structure CorrData {p : ℝ} (D : EndpointData p) where
  /-- `I j x y = τ(|Y_j| · 𝔐 X_j)` -/
  I : ℤ → D.EX → D.EY → ℝ
  /-- `SqY y = ‖(Θ̂_j y)_j‖_{L^{p'}(ℓ²_c)}` -/
  SqY : D.EY → ℝ
  /-- `SqMX x = ‖(𝔐 Θ̂_j x)_j‖_{L^p(ℓ²_c)}` -/
  SqMX : D.EX → ℝ
  /-- `SqX x = ‖(Θ̂_j x)_j‖_{L^p(ℓ²_c)}` -/
  SqX : D.EX → ℝ
  /-- `C₁ = C_q C₂`: the constants of Corollary `C:maxW` and Hypothesis `H:mink` -/
  C₁ : ℝ
  /-- the Fefferman–Stein constant -/
  CFS : ℝ
  /-- the Littlewood–Paley constant on `L^p` -/
  CLPX : ℝ
  /-- the Littlewood–Paley constant on `L^{p'}` -/
  CLPY : ℝ
  C₁_nonneg : 0 ≤ C₁
  CFS_nonneg : 0 ≤ CFS
  CLPX_nonneg : 0 ≤ CLPX
  CLPY_nonneg : 0 ≤ CLPY
  SqY_nonneg : ∀ y, 0 ≤ SqY y
  SqMX_nonneg : ∀ x, 0 ≤ SqMX x
  /-- Corollary `C:maxW` (Lemma 2.1 at the origin) composed with Hypothesis `H:mink` (Minkowski):
  `δ_j^s ‖W_j‖ ≤ C_q 𝔐_q(𝒢_j(x,y)^*) ≤ C₁ τ(|Y_j| 𝔐 X_j)` -/
  max_step : ∀ j x y, D.δ j ^ D.s * D.normW j x y ≤ C₁ * I j x y
  /-- Lemma `L:colHolder`: Cauchy–Schwarz in `j` and Hölder for column square functions -/
  colHolder : ∀ x y, Summable (fun j => I j x y) ∧ ∑' j, I j x y ≤ SqY y * SqMX x
  /-- Hypothesis `H:FS` (Fefferman–Stein) -/
  fs : ∀ x, SqMX x ≤ CFS * SqX x
  /-- Lemma `L:LPup` on `L^p` -/
  lpX : ∀ x, SqX x ≤ CLPX * D.normX x
  /-- Lemma `L:LPup` on `L^{p'}` -/
  lpY : ∀ y, SqY y ≤ CLPY * D.normY y

namespace CorrData

variable {p : ℝ} {D : EndpointData p} (H : CorrData D)

/-- **Proposition `P:Cp`**: `(C_p)` holds with `C_corr = C₁ C_FS C_LP(p) C_LP(p')`. -/
theorem Cp_holds : D.Cp (H.C₁ * H.CFS * H.CLPX * H.CLPY) := by
  intro x y
  obtain ⟨hsI, hI⟩ := H.colHolder x y
  have hnn : ∀ j, 0 ≤ D.δ j ^ D.s * D.normW j x y := fun j =>
    mul_nonneg (Real.rpow_nonneg (D.δ_pos j).le _) (D.normW_nonneg j x y)
  have hsR : Summable fun j => H.C₁ * H.I j x y := hsI.mul_left _
  have hsL : Summable fun j => D.δ j ^ D.s * D.normW j x y :=
    Summable.of_nonneg_of_le hnn (H.max_step · x y) hsR
  refine ⟨hsL, ?_⟩
  have hXn := D.normX_nonneg x
  have hYn := D.normY_nonneg y
  have hMX : H.SqMX x ≤ H.CFS * (H.CLPX * D.normX x) :=
    (H.fs x).trans (mul_le_mul_of_nonneg_left (H.lpX x) H.CFS_nonneg)
  calc ∑' j, D.δ j ^ D.s * D.normW j x y
      ≤ ∑' j, H.C₁ * H.I j x y := hsL.tsum_le_tsum (H.max_step · x y) hsR
    _ = H.C₁ * ∑' j, H.I j x y := tsum_mul_left
    _ ≤ H.C₁ * (H.SqY y * H.SqMX x) := mul_le_mul_of_nonneg_left hI H.C₁_nonneg
    _ ≤ H.C₁ * ((H.CLPY * D.normY y) * (H.CFS * (H.CLPX * D.normX x))) := by
        apply mul_le_mul_of_nonneg_left _ H.C₁_nonneg
        exact mul_le_mul (H.lpY y) hMX (H.SqMX_nonneg x) (mul_nonneg H.CLPY_nonneg hYn)
    _ = H.C₁ * H.CFS * H.CLPX * H.CLPY * D.normX x * D.normY y := by ring

/-- **Theorem `T:main`** (endpoint estimate from Lemma 2.1 at the origin, Minkowski,
Fefferman–Stein and Littlewood–Paley): Proposition `P:reduce` (`EndpointData.endpoint`) applied
to Proposition `P:Cp` (`Cp_holds`). -/
theorem endpoint_corr (x : D.EX) :
    D.normAx x ≤
      2 ^ (D.s / 2) * D.CHY * (H.C₁ * H.CFS * H.CLPX * H.CLPY) * D.KA * D.normX x :=
  D.endpoint _ (mul_nonneg (mul_nonneg (mul_nonneg H.C₁_nonneg H.CFS_nonneg)
    H.CLPX_nonneg) H.CLPY_nonneg) H.Cp_holds x

end CorrData

end GSSpectral
