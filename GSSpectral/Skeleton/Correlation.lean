module

public import GSSpectral.Skeleton.Endpoint

/-!
# The correlation estimate `(C_p)` from Lemma 2.1 at the origin, Minkowski, Fefferman–Stein and Littlewood–Paley

The proof of `(C_p)` follows the proof of Grafakos–Slavíková Theorem 2.2. Its steps are the
fields of `CorrData`, named after the blueprint nodes:

* `maxW` — Corollary `C:maxW` (Grafakos–Slavíková Lemma 2.1 at the origin, Lemma `L:GS21`):
  `ρ_j^s ‖W_j‖ ≤ C_q M_q(𝒢_j(x,y)^*)`, where `M_q` is the maximal operator at the origin
  (Definition `D:maxo`);
* `mink` — Hypothesis `H:mink` (Minkowski's inequality over base points, the only step that needs
  translations): `M_q(𝒢_j(x,y)^*) ≤ C₂ τ(|Y_j| M X_j)`;
* `colHolder` — Lemma `L:colHolder`: Cauchy–Schwarz in `j` and Hölder in the trace,
  `∑_j τ(|Y_j| M X_j) ≤ ‖(Y_j)‖_{L^{p'}(ℓ²_c)} ‖(M X_j)‖_{L^p(ℓ²_c)}`;
* `fs` — Hypothesis `H:FS` (Fefferman–Stein): `‖(M X_j)‖_{L^p(ℓ²_c)} ≤ C_FS ‖(X_j)‖_{L^p(ℓ²_c)}`;
* `lpX`, `lpY` — Lemma `L:LPup` (upper Littlewood–Paley bound) on `L^p` and on `L^{p'}`.

This is the form (x) of the blueprint: the maximal function acts on `X_j`. The form (y), with the
maximal function on `Y_j`, is `endpoint_corr_dual`.

On stratified Lie groups (and on `ℝⁿ`) every field is a known theorem; see the companion
blueprint.
-/
@[expose] public section

namespace GSSpectral

/-- Inputs of Proposition `P:Cp` for a fixed exponent `p`. -/
structure CorrData {p : ℝ} (D : EndpointData p) where
  /-- `I j x y = τ(|Y_j| · M X_j)` -/
  I : ℤ → D.EX → D.EY → ℝ
  /-- `SqY y = ‖(Θ̂_j y)_j‖_{L^{p'}(ℓ²_c)}` -/
  SqY : D.EY → ℝ
  /-- `SqMX x = ‖(M Θ̂_j x)_j‖_{L^p(ℓ²_c)}` -/
  SqMX : D.EX → ℝ
  /-- `SqX x = ‖(Θ̂_j x)_j‖_{L^p(ℓ²_c)}` -/
  SqX : D.EX → ℝ
  /-- `Mq j x y = M_q(𝒢_j(x,y)^*)` (Definition `D:maxo`) -/
  Mq : ℤ → D.EX → D.EY → ℝ
  /-- the constant `C_q` of Corollary `C:maxW` -/
  Cq : ℝ
  /-- the constant `C₂` of Hypothesis `H:mink` -/
  C₂ : ℝ
  /-- the Fefferman–Stein constant -/
  CFS : ℝ
  /-- the Littlewood–Paley constant on `L^p` -/
  CLPX : ℝ
  /-- the Littlewood–Paley constant on `L^{p'}` -/
  CLPY : ℝ
  Cq_nonneg : 0 ≤ Cq
  C₂_nonneg : 0 ≤ C₂
  CFS_nonneg : 0 ≤ CFS
  CLPX_nonneg : 0 ≤ CLPX
  CLPY_nonneg : 0 ≤ CLPY
  SqY_nonneg : ∀ y, 0 ≤ SqY y
  SqMX_nonneg : ∀ x, 0 ≤ SqMX x
  /-- Corollary `C:maxW` (Lemma 2.1 at the origin): `ρ_j^s ‖W_j‖ ≤ C_q M_q(𝒢_j(x,y)^*)` -/
  maxW : ∀ j x y, ρ[D] j ^ D.s * D.normW j x y ≤ Cq * Mq j x y
  /-- Hypothesis `H:mink` (Minkowski over base points): `M_q(𝒢_j(x,y)^*) ≤ C₂ τ(|Y_j| M X_j)` -/
  mink : ∀ j x y, Mq j x y ≤ C₂ * I j x y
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

/-- **Proposition `P:Cp`**, form (x): `(C_p)` holds with
`C_corr = C_q C₂ C_FS C_LP(p) C_LP(p')`. -/
theorem Cp_holds : D.Cp (H.Cq * H.C₂ * H.CFS * H.CLPX * H.CLPY) := by
  intro x y
  obtain ⟨hsI, hI⟩ := H.colHolder x y
  -- Corollary `C:maxW` followed by Hypothesis `H:mink`
  have hstep : ∀ j, ρ[D] j ^ D.s * D.normW j x y ≤ H.Cq * H.C₂ * H.I j x y := fun j =>
    calc ρ[D] j ^ D.s * D.normW j x y ≤ H.Cq * H.Mq j x y := H.maxW j x y
      _ ≤ H.Cq * (H.C₂ * H.I j x y) := mul_le_mul_of_nonneg_left (H.mink j x y) H.Cq_nonneg
      _ = H.Cq * H.C₂ * H.I j x y := by ring
  have hC : 0 ≤ H.Cq * H.C₂ := mul_nonneg H.Cq_nonneg H.C₂_nonneg
  have hnn : ∀ j, 0 ≤ ρ[D] j ^ D.s * D.normW j x y := fun j =>
    mul_nonneg (Real.rpow_nonneg (D.ρ_pos j).le _) (D.normW_nonneg j x y)
  have hsR : Summable fun j => H.Cq * H.C₂ * H.I j x y := hsI.mul_left _
  have hsL : Summable fun j => ρ[D] j ^ D.s * D.normW j x y :=
    Summable.of_nonneg_of_le hnn hstep hsR
  refine ⟨hsL, ?_⟩
  have hXn := D.normX_nonneg x
  have hYn := D.normY_nonneg y
  have hMX : H.SqMX x ≤ H.CFS * (H.CLPX * D.normX x) :=
    (H.fs x).trans (mul_le_mul_of_nonneg_left (H.lpX x) H.CFS_nonneg)
  calc ∑' j, ρ[D] j ^ D.s * D.normW j x y
      ≤ ∑' j, H.Cq * H.C₂ * H.I j x y := hsL.tsum_le_tsum hstep hsR
    _ = H.Cq * H.C₂ * ∑' j, H.I j x y := tsum_mul_left
    _ ≤ H.Cq * H.C₂ * (H.SqY y * H.SqMX x) := mul_le_mul_of_nonneg_left hI hC
    _ ≤ H.Cq * H.C₂ * ((H.CLPY * D.normY y) * (H.CFS * (H.CLPX * D.normX x))) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact mul_le_mul (H.lpY y) hMX (H.SqMX_nonneg x) (mul_nonneg H.CLPY_nonneg hYn)
    _ = H.Cq * H.C₂ * H.CFS * H.CLPX * H.CLPY * D.normX x * D.normY y := by ring

/-- **Theorem `T:main`**, form (x) (endpoint estimate from Lemma 2.1 at the origin, Minkowski,
Fefferman–Stein and Littlewood–Paley): Proposition `P:reduce` (`EndpointData.endpoint`) applied
to Proposition `P:Cp` (`Cp_holds`). -/
theorem endpoint_corr (x : D.EX) :
    D.normAx x ≤
      2 ^ (D.s / 2) * D.CHY * (H.Cq * H.C₂ * H.CFS * H.CLPX * H.CLPY) * D.KA * D.normX x :=
  D.endpoint _ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg H.Cq_nonneg H.C₂_nonneg)
    H.CFS_nonneg) H.CLPX_nonneg) H.CLPY_nonneg) H.Cp_holds x

/-- **Theorem `T:main`**, form (y): the maximal function acts on `Y_j`. Here
`I j x y = τ(|X_j| · M Y_j)`, `SqX x = ‖(X_j)‖_{L^p(ℓ²_c)}`, `SqMY y = ‖(M Y_j)‖_{L^{p'}(ℓ²_c)}`
and `SqY y = ‖(Y_j)‖_{L^{p'}(ℓ²_c)}`; `fs` is Hypothesis `H:FS` on the `y` side. The constant is
the same as in form (x). -/
theorem endpoint_corr_dual {D : EndpointData p}
    (Mq I : ℤ → D.EX → D.EY → ℝ) (SqX : D.EX → ℝ) (SqMY SqY : D.EY → ℝ)
    (Cq C₂ CFS CLPX CLPY : ℝ) (hCq : 0 ≤ Cq) (hC₂ : 0 ≤ C₂) (hCFS : 0 ≤ CFS)
    (hCLPX : 0 ≤ CLPX) (hCLPY : 0 ≤ CLPY)
    (hSqX : ∀ x, 0 ≤ SqX x) (hSqMY : ∀ y, 0 ≤ SqMY y)
    (maxW : ∀ j x y, ρ[D] j ^ D.s * D.normW j x y ≤ Cq * Mq j x y)
    (mink : ∀ j x y, Mq j x y ≤ C₂ * I j x y)
    (colHolder : ∀ x y, Summable (fun j => I j x y) ∧ ∑' j, I j x y ≤ SqMY y * SqX x)
    (fs : ∀ y, SqMY y ≤ CFS * SqY y)
    (lpX : ∀ x, SqX x ≤ CLPX * D.normX x)
    (lpY : ∀ y, SqY y ≤ CLPY * D.normY y) (x : D.EX) :
    D.normAx x ≤
      2 ^ (D.s / 2) * D.CHY * (Cq * C₂ * CFS * CLPX * CLPY) * D.KA * D.normX x := by
  let H : CorrData D :=
    { I := I, SqY := SqMY, SqMX := SqX, SqX := SqX, Mq := Mq, Cq := Cq, C₂ := C₂,
      CFS := 1, CLPX := CLPX, CLPY := CFS * CLPY,
      Cq_nonneg := hCq, C₂_nonneg := hC₂, CFS_nonneg := zero_le_one, CLPX_nonneg := hCLPX,
      CLPY_nonneg := mul_nonneg hCFS hCLPY, SqY_nonneg := hSqMY, SqMX_nonneg := hSqX,
      maxW := maxW, mink := mink, colHolder := colHolder,
      fs := fun x => (one_mul (SqX x)).ge, lpX := lpX,
      lpY := fun y => (fs y).trans <| by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (lpY y) hCFS }
  calc D.normAx x ≤ 2 ^ (D.s / 2) * D.CHY * (H.Cq * H.C₂ * H.CFS * H.CLPX * H.CLPY) * D.KA *
        D.normX x := H.endpoint_corr x
    _ = 2 ^ (D.s / 2) * D.CHY * (Cq * C₂ * CFS * CLPX * CLPY) * D.KA * D.normX x := by
        simp only [H]; ring

end CorrData

end GSSpectral
