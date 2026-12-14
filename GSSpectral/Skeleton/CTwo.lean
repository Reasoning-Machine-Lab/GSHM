module

public import GSSpectral.Skeleton.Endpoint
public import Mathlib.Analysis.MeanInequalities

/-!
# Proposition 5.1: Hypothesis `(C_2)` for every Fourier structure

Inputs (fields of `C2Data`), each a step in the proof of Proposition 5.1:
* `weight` — `δ_j^s ‖W_j‖ ≤ C_w ‖𝒢_j‖_𝓜`, from the weak-norm bound of the weight
  `(1 + δ_j 𝒟̂)^{-s}` (volume growth (A5)) and `μ(t; ab) ≤ μ(t; a) ‖b‖`; here `C_w = C_vol^{s/n}`;
* `G_le` — `‖𝒢_j‖_𝓜 ≤ ‖X_j‖₂ ‖Y_j‖₂` (`X_j = Θ̂_j x`, `Y_j = Θ̂_j y`), from Definition 1.1(i), Cauchy–Schwarz and Plancherel;
* `orthX`, `orthY` — `∑_j ‖Θ̂_j x‖₂² ≤ 3 ‖x‖₂²` on each side. Pointwise on the spectrum this is
  `GSSpectral.LPData.sum_theta_sq_le` (proved in `Elementary/Reproducing.lean`); the passage
  to norms is Plancherel and integration over the spectrum, kept here as a hypothesis.

Checked here: the Cauchy–Schwarz step in `j` and the constant `3 C_w`.
-/

@[expose] public section

namespace GSSpectral

/-- Inputs of Proposition 5.1. -/
structure C2Data (D : EndpointData 2) where
  /-- `n2X j x = ‖Θ̂_j x‖_{L²(𝓜)}` -/
  n2X : ℤ → D.EX → ℝ
  /-- `n2Y j y = ‖Θ̂_j y‖_{L²(𝓜)}` -/
  n2Y : ℤ → D.EY → ℝ
  /-- `normG j x y = ‖𝒢_j(x,y)‖_𝓜` -/
  normG : ℤ → D.EX → D.EY → ℝ
  /-- `C_w = C_vol^{s/n}` -/
  Cw : ℝ
  n2X_nonneg : ∀ j x, 0 ≤ n2X j x
  n2Y_nonneg : ∀ j y, 0 ≤ n2Y j y
  Cw_nonneg : 0 ≤ Cw
  weight : ∀ j x y, D.δ j ^ D.s * D.normW j x y ≤ Cw * normG j x y
  G_le : ∀ j x y, normG j x y ≤ n2X j x * n2Y j y
  orthX : ∀ x, Summable (fun j => n2X j x ^ 2) ∧ ∑' j, n2X j x ^ 2 ≤ 3 * D.normX x ^ 2
  orthY : ∀ y, Summable (fun j => n2Y j y ^ 2) ∧ ∑' j, n2Y j y ^ 2 ≤ 3 * D.normY y ^ 2

namespace C2Data

variable {D : EndpointData 2} (H : C2Data D)

/-- `(a²)^{1/2} = a` for `a ≥ 0`. -/
private lemma sq_rpow_half {a : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ ((1 : ℝ) / 2) = a := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ha]

/-- **Proposition 5.1**: `(C_2)` holds with `C_corr = 3 C_w`. -/
theorem C2 : D.Cp (3 * H.Cw) := by
  intro x y
  obtain ⟨sx, bx⟩ := H.orthX x
  obtain ⟨sy, by'⟩ := H.orthY y
  have sx' : Summable fun j => H.n2X j x ^ (2 : ℝ) := by simpa [Real.rpow_two] using sx
  have sy' : Summable fun j => H.n2Y j y ^ (2 : ℝ) := by simpa [Real.rpow_two] using sy
  obtain ⟨sxy, hxy⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun j => H.n2X_nonneg j x) (fun j => H.n2Y_nonneg j y) sx' sy'
  simp only [Real.rpow_two] at hxy
  -- termwise bound
  have hterm : ∀ j, D.δ j ^ D.s * D.normW j x y ≤ H.Cw * (H.n2X j x * H.n2Y j y) := fun j =>
    (H.weight j x y).trans (mul_le_mul_of_nonneg_left (H.G_le j x y) H.Cw_nonneg)
  have hnn : ∀ j, 0 ≤ D.δ j ^ D.s * D.normW j x y := fun j =>
    mul_nonneg (Real.rpow_nonneg (D.δ_pos j).le _) (D.normW_nonneg j x y)
  have hsR : Summable fun j => H.Cw * (H.n2X j x * H.n2Y j y) := sxy.mul_left _
  have hsL : Summable fun j => D.δ j ^ D.s * D.normW j x y :=
    Summable.of_nonneg_of_le hnn hterm hsR
  refine ⟨hsL, ?_⟩
  have hX := D.normX_nonneg x
  have hY := D.normY_nonneg y
  have hrx : (∑' j, H.n2X j x ^ 2) ^ ((1 : ℝ) / 2) ≤ (3 * D.normX x ^ 2) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow (tsum_nonneg fun j => sq_nonneg _) bx (by norm_num)
  have hry : (∑' j, H.n2Y j y ^ 2) ^ ((1 : ℝ) / 2) ≤ (3 * D.normY y ^ 2) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow (tsum_nonneg fun j => sq_nonneg _) by' (by norm_num)
  have hprod : (3 * D.normX x ^ 2) ^ ((1 : ℝ) / 2) * (3 * D.normY y ^ 2) ^ ((1 : ℝ) / 2)
      = 3 * D.normX x * D.normY y := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have : 3 * D.normX x ^ 2 * (3 * D.normY y ^ 2) = (3 * D.normX x * D.normY y) ^ 2 := by
      ring
    rw [this, sq_rpow_half (by positivity)]
  calc ∑' j, D.δ j ^ D.s * D.normW j x y
      ≤ ∑' j, H.Cw * (H.n2X j x * H.n2Y j y) := hsL.tsum_le_tsum hterm hsR
    _ = H.Cw * ∑' j, H.n2X j x * H.n2Y j y := tsum_mul_left
    _ ≤ H.Cw * ((∑' j, H.n2X j x ^ 2) ^ ((1 : ℝ) / 2) * (∑' j, H.n2Y j y ^ 2) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hxy H.Cw_nonneg
    _ ≤ H.Cw * ((3 * D.normX x ^ 2) ^ ((1 : ℝ) / 2) * (3 * D.normY y ^ 2) ^ ((1 : ℝ) / 2)) := by
        apply mul_le_mul_of_nonneg_left _ H.Cw_nonneg
        exact mul_le_mul hrx hry (Real.rpow_nonneg (tsum_nonneg fun j => sq_nonneg _) _)
          (Real.rpow_nonneg (by positivity) _)
    _ = 3 * H.Cw * D.normX x * D.normY y := by rw [hprod]; ring

end C2Data

end GSSpectral
