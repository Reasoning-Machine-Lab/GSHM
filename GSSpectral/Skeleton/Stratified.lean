module

public import GSSpectral.Skeleton.Endpoint

/-!
# Proposition 5.5: Hypothesis `(C_p)` on stratified Lie groups

The proof of Proposition 5.5 is a chain of four estimates. They are the fields of
`StratData`:

* `step_lemma` — rescaling by the group dilation, Minkowski's inequality in
  `L^{Q/s,∞}` and Lemma 5.4 (Grafakos–Slavíková Lemma 2.1 on `G`):
  `δ_j^s ‖W_j‖ ≤ C₁ I_j`, where `I_j = ∫ |g_j| M_{L^q} f_j` (for `p ≥ 2`);
* `step_CS` — Cauchy–Schwarz in `j` and Hölder in `v`: `∑_j I_j ≤ S_Y(y) · S_X(x)`;
* `step_X` — for `p ≥ 2`, Fefferman–Stein in `L^{p/q}(ℓ^{2/q})` followed by the upper
  Littlewood–Paley bound: `S_X(x) ≤ C_X ‖x‖_p`;
* `step_Y` — the upper Littlewood–Paley bound on `L^{p'}`: `S_Y(y) ≤ C_Y ‖y‖_{p'}`.

For `p < 2` the same structure is instantiated with the translation (and the maximal
function) placed on `g_j = Θ_j(L) y`; then `step_Y` contains Fefferman–Stein and `step_X`
is the plain Littlewood–Paley bound. The deduction below is the same in both cases.
-/

@[expose] public section

namespace GSSpectral

/-- Inputs of Proposition 5.5 for a fixed exponent `p`. -/
structure StratData {p : ℝ} (D : EndpointData p) where
  /-- `I j x y = ∫_G |g_j| M_{L^q} f_j` (or the swapped integral when `p < 2`) -/
  I : ℤ → D.EX → D.EY → ℝ
  /-- square function on the `x` side (contains `M_{L^q}` when `p ≥ 2`) -/
  SX : D.EX → ℝ
  /-- square function on the `y` side (contains `M_{L^q}` when `p < 2`) -/
  SY : D.EY → ℝ
  C₁ : ℝ
  CX : ℝ
  CY : ℝ
  C₁_nonneg : 0 ≤ C₁
  CX_nonneg : 0 ≤ CX
  CY_nonneg : 0 ≤ CY
  I_nonneg : ∀ j x y, 0 ≤ I j x y
  SX_nonneg : ∀ x, 0 ≤ SX x
  SY_nonneg : ∀ y, 0 ≤ SY y
  step_lemma : ∀ j x y, D.δ j ^ D.s * D.normW j x y ≤ C₁ * I j x y
  step_CS : ∀ x y, Summable (fun j => I j x y) ∧ ∑' j, I j x y ≤ SY y * SX x
  step_X : ∀ x, SX x ≤ CX * D.normX x
  step_Y : ∀ y, SY y ≤ CY * D.normY y

namespace StratData

variable {p : ℝ} {D : EndpointData p} (H : StratData D)

/-- **Proposition 5.5**: `(C_p)` holds with `C_corr = C₁ C_X C_Y`. -/
theorem Cp_holds : D.Cp (H.C₁ * H.CX * H.CY) := by
  intro x y
  obtain ⟨hsI, hI⟩ := H.step_CS x y
  have hnn : ∀ j, 0 ≤ D.δ j ^ D.s * D.normW j x y := fun j =>
    mul_nonneg (Real.rpow_nonneg (D.δ_pos j).le _) (D.normW_nonneg j x y)
  have hsR : Summable fun j => H.C₁ * H.I j x y := hsI.mul_left _
  have hsL : Summable fun j => D.δ j ^ D.s * D.normW j x y :=
    Summable.of_nonneg_of_le hnn (H.step_lemma · x y) hsR
  refine ⟨hsL, ?_⟩
  have hXn := D.normX_nonneg x
  have hYn := D.normY_nonneg y
  calc ∑' j, D.δ j ^ D.s * D.normW j x y
      ≤ ∑' j, H.C₁ * H.I j x y := hsL.tsum_le_tsum (H.step_lemma · x y) hsR
    _ = H.C₁ * ∑' j, H.I j x y := tsum_mul_left
    _ ≤ H.C₁ * (H.SY y * H.SX x) := mul_le_mul_of_nonneg_left hI H.C₁_nonneg
    _ ≤ H.C₁ * ((H.CY * D.normY y) * (H.CX * D.normX x)) := by
        apply mul_le_mul_of_nonneg_left _ H.C₁_nonneg
        exact mul_le_mul (H.step_Y y) (H.step_X x) (H.SX_nonneg x)
          (mul_nonneg H.CY_nonneg hYn)
    _ = H.C₁ * H.CX * H.CY * D.normX x * D.normY y := by ring

/-- **Corollary 5.6** (deduction): Theorem 3.2 combined with Proposition 5.5. -/
theorem endpoint_stratified (x : D.EX) :
    D.normAx x ≤ 2 ^ (D.s / 2) * D.CHY * (H.C₁ * H.CX * H.CY) * D.KA * D.normX x :=
  D.endpoint _ (mul_nonneg (mul_nonneg H.C₁_nonneg H.CX_nonneg) H.CY_nonneg) H.Cp_holds x

end StratData

end GSSpectral
