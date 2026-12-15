module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 3.2 (endpoint estimate) as a deduction

The structure `EndpointData` records the scalar quantities in the proof of Theorem 3.2 of
the note `gs_spectral_proof` and, as fields, the results of Section 2 that the proof uses.
No global axioms are introduced: every input is an explicit hypothesis, so
`#print axioms endpoint` shows only Lean's own axioms.

What is checked: the deduction of Theorem 3.2 from Lemmas 2.2, 2.3, 2.5, the Hölder
step (3.1), the norming property of `L^{p'}` and Hypothesis `(C_p)`, including the
bookkeeping of the scale factors `δ_j^{± s}` and of the constants.

What is *not* checked: the fields themselves (they are the analytic content of Section 2).
-/

@[expose] public section

namespace GSSpectral

/-- Quantities and inputs of Theorem 3.2 for a fixed exponent `p`.

`x` ranges over `EX` (`L² ∩ Lᵖ(𝓜)` in the note) and the test element `y` over `EY`
(`L² ∩ L^{p'}(𝓜)`); `normX` and `normY` are the `Lᵖ` and `L^{p'}` norms. The field `hp`
records `1 < p`; `p = ∞` is not a real number, so `1 < p < ∞` is exactly `hp`. -/
structure EndpointData (p : ℝ) where
  /-- `1 < p < ∞` -/
  hp : 1 < p
  /-- the class of `x` (`L² ∩ Lᵖ(𝓜)` in the note) -/
  EX : Type
  /-- the class of `y` (`L² ∩ L^{p'}(𝓜)` in the note) -/
  EY : Type
  /-- `normX x = ‖x‖_{Lᵖ(𝓜)}` -/
  normX : EX → ℝ
  /-- `normY y = ‖y‖_{L^{p'}(𝓜)}` -/
  normY : EY → ℝ
  /-- `normAx x = ‖A x‖_{Lᵖ(𝓜)}` -/
  normAx : EX → ℝ
  /-- `pairAbs x y = |⟨A x, y⟩_τ|` -/
  pairAbs : EX → EY → ℝ
  /-- `pairScale j x y = |⟨Ψ̂_j A X_j, Y_j⟩_τ|` -/
  pairScale : ℤ → EX → EY → ℝ
  /-- `normW j x y = ‖W_j‖_{L^{n/s,∞}(𝓜)}` -/
  normW : ℤ → EX → EY → ℝ
  /-- `normK j = ‖K_j‖_{L^{(n/s)',1}(𝓜)}` -/
  normK : ℤ → ℝ
  /-- the scale `δ_j = (μ(E_j)/μ(E_0))^{1/n}` -/
  δ : ℤ → ℝ
  /-- the smoothness order -/
  s : ℝ
  /-- the smoothness constant `K(A)` -/
  KA : ℝ
  /-- the Hausdorff–Young constant `C_{n/s}` of Lemma 2.1 -/
  CHY : ℝ
  normX_nonneg : ∀ x, 0 ≤ normX x
  normY_nonneg : ∀ y, 0 ≤ normY y
  pairScale_nonneg : ∀ j x y, 0 ≤ pairScale j x y
  normW_nonneg : ∀ j x y, 0 ≤ normW j x y
  δ_pos : ∀ j, 0 < δ j
  KA_nonneg : 0 ≤ KA
  CHY_nonneg : 0 ≤ CHY
  /-- Lemma 2.2 (decomposition into scales) with the triangle inequality -/
  decomp : ∀ x y, Summable (fun j => pairScale j x y) →
    pairAbs x y ≤ ∑' j, pairScale j x y
  /-- Lemma 2.3(b) (`⟨Ψ̂_j A X_j, Y_j⟩ = τ(W_j^* K_j)`) with the Hölder step (3.1); the
  counterpart of the kernel formula and the Lorentz Hölder step in the proof of
  Grafakos–Slavíková Theorem 2.2 -/
  holder : ∀ j x y, pairScale j x y ≤ normW j x y * normK j
  /-- Lemma 2.5 (kernel bound); the counterpart of the Grafakos–Slavíková bound
  `‖(1+|y|)^s k_j‖_{L^{(n/s)',1}} ≤ C K` -/
  kernel : ∀ j, normK j ≤ 2 ^ (s / 2) * CHY * δ j ^ s * KA
  /-- `L² ∩ L^{p'}` is norming for `Lᵖ` -/
  norming : ∀ x B, 0 ≤ B → (∀ y, normY y ≤ 1 → pairAbs x y ≤ B) → normAx x ≤ B

namespace EndpointData

variable {p : ℝ}

/-- **Hypothesis 3.1** `(C_p)` with constant `Ccorr`. -/
def Cp (D : EndpointData p) (Ccorr : ℝ) : Prop :=
  ∀ x y, Summable (fun j => D.δ j ^ D.s * D.normW j x y) ∧
    ∑' j, D.δ j ^ D.s * D.normW j x y ≤ Ccorr * D.normX x * D.normY y

/-- **Theorem 3.2** (endpoint estimate):
`‖A x‖_p ≤ 2^{s/2} C_{n/s} C_corr K(A) ‖x‖_p`. -/
theorem endpoint (D : EndpointData p) (Ccorr : ℝ) (hC : 0 ≤ Ccorr) (hCp : D.Cp Ccorr)
    (x : D.EX) :
    D.normAx x ≤ 2 ^ (D.s / 2) * D.CHY * Ccorr * D.KA * D.normX x := by
  set c := 2 ^ (D.s / 2) * D.CHY * D.KA with hc
  have hc0 : 0 ≤ c := by
    have : (0 : ℝ) ≤ 2 ^ (D.s / 2) := Real.rpow_nonneg (by norm_num) _
    have := D.CHY_nonneg
    have := D.KA_nonneg
    positivity
  -- each scale is bounded by `c · δ_j^s ‖W_j‖`
  have hscale : ∀ j y, D.pairScale j x y ≤ c * (D.δ j ^ D.s * D.normW j x y) := by
    intro j y
    calc D.pairScale j x y ≤ D.normW j x y * D.normK j := D.holder j x y
      _ ≤ D.normW j x y * (2 ^ (D.s / 2) * D.CHY * D.δ j ^ D.s * D.KA) :=
          mul_le_mul_of_nonneg_left (D.kernel j) (D.normW_nonneg j x y)
      _ = c * (D.δ j ^ D.s * D.normW j x y) := by rw [hc]; ring
  have hmain : ∀ y, D.normY y ≤ 1 →
      D.pairAbs x y ≤ c * Ccorr * D.normX x := by
    intro y hy
    obtain ⟨hsum, hbound⟩ := hCp x y
    have hsumc : Summable (fun j => c * (D.δ j ^ D.s * D.normW j x y)) := hsum.mul_left c
    have hsumS : Summable (fun j => D.pairScale j x y) :=
      Summable.of_nonneg_of_le (fun j => D.pairScale_nonneg j x y) (fun j => hscale j y) hsumc
    calc D.pairAbs x y ≤ ∑' j, D.pairScale j x y := D.decomp x y hsumS
      _ ≤ ∑' j, c * (D.δ j ^ D.s * D.normW j x y) :=
          hsumS.tsum_le_tsum (fun j => hscale j y) hsumc
      _ = c * ∑' j, D.δ j ^ D.s * D.normW j x y := tsum_mul_left
      _ ≤ c * (Ccorr * D.normX x * D.normY y) :=
          mul_le_mul_of_nonneg_left hbound hc0
      _ ≤ c * (Ccorr * D.normX x * 1) := by
          apply mul_le_mul_of_nonneg_left _ hc0
          exact mul_le_mul_of_nonneg_left hy (mul_nonneg hC (D.normX_nonneg x))
      _ = c * Ccorr * D.normX x := by ring
  have hB : 0 ≤ c * Ccorr * D.normX x := mul_nonneg (mul_nonneg hc0 hC) (D.normX_nonneg x)
  calc D.normAx x ≤ c * Ccorr * D.normX x := D.norming x _ hB hmain
    _ = 2 ^ (D.s / 2) * D.CHY * Ccorr * D.KA * D.normX x := by rw [hc]; ring

end EndpointData

end GSSpectral
