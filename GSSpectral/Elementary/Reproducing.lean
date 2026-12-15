module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Reproducing identity and almost orthogonality on the spectrum

Pointwise statements about a Littlewood–Paley decomposition on a set `X`
(the spectrum of the abelian algebra `𝒵` in the note `gs_spectral_proof`).

* `reproducing` : `Θ_j · Ψ_j = Ψ_j` (Lemma `L:repro`, identity `E:repro`; Remark `R:Theta`);
* `theta_le_one`, `sum_theta`, `sum_theta_sq_le` : `0 ≤ Θ_j ≤ 1`, `∑_j Θ_j = 3`,
  `∑_j Θ_j² ≤ 3` (Lemma `L:orth`);
* `sum_lintegral_theta_sq_le` : the integrated form `∑_j ∫ Θ_j² g dμ ≤ 3 ∫ g dμ`, which with
  `g = |𝓕[x]|²` and Plancherel is the square-function bound on `L²` (not a node of the current blueprint; kept for the `L²` square-function bound).

## A correction found while formalizing
The earlier version of Definition `D:LP` (see Remark `R:gap`) only required `E_i ∩ E_{i+2} = ∅`. That does **not** imply
that only `Ψ_{j-1}, Ψ_j, Ψ_{j+1}` can be nonzero on `E_j`: e.g. `E_0 ∩ E_3 ≠ ∅` is
allowed. The proof needs `E_i ∩ E_k = ∅` whenever `|i - k| ≥ 2`, which is the
hypothesis `disj` below (true for dyadic annuli).

The partition of unity is assumed everywhere (`HasSum … 1` for every `x`); the note
assumes it `μ`-a.e., which changes nothing pointwise on a conull set.
-/

@[expose] public section

open Finset

namespace GSSpectral

/-- Littlewood–Paley data on a set `X`: bands `E i`, cutoffs `Ψ i`. -/
structure LPData (X : Type*) where
  /-- the bands `E_i` -/
  E : ℤ → Set X
  /-- the cutoffs `Ψ_i = Ψ ∘ T_i⁻¹` -/
  Ψ : ℤ → X → ℝ
  nonneg : ∀ i x, 0 ≤ Ψ i x
  supp : ∀ i x, x ∉ E i → Ψ i x = 0
  /-- bands two or more steps apart are disjoint (strengthens `E_i ∩ E_{i+2} = ∅`) -/
  disj : ∀ i k : ℤ, 2 ≤ |i - k| → Disjoint (E i) (E k)
  /-- partition of unity -/
  sum_one : ∀ x, HasSum (fun i => Ψ i x) 1

namespace LPData

variable {X : Type*} (D : LPData X)

/-- `Θ_j = Ψ_{j-1} + Ψ_j + Ψ_{j+1}`, written as a sum over the shifts `k ∈ {-1,0,1}`. -/
def Θ (j : ℤ) (x : X) : ℝ := ∑ k ∈ Icc (-1 : ℤ) 1, D.Ψ (j + k) x

/-- The shifted family `k ↦ Ψ_{j+k}(x)` still sums to `1`. -/
lemma hasSum_shift (j : ℤ) (x : X) : HasSum (fun k => D.Ψ (j + k) x) 1 := by
  have h := D.sum_one x
  rw [← (Equiv.addLeft j).hasSum_iff] at h
  simpa [Function.comp_def] using h

lemma theta_nonneg (j : ℤ) (x : X) : 0 ≤ D.Θ j x :=
  sum_nonneg fun _k _ => D.nonneg _ _

/-- `Θ_j ≤ 1`: a partial sum of a nonnegative family summing to `1`. -/
lemma theta_le_one (j : ℤ) (x : X) : D.Θ j x ≤ 1 :=
  sum_le_hasSum _ (fun _k _ => D.nonneg _ _) (D.hasSum_shift j x)

/-- On `E_j`, only the shifts `k ∈ {-1,0,1}` contribute, so `Θ_j = 1` there. -/
lemma theta_eq_one_on_band (j : ℤ) (x : X) (hx : x ∈ D.E j) : D.Θ j x = 1 := by
  have hzero : ∀ k ∉ Icc (-1 : ℤ) 1, D.Ψ (j + k) x = 0 := by
    intro k hk
    by_contra hne
    have hxk : x ∈ D.E (j + k) := by
      by_contra hnot; exact hne (D.supp _ _ hnot)
    have hk2 : 2 ≤ |j - (j + k)| := by
      simp only [mem_Icc, not_and_or, not_le] at hk
      have : j - (j + k) = -k := by ring
      rw [this, abs_neg, le_abs]
      omega
    exact Set.disjoint_left.mp (D.disj j (j + k) hk2) hx hxk
  have h1 : HasSum (fun k => D.Ψ (j + k) x) (D.Θ j x) :=
    hasSum_sum_of_ne_finset_zero (f := fun k => D.Ψ (j + k) x) (s := Icc (-1 : ℤ) 1) hzero
  exact h1.unique (D.hasSum_shift j x)

/-- **Reproducing identity** `Θ_j Ψ_j = Ψ_j` (Lemma `L:repro`, identity `E:repro`). -/
theorem reproducing (j : ℤ) (x : X) : D.Θ j x * D.Ψ j x = D.Ψ j x := by
  by_cases hx : x ∈ D.E j
  · rw [D.theta_eq_one_on_band j x hx, one_mul]
  · rw [D.supp j x hx, mul_zero]

/-- `∑_j Θ_j(x) = 3`. -/
theorem sum_theta (x : X) : HasSum (fun j => D.Θ j x) 3 := by
  have h : HasSum (fun j => ∑ k ∈ Icc (-1 : ℤ) 1, D.Ψ (j + k) x)
      (∑ _k ∈ Icc (-1 : ℤ) 1, (1 : ℝ)) := by
    refine hasSum_sum fun k _ => ?_
    have h0 := D.sum_one x
    rw [← (Equiv.addRight k).hasSum_iff] at h0
    simpa [Function.comp_def] using h0
  have h3 : (∑ _k ∈ Icc (-1 : ℤ) 1, (1 : ℝ)) = 3 := by
    simp only [sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    norm_num
  rw [h3] at h
  exact h

/-- **Almost orthogonality** `∑_j Θ_j(x)² ≤ 3` (Lemma `L:orth`). -/
theorem sum_theta_sq_le (x : X) :
    Summable (fun j => D.Θ j x ^ 2) ∧ ∑' j, D.Θ j x ^ 2 ≤ 3 := by
  have hle : ∀ j, D.Θ j x ^ 2 ≤ D.Θ j x := fun j => by
    have h0 := D.theta_nonneg j x
    have h1 := D.theta_le_one j x
    nlinarith
  have hsum := D.sum_theta x
  have hs : Summable (fun j => D.Θ j x ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) hle hsum.summable
  refine ⟨hs, ?_⟩
  calc ∑' j, D.Θ j x ^ 2 ≤ ∑' j, D.Θ j x := hs.tsum_le_tsum hle hsum.summable
    _ = 3 := hsum.tsum_eq

open MeasureTheory in
/-- **Square function on `L²`** (not a node of the current blueprint): for every measurable `g ≥ 0` on the
spectrum, `∑_j ∫ Θ_j² g dμ ≤ 3 ∫ g dμ`. With `g = |𝓕[x]|²` and Plancherel this reads
`∑_j ‖Θ̂_j x‖₂² ≤ 3 ‖x‖₂²`. -/
theorem sum_lintegral_theta_sq_le [MeasurableSpace X] (μ : Measure X)
    (hΨ : ∀ i, Measurable (D.Ψ i)) {g : X → ENNReal} (hg : Measurable g) :
    ∑' j, ∫⁻ x, ENNReal.ofReal (D.Θ j x ^ 2) * g x ∂μ ≤ 3 * ∫⁻ x, g x ∂μ := by
  have hΘ : ∀ j, Measurable (D.Θ j) := fun j =>
    Finset.measurable_sum _ fun k _ => hΨ (j + k)
  have hpt : ∀ x, ∑' j, ENNReal.ofReal (D.Θ j x ^ 2) ≤ 3 := fun x => by
    obtain ⟨hs, hle⟩ := D.sum_theta_sq_le x
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) hs]
    simpa using ENNReal.ofReal_le_ofReal hle
  calc ∑' j, ∫⁻ x, ENNReal.ofReal (D.Θ j x ^ 2) * g x ∂μ
      = ∫⁻ x, ∑' j, ENNReal.ofReal (D.Θ j x ^ 2) * g x ∂μ :=
        (lintegral_tsum fun j =>
          ((ENNReal.measurable_ofReal.comp ((hΘ j).pow_const 2)).mul hg).aemeasurable).symm
    _ = ∫⁻ x, (∑' j, ENNReal.ofReal (D.Θ j x ^ 2)) * g x ∂μ := by
        simp_rw [ENNReal.tsum_mul_right]
    _ ≤ ∫⁻ x, 3 * g x ∂μ := lintegral_mono fun x => by gcongr; exact hpt x
    _ = 3 * ∫⁻ x, g x ∂μ := lintegral_const_mul 3 hg

end LPData

end GSSpectral
