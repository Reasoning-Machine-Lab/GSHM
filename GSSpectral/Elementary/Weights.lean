module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary inequalities for the weights and exponents

* `weight_cmp` : `(1 + δ t)^s ≤ 2^{s/2} (1 + δ² t²)^{s/2}` — the weight comparison in the
  proof of Lemma `L:kernel` (Lemma `L:weight`; the comparison step in Grafakos–Slavíková);
* `holder_exponent` : `1/(n/s)' - 1 = -s/n` — the exponent identity in the Hölder step `E:Holder`
  (Lemma `L:exponent`, used in Lemma `L:onescale`);
-/

@[expose] public section

namespace GSSpectral

open Real

/-- `(1 + u)² ≤ 2 (1 + u²)`. -/
lemma one_add_sq_le (u : ℝ) : (1 + u) ^ 2 ≤ 2 * (1 + u ^ 2) := by
  nlinarith [sq_nonneg (u - 1)]

/-- **Weight comparison** (Lemma `L:weight`, used in Lemma `L:kernel`):
`(1 + δ t)^s ≤ 2^{s/2} (1 + δ² t²)^{s/2}` for `δ, t, s ≥ 0`. -/
theorem weight_cmp {δ t s : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (1 + δ * t) ^ s ≤ 2 ^ (s / 2) * (1 + δ ^ 2 * t ^ 2) ^ (s / 2) := by
  set u := δ * t with hu
  have hu0 : 0 ≤ u := mul_nonneg hδ ht
  have hsq : δ ^ 2 * t ^ 2 = u ^ 2 := by rw [hu]; ring
  rw [hsq]
  have h1 : (1 + u) ^ s = ((1 + u) ^ (2 : ℝ)) ^ (s / 2) := by
    rw [← Real.rpow_mul (by linarith)]
    congr 1; ring
  have h2 : (1 + u) ^ (2 : ℝ) = (1 + u) ^ 2 := by
    exact_mod_cast Real.rpow_natCast (1 + u) 2
  rw [h1, h2, ← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (one_add_sq_le u) (by linarith)

/-- **Hölder exponent identity** (Lemma `L:exponent`, step `E:Holder`): with `r = n/s` and `r' = r/(r-1)`,
`1/r' - 1 = -s/n`. -/
theorem holder_exponent {n s : ℝ} (hs : 0 < s) (hsn : s < n) :
    1 / ((n / s) / (n / s - 1)) - 1 = -(s / n) := by
  have hn : 0 < n := lt_trans hs hsn
  have h1 : n / s - 1 ≠ 0 := by
    have : 1 < n / s := (one_lt_div hs).mpr hsn
    linarith
  field_simp
  ring

end GSSpectral
