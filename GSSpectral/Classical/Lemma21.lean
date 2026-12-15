module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Grafakos–Slavíková, Lemma 2.1

For `0 < s < n`, `q > n/s`, every measurable `f` on `ℝⁿ`, every `j ∈ ℤ` and every `x`,
`‖f(x + 2^{-j} y) / (1+|y|)^s‖_{L^{n/s,∞}_y} ≤ C · M_{L^q} f(x)`.

Mathlib has neither the weak space `L^{n/s,∞}` nor the maximal operator `M_{L^q}`, so both are
written out:

* `‖h‖_{L^{n/s,∞}} = sup_{a>0} a · |{|h| > a}|^{s/n}`, so the conclusion is stated for each `a`;
* `M_{L^q} f(x) ≤ A` means `∫_{B(x,r)} |f|^q ≤ A^q |B(x,r)|` for every `r > 0`, so `A` is any
  upper bound for the maximal function (the statement with `A = M_{L^q} f(x)` is the case of
  the least such `A`).

`|f|` is the function `g : E → ℝ≥0∞`. The space is any finite-dimensional real normed space
with an additive Haar measure `μ` (Lebesgue measure on `ℝⁿ` is the case of the paper);
`n = finrank ℝ E`.

* `lemma21_origin` : the reduced inequality (GS (2.4)): the case `j = 0`, `x = 0`;
* `lemma21` : the general case, by the change of variables `y ↦ x + 2^{-j} y` (GS (2.2)–(2.3)).

The proof follows GS: Chebyshev on dyadic balls and a geometric series. Instead of the unit
ball and the annuli `B_{2^{k+1}} \ B_{2^k}` we use the ball `B_R` and the shells
`2^k R ≤ |y| < 2^{k+1} R` with `R = (A/a)^{1/s}`, which is the normalization `M_{L^q} g(0) = 1`
of GS written without dividing by `A`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal

namespace GSSpectral.Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Chebyshev's inequality on a ball, in the form used for every dyadic piece. -/
private lemma meas_ball_lt_le {g : E → ℝ≥0∞} (hg : AEMeasurable g μ) {q : ℝ} (hq : 0 < q)
    {R : ℝ} {A b : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ∞)
    (hA : ∫⁻ y in ball 0 R, g y ^ q ∂μ ≤ A ^ q * μ (ball 0 R)) :
    μ {y | y ∈ ball (0 : E) R ∧ b < g y} ≤ A ^ q * μ (ball 0 R) / b ^ q := by
  have hbq0 : b ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hb0) hbt).ne'
  have hbqt : b ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le hbt
  rw [ENNReal.le_div_iff_mul_le (Or.inl hbq0) (Or.inl hbqt), mul_comm]
  calc b ^ q * μ {y | y ∈ ball (0 : E) R ∧ b < g y}
      ≤ b ^ q * μ.restrict (ball 0 R) {y | b ^ q ≤ g y ^ q} := by
        rw [Measure.restrict_apply' measurableSet_ball]
        gcongr
        intro y hy
        exact ⟨ENNReal.rpow_le_rpow hy.2.le hq.le, hy.1⟩
    _ ≤ ∫⁻ y in ball 0 R, g y ^ q ∂μ :=
        mul_meas_ge_le_lintegral₀ (hg.restrict.pow_const q) _
    _ ≤ _ := hA

/-- Every point outside `B_R` lies in a dyadic shell `2^k R ≤ |y| < 2^{k+1} R`. -/
private lemma exists_shell {R t : ℝ} (hR : 0 < R) (ht : R ≤ t) :
    ∃ k : ℕ, 2 ^ k * R ≤ t ∧ t < 2 ^ (k + 1) * R := by
  have hex : ∃ k : ℕ, t < 2 ^ (k + 1) * R := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t / R) one_lt_two
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ hR] at hk
    calc t < 2 ^ k * R := hk
      _ ≤ 2 ^ (k + 1) * R := by gcongr <;> norm_num
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | m
  · simpa using ht
  · have := Nat.find_min hex (show m < Nat.find hex by omega)
    exact not_lt.1 this

/-- The reduced inequality for `0 < a < ∞` and `0 < A < ∞`, with an explicit constant. -/
private lemma lemma21_origin_aux {s q : ℝ} (hs : 0 < s) (hsq : (finrank ℝ E : ℝ) < s * q)
    (hq : 0 < q) {g : E → ℝ≥0∞} (hg : AEMeasurable g μ) {A a : ℝ} (hA0 : 0 < A) (ha : 0 < a)
    (hA : ∀ r > 0, ∫⁻ y in ball 0 r, g y ^ q ∂μ ≤ ENNReal.ofReal A ^ q * μ (ball 0 r)) :
    μ {y | ENNReal.ofReal a < g y / ENNReal.ofReal ((1 + ‖y‖) ^ s)} ≤
      ENNReal.ofReal (((A / a) ^ s⁻¹) ^ finrank ℝ E *
        (1 + 2 ^ finrank ℝ E / (1 - 2 ^ (finrank ℝ E : ℝ) / 2 ^ (s * q)))) * μ (ball 0 1) := by
  set d := finrank ℝ E with hd
  set R := (A / a) ^ s⁻¹ with hR
  set r : ℝ := 2 ^ (d : ℝ) / 2 ^ (s * q) with hr
  have hRpos : 0 < R := Real.rpow_pos_of_pos (div_pos hA0 ha) _
  have hRs : a * R ^ s = A := by
    rw [hR, Real.rpow_inv_rpow (div_pos hA0 ha).le hs.ne']
    field_simp
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hsq
  -- the dyadic pieces
  set T : ℕ → Set E := fun k =>
    {y | y ∈ ball (0 : E) (2 ^ (k + 1) * R) ∧ ENNReal.ofReal (A * (2 ^ k) ^ s) < g y} with hT
  have hcover : {y | ENNReal.ofReal a < g y / ENNReal.ofReal ((1 + ‖y‖) ^ s)} ⊆
      ball (0 : E) R ∪ ⋃ k, T k := by
    intro y hy
    rcases lt_or_ge ‖y‖ R with h | h
    · exact Or.inl (mem_ball_zero_iff.2 h)
    obtain ⟨k, hk1, hk2⟩ := exists_shell hRpos h
    refine Or.inr (mem_iUnion.2 ⟨k, mem_ball_zero_iff.2 hk2, ?_⟩)
    have hw : 0 < (1 + ‖y‖) ^ s := Real.rpow_pos_of_pos (by positivity) _
    have hy' := (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 hw).ne')
      (Or.inl ENNReal.ofReal_ne_top)).1 hy
    refine lt_of_le_of_lt ?_ hy'
    rw [← ENNReal.ofReal_mul ha.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc A * (2 ^ k) ^ s = a * (2 ^ k * R) ^ s := by
          rw [Real.mul_rpow (by positivity) hRpos.le, ← hRs]; ring
      _ ≤ a * (1 + ‖y‖) ^ s := by
          gcongr
          linarith
  -- Chebyshev on each piece
  have hpiece : ∀ k, μ (T k) ≤ ENNReal.ofReal (2 ^ d * R ^ d * r ^ k) * μ (ball 0 1) := by
    intro k
    have hb : 0 < A * (2 ^ k) ^ s := by positivity
    have hcheb := meas_ball_lt_le μ hg hq (R := 2 ^ (k + 1) * R) (ENNReal.ofReal_pos.2 hb).ne'
      ENNReal.ofReal_ne_top (hA (2 ^ (k + 1) * R) (by positivity))
    refine hcheb.trans (le_of_eq ?_)
    rw [μ.addHaar_ball_of_pos _ (by positivity), ENNReal.ofReal_rpow_of_nonneg hA0.le hq.le,
      ENNReal.ofReal_rpow_of_nonneg hb.le hq.le, div_eq_mul_inv]
    have hY : 0 < (A * (2 ^ k) ^ s) ^ q := Real.rpow_pos_of_pos hb _
    have key : A ^ q * (2 ^ (k + 1) * R) ^ d * ((A * (2 ^ k) ^ s) ^ q)⁻¹ =
        2 ^ d * R ^ d * r ^ k := by
      rw [Real.mul_rpow hA0.le (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_pow_comm (by norm_num), hr, div_pow, Real.rpow_natCast]
      have h1 : (0 : ℝ) < A ^ q := Real.rpow_pos_of_pos hA0 _
      have h2 : (0 : ℝ) < (2 ^ (s * q)) ^ k := by positivity
      field_simp
      ring
    rw [← key, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hY]
    ring
  -- sum of the pieces
  have hsum : ∑' k, μ (T k) ≤ ENNReal.ofReal (2 ^ d * R ^ d / (1 - r)) * μ (ball 0 1) := by
    calc ∑' k, μ (T k) ≤ ∑' k, ENNReal.ofReal (2 ^ d * R ^ d * r ^ k) * μ (ball 0 1) :=
          tsum_le_tsum hpiece
      _ = ENNReal.ofReal (2 ^ d * R ^ d / (1 - r)) * μ (ball 0 1) := by
          rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((summable_geometric_of_lt_one hr0 hr1).mul_left _), tsum_mul_left,
            tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  calc μ {y | ENNReal.ofReal a < g y / ENNReal.ofReal ((1 + ‖y‖) ^ s)}
      ≤ μ (ball (0 : E) R) + ∑' k, μ (T k) :=
        (measure_mono hcover).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_iUnion_le _)))
    _ ≤ ENNReal.ofReal (R ^ d) * μ (ball 0 1) +
          ENNReal.ofReal (2 ^ d * R ^ d / (1 - r)) * μ (ball 0 1) := by
        rw [μ.addHaar_ball_of_pos _ hRpos]
        exact add_le_add le_rfl hsum
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity)
          (div_nonneg (by positivity) (by linarith))]
        congr 2
        simp only [hR]
        ring

/-- **Grafakos–Slavíková (2.4)**: Lemma 2.1 for `j = 0` and `x = 0`. If
`∫_{B_r} g^q ≤ A^q |B_r|` for every `r > 0` (that is, `M_{L^q} g(0) ≤ A`), then
`a · |{y : g(y) / (1+|y|)^s > a}|^{s/n} ≤ C A` for every `a`, with `C = C(μ, s, q)`. -/
theorem lemma21_origin {s q : ℝ} (hs : 0 < s) (hsn : s < finrank ℝ E)
    (hq : (finrank ℝ E : ℝ) / s < q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ g : E → ℝ≥0∞, AEMeasurable g μ → ∀ A : ℝ≥0∞,
      (∀ r > 0, ∫⁻ y in ball 0 r, g y ^ q ∂μ ≤ A ^ q * μ (ball 0 r)) → ∀ a : ℝ≥0∞,
      a * μ {y | a < g y / ENNReal.ofReal ((1 + ‖y‖) ^ s)} ^ (s / finrank ℝ E) ≤ C * A := by
  set d := finrank ℝ E
  have hd : (0 : ℝ) < d := hs.trans hsn
  have hsq : (d : ℝ) < s * q := by rwa [div_lt_iff₀ hs, mul_comm] at hq
  have hq0 : 0 < q := (div_pos hd hs).trans hq
  have he : 0 < s / d := div_pos hs hd
  set r : ℝ := 2 ^ (d : ℝ) / 2 ^ (s * q)
  have hr1 : r < 1 :=
    (div_lt_one (by positivity)).2 (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hsq)
  set K : ℝ := 1 + 2 ^ d / (1 - r)
  have hK : 0 < K := by
    have : 0 < 1 - r := by linarith
    positivity
  set V := μ (ball (0 : E) 1)
  have hV0 : V ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hKV : ENNReal.ofReal K * V ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt
  set C := (ENNReal.ofReal K * V) ^ (s / d)
  have hC0 : C ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (mul_ne_zero (ENNReal.ofReal_pos.2 hK).ne' hV0))
      hKV).ne'
  have hCt : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg he.le hKV
  have main : ∀ g : E → ℝ≥0∞, AEMeasurable g μ → ∀ A a : ℝ, 0 < A → 0 < a →
      (∀ r > 0, ∫⁻ y in ball 0 r, g y ^ q ∂μ ≤ ENNReal.ofReal A ^ q * μ (ball 0 r)) →
      ENNReal.ofReal a * μ {y | ENNReal.ofReal a < g y / ENNReal.ofReal ((1 + ‖y‖) ^ s)} ^
        (s / d) ≤ C * ENNReal.ofReal A := by
    intro g hg A a hA0 ha hA
    have h := lemma21_origin_aux μ hs hsq hq0 hg hA0 ha hA
    set R := (A / a) ^ s⁻¹ with hRdef
    have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hA0 ha) _
    have hRs : a * R ^ s = A := by
      rw [hRdef, Real.rpow_inv_rpow (div_pos hA0 ha).le hs.ne']
      field_simp
    have hRd : (R ^ d) ^ (s / d) = R ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
      congr 1
      field_simp
    calc _ ≤ ENNReal.ofReal a * (ENNReal.ofReal (R ^ d * K) * V) ^ (s / d) := by
          gcongr
      _ = C * ENNReal.ofReal A := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ he.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) he.le, hRd, ← mul_assoc,
            ← ENNReal.ofReal_mul ha.le, hRs, mul_comm]
  refine ⟨C, hCt, fun g hg A hA a => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne a ∞ with rfl | hat
  · simp [ENNReal.zero_rpow_of_pos he]
  rcases eq_or_ne A ∞ with rfl | hAt
  · rw [ENNReal.mul_top hC0]
    exact le_top
  have ha' : 0 < a.toReal := ENNReal.toReal_pos ha0 hat
  rcases eq_or_ne A 0 with rfl | hA0
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hCr : 0 < C.toReal := ENNReal.toReal_pos hC0 hCt
    have hε' : 0 < (ε : ℝ) / C.toReal := div_pos (NNReal.coe_pos.2 hε) hCr
    have h := main g hg _ _ hε' ha' fun r hr => (hA r hr).trans (by
      gcongr
      exact zero_le)
    rw [ENNReal.ofReal_toReal hat] at h
    refine h.trans (le_of_eq ?_)
    rw [mul_zero, zero_add, ENNReal.ofReal_div_of_pos hCr, ENNReal.ofReal_toReal hCt,
      ENNReal.ofReal_coe_nnreal, ENNReal.mul_div_cancel hC0 hCt]
  have h := main g hg A.toReal a.toReal (ENNReal.toReal_pos hA0 hAt) ha' (by
    rwa [ENNReal.ofReal_toReal hAt])
  rwa [ENNReal.ofReal_toReal hat, ENNReal.ofReal_toReal hAt] at h

/-- Averages of `f` over balls centred at `x` control averages of `y ↦ f (x + c • y)` over balls
centred at `0` (GS (2.3): `M_{L^q} f(x) = M_{L^q} g(0)`). -/
private lemma avg_comp_affine {f : E → ℝ≥0∞} (hf : Measurable f) {q : ℝ} (x : E) {c : ℝ}
    (hc : 0 < c) {A : ℝ≥0∞}
    (hA : ∀ r > 0, ∫⁻ z in ball x r, f z ^ q ∂μ ≤ A ^ q * μ (ball x r)) :
    ∀ r > 0, ∫⁻ y in ball 0 r, f (x + c • y) ^ q ∂μ ≤ A ^ q * μ (ball 0 r) := by
  intro r hr
  set φ : E → E := fun y => x + c • y
  have hφ : Measurable φ := (measurable_const_add x).comp (measurable_const_smul c)
  have hmap : Measure.map φ μ = ENNReal.ofReal |(c ^ finrank ℝ E)⁻¹| • μ := by
    have : φ = (x + ·) ∘ (c • ·) := rfl
    rw [this, ← Measure.map_map (measurable_const_add x) (measurable_const_smul c),
      μ.map_addHaar_smul hc.ne', Measure.map_smul, map_add_left_eq_self]
    exact (measurable_const_add x).aemeasurable
  have hpre : φ ⁻¹' ball x (c * r) = ball 0 r := by
    ext y
    simp only [φ, mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos hc]
    exact mul_lt_mul_iff_right₀ hc
  have hcr : 0 < c * r := mul_pos hc hr
  calc ∫⁻ y in ball 0 r, f (x + c • y) ^ q ∂μ
      = ∫⁻ z in ball x (c * r), f z ^ q ∂(Measure.map φ μ) := by
        rw [setLIntegral_map measurableSet_ball (hf.pow_const q) hφ, hpre]
    _ = ENNReal.ofReal |(c ^ finrank ℝ E)⁻¹| * ∫⁻ z in ball x (c * r), f z ^ q ∂μ := by
        rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    _ ≤ ENNReal.ofReal |(c ^ finrank ℝ E)⁻¹| * (A ^ q * μ (ball x (c * r))) := by
        gcongr
        exact hA _ hcr
    _ = A ^ q * μ (ball 0 r) := by
        have key : ENNReal.ofReal (c ^ finrank ℝ E)⁻¹ * ENNReal.ofReal ((c * r) ^ finrank ℝ E) =
            ENNReal.ofReal (r ^ finrank ℝ E) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_pow, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul]
        rw [μ.addHaar_ball_of_pos _ hcr, μ.addHaar_ball_of_pos _ hr,
          abs_of_pos (by positivity : (0 : ℝ) < (c ^ finrank ℝ E)⁻¹), ← key]
        ring

/-- **Grafakos–Slavíková, Lemma 2.1**: for `0 < s < n`, `q > n/s`, measurable `f`, `x ∈ E` and
`j ∈ ℤ`, if `M_{L^q} f(x) ≤ A` then
`a · |{y : f(x + 2^{-j} y) / (1+|y|)^s > a}|^{s/n} ≤ C A` for every `a`, with `C` independent
of `f`, `x`, `j`, `A` and `a`. Taking the supremum over `a` gives
`‖f(x + 2^{-j} y)/(1+|y|)^s‖_{L^{n/s,∞}_y} ≤ C M_{L^q} f(x)`. -/
theorem lemma21 {s q : ℝ} (hs : 0 < s) (hsn : s < finrank ℝ E)
    (hq : (finrank ℝ E : ℝ) / s < q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E → ℝ≥0∞, Measurable f → ∀ (x : E) (j : ℤ) (A : ℝ≥0∞),
      (∀ r > 0, ∫⁻ z in ball x r, f z ^ q ∂μ ≤ A ^ q * μ (ball x r)) → ∀ a : ℝ≥0∞,
      a * μ {y | a < f (x + (2 : ℝ) ^ (-j) • y) / ENNReal.ofReal ((1 + ‖y‖) ^ s)} ^
        (s / finrank ℝ E) ≤ C * A := by
  obtain ⟨C, hC, h⟩ := lemma21_origin μ hs hsn hq
  refine ⟨C, hC, fun f hf x j A hA a => h _ ?_ A ?_ a⟩
  · exact (hf.comp ((measurable_const_add x).comp (measurable_const_smul _))).aemeasurable
  · exact avg_comp_affine μ hf x (zpow_pos two_pos _) hA

end GSSpectral.Classical
