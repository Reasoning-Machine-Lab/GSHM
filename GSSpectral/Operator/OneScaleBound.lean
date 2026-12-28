module

public import GSSpectral.Elementary.Weights
public import GSSpectral.Operator.OneScale

/-!
# Bounds for the one-scale estimate

* `lorentzGauge_mul_weight_le_maxOrigin` — Lemma 2.1 at the origin, `q = 2` (blueprint `L:GS21`);
* `traceGauge_one_mul_le_lorentzGauge` — Hölder's inequality in Lorentz spaces;
* `exists_kernel_lorentzGauge_le` — the kernel bound (blueprint `L:kernel`).

External axioms used: the Fack–Kosaki properties of singular values and `lorentz_hausdorffYoung`.
-/

@[expose] public section

open scoped ENNReal NNReal
open TauCeti

namespace GSSpectral.Operator

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}

open MeasureTheory in
/-- **Lemma 2.1 at the origin** (`L:GS21`, `q = 2`):
`ρ^s ‖z (1 + ρD)^{-s}‖_{n/s,∞} ≤ C V^{s/n - 1/2} M₂(z)`, with `C = C(n, s)`. -/
theorem lorentzGauge_mul_weight_le_maxOrigin :
    ∀ n s : ℝ≥0, s < n → n < 2 * s → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ → ∀ (V : ℝ≥0), 0 < V →
      ∀ (D : LengthPVM M τ n V) (ρ : ℝ≥0), 0 < ρ → ∀ z : M.toStarSubalgebra,
      ((ρ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) *
          lorentzGauge τ (z * D.func (weightSymbol s ρ)) ((n / s : ℝ≥0) : ℝ≥0∞) ∞ ≤
        C * ((V ^ ((s / n : ℝ) - 1 / 2) : ℝ≥0) : ℝ≥0∞) * maxOrigin D z := by
  intro n s hsn hns
  have hn : 0 < n := (zero_le (a := s)).trans_lt hsn
  have hs : 0 < s := by
    by_contra h
    rw [nonpos_iff_eq_zero.1 (not_lt.1 h), mul_zero] at hns
    exact absurd hns not_lt_zero
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hnsR : (n : ℝ) < 2 * s := by exact_mod_cast hns
  -- ratio of the geometric series over the dyadic annuli
  set q : ℝ≥0 := 2 ^ ((n : ℝ) - 2 * s) with hq
  have hq1 : q < 1 := NNReal.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1q : 0 < (1 - q)⁻¹ := inv_pos.2 (tsub_pos_of_lt hq1)
  refine ⟨4 ^ ((s : ℝ) / n) * NNReal.sqrt (2 ^ (n : ℝ) * (1 - q)⁻¹ / 2),
    fun H _ _ _ M τ hτ V hV D ρ hρ z => ?_⟩
  set C : ℝ≥0 := 4 ^ ((s : ℝ) / n) * NNReal.sqrt (2 ^ (n : ℝ) * (1 - q)⁻¹ / 2) with hC
  have hC0 : 0 < C := by positivity
  have hVp : 0 < V ^ ((s / n : ℝ) - 1 / 2) := NNReal.rpow_pos hV
  rcases eq_or_ne (maxOrigin D z) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by exact_mod_cast (mul_pos hC0 hVp).ne')]
    exact le_top
  obtain ⟨m₂, hm₂⟩ : ∃ m : ℝ≥0, (m : ℝ≥0∞) = maxOrigin D z :=
    ⟨_, ENNReal.coe_toNNReal htop⟩
  set f := weightSymbol s ρ with hf
  set w := z * D.func f with hw
  have hanti : ∀ c : M.toStarSubalgebra, Antitone (singVal τ c) := fun c a b hab =>
    iInf_mono fun e => iInf_mono fun _ => iInf_mono' fun h =>
      ⟨h.trans (ENNReal.ofReal_le_ofReal hab), le_rfl⟩
  -- the functional calculus of `D`
  have hmul : ∀ g h, D.func (g * h) = D.func g * D.func h := fun g h =>
    Subtype.ext (map_mul D.pvm.integral g h)
  have hadd : ∀ g h, D.func (g + h) = D.func g + D.func h := fun g h =>
    Subtype.ext (map_add D.pvm.integral g h)
  have hstar : ∀ g, D.func (star g) = star (D.func g) := fun g =>
    Subtype.ext (map_star D.pvm.integral g)
  have hball : ∀ r, D.func (BoundedBorelFunction.indicator (Set.Iic r) measurableSet_Iic 1) =
      D.ball r := fun r => Subtype.ext (D.pvm.integral_indicator measurableSet_Iic)
  have hnorm : ∀ (g : BoundedBorelFunction ℝ≥0) (c : ℝ≥0), (∀ x, ‖g x‖ ≤ c) →
      ‖D.func g‖₊ ≤ c := fun g c hg => D.pvm.norm_integral_le c.2 hg
  have hfval : ∀ x : ℝ≥0, f x = (((1 + (ρ * x : ℝ)) ^ (-(s : ℝ)) : ℝ) : ℂ) := fun x => by
    rw [hf, weightSymbol, BoundedBorelFunction.ofRealFunction_apply]
  have hfle : ∀ a x : ℝ≥0, 0 < a → a < x → ‖f x‖ ≤ ((ρ * a) ^ (-(s : ℝ)) : ℝ≥0) := by
    intro a x ha hax
    rw [hfval, Complex.norm_real, Real.norm_of_nonneg (by positivity), NNReal.coe_rpow,
      NNReal.coe_mul]
    have : (ρ : ℝ) * a ≤ ρ * x := by gcongr
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  -- the maximal operator bounds `z` on every ball
  have hmax : ∀ r : ℝ≥0, 0 < r →
      τ (star (z * D.ball r) * (z * D.ball r)) ≤ ((r ^ (n : ℝ) * m₂ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    intro r hr
    have h : (((r : ℝ≥0∞) ^ (n : ℝ))⁻¹ * traceGauge τ 2 (z * D.ball r) ^ 2) ^ (2 : ℝ)⁻¹ ≤ m₂ := by
      rw [hm₂, maxOrigin]
      exact le_iSup₂_of_le r hr le_rfl
    rw [ENNReal.rpow_inv_le_iff two_pos, traceGauge_two, ENNReal.rpow_two,
      ← ENNReal.rpow_natCast (_ ^ (2 : ℝ)⁻¹), ← ENNReal.rpow_mul] at h
    norm_num at h
    have hr0 : (r : ℝ≥0∞) ^ (n : ℝ) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, hr.ne']
    have hr1 : (r : ℝ≥0∞) ^ (n : ℝ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hnR.le ENNReal.coe_ne_top
    calc τ (star (z * D.ball r) * (z * D.ball r))
        = (r : ℝ≥0∞) ^ (n : ℝ) * (((r : ℝ≥0∞) ^ (n : ℝ))⁻¹ *
            τ (star (z * D.ball r) * (z * D.ball r))) := by
          rw [← mul_assoc ((r : ℝ≥0∞) ^ (n : ℝ)), ENNReal.mul_inv_cancel hr0 hr1, one_mul]
      _ ≤ (r : ℝ≥0∞) ^ (n : ℝ) * (m₂ : ℝ≥0∞) ^ 2 := by
          gcongr
          simpa [star_mul] using h
      _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_rpow_of_nonneg _ hnR.le]
  -- the pointwise bound of the singular values
  have hpt : ∀ t : ℝ≥0, 0 < t → ((t ^ ((s : ℝ) / n) : ℝ≥0) : ℝ≥0∞) * singVal τ w t ≤
      ((ρ ^ (s : ℝ))⁻¹ * (C * V ^ ((s / n : ℝ) - 1 / 2) * m₂) : ℝ≥0) := by
    intro t ht
    -- the radius `R` with `t = 4 V R ^ n`
    set R : ℝ≥0 := (t / (4 * V)) ^ (n : ℝ)⁻¹ with hR
    have hR0 : 0 < R := NNReal.rpow_pos (by positivity)
    have hRn : R ^ (n : ℝ) = t / (4 * V) := by rw [hR, NNReal.rpow_inv_rpow hnR.ne']
    let a : ℕ → ℝ≥0 := fun k => R * 2 ^ k
    have ha0 : ∀ k, 0 < a k := fun k => by positivity
    have hstep : ∀ k, a k ≤ a (k + 1) := fun k => by
      change R * 2 ^ k ≤ R * 2 ^ (k + 1)
      gcongr
      · exact one_le_two
      · exact k.le_succ
    have hRa : ∀ k, R ≤ a k := fun k =>
      le_mul_of_one_le_right zero_le (one_le_pow₀ one_le_two)
    let near : BoundedBorelFunction ℝ≥0 :=
      BoundedBorelFunction.indicator (Set.Iic R) measurableSet_Iic f
    let mid : ℕ → BoundedBorelFunction ℝ≥0 := fun m =>
      BoundedBorelFunction.indicator (Set.Ioc R (a m)) measurableSet_Ioc f
    let far : ℕ → BoundedBorelFunction ℝ≥0 := fun m =>
      BoundedBorelFunction.indicator (Set.Ioi (a m)) measurableSet_Ioi f
    let ann : ℕ → BoundedBorelFunction ℝ≥0 := fun m =>
      BoundedBorelFunction.indicator (Set.Ioc (a m) (a (m + 1))) measurableSet_Ioc f
    have hdec : ∀ m, w = z * D.func near + (z * D.func (mid m) + z * D.func (far m)) := by
      intro m
      rw [hw, ← mul_add, ← mul_add, ← hadd, ← hadd]
      congr 2
      ext x
      have hRm := hRa m
      simp only [near, mid, far, add_apply, BoundedBorelFunction.indicator_apply,
        Set.indicator_apply, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi]
      rcases le_or_gt x R with h1 | h1
      · simp [h1, not_lt.2 h1, not_lt.2 (h1.trans hRm)]
      · rcases le_or_gt x (a m) with h2 | h2
        · simp [h1, h2, not_le.2 h1, not_lt.2 h2]
        · simp [h1, h2, not_le.2 h1, not_le.2 h2]
    -- the part on the ball has small support
    have hnear : singVal τ (z * D.func near) ((t : ℝ) / 4) = 0 := by
      have hP : IsStarProjection (D.ball R) :=
        ⟨Subtype.ext (D.pvm.isStarProjection_proj _ _).isIdempotentElem,
          Subtype.ext (D.pvm.isStarProjection_proj _ _).isSelfAdjoint⟩
      refine nonpos_iff_eq_zero.1 (iInf_le_of_le (1 - D.ball R)
        (iInf₂_le_of_le hP.one_sub ?_ (le_of_eq ?_)))
      · rw [sub_sub_cancel]
        refine (D.trace_ball_le R hR0).trans (le_of_eq ?_)
        rw [← ENNReal.coe_rpow_of_nonneg _ hnR.le, hRn, ← ENNReal.coe_mul,
          ENNReal.ofReal, ENNReal.coe_inj]
        rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]
        push_cast
        field_simp
      · have h : D.func near = D.func near * D.ball R := by
          rw [← hball, ← hmul]
          congr 1
          ext x
          by_cases h : x ≤ R <;> simp [near, h]
        have h0 : z * D.func near * (1 - D.ball R) = 0 := by
          rw [mul_sub, mul_one, mul_assoc, ← h, sub_self]
        rw [h0, eNorm_zero]
    -- the part far away has small norm
    have hfar : ∀ m, singVal τ (z * D.func (far m)) ((t : ℝ) / 4) ≤
        ((‖z‖₊ * (ρ * a m) ^ (-(s : ℝ)) : ℝ≥0) : ℝ≥0∞) := by
      intro m
      refine iInf_le_of_le 1 (iInf₂_le_of_le (IsStarProjection.one _) ?_ ?_)
      · rw [sub_self, hτ.1.map_zero]; exact zero_le
      · rw [mul_one, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
        refine (nnNorm_mul_le _ _).trans ?_
        gcongr
        refine hnorm _ _ fun x => ?_
        by_cases h : a m < x
        · simpa [far, Set.indicator_apply, h] using hfle (a m) x (ha0 m) h
        · simp [far, h]
          positivity
    -- one annulus
    have hann : ∀ k, τ (star (z * D.func (ann k)) * (z * D.func (ann k))) ≤
        ((((ρ * a k) ^ (-(s : ℝ))) ^ 2 * ((a (k + 1)) ^ (n : ℝ) * m₂ ^ 2) : ℝ≥0) : ℝ≥0∞) := by
      intro k
      have h : z * D.func (ann k) = (z * D.ball (a (k + 1))) * D.func (ann k) := by
        rw [mul_assoc, ← hball, ← hmul]
        congr 2
        ext x
        by_cases h : x ≤ a (k + 1) <;> simp [ann, Set.indicator_apply, h]
      rw [h, ENNReal.coe_mul]
      refine (hτ.1.map_star_mul_mul_le_right _ _).trans (mul_le_mul' ?_ (hmax _ (ha0 _)))
      rw [ENNReal.coe_le_coe, CStarRing.nnNorm_self_mul_star, sq]
      have h' : ‖D.func (ann k)‖₊ ≤ (ρ * a k) ^ (-(s : ℝ)) := by
        refine hnorm _ _ fun x => ?_
        by_cases h : a k < x ∧ x ≤ a (k + 1)
        · simpa [ann, Set.indicator_apply, h] using hfle (a k) x (ha0 k) h.1
        · simp only [ann, BoundedBorelFunction.indicator_apply, Set.indicator_apply, Set.mem_Ioc,
            h, ite_false, norm_zero]
          exact NNReal.coe_nonneg _
      gcongr
    -- the annuli are orthogonal
    have hmid : ∀ m, τ (star (z * D.func (mid m)) * (z * D.func (mid m))) ≤
        ∑ k ∈ Finset.range m, ((((ρ * a k) ^ (-(s : ℝ))) ^ 2 *
          ((a (k + 1)) ^ (n : ℝ) * m₂ ^ 2) : ℝ≥0) : ℝ≥0∞) := by
      intro m
      induction m with
      | zero =>
        have h : mid 0 = 0 := by
          ext x
          simp [mid, a]
        have h' : D.func 0 = 0 := Subtype.ext (map_zero D.pvm.integral)
        rw [h, h', mul_zero, mul_zero, hτ.1.map_zero]
        exact zero_le
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have h1 : mid (m + 1) = mid m + ann m := by
          ext x
          have := hstep m
          have := hRa m
          simp only [mid, ann, add_apply, BoundedBorelFunction.indicator_apply,
            Set.indicator_apply, Set.mem_Ioc]
          rcases le_or_gt x (a m) with h | h
          · simp [h, not_lt.2 h, h.trans (hstep m)]
          · simp [h, not_le.2 h, (hRa m).trans_lt h]
        have h2 : mid m * star (ann m) = 0 := by
          ext x
          rcases le_or_gt x (a m) with h | h
          · simp [mid, ann, Set.indicator_apply, not_lt.2 h]
          · simp [mid, ann, Set.indicator_apply, not_le.2 h]
        have h3 : ann m * star (mid m) = 0 := by
          have := congrArg star h2
          simpa [star_mul] using this
        have h4 : (z * D.func (mid (m + 1))) * star (z * D.func (mid (m + 1))) =
            (z * D.func (mid m)) * star (z * D.func (mid m)) +
              (z * D.func (ann m)) * star (z * D.func (ann m)) := by
          have h0 : D.func 0 = 0 := Subtype.ext (map_zero D.pvm.integral)
          have h5 : D.func (mid (m + 1)) * star (D.func (mid (m + 1))) =
              D.func (mid m) * star (D.func (mid m)) + D.func (ann m) * star (D.func (ann m)) := by
            rw [← hstar, ← hstar, ← hstar, ← hmul, ← hmul, ← hmul, ← hadd, h1, star_add, mul_add,
              add_mul, add_mul, h2, h3, add_zero, zero_add]
          calc _ = z * (D.func (mid (m + 1)) * star (D.func (mid (m + 1)))) * star z := by
                simp only [star_mul, mul_assoc]
            _ = _ := by rw [h5]; simp only [star_mul, mul_assoc, mul_add, add_mul]
        rw [hτ.1.map_star_mul_self, h4, hτ.1.map_add_of_nonneg (mul_star_self_nonneg _)
          (mul_star_self_nonneg _), ← hτ.1.map_star_mul_self, ← hτ.1.map_star_mul_self]
        exact add_le_add ih (hann m)
    -- the geometric series
    set G : ℝ≥0 := ((ρ * R) ^ (-(s : ℝ))) ^ 2 * (R ^ (n : ℝ) * 2 ^ (n : ℝ)) * (1 - q)⁻¹ with hG
    have hterm : ∀ k, ((ρ * a k) ^ (-(s : ℝ))) ^ 2 * ((a (k + 1)) ^ (n : ℝ) * m₂ ^ 2) =
        ((ρ * R) ^ (-(s : ℝ))) ^ 2 * (R ^ (n : ℝ) * 2 ^ (n : ℝ)) * m₂ ^ 2 * q ^ k := by
      intro k
      have h : (((2 : ℝ≥0) ^ k) ^ (-(s : ℝ))) ^ 2 * (2 ^ (k + 1)) ^ (n : ℝ) =
          2 ^ (n : ℝ) * q ^ k := by
        have h2 : (2 : ℝ≥0) ≠ 0 := two_ne_zero
        rw [hq]
        simp only [← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_add h2]
        congr 1
        push_cast
        ring
      change ((ρ * (R * 2 ^ k)) ^ (-(s : ℝ))) ^ 2 * ((R * 2 ^ (k + 1)) ^ (n : ℝ) * m₂ ^ 2) = _
      rw [← mul_assoc ρ, NNReal.mul_rpow (x := ρ * R), NNReal.mul_rpow (x := R), mul_pow]
      calc _ = ((ρ * R) ^ (-(s : ℝ))) ^ 2 * R ^ (n : ℝ) * m₂ ^ 2 *
            ((((2 : ℝ≥0) ^ k) ^ (-(s : ℝ))) ^ 2 * (2 ^ (k + 1)) ^ (n : ℝ)) := by ring
        _ = _ := by rw [h]; ring
    have hmidG : ∀ m, τ (star (z * D.func (mid m)) * (z * D.func (mid m))) ≤
        ((G * m₂ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
      intro m
      refine (hmid m).trans ?_
      rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe]
      simp only [hterm]
      rw [← Finset.mul_sum]
      have h : ∑ k ∈ Finset.range m, q ^ k ≤ (1 - q)⁻¹ := by
        rw [← NNReal.tsum_geometric hq1]
        exact (NNReal.summable_geometric hq1).sum_le_tsum _ fun _ _ => zero_le
      calc _ ≤ ((ρ * R) ^ (-(s : ℝ))) ^ 2 * (R ^ (n : ℝ) * 2 ^ (n : ℝ)) * m₂ ^ 2 * (1 - q)⁻¹ := by
            gcongr
        _ = _ := by rw [hG]; ring
    -- Chebyshev's inequality
    have hcheb : ∀ m, singVal τ (z * D.func (mid m)) ((t : ℝ) / 2) ≤
        ((NNReal.sqrt (2 * G / t) * m₂ : ℝ≥0) : ℝ≥0∞) := by
      intro m
      set b := z * D.func (mid m) with hb
      have h1 : τ (CFC.abs b ^ (2 : ℝ≥0)) = τ (star b * b) := by
        have h := traceGauge_two (τ := τ) b
        rw [traceGauge_def] at h
        exact ENNReal.rpow_left_injective (by norm_num : (2 : ℝ)⁻¹ ≠ 0) h
      have h2 : ((t / 2 : ℝ≥0) : ℝ≥0∞) * singVal τ b ((t : ℝ) / 2) ^ 2 ≤
          ((G * m₂ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
        calc _ = ∫⁻ _ in Set.Ioc (0 : ℝ) ((t : ℝ) / 2), singVal τ b ((t : ℝ) / 2) ^ 2 := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
              congr 1
              rw [← ENNReal.ofReal_coe_nnreal]
              simp
          _ ≤ ∫⁻ x in Set.Ioc (0 : ℝ) ((t : ℝ) / 2), singVal τ b x ^ ((2 : ℝ≥0) : ℝ) := by
              refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
              rw [NNReal.coe_ofNat, ENNReal.rpow_two]
              have := hanti b hx.2
              gcongr
          _ ≤ ∫⁻ x in Set.Ioi (0 : ℝ), singVal τ b x ^ ((2 : ℝ≥0) : ℝ) :=
              lintegral_mono_set Set.Ioc_subset_Ioi_self
          _ = τ (star b * b) := by rw [lintegral_singVal_rpow H M τ hτ 2 two_pos b, h1]
          _ ≤ _ := hmidG m
      have ht2 : ((t / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (by positivity : t / 2 ≠ 0)
      have h3 : singVal τ b ((t : ℝ) / 2) ^ 2 ≤
          ((NNReal.sqrt (2 * G / t) * m₂ : ℝ≥0) : ℝ≥0∞) ^ 2 := by
        refine (ENNReal.mul_le_mul_iff_right ht2 ENNReal.coe_ne_top).1 (h2.trans (le_of_eq ?_))
        rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, ENNReal.coe_inj, mul_pow, NNReal.sq_sqrt]
        field_simp
      exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h3
    have hsum : ∀ m, singVal τ w t ≤ ((NNReal.sqrt (2 * G / t) * m₂ : ℝ≥0) : ℝ≥0∞) +
        ((‖z‖₊ * (ρ * a m) ^ (-(s : ℝ)) : ℝ≥0) : ℝ≥0∞) := by
      intro m
      have ht' : (0 : ℝ) < t := by exact_mod_cast ht
      have e : (t : ℝ) = t / 4 + (t / 2 + t / 4) := by ring
      have h1 := singVal_add_le H M τ hτ (z * D.func near)
        (z * D.func (mid m) + z * D.func (far m)) (t / 4) (t / 2 + t / 4) (by linarith)
        (by linarith)
      have h2 := singVal_add_le H M τ hτ (z * D.func (mid m)) (z * D.func (far m)) (t / 2) (t / 4)
        (by linarith) (by linarith)
      rw [← hdec m, ← e, hnear, zero_add] at h1
      exact h1.trans (h2.trans (add_le_add (hcheb m) (hfar m)))
    -- let the number of annuli tend to infinity
    have hlim : singVal τ w t ≤ ((NNReal.sqrt (2 * G / t) * m₂ : ℝ≥0) : ℝ≥0∞) := by
      have hpow : Filter.Tendsto (fun m => (ρ * a m) ^ (-(s : ℝ))) Filter.atTop (nhds 0) := by
        have h : ∀ m, (ρ * a m) ^ (-(s : ℝ)) =
            (ρ * R) ^ (-(s : ℝ)) * ((2 : ℝ≥0) ^ (-(s : ℝ))) ^ m := fun m => by
          change (ρ * (R * 2 ^ m)) ^ (-(s : ℝ)) = _
          rw [← mul_assoc, NNReal.mul_rpow, ← NNReal.rpow_natCast, ← NNReal.rpow_natCast,
            ← NNReal.rpow_mul, ← NNReal.rpow_mul, mul_comm (m : ℝ)]
        simp only [h]
        have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
          (NNReal.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith : -(s : ℝ) < 0))).const_mul
            ((ρ * R) ^ (-(s : ℝ)))
        simpa using this
      have h := (ENNReal.tendsto_coe.2 (hpow.const_mul ‖z‖₊)).const_add
        ((NNReal.sqrt (2 * G / t) * m₂ : ℝ≥0) : ℝ≥0∞)
      rw [mul_zero, ENNReal.coe_zero, add_zero] at h
      exact ge_of_tendsto' h hsum
    -- the powers of `t`, `R` and `ρ` cancel
    have hconst : t ^ ((s : ℝ) / n) * NNReal.sqrt (2 * G / t) =
        (ρ ^ (s : ℝ))⁻¹ * (C * V ^ ((s / n : ℝ) - 1 / 2)) := by
      have ht4 : t = 4 * V * R ^ (n : ℝ) := by rw [hRn]; field_simp
      have hRn0 : R ^ (n : ℝ) ≠ 0 := (NNReal.rpow_pos hR0).ne'
      have h1 : 2 * G / t = ((ρ * R) ^ (-(s : ℝ))) ^ 2 *
          (2 ^ (n : ℝ) * (1 - q)⁻¹ / 2) * V⁻¹ := by
        rw [hG]
        rw [ht4]
        field_simp
        ring
      have h2 : t ^ ((s : ℝ) / n) = 4 ^ ((s : ℝ) / n) * V ^ ((s : ℝ) / n) * R ^ (s : ℝ) := by
        rw [ht4, NNReal.mul_rpow, NNReal.mul_rpow, ← NNReal.rpow_mul]
        congr 2
        field_simp
      have h3 : V ^ ((s / n : ℝ) - 1 / 2) = V ^ ((s : ℝ) / n) * (NNReal.sqrt V)⁻¹ := by
        rw [NNReal.rpow_sub hV.ne', NNReal.sqrt_eq_rpow, div_eq_mul_inv]
      have hRs : R ^ (s : ℝ) ≠ 0 := (NNReal.rpow_pos hR0).ne'
      rw [h1, h2, h3, NNReal.sqrt_mul, NNReal.sqrt_mul, NNReal.sqrt_sq, NNReal.sqrt_inv, hC,
        NNReal.rpow_neg, NNReal.mul_rpow, mul_inv]
      field_simp
    calc _ ≤ ((t ^ ((s : ℝ) / n) : ℝ≥0) : ℝ≥0∞) *
          ((NNReal.sqrt (2 * G / t) * m₂ : ℝ≥0) : ℝ≥0∞) := by gcongr
      _ = _ := by
          rw [← ENNReal.coe_mul, ENNReal.coe_inj, ← mul_assoc, hconst, mul_assoc]
  -- the Lorentz gauge is the supremum of the pointwise bound
  have hgauge : lorentzGauge τ w ((n / s : ℝ≥0) : ℝ≥0∞) ∞ ≤
      ((ρ ^ (s : ℝ))⁻¹ * (C * V ^ ((s / n : ℝ) - 1 / 2) * m₂) : ℝ≥0) := by
    have hns0 : n / s ≠ 0 := (div_pos hn hs).ne'
    have hexp : (((n / s : ℝ≥0) : ℝ≥0∞)⁻¹).toReal = (s : ℝ) / n := by
      rw [← ENNReal.coe_inv hns0, ENNReal.coe_toReal]
      push_cast
      rw [inv_div]
    have hrearr : ∀ x : ℝ, 0 < x → (volume.restrict (Set.Ioi (0 : ℝ))).decreasingRearrangement
        (‖singVal τ w ·‖ₑ) x ≤ singVal τ w x := by
      intro x hx
      rw [Measure.decreasingRearrangement_le_iff, Measure.restrict_apply' measurableSet_Ioi]
      have hsub : {y | singVal τ w x < ‖singVal τ w y‖ₑ} ∩ Set.Ioi 0 ⊆ Set.Ioc 0 x :=
        fun y ⟨hy, hy0⟩ => ⟨hy0, le_of_not_gt fun h => by
          have h' : singVal τ w x < singVal τ w y := by simpa using hy
          exact h'.not_ge (hanti w h.le)⟩
      exact (measure_mono hsub).trans_eq (by rw [Real.volume_Ioc, sub_zero])
    rw [lorentzGauge, eLorentzNorm_eq_eLpNorm (hanti w).measurable.aestronglyMeasurable
      (by exact_mod_cast hns0), hexp]
    refine (eLpNorm_exponent_top
      (Measure.measurable_rpow_mul_decreasingRearrangement _ _ _).aestronglyMeasurable).le.trans
      (essSup_le_of_ae_le _ ?_)
    rw [multHaar_def]
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    lift x to ℝ≥0 using hx0.le
    have h := hpt x (by exact_mod_cast hx0)
    have hc : ENNReal.ofReal ((x : ℝ) ^ ((s : ℝ) / n)) =
        ((x ^ ((s : ℝ) / n) : ℝ≥0) : ℝ≥0∞) := by
      rw [← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal]
    simp only [eNorm_eq_self]
    refine le_trans ?_ h
    rw [hc]
    exact mul_le_mul_right (by simpa using hrearr x hx0) _
  have hρs : ρ ^ (s : ℝ) ≠ 0 := (NNReal.rpow_pos hρ).ne'
  calc _ ≤ ((ρ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) *
        ((ρ ^ (s : ℝ))⁻¹ * (C * V ^ ((s / n : ℝ) - 1 / 2) * m₂) : ℝ≥0) := by gcongr
    _ = _ := by
        rw [← hm₂, ← ENNReal.coe_mul, mul_inv_cancel_left₀ hρs]
        push_cast
        rfl

open MeasureTheory in
/-- **Hölder's inequality in Lorentz spaces** (`E:Holder`): `‖ab‖₁ ≤ ‖a‖_{r,∞} ‖b‖_{r',1}`. -/
theorem traceGauge_one_mul_le_lorentzGauge (hτ : IsNSFTrace M τ) (r : ℝ≥0) (hr : 1 < r)
    (a b : M.toStarSubalgebra) :
    traceGauge τ 1 (a * b) ≤
      lorentzGauge τ a (r : ℝ≥0∞) ∞ * lorentzGauge τ b (r.conjExponent : ℝ≥0∞) 1 := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have hc : 1 < r.conjExponent := by
    rw [NNReal.conjExponent, one_lt_div (tsub_pos_of_lt hr)]
    exact tsub_lt_self (one_pos.trans hr) one_pos
  have hcv : (1 : ℝ) / r.conjExponent - 1 = -(r : ℝ)⁻¹ := by
    rw [NNReal.conjExponent, NNReal.coe_div, NNReal.coe_sub hr.le, NNReal.coe_one]
    field_simp
    ring
  have hanti : ∀ c : M.toStarSubalgebra, Antitone (singVal τ c) := fun c s t hst =>
    iInf_mono fun e => iInf_mono fun _ => iInf_mono' fun h =>
      ⟨h.trans (ENNReal.ofReal_le_ofReal hst), le_rfl⟩
  have hmeas : ∀ c : M.toStarSubalgebra,
      AEStronglyMeasurable (singVal τ c) (volume.restrict (Set.Ioi 0)) := fun c =>
    (hanti c).measurable.aestronglyMeasurable
  -- the singular value function is its own rearrangement, almost everywhere
  have hae : ∀ c : M.toStarSubalgebra, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (volume.restrict (Set.Ioi (0 : ℝ))).decreasingRearrangement (‖singVal τ c ·‖ₑ) t =
        singVal τ c t := fun c => by
    simp only [eNorm_eq_self]
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ContinuousAt (singVal τ c) t :=
      ae_restrict_of_ae ((hanti c).countable_not_continuousAt.ae_notMem volume |>.mono
        fun t ht => not_not.1 ht)
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with s hs hs0
    refine eq_of_forall_lt_iff fun d => ?_
    rw [Measure.lt_decreasingRearrangement_iff, Measure.restrict_apply' measurableSet_Ioi]
    constructor
    · intro h
      by_contra! hle
      have hsub : {t | d < singVal τ c t} ∩ Set.Ioi 0 ⊆ Set.Ioc 0 s := fun t ⟨hct, ht0⟩ =>
        ⟨ht0, le_of_not_gt fun hst => hct.not_ge ((hanti c hst.le).trans hle)⟩
      exact ((measure_mono hsub).trans_eq (by rw [Real.volume_Ioc, sub_zero])).not_gt h
    · intro hd
      obtain ⟨u, hsu, hu⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
        (hs.continuousWithinAt.eventually (IsOpen.mem_nhds isOpen_Ioi hd))
      have hsub : Set.Ioo 0 u ⊆ {t | d < singVal τ c t} ∩ Set.Ioi 0 := fun t ⟨ht0, htu⟩ => by
        refine ⟨?_, ht0⟩
        rcases lt_or_ge t s with hts | hst
        · exact hd.trans_le (hanti c hts.le)
        · exact hu ⟨hst, htu⟩
      calc ENNReal.ofReal s < ENNReal.ofReal u :=
            ENNReal.ofReal_lt_ofReal_iff (hs0.trans hsu) |>.2 hsu
        _ = volume (Set.Ioo 0 u) := by rw [Real.volume_Ioo, sub_zero]
        _ ≤ volume ({t | d < singVal τ c t} ∩ Set.Ioi 0) := measure_mono hsub
  -- the `L^{r', 1}` gauge of `b`
  have hb : lorentzGauge τ b (r.conjExponent : ℝ≥0∞) 1 =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(r : ℝ)⁻¹)) * singVal τ b t := by
    have h := eLorentzNorm_rpow_eq_setLIntegral_rpow_mul_decreasingRearrangement (hmeas b)
      (p := r.conjExponent) (q := 1) (by exact_mod_cast one_pos.trans hc) one_pos
    rw [ENNReal.rpow_one, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal, hcv] at h
    rw [lorentzGauge, h]
    refine lintegral_congr_ae ?_
    filter_upwards [hae b] with t ht
    rw [ht, ENNReal.rpow_one]
  -- the `L^{r, ∞}` gauge of `a`
  have ha : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      singVal τ a t ≤ lorentzGauge τ a (r : ℝ≥0∞) ∞ * ENNReal.ofReal (t ^ (-(r : ℝ)⁻¹)) := by
    have h : ∀ᵐ t ∂multHaar, ENNReal.ofReal (t ^ (r : ℝ)⁻¹) *
        (volume.restrict (Set.Ioi (0 : ℝ))).decreasingRearrangement (‖singVal τ a ·‖ₑ) t ≤
          lorentzGauge τ a (r : ℝ≥0∞) ∞ := by
      rw [lorentzGauge, eLorentzNorm_eq_eLpNorm (hmeas a)
        (by exact_mod_cast (one_pos.trans hr).ne'), eLpNorm_exponent_top
          (Measure.measurable_rpow_mul_decreasingRearrangement _ _ _).aestronglyMeasurable]
      filter_upwards [eNorm_ae_le_eLpNormEssSup (fun t : ℝ => ENNReal.ofReal
        (t ^ ((r : ℝ≥0∞)⁻¹).toReal) * (volume.restrict (Set.Ioi (0 : ℝ))).decreasingRearrangement
          (‖singVal τ a ·‖ₑ) t) multHaar] with t ht
      simpa [ENNReal.toReal_inv] using ht
    rw [multHaar_def, ae_withDensity_iff (by fun_prop)] at h
    filter_upwards [h, hae a, ae_restrict_mem measurableSet_Ioi] with t h1 h2 h3
    have h3' : (0 : ℝ) < t := h3
    have h4 := h1 (by simpa using h3')
    rw [h2] at h4
    calc singVal τ a t = (ENNReal.ofReal (t ^ (r : ℝ)⁻¹) * singVal τ a t) *
          ENNReal.ofReal (t ^ (-(r : ℝ)⁻¹)) := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h3',
            add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  calc traceGauge τ 1 (a * b) ≤ ∫⁻ t in Set.Ioi (0 : ℝ), singVal τ a t * singVal τ b t :=
        traceGauge_one_mul_le_lintegral_singVal H M τ hτ a b
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), lorentzGauge τ a (r : ℝ≥0∞) ∞ *
          (ENNReal.ofReal (t ^ (-(r : ℝ)⁻¹)) * singVal τ b t) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ha] with t ht
        rw [← mul_assoc]
        gcongr
    _ = _ := by
        rw [lintegral_const_mul _ (by
          exact (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-(r : ℝ)⁻¹))).mul
            (hanti b).measurable), hb]

/-- **Kernel bound** (`L:kernel`): a bounded operator `K` stands for `(1 + ρD)^s 𝓕⁻¹ B`, and
`‖K‖_{(n/s)',1} ≤ C ‖J^s_ρ B‖_{n/s,1}`. -/
theorem exists_kernel_lorentzGauge_le :
    ∀ n s : ℝ≥0, s < n → n < 2 * s → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (H' : Type v) [NormedAddCommGroup H']
      [InnerProductSpace ℂ H'] [CompleteSpace H'] (M : VonNeumannAlgebra H)
      (M' : VonNeumannAlgebra H') (τ : M.toStarSubalgebra → ℝ≥0∞)
      (τ' : M'.toStarSubalgebra → ℝ≥0∞) (hτ : IsNSFTrace M τ) (hτ' : IsNSFTrace M' τ')
      (Φ : FourierPair M τ M' τ' hτ.1 hτ'.1) (V : ℝ≥0) (D : LengthPVM M τ n V) (ρ : ℝ≥0)
      (B B' : domain τ'), Φ.IsBessel D s ρ B B' →
      ∃ K : M.toStarSubalgebra, Φ.Finv B = D.func (weightSymbol s ρ) * K ∧
        lorentzGauge τ K ((n / s).conjExponent : ℝ≥0∞) 1 ≤
          C * lorentzGauge τ' (B' : M'.toStarSubalgebra) ((n / s : ℝ≥0) : ℝ≥0∞) 1 := by
  intro n s hsn hns
  have hs0 : 0 < s := by
    rcases eq_or_ne s 0 with rfl | h
    · simp at hns
    · exact pos_iff_ne_zero.2 h
  have hr1 : 1 < n / s := (one_lt_div hs0).2 hsn
  have hr2 : n / s < 2 := (div_lt_iff₀ hs0).2 hns
  obtain ⟨C, hC⟩ := lorentz_hausdorffYoung.{u, v} (n / s) hr1 hr2
  refine ⟨2 ^ (s / 2 : ℝ) * C, fun H _ _ _ H' _ _ _ M M' τ τ' hτ hτ' Φ V D ρ B B' hB => ?_⟩
  -- the quotient of the two weights
  have hbase : ∀ x : ℝ≥0, (0 : ℝ) < 1 + (ρ * x : ℝ) ^ 2 := fun x => by positivity
  have hbd : ∀ x : ℝ≥0, |(1 + (ρ * x : ℝ)) ^ (s : ℝ) * (1 + (ρ * x : ℝ) ^ 2) ^ (-(s / 2 : ℝ))| ≤
      2 ^ (s / 2 : ℝ) := fun x => by
    have h := weight_cmp (δ := ρ) (t := x) (s := s) ρ.2 x.2 s.2
    rw [← mul_pow] at h
    rw [abs_of_nonneg (by positivity), Real.rpow_neg (hbase x).le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos (hbase x) _)]
    exact h
  let g : BoundedBorelFunction ℝ≥0 := BoundedBorelFunction.ofRealFunction
    (fun x => (1 + (ρ * x : ℝ)) ^ (s : ℝ) * (1 + (ρ * x : ℝ) ^ 2) ^ (-(s / 2 : ℝ)))
    (by fun_prop) ⟨2 ^ (s / 2 : ℝ), by positivity, hbd⟩
  have hsym : besselSymbol s ρ = weightSymbol s ρ * g := by
    ext x
    have hx : (0 : ℝ) < 1 + ρ * x := by positivity
    change besselSymbol s ρ x = weightSymbol s ρ x * g x
    simp only [besselSymbol, weightSymbol, g, BoundedBorelFunction.ofRealFunction_apply]
    rw [← Complex.ofReal_mul, ← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero,
      one_mul]
  have hfunc : D.func (besselSymbol s ρ) = D.func (weightSymbol s ρ) * D.func g :=
    Subtype.ext (by
      change D.pvm.integral _ = D.pvm.integral _ * D.pvm.integral _
      rw [hsym, map_mul])
  have hnorm : ‖D.func g‖ₑ ≤ ((2 ^ (s / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) := by
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    refine D.pvm.norm_integral_le (f := g) (by positivity) fun x => ?_
    simpa [g] using hbd x
  -- `λ(t; v k) ≤ ‖v‖ λ(t; k)`
  have hsing : ∀ t, singVal τ (D.func g * Φ.Finv B') t ≤
      ((2 ^ (s / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) * singVal τ (Φ.Finv B') t := fun t => by
    have hc0 : ((2 ^ (s / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.2 (NNReal.rpow_pos two_pos).ne'
    simp only [singVal, ENNReal.mul_iInf_of_ne hc0 ENNReal.coe_ne_top]
    refine iInf_mono fun e => iInf_mono fun _ => iInf_mono fun _ => ?_
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_left hnorm _)
    simp only [eNorm_eq_nnNorm]
    exact_mod_cast nnNorm_mul_le (D.func g) (Φ.Finv B' * e)
  have hmeas : ∀ c : M.toStarSubalgebra, MeasureTheory.AEStronglyMeasurable (singVal τ c)
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := fun c => by
    have hanti : Antitone (singVal τ c) := fun a b hab =>
      iInf_mono fun e => iInf_mono fun _ => iInf_mono' fun h =>
        ⟨h.trans (ENNReal.ofReal_le_ofReal hab), le_rfl⟩
    exact hanti.measurable.aestronglyMeasurable
  refine ⟨D.func g * Φ.Finv B', ?_, ?_⟩
  · rw [← mul_assoc, ← hfunc]
    exact hB
  · calc lorentzGauge τ (D.func g * Φ.Finv B') ((n / s).conjExponent : ℝ≥0∞) 1
        ≤ ((2 ^ (s / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) *
            lorentzGauge τ (Φ.Finv B') ((n / s).conjExponent : ℝ≥0∞) 1 := by
          rw [lorentzGauge, lorentzGauge, ← eLorentzNorm_const_mul_ennreal _ (hmeas _)]
          exact eLorentzNorm_mono_eNorm_ae (hmeas _) (.of_forall fun t => by simpa using hsing t)
      _ ≤ ((2 ^ (s / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) *
            (C * lorentzGauge τ' (B' : M'.toStarSubalgebra) ((n / s : ℝ≥0) : ℝ≥0∞) 1) := by
          gcongr
          exact hC H H' M M' τ τ' hτ hτ' Φ.Finv Φ.enorm_Finv_le (fun b => (Φ.gauge_Finv b).le) B'
      _ = _ := by rw [← mul_assoc, ← ENNReal.coe_mul]

end GSSpectral.Operator
