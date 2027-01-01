module

public import GSSpectral.External

/-!
# Spectral Littlewood–Paley inequalities over a concrete von Neumann algebra

Both Littlewood–Paley bounds in the column∩row norm, for `r ≥ 2`, for bounded elements and finitely
many bands, with constants independent of the number of bands.

* `trace_sqrt_mul_sqrt_le` — Hölder for positive elements, from `maximalErgodic_dual`;
* `capNorm_le_of_signSum_le`, `traceGauge_sum_le_capNorm` — the two bounds from bounded sign sums;
* `signSum_le_of_hasMikhlinCalculus` — bounded sign sums from the Mikhlin calculus;
* `littlewoodPaley_of_hasMikhlinCalculus` — the combination.

External axioms used: the two Khintchine inequalities and `maximalErgodic_dual`. The Mikhlin
calculus (`HasMikhlinCalculus`, blueprint `H:HM`) is a hypothesis.
-/

@[expose] public section

open scoped ENNReal NNReal
open TauCeti

namespace GSSpectral.Operator

universe u

/-- **Hölder's inequality for positive elements, up to a constant**: `τ(a^{1/2} b a^{1/2}) ≤
C ‖a‖_{p'} ‖b‖_p`. It is `maximalErgodic_dual` for the constant semigroup `T_t = id` and one
term. -/
theorem trace_sqrt_mul_sqrt_le :
    ∀ p : ℝ≥0, 1 < p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ a b : M.toStarSubalgebra, 0 ≤ a → 0 ≤ b →
      τ (CFC.sqrt a * b * CFC.sqrt a) ≤
        C * traceGauge τ p.conjExponent a * traceGauge τ p b := by
  intro p hp
  obtain ⟨C, hC⟩ := maximalErgodic_dual.{u} p hp
  refine ⟨C, fun H _ _ _ M τ hτ a b ha hb => ?_⟩
  have hT : IsJXSemigroup M τ (fun _ => LinearMap.id) := by
    refine ⟨rfl, fun _ _ => rfl, fun _ _ => le_rfl, fun _ _ h => h, fun _ _ _ => le_rfl, ?_,
      fun x => continuous_const⟩
    intro t x y hx hy _ _
    have hsx : star (CFC.sqrt x) = CFC.sqrt x := (CFC.sqrt_nonneg x).isSelfAdjoint
    have hsy : star (CFC.sqrt y) = CFC.sqrt y := (CFC.sqrt_nonneg y).isSelfAdjoint
    have h := hτ.1.map_star_mul_self (CFC.sqrt y * CFC.sqrt x)
    simp only [star_mul, hsx, hsy] at h
    have e1 : CFC.sqrt x * CFC.sqrt y * (CFC.sqrt y * CFC.sqrt x) =
        CFC.sqrt x * y * CFC.sqrt x := by
      rw [mul_assoc, ← mul_assoc (CFC.sqrt y), CFC.sqrt_mul_sqrt_self y hy, mul_assoc]
    have e2 : CFC.sqrt y * CFC.sqrt x * (CFC.sqrt x * CFC.sqrt y) =
        CFC.sqrt y * x * CFC.sqrt y := by
      rw [mul_assoc, ← mul_assoc (CFC.sqrt x), CFC.sqrt_mul_sqrt_self x hx, mul_assoc]
    rw [e1, e2] at h
    simpa using h
  simpa using hC H M τ (fun _ => LinearMap.id) hτ hT 1 (fun _ => a) (fun _ => 0) b
    (fun _ => ha) hb

/-- **Upper Littlewood–Paley step** (blueprint `T:LPup` (i), (ii), concrete form): a uniform bound
on all sign sums bounds the column∩row norm, by the Khintchine inequality. -/
theorem capNorm_le_of_signSum_le :
    ∀ r : ℝ≥0, 2 ≤ r → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (n : ℕ) (z : Fin n → M.toStarSubalgebra) (B : ℝ≥0∞),
      (∀ i, traceGauge τ r (z i) < ∞) →
      (∀ ε : Fin n → Bool, traceGauge τ r (∑ i, (if ε i then (1 : ℂ) else -1) • z i) ≤ B) →
      capNorm τ r z ≤ C * B := by
  intro r hr
  obtain ⟨C, hC⟩ := khintchine_capNorm_le_radMoment.{u} r hr
  refine ⟨C, fun H _ _ _ M τ hτ n z B hz hB => (hC H M τ hτ n z hz).trans ?_⟩
  have hr0 : (0 : ℝ) < r := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  gcongr
  unfold radMoment
  have h2 : (2 ^ n : ℝ≥0∞) ≠ 0 := by positivity
  have h2' : (2 ^ n : ℝ≥0∞) ≠ ∞ := by finiteness
  calc _ ≤ ((∑ _ε : Fin n → Bool, B ^ (r : ℝ)) / 2 ^ n) ^ (r : ℝ)⁻¹ := by
        gcongr with ε _
        exact hB ε
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm,
          ENNReal.mul_div_cancel_right h2 h2', ENNReal.rpow_rpow_inv hr0.ne']

/-- **Lower Littlewood–Paley step** (blueprint `T:LPlowdir` (ii), concrete and truncated): if the
sign sums of the `Θ i` are bounded by `K` on `L^r` and `Θ i (w i) = w i`, then the sum of the `w i`
is controlled by their column∩row norm. The sum is the mean over the signs of
`∑ εₖ Θₖ (∑ εⱼ wⱼ)`; Minkowski's inequality is replaced by Hölder's, tested against `|z|^{r-2}`. -/
theorem traceGauge_sum_le_capNorm :
    ∀ r : ℝ≥0, 2 ≤ r → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (n : ℕ) (Θ : Fin n → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (K : ℝ≥0)
        (w : Fin n → M.toStarSubalgebra),
      (∀ (ε : Fin n → Bool) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ r (∑ i, (if ε i then (1 : ℂ) else -1) • Θ i x) ≤ K * traceGauge τ r x) →
      (∀ i, traceGauge τ 2 (w i) < ∞) → (∀ i, Θ i (w i) = w i) →
      traceGauge τ r (∑ i, w i) ≤ C * K * capNorm τ r w := by
  intro r hr
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  -- Hölder at `(t', t)`, `t = r / 2`; only used for `2 < r`
  obtain ⟨C₁, hC₁⟩ : ∃ C : ℝ≥0, 2 < r → ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ a b : M.toStarSubalgebra, 0 ≤ a → 0 ≤ b → τ (CFC.sqrt a * b * CFC.sqrt a) ≤
        C * traceGauge τ (r / 2).conjExponent a * traceGauge τ (r / 2) b := by
    by_cases h : 2 < r
    · obtain ⟨C, hC⟩ := trace_sqrt_mul_sqrt_le.{u} (r / 2)
        ((one_lt_div (by norm_num)).2 h)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  obtain ⟨C₂, hC₂⟩ := radMoment_le_khintchine_capNorm.{u} r hr
  refine ⟨(C₁ + 1) * C₂, fun H _ _ _ M τ hτ n Θ K w hΘ hw hΘw => ?_⟩
  have hL2 : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ ↔ x ∈ sqIntegrable τ := fun x => by
    rw [traceGauge_lt_top_iff (by norm_num), powIntegrable_two]
  have hLr : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ → traceGauge τ r x < ∞ := fun x hx =>
    (traceGauge_lt_top_iff (by positivity)).2 <| powIntegrable_mono
      hτ.1.map_nnreal_smul_of_nonneg hτ.1.mono (by norm_num) hr
      ((traceGauge_lt_top_iff (by norm_num)).1 hx)
  have hsumL2 : ∀ f : Fin n → M.toStarSubalgebra, (∀ i, traceGauge τ 2 (f i) < ∞) →
      traceGauge τ 2 (∑ i, f i) < ∞ := fun f hf =>
    (hL2 _).2 <| Finset.sum_induction f (· ∈ sqIntegrable τ)
      (fun _ _ => hτ.1.add_mem_sqIntegrable) hτ.1.zero_mem_sqIntegrable fun i _ => (hL2 _).1 (hf i)
  set z := ∑ i, w i with hz
  set W : (Fin n → Bool) → M.toStarSubalgebra :=
    fun ε => ∑ j, (if ε j then (1 : ℂ) else -1) • w j with hW
  set T : (Fin n → Bool) → M.toStarSubalgebra :=
    fun ε => ∑ k, (if ε k then (1 : ℂ) else -1) • Θ k (W ε) with hTdef
  have hWL2 : ∀ ε, traceGauge τ 2 (W ε) < ∞ := fun ε =>
    hsumL2 _ fun i => (hL2 _).2 (hτ.1.smul_mem_sqIntegrable _ ((hL2 _).1 (hw i)))
  -- orthogonality of the signs
  have horth : ∀ k j : Fin n, ∑ ε : Fin n → Bool,
      ((if ε k then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1)) =
        if j = k then (Fintype.card (Fin n → Bool) : ℂ) else 0 := by
    intro k j
    split_ifs with h
    · subst h
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) fun ε _ => by split_ifs <;> norm_num]
      simp
    · have hinv : Function.Involutive fun ε : Fin n → Bool => Function.update ε k (!ε k) :=
        fun ε => by ext i; by_cases hi : i = k <;> simp [Function.update, hi]
      let e : (Fin n → Bool) ≃ (Fin n → Bool) := Function.Involutive.toPerm _ hinv
      have h2 := Equiv.sum_comp e fun ε : Fin n → Bool =>
        ((if ε k then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1))
      have h3 : ∀ ε : Fin n → Bool, ((if e ε k then (1 : ℂ) else -1) *
          (if e ε j then (1 : ℂ) else -1)) =
          -((if ε k then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1)) := by
        intro ε
        have a1 : e ε k = !ε k := by
          change Function.update ε k (!ε k) k = !ε k
          simp
        have a2 : e ε j = ε j := by
          change Function.update ε k (!ε k) j = ε j
          simp [h]
        rw [a1, a2]; cases ε k <;> cases ε j <;> norm_num
      simp only [h3, Finset.sum_neg_distrib] at h2
      exact self_eq_neg.1 h2.symm
  -- randomization: `z` is the mean of the `T ε`
  have hT : ∑ ε, T ε = Fintype.card (Fin n → Bool) • z := by
    calc _ = ∑ k, ∑ j, (∑ ε : Fin n → Bool,
          ((if ε k then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1))) • Θ k (w j) := by
          simp only [hTdef, hW, map_sum, map_smul, Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := by
          simp only [horth, ite_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true, hΘw, hz, Finset.smul_sum, Nat.cast_smul_eq_nsmul]
  -- `z* z` is at most the mean of the `T ε* T ε`, after compression by `c` and the trace
  have hvar : ∀ c : M.toStarSubalgebra, star c = c →
      (Fintype.card (Fin n → Bool) : ℝ≥0∞) * τ (c * (star z * z) * c) ≤
        ∑ ε, τ (c * (star (T ε) * T ε) * c) := by
    intro c hc
    have pos : ∀ y : M.toStarSubalgebra, 0 ≤ c * (star y * y) * c := fun y => by
      have := star_mul_self_nonneg (y * c)
      rwa [star_mul, hc, mul_assoc, ← mul_assoc (star y), ← mul_assoc] at this
    have hid : ∑ ε, c * (star (T ε) * T ε) * c =
        ∑ ε, c * (star (T ε - z) * (T ε - z)) * c +
          ∑ _ε : Fin n → Bool, c * (star z * z) * c := by
      have h1 : ∑ ε, star (T ε) = Fintype.card (Fin n → Bool) • star z := by
        rw [← star_sum, hT, star_nsmul]
      simp only [← Finset.sum_mul, ← Finset.mul_sum, ← add_mul]
      congr 2
      simp only [star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hT, h1, Finset.sum_const, Finset.card_univ, smul_mul_assoc,
        mul_smul_comm]
      abel
    calc _ = τ (∑ _ε : Fin n → Bool, c * (star z * z) * c) := by
          rw [hτ.1.map_sum_of_nonneg _ fun _ _ => pos z]; simp
      _ ≤ τ (∑ ε, c * (star (T ε) * T ε) * c) := by
          refine hτ.1.mono (Finset.sum_nonneg fun _ _ => pos z) ?_
          rw [hid]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun ε _ => pos _)
      _ = _ := hτ.1.map_sum_of_nonneg _ fun ε _ => pos _
  -- Minkowski up to a constant, in quadratic form
  have hmink : (Fintype.card (Fin n → Bool) : ℝ≥0∞) * traceGauge τ r z ^ (2 : ℝ) ≤
      (C₁ + 1 : ℝ≥0) * ∑ ε, traceGauge τ r (T ε) ^ (2 : ℝ) := by
    rcases hr.eq_or_lt with h2 | h2
    · subst h2
      have h := hvar 1 (star_one _)
      simp only [one_mul, mul_one] at h
      have hg2 : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x ^ (2 : ℝ) = τ (star x * x) :=
        fun x => by rw [traceGauge_two, ENNReal.rpow_inv_rpow two_ne_zero]
      simp only [hg2]
      exact h.trans (le_mul_of_one_le_left zero_le (by simp))
    have hr2 : (2 : ℝ) < r := by exact_mod_cast h2
    have hr20 : (r : ℝ) - 2 ≠ 0 := by linarith
    set X := τ (CFC.abs z ^ r) with hX
    have hXt : X < ∞ := mem_powIntegrable.1 <|
      (traceGauge_lt_top_iff (by positivity)).1 (hLr z (hsumL2 w hw))
    have hsub : ((r - 2 : ℝ≥0) : ℝ) = r - 2 := NNReal.coe_sub hr
    have hconj : ((r / 2).conjExponent : ℝ) = r / (r - 2) := by
      rw [NNReal.conjExponent, NNReal.coe_div,
        NNReal.coe_sub ((one_lt_div (by norm_num)).2 h2).le]
      push_cast
      field_simp
    -- the test operator is `|z| ^ (r - 2)`
    have hb : traceGauge τ (r / 2).conjExponent (CFC.abs z ^ (r - 2)) =
        X ^ (((r : ℝ) - 2) / r) := by
      have e : (r - 2) * (r / 2).conjExponent = r := by
        rw [← NNReal.coe_inj, NNReal.coe_mul, hconj, hsub]
        field_simp
      rw [traceGauge_def, CFC.abs_of_nonneg _ CFC.nnrpow_nonneg, CFC.nnrpow_nnrpow, e, hconj,
        inv_div]
    have ha : ∀ ε, traceGauge τ (r / 2) (star (T ε) * T ε) =
        traceGauge τ r (T ε) ^ (2 : ℝ) := by
      intro ε
      rw [traceGauge_def, traceGauge_def, CFC.abs_of_nonneg _ (star_mul_self_nonneg _),
        ← CFC.abs_nnrpow_two_mul, mul_div_cancel₀ _ (two_ne_zero), ← ENNReal.rpow_mul]
      congr 1
      push_cast
      field_simp
    have hcomp : CFC.sqrt (CFC.abs z ^ (r - 2)) * (star z * z) * CFC.sqrt (CFC.abs z ^ (r - 2)) =
        CFC.abs z ^ r := by
      have hpos : 0 < (r - 2) * (1 / 2) := mul_pos (tsub_pos_of_lt h2) (by norm_num)
      rw [CFC.sqrt_eq_nnrpow, CFC.nnrpow_nnrpow, ← CFC.abs_nnrpow_two,
        ← CFC.nnrpow_add hpos two_pos, ← CFC.nnrpow_add (by positivity) hpos]
      congr 1
      rw [← NNReal.coe_inj]
      push_cast [hsub]
      ring
    have hg : traceGauge τ r z ^ (2 : ℝ) = X ^ ((2 : ℝ) / r) := by
      rw [traceGauge_def, ← ENNReal.rpow_mul, ← hX]; congr 1; ring
    rcases eq_or_ne X 0 with h0 | h0
    · rw [hg, h0, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
      exact zero_le
    have hsum : (Fintype.card (Fin n → Bool) : ℝ≥0∞) * X ≤
        (C₁ * ∑ ε, traceGauge τ r (T ε) ^ (2 : ℝ)) * X ^ (((r : ℝ) - 2) / r) := by
      have h := hvar _ (CFC.sqrt_nonneg (CFC.abs z ^ (r - 2))).isSelfAdjoint
      rw [hcomp] at h
      refine h.trans ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun ε _ => ?_
      refine (hC₁ h2 H M τ hτ _ _ CFC.nnrpow_nonneg (star_mul_self_nonneg _)).trans_eq ?_
      rw [hb, ha]; ring
    have hsplit : X = X ^ ((2 : ℝ) / r) * X ^ (((r : ℝ) - 2) / r) := by
      rw [← ENNReal.rpow_add _ _ h0 hXt.ne, ← add_div, add_sub_cancel, div_self (by linarith),
        ENNReal.rpow_one]
    have hne0 : X ^ (((r : ℝ) - 2) / r) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, h0, hXt.ne]
    have hnet : X ^ (((r : ℝ) - 2) / r) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by linarith) (by linarith)) hXt.ne
    nth_rewrite 1 [hsplit] at hsum
    rw [← mul_assoc] at hsum
    rw [hg]
    refine ((ENNReal.mul_le_mul_iff_left hne0 hnet).1 hsum).trans ?_
    gcongr
    exact le_self_add
  -- power mean over the signs
  have hN0 : (Fintype.card (Fin n → Bool) : ℝ≥0∞) ≠ 0 := by simp
  have hNt : (Fintype.card (Fin n → Bool) : ℝ≥0∞) ≠ ∞ := by simp
  have hcard : (Fintype.card (Fin n → Bool) : ℝ≥0∞) = 2 ^ n := by simp
  have hmean : (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ * ∑ ε, traceGauge τ r (W ε) ^ (2 : ℝ) ≤
      radMoment τ r w ^ (2 : ℝ) := by
    have h := ENNReal.rpow_arith_mean_le_arith_mean_rpow Finset.univ
      (fun _ : Fin n → Bool => (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹)
      (fun ε => traceGauge τ r (W ε) ^ (2 : ℝ))
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel hN0 hNt])
      (p := (r : ℝ) / 2) (by linarith)
    simp only [← ENNReal.rpow_mul, mul_div_cancel₀ (r : ℝ) (two_ne_zero' ℝ),
      ← Finset.mul_sum] at h
    have h' := ENNReal.rpow_le_rpow h (z := 2 / (r : ℝ)) (by positivity)
    rw [← ENNReal.rpow_mul, div_mul_div_cancel₀ (two_ne_zero' ℝ), div_self hr0.ne',
      ENNReal.rpow_one] at h'
    refine h'.trans_eq ?_
    rw [radMoment, ← ENNReal.rpow_mul, ← hcard, ENNReal.div_eq_inv_mul, inv_mul_eq_div]
  have hsq : traceGauge τ r z ^ (2 : ℝ) ≤
      (((C₁ + 1 : ℝ≥0) : ℝ≥0∞) * K * radMoment τ r w) ^ (2 : ℝ) := by
    calc traceGauge τ r z ^ (2 : ℝ)
        = (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ *
            (Fintype.card (Fin n → Bool) * traceGauge τ r z ^ (2 : ℝ)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul]
      _ ≤ (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ * ((C₁ + 1 : ℝ≥0) *
            ∑ ε, (K * traceGauge τ r (W ε)) ^ (2 : ℝ)) := by
          refine mul_le_mul_right (hmink.trans ?_) _
          gcongr with ε _
          exact hΘ ε (W ε) (hWL2 ε)
      _ = (C₁ + 1 : ℝ≥0) * (K : ℝ≥0∞) ^ (2 : ℝ) * ((Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ *
            ∑ ε, traceGauge τ r (W ε) ^ (2 : ℝ)) := by
          simp only [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two (α := ℝ)), ← Finset.mul_sum]
          ring
      _ ≤ ((C₁ + 1 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) * (K : ℝ≥0∞) ^ (2 : ℝ) *
            radMoment τ r w ^ (2 : ℝ) := by
          gcongr
          exact ENNReal.le_rpow_self_of_one_le (by simp) one_le_two
      _ = _ := by simp only [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two (α := ℝ))]
  calc traceGauge τ r z ≤ ((C₁ + 1 : ℝ≥0) : ℝ≥0∞) * K * radMoment τ r w :=
        (ENNReal.rpow_le_rpow_iff two_pos).1 hsq
    _ ≤ ((C₁ + 1 : ℝ≥0) : ℝ≥0∞) * K * (C₂ * capNorm τ r w) := by
        gcongr
        exact hC₂ H M τ hτ n w fun i => hLr _ (hw i)
    _ = _ := by push_cast; ring

/-- **Sign sums from the Mikhlin calculus** (blueprint `L:HMMT`): for lacunary `κ` at most a fixed
number of the profiles `θ(λ / κᵢ)` are nonzero at each `λ`, so every sign sum has a Mikhlin norm
bounded independently of the signs and of the number of bands. -/
theorem signSum_le_of_hasMikhlinCalculus :
    ∀ (N : ℕ) (θ : ℝ → ℂ) (α β a : ℝ), 0 < α → 1 < a → ContDiff ℝ N θ →
      tsupport θ ⊆ Set.Icc α β → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (r CHM : ℝ≥0)
      (mult : (ℝ → ℂ) → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      HasMikhlinCalculus M τ r N CHM mult →
      ∀ (n : ℕ) (κ : Fin n → ℝ), (∀ i, 0 < κ i) → (∀ i j, i < j → a * κ i ≤ κ j) →
      (∀ (ε : Fin n → Bool) (z : M.toStarSubalgebra),
        mult (fun l => ∑ i, (if ε i then (1 : ℂ) else -1) * θ (l / κ i)) z =
          ∑ i, (if ε i then (1 : ℂ) else -1) • mult (fun l => θ (l / κ i)) z) →
      ∀ (ε : Fin n → Bool) (z : M.toStarSubalgebra), traceGauge τ 2 z < ∞ →
        traceGauge τ r (∑ i, (if ε i then (1 : ℂ) else -1) • mult (fun l => θ (l / κ i)) z) ≤
          C * CHM * traceGauge τ r z := by
  intro N θ α β a hα ha hθ hsupp
  have hcs : HasCompactSupport θ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport θ) hsupp
  -- the profiles `x ^ k * θ^(k) x` are bounded and vanish off `[α, β]`
  have hzero : ∀ k x, x ∉ Set.Icc α β → iteratedDeriv k θ x = 0 := fun k x hx => by
    by_contra h
    refine hx (hsupp (support_iteratedFDeriv_subset (𝕜 := ℝ) k ?_))
    intro h0
    exact h (by rw [iteratedDeriv_eq_iteratedFDeriv, h0]; rfl)
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, ∀ k ≤ N, ∀ x : ℝ, ‖(x : ℂ) ^ k * iteratedDeriv k θ x‖ ≤ A := by
    have h1 : ∀ k ≤ N, ∃ A : ℝ≥0, ∀ x : ℝ, ‖(x : ℂ) ^ k * iteratedDeriv k θ x‖ ≤ A := by
      intro k hk
      have hc : Continuous (iteratedDeriv k θ) :=
        hθ.continuous_iteratedDeriv k (by exact_mod_cast hk)
      have hs : HasCompactSupport fun x : ℝ => (x : ℂ) ^ k * iteratedDeriv k θ x :=
        (HasCompactSupport.intro isCompact_Icc fun x hx => hzero k x hx).mul_left
      obtain ⟨A, hA⟩ := hs.exists_bound_of_continuous (by fun_prop)
      exact ⟨A.toNNReal, fun x => (hA x).trans (Real.le_coe_toNNReal A)⟩
    choose! A hA using h1
    exact ⟨∑ k ∈ Finset.range (N + 1), A k, fun k hk x => (hA k hk x).trans <| by
      exact_mod_cast Finset.single_le_sum (f := A) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (β / α) ha
  refine ⟨m * A, fun H _ _ _ M τ r CHM mult hHM n κ hκ hlac hlin ε z hz => ?_⟩
  -- lacunarity over several steps
  have hpow : ∀ (d : ℕ) (i j : Fin n), (i : ℕ) + d = j → a ^ d * κ i ≤ κ j := by
    intro d
    induction d with
    | zero => intro i j h; rw [Fin.ext (by simpa using h) (a := i) (b := j)]; simp
    | succ d ih =>
      intro i j h
      have hj : (i : ℕ) + d < n := by have := j.2; omega
      have h1 := ih i ⟨i + d, hj⟩ rfl
      have h2 := hlac ⟨i + d, hj⟩ j (Fin.lt_def.2 (by simp; omega))
      calc a ^ (d + 1) * κ i = a * (a ^ d * κ i) := by ring
        _ ≤ a * κ ⟨i + d, hj⟩ := by gcongr
        _ ≤ κ j := h2
  -- at most `m` bands are active at a point
  have hcard : ∀ l : ℝ, 0 < l →
      (Finset.univ.filter fun i => l / κ i ∈ Set.Icc α β).card ≤ m := by
    intro l hl
    set F := Finset.univ.filter fun i => l / κ i ∈ Set.Icc α β with hF
    rcases F.eq_empty_or_nonempty with h | h
    · simp [h]
    have hi := (Finset.mem_filter.1 (F.min'_mem h)).2
    have hj := (Finset.mem_filter.1 (F.max'_mem h)).2
    set i := F.min' h
    set j := F.max' h
    have hij : i ≤ j := F.min'_le _ (F.max'_mem h)
    have hlt : (j : ℕ) < i + m := by
      by_contra hcon
      push Not at hcon
      have hij' : (i : ℕ) ≤ j := hij
      have h1 := hpow (j - i) i j (by omega)
      have h2 : a ^ m ≤ a ^ ((j : ℕ) - i) := pow_le_pow_right₀ ha.le (by omega)
      have h3 : l ≤ β * κ i := (div_le_iff₀ (hκ i)).1 hi.2
      have h4 : α * κ j ≤ l := (le_div_iff₀ (hκ j)).1 hj.1
      have h5 : β < a ^ m * α := (div_lt_iff₀ hα).1 hm
      have h6 : a ^ m * κ i ≤ κ j := (mul_le_mul_of_nonneg_right h2 (hκ i).le).trans h1
      nlinarith [hκ i, mul_le_mul_of_nonneg_left h6 hα.le, mul_lt_mul_of_pos_right h5 (hκ i)]
    calc F.card ≤ (Finset.Icc i j).card := Finset.card_le_card fun x hx =>
          Finset.mem_Icc.2 ⟨F.min'_le x hx, F.le_max' x hx⟩
      _ = j + 1 - i := Fin.card_Icc i j
      _ ≤ m := by omega
  set μ : ℝ → ℂ := fun l => ∑ i, (if ε i then (1 : ℂ) else -1) * θ (l / κ i) with hμ
  have hterm : ∀ i, ContDiff ℝ N fun l : ℝ => (if ε i then (1 : ℂ) else -1) * θ (l / κ i) :=
    fun i => contDiff_const.mul (hθ.comp (contDiff_id.div_const _))
  have hmik : mikNorm N μ ≤ (m * A : ℝ≥0) := by
    refine iSup_le fun k => iSup_le fun hk => iSup_le fun l => iSup_le fun hl => ?_
    have hkN : (k : WithTop ℕ∞) ≤ N := by exact_mod_cast hk
    have hder : (l : ℂ) ^ k * iteratedDerivWithin k μ (Set.Ioi 0) l =
        ∑ i, (if ε i then (1 : ℂ) else -1) *
          (((l / κ i : ℝ) : ℂ) ^ k * iteratedDeriv k θ (l / κ i)) := by
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hl, hμ,
        iteratedDeriv_fun_sum fun i _ => ((hterm i).of_le hkN).contDiffAt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : (fun l : ℝ => (if ε i then (1 : ℂ) else -1) * θ (l / κ i)) =
          fun l => (if ε i then (1 : ℂ) else -1) * θ ((κ i)⁻¹ * l) := by
        funext x; rw [div_eq_inv_mul]
      rw [e, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_smul (hθ.of_le hkN)]
      simp only [div_eq_inv_mul, Complex.real_smul]
      push_cast
      ring
    rw [hder, ← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
    calc _ ≤ ∑ i, if l / κ i ∈ Set.Icc α β then (A : ℝ) else 0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          split_ifs with h1 h2 h2
          · simpa using hA k hk (l / κ i)
          · simp [hzero k _ h2]
          · simpa using hA k hk (l / κ i)
          · simp [hzero k _ h2]
      _ = (Finset.univ.filter fun i => l / κ i ∈ Set.Icc α β).card * (A : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (A : ℝ) := by gcongr; exact hcard l hl
      _ = _ := by simp
  rw [← hlin ε z]
  calc _ ≤ CHM * mikNorm N μ * traceGauge τ r z :=
        hHM μ z (ContDiff.sum fun i _ => hterm i).contDiffOn hz
    _ ≤ CHM * (m * A : ℝ≥0) * traceGauge τ r z := by gcongr
    _ = _ := by rw [mul_comm (CHM : ℝ≥0∞)]

/-- **Spectral Littlewood–Paley inequalities**, `r ≥ 2` (blueprint `C:LPsg`, truncated form for
bounded elements). The bands are `Θᵢ = θ(L / κᵢ)`, given by the action `mult` with the Mikhlin
calculus at `r`; the pieces `Ψᵢ` satisfy the reproducing identity `Θᵢ Ψᵢ = Ψᵢ` on `L²`. The constant
does not depend on the algebra or on the number of bands. -/
theorem littlewoodPaley_of_hasMikhlinCalculus :
    ∀ r : ℝ≥0, 2 ≤ r → ∀ (N : ℕ) (θ : ℝ → ℂ) (α β a : ℝ), 0 < α → 1 < a → ContDiff ℝ N θ →
      tsupport θ ⊆ Set.Icc α β → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (CHM : ℝ≥0)
      (mult : (ℝ → ℂ) → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsNSFTrace M τ → HasMikhlinCalculus M τ r N CHM mult →
      ∀ (n : ℕ) (κ : Fin n → ℝ) (Ψ : Fin n → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      (∀ i, 0 < κ i) → (∀ i j, i < j → a * κ i ≤ κ j) →
      (∀ (ε : Fin n → Bool) (z : M.toStarSubalgebra),
        mult (fun l => ∑ i, (if ε i then (1 : ℂ) else -1) * θ (l / κ i)) z =
          ∑ i, (if ε i then (1 : ℂ) else -1) • mult (fun l => θ (l / κ i)) z) →
      (∀ i z, traceGauge τ 2 z < ∞ → traceGauge τ 2 (mult (fun l => θ (l / κ i)) z) < ∞) →
      (∀ i z, traceGauge τ 2 z < ∞ → traceGauge τ 2 (Ψ i z) < ∞) →
      (∀ i z, traceGauge τ 2 z < ∞ → mult (fun l => θ (l / κ i)) (Ψ i z) = Ψ i z) →
      ∀ z : M.toStarSubalgebra, traceGauge τ 2 z < ∞ →
        capNorm τ r (fun i => mult (fun l => θ (l / κ i)) z) ≤ C * CHM * traceGauge τ r z ∧
        traceGauge τ r (∑ i, Ψ i z) ≤ C * CHM * capNorm τ r (fun i => Ψ i z) := by
  intro r hr N θ α β a hα ha hθ hsupp
  obtain ⟨C₁, hC₁⟩ := capNorm_le_of_signSum_le.{u} r hr
  obtain ⟨C₂, hC₂⟩ := traceGauge_sum_le_capNorm.{u} r hr
  obtain ⟨C₃, hC₃⟩ := signSum_le_of_hasMikhlinCalculus.{u} N θ α β a hα ha hθ hsupp
  refine ⟨(C₁ + C₂) * C₃,
    fun H _ _ _ M τ CHM mult hτ hHM n κ Ψ hκ hlac hlin hΘ2 hΨ2 hrepro z hz => ?_⟩
  have hsign := hC₃ H M τ r CHM mult hHM n κ hκ hlac hlin
  have hLr : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ → traceGauge τ r x < ∞ := fun x hx =>
    (traceGauge_lt_top_iff (two_pos.trans_le hr)).2 <| powIntegrable_mono
      hτ.1.map_nnreal_smul_of_nonneg hτ.1.mono two_pos hr ((traceGauge_lt_top_iff two_pos).1 hx)
  constructor
  · calc _ ≤ C₁ * (C₃ * CHM * traceGauge τ r z) :=
          hC₁ H M τ hτ n _ _ (fun i => hLr _ (hΘ2 i z hz)) fun ε => hsign ε z hz
      _ = (C₁ * C₃ : ℝ≥0) * CHM * traceGauge τ r z := by push_cast; ring
      _ ≤ _ := by gcongr; exact le_self_add
  · calc _ ≤ C₂ * (C₃ * CHM : ℝ≥0) * capNorm τ r (fun i => Ψ i z) :=
          hC₂ H M τ hτ n (fun i => mult fun l => θ (l / κ i)) (C₃ * CHM) (fun i => Ψ i z)
            (fun ε x hx => by simpa using hsign ε x hx) (fun i => hΨ2 i z hz)
            fun i => hrepro i z hz
      _ = (C₂ * C₃ : ℝ≥0) * CHM * capNorm τ r (fun i => Ψ i z) := by push_cast; ring
      _ ≤ _ := by gcongr; exact le_add_self

end GSSpectral.Operator
