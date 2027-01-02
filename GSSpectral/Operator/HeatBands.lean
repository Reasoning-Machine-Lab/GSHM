import GSSpectral.Operator.LpBound
import TauCeti.Analysis.CStarAlgebra.Trace.GNS.Basic

/-!
# The `L^p` bound by martingale transforms

Heat bands `D_k = T_{4^k} - T_{4^{k+1}}` of a symmetric semigroup replace the smooth spectral bands;
no Mikhlin calculus is used. Bounded elements, finitely many bands; no constant depends on their
number, on the algebra or on the semigroup.

* `heatBand_signSum_le_of_finite` — signed sums of heat bands, finite trace;
* `traceGauge_sum_le` — triangle inequality up to a constant, `2 ≤ p`;
* `traceGauge_sum_apply_le_capNorm` — synthesis from square functions, `2 ≤ p`;
* `semigroup_gns` — the semigroup acts on `L²(M, τ)` by symmetric contractions;
* `heatBand_multiplier_le_of_two_lt`, `heatBand_multiplier_le_of_lt_two` — the bound for an
  operator `A` commuting with the semigroup, for `2 < p` and `1 < p < 2`.

In the last two theorems the sign bound, the `L²` bound of `A` and the one-scale bounds are
hypotheses. The sign bound is proved here only for a finite trace.
-/



open scoped ENNReal NNReal ComplexOrder CStarAlgebra InnerProductSpace ComplexStarModule
open TauCeti Filter Topology

namespace GSSpectral.Operator

universe u

/-- Signed sums of heat bands are bounded on `L^p`, `1 < p < ∞`, for a finite trace. -/
theorem heatBand_signSum_le_of_finite :
    ∀ p : ℝ≥0, 1 < p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsNSFTrace M τ → τ 1 < ∞ → IsJXSemigroup M τ T → (∀ t, T t 1 = 1) →
      (∀ t, ∃ Φ : M.toStarSubalgebra →CP M.toStarSubalgebra, ∀ x, Φ x = T t x) →
      ∀ (k₀ : ℤ) (n : ℕ) (ε : Fin n → Bool) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
      traceGauge τ p (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) •
        (T (4 ^ (k₀ + i)) x - T (4 ^ (k₀ + i + 1)) x)) ≤ C * traceGauge τ p x := by
  intro p hp
  obtain ⟨C, hC⟩ := martingaleTransform_le.{u} p hp
  refine ⟨C * C, fun H _ _ _ M τ T hτ h1 hT hT1 hCP k₀ n ε x _ => ?_⟩
  obtain ⟨K, _, _, _, N, τN, π, E, P, hN, hπ, hE, hchain, hP, hdil⟩ :=
    finiteTrace_rotaDilation.{u} H M τ T hτ h1 hT hT1 hCP (4 ^ k₀) (by positivity) (4 ^ n)
  -- `π` preserves the gauges
  have hgauge : ∀ y, traceGauge τN p (π y) = traceGauge τ p y := by
    intro y
    have hcont : Continuous π := map_continuous π
    have habs : π (CFC.abs y) = CFC.abs (π y) := by
      rw [CFC.abs, CFC.abs, ← map_star, ← map_mul]
      exact NonUnitalStarAlgHomClass.map_cfcₙ (S := ℂ) π NNReal.sqrt (star y * y)
        (hφ := hcont) (ha := star_mul_self_nonneg y)
        (hφa := by rw [map_mul, map_star]; exact star_mul_self_nonneg (π y))
    have hpow : π (CFC.abs y ^ p) = CFC.abs (π y) ^ p := by
      rw [← habs]
      exact NonUnitalStarAlgHomClass.map_cfcₙ (S := ℂ) π (NNReal.nnrpow · p) (CFC.abs y)
        (hf₀ := NNReal.zero_rpow (by exact_mod_cast (zero_lt_one.trans hp).ne'))
        (hφ := hcont) (ha := CFC.abs_nonneg y) (hφa := by rw [habs]; exact CFC.abs_nonneg (π y))
    rw [traceGauge_def, traceGauge_def, ← hpow, hπ _ CFC.nnrpow_nonneg]
  have hN1 : τN 1 < ∞ := by
    rw [← map_one π, hπ 1 zero_le_one]
    exact h1
  -- the powers `4 ^ i` of the time step `4 ^ k₀`
  have htime : ∀ i ≤ n, ∀ y, π (T (4 ^ (k₀ + i)) y) = P (E (4 ^ i) (π y)) := by
    intro i hi y
    rw [← hdil (4 ^ i) (Nat.one_le_pow _ _ (by norm_num))
      (Nat.pow_le_pow_right (by norm_num) hi) y, zpow_add₀ (by norm_num), mul_comm]
    norm_cast
  let c : ℕ → ℂ := fun i => if h : i < n then (if ε ⟨i, h⟩ then 1 else -1) else 0
  have hsum : π (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) •
      (T (4 ^ (k₀ + i)) x - T (4 ^ (k₀ + i + 1)) x)) =
      P (∑ i ∈ Finset.range n, c i • (E (4 ^ i) (π x) - E (4 ^ (i + 1)) (π x)) +
        c n • E (4 ^ n) (π x)) := by
    have hcn : c n = 0 := by simp [c]
    rw [hcn, zero_smul, add_zero, Finset.sum_range, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := htime (i + 1) i.2 x
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at h2
    rw [map_smul, map_smul, map_sub, map_sub, htime i i.2.le x, h2]
    simp [c]
  -- the last expectation `P`, then the martingale transform
  have hPle : ∀ y, traceGauge τN p (P y) ≤ C * traceGauge τN p y := fun y => by
    have hPP : P.comp P = P := by
      ext1 z
      simpa [hP.map_one] using hP.bimodule z 1 1
    simpa using hC K N τN hN hN1 (fun _ => P) (fun _ => hP) (fun _ _ _ => hPP) 0 (fun _ => 1)
      (by simp) y
  rw [← hgauge, hsum, ← hgauge x, ENNReal.coe_mul, mul_assoc]
  refine (hPle _).trans ?_
  gcongr
  exact hC K N τN hN hN1 (fun i => E (4 ^ i)) (fun i => hE _)
    (fun j k hjk => hchain _ _ (Nat.pow_le_pow_right (by norm_num) hjk)) n c
    (fun i => by simp only [c]; split_ifs <;> simp) (π x)

/-- Triangle inequality in `L^p`, `p ≥ 2`, up to a constant independent of the number of terms. -/
theorem traceGauge_sum_le :
    ∀ p : ℝ≥0, 2 ≤ p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ {ι : Type} (s : Finset ι) (y : ι → M.toStarSubalgebra),
      traceGauge τ p (∑ i ∈ s, y i) ≤ C * ∑ i ∈ s, traceGauge τ p (y i) := by
  intro p hp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp0' : 0 < p := by exact_mod_cast hp0
  -- Hölder at the exponent `p / 2`; only used for `2 < p`
  obtain ⟨C₁, hC₁⟩ : ∃ C : ℝ≥0, 2 < p → ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ a b : M.toStarSubalgebra, 0 ≤ a → 0 ≤ b → τ (CFC.sqrt a * b * CFC.sqrt a) ≤
        C * traceGauge τ (p / 2).conjExponent a * traceGauge τ (p / 2) b := by
    by_cases h : 2 < p
    · obtain ⟨C, hC⟩ := trace_sqrt_mul_sqrt_le.{u} (p / 2) ((one_lt_div (by norm_num)).2 h)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  refine ⟨C₁ + 1, fun H _ _ _ M τ hτ ι s y => ?_⟩
  -- a finite sum of elements with finite gauge has finite gauge, by singular values
  have hadd : ∀ a b : M.toStarSubalgebra, traceGauge τ p a < ∞ → traceGauge τ p b < ∞ →
      traceGauge τ p (a + b) < ∞ := by
    intro a b ha hb
    rw [traceGauge_lt_top_iff hp0', mem_powIntegrable,
      ← lintegral_singVal_rpow H M τ hτ p hp0'] at ha hb ⊢
    have hanti : ∀ c : M.toStarSubalgebra, Antitone (singVal τ c) := fun c t t' htt =>
      iInf_mono fun e => iInf_mono fun _ =>
        iInf_mono' fun h => ⟨h.trans (ENNReal.ofReal_le_ofReal htt), le_rfl⟩
    have hmeas : ∀ c : M.toStarSubalgebra, Measurable fun t => singVal τ c t ^ (p : ℝ) :=
      fun c => (hanti c).measurable.pow_const _
    have hscale : ∀ c : M.toStarSubalgebra,
        ∫⁻ t in Set.Ioi (0 : ℝ), singVal τ c (2⁻¹ * t) ^ (p : ℝ) =
          2 * ∫⁻ t in Set.Ioi (0 : ℝ), singVal τ c t ^ (p : ℝ) := by
      intro c
      have h := MeasureTheory.setLIntegral_map (μ := MeasureTheory.volume)
        (measurableSet_Ioi (a := (0 : ℝ))) (hmeas c) (measurable_const_mul (2⁻¹ : ℝ))
      have hpre : (fun t : ℝ => 2⁻¹ * t) ⁻¹' Set.Ioi 0 = Set.Ioi 0 := by
        ext t; simp
      rw [Real.map_volume_mul_left (by norm_num), MeasureTheory.Measure.restrict_smul,
        MeasureTheory.lintegral_smul_measure, hpre] at h
      rw [← h]
      simp
    have hmeas2 : ∀ c : M.toStarSubalgebra,
        Measurable fun t => singVal τ c (2⁻¹ * t) ^ (p : ℝ) :=
      fun c => (hmeas c).comp (measurable_const_mul _)
    calc ∫⁻ t in Set.Ioi (0 : ℝ), singVal τ (a + b) t ^ (p : ℝ)
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), 2 ^ ((p : ℝ) - 1) *
            (singVal τ a (2⁻¹ * t) ^ (p : ℝ) + singVal τ b (2⁻¹ * t) ^ (p : ℝ)) := by
          refine MeasureTheory.setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          have ht' : 0 < 2⁻¹ * t := mul_pos (by norm_num) ht
          have h := singVal_add_le H M τ hτ a b _ _ ht' ht'
          rw [← two_mul, mul_inv_cancel_left₀ two_ne_zero] at h
          exact (ENNReal.rpow_le_rpow h hp0.le).trans
            (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith))
      _ = 2 ^ ((p : ℝ) - 1) * ((2 * ∫⁻ t in Set.Ioi (0 : ℝ), singVal τ a t ^ (p : ℝ)) +
            2 * ∫⁻ t in Set.Ioi (0 : ℝ), singVal τ b t ^ (p : ℝ)) := by
          rw [MeasureTheory.lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
            MeasureTheory.lintegral_add_left (hmeas2 a), hscale, hscale]
      _ < ∞ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp))
          (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top ha,
            ENNReal.mul_lt_top ENNReal.ofNat_lt_top hb⟩)
  by_cases hfin : ∀ i ∈ s, traceGauge τ p (y i) < ∞
  swap
  · push Not at hfin
    obtain ⟨i, hi, hi'⟩ := hfin
    rw [ENNReal.sum_eq_top.2 ⟨i, hi, top_le_iff.1 hi'⟩, ENNReal.mul_top (by simp)]
    exact le_top
  have hg0 : traceGauge τ p (0 : M.toStarSubalgebra) = 0 := traceGauge_zero hτ.1.map_zero hp0'
  set z := ∑ i ∈ s, y i with hz
  have hzfin : traceGauge τ p z < ∞ :=
    Finset.sum_induction y (fun c => traceGauge τ p c < ∞) hadd
      (by rw [hg0]; exact ENNReal.zero_lt_top) hfin
  -- the weights `m i = g i / G`, proportional to the gauges, and `y i = m i • v i`
  set g : ι → ℝ≥0 := fun i => (traceGauge τ p (y i)).toNNReal with hg
  have hgy : ∀ i ∈ s, traceGauge τ p (y i) = g i := fun i hi =>
    (ENNReal.coe_toNNReal (hfin i hi).ne).symm
  set G := ∑ i ∈ s, g i with hG
  have hGsum : ∑ i ∈ s, traceGauge τ p (y i) = G := by
    rw [Finset.sum_congr rfl hgy, hG]; push_cast; rfl
  have hy0 : ∀ i ∈ s, g i = 0 → y i = 0 := fun i hi h =>
    (traceGauge_eq_zero_iff hτ.1.map_zero hτ.2.1 hp0').1 (by rw [hgy i hi, h]; rfl)
  rw [hGsum]
  rcases eq_or_ne G 0 with hG0 | hG0
  · have : z = 0 := Finset.sum_eq_zero fun i hi => hy0 i hi (Finset.sum_eq_zero_iff.1 hG0 i hi)
    rw [this, hg0]
    exact zero_le
  let v : ι → M.toStarSubalgebra := fun i => ((G / g i : ℝ≥0) : ℝ) • y i
  let m : ι → ℝ≥0 := fun i => g i / G
  have hm1 : ∑ i ∈ s, m i = 1 := by
    simp only [m]
    rw [← Finset.sum_div, div_self hG0]
  have hvy : ∀ i ∈ s, (m i : ℝ) • v i = y i := by
    intro i hi
    rcases eq_or_ne (g i) 0 with h | h
    · simp [v, hy0 i hi h]
    · simp only [v, m, smul_smul]
      rw [← NNReal.coe_mul, div_mul_div_cancel₀ hG0, div_self h, NNReal.coe_one, one_smul]
  have hvg : ∀ i ∈ s, traceGauge τ p (v i) ≤ G := by
    intro i hi
    rcases eq_or_ne (g i) 0 with h | h
    · simp only [v, hy0 i hi h, smul_zero, hg0]
      exact zero_le
    · have e : v i = (((G / g i : ℝ≥0) : ℝ) : ℂ) • y i := (Complex.coe_smul _ _).symm
      rw [e, traceGauge_smul hτ.1.map_nnreal_smul_of_nonneg hp0', hgy i hi]
      have hn : ‖(((G / g i : ℝ≥0) : ℝ) : ℂ)‖ₑ = ((G / g i : ℝ≥0) : ℝ≥0∞) := by
        rw [eNorm_eq_nnNorm]
        congr 1
        ext
        rw [coe_nnNorm, Complex.norm_real, NNReal.norm_eq]
      rw [hn, ← ENNReal.coe_mul, div_mul_cancel₀ _ h]
  have hzv : ∑ i ∈ s, (m i : ℝ) • v i = z := Finset.sum_congr rfl hvy
  clear_value v m z
  -- convexity of `x ↦ x* x`, after compression by `c` and the trace
  have hvar : ∀ c : M.toStarSubalgebra, star c = c →
      τ (c * (star z * z) * c) ≤ ∑ i ∈ s, m i * τ (c * (star (v i) * v i) * c) := by
    intro c hc
    have pos : ∀ x : M.toStarSubalgebra, 0 ≤ c * (star x * x) * c := fun x => by
      have := star_mul_self_nonneg (x * c)
      rwa [star_mul, hc, mul_assoc, ← mul_assoc (star x), ← mul_assoc] at this
    have hzv' : ∑ i ∈ s, (m i : ℝ) • star (v i) = star z := by
      rw [← hzv, star_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [star_smul, star_trivial (m i : ℝ)]
    have hm1' : ∑ i ∈ s, (m i : ℝ) = 1 := by exact_mod_cast hm1
    have hid : ∑ i ∈ s, (m i : ℝ) • (star (v i) * v i) =
        ∑ i ∈ s, (m i : ℝ) • (star (v i - z) * (v i - z)) + star z * z := by
      have e1 : ∑ i ∈ s, (m i : ℝ) • (star (v i) * z) = star z * z := by
        rw [← hzv', Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (smul_mul_assoc _ _ _).symm
      have e2 : ∑ i ∈ s, (m i : ℝ) • (star z * v i) = star z * z := by
        nth_rewrite 3 [← hzv]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _).symm
      have e3 : ∑ i ∈ s, (m i : ℝ) • (star z * z) = star z * z := by
        rw [← Finset.sum_smul, hm1', one_smul]
      simp only [star_sub, sub_mul, mul_sub, smul_sub, Finset.sum_sub_distrib, e1, e2, e3]
      abel
    have hle : c * (star z * z) * c ≤ ∑ i ∈ s, (m i : ℝ) • (c * (star (v i) * v i) * c) := by
      have e : ∑ i ∈ s, (m i : ℝ) • (c * (star (v i) * v i) * c) =
          c * (∑ i ∈ s, (m i : ℝ) • (star (v i) * v i)) * c := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc]
      rw [e, hid, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      refine le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => ?_)
      rw [mul_smul_comm, smul_mul_assoc]
      exact smul_nonneg (m i).2 (pos _)
    refine (hτ.1.mono (pos z) hle).trans_eq ?_
    refine (hτ.1.map_sum_of_nonneg s fun i _ => smul_nonneg (m i).2 (pos (v i))).trans ?_
    exact Finset.sum_congr rfl fun i _ => hτ.1.map_nnreal_smul_of_nonneg (m i) (pos _)
  have hm1E : ∑ i ∈ s, (m i : ℝ≥0∞) = 1 := by exact_mod_cast congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hm1
  have hsq : traceGauge τ p z ^ (2 : ℝ) ≤ (C₁ + 1 : ℝ≥0) * (G : ℝ≥0∞) ^ (2 : ℝ) := by
    rcases hp.eq_or_lt with h2 | h2
    · subst h2
      have h := hvar 1 (star_one _)
      simp only [one_mul, mul_one] at h
      have hg2 : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x ^ (2 : ℝ) = τ (star x * x) :=
        fun x => by rw [traceGauge_two, ENNReal.rpow_inv_rpow two_ne_zero]
      simp only [← hg2] at h
      calc _ ≤ ∑ i ∈ s, (m i : ℝ≥0∞) * (G : ℝ≥0∞) ^ (2 : ℝ) := h.trans <| by
            gcongr with i hi
            exact hvg i hi
        _ = 1 * (G : ℝ≥0∞) ^ (2 : ℝ) := by rw [← Finset.sum_mul, hm1E]
        _ ≤ _ := by gcongr; simp
    have hp2 : (2 : ℝ) < p := by exact_mod_cast h2
    have hp20 : (p : ℝ) - 2 ≠ 0 := by linarith
    set X := τ (CFC.abs z ^ p) with hX
    have hXt : X < ∞ := mem_powIntegrable.1 ((traceGauge_lt_top_iff hp0').1 hzfin)
    have hsub : ((p - 2 : ℝ≥0) : ℝ) = p - 2 := NNReal.coe_sub hp
    have hconj : ((p / 2).conjExponent : ℝ) = p / (p - 2) := by
      rw [NNReal.conjExponent, NNReal.coe_div,
        NNReal.coe_sub ((one_lt_div (by norm_num)).2 h2).le]
      push_cast
      field_simp
    -- the test operator is `|z| ^ (p - 2)`
    have hb : traceGauge τ (p / 2).conjExponent (CFC.abs z ^ (p - 2)) =
        X ^ (((p : ℝ) - 2) / p) := by
      have e : (p - 2) * (p / 2).conjExponent = p := by
        rw [← NNReal.coe_inj, NNReal.coe_mul, hconj, hsub]
        field_simp
      rw [traceGauge_def, CFC.abs_of_nonneg _ CFC.nnrpow_nonneg, CFC.nnrpow_nnrpow, e, hconj,
        inv_div]
    have ha : ∀ x : M.toStarSubalgebra, traceGauge τ (p / 2) (star x * x) =
        traceGauge τ p x ^ (2 : ℝ) := by
      intro x
      rw [traceGauge_def, traceGauge_def, CFC.abs_of_nonneg _ (star_mul_self_nonneg _),
        ← CFC.abs_nnrpow_two_mul, mul_div_cancel₀ _ (two_ne_zero), ← ENNReal.rpow_mul]
      congr 1
      push_cast
      field_simp
    have hcomp : CFC.sqrt (CFC.abs z ^ (p - 2)) * (star z * z) * CFC.sqrt (CFC.abs z ^ (p - 2)) =
        CFC.abs z ^ p := by
      have hpos : 0 < (p - 2) * (1 / 2) := mul_pos (tsub_pos_of_lt h2) (by norm_num)
      rw [CFC.sqrt_eq_nnrpow, CFC.nnrpow_nnrpow, ← CFC.abs_nnrpow_two,
        ← CFC.nnrpow_add hpos two_pos, ← CFC.nnrpow_add (by positivity) hpos]
      congr 1
      rw [← NNReal.coe_inj]
      push_cast [hsub]
      ring
    have hgX : traceGauge τ p z ^ (2 : ℝ) = X ^ ((2 : ℝ) / p) := by
      rw [traceGauge_def, ← ENNReal.rpow_mul, ← hX]; congr 1; ring
    rcases eq_or_ne X 0 with h0 | h0
    · rw [hgX, h0, ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
    have hsum : X ≤ (C₁ * (G : ℝ≥0∞) ^ (2 : ℝ)) * X ^ (((p : ℝ) - 2) / p) := by
      have h := hvar _ (CFC.sqrt_nonneg (CFC.abs z ^ (p - 2))).isSelfAdjoint
      rw [hcomp] at h
      calc X ≤ ∑ i ∈ s, (m i : ℝ≥0∞) *
            ((C₁ * (G : ℝ≥0∞) ^ (2 : ℝ)) * X ^ (((p : ℝ) - 2) / p)) := by
            refine h.trans (Finset.sum_le_sum fun i hi => ?_)
            gcongr
            refine (hC₁ h2 H M τ hτ _ _ CFC.nnrpow_nonneg (star_mul_self_nonneg _)).trans ?_
            rw [hb, ha, mul_right_comm]
            gcongr
            exact hvg i hi
        _ = _ := by rw [← Finset.sum_mul, hm1E, one_mul]
    have hsplit : X = X ^ ((2 : ℝ) / p) * X ^ (((p : ℝ) - 2) / p) := by
      rw [← ENNReal.rpow_add _ _ h0 hXt.ne, ← add_div, add_sub_cancel, div_self (by linarith),
        ENNReal.rpow_one]
    have hne0 : X ^ (((p : ℝ) - 2) / p) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, h0, hXt.ne]
    have hnet : X ^ (((p : ℝ) - 2) / p) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by linarith) (by linarith)) hXt.ne
    nth_rewrite 1 [hsplit] at hsum
    rw [hgX]
    refine ((ENNReal.mul_le_mul_iff_left hne0 hnet).1 hsum).trans ?_
    gcongr
    exact le_self_add
  refine (ENNReal.rpow_le_rpow_iff two_pos).1 (hsq.trans ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
  gcongr
  exact ENNReal.le_rpow_self_of_one_le (by simp) one_le_two

/-- Synthesis: maps `D i` with bounded signed sums send a family `a` to a sum controlled by the
square function of `a`, `2 ≤ p < ∞`. No reproducing property is needed. -/
theorem traceGauge_sum_apply_le_capNorm :
    ∀ p : ℝ≥0, 2 ≤ p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (n : ℕ) (D : Fin n → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (K : ℝ≥0),
      (∀ (ε : Fin n → Bool) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ p (∑ i, (if ε i then (1 : ℂ) else -1) • D i x) ≤ K * traceGauge τ p x) →
      ∀ a : Fin n → M.toStarSubalgebra, (∀ i, traceGauge τ 2 (a i) < ∞) →
        traceGauge τ p (∑ i, D i (a i)) ≤ C * K * capNorm τ p a := by
  intro p hp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp0' : 0 < p := by exact_mod_cast hp0
  obtain ⟨C₁, hC₁⟩ := traceGauge_sum_le.{u} p hp
  obtain ⟨C₂, hC₂⟩ := radMoment_le_khintchine_capNorm.{u} p hp
  refine ⟨C₁ * C₂, fun H _ _ _ M τ hτ n D K hD a ha => ?_⟩
  have hL2 : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ ↔ x ∈ sqIntegrable τ := fun x => by
    rw [traceGauge_lt_top_iff (by norm_num), powIntegrable_two]
  have hLp : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ → traceGauge τ p x < ∞ := fun x hx =>
    (traceGauge_lt_top_iff hp0').2 <| powIntegrable_mono
      hτ.1.map_nnreal_smul_of_nonneg hτ.1.mono (by norm_num) hp
      ((traceGauge_lt_top_iff (by norm_num)).1 hx)
  set W : (Fin n → Bool) → M.toStarSubalgebra :=
    fun ε => ∑ j, (if ε j then (1 : ℂ) else -1) • a j with hW
  set S : (Fin n → Bool) → M.toStarSubalgebra :=
    fun ε => ∑ k, (if ε k then (1 : ℂ) else -1) • D k (W ε) with hS
  have hWL2 : ∀ ε, traceGauge τ 2 (W ε) < ∞ := fun ε =>
    (hL2 _).2 <| Finset.sum_induction _ (· ∈ sqIntegrable τ)
      (fun _ _ => hτ.1.add_mem_sqIntegrable) hτ.1.zero_mem_sqIntegrable
      fun i _ => hτ.1.smul_mem_sqIntegrable _ ((hL2 _).1 (ha i))
  -- orthogonality of the signs
  have horth : ∀ k j : Fin n, ∑ ε : Fin n → Bool,
      ((if ε k then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1)) =
        if j = k then (2 ^ n : ℂ) else 0 := by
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
  -- the sum is the mean over the signs of `S ε`
  have hmean : ∑ k, D k (a k) = ∑ ε, ((2 ^ n : ℂ)⁻¹) • S ε := by
    have h : ∑ ε, S ε = (2 ^ n : ℂ) • ∑ k, D k (a k) := by
      calc _ = ∑ k, ∑ j, (∑ ε : Fin n → Bool,
            ((if ε k then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1))) • D k (a j) := by
            simp only [hS, hW, map_sum, map_smul, Finset.smul_sum, smul_smul, Finset.sum_smul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = _ := by
            simp only [horth, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
              Finset.smul_sum]
    rw [← Finset.smul_sum, h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have h20 : (2 ^ n : ℝ≥0∞) ≠ 0 := by positivity
  have h2t : (2 ^ n : ℝ≥0∞) ≠ ∞ := by finiteness
  have hnorm : ‖((2 ^ n : ℂ)⁻¹)‖ₑ = (2 ^ n : ℝ≥0∞)⁻¹ := by
    rw [eNorm_eq_nnNorm, nnNorm_inv, nnNorm_pow, ENNReal.coe_inv (by simp)]
    simp
  -- power mean over the signs
  have hpm : ∑ ε, (2 ^ n : ℝ≥0∞)⁻¹ * traceGauge τ p (W ε) ≤ radMoment τ p a := by
    have h := ENNReal.rpow_arith_mean_le_arith_mean_rpow Finset.univ
      (fun _ : Fin n → Bool => (2 ^ n : ℝ≥0∞)⁻¹) (fun ε => traceGauge τ p (W ε))
      (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
        push_cast
        exact ENNReal.mul_inv_cancel h20 h2t)
      (p := (p : ℝ)) (by linarith)
    have h' := ENNReal.rpow_le_rpow h (z := (p : ℝ)⁻¹) (by positivity)
    rw [ENNReal.rpow_rpow_inv hp0.ne'] at h'
    refine h'.trans_eq ?_
    rw [radMoment, ← Finset.mul_sum, ENNReal.div_eq_inv_mul]
  calc traceGauge τ p (∑ i, D i (a i))
      ≤ C₁ * ∑ ε, traceGauge τ p (((2 ^ n : ℂ)⁻¹) • S ε) := by
        rw [hmean]
        exact hC₁ H M τ hτ Finset.univ _
    _ ≤ C₁ * ∑ ε, (K : ℝ≥0∞) * ((2 ^ n : ℝ≥0∞)⁻¹ * traceGauge τ p (W ε)) := by
        gcongr with ε _
        rw [traceGauge_smul hτ.1.map_nnreal_smul_of_nonneg hp0', hnorm, mul_left_comm]
        gcongr
        exact hD ε (W ε) (hWL2 ε)
    _ ≤ C₁ * (K * (C₂ * capNorm τ p a)) := by
        rw [← Finset.mul_sum]
        gcongr
        exact hpm.trans (hC₂ H M τ hτ n a fun i => hLp _ (ha i))
    _ = _ := by push_cast; ring

set_option maxHeartbeats 1000000 in
/-- The semigroup acts on the Hilbert space `L²(M, τ)` by symmetric contractions. The maximal
inequality at the exponent `2` gives a constant; symmetry and the semigroup law improve it to `1`. -/
theorem semigroup_gns {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
    (hτ : IsNSFTrace M τ) (hT : IsJXSemigroup M τ T) :
    ∃ U : ℝ≥0 → (hτ.1.GNS →L[ℂ] hτ.1.GNS),
      (∀ t (x : hτ.1.sqIntegrableSubmodule), ∃ h : T t x ∈ hτ.1.sqIntegrableSubmodule,
        U t (hτ.1.toGNS x) = hτ.1.toGNS ⟨T t x, h⟩) ∧
      (∀ s t, U (s + t) = U s * U t) ∧ (∀ t, star (U t) = U t) ∧ ∀ t, ‖U t‖ ≤ 1 := by
  have hJX := hT
  obtain ⟨-, hadd, hcontr, hTpos, hTtr, hTsymm, -⟩ := hT
  obtain ⟨C, hC⟩ := maximalErgodic_dual.{u} 2 one_lt_two
  have hconj : (2 : ℝ≥0).conjExponent = 2 := by
    rw [NNReal.conjExponent]
    have : (2 : ℝ≥0) - 1 = 1 := by
      rw [← one_add_one_eq_two, add_tsub_cancel_right]
    rw [this, div_one]
  have hsqrt : ∀ a : M.toStarSubalgebra, star (CFC.sqrt a) = CFC.sqrt a := fun a =>
    (CFC.sqrt_nonneg a).isSelfAdjoint
  have hsa : ∀ a : M.toStarSubalgebra, 0 ≤ a → star a = a := fun a ha => ha.isSelfAdjoint
  have hg2 : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x ^ 2 = τ (star x * x) := fun x => by
    rw [← ENNReal.rpow_two, traceGauge_two, ENNReal.rpow_inv_rpow two_ne_zero]
  have hL2 : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ ↔ x ∈ sqIntegrable τ := fun x => by
    rw [traceGauge_lt_top_iff (by norm_num), powIntegrable_two]
  -- normality along increasing sequences
  have hnormal : ∀ (c : ℕ → M.toStarSubalgebra) (y : M.toStarSubalgebra), (∀ n, 0 ≤ c n) →
      Monotone c → 0 ≤ y → Tendsto c atTop (𝓝 y) → Tendsto (fun n => τ (c n)) atTop (𝓝 (τ y)) := by
    intro c y hc hmono hy hlim
    obtain ⟨σ, hσ⟩ := hτ.2.2.2
    have hdown : Tendsto (ULift.down : ULift.{u} ℕ → ℕ) atTop atTop :=
      (ULift.orderIso : ULift.{u} ℕ ≃o ℕ).tendsto_atTop
    have hup : Tendsto (ULift.up : ℕ → ULift.{u} ℕ) atTop atTop :=
      (ULift.orderIso : ULift.{u} ℕ ≃o ℕ).symm.tendsto_atTop
    have h := σ.tendsto (ι := ULift.{u} ℕ) (x := fun i => ⟨c i.down, hc _⟩) (y := ⟨y, hy⟩)
      (fun i j hij => hmono hij)
      (((ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H).continuous.comp
        continuous_subtypeVal).continuousAt.tendsto.comp (hlim.comp hdown))
    have h' := h.comp hup
    rw [hσ y hy]
    exact h'.congr fun n => (hσ _ (hc n)).symm
  -- approximation of a positive square-integrable element from below by elements of finite trace
  have happ : ∀ b : M.toStarSubalgebra, 0 ≤ b → b ∈ sqIntegrable τ →
      ∃ c : ℕ → M.toStarSubalgebra, (∀ n, 0 ≤ c n) ∧ Monotone c ∧ (∀ n, c n ≤ b) ∧
        (∀ n, τ (c n) < ∞) ∧ Tendsto c atTop (𝓝 b) ∧
        Tendsto (fun n => τ ((b - c n) * (b - c n))) atTop (𝓝 0) := by
    intro b hb hb2
    have hbb : τ (b * b) < ∞ := by
      have := mem_sqIntegrable.1 hb2
      rwa [hsa b hb] at this
    let δ : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
    have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
    have hδanti : Antitone δ := fun m n hmn => by
      simp only [δ]
      gcongr
    have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let c : ℕ → M.toStarSubalgebra := fun n => cfcₙ (fun x : ℝ≥0 => x - δ n) b
    let r : ℕ → M.toStarSubalgebra := fun n => cfcₙ (fun x : ℝ≥0 => min x (δ n)) b
    have hcc : ∀ n, Continuous fun x : ℝ≥0 => x - δ n := fun n => continuous_id.sub continuous_const
    have hrc : ∀ n, Continuous fun x : ℝ≥0 => min x (δ n) := fun n =>
      continuous_id.min continuous_const
    have hidb : cfcₙ (fun x : ℝ≥0 => x) b = b := cfcₙ_id' ℝ≥0 b
    have hcr : ∀ n, c n + r n = b := fun n => by
      simp only [c, r]
      rw [← cfcₙ_add _ _ b (hcc n).continuousOn (by simp) (hrc n).continuousOn (by simp)]
      nth_rewrite 2 [← hidb]
      congr 1
      funext x
      rcases le_total x (δ n) with h | h
      · rw [tsub_eq_zero_of_le h, min_eq_left h, zero_add]
      · rw [min_eq_right h, tsub_add_cancel_of_le h]
    have hbr : ∀ n, b - c n = r n := fun n => by rw [← hcr n, add_sub_cancel_left]
    have hr0 : ∀ n, 0 ≤ r n := fun n => cfcₙ_predicate _ b
    have hc0 : ∀ n, 0 ≤ c n := fun n => cfcₙ_predicate _ b
    have hrn : ∀ n, ‖r n‖ ≤ δ n := fun n => by
      have : ‖r n‖₊ ≤ δ n := nnNorm_cfcₙ_nnreal_le fun x _ => min_le_right _ _
      exact_mod_cast this
    have hδlim' : Tendsto (fun n => ((δ n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      simpa using NNReal.tendsto_coe.2 hδlim
    have hrlim : Tendsto r atTop (𝓝 0) := squeeze_zero_norm hrn hδlim'
    refine ⟨c, hc0, ?_, fun n => ?_, fun n => ?_, ?_, ?_⟩
    · intro m n hmn
      exact cfcₙ_mono (fun x _ => tsub_le_tsub_left (hδanti hmn) x) (hcc m).continuousOn
        (hcc n).continuousOn (by simp) (by simp)
    · rw [← sub_nonneg, hbr]; exact hr0 n
    · have hle : c n ≤ ((δ n)⁻¹ : ℝ≥0) • (b * b) := by
        have e : ((δ n)⁻¹ : ℝ≥0) • (b * b) = cfcₙ (fun x : ℝ≥0 => (δ n)⁻¹ • (x * x)) b := by
          rw [cfcₙ_smul (δ n)⁻¹ (fun x : ℝ≥0 => x * x) b (by fun_prop) (by simp),
            cfcₙ_mul (fun x : ℝ≥0 => x) (fun x : ℝ≥0 => x) b (by fun_prop) rfl (by fun_prop) rfl,
            hidb]
        rw [e]
        refine cfcₙ_mono (fun x _ => ?_) (hcc n).continuousOn (by fun_prop) (by simp) (by simp)
        rcases le_total x (δ n) with h | h
        · rw [tsub_eq_zero_of_le h]; exact zero_le
        · rw [smul_eq_mul, ← mul_assoc]
          refine tsub_le_self.trans (le_mul_of_one_le_left zero_le ?_)
          rwa [← div_eq_inv_mul, one_le_div (hδ0 n)]
      rw [NNReal.smul_def] at hle
      have hbb0 : 0 ≤ b * b := by simpa [hsa b hb] using star_mul_self_nonneg b
      refine (hτ.1.mono (hc0 n) hle).trans_lt ?_
      rw [hτ.1.map_nnreal_smul_of_nonneg _ hbb0]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hbb
    · have h : Tendsto (fun n => b - r n) atTop (𝓝 (b - 0)) := tendsto_const_nhds.sub hrlim
      rw [sub_zero] at h
      exact h.congr fun n => by rw [← hcr n, add_sub_cancel_right]
    · -- `b² - (b - c n)²` increases to `b²`
      let e : ℕ → M.toStarSubalgebra := fun n =>
        cfcₙ (fun x : ℝ≥0 => x * x - min x (δ n) * min x (δ n)) b
      have hec : ∀ n, Continuous fun x : ℝ≥0 => x * x - min x (δ n) * min x (δ n) := fun n =>
        (continuous_id.mul continuous_id).sub ((hrc n).mul (hrc n))
      have her : ∀ n, e n + r n * r n = b * b := fun n => by
        simp only [e, r]
        rw [← cfcₙ_mul _ _ b (hrc n).continuousOn (by simp) (hrc n).continuousOn (by simp),
          ← cfcₙ_add _ (fun x : ℝ≥0 => min x (δ n) * min x (δ n)) b (hec n).continuousOn (by simp) ((hrc n).mul (hrc n)).continuousOn
            (by simp)]
        conv_rhs => rw [← hidb, ← cfcₙ_mul (fun x : ℝ≥0 => x) (fun x : ℝ≥0 => x) b
          (by fun_prop) rfl (by fun_prop) rfl]
        congr 1
        funext x
        exact tsub_add_cancel_of_le (mul_le_mul' (min_le_left _ _) (min_le_left _ _))
      have he0 : ∀ n, 0 ≤ e n := fun n => cfcₙ_predicate _ b
      have hrr0 : ∀ n, 0 ≤ r n * r n := fun n => by
        simpa [hsa _ (hr0 n)] using star_mul_self_nonneg (r n)
      have hbb0 : 0 ≤ b * b := by simpa [hsa b hb] using star_mul_self_nonneg b
      have hemono : Monotone e := fun m n hmn => by
        refine cfcₙ_mono (fun x _ => ?_) (hec m).continuousOn (hec n).continuousOn (by simp)
          (by simp)
        have := min_le_min_left x (hδanti hmn)
        exact tsub_le_tsub_left (mul_le_mul' this this) _
      have helim : Tendsto e atTop (𝓝 (b * b)) := by
        have h : Tendsto (fun n => b * b - r n * r n) atTop (𝓝 (b * b - 0 * 0)) :=
          tendsto_const_nhds.sub (hrlim.mul hrlim)
        rw [mul_zero, sub_zero] at h
        exact h.congr fun n => by rw [← her n, add_sub_cancel_right]
      have h1 := hnormal e (b * b) he0 hemono hbb0 helim
      have h2 : ∀ n, τ ((b - c n) * (b - c n)) = τ (b * b) - τ (e n) := fun n => by
        have hfin : τ (e n) ≠ ∞ := ((hτ.1.mono (he0 n)
          (by rw [← her n]; exact le_add_of_nonneg_right (hrr0 n))).trans_lt hbb).ne
        rw [hbr, ← her n, hτ.1.map_add_of_nonneg (he0 n) (hrr0 n),
          ENNReal.add_sub_cancel_left hfin]
      simp only [h2]
      have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := τ (b * b))) h1 (Or.inl hbb.ne)
      rwa [tsub_self] at h3
  -- the bound on positive elements, by the maximal inequality at the exponent `2`
  have hquad : ∀ t a b, 0 ≤ a → 0 ≤ b → τ (CFC.sqrt a * T t b * CFC.sqrt a) ≤
      C * traceGauge τ 2 a * traceGauge τ 2 b := by
    intro t a b ha hb
    have h := hC H M τ T hτ hJX 1 (fun _ => a) (fun _ => t) b (fun _ => ha) hb
    simpa [hconj] using h
  have hswap : ∀ x y : M.toStarSubalgebra, 0 ≤ x → 0 ≤ y →
      τ (CFC.sqrt x * y * CFC.sqrt x) = τ (CFC.sqrt y * x * CFC.sqrt y) := by
    intro x y hx hy
    have h := hτ.1.map_star_mul_self (CFC.sqrt y * CFC.sqrt x)
    simp only [star_mul, hsqrt] at h
    have e1 : CFC.sqrt x * CFC.sqrt y * (CFC.sqrt y * CFC.sqrt x) =
        CFC.sqrt x * y * CFC.sqrt x := by
      rw [mul_assoc, ← mul_assoc (CFC.sqrt y), CFC.sqrt_mul_sqrt_self y hy, mul_assoc]
    have e2 : CFC.sqrt y * CFC.sqrt x * (CFC.sqrt x * CFC.sqrt y) =
        CFC.sqrt y * x * CFC.sqrt y := by
      rw [mul_assoc, ← mul_assoc (CFC.sqrt x), CFC.sqrt_mul_sqrt_self x hx, mul_assoc]
    rwa [e1, e2] at h
  have hconjmono : ∀ s x y : M.toStarSubalgebra, x ≤ y →
      CFC.sqrt s * x * CFC.sqrt s ≤ CFC.sqrt s * y * CFC.sqrt s := fun s x y hxy =>
    (CFC.sqrt_nonneg s).isSelfAdjoint.conjugate_le_conjugate hxy
  have hconjpos : ∀ s x : M.toStarSubalgebra, 0 ≤ x → 0 ≤ CFC.sqrt s * x * CFC.sqrt s :=
    fun s x hx => (CFC.sqrt_nonneg s).isSelfAdjoint.conjugate_nonneg hx
  have hself : ∀ x : M.toStarSubalgebra, 0 ≤ x →
      CFC.sqrt x * x * CFC.sqrt x = star x * x := fun x hx => by
    nth_rewrite 2 [← CFC.sqrt_mul_sqrt_self x hx]
    rw [hsa x hx, mul_assoc, mul_assoc, CFC.sqrt_mul_sqrt_self x hx, ← mul_assoc,
      CFC.sqrt_mul_sqrt_self x hx]
  have hbound : ∀ t b, 0 ≤ b → b ∈ sqIntegrable τ →
      traceGauge τ 2 (T t b) ≤ C * traceGauge τ 2 b := by
    intro t b hb hb2
    obtain ⟨c, hc0, hcm, hcb, hcfin, hclim, -⟩ := happ b hb hb2
    have hmono : ∀ {x y}, x ≤ y → T t x ≤ T t y := fun {x y} hxy => by
      rw [← sub_nonneg, ← map_sub]; exact hTpos t _ (sub_nonneg.2 hxy)
    set y := T t b with hy
    have hy0 : 0 ≤ y := hTpos t b hb
    have ha0 : ∀ n, 0 ≤ T t (c n) := fun n => hTpos t _ (hc0 n)
    have ha2 : ∀ n, traceGauge τ 2 (T t (c n)) < ∞ := fun n =>
      (hL2 _).2 (hτ.1.domain_subset_sqIntegrable (finitePart_subset_domain
        (mem_finitePart.2 ⟨ha0 n, (hTtr t _ (hc0 n)).trans_lt (hcfin n)⟩)))
    -- first the approximants
    have h1 : ∀ n, traceGauge τ 2 (T t (c n)) ≤ C * traceGauge τ 2 b := by
      intro n
      set A := traceGauge τ 2 (T t (c n)) with hA
      rcases eq_or_ne A 0 with h0 | h0
      · rw [h0]; exact zero_le
      have h : A * A ≤ C * traceGauge τ 2 b * A := by
        calc A * A = τ (star (T t (c n)) * T t (c n)) := by rw [← hg2, sq]
          _ = τ (CFC.sqrt (T t (c n)) * T t (c n) * CFC.sqrt (T t (c n))) := by
              rw [hself _ (ha0 n)]
          _ ≤ τ (CFC.sqrt (T t (c n)) * y * CFC.sqrt (T t (c n))) :=
              hτ.1.mono (hconjpos _ _ (ha0 n)) (hconjmono _ _ _ (hmono (hcb n)))
          _ ≤ C * A * traceGauge τ 2 b := hquad t _ b (ha0 n) hb
          _ = _ := by ring
      exact (ENNReal.mul_le_mul_iff_left h0 (ha2 n).ne).1 h
    -- then the limit
    have hlim : Tendsto (fun n => τ (CFC.sqrt y * T t (c n) * CFC.sqrt y)) atTop
        (𝓝 (τ (CFC.sqrt y * y * CFC.sqrt y))) := by
      have hTlim : Tendsto (fun n => T t (c n)) atTop (𝓝 y) := by
        rw [tendsto_iff_norm_sub_tendsto_zero] at hclim ⊢
        refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hclim
        rw [hy, ← map_sub]
        exact hcontr t _
      refine hnormal _ _ (fun n => hconjpos _ _ (ha0 n))
        (fun m n hmn => hconjmono _ _ _ (hmono (hcm hmn))) (hconjpos _ _ hy0) ?_
      exact (tendsto_const_nhds.mul hTlim).mul tendsto_const_nhds
    have h2 : traceGauge τ 2 y ^ 2 ≤ (C * traceGauge τ 2 b) ^ 2 := by
      rw [hg2, ← hself y hy0]
      refine le_of_tendsto' hlim fun n => ?_
      rw [hswap y _ hy0 (ha0 n)]
      calc _ ≤ C * traceGauge τ 2 (T t (c n)) * traceGauge τ 2 b := hquad t _ b (ha0 n) hb
        _ ≤ C * (C * traceGauge τ 2 b) * traceGauge τ 2 b := by gcongr; exact h1 n
        _ = _ := by ring
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2
  -- every square-integrable element is a combination of four positive ones
  have hdec : ∀ x ∈ sqIntegrable τ, ∃ a : Fin 4 → M.toStarSubalgebra, (∀ i, 0 ≤ a i) ∧
      (∀ i, traceGauge τ 2 (a i) ≤ traceGauge τ 2 x) ∧
      x = (a 0 - a 1) + Complex.I • (a 2 - a 3) := by
    intro x hx
    have hsaPart : ∀ s : M.toStarSubalgebra, IsSelfAdjoint s →
        traceGauge τ 2 s⁺ ≤ traceGauge τ 2 s ∧ traceGauge τ 2 s⁻ ≤ traceGauge τ 2 s := by
      intro s hs
      have hp0 : 0 ≤ s⁺ := CFC.posPart_nonneg s
      have hm0 : 0 ≤ s⁻ := CFC.negPart_nonneg s
      have e : star s * s = star s⁺ * s⁺ + star s⁻ * s⁻ := by
        rw [hsa _ hp0, hsa _ hm0, hs.star_eq]
        nth_rewrite 1 2 [← CFC.posPart_sub_negPart s hs]
        rw [sub_mul, mul_sub, mul_sub, CFC.posPart_mul_negPart, CFC.negPart_mul_posPart]
        abel
      constructor <;> refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_ <;>
        rw [hg2, hg2, e, hτ.1.map_add_of_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)]
      · exact le_self_add
      · exact le_add_self
    set p : M.toStarSubalgebra := (ℜ x : M.toStarSubalgebra) with hp
    set q : M.toStarSubalgebra := (ℑ x : M.toStarSubalgebra) with hq
    have hps : IsSelfAdjoint p := (ℜ x).2
    have hqs : IsSelfAdjoint q := (ℑ x).2
    have hxpq : x = p + Complex.I • q := (realPart_add_I_smul_imaginaryPart x).symm
    have hsum : 2 * τ (star x * x) = 2 * (τ (star p * p) + τ (star q * q)) := by
      have e : star x * x + x * star x =
          (star p * p + star q * q) + (star p * p + star q * q) := by
        have hu : (Complex.I • q) * (Complex.I • q) = -(q * q) := by
          rw [smul_mul_smul_comm, Complex.I_mul_I, neg_smul, one_smul]
        have hstar : star x = p - Complex.I • q := by
          rw [hxpq, star_add, star_smul, hps.star_eq, hqs.star_eq, Complex.star_def,
            Complex.conj_I, neg_smul, sub_eq_add_neg]
        have h1 : ∀ v w : M.toStarSubalgebra, (v - w) * (v + w) + (v + w) * (v - w) =
            v * v + v * v - (w * w + w * w) := fun v w => by noncomm_ring
        rw [hstar, hps.star_eq, hqs.star_eq]
        nth_rewrite 1 2 [hxpq]
        rw [h1, hu]
        abel
      have h := congrArg τ e
      have hP := add_nonneg (star_mul_self_nonneg p) (star_mul_self_nonneg q)
      rw [hτ.1.map_add_of_nonneg (star_mul_self_nonneg x) (mul_star_self_nonneg x),
        ← hτ.1.map_star_mul_self, hτ.1.map_add_of_nonneg hP hP,
        hτ.1.map_add_of_nonneg (star_mul_self_nonneg p) (star_mul_self_nonneg q)] at h
      rw [two_mul, two_mul]
      exact h
    have hsum' : τ (star x * x) = τ (star p * p) + τ (star q * q) :=
      (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 hsum
    have hpx : traceGauge τ 2 p ≤ traceGauge τ 2 x := by
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      rw [hg2, hg2, hsum']; exact le_self_add
    have hqx : traceGauge τ 2 q ≤ traceGauge τ 2 x := by
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      rw [hg2, hg2, hsum']; exact le_add_self
    refine ⟨![p⁺, p⁻, q⁺, q⁻], fun i => ?_, fun i => ?_, ?_⟩
    · fin_cases i
      exacts [CFC.posPart_nonneg p, CFC.negPart_nonneg p, CFC.posPart_nonneg q,
        CFC.negPart_nonneg q]
    · fin_cases i
      exacts [(hsaPart p hps).1.trans hpx, (hsaPart p hps).2.trans hpx,
        (hsaPart q hqs).1.trans hqx, (hsaPart q hqs).2.trans hqx]
    · change x = (p⁺ - p⁻) + Complex.I • (q⁺ - q⁻)
      rw [CFC.posPart_sub_negPart p hps, CFC.posPart_sub_negPart q hqs]
      exact hxpq
  have hdecL2 : ∀ x ∈ sqIntegrable τ, ∀ a : M.toStarSubalgebra,
      traceGauge τ 2 a ≤ traceGauge τ 2 x → a ∈ sqIntegrable τ := fun x hx a h =>
    (hL2 a).1 (h.trans_lt ((hL2 x).2 hx))
  have hTL2pos : ∀ t a, 0 ≤ a → a ∈ sqIntegrable τ → T t a ∈ sqIntegrable τ := fun t a h0 ha =>
    (hL2 _).1 ((hbound t a h0 ha).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ((hL2 a).2 ha)))
  let V := hτ.1.sqIntegrableSubmodule
  have hmem : ∀ t, ∀ x ∈ V, T t x ∈ V := by
    intro t x hx
    obtain ⟨a, ha0, hax, he⟩ := hdec x hx
    have hTa : ∀ i, T t (a i) ∈ V := fun i => hTL2pos t _ (ha0 i) (hdecL2 x hx _ (hax i))
    rw [he, map_add, map_smul, map_sub, map_sub]
    exact V.add_mem (V.sub_mem (hTa 0) (hTa 1)) (V.smul_mem _ (V.sub_mem (hTa 2) (hTa 3)))
  have hnorm : ∀ x : V, ‖hτ.1.toGNS x‖ = (traceGauge τ 2 (x : M.toStarSubalgebra)).toReal := by
    intro x
    have h := hτ.1.norm_toGNS_sq x
    rw [← hg2, ENNReal.toReal_pow] at h
    exact (sq_eq_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).1 h
  let S : ℝ≥0 → V →ₗ[ℂ] V := fun t => (T t).restrict (hmem t)
  have hSbound : ∀ t (x : V), ‖hτ.1.toGNS (S t x)‖ ≤ 4 * C * ‖hτ.1.toGNS x‖ := by
    intro t x
    obtain ⟨a, ha0, hax, he⟩ := hdec x x.2
    have haV : ∀ i, a i ∈ V := fun i => hdecL2 x x.2 _ (hax i)
    have hx : x = (⟨a 0, haV 0⟩ - ⟨a 1, haV 1⟩ : V) +
        Complex.I • (⟨a 2, haV 2⟩ - ⟨a 3, haV 3⟩ : V) := Subtype.ext he
    have hxfin : traceGauge τ 2 (x : M.toStarSubalgebra) ≠ ∞ := ((hL2 _).2 x.2).ne
    have hi : ∀ i, ‖hτ.1.toGNS (S t ⟨a i, haV i⟩)‖ ≤ C * ‖hτ.1.toGNS x‖ := by
      intro i
      rw [hnorm, hnorm, ← ENNReal.coe_toReal C, ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hxfin) ?_
      exact (hbound t _ (ha0 i) (haV i)).trans (by gcongr; exact hax i)
    have hIn : ∀ z : hτ.1.GNS, ‖Complex.I • z‖ = ‖z‖ := fun z => by
      rw [norm_smul, Complex.norm_I, one_mul]
    calc ‖hτ.1.toGNS (S t x)‖
        ≤ (‖hτ.1.toGNS (S t ⟨a 0, haV 0⟩)‖ + ‖hτ.1.toGNS (S t ⟨a 1, haV 1⟩)‖) +
          (‖hτ.1.toGNS (S t ⟨a 2, haV 2⟩)‖ + ‖hτ.1.toGNS (S t ⟨a 3, haV 3⟩)‖) := by
          nth_rewrite 1 [hx]
          simp only [map_add, map_sub, map_smul]
          refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
          rw [hIn]
          exact norm_sub_le _ _
      _ ≤ 4 * C * ‖hτ.1.toGNS x‖ := by linarith [hi 0, hi 1, hi 2, hi 3]
  -- the extension to the Hilbert space
  let U₀ : ℝ≥0 → hτ.1.PreGNS →L[ℂ] hτ.1.PreGNS := fun t =>
    (hτ.1.toPreGNS.toLinearMap ∘ₗ S t ∘ₗ hτ.1.toPreGNS.symm.toLinearMap).mkContinuous (4 * C)
      fun v => by
        obtain ⟨x, rfl⟩ := hτ.1.toPreGNS.surjective v
        have h := hSbound t x
        rw [IsTrace.toGNS_apply, IsTrace.toGNS_apply, UniformSpace.Completion.norm_coe,
          UniformSpace.Completion.norm_coe] at h
        simpa using h
  let U : ℝ≥0 → hτ.1.GNS →L[ℂ] hτ.1.GNS := fun t => (U₀ t).completion
  have hU : ∀ t (x : V), U t (hτ.1.toGNS x) = hτ.1.toGNS (S t x) := by
    intro t x
    simp only [U]
    rw [IsTrace.toGNS_apply, ContinuousLinearMap.completion_apply_coe, IsTrace.toGNS_apply]
    rfl
  have hUadd : ∀ s t, U (s + t) = U s * U t := by
    intro s t
    refine hτ.1.gns_continuousLinearMap_ext fun x => ?_
    change U (s + t) _ = U s (U t _)
    rw [hU, hU, hU]
    congr 1
    exact Subtype.ext (LinearMap.congr_fun (hadd s t) (x : M.toStarSubalgebra))
  -- symmetry on positive elements of finite trace, which span a dense subspace
  let P : Set hτ.1.GNS := {v | ∃ x : V, 0 ≤ (x : M.toStarSubalgebra) ∧
    τ (x : M.toStarSubalgebra) < ∞ ∧ hτ.1.toGNS x = v}
  have hPdense : Dense (Submodule.span ℂ P : Set hτ.1.GNS) := by
    have hposmem : ∀ x : V, 0 ≤ (x : M.toStarSubalgebra) →
        hτ.1.toGNS x ∈ (Submodule.span ℂ P).topologicalClosure := by
      intro x hx0
      obtain ⟨c, hc0, -, hcb, hcfin, -, hclim⟩ := happ x hx0 x.2
      have hcV : ∀ n, c n ∈ V := fun n => hτ.1.domain_subset_sqIntegrable
        (finitePart_subset_domain (mem_finitePart.2 ⟨hc0 n, hcfin n⟩))
      refine mem_closure_of_tendsto (f := fun n => hτ.1.toGNS ⟨c n, hcV n⟩) (b := atTop) ?_
        (Eventually.of_forall fun n => Submodule.subset_span ⟨⟨c n, hcV n⟩, hc0 n, hcfin n, rfl⟩)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 : ∀ n, ‖hτ.1.toGNS ⟨c n, hcV n⟩ - hτ.1.toGNS x‖ ^ 2 =
          (τ (((x : M.toStarSubalgebra) - c n) * ((x : M.toStarSubalgebra) - c n))).toReal := by
        intro n
        rw [norm_sub_rev, ← map_sub, hτ.1.norm_toGNS_sq]
        congr 2
        change star ((x : M.toStarSubalgebra) - c n) * _ = _
        rw [hsa _ (sub_nonneg.2 (hcb n))]
        rfl
      have h2 : Tendsto (fun n => ‖hτ.1.toGNS ⟨c n, hcV n⟩ - hτ.1.toGNS x‖ ^ 2) atTop (𝓝 0) := by
        simp only [h1]
        exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hclim
      have h3 := h2.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using h3
    have hall : ∀ x : V, hτ.1.toGNS x ∈ (Submodule.span ℂ P).topologicalClosure := by
      intro x
      obtain ⟨a, ha0, hax, he⟩ := hdec x x.2
      have haV : ∀ i, a i ∈ V := fun i => hdecL2 x x.2 _ (hax i)
      have hx : x = (⟨a 0, haV 0⟩ - ⟨a 1, haV 1⟩ : V) +
          Complex.I • (⟨a 2, haV 2⟩ - ⟨a 3, haV 3⟩ : V) := Subtype.ext he
      rw [hx, map_add, map_smul, map_sub, map_sub]
      have h := fun i => hposmem ⟨a i, haV i⟩ (ha0 i)
      exact Submodule.add_mem _ (Submodule.sub_mem _ (h 0) (h 1))
        (Submodule.smul_mem _ _ (Submodule.sub_mem _ (h 2) (h 3)))
    refine dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset ?_)
    rw [← hτ.1.denseRange_toGNS.closure_range]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, rfl⟩
    exact hall x
  -- `τ(y a) = τ(a^{1/2} y a^{1/2}) = τ(a y)` for `a` of finite trace
  have htr : ∀ a y : M.toStarSubalgebra, 0 ≤ a → τ a < ∞ → 0 ≤ y →
      ∀ (h1 : y * a ∈ domain τ) (h2 : a * y ∈ domain τ),
      hτ.1.linearMap ⟨y * a, h1⟩ = (τ (CFC.sqrt a * y * CFC.sqrt a)).toReal ∧
      hτ.1.linearMap ⟨a * y, h2⟩ = (τ (CFC.sqrt a * y * CFC.sqrt a)).toReal := by
    intro a y ha hafin hy h1 h2
    have hs2 : CFC.sqrt a ∈ sqIntegrable τ := by
      rw [mem_sqIntegrable, hsqrt, CFC.sqrt_mul_sqrt_self a ha]; exact hafin
    have hys : y * CFC.sqrt a ∈ sqIntegrable τ := hτ.1.mul_mem_sqIntegrable_left y hs2
    have hsy : CFC.sqrt a * y ∈ sqIntegrable τ := hτ.1.mul_mem_sqIntegrable_right y hs2
    have hdom : CFC.sqrt a * y * CFC.sqrt a ∈ domain τ := by
      have := hτ.1.star_mul_mem_domain hys hs2
      rwa [hsqrt, ← mul_assoc] at this
    have hfp : CFC.sqrt a * y * CFC.sqrt a ∈ finitePart τ :=
      (hτ.1.mem_domain_iff_of_nonneg (hconjpos a y hy)).1 hdom
    rw [← hτ.1.linearMap_apply_of_mem_finitePart hfp]
    have k1 := hτ.1.linearMap_star_mul_comm hys hs2
    have k2 := hτ.1.linearMap_star_mul_comm hsy hs2
    constructor
    · refine Eq.trans (congrArg _ (Subtype.ext ?_)) (k1.symm.trans (congrArg _ (Subtype.ext ?_)))
      · change y * a = y * CFC.sqrt a * star (CFC.sqrt a)
        rw [hsqrt, mul_assoc, CFC.sqrt_mul_sqrt_self a ha]
      · change star (CFC.sqrt a) * (y * CFC.sqrt a) = CFC.sqrt a * y * CFC.sqrt a
        rw [hsqrt, mul_assoc]
    · refine Eq.trans (congrArg _ (Subtype.ext ?_)) (k2.trans (congrArg _ (Subtype.ext ?_)))
      · change a * y = star (CFC.sqrt a) * (CFC.sqrt a * y)
        rw [hsqrt, ← mul_assoc, CFC.sqrt_mul_sqrt_self a ha]
      · change CFC.sqrt a * y * star (CFC.sqrt a) = CFC.sqrt a * y * CFC.sqrt a
        rw [hsqrt]
  have hPsymm : ∀ t, ∀ v ∈ P, ∀ w ∈ P, ⟪U t v, w⟫_ℂ = ⟪v, U t w⟫_ℂ := by
    rintro t _ ⟨a, ha0, haf, rfl⟩ _ ⟨b, hb0, hbf, rfl⟩
    rw [hU, hU, hτ.1.inner_toGNS, hτ.1.inner_toGNS, hτ.1.bitrace_apply, hτ.1.bitrace_apply]
    have hTa0 := hTpos t _ ha0
    have hTb0 := hTpos t _ hb0
    have d1 : T t a * (b : M.toStarSubalgebra) ∈ domain τ := by
      have := hτ.1.star_mul_mem_domain b.2 (hmem t a a.2)
      rwa [hsa _ hTa0] at this
    have d1' : (b : M.toStarSubalgebra) * T t a ∈ domain τ := by
      have := hτ.1.star_mul_mem_domain (hmem t a a.2) b.2
      rwa [hsa _ hb0] at this
    have d2 : (a : M.toStarSubalgebra) * T t b ∈ domain τ := by
      have := hτ.1.star_mul_mem_domain (hmem t b b.2) a.2
      rwa [hsa _ ha0] at this
    have d2' : T t b * (a : M.toStarSubalgebra) ∈ domain τ := by
      have := hτ.1.star_mul_mem_domain a.2 (hmem t b b.2)
      rwa [hsa _ hTb0] at this
    have e1 := (htr b (T t a) hb0 hbf hTa0 d1 d1').1
    have e2 := (htr a (T t b) ha0 haf hTb0 d2' d2).2
    have e3 := hTsymm t b a hb0 ha0 ((hL2 _).2 b.2) ((hL2 _).2 a.2)
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) (e1.trans ((congrArg _ ?_).trans
      (e2.symm.trans (congrArg _ (Subtype.ext ?_)))))
    · change star (T t a) * (b : M.toStarSubalgebra) = T t a * (b : M.toStarSubalgebra)
      rw [hsa _ hTa0]
    · rw [e3]
    · change (a : M.toStarSubalgebra) * T t b = star (a : M.toStarSubalgebra) * T t b
      rw [hsa _ ha0]
  have hUstar : ∀ t, star (U t) = U t := by
    intro t
    refine ContinuousLinearMap.ext_on hPdense fun v hv => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ← sub_eq_zero]
    set z := ContinuousLinearMap.adjoint (U t) v - U t v with hz
    have h0 : innerSL ℂ z = 0 := by
      refine ContinuousLinearMap.ext_on hPdense fun w hw => ?_
      rw [innerSL_apply_apply, hz, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
        hPsymm t v hv w hw, sub_self]
      rfl
    have h1 := congrArg (fun f => f z) h0
    simpa using h1
  have hUK : ∀ t, ‖U t‖ ≤ 4 * C := fun t => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    induction v using hτ.1.denseRange_toGNS.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih x => rw [hU]; exact hSbound t x
  refine ⟨U, fun t x => ⟨hmem t x x.2, hU t x⟩, hUadd, hUstar, fun t => ?_⟩
  -- a bounded symmetric semigroup is contractive
  have hpow : ∀ n : ℕ, ‖U t‖ ^ 2 ^ n = ‖U (2 ^ n * t)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, ih, sq, ← CStarRing.norm_star_mul_self, hUstar, ← hUadd]
      congr 2
      ring
  by_contra hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 * C : ℝ) (not_le.1 hlt)
  have h1 : ‖U t‖ ^ n ≤ ‖U t‖ ^ 2 ^ n := pow_le_pow_right₀ (not_le.1 hlt).le n.lt_two_pow_self.le
  exact absurd ((hn.trans_le h1).trans_le ((hpow n).trans_le (hUK _))) (lt_irrefl _)

set_option maxHeartbeats 4000000 in
/-- The bound for `2 < p < ∞`: reassembly of the overlapping heat bands. `T_{4^{-N}} - T_{4^{N+1}}`
is the sum of the bands `|k| ≤ N`; the bound does not depend on `N`. -/
theorem heatBand_multiplier_le_of_two_lt :
    ∀ p : ℝ≥0, 2 < p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
      (A : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (K Q : ℝ≥0),
      IsNSFTrace M τ → IsJXSemigroup M τ T →
      -- signs do not matter at the exponent `2p` (Step 1)
      (∀ (k₀ : ℤ) (n : ℕ) (ε : Fin n → Bool) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ (2 * p) (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) •
          (T (4 ^ (k₀ + i)) x - T (4 ^ (k₀ + i + 1)) x)) ≤ K * traceGauge τ (2 * p) x) →
      -- `A` commutes with the semigroup and is bounded on `L²`
      (∀ t x, traceGauge τ 2 x < ∞ → A (T t x) = T t (A x)) →
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (A x) ≤ Q * traceGauge τ 2 x) →
      -- one scale (Step 3): columns, then rows
      (∀ (k : ℤ) (z b : M.toStarSubalgebra), traceGauge τ 2 z < ∞ → 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * (star (T (4 ^ k) (A z) - T (4 ^ (k + 1)) (A z)) *
            (T (4 ^ k) (A z) - T (4 ^ (k + 1)) (A z))) * CFC.sqrt b) ≤
          Q ^ 2 * ⨆ s, τ (CFC.sqrt (star z * z) * T s b * CFC.sqrt (star z * z))) →
      (∀ (k : ℤ) (z b : M.toStarSubalgebra), traceGauge τ 2 z < ∞ → 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * ((T (4 ^ k) (A z) - T (4 ^ (k + 1)) (A z)) *
            star (T (4 ^ k) (A z) - T (4 ^ (k + 1)) (A z))) * CFC.sqrt b) ≤
          Q ^ 2 * ⨆ s, τ (CFC.sqrt (z * star z) * T s b * CFC.sqrt (z * star z))) →
      ∀ (N : ℕ) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ p (((T (4 ^ (-N : ℤ)) - T (4 ^ (N + 1 : ℤ))) ^ 3) (A x)) ≤
          C * (K + 1) ^ 2 * Q * traceGauge τ p x := by
  intro p hp
  have hp2 : (2 : ℝ) < p := by exact_mod_cast hp
  have hp1 : 1 < p := one_lt_two.trans hp
  have hq2 : (2 : ℝ≥0) < 2 * p := by
    rw [← NNReal.coe_lt_coe]; push_cast; linarith
  obtain ⟨C₁, hC₁⟩ := traceGauge_sum_apply_le_capNorm.{u} (2 * p) hq2.le
  obtain ⟨C₂, hC₂⟩ := capNorm_le_of_oneScale.{u} p hp1
  obtain ⟨C₃, hC₃⟩ := capNorm_le_of_signSum_le.{u} (2 * p) hq2.le
  obtain ⟨C₄, hC₄⟩ := traceGauge_sum_le.{u} p hp.le
  -- interpolation parameter, `1 / p = (1 - θ) / 2 + θ / (2 p)`
  set θ : ℝ := (p - 2) / (p - 1) with hθ
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hθp : (p : ℝ)⁻¹ = (1 - θ) / 2 + θ / ((2 * p : ℝ≥0) : ℝ) := by
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) ≠ 0 := by linarith
    rw [hθ]; push_cast; field_simp; ring
  -- the ratio `s < 1` of the geometric series in `l` and `m`
  set s : ℝ≥0 := (1 / 4 : ℝ≥0) ^ ((1 - θ) / 2) with hs
  have hs1 : s < 1 := NNReal.rpow_lt_one (by
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num) (by linarith)
  have hsum : Summable fun l : ℤ => s ^ l.natAbs := by
    have h : Summable fun n : ℕ => (s : ℝ) ^ n := by
      exact_mod_cast NNReal.summable_geometric hs1
    refine NNReal.summable_coe.1 (Summable.of_nat_of_neg (f := fun l : ℤ =>
      ((s ^ l.natAbs : ℝ≥0) : ℝ)) ?_ ?_) <;> simpa using h
  set G : ℝ≥0 := ∑' l : ℤ, s ^ l.natAbs with hG
  set C₀ : ℝ≥0 := C₁ * C₂ * C₃ with hC₀
  refine ⟨C₄ * (3 * (C₀ + 1) * G ^ 2), fun H _ _ _ M τ T A K Q hτ hT hsign hcomm hA2 hcol hrow
    N x hx => ?_⟩
  obtain ⟨U, hUT, hUadd, hUstar, hUnorm⟩ := semigroup_gns M τ T hτ hT
  -- decay of overlaps of three bands, from `(n + 1) Uⁿ (1 - U) ≤ 1`
  have overlap_decay : ∀ (U : ℝ≥0 → (hτ.1.GNS →L[ℂ] hτ.1.GNS)),
      (∀ s t, U (s + t) = U s * U t) → (∀ t, star (U t) = U t) → (∀ t, ‖U t‖ ≤ 1) →
      ∀ (d : ℤ → (hτ.1.GNS →L[ℂ] hτ.1.GNS)), (∀ k, d k = U (4 ^ k) - U (4 ^ (k + 1))) →
      ∀ (l m : ℤ) (S : Finset ℤ),
      ‖∑ k ∈ S, d (k + l) * (d k * d (k + m))‖ ≤
        3 * (1 / 4 : ℝ) ^ max l.natAbs m.natAbs := by
    intro U hadd hsa hU1 d hd l m S
    let B := hτ.1.GNS →L[ℂ] hτ.1.GNS
    have hUcomm : ∀ s t, Commute (U s) (U t) := fun s t => by
      rw [Commute, SemiconjBy, ← hadd, ← hadd, add_comm]
    have hU0 : ∀ t, 0 ≤ U t := fun t => by
      have h := star_mul_self_nonneg (U (t / 2))
      rwa [hsa, ← hadd, add_halves] at h
    have hUle : ∀ t, U t ≤ 1 := fun t => by
      have h := (CStarAlgebra.norm_le_iff_le_algebraMap (U t) zero_le_one (hU0 t)).1 (hU1 t)
      simpa using h
    have hmulle : ∀ a b : B, 0 ≤ a → a ≤ 1 → 0 ≤ b → Commute a b → a * b ≤ b := by
      intro a b _ ha1 hb hab
      have h := Commute.mul_nonneg (sub_nonneg.2 ha1) hb ((Commute.one_left b).sub_left hab)
      rwa [sub_mul, one_mul, sub_nonneg] at h
    -- each band is `U (4 ^ k) (1 - U (3 · 4 ^ k))`
    have hfac : ∀ k, d k = U (4 ^ k) * (1 - U (3 * 4 ^ k)) := by
      intro k
      rw [hd, mul_sub, mul_one, ← hadd]
      congr 2
      rw [zpow_add₀ (by norm_num), zpow_one]
      ring
    have hV0 : ∀ t, 0 ≤ 1 - U t := fun t => sub_nonneg.2 (hUle t)
    have hV1 : ∀ t, 1 - U t ≤ 1 := fun t => sub_le_self _ (hU0 t)
    have hUV : ∀ s t, Commute (U s) (1 - U t) := fun s t =>
      (Commute.one_right _).sub_right (hUcomm s t)
    have hd0 : ∀ k, 0 ≤ d k := fun k => by
      rw [hfac]; exact Commute.mul_nonneg (hU0 _) (hV0 _) (hUV _ _)
    have hdU : ∀ k t, Commute (d k) (U t) := fun k t => by
      rw [hd]; exact (hUcomm _ _).sub_left (hUcomm _ _)
    have hdd : ∀ j k, Commute (d j) (d k) := fun j k => by
      rw [hd k]; exact (hdU _ _).sub_right (hdU _ _)
    -- the elementary bound `(n + 1) Uⁿ (1 - U) ≤ 1`
    have hpow : ∀ (n : ℕ) (s : ℝ≥0), ((n : ℝ) + 1) • (U (n * s) * (1 - U s)) ≤ 1 := by
      intro n s
      have htel : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), U (i * s) * (1 - U s) =
          U 0 - U ((n + 1 : ℕ) * s) := by
        intro n
        have e : ∀ i : ℕ, U (i * s) * (1 - U s) = U (i * s) - U ((i + 1 : ℕ) * s) := by
          intro i
          rw [mul_sub, mul_one, ← hadd]
          congr 2
          push_cast
          ring
        rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_range_sub' fun i : ℕ => U (i * s)]
        simp
      have hterm : ∀ i ∈ Finset.range (n + 1),
          U (n * s) * (1 - U s) ≤ U (i * s) * (1 - U s) := by
        intro i hi
        have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have e : U (n * s) = U ((n - i : ℕ) * s) * U (i * s) := by
          rw [← hadd, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hin]
        rw [e, mul_assoc]
        exact hmulle _ _ (hU0 _) (hUle _) (Commute.mul_nonneg (hU0 _) (hV0 _) (hUV _ _))
          ((hUcomm _ _).mul_right (hUV _ _))
      have h := Finset.sum_le_sum hterm
      rw [htel, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at h
      push_cast at h
      exact h.trans ((sub_le_self _ (hU0 _)).trans (hUle 0))
    -- two bands at distance `e`
    have hpair : ∀ (k : ℤ) (e : ℕ), d k * d (k + e) ≤ (3 * (1 / 4 : ℝ) ^ e) • (1 : B) := by
      intro k e
      set s : ℝ≥0 := 3 * 4 ^ k with hs
      set n : ℕ := 4 ^ e / 3 with hn
      have hle : (n : ℝ≥0) * s ≤ 4 ^ (k + e) := by
        have h1 : ((n * 3 : ℕ) : ℝ≥0) ≤ ((4 ^ e : ℕ) : ℝ≥0) :=
          Nat.cast_le.2 (Nat.div_mul_le_self _ _)
        push_cast at h1
        rw [hs, zpow_add₀ (by norm_num), zpow_natCast, ← mul_assoc, mul_comm (4 ^ k : ℝ≥0)]
        gcongr
      have hdecomp : U (4 ^ (k + e)) = U (4 ^ (k + e) - n * s) * U (n * s) := by
        rw [← hadd, tsub_add_cancel_of_le hle]
      have hA0 : 0 ≤ U (n * s) * (1 - U s) := Commute.mul_nonneg (hU0 _) (hV0 _) (hUV _ _)
      have h1 : d k * d (k + e) ≤ U (n * s) * (1 - U s) := by
        have e1 : d k * d (k + e) =
            (U (4 ^ k) * ((1 - U (3 * 4 ^ (k + e))) * U (4 ^ (k + e) - n * s))) *
              (U (n * s) * (1 - U s)) := by
          have c1 := (hUV (4 ^ (k + e)) s).eq
          have c2 := (hUV (4 ^ (k + e)) (3 * 4 ^ (k + e))).eq
          have c3 : Commute (1 - U s) (1 - U (3 * 4 ^ (k + e))) :=
            (Commute.one_left _).sub_left (hUV _ _)
          calc _ = U (4 ^ k) * ((1 - U s) * (U (4 ^ (k + e)) * (1 - U (3 * 4 ^ (k + e))))) := by
                rw [hfac k, hfac (k + e), mul_assoc]
            _ = U (4 ^ k) * ((1 - U (3 * 4 ^ (k + e))) * U (4 ^ (k + e)) * (1 - U s)) := by
                congr 1
                rw [c2, ← mul_assoc, c3.eq, mul_assoc, ← c1, ← mul_assoc]
            _ = _ := by rw [hdecomp]; simp only [mul_assoc]
        rw [e1]
        have cV : Commute (1 - U (3 * 4 ^ (k + e))) (U (4 ^ (k + e) - n * s)) := (hUV _ _).symm
        have hI0 : 0 ≤ (1 - U (3 * 4 ^ (k + e))) * U (4 ^ (k + e) - n * s) :=
          Commute.mul_nonneg (hV0 _) (hU0 _) cV
        have hI1 : (1 - U (3 * 4 ^ (k + e))) * U (4 ^ (k + e) - n * s) ≤ 1 :=
          (hmulle _ _ (hV0 _) (hV1 _) (hU0 _) cV).trans (hUle _)
        have cI : Commute (U (4 ^ k)) ((1 - U (3 * 4 ^ (k + e))) * U (4 ^ (k + e) - n * s)) :=
          (hUV _ _).mul_right (hUcomm _ _)
        have cUA : ∀ t, Commute (U t) (U (n * s) * (1 - U s)) := fun t =>
          (hUcomm _ _).mul_right (hUV _ _)
        refine hmulle _ _ (Commute.mul_nonneg (hU0 _) hI0 cI)
          ((hmulle _ _ (hU0 _) (hUle _) hI0 cI).trans hI1) hA0 ?_
        exact (cUA _).mul_left
          (((Commute.one_left _).sub_left (cUA _)).mul_left (cUA _))
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have h2 : U (n * s) * (1 - U s) ≤ ((n : ℝ) + 1)⁻¹ • (1 : B) := by
        have h := smul_le_smul_of_nonneg_left (hpow n s) (inv_nonneg.2 hn1.le)
        rwa [smul_smul, inv_mul_cancel₀ hn1.ne', one_smul] at h
      refine h1.trans (h2.trans (smul_le_smul_of_nonneg_right ?_ zero_le_one))
      have h3 : (4 ^ e : ℝ) ≤ 3 * (n + 1) := by
        have : 4 ^ e ≤ 3 * (n + 1) := by omega
        exact_mod_cast this
      rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ hn1]
      calc (1 : ℝ) = (4 ^ e : ℝ)⁻¹ * 4 ^ e := (inv_mul_cancel₀ (by positivity)).symm
        _ ≤ (4 ^ e : ℝ)⁻¹ * (3 * (n + 1)) := by gcongr
        _ = _ := by ring
    have hpair' : ∀ (k l : ℤ), d (k + l) * d k ≤ (3 * (1 / 4 : ℝ) ^ l.natAbs) • (1 : B) := by
      intro k l
      rcases le_total 0 l with h | h
      · have := hpair k l.natAbs
        rwa [Int.natCast_natAbs, abs_of_nonneg h, (hdd _ _).eq] at this
      · have := hpair (k + l) l.natAbs
        rwa [Int.natCast_natAbs, abs_of_nonpos h, add_neg_cancel_right] at this
    -- finite sums of bands are at most `1`
    have hsum : ∀ (S : Finset ℤ) (c : ℤ), ∑ k ∈ S, d (k + c) ≤ 1 := by
      intro S c
      obtain ⟨N, hN⟩ : ∃ N : ℕ, S.image (· + c) ⊆ (Finset.range (2 * N)).image
          (fun i : ℕ => -(N : ℤ) + i) := by
        refine ⟨∑ k ∈ S.image (· + c), k.natAbs + 1, fun k hk => ?_⟩
        have h : k.natAbs ≤ ∑ k ∈ S.image (· + c), k.natAbs :=
          Finset.single_le_sum (f := fun k : ℤ => k.natAbs) (fun _ _ => Nat.zero_le _) hk
        set N := ∑ k ∈ S.image (· + c), k.natAbs
        refine Finset.mem_image.2 ⟨(k + (N + 1 : ℕ)).toNat, Finset.mem_range.2 ?_, ?_⟩ <;> omega
      calc ∑ k ∈ S, d (k + c) = ∑ k ∈ S.image (· + c), d k :=
            (Finset.sum_image fun a _ b _ h => add_right_cancel h).symm
        _ ≤ ∑ k ∈ (Finset.range (2 * N)).image (fun i : ℕ => -(N : ℤ) + i), d k :=
            Finset.sum_le_sum_of_subset_of_nonneg hN fun k _ _ => hd0 k
        _ = ∑ i ∈ Finset.range (2 * N), d (-(N : ℤ) + i) :=
            Finset.sum_image fun a _ b _ h => by simpa using h
        _ = U (4 ^ (-(N : ℤ))) - U (4 ^ (-(N : ℤ) + (2 * N : ℕ))) := by
            have h := Finset.sum_range_sub' (fun i : ℕ => U (4 ^ (-(N : ℤ) + i))) (2 * N)
            simp only [Nat.cast_zero, add_zero] at h
            rw [← h]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hd]
            push_cast
            rw [add_assoc]
        _ ≤ 1 := (sub_le_self _ (hU0 _)).trans (hUle _)
    -- products of a bounded pair with a third band
    have htriple : ∀ (a b : B) (c : ℝ), a ≤ c • (1 : B) → 0 ≤ b → Commute a b → a * b ≤ c • b := by
      intro a b c hac hb hab
      have h := Commute.mul_nonneg (sub_nonneg.2 hac) hb
        (((Commute.one_left b).smul_left c).sub_left hab)
      rwa [sub_mul, smul_mul_assoc, one_mul, sub_nonneg] at h
    have hpos : 0 ≤ ∑ k ∈ S, d (k + l) * (d k * d (k + m)) :=
      Finset.sum_nonneg fun k _ => Commute.mul_nonneg (hd0 _)
        (Commute.mul_nonneg (hd0 _) (hd0 _) (hdd _ _)) ((hdd _ _).mul_right (hdd _ _))
    have hbound : ∀ (c : ℝ) (r : ℤ), 0 ≤ c →
        (∀ k, d (k + l) * (d k * d (k + m)) ≤ c • d (k + r)) →
        ‖∑ k ∈ S, d (k + l) * (d k * d (k + m))‖ ≤ c := by
      intro c r hc h
      refine (CStarAlgebra.norm_le_iff_le_algebraMap _ hc hpos).2 ?_
      rw [Algebra.algebraMap_eq_smul_one]
      refine (Finset.sum_le_sum fun k _ => h k).trans ?_
      rw [← Finset.smul_sum]
      exact smul_le_smul_of_nonneg_left (hsum S r) hc
    rcases le_total l.natAbs m.natAbs with h | h
    · rw [max_eq_right h]
      refine hbound _ l (by positivity) fun k => ?_
      rw [((hdd (k + l) k).mul_right (hdd (k + l) (k + m))).eq, (hdd k (k + m)).eq]
      exact htriple _ _ _ (hpair' k m) (hd0 _) ((hdd _ _).mul_left (hdd _ _))
    · rw [max_eq_left h]
      refine hbound _ m (by positivity) fun k => ?_
      rw [← mul_assoc]
      exact htriple _ _ _ (hpair' k l) (hd0 _) ((hdd _ _).mul_left (hdd _ _))
  have hL2 : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ ↔ x ∈ hτ.1.sqIntegrableSubmodule :=
    fun x => by
      rw [traceGauge_lt_top_iff (by norm_num), powIntegrable_two]; rfl
  have hLq : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ → traceGauge τ (2 * p) x < ∞ :=
    fun x hx => (traceGauge_lt_top_iff (by positivity)).2 <| powIntegrable_mono
      hτ.1.map_nnreal_smul_of_nonneg hτ.1.mono (by norm_num) hq2.le
      ((traceGauge_lt_top_iff (by norm_num)).1 hx)
  have hT2 : ∀ t x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (T t x) < ∞ := fun t x hx =>
    (hL2 _).2 (hUT t ⟨x, (hL2 x).1 hx⟩).1
  have hA2' : ∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (A x) < ∞ := fun x hx =>
    (hA2 x hx).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hx)
  -- the bands as linear maps
  let D : ℤ → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra := fun k => T (4 ^ k) - T (4 ^ (k + 1))
  have hD2 : ∀ k x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (D k x) < ∞ := fun k x hx =>
    (hL2 _).2 (Submodule.sub_mem _ ((hL2 _).1 (hT2 _ x hx)) ((hL2 _).1 (hT2 _ x hx)))
  have hDA : ∀ k x, traceGauge τ 2 x < ∞ → A (D k x) = D k (A x) := fun k x hx => by
    simp only [D, LinearMap.sub_apply, map_sub, hcomm _ x hx]
  have hsignD : ∀ (c : ℤ) (n : ℕ) (f : Fin n → ℤ), (∀ i, f i = c + i) → ∀ (ε : Fin n → Bool)
      (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
      traceGauge τ (2 * p) (∑ i, (if ε i then (1 : ℂ) else -1) • D (f i) x) ≤
        K * traceGauge τ (2 * p) x := by
    intro c n f hf ε x hx
    simp only [hf]
    exact hsign c n ε x hx
  -- one diagonal of the triple sum, over an interval of `k`
  let R : ℤ → ℤ → ℤ → ℤ → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra := fun a b l m =>
    ∑ k ∈ Finset.Icc a b, D (k + l) ∘ₗ D k ∘ₗ A ∘ₗ D (k + m)
  have hRapp : ∀ a b l m x, R a b l m x =
      ∑ k ∈ Finset.Icc a b, D (k + l) (D k (A (D (k + m) x))) := fun a b l m x => by
    simp only [R, LinearMap.sum_apply, LinearMap.comp_apply]
  -- `L²` bound with decay
  have hR2 : ∀ a b l m x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (R a b l m x) ≤
      ((Q * (3 * (1 / 4) ^ max l.natAbs m.natAbs) : ℝ≥0) : ℝ≥0∞) * traceGauge τ 2 x := by
    intro a b l m x hx
    set y := ∑ k ∈ Finset.Icc a b, D (k + l) (D k (D (k + m) x)) with hy
    have hxy : R a b l m x = A y := by
      rw [hRapp, hy, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := hD2 (k + m) x hx
      rw [hDA _ _ (hD2 _ _ h1), hDA _ _ h1]
    let V := hτ.1.sqIntegrableSubmodule
    have hDV : ∀ k, ∀ z ∈ V, D k z ∈ V := fun k z hz => (hL2 _).1 (hD2 k z ((hL2 z).2 hz))
    let d : ℤ → hτ.1.GNS →L[ℂ] hτ.1.GNS := fun k => U (4 ^ k) - U (4 ^ (k + 1))
    have hdD : ∀ k (z : V), d k (hτ.1.toGNS z) = hτ.1.toGNS ⟨D k z, hDV k z z.2⟩ := by
      intro k z
      obtain ⟨h1, e1⟩ := hUT (4 ^ k) z
      obtain ⟨h2, e2⟩ := hUT (4 ^ (k + 1)) z
      change U (4 ^ k) _ - U (4 ^ (k + 1)) _ = _
      rw [e1, e2, ← map_sub]
      rfl
    have hyV : ∀ k, D (k + l) (D k (D (k + m) x)) ∈ V := fun k =>
      hDV _ _ (hDV _ _ (hDV _ _ ((hL2 x).1 hx)))
    have hyV' : y ∈ V := Submodule.sum_mem _ fun k _ => hyV k
    have hgns : hτ.1.toGNS ⟨y, hyV'⟩ =
        (∑ k ∈ Finset.Icc a b, d (k + l) * (d k * d (k + m))) (hτ.1.toGNS ⟨x, (hL2 x).1 hx⟩) := by
      have e : (⟨y, hyV'⟩ : V) = ∑ k ∈ Finset.Icc a b, ⟨_, hyV k⟩ :=
        Subtype.ext (by push_cast; rfl)
      rw [e, map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
        (map_sum (ContinuousLinearMap.apply ℂ hτ.1.GNS (hτ.1.toGNS ⟨x, (hL2 x).1 hx⟩)) _ _).symm
      change _ = d (k + l) (d k (d (k + m) _))
      rw [hdD, hdD, hdD]
    have hnorm : ∀ z : V, traceGauge τ 2 (z : M.toStarSubalgebra) =
        ENNReal.ofReal ‖hτ.1.toGNS z‖ := by
      intro z
      have hz : traceGauge τ 2 (z : M.toStarSubalgebra) ≠ ∞ := ((hL2 _).2 z.2).ne
      have h := hτ.1.norm_toGNS_sq z
      have hg2 : traceGauge τ 2 (z : M.toStarSubalgebra) ^ 2 =
          τ (star (z : M.toStarSubalgebra) * z) := by
        rw [← ENNReal.rpow_two, traceGauge_two, ENNReal.rpow_inv_rpow two_ne_zero]
      rw [← hg2, ENNReal.toReal_pow] at h
      rw [(sq_eq_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).1 h, ENNReal.ofReal_toReal hz]
    have hdec := overlap_decay U hUadd hUstar hUnorm d (fun _ => rfl) l m (Finset.Icc a b)
    have hy2 : traceGauge τ 2 y ≤
        ((3 * (1 / 4) ^ max l.natAbs m.natAbs : ℝ≥0) : ℝ≥0∞) * traceGauge τ 2 x := by
      have h1 := hnorm ⟨y, hyV'⟩
      have h2 := hnorm ⟨x, (hL2 x).1 hx⟩
      simp only at h1 h2
      rw [h1, h2, hgns, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      gcongr
      exact_mod_cast hdec
    rw [hxy, ENNReal.coe_mul, mul_assoc]
    exact (hA2 y ((hL2 y).2 hyV')).trans (by gcongr)
  -- `L^{2p}` bound without decay: synthesis, one scale, signs
  have hRq : ∀ a b l m x, traceGauge τ 2 x < ∞ → traceGauge τ (2 * p) (R a b l m x) ≤
      ((C₀ * K ^ 2 * Q : ℝ≥0) : ℝ≥0∞) * traceGauge τ (2 * p) x := by
    intro a b l m x hx
    set n := (b + 1 - a).toNat with hn
    let z : Fin n → M.toStarSubalgebra := fun i => D (a + i + m) x
    let w : Fin n → M.toStarSubalgebra := fun i => D (a + i) (A (z i))
    have hz2 : ∀ i, traceGauge τ 2 (z i) < ∞ := fun i => hD2 _ x hx
    have hw2 : ∀ i, traceGauge τ 2 (w i) < ∞ := fun i => hD2 _ _ (hA2' _ (hz2 i))
    have hRw : R a b l m x = ∑ i : Fin n, D (a + i + l) (w i) := by
      rw [hRapp, Int.Icc_eq_finset_map, Finset.sum_map, Finset.sum_range]
      rfl
    have h1 := hC₁ H M τ hτ n (fun i => D (a + i + l)) K
      (fun ε y hy => hsignD (a + l) n _ (fun i => by ring) ε y hy) w hw2
    have h2 := hC₂ H M τ T hτ hT n z w Q hw2 (fun i b hb hbf => hcol (a + i) (z i) b (hz2 i) hb hbf)
      (fun i b hb hbf => hrow (a + i) (z i) b (hz2 i) hb hbf)
    have h3 := hC₃ H M τ hτ n z (K * traceGauge τ (2 * p) x) (fun i => hLq _ (hz2 i))
      (fun ε => hsignD (a + m) n _ (fun i => by ring) ε x hx)
    rw [hRw]
    calc _ ≤ C₁ * K * capNorm τ (2 * p) w := h1
      _ ≤ C₁ * K * (C₂ * Q * (C₃ * (K * traceGauge τ (2 * p) x))) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = _ := by rw [hC₀]; push_cast; ring
  -- interpolation: the bound at `p`, with decay
  have hRp : ∀ a b l m, traceGauge τ p (R a b l m x) ≤
      ((3 * (C₀ + 1) * (K + 1) ^ 2 * Q * (s ^ l.natAbs * s ^ m.natAbs) : ℝ≥0) : ℝ≥0∞) *
        traceGauge τ p x := by
    intro a b l m
    refine (traceGauge_interpolation H M τ hτ p (2 * p) θ hq2 hθ0 hθ1 hθp (R a b l m) _ _
      (hR2 a b l m) (hRq a b l m) x hx).trans ?_
    gcongr
    rw [← ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hθ1.le), ← ENNReal.coe_rpow_of_nonneg _ hθ0.le,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    set j := max l.natAbs m.natAbs with hj
    have e1 : (((1 / 4 : ℝ≥0)) ^ j) ^ (1 - θ) = s ^ (2 * j) := by
      rw [hs, ← NNReal.rpow_natCast, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_mul]
      congr 1; push_cast; ring
    have e2 : s ^ (2 * j) ≤ s ^ l.natAbs * s ^ m.natAbs := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one zero_le hs1.le (by omega)
    have e3 : (3 : ℝ≥0) ^ (1 - θ) ≤ 3 := by
      nth_rewrite 2 [← NNReal.rpow_one 3]
      exact NNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have e4 : (C₀ * K ^ 2) ^ θ ≤ (C₀ + 1) * (K + 1) ^ 2 := by
      have h1 : C₀ * K ^ 2 ≤ (C₀ + 1) * (K + 1) ^ 2 := by gcongr <;> exact le_self_add
      have h2 : 1 ≤ (C₀ + 1) * (K + 1) ^ 2 :=
        one_le_mul le_add_self (one_le_pow₀ le_add_self)
      refine (NNReal.rpow_le_rpow h1 hθ0.le).trans ?_
      nth_rewrite 2 [← NNReal.rpow_one ((C₀ + 1) * (K + 1) ^ 2)]
      exact NNReal.rpow_le_rpow_of_exponent_le h2 hθ1.le
    have e5 : Q ^ (1 - θ) * Q ^ θ = Q := by
      rw [← NNReal.rpow_add' (by simp), sub_add_cancel, NNReal.rpow_one]
    calc (Q * (3 * (1 / 4) ^ j)) ^ (1 - θ) * (C₀ * K ^ 2 * Q) ^ θ
        = (Q ^ (1 - θ) * Q ^ θ) * (3 : ℝ≥0) ^ (1 - θ) * (((1 / 4 : ℝ≥0)) ^ j) ^ (1 - θ) *
            (C₀ * K ^ 2) ^ θ := by
          rw [NNReal.mul_rpow, NNReal.mul_rpow, NNReal.mul_rpow (x := C₀ * K ^ 2)]; ring
      _ ≤ Q * 3 * (s ^ l.natAbs * s ^ m.natAbs) * ((C₀ + 1) * (K + 1) ^ 2) := by
          rw [e5, e1]; gcongr
      _ = _ := by ring
  -- the triple sum, sorted by the distances `l`, `m` of the outer bands to the middle one
  set I := Finset.Icc (-N : ℤ) N with hI
  set J := Finset.Icc (-(2 * N) : ℤ) (2 * N) with hJ
  have hP : ∀ y, (T (4 ^ (-N : ℤ)) - T (4 ^ (N + 1 : ℤ))) y = ∑ k ∈ I, D k y := by
    intro y
    have h := Finset.sum_range_sub' (fun i : ℕ => T (4 ^ (-N + i : ℤ)) y) (2 * N + 1)
    rw [hI, Int.Icc_eq_finset_map, Finset.sum_map]
    have e : ((N : ℤ) + 1 - -N).toNat = 2 * N + 1 := by omega
    have e' : (-N + ((2 * N + 1 : ℕ) : ℤ)) = N + 1 := by push_cast; ring
    rw [e, LinearMap.sub_apply]
    simp only [Nat.cast_zero, add_zero] at h
    rw [e'] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = T (4 ^ (-N + i : ℤ)) y - T (4 ^ (-N + i + 1 : ℤ)) y
    push_cast
    rw [add_assoc]
  have hshift : ∀ k ∈ I, ∀ f : ℤ → M.toStarSubalgebra,
      ∑ j ∈ I, f j = ∑ l ∈ J, if k + l ∈ I then f (k + l) else 0 := by
    intro k hk f
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun j => j - k) (fun l => k + l) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [hI, hJ, Finset.mem_filter, Finset.mem_Icc] at hk hj ⊢
      omega
    · intro l hl
      exact (Finset.mem_filter.1 hl).2
    · intro j _; ring
    · intro l _; ring
    · intro j _; rw [add_sub_cancel]
  let lo : ℤ → ℤ → ℤ := fun l m => max (-N) (max (-N - l) (-N - m))
  let hi : ℤ → ℤ → ℤ := fun l m => min N (min (N - l) (N - m))
  have hRI : ∀ l m, R (lo l m) (hi l m) l m x = ∑ k ∈ I, if k + l ∈ I then
      (if k + m ∈ I then D (k + l) (D k (A (D (k + m) x))) else 0) else 0 := by
    intro l m
    rw [hRapp]
    simp only [← ite_and]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [lo, hi, hI, Finset.mem_filter, Finset.mem_Icc]
    omega
  have hmain : ((T (4 ^ (-N : ℤ)) - T (4 ^ (N + 1 : ℤ))) ^ 3) (A x) =
      ∑ lm ∈ J ×ˢ J, R (lo lm.1 lm.2) (hi lm.1 lm.2) lm.1 lm.2 x := by
    set P := T (4 ^ (-N : ℤ)) - T (4 ^ (N + 1 : ℤ)) with hPdef
    have hPA : P (A x) = A (P x) := by
      rw [hP, hP, map_sum]
      exact Finset.sum_congr rfl fun k _ => (hDA k x hx).symm
    have h3 : (P ^ 3) (A x) = P (P (A (P x))) := by
      rw [← hPA]; rfl
    calc (P ^ 3) (A x) = ∑ j ∈ I, ∑ k ∈ I, ∑ i ∈ I, D j (D k (A (D i x))) := by
          rw [h3, hP x, hP (A _), hP]
          simp only [map_sum]
      _ = ∑ k ∈ I, ∑ j ∈ I, ∑ i ∈ I, D j (D k (A (D i x))) := Finset.sum_comm
      _ = ∑ k ∈ I, ∑ l ∈ J, ∑ m ∈ J, (if k + l ∈ I then
            (if k + m ∈ I then D (k + l) (D k (A (D (k + m) x))) else 0) else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hshift k hk]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs with h
          · exact hshift k hk _
          · simp
      _ = ∑ l ∈ J, ∑ m ∈ J, ∑ k ∈ I, (if k + l ∈ I then
            (if k + m ∈ I then D (k + l) (D k (A (D (k + m) x))) else 0) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_product]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => (hRI l m).symm
  rw [hmain]
  have hgeo : ∑ lm ∈ J ×ˢ J, s ^ lm.1.natAbs * s ^ lm.2.natAbs ≤ G ^ 2 := by
    rw [Finset.sum_product, sq, hG]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    have h := hsum.sum_le_tsum J fun _ _ => zero_le
    gcongr
  calc traceGauge τ p (∑ lm ∈ J ×ˢ J, R (lo lm.1 lm.2) (hi lm.1 lm.2) lm.1 lm.2 x)
      ≤ C₄ * ∑ lm ∈ J ×ˢ J, traceGauge τ p (R (lo lm.1 lm.2) (hi lm.1 lm.2) lm.1 lm.2 x) :=
        hC₄ H M τ hτ _ _
    _ ≤ C₄ * ∑ lm ∈ J ×ˢ J, ((3 * (C₀ + 1) * (K + 1) ^ 2 * Q *
          (s ^ lm.1.natAbs * s ^ lm.2.natAbs) : ℝ≥0) : ℝ≥0∞) * traceGauge τ p x := by
        gcongr
        exact hRp _ _ _ _
    _ = C₄ * (((3 * (C₀ + 1) * (K + 1) ^ 2 * Q *
          ∑ lm ∈ J ×ˢ J, s ^ lm.1.natAbs * s ^ lm.2.natAbs : ℝ≥0) : ℝ≥0∞) *
            traceGauge τ p x) := by
        rw [← Finset.sum_mul, Finset.mul_sum, ENNReal.ofNNReal_finsetSum]
    _ ≤ C₄ * (((3 * (C₀ + 1) * (K + 1) ^ 2 * Q * G ^ 2 : ℝ≥0) : ℝ≥0∞) * traceGauge τ p x) := by
        gcongr
    _ = _ := by push_cast; ring

set_option maxHeartbeats 1000000 in
/-- The bound for `1 < p < 2`, by duality. The one-scale assumption is on the adjoint `A'` of `A`. -/
theorem heatBand_multiplier_le_of_lt_two :
    ∀ p : ℝ≥0, 1 < p → p < 2 → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
      (A A' : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (K Q : ℝ≥0)
      (hτ : IsNSFTrace M τ), IsJXSemigroup M τ T →
      -- `A'` is the adjoint of `A` on `L²`
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (A x) < ∞) →
      (∀ x y, traceGauge τ 2 x < ∞ → traceGauge τ 2 y < ∞ →
        ∀ (h : star y * A x ∈ domain τ) (h' : star (A' y) * x ∈ domain τ),
        hτ.1.linearMap ⟨_, h⟩ = hτ.1.linearMap ⟨_, h'⟩) →
      -- signs do not matter at the exponent `2p'` (Step 1)
      (∀ (k₀ : ℤ) (n : ℕ) (ε : Fin n → Bool) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ (2 * p.conjExponent) (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) •
          (T (4 ^ (k₀ + i)) x - T (4 ^ (k₀ + i + 1)) x)) ≤
            K * traceGauge τ (2 * p.conjExponent) x) →
      -- `A'` commutes with the semigroup and is bounded on `L²`
      (∀ t x, traceGauge τ 2 x < ∞ → A' (T t x) = T t (A' x)) →
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (A' x) ≤ Q * traceGauge τ 2 x) →
      -- one scale (Step 3): columns, then rows
      (∀ (k : ℤ) (z b : M.toStarSubalgebra), traceGauge τ 2 z < ∞ → 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * (star (T (4 ^ k) (A' z) - T (4 ^ (k + 1)) (A' z)) *
            (T (4 ^ k) (A' z) - T (4 ^ (k + 1)) (A' z))) * CFC.sqrt b) ≤
          Q ^ 2 * ⨆ s, τ (CFC.sqrt (star z * z) * T s b * CFC.sqrt (star z * z))) →
      (∀ (k : ℤ) (z b : M.toStarSubalgebra), traceGauge τ 2 z < ∞ → 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * ((T (4 ^ k) (A' z) - T (4 ^ (k + 1)) (A' z)) *
            star (T (4 ^ k) (A' z) - T (4 ^ (k + 1)) (A' z))) * CFC.sqrt b) ≤
          Q ^ 2 * ⨆ s, τ (CFC.sqrt (z * star z) * T s b * CFC.sqrt (z * star z))) →
      ∀ (N : ℕ) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ p (((T (4 ^ (-N : ℤ)) - T (4 ^ (N + 1 : ℤ))) ^ 3) (A x)) ≤
          C * (K + 1) ^ 2 * Q * traceGauge τ p x := by
  intro p hp1 hp2
  have hp1' : (1 : ℝ) < p := by exact_mod_cast hp1
  have hp2' : (p : ℝ) < 2 := by exact_mod_cast hp2
  have hp0' : (0 : ℝ) < p := by linarith
  set q : ℝ≥0 := p.conjExponent with hqdef
  have hqv : (q : ℝ) = p / (p - 1) := by
    rw [hqdef, NNReal.conjExponent, NNReal.coe_div, NNReal.coe_sub hp1.le, NNReal.coe_one]
  have hq2' : (2 : ℝ) < q := by
    rw [hqv, lt_div_iff₀ (by linarith)]; linarith
  have hq2 : 2 < q := by exact_mod_cast hq2'
  have hq0' : (0 : ℝ) < q := by linarith
  have hq0 : 0 < q := by exact_mod_cast hq0'
  have hp0 : 0 < p := one_pos.trans hp1
  have hpq : (p - 1 : ℝ) * q = p := by
    rw [hqv]; field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
  have hpqinv : (p : ℝ)⁻¹ + (q : ℝ)⁻¹ = 1 := by
    rw [hqv]; field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  have hq21 : 1 < q / 2 := by rw [one_lt_div two_pos]; exact hq2
  have hs' : ((q / 2).conjExponent : ℝ) = p / (2 - p) := by
    rw [NNReal.conjExponent, NNReal.coe_div, NNReal.coe_sub hq21.le, NNReal.coe_one,
      NNReal.coe_div, hqv, NNReal.coe_ofNat]
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (2 : ℝ) - p ≠ 0 := by linarith
    have h3 : (p : ℝ) / (p - 1) / 2 - 1 = (2 - p) / (2 * (p - 1)) := by field_simp; ring
    rw [h3]; field_simp
  obtain ⟨C₀, hC₀⟩ := heatBand_multiplier_le_of_two_lt.{u} q hq2
  obtain ⟨C₁, hC₁⟩ := trace_sqrt_mul_sqrt_le.{u} (q / 2) hq21
  refine ⟨NNReal.sqrt (C₁ + 1) * C₀, fun H _ _ _ M τ T A A' K Q hτ hT hAfin hadj hsign hcomm hA2
    hcol hrow N x hx => ?_⟩
  have hmain := hC₀ H M τ T A' K Q hτ hT hsign hcomm hA2 hcol hrow N
  -- square integrability and the pairing `⟨b, a⟩ = τ(b* a)`
  have hmem2 : ∀ {y : M.toStarSubalgebra}, traceGauge τ 2 y < ∞ ↔ y ∈ sqIntegrable τ :=
      fun {y} => by
    rw [traceGauge_lt_top_iff two_pos, powIntegrable_two]
  let L := hτ.1.sqIntegrableSubmodule
  have hmk : ∀ {y : M.toStarSubalgebra}, y ∈ sqIntegrable τ → y ∈ L := fun h =>
    hτ.1.mem_sqIntegrableSubmodule.2 h
  let ip : L → L → ℂ := fun b c => hτ.1.linearMap ⟨star (b : M.toStarSubalgebra) * c,
    hτ.1.star_mul_mem_domain (hτ.1.coe_mem_sqIntegrable c) (hτ.1.coe_mem_sqIntegrable b)⟩
  have hipdef : ∀ b c : L, ip b c = hτ.1.linearMap ⟨star (b : M.toStarSubalgebra) * c,
    hτ.1.star_mul_mem_domain (hτ.1.coe_mem_sqIntegrable c) (hτ.1.coe_mem_sqIntegrable b)⟩ :=
    fun _ _ => rfl
  have hip_add_left : ∀ b b' c : L, ip (b + b') c = ip b c + ip b' c := fun b b' c => by
    simp only [hipdef, ← map_add]
    exact congrArg _ (Subtype.ext (by simp [add_mul]))
  have hip_add_right : ∀ b c c' : L, ip b (c + c') = ip b c + ip b c' := fun b c c' => by
    simp only [hipdef, ← map_add]
    exact congrArg _ (Subtype.ext (by simp [mul_add]))
  have hip_smul : ∀ (b c : L) (r : ℂ), ip (r • b) c = starRingEnd ℂ r * ip b c := fun b c r => by
    have h : star ((r • b : L) : M.toStarSubalgebra) * c =
        starRingEnd ℂ r • (star (b : M.toStarSubalgebra) * c) := by
      rw [Submodule.coe_smul, star_smul, smul_mul_assoc]; rfl
    rw [← smul_eq_mul, hipdef, hipdef, ← map_smul]
    exact congrArg hτ.1.linearMap (Subtype.ext h)
  have hip_self : ∀ b : L, ip b b = (τ (star (b : M.toStarSubalgebra) * b)).toReal := fun b =>
    hτ.1.linearMap_apply_of_mem_finitePart
      (star_mul_self_mem_finitePart_iff.2 (hτ.1.coe_mem_sqIntegrable b))
  have hCS : ∀ b c : L, ‖ip b c‖ₑ ≤ traceGauge τ 2 (b : M.toStarSubalgebra) *
      traceGauge τ 2 (c : M.toStarSubalgebra) := fun b c => by
    let core : PreInnerProductSpace.Core ℂ L :=
      { inner := ip
        conj_inner_symm := fun b c => by
          simp only [hipdef]
          rw [← hτ.1.linearMap_star]
          exact congrArg _ (Subtype.ext (by simp))
        re_inner_nonneg := fun b => by
          rw [hip_self]; simp
        add_left := hip_add_left
        smul_left := fun b c r => by
          exact hip_smul b c r }
    have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ L _ _ _ core b c
    have h1 : ip c b = starRingEnd ℂ (ip b c) := (core.conj_inner_symm c b).symm
    change ‖ip b c‖ * ‖ip c b‖ ≤ RCLike.re (ip b b) * RCLike.re (ip c c) at h
    rw [h1, RCLike.norm_conj, hip_self, hip_self] at h
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
    have hb := hτ.1.coe_mem_sqIntegrable b
    have hc := hτ.1.coe_mem_sqIntegrable c
    rw [mem_sqIntegrable] at hb hc
    have h2 : ‖ip b c‖ₑ ^ (2 : ℝ) ≤ τ (star (b : M.toStarSubalgebra) * b) *
        τ (star (c : M.toStarSubalgebra) * c) := by
      rw [ENNReal.rpow_two, sq, ← ENNReal.ofReal_toReal hb.ne, ← ENNReal.ofReal_toReal hc.ne,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h
    rw [traceGauge_two, traceGauge_two, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    calc ‖ip b c‖ₑ = (‖ip b c‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
          (ENNReal.rpow_rpow_inv two_ne_zero _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow h2 (by norm_num)
  -- singular values: elementary facts from the definition
  have hanti : ∀ c : M.toStarSubalgebra, Antitone (singVal τ c) := fun c t t' htt =>
    iInf_mono fun e => iInf_mono fun _ => iInf_mono' fun h =>
      ⟨h.trans (ENNReal.ofReal_le_ofReal htt), le_rfl⟩
  have hproj : ∀ e : M.toStarSubalgebra, IsStarProjection e → ‖e‖ₑ ≤ 1 := fun e he => by
    have h := he.norm_le
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 h
  have hsvnorm : ∀ (c : M.toStarSubalgebra) (t : ℝ), singVal τ c t ≤ ‖c‖ₑ := fun c t => by
    have h2 : τ (1 - 1) ≤ ENNReal.ofReal t := by rw [sub_self, hτ.1.map_zero]; exact zero_le
    refine (iInf_le _ (1 : M.toStarSubalgebra)).trans ((iInf_le _ (IsStarProjection.one _)).trans
      ((iInf_le _ h2).trans ?_))
    rw [mul_one]
  have hsvadd : ∀ (b c : M.toStarSubalgebra) (t : ℝ),
      singVal τ (b + c) t - ‖c‖ₑ ≤ singVal τ b t := fun b c t => by
    refine le_iInf fun e => le_iInf fun he => le_iInf fun h => ?_
    rw [tsub_le_iff_right]
    refine (iInf_le _ e).trans ((iInf_le _ he).trans ((iInf_le _ h).trans ?_))
    rw [add_mul]
    refine (eNorm_add_le _ _).trans (add_le_add le_rfl ?_)
    calc ‖c * e‖ₑ ≤ ‖c‖ₑ * ‖e‖ₑ := by
          simp only [eNorm_eq_nnNorm]
          exact_mod_cast nnNorm_mul_le c e
      _ ≤ ‖c‖ₑ * 1 := by gcongr; exact hproj e he
      _ = _ := mul_one _
  have hsvle : ∀ (b c : M.toStarSubalgebra), star b * b ≤ star c * c → ∀ t,
      singVal τ b t ≤ singVal τ c t := fun b c hbc t => by
    refine iInf_mono fun e => iInf_mono fun he => iInf_mono fun _ => ?_
    have h : ‖b * e‖ * ‖b * e‖ ≤ ‖c * e‖ * ‖c * e‖ := by
      rw [← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self]
      refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_ (star_mul_self_nonneg _)
      have h1 := star_left_conjugate_le_conjugate hbc e
      simpa only [star_mul, mul_assoc] using h1
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (abs_le_of_sq_le_sq' (by simpa [sq] using h) (norm_nonneg _)).2
  -- functional calculus of `|x|`
  have hmulC : ∀ (b : M.toStarSubalgebra) (f g : ℝ≥0 → ℝ≥0), Continuous f → Continuous g →
      f 0 = 0 → g 0 = 0 → cfcₙ f b * cfcₙ g b = cfcₙ (fun r => f r * g r) b :=
    fun b f g hf hg hf0 hg0 => (cfcₙ_mul f g b hf.continuousOn hf0 hg.continuousOn hg0).symm
  have hsa : ∀ (b : M.toStarSubalgebra) (f : ℝ≥0 → ℝ≥0), star (cfcₙ f b) = cfcₙ f b := fun b f =>
    (cfcₙ_nonneg_of_predicate (f := f) (a := b)).isSelfAdjoint.star_eq
  have hsqf : ∀ (y : M.toStarSubalgebra) (f : ℝ≥0 → ℝ≥0), Continuous f → f 0 = 0 →
      star (y * cfcₙ f (CFC.abs y)) * (y * cfcₙ f (CFC.abs y)) =
        cfcₙ (fun r => (r * f r) * (r * f r)) (CFC.abs y) := fun y f hf hf0 => by
    have h0 := CFC.abs_nonneg y
    have h1 : cfcₙ (fun r : ℝ≥0 => r) (CFC.abs y) = CFC.abs y := cfcₙ_id' ℝ≥0 _
    have h2 : CFC.abs y * cfcₙ f (CFC.abs y) = cfcₙ (fun r => r * f r) (CFC.abs y) := by
      nth_rewrite 1 [← h1]
      exact hmulC _ _ _ continuous_id' hf rfl hf0
    calc _ = star (CFC.abs y * cfcₙ f (CFC.abs y)) * (CFC.abs y * cfcₙ f (CFC.abs y)) := by
          rw [star_mul, star_mul, h0.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star y),
            ← CFC.abs_mul_abs, mul_assoc, mul_assoc]
      _ = _ := by
          rw [h2, hsa]
          exact hmulC _ _ _ (continuous_id'.mul hf) (continuous_id'.mul hf) (by simp) (by simp)
  have hpowC : ∀ (b : M.toStarSubalgebra) (f : ℝ≥0 → ℝ≥0) (y : ℝ≥0), 0 ≤ b → 0 < y →
      Continuous f → f 0 = 0 → cfcₙ f b ^ y = cfcₙ (fun r => f r ^ (y : ℝ)) b :=
    fun b f y hb hy hf hf0 => by
    have hyc : Continuous fun r : ℝ≥0 => NNReal.nnrpow r y :=
      NNReal.continuous_rpow_const (NNReal.coe_nonneg _)
    have hy0 : NNReal.nnrpow 0 y = 0 := NNReal.zero_rpow (NNReal.coe_pos.2 hy).ne'
    rw [CFC.nnrpow_def, ← cfcₙ_comp' (fun r => NNReal.nnrpow r y) f b hyc.continuousOn hy0
      hf.continuousOn hf0]
  have hmonoC : ∀ (b : M.toStarSubalgebra) (f g : ℝ≥0 → ℝ≥0), Continuous f → Continuous g →
      f 0 = 0 → g 0 = 0 → (∀ r, f r ≤ g r) → cfcₙ f b ≤ cfcₙ g b :=
    fun b f g hf hg hf0 hg0 h =>
      cfcₙ_mono (fun r _ => h r) hf.continuousOn hg.continuousOn hf0 hg0
  have hnnC : ∀ (b : M.toStarSubalgebra) (f : ℝ≥0 → ℝ≥0), 0 ≤ cfcₙ f b := fun b f =>
    cfcₙ_nonneg_of_predicate
  have hidC : ∀ b : M.toStarSubalgebra, 0 ≤ b → cfcₙ (fun r : ℝ≥0 => r) b = b := fun b hb =>
    cfcₙ_id' ℝ≥0 b
  have habsq : ∀ y : M.toStarSubalgebra,
      cfcₙ (fun r : ℝ≥0 => r * r) (CFC.abs y) = star y * y := fun y => by
    rw [← hmulC _ _ _ continuous_id' continuous_id' rfl rfl, hidC _ (CFC.abs_nonneg y),
      CFC.abs_mul_abs]
  -- the truncation `x ↦ x g(|x|)`, `g(r) = (r - ε)₊ / max(r, ε)`
  let g : ℝ≥0 → ℝ≥0 → ℝ≥0 := fun ε r => (r - ε) * (max r ε)⁻¹
  have hinv : ∀ ε : ℝ≥0, 0 < ε → Continuous fun r : ℝ≥0 => (max r ε)⁻¹ := fun ε hε =>
    (continuous_id'.max continuous_const).inv₀ fun r => (hε.trans_le (le_max_right r ε)).ne'
  have hsubc : ∀ ε : ℝ≥0, Continuous fun r : ℝ≥0 => r - ε := fun ε => by fun_prop
  have hgc : ∀ ε, 0 < ε → Continuous (g ε) := fun ε hε => (hsubc ε).mul (hinv ε hε)
  have hg0 : ∀ ε, g ε 0 = 0 := fun ε => by simp [g]
  have hrg : ∀ ε, 0 < ε → ∀ r, r * g ε r = r - ε := fun ε hε r => by
    rcases le_total r ε with h | h
    · simp [g, tsub_eq_zero_of_le h]
    · have hr : r ≠ 0 := (hε.trans_le h).ne'
      simp only [g, max_eq_left h]
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hr, mul_one]
  let G : ℝ≥0 → M.toStarSubalgebra → M.toStarSubalgebra := fun ε y => y * cfcₙ (g ε) (CFC.abs y)
  have habs2 : ∀ y ∈ sqIntegrable τ, CFC.abs y ∈ sqIntegrable τ := fun y hy => by
    rw [mem_sqIntegrable] at hy ⊢
    rwa [(CFC.abs_nonneg y).isSelfAdjoint.star_eq, CFC.abs_mul_abs]
  -- `f(|y|) ∈ L²` when `f(r) = r j(r)`
  have hcfc2 : ∀ y ∈ sqIntegrable τ, ∀ f j : ℝ≥0 → ℝ≥0, Continuous j → j 0 = 0 →
      (∀ r, f r = r * j r) → cfcₙ f (CFC.abs y) ∈ sqIntegrable τ := fun y hy f j hj hj0 h => by
    have h1 : cfcₙ f (CFC.abs y) = CFC.abs y * cfcₙ j (CFC.abs y) := by
      nth_rewrite 2 [← hidC _ (CFC.abs_nonneg y)]
      rw [hmulC _ _ _ continuous_id' hj rfl hj0, funext h]
    rw [h1]; exact hτ.1.mul_mem_sqIntegrable_right _ (habs2 y hy)
  have hGdom : ∀ ε, 0 < ε → ∀ y ∈ sqIntegrable τ, G ε y ∈ domain τ := fun ε hε y hy => by
    have h1 : cfcₙ (g ε) (CFC.abs y) ∈ sqIntegrable τ :=
      hcfc2 y hy _ (fun r => g ε r * (max r ε)⁻¹) ((hgc ε hε).mul (hinv ε hε)) (by simp [hg0])
        fun r => by rw [← mul_assoc, hrg ε hε]
    have h2 := hτ.1.mul_star_mem_domain hy h1
    rwa [hsa] at h2
  have hGsq : ∀ ε, 0 < ε → ∀ y : M.toStarSubalgebra, star (y - G ε y) * (y - G ε y) =
      cfcₙ (fun r => min r ε * min r ε) (CFC.abs y) := fun ε hε y => by
    have hmc : Continuous fun r : ℝ≥0 => min r ε := by fun_prop
    set u := CFC.abs y with hu
    have hu0 : 0 ≤ u := CFC.abs_nonneg y
    have h1 : u * cfcₙ (g ε) u = cfcₙ (fun r => r - ε) u := by
      nth_rewrite 1 [← hidC _ hu0]
      rw [hmulC _ _ _ continuous_id' (hgc ε hε) rfl (hg0 ε), funext (hrg ε hε)]
    have h2 : u = cfcₙ (fun r => min r ε) u + u * cfcₙ (g ε) u := by
      rw [h1, ← cfcₙ_add _ _ u hmc.continuousOn (by simp) (hsubc ε).continuousOn (by simp)]
      nth_rewrite 1 [← hidC _ hu0]
      congr 1
      funext r
      rcases le_total r ε with h | h
      · simp [h, tsub_eq_zero_of_le h]
      · simp [h]
    have h3 : u - u * cfcₙ (g ε) u = cfcₙ (fun r => min r ε) u := by
      nth_rewrite 1 [h2]; rw [add_sub_cancel_right]
    calc star (y - G ε y) * (y - G ε y)
        = star (u - u * cfcₙ (g ε) u) * (u - u * cfcₙ (g ε) u) := by
          have h4 : star y * y = star u * u := by
            rw [hu0.isSelfAdjoint.star_eq, hu, CFC.abs_mul_abs]
          have h5 : ∀ v c : M.toStarSubalgebra, star (v - v * c) * (v - v * c) =
              star v * v - star v * v * c - star c * (star v * v) + star c * (star v * v) * c :=
            fun v c => by simp only [star_sub, star_mul]; noncomm_ring
          rw [show G ε y = y * cfcₙ (g ε) u from rfl, h5, h5, h4]
      _ = _ := by rw [h3, hsa, hmulC _ _ _ hmc hmc (by simp) (by simp)]
  have hGnorm : ∀ ε, 0 < ε → ∀ y : M.toStarSubalgebra, ‖y - G ε y‖ₑ ≤ ε := fun ε hε y => by
    have h1 : ‖y - G ε y‖₊ * ‖y - G ε y‖₊ ≤ ε * ε := by
      rw [← CStarRing.nnNorm_star_mul_self, hGsq _ hε]
      exact nnNorm_cfcₙ_nnreal_le fun r _ => mul_le_mul' (min_le_right _ _) (min_le_right _ _)
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact le_of_not_gt fun h => (mul_lt_mul'' h h zero_le zero_le).not_ge h1
  let e : ℕ → ℝ≥0 := fun j => 1 / ((j : ℝ≥0) + 1)
  have he0 : ∀ j, 0 < e j := fun j => by positivity
  have he : Filter.Tendsto (fun j => (e j : ℝ≥0∞)) Filter.atTop (nhds 0) := by
    rw [← ENNReal.coe_zero, ENNReal.tendsto_coe]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  -- `‖y - y g(|y|)‖₂ → 0`
  have hGlim : ∀ y ∈ sqIntegrable τ,
      Filter.Tendsto (fun j => traceGauge τ 2 (y - G (e j) y)) Filter.atTop (nhds 0) := by
    intro y hy
    have hI : ∀ c : M.toStarSubalgebra, ∫⁻ t in Set.Ioi (0 : ℝ), singVal τ c t ^ (2 : ℝ) =
        τ (star c * c) := fun c => by
      have h := lintegral_singVal_rpow H M τ hτ 2 two_pos c
      rwa [CFC.abs_nnrpow_two] at h
    have hlim : Filter.Tendsto (fun j => ∫⁻ t in Set.Ioi (0 : ℝ),
        singVal τ (y - G (e j) y) t ^ (2 : ℝ)) Filter.atTop
        (nhds (∫⁻ _ in Set.Ioi (0 : ℝ), (0 : ℝ≥0∞))) := by
      refine MeasureTheory.tendsto_lintegral_of_dominated_convergence
        (fun t => singVal τ y t ^ (2 : ℝ))
        (fun j => (hanti _).measurable.pow_const _) (fun j => .of_forall fun t => ?_) ?_
        (.of_forall fun t => ?_)
      · refine ENNReal.rpow_le_rpow (hsvle _ _ ?_ t) zero_le_two
        rw [hGsq _ (he0 j), ← habsq y]
        exact hmonoC _ _ _ (by fun_prop) (by fun_prop) (by simp) (by simp)
          fun r => mul_le_mul' (min_le_left _ _) (min_le_left _ _)
      · rw [hI]; exact (mem_sqIntegrable.1 hy).ne
      · have h1 : Filter.Tendsto (fun j => singVal τ (y - G (e j) y) t) Filter.atTop (nhds 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le)
            fun j => (hsvnorm _ t).trans (hGnorm _ (he0 j) y)
        have h2 := h1.ennrpow_const 2
        rwa [ENNReal.zero_rpow_of_pos two_pos] at h2
    simp only [hI, MeasureTheory.lintegral_zero] at hlim
    have h2 := hlim.ennrpow_const (2 : ℝ)⁻¹
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    simpa only [traceGauge_two] using h2
  -- the cut-off to the bands `|k| ≤ N` is symmetric
  obtain ⟨U, hUT, -, hUstar, -⟩ := semigroup_gns M τ T hτ hT
  have hfin : ∀ v : L, traceGauge τ 2 (v : M.toStarSubalgebra) < ∞ := fun v =>
    hmem2.2 (hτ.1.coe_mem_sqIntegrable v)
  have hTL : ∀ t (v : L), T t v ∈ L := fun t v => (hUT t v).1
  have hTsymm : ∀ t (v w : L), ip w ⟨T t v, hTL t v⟩ = ip ⟨T t w, hTL t w⟩ v := fun t v w => by
    have h1 : ∀ b c : L, ip b c = inner ℂ (hτ.1.toGNS b) (hτ.1.toGNS c) := fun b c => by
      rw [hτ.1.inner_toGNS, hτ.1.bitrace_apply]
    obtain ⟨_, e1⟩ := hUT t v
    obtain ⟨_, e2⟩ := hUT t w
    rw [h1, h1, ← e1, ← e2]
    have h2 := ContinuousLinearMap.adjoint_inner_left (U t) (hτ.1.toGNS v) (hτ.1.toGNS w)
    rw [← ContinuousLinearMap.star_eq_adjoint, hUstar] at h2
    exact h2.symm
  set P₀ : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra :=
    T (4 ^ (-N : ℤ)) - T (4 ^ (N + 1 : ℤ)) with hP₀
  have hPL : ∀ v : L, P₀ v ∈ L := fun v => L.sub_mem (hTL _ v) (hTL _ v)
  have hip_neg_left : ∀ b c : L, ip (-b) c = -ip b c := fun b c => by
    have h := hip_smul b c (-1)
    simpa using h
  have hip_neg_right : ∀ b c : L, ip b (-c) = -ip b c := fun b c => by
    have h := hip_add_right b c (-c)
    have h0 := hip_add_right b 0 0
    rw [add_zero, left_eq_add] at h0
    rw [add_neg_cancel, h0] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  have hPsymm : ∀ v w : L, ip w ⟨P₀ v, hPL v⟩ = ip ⟨P₀ w, hPL w⟩ v := fun v w => by
    have e : ∀ b : L, (⟨P₀ b, hPL b⟩ : L) =
        ⟨T (4 ^ (-N : ℤ)) b, hTL _ b⟩ + -⟨T (4 ^ (N + 1 : ℤ)) b, hTL _ b⟩ := fun b =>
      Subtype.ext (sub_eq_add_neg _ _)
    rw [e, e, hip_add_right, hip_add_left, hip_neg_right, hip_neg_left, hTsymm, hTsymm]
  have hP3L : ∀ v : L, (P₀ ^ 3) v ∈ L := fun v => hPL ⟨_, hPL ⟨_, hPL v⟩⟩
  have hP3symm : ∀ v w : L, ip w ⟨(P₀ ^ 3) v, hP3L v⟩ = ip ⟨(P₀ ^ 3) w, hP3L w⟩ v := fun v w =>
    (hPsymm ⟨_, hPL ⟨_, hPL v⟩⟩ w).trans ((hPsymm ⟨_, hPL v⟩ ⟨_, hPL w⟩).trans
      (hPsymm v ⟨_, hPL ⟨_, hPL w⟩⟩))
  -- `A'` maps `L² ∩ M` to itself and commutes with the cut-off
  have hA'L : ∀ v : L, A' v ∈ L := fun v => hmk (hmem2.1
    ((hA2 v (hfin v)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hfin v))))
  have hPA' : ∀ v : L, A' (P₀ v) = P₀ (A' v) := fun v => by
    simp only [P₀, LinearMap.sub_apply, map_sub, hcomm _ _ (hfin v)]
  have hP3A' : ∀ v : L, A' ((P₀ ^ 3) v) = (P₀ ^ 3) (A' v) := fun v => by
    change A' (P₀ (P₀ (P₀ v))) = P₀ (P₀ (P₀ (A' v)))
    rw [hPA' ⟨_, hPL ⟨_, hPL v⟩⟩, hPA' ⟨_, hPL v⟩, hPA' v]
  -- Hölder's inequality `|⟨w, v⟩| ≤ C ‖v‖_p ‖w‖_q`
  have hpw : ∀ (b : M.toStarSubalgebra) (y : ℝ≥0), b ^ y = cfcₙ (fun r : ℝ≥0 => r ^ (y : ℝ)) b :=
    fun b y => rfl
  have hD0 : (NNReal.sqrt (C₁ + 1) : ℝ≥0∞) ≠ 0 := by
    rw [ENNReal.coe_ne_zero]; exact (NNReal.sqrt_pos.2 (by positivity)).ne'
  have hHolder : ∀ v w : L, ‖ip w v‖ₑ ≤ NNReal.sqrt (C₁ + 1) *
      traceGauge τ p (v : M.toStarSubalgebra) * traceGauge τ q (w : M.toStarSubalgebra) := by
    intro v w
    rcases eq_or_ne (traceGauge τ p (v : M.toStarSubalgebra)) ∞ with hv | hv
    · rcases eq_or_ne (traceGauge τ q (w : M.toStarSubalgebra)) 0 with hw | hw
      · have h1 : w = 0 := Subtype.ext ((traceGauge_eq_zero_iff hτ.1.map_zero hτ.2.1 hq0).1 hw)
        have h2 : ip 0 v = 0 := by
          have h := hip_add_left 0 0 v
          rwa [add_zero, left_eq_add] at h
        rw [h1, h2]; simp
      · rw [hv, ENNReal.mul_top hD0, ENNReal.top_mul hw]; exact le_top
    have hv2 := hτ.1.coe_mem_sqIntegrable v
    have hw2 := hτ.1.coe_mem_sqIntegrable w
    set u := CFC.abs (v : M.toStarSubalgebra) with hu
    have hu0 : 0 ≤ u := CFC.abs_nonneg _
    set P := traceGauge τ p (v : M.toStarSubalgebra) with hP
    set W := traceGauge τ q (w : M.toStarSubalgebra) with hW
    have hPp : τ (cfcₙ (fun r : ℝ≥0 => r ^ (p : ℝ)) u) = P ^ (p : ℝ) := by
      rw [hP, traceGauge_def, ENNReal.rpow_inv_rpow hp0'.ne', hpw]
    -- the bound for the truncated element
    have hmain2 : ∀ (ε : ℝ≥0) (hε : 0 < ε), ‖ip w ⟨G ε v,
        hmk (hτ.1.domain_subset_sqIntegrable (hGdom ε hε v hv2))⟩‖ₑ ≤
          NNReal.sqrt (C₁ + 1) * P * W := by
      intro ε hε
      have hpc : Continuous fun r : ℝ≥0 => r ^ (p / 2 : ℝ) :=
        NNReal.continuous_rpow_const (by positivity)
      have hrc : Continuous fun r : ℝ≥0 => r ^ (1 - p / 2 : ℝ) :=
        NNReal.continuous_rpow_const (by linarith)
      let m : ℝ≥0 → ℝ≥0 := fun r => (r - ε) ^ (p / 2 : ℝ) * (max r ε)⁻¹
      let l : ℝ≥0 → ℝ≥0 := fun r => (r - ε) ^ (1 - p / 2 : ℝ)
      have hm : Continuous m := (hpc.comp (hsubc ε)).mul (hinv ε hε)
      have hl : Continuous l := hrc.comp (hsubc ε)
      have hm0 : m 0 = 0 := by
        simp [m, NNReal.zero_rpow (show (p / 2 : ℝ) ≠ 0 by positivity)]
      have hl0 : l 0 = 0 := by
        simp [l, NNReal.zero_rpow (show (1 - p / 2 : ℝ) ≠ 0 by linarith)]
      have hml : cfcₙ (g ε) u = cfcₙ m u * cfcₙ l u := by
        rw [hmulC _ _ _ hm hl hm0 hl0]
        congr 1
        funext r
        have h1 : (r - ε) ^ (p / 2 : ℝ) * (r - ε) ^ (1 - p / 2 : ℝ) = r - ε := by
          rw [← NNReal.rpow_add_of_nonneg _ (by positivity) (by linarith)]
          simp
        calc g ε r = ((r - ε) ^ (p / 2 : ℝ) * (r - ε) ^ (1 - p / 2 : ℝ)) * (max r ε)⁻¹ := by
              rw [h1]
          _ = m r * l r := by simp only [m, l]; ring
      have hvm : (v : M.toStarSubalgebra) * cfcₙ m u ∈ sqIntegrable τ :=
        hτ.1.mul_mem_sqIntegrable_right _ hv2
      have hwl : (w : M.toStarSubalgebra) * cfcₙ l u ∈ sqIntegrable τ :=
        hτ.1.mul_mem_sqIntegrable_right _ hw2
      -- traciality
      have h1 : ip w ⟨G ε v, hmk (hτ.1.domain_subset_sqIntegrable (hGdom ε hε v hv2))⟩ =
          ip ⟨(w : M.toStarSubalgebra) * cfcₙ l u, hmk hwl⟩
            ⟨(v : M.toStarSubalgebra) * cfcₙ m u, hmk hvm⟩ := by
        have h := hτ.1.linearMap_mul_comm (hτ.1.star_mul_mem_domain hvm hw2) (cfcₙ l u)
        refine (congrArg hτ.1.linearMap (Subtype.ext ?_)).trans
          (h.trans (congrArg hτ.1.linearMap (Subtype.ext ?_)))
        · change star (w : M.toStarSubalgebra) * ((v : M.toStarSubalgebra) * cfcₙ (g ε) u) = _
          rw [hml]; simp only [mul_assoc]
        · change _ = star ((w : M.toStarSubalgebra) * cfcₙ l u) * _
          rw [star_mul, hsa, mul_assoc]
      have hrpc : Continuous fun r : ℝ≥0 => r ^ (p : ℝ) := NNReal.continuous_rpow_const hp0'.le
      have hrp0 : (0 : ℝ≥0) ^ (p : ℝ) = 0 := NNReal.zero_rpow hp0'.ne'
      -- `‖v m(u)‖₂² ≤ τ(u^p)`
      have h2 : traceGauge τ 2 ((v : M.toStarSubalgebra) * cfcₙ m u) ≤ P ^ (p / 2 : ℝ) := by
        have h3 : τ (star ((v : M.toStarSubalgebra) * cfcₙ m u) * (v * cfcₙ m u)) ≤
            P ^ (p : ℝ) := by
          rw [hsqf _ m hm hm0, ← hPp]
          refine hτ.1.mono (hnnC _ _) (hmonoC _ _ _ ((continuous_id'.mul hm).mul
            (continuous_id'.mul hm)) hrpc (by simp) hrp0 fun r => ?_)
          have h4 : r * m r ≤ r ^ (p / 2 : ℝ) := by
            calc r * m r = (r - ε) ^ (p / 2 : ℝ) * (r * (max r ε)⁻¹) := by simp only [m]; ring
              _ ≤ r ^ (p / 2 : ℝ) * 1 := by
                  gcongr
                  · exact tsub_le_self
                  · rw [← div_eq_mul_inv]
                    exact div_le_one_of_le₀ (le_max_left _ _) zero_le
              _ = _ := mul_one _
          calc r * m r * (r * m r) ≤ r ^ (p / 2 : ℝ) * r ^ (p / 2 : ℝ) := mul_le_mul' h4 h4
            _ = r ^ (p : ℝ) := by
                rw [← NNReal.rpow_add_of_nonneg _ (by positivity) (by positivity)]; congr 1; ring
        rw [traceGauge_two]
        refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans_eq ?_
        rw [← ENNReal.rpow_mul]; congr 1
      -- `‖w l(u)‖₂² ≤ C₁ ‖l(u)²‖_{(q/2)'} ‖w* w‖_{q/2}`
      have h3 : traceGauge τ 2 ((w : M.toStarSubalgebra) * cfcₙ l u) ≤
          NNReal.sqrt (C₁ + 1) * P ^ (1 - p / 2 : ℝ) * W := by
        let a' : M.toStarSubalgebra := cfcₙ (fun r => l r * l r) u
        have ha0 : 0 ≤ a' := hnnC _ _
        have hsq : CFC.sqrt a' = cfcₙ l u :=
          CFC.sqrt_unique (hmulC _ _ _ hl hl hl0 hl0) (hnnC _ _)
        have h4 := hC₁ H M τ hτ a' (star (w : M.toStarSubalgebra) * w) ha0 (star_mul_self_nonneg _)
        have hs0 : 0 < (q / 2).conjExponent := by
          rw [← NNReal.coe_pos, hs']; exact div_pos hp0' (by linarith)
        have h5 : traceGauge τ (q / 2).conjExponent a' ≤ P ^ (2 - p : ℝ) := by
          have h6 : τ (CFC.abs a' ^ (q / 2).conjExponent) ≤ P ^ (p : ℝ) := by
            have h9 : a' ^ (q / 2).conjExponent =
                cfcₙ (fun r => (l r * l r) ^ ((q / 2).conjExponent : ℝ)) u :=
              hpowC _ _ _ hu0 hs0 (hl.mul hl) (by simp [hl0])
            rw [CFC.abs_of_nonneg a' ha0, h9, ← hPp]
            have hc1 : Continuous fun r => (l r * l r) ^ ((q / 2).conjExponent : ℝ) :=
              (NNReal.continuous_rpow_const (NNReal.coe_nonneg _)).comp (hl.mul hl)
            refine hτ.1.mono (hnnC _ _) (hmonoC _ _ _ hc1 hrpc ?_ hrp0 fun r => ?_)
            · simp [hl0, NNReal.zero_rpow (NNReal.coe_pos.2 hs0).ne']
            · have h7 : l r * l r = (r - ε) ^ (2 - p : ℝ) := by
                simp only [l]
                rw [← NNReal.rpow_add_of_nonneg _ (by linarith) (by linarith)]; congr 1; ring
              rw [h7, ← NNReal.rpow_mul, hs', mul_div_cancel₀ _ (by linarith)]
              exact NNReal.rpow_le_rpow tsub_le_self hp0'.le
          rw [traceGauge_def]
          refine (ENNReal.rpow_le_rpow h6 (by positivity)).trans_eq ?_
          rw [← ENNReal.rpow_mul, hs']; congr 1
          field_simp
        have h6 : traceGauge τ (q / 2) (star (w : M.toStarSubalgebra) * w) = W ^ (2 : ℝ) := by
          have h7 : CFC.abs (star (w : M.toStarSubalgebra) * w) ^ (q / 2) =
              CFC.abs (w : M.toStarSubalgebra) ^ q := by
            rw [CFC.abs_of_nonneg _ (star_mul_self_nonneg _), ← habsq,
              hpowC _ _ _ (CFC.abs_nonneg _) (by positivity) (by fun_prop) (by simp), hpw]
            congr 1
            funext r
            rw [← sq, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]
            congr 1
            push_cast
            ring
          rw [traceGauge_def, h7, hW, traceGauge_def, ← ENNReal.rpow_mul]
          congr 1
          push_cast
          field_simp
        have h7 : τ (star ((w : M.toStarSubalgebra) * cfcₙ l u) * (w * cfcₙ l u)) ≤
            (C₁ + 1 : ℝ≥0) * P ^ (2 - p : ℝ) * W ^ (2 : ℝ) := by
          rw [hsq] at h4
          have h8 : star ((w : M.toStarSubalgebra) * cfcₙ l u) * (w * cfcₙ l u) =
              cfcₙ l u * (star (w : M.toStarSubalgebra) * w) * cfcₙ l u := by
            rw [star_mul, hsa]; simp only [mul_assoc]
          rw [h8]
          refine h4.trans ?_
          rw [h6]
          gcongr
          exact le_self_add
        rw [traceGauge_two]
        refine (ENNReal.rpow_le_rpow h7 (by norm_num)).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_rpow_inv two_ne_zero,
          ← ENNReal.rpow_mul]
        congr 2
        · rw [NNReal.sqrt_eq_rpow, ENNReal.coe_rpow_of_nonneg _ (by norm_num), one_div]
        · congr 1; ring
      rw [h1]
      refine (hCS _ _).trans ((mul_le_mul' h3 h2).trans_eq ?_)
      calc _ = NNReal.sqrt (C₁ + 1) * (P ^ (1 - p / 2 : ℝ) * P ^ (p / 2 : ℝ)) * W := by ring
        _ = _ := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by positivity), sub_add_cancel,
              ENNReal.rpow_one]
    -- remove the truncation
    have hle : ∀ j, ‖ip w v‖ₑ ≤ traceGauge τ 2 (w : M.toStarSubalgebra) *
        traceGauge τ 2 ((v : M.toStarSubalgebra) - G (e j) v) +
          NNReal.sqrt (C₁ + 1) * P * W := fun j => by
      let v' : L := ⟨G (e j) v,
        hmk (hτ.1.domain_subset_sqIntegrable (hGdom (e j) (he0 j) v hv2))⟩
      have h1 : ip w v = ip w (v - v') + ip w v' := by rw [← hip_add_right, sub_add_cancel]
      rw [h1]
      exact (eNorm_add_le _ _).trans (add_le_add (hCS w (v - v')) (hmain2 (e j) (he0 j)))
    have hlim := (ENNReal.Tendsto.const_mul (a := traceGauge τ 2 (w : M.toStarSubalgebra))
      (hGlim v hv2) (Or.inr (hmem2.2 hw2).ne)).add_const (NNReal.sqrt (C₁ + 1) * P * W : ℝ≥0∞)
    rw [mul_zero, zero_add] at hlim
    exact ge_of_tendsto' hlim hle
  -- the element `z = P₀³ (A x)` and the bound `|⟨y, z⟩| ≤ N₀ ‖y‖_q`
  let x₀ : L := ⟨x, hmk (hmem2.1 hx)⟩
  let Ax : L := ⟨A x, hmk (hmem2.1 (hAfin x hx))⟩
  let z : L := ⟨(P₀ ^ 3) (A x), hP3L Ax⟩
  have hz : (z : M.toStarSubalgebra) = (P₀ ^ 3) (A x) := rfl
  let c₀ : ℝ≥0 := C₀ * (K + 1) ^ 2 * Q
  let N₀ : ℝ≥0∞ := NNReal.sqrt (C₁ + 1) * traceGauge τ p x * c₀
  have hN : ∀ y : L, ‖ip y z‖ₑ ≤ N₀ * traceGauge τ q (y : M.toStarSubalgebra) := fun y => by
    have h1 : ip y z = ip ⟨A' ((P₀ ^ 3) y), hA'L ⟨_, hP3L y⟩⟩ x₀ :=
      (hP3symm Ax y).trans (hadj x ((P₀ ^ 3) y) hx (hfin ⟨_, hP3L y⟩) _ _)
    rw [h1]
    refine (hHolder x₀ _).trans ?_
    refine (mul_le_mul' le_rfl ((congrArg (traceGauge τ q) (hP3A' y)).trans_le
      (hmain y (hfin y)))).trans_eq ?_
    simp only [N₀, c₀, x₀, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_one,
      mul_assoc]
  have hz2 := hτ.1.coe_mem_sqIntegrable z
  have habsC : ∀ (y : M.toStarSubalgebra) (f : ℝ≥0 → ℝ≥0), Continuous f → f 0 = 0 →
      CFC.abs (y * cfcₙ f (CFC.abs y)) = cfcₙ (fun r => r * f r) (CFC.abs y) := fun y f hf hf0 =>
    CFC.sqrt_unique ((hmulC _ _ _ (continuous_id'.mul hf) (continuous_id'.mul hf) (by simp)
      (by simp)).trans (hsqf y f hf hf0).symm) (hnnC _ _)
  have hppc : Continuous fun r : ℝ≥0 => r ^ (p : ℝ) := NNReal.continuous_rpow_const hp0'.le
  have hpp0 : (0 : ℝ≥0) ^ (p : ℝ) = 0 := NNReal.zero_rpow hp0'.ne'
  -- the norming element `y = z k(|z|)`, `k(r) = (r - ε)₊^p / max(r, ε)²`
  have hnorming : ∀ ε : ℝ≥0, 0 < ε →
      τ (cfcₙ (fun r => (r - ε) ^ (p : ℝ)) (CFC.abs (z : M.toStarSubalgebra))) ≤
        N₀ ^ (p : ℝ) := by
    intro ε hε
    set u := CFC.abs (z : M.toStarSubalgebra) with hu
    have hu0 : 0 ≤ u := CFC.abs_nonneg _
    let f : ℝ≥0 → ℝ≥0 := fun r => (r - ε) ^ (p : ℝ)
    let j : ℝ≥0 → ℝ≥0 := fun r => f r * (max r ε)⁻¹ * (max r ε)⁻¹
    have hf : Continuous f := hppc.comp (hsubc ε)
    have hf0 : f 0 = 0 := by simp [f, hpp0]
    have hj : Continuous j := (hf.mul (hinv ε hε)).mul (hinv ε hε)
    have hj0 : j 0 = 0 := by simp [j, hf0]
    change τ (cfcₙ f u) ≤ _
    set I := τ (cfcₙ f u) with hI
    let y : L := ⟨z * cfcₙ j u, hmk (hτ.1.mul_mem_sqIntegrable_right _ hz2)⟩
    have hyz : star (y : M.toStarSubalgebra) * z = cfcₙ f u := by
      change star ((z : M.toStarSubalgebra) * cfcₙ j u) * z = _
      rw [star_mul, hsa, mul_assoc, ← habsq, hmulC _ _ _ hj (by fun_prop) hj0 (by simp)]
      congr 1
      funext r
      rcases le_total r ε with h | h
      · simp [j, f, tsub_eq_zero_of_le h, hpp0]
      · have hr : r ≠ 0 := (hε.trans_le h).ne'
        simp only [j, max_eq_left h]
        field_simp
    have hdom' : cfcₙ f u ∈ domain τ := by
      rw [← hyz]; exact hτ.1.star_mul_mem_domain hz2 (hτ.1.coe_mem_sqIntegrable y)
    have hfp : cfcₙ f u ∈ finitePart τ :=
      (hτ.1.mem_domain_iff_of_nonneg (hnnC _ _)).1 hdom'
    have hItop : I ≠ ∞ := (mem_finitePart.1 hfp).2.ne
    have h1 : ‖ip y z‖ₑ = I := by
      have h2 : ip y z = (I.toReal : ℂ) :=
        (congrArg hτ.1.linearMap (Subtype.ext hyz)).trans
          (hτ.1.linearMap_apply_of_mem_finitePart hfp)
      rw [h2, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hItop]
    have h2 : traceGauge τ q (y : M.toStarSubalgebra) ≤ I ^ (q : ℝ)⁻¹ := by
      rw [traceGauge_def]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have hrj : Continuous fun r => r * j r := continuous_id'.mul hj
      have h3 : CFC.abs (y : M.toStarSubalgebra) ^ q = cfcₙ (fun r => (r * j r) ^ (q : ℝ)) u := by
        change CFC.abs ((z : M.toStarSubalgebra) * cfcₙ j u) ^ q = _
        rw [habsC _ _ hj hj0]
        exact hpowC _ _ _ hu0 hq0 hrj (by simp)
      rw [h3]
      refine hτ.1.mono (hnnC _ _) (hmonoC _ _ _
        ((NNReal.continuous_rpow_const hq0'.le).comp hrj) hf
        (by simp [NNReal.zero_rpow hq0'.ne']) hf0 fun r => ?_)
      have h4 : r * j r ≤ (r - ε) ^ (p - 1 : ℝ) := by
        have h5 : f r = (r - ε) ^ (p - 1 : ℝ) * (r - ε) := by
          have h6 := NNReal.rpow_add_of_nonneg (r - ε) (show (0 : ℝ) ≤ p - 1 by linarith)
            zero_le_one
          rwa [sub_add_cancel, NNReal.rpow_one] at h6
        calc r * j r = (r - ε) ^ (p - 1 : ℝ) * ((r - ε) * (max r ε)⁻¹) * (r * (max r ε)⁻¹) := by
              simp only [j, h5]; ring
          _ ≤ (r - ε) ^ (p - 1 : ℝ) * 1 * 1 := by
              gcongr
              · rw [← div_eq_mul_inv]
                exact div_le_one_of_le₀ (tsub_le_self.trans (le_max_left _ _)) zero_le
              · rw [← div_eq_mul_inv]
                exact div_le_one_of_le₀ (le_max_left _ _) zero_le
          _ = _ := by ring
      calc (r * j r) ^ (q : ℝ) ≤ ((r - ε) ^ (p - 1 : ℝ)) ^ (q : ℝ) :=
            NNReal.rpow_le_rpow h4 hq0'.le
        _ = f r := by rw [← NNReal.rpow_mul, hpq]
    have h3 : I ≤ N₀ * I ^ (q : ℝ)⁻¹ := by
      exact h1.symm.trans_le ((hN y).trans (mul_le_mul' le_rfl h2))
    rcases eq_or_ne I 0 with hI0 | hI0
    · rw [hI0]; exact zero_le
    have h4 : I ^ (p : ℝ)⁻¹ ≤ N₀ := by
      have h5 : I ^ (q : ℝ)⁻¹ ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hI0) hItop).ne'
      have h6 : I ^ (q : ℝ)⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hItop
      refine (ENNReal.mul_le_mul_iff_left h5 h6).1 ?_
      rw [← ENNReal.rpow_add _ _ hI0 hItop, hpqinv, ENNReal.rpow_one]
      exact h3
    calc I = (I ^ (p : ℝ)⁻¹) ^ (p : ℝ) := (ENNReal.rpow_inv_rpow hp0'.ne' _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow h4 hp0'.le
  -- `ε → 0` through singular values
  have hsvI : ∀ j, ∫⁻ t in Set.Ioi (0 : ℝ), (singVal τ (z : M.toStarSubalgebra) t - e j) ^ (p : ℝ) ≤
      N₀ ^ (p : ℝ) := fun j => by
    have h1 : CFC.abs (G (e j) z) ^ p =
        cfcₙ (fun r => (r - e j) ^ (p : ℝ)) (CFC.abs (z : M.toStarSubalgebra)) := by
      change CFC.abs ((z : M.toStarSubalgebra) * cfcₙ (g (e j)) _) ^ p = _
      rw [habsC _ _ (hgc _ (he0 j)) (hg0 _), funext (hrg _ (he0 j))]
      exact hpowC _ _ _ (CFC.abs_nonneg _) hp0 (hsubc _) (by simp)
    refine le_trans ?_ (hnorming (e j) (he0 j))
    rw [← h1, ← lintegral_singVal_rpow H M τ hτ p hp0]
    refine MeasureTheory.lintegral_mono fun t => ENNReal.rpow_le_rpow ?_ hp0'.le
    have h2 := hsvadd (G (e j) z) ((z : M.toStarSubalgebra) - G (e j) z) t
    rw [add_sub_cancel] at h2
    exact (tsub_le_tsub_left (hGnorm (e j) (he0 j) z) _).trans h2
  have hfatou : τ (CFC.abs (z : M.toStarSubalgebra) ^ p) ≤ N₀ ^ (p : ℝ) := by
    rw [← lintegral_singVal_rpow H M τ hτ p hp0]
    have h1 : ∀ t, Filter.Tendsto (fun j => (singVal τ (z : M.toStarSubalgebra) t - e j) ^ (p : ℝ))
        Filter.atTop (nhds (singVal τ (z : M.toStarSubalgebra) t ^ (p : ℝ))) := fun t => by
      have h2 := ENNReal.Tendsto.sub
        (tendsto_const_nhds (x := singVal τ (z : M.toStarSubalgebra) t)) he
        (Or.inr ENNReal.zero_ne_top)
      rw [tsub_zero] at h2
      exact h2.ennrpow_const _
    calc _ = ∫⁻ t in Set.Ioi (0 : ℝ), Filter.liminf (fun j =>
            (singVal τ (z : M.toStarSubalgebra) t - e j) ^ (p : ℝ)) Filter.atTop :=
          MeasureTheory.lintegral_congr fun t => (h1 t).liminf_eq.symm
      _ ≤ Filter.liminf (fun j => ∫⁻ t in Set.Ioi (0 : ℝ),
            (singVal τ (z : M.toStarSubalgebra) t - e j) ^ (p : ℝ)) Filter.atTop :=
          MeasureTheory.lintegral_liminf_le fun j =>
            ((hanti _).measurable.sub_const _).pow_const _
      _ ≤ _ := Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => by
          obtain ⟨j, hj⟩ := hb.exists
          exact hj.trans (hsvI j)
  rw [← hz, traceGauge_def]
  refine (ENNReal.rpow_le_rpow hfatou (by positivity)).trans_eq ?_
  rw [ENNReal.rpow_rpow_inv hp0'.ne']
  simp only [N₀, c₀]
  push_cast
  ring

end GSSpectral.Operator
