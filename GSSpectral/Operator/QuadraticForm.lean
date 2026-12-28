module

public import GSSpectral.Operator.OneScaleBound

/-!
# The quadratic form at one scale

`quadraticForm_le_iSup_semigroup` — the one-scale bound that `traceGauge_sum_pieces_le` assumes
(blueprint `L:vs` with `H:SG`(ii)), from the kernel bound, the pairing formula, Lemma 2.1 at the
origin, and hypotheses (c) and (d).
-/

@[expose] public section

open scoped ENNReal NNReal
open TauCeti

namespace GSSpectral.Operator

universe u v

set_option maxHeartbeats 1000000 in
-- one long proof: duality at one scale, then the passage from `L¹ ∩ M` to `L² ∩ M`
/-- **Quadratic form at one scale** (`L:vs`, with `H:SG`(ii)), in the form that
`traceGauge_sum_pieces_le` assumes. `S` is one piece of the multiplier, with symbol `B = Ψ_j A`;
`κ` bounds the smoothness condition `E:K` at this scale. -/
theorem quadraticForm_le_iSup_semigroup :
    ∀ n s : ℝ≥0, s < n → n < 2 * s → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (H' : Type v) [NormedAddCommGroup H']
      [InnerProductSpace ℂ H'] [CompleteSpace H'] (M : VonNeumannAlgebra H)
      (M' : VonNeumannAlgebra H') (τ : M.toStarSubalgebra → ℝ≥0∞)
      (τ' : M'.toStarSubalgebra → ℝ≥0∞) (hτ : IsNSFTrace M τ) (hτ' : IsNSFTrace M' τ')
      (Φ : FourierPair M τ M' τ' hτ.1 hτ'.1) (V : ℝ≥0) (_ : 0 < V) (D : LengthPVM M τ n V)
      (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (CG CCS κ ρ : ℝ≥0)
      (B B' : domain τ') (S : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra), 0 < ρ →
      Φ.DominatesBalls D T CG → Φ.CorrCauchySchwarz D CCS → Φ.IsBessel D s ρ B B' →
      lorentzGauge τ' (B' : M'.toStarSubalgebra) ((n / s : ℝ≥0) : ℝ≥0∞) 1 ≤
        ((κ * ρ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) →
      Φ.IsMultiplier B S →
      ∀ x b : M.toStarSubalgebra, traceGauge τ 2 x < ∞ → 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * (star (S x) * S x) * CFC.sqrt b) ≤
            ((C * κ * V ^ ((s / n : ℝ) - 1 / 2) * NNReal.sqrt (CCS * CG) : ℝ≥0) : ℝ≥0∞) ^ 2 *
              ⨆ t, τ (CFC.sqrt (star x * x) * T t b * CFC.sqrt (star x * x)) ∧
        τ (CFC.sqrt b * (S x * star (S x)) * CFC.sqrt b) ≤
            ((C * κ * V ^ ((s / n : ℝ) - 1 / 2) * NNReal.sqrt (CCS * CG) : ℝ≥0) : ℝ≥0∞) ^ 2 *
              ⨆ t, τ (CFC.sqrt (x * star x) * T t b * CFC.sqrt (x * star x)) := by
  intro n s hsn hns
  obtain ⟨C₁, hC₁⟩ := lorentzGauge_mul_weight_le_maxOrigin.{u} n s hsn hns
  obtain ⟨C₂, hC₂⟩ := exists_kernel_lorentzGauge_le.{u, v} n s hsn hns
  refine ⟨C₁ * C₂, fun H _ _ _ H' _ _ _ M M' τ τ' hτ hτ' Φ V hV D T CG CCS κ ρ B B' S hρ hG hCS hB
    hκ hS x b hx hb hbτ => ?_⟩
  have hs0 : 0 < s := pos_of_mul_pos_right ((zero_le).trans_lt hns) zero_le
  have hr1 : 1 < n / s := (one_lt_div hs0).2 hsn
  -- cut-off of an `L²` element to `L¹`
  have hconv : ∀ x : M.toStarSubalgebra, τ (star x * x) < ∞ → ∀ δ : ℝ≥0, 0 < δ →
      ∃ g : M.toStarSubalgebra, 0 ≤ g ∧ ‖g‖ ≤ 1 ∧ g * g ≤ 1 ∧ τ g < ∞ ∧
        g * (star x * x) * g ≤ star x * x ∧ τ (star (x - x * g) * (x - x * g)) ≤ δ := by
    intro x hx δ hδ
    set A := star x * x with hAdef
    have hA : 0 ≤ A := star_mul_self_nonneg x
    have hAs : IsSelfAdjoint A := hA.isSelfAdjoint
    have hsp : ∀ u ∈ spectrum ℝ A, 0 ≤ u := fun u hu => spectrum_nonneg_of_nonneg hA hu
    have hid : cfc (fun u : ℝ => u) A = A := cfc_id' ℝ A
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℕ → ℝ, ∀ k, ε k = ((k : ℝ) + 1)⁻¹ := ⟨_, fun _ => rfl⟩
    have hε : ∀ k, 0 < ε k := fun k => by rw [hεdef]; positivity
    have hden : ∀ k, ContinuousOn (fun u : ℝ => u + ε k) (spectrum ℝ A) := fun k =>
      (continuous_id.add continuous_const).continuousOn
    have hc1 : ∀ k, ContinuousOn (fun u : ℝ => u / (u + ε k)) (spectrum ℝ A) := fun k =>
      continuousOn_id.div (hden k) fun u hu => (add_pos_of_nonneg_of_pos (hsp u hu) (hε k)).ne'
    have hc2 : ∀ k, ContinuousOn (fun u : ℝ => ε k / (u + ε k)) (spectrum ℝ A) := fun k =>
      continuousOn_const.div (hden k)
        fun u hu => (add_pos_of_nonneg_of_pos (hsp u hu) (hε k)).ne'
    have hcR : ∀ k, ContinuousOn (fun u : ℝ => ε k / (u + ε k) * u * (ε k / (u + ε k)))
        (spectrum ℝ A) := fun k => ((hc2 k).mul continuousOn_id).mul (hc2 k)
    have hcy : ∀ k, ContinuousOn (fun u : ℝ => u - ε k / (u + ε k) * u * (ε k / (u + ε k)))
        (spectrum ℝ A) := fun k => continuousOn_id.sub (hcR k)
    have hle1 : ∀ k u, 0 ≤ u → ε k / (u + ε k) ≤ 1 := fun k u hu =>
      (div_le_one (add_pos_of_nonneg_of_pos hu (hε k))).2 (le_add_of_nonneg_left hu)
    have h0e : ∀ k u, 0 ≤ u → 0 ≤ ε k / (u + ε k) := fun k u hu =>
      div_nonneg (hε k).le (add_nonneg hu (hε k).le)
    -- the error `R k` and its complement `y k`
    let R : ℕ → M.toStarSubalgebra := fun k =>
      cfc (fun u : ℝ => ε k / (u + ε k) * u * (ε k / (u + ε k))) A
    let y : ℕ → M.toStarSubalgebra := fun k =>
      cfc (fun u : ℝ => u - ε k / (u + ε k) * u * (ε k / (u + ε k))) A
    have hR0 : ∀ k, 0 ≤ R k := fun k => cfc_nonneg fun u hu =>
      mul_nonneg (mul_nonneg (h0e k u (hsp u hu)) (hsp u hu)) (h0e k u (hsp u hu))
    have hRle : ∀ k u, 0 ≤ u → ε k / (u + ε k) * u * (ε k / (u + ε k)) ≤ u := fun k u hu => by
      have h1 := hle1 k u hu
      have h2 := h0e k u hu
      calc _ ≤ 1 * u * 1 := by gcongr
        _ = u := by ring
    have hy0 : ∀ k, 0 ≤ y k := fun k => cfc_nonneg fun u hu =>
      sub_nonneg.2 (hRle k u (hsp u hu))
    have hyR : ∀ k, y k + R k = A := fun k => by
      have h : y k = A - R k := by
        change cfc _ A = _
        rw [cfc_sub (fun u : ℝ => u) _ A continuousOn_id (hcR k), hid]
      rw [h, sub_add_cancel]
    have hymono : Monotone y := fun k l hkl => by
      refine cfc_mono (fun u hu => ?_) (hcy k) (hcy l)
      have hu0 := hsp u hu
      have hεle : ε l ≤ ε k := by
        rw [hεdef, hεdef]
        have : (k : ℝ) ≤ l := by exact_mod_cast hkl
        gcongr
      have h : ε l / (u + ε l) ≤ ε k / (u + ε k) := by
        rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos hu0 (hε l))
          (add_pos_of_nonneg_of_pos hu0 (hε k))]
        nlinarith
      have h2 := h0e l u hu0
      have h3 := h0e k u hu0
      gcongr
    have hynorm : ∀ k, ‖y k - A‖ ≤ ε k := fun k => by
      have h : y k - A = -R k := by rw [← hyR k]; abel
      rw [h, norm_neg]
      refine norm_cfc_le (hε k).le fun u hu => ?_
      have hu0 := hsp u hu
      have h1 := hle1 k u hu0
      have h2 := h0e k u hu0
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h2 hu0) h2)]
      have h3 : ε k / (u + ε k) * u ≤ ε k := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos_of_nonneg_of_pos hu0 (hε k))]
        nlinarith [hε k, mul_pos (hε k) (hε k)]
      calc _ ≤ ε k * 1 := by gcongr; exact (hε k).le
        _ = ε k := mul_one _
    have hε0 : Filter.Tendsto ε Filter.atTop (nhds 0) := by
      simpa [funext hεdef, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hylim : Filter.Tendsto y Filter.atTop (nhds A) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hynorm hε0)
    obtain ⟨σ, hσ⟩ := hτ.2.2.2
    have htr : Filter.Tendsto (fun k => τ (y k)) Filter.atTop (nhds (τ A)) := by
      have h := σ.tendsto (ι := ULift.{u} ℕ) (x := fun k => ⟨y k.down, hy0 k.down⟩) (y := ⟨A, hA⟩)
        (fun k l hkl => hymono hkl) (by
          refine ((ContinuousLinearMap.toPointwiseConvergenceCLM ℂ
            (RingHom.id ℂ) H H).continuous.comp
            continuous_subtypeVal).continuousAt.tendsto.comp
            (hylim.comp (Filter.tendsto_atTop_mono (fun _ => le_rfl)
              (Filter.tendsto_atTop_atTop.2 fun b => ⟨ULift.up b, fun a h => h⟩))))
      have h' := h.comp (g := _) (f := fun k : ℕ => ULift.up k)
        (Filter.tendsto_atTop_atTop.2 fun b => ⟨b.down, fun a h => h⟩)
      rw [hσ A hA]
      refine h'.congr fun k => ?_
      exact (hσ (y k) (hy0 k)).symm
    have hadd : ∀ k, τ (y k) + τ (R k) = τ A := fun k => by
      rw [← hτ.1.map_add_of_nonneg (hy0 k) (hR0 k), hyR]
    obtain ⟨k, hk⟩ : ∃ k, τ (R k) ≤ δ := by
      have hlt : τ A < τ A + δ := ENNReal.lt_add_right hx.ne (by exact_mod_cast hδ.ne')
      have h2 : Filter.Tendsto (fun k => τ (y k) + δ) Filter.atTop (nhds (τ A + δ)) :=
        htr.add tendsto_const_nhds
      obtain ⟨k, hk⟩ := (h2.eventually (lt_mem_nhds hlt)).exists
      refine ⟨k, ?_⟩
      rw [← hadd k] at hk
      exact (lt_of_add_lt_add_left hk).le
    refine ⟨cfc (fun u : ℝ => u / (u + ε k)) A, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact cfc_nonneg fun u hu => div_nonneg (hsp u hu) (add_nonneg (hsp u hu) (hε k).le)
    · refine norm_cfc_le zero_le_one fun u hu => ?_
      rw [Real.norm_of_nonneg (div_nonneg (hsp u hu) (add_nonneg (hsp u hu) (hε k).le))]
      exact (div_le_one (add_pos_of_nonneg_of_pos (hsp u hu) (hε k))).2
        (le_add_of_nonneg_right (hε k).le)
    · rw [← cfc_mul _ _ A (hc1 k) (hc1 k)]
      refine cfc_le_one _ _ fun u hu => ?_
      have h1 := (div_le_one (add_pos_of_nonneg_of_pos (hsp u hu) (hε k))).2
        (le_add_of_nonneg_right (hε k).le)
      nlinarith [div_nonneg (hsp u hu) (add_nonneg (hsp u hu) (hε k).le)]
    · have h : cfc (fun u : ℝ => u / (u + ε k)) A ≤ ((k : ℝ≥0) + 1 : ℝ≥0) • A := by
        have h' : ((k : ℝ≥0) + 1 : ℝ≥0) • A = cfc (fun u : ℝ => ((k : ℝ) + 1) * u) A := by
          rw [cfc_const_mul _ (fun u : ℝ => u) A continuousOn_id, hid]
          rfl
        rw [h']
        refine cfc_mono (fun u hu => ?_) (hc1 k) (by fun_prop)
        have hu0 := hsp u hu
        rw [div_le_iff₀ (add_pos_of_nonneg_of_pos hu0 (hε k))]
        have : ((k : ℝ) + 1) * ε k = 1 := by
          rw [hεdef]; exact mul_inv_cancel₀ (by positivity)
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hu0) hu0]
      refine (hτ.1.mono (cfc_nonneg fun u hu =>
        div_nonneg (hsp u hu) (add_nonneg (hsp u hu) (hε k).le)) h).trans_lt ?_
      rw [NNReal.smul_def, hτ.1.map_nnreal_smul_of_nonneg _ hA]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hx
    · nth_rewrite 2 [← hid]
      rw [← cfc_mul _ (fun u : ℝ => u) A (hc1 k) continuousOn_id,
        ← cfc_mul (fun u : ℝ => u / (u + ε k) * u) _ A ((hc1 k).mul continuousOn_id) (hc1 k)]
      conv_rhs => rw [← hid]
      refine cfc_mono (fun u hu => ?_) (((hc1 k).mul continuousOn_id).mul (hc1 k)) continuousOn_id
      have hu0 := hsp u hu
      have h1 := (div_le_one (add_pos_of_nonneg_of_pos (hsp u hu) (hε k))).2
        (le_add_of_nonneg_right (hε k).le)
      have h2 := div_nonneg (hsp u hu) (add_nonneg (hsp u hu) (hε k).le)
      calc _ ≤ 1 * u * 1 := by gcongr
        _ = u := by ring
    · refine le_of_eq_of_le (congrArg τ ?_) hk
      have he : x - x * cfc (fun u : ℝ => u / (u + ε k)) A =
          x * cfc (fun u : ℝ => ε k / (u + ε k)) A := by
        have h : cfc (fun u : ℝ => ε k / (u + ε k)) A =
            1 - cfc (fun u : ℝ => u / (u + ε k)) A := by
          rw [← cfc_const_one ℝ A, ← cfc_sub _ _ A continuousOn_const (hc1 k)]
          refine cfc_congr fun u hu => ?_
          have := (add_pos_of_nonneg_of_pos (hsp u hu) (hε k)).ne'
          field_simp
          ring
        rw [h, mul_sub, mul_one]
      have hes : star (cfc (fun u : ℝ => ε k / (u + ε k)) A) =
          cfc (fun u : ℝ => ε k / (u + ε k)) A := (cfc_predicate _ A : IsSelfAdjoint _).star_eq
      rw [he, star_mul, hes, mul_assoc, ← mul_assoc (star x), ← hAdef, ← mul_assoc]
      nth_rewrite 2 [← hid]
      rw [← cfc_mul _ (fun u : ℝ => u) A (hc2 k) continuousOn_id,
        ← cfc_mul (fun u : ℝ => ε k / (u + ε k) * u) _ A ((hc2 k).mul continuousOn_id) (hc2 k)]
  -- the real part of the trace is at most the trace norm
  have hre : ∀ (a b : M.toStarSubalgebra) (_ : a ∈ sqIntegrable τ) (_ : b ∈ sqIntegrable τ)
      (hz : star a * b ∈ domain τ),
      ENNReal.ofReal (hτ.1.linearMap ⟨star a * b, hz⟩).re ≤ traceGauge τ 1 (star a * b) := by
    have hAG : ∀ (p q : M.toStarSubalgebra) (_ : p ∈ sqIntegrable τ) (_ : q ∈ sqIntegrable τ)
        (h : star q * p ∈ domain τ), 2 * (hτ.1.linearMap ⟨star q * p, h⟩).re ≤
          (τ (star p * p)).toReal + (τ (star q * q)).toReal := fun p q hp hq h => by
      have hd : p - q ∈ sqIntegrable τ := by
        simpa [sub_eq_add_neg] using
          hτ.1.add_mem_sqIntegrable hp (hτ.1.smul_mem_sqIntegrable (-1) hq)
      have hv : ∀ (w : M.toStarSubalgebra) (hw : w ∈ sqIntegrable τ),
          hτ.1.linearMap ⟨star w * w, star_mul_self_mem_domain hw⟩ =
            ((τ (star w * w)).toReal : ℂ) :=
        fun w hw => hτ.1.linearMap_apply_of_mem_finitePart (star_mul_self_mem_finitePart_iff.2 hw)
      have e : (⟨star (p - q) * (p - q), star_mul_self_mem_domain hd⟩ : domain τ) =
          ⟨star p * p, star_mul_self_mem_domain hp⟩ - ⟨star q * p, h⟩ -
            ⟨star (star q * p), star_mem_domain h⟩ + ⟨star q * q, star_mul_self_mem_domain hq⟩ :=
        Subtype.ext (by simp; noncomm_ring)
      have e' := congrArg (fun w => (hτ.1.linearMap w).re) e
      have hs := hτ.1.linearMap_star ⟨star q * p, h⟩
      simp only [map_add, map_sub] at e'
      rw [hv _ hd, hv _ hp, hv _ hq, hs] at e'
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.conj_re] at e'
      have := ENNReal.toReal_nonneg (a := τ (star (p - q) * (p - q)))
      linarith
    intro a b ha hb hz
    rw [traceGauge_one]
    set z := star a * b with hzdef
    set h := CFC.abs z with hhdef
    have hh : 0 ≤ h := CFC.abs_nonneg z
    rcases eq_or_ne (τ h) ∞ with hinf | hfin
    · rw [hinf]; exact le_top
    have hhs : IsSelfAdjoint h := hh.isSelfAdjoint
    have hsp : ∀ u ∈ spectrum ℝ h, 0 ≤ u := fun u hu => spectrum_nonneg_of_nonneg hh hu
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun η hη => ?_)
    -- the constant multiplying the small parameter
    set c : ℝ := (τ (star b * b)).toReal + 2 with hc
    have hc0 : 0 < c := by positivity
    obtain ⟨θ, hθ0, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ^ 2 * c ≤ η := by
      refine ⟨Real.sqrt (η / c), Real.sqrt_pos.2 (div_pos hη hc0), ?_⟩
      rw [Real.sq_sqrt (div_pos hη hc0).le, div_mul_cancel₀ _ hc0.ne']
    lift θ to ℝ≥0 using hθ0.le
    obtain ⟨g, hg0, hg1, -, hgτ, -, hgδ⟩ := hconv a (mem_sqIntegrable.1 ha)
      (θ ^ 4) (pow_pos (by exact_mod_cast hθ0) 4)
    have hgs : star g = g := hg0.isSelfAdjoint.star_eq
    have hgd : g ∈ domain τ := finitePart_subset_domain (mem_finitePart.2 ⟨hg0, hgτ⟩)
    -- the first error, from cutting `a`
    have had : a - a * g ∈ sqIntegrable τ := mem_sqIntegrable.2 (hgδ.trans_lt ENNReal.coe_lt_top)
    have h1m : star (a - a * g) * b ∈ domain τ := hτ.1.star_mul_mem_domain hb had
    have h1 : (hτ.1.linearMap ⟨star (a - a * g) * b, h1m⟩).re ≤
        θ ^ 2 * ((τ (star b * b)).toReal + 1) := by
      have hθc : (((θ⁻¹ : ℝ≥0) : ℝ) : ℂ) * ((θ : ℝ) : ℂ) = 1 := by
        rw [NNReal.coe_inv, Complex.ofReal_inv]
        exact inv_mul_cancel₀ (by exact_mod_cast hθ0.ne')
      have hsm : ∀ (r : ℝ≥0) (w : M.toStarSubalgebra),
          (τ (star (((r : ℝ) : ℂ) • w) * (((r : ℝ) : ℂ) • w))).toReal =
            (r : ℝ) ^ 2 * (τ (star w * w)).toReal := fun r w => by
        have : star (((r : ℝ) : ℂ) • w) * (((r : ℝ) : ℂ) • w) =
            ((r ^ 2 : ℝ≥0) : ℝ) • (star w * w) := by
          rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul,
            Complex.coe_smul, NNReal.coe_pow, sq]
        rw [this, hτ.1.map_nnreal_smul_of_nonneg _ (star_mul_self_nonneg w), ENNReal.toReal_mul,
          ENNReal.coe_toReal, NNReal.coe_pow]
      have e : star ((((θ⁻¹ : ℝ≥0) : ℝ) : ℂ) • (a - a * g)) * (((θ : ℝ) : ℂ) • b) =
          star (a - a * g) * b := by
        rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal, hθc, one_smul]
      have h := hAG (((θ : ℝ) : ℂ) • b) ((((θ⁻¹ : ℝ≥0) : ℝ) : ℂ) • (a - a * g))
        (hτ.1.smul_mem_sqIntegrable _ hb)
        (hτ.1.smul_mem_sqIntegrable _ had) (by rw [e]; exact h1m)
      rw [congrArg hτ.1.linearMap (Subtype.ext e :
        (⟨_, by rw [e]; exact h1m⟩ : domain τ) = ⟨star (a - a * g) * b, h1m⟩), hsm, hsm,
        NNReal.coe_inv] at h
      have h2 : (τ (star (a - a * g) * (a - a * g))).toReal ≤ (θ : ℝ) ^ 4 := by
        have h := ENNReal.toReal_mono ENNReal.coe_ne_top hgδ
        rwa [ENNReal.coe_toReal, NNReal.coe_pow] at h
      have h3 : (θ : ℝ)⁻¹ ^ 2 * (τ (star (a - a * g) * (a - a * g))).toReal ≤ (θ : ℝ) ^ 2 := by
        calc _ ≤ (θ : ℝ)⁻¹ ^ 2 * θ ^ 4 := by gcongr
          _ = θ ^ 2 := by field_simp
      nlinarith [ENNReal.toReal_nonneg (a := τ (star b * b)), sq_nonneg θ]
    -- a bounded approximate polar factor `z r` with `r = (h + ε)⁻¹`
    obtain ⟨ε, hε, hεg⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (τ g).toReal ≤ (θ : ℝ) ^ 2 := by
      have : 0 < (τ g).toReal + 1 := by positivity
      refine ⟨θ ^ 2 / ((τ g).toReal + 1), by positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ this]
      nlinarith [sq_nonneg θ]
    have hne : ∀ u ∈ spectrum ℝ h, u + ε ≠ 0 := fun u hu =>
      (add_pos_of_nonneg_of_pos (hsp u hu) hε).ne'
    have hcr : ContinuousOn (fun u : ℝ => (u + ε)⁻¹) (spectrum ℝ h) :=
      (continuous_id.add continuous_const).continuousOn.inv₀ hne
    have hid : cfc (fun u : ℝ => u) h = h := cfc_id' ℝ h
    set r := cfc (fun u : ℝ => (u + ε)⁻¹) h with hr
    have hrs : star r = r := (cfc_predicate _ h : IsSelfAdjoint _).star_eq
    have hrh : r * h + (ε : ℂ) • r = 1 := by
      have h1 : r * h = cfc (fun u : ℝ => (u + ε)⁻¹ * u) h := by
        rw [cfc_mul _ (fun u : ℝ => u) h hcr continuousOn_id, hid]
      rw [h1, hr, Complex.coe_smul, ← cfc_smul ε _ h hcr,
        ← cfc_add _ (fun u : ℝ => (u + ε)⁻¹ * u) (fun u : ℝ => ε • (u + ε)⁻¹)
          (hcr.mul continuousOn_id) (hcr.const_smul ε),
        ← cfc_const_one ℝ h]
      refine cfc_congr fun u hu => ?_
      have := hne u hu
      simp only [smul_eq_mul]
      field_simp
    have hzr : ‖z * r‖ ≤ 1 := by
      have e : star (z * r) * (z * r) = cfc (fun u : ℝ => (u + ε)⁻¹ * (u * u) * (u + ε)⁻¹) h := by
        rw [star_mul, hrs, mul_assoc, ← mul_assoc (star z), ← CFC.abs_mul_abs z, ← hhdef]
        have h1 : h * h = cfc (fun u : ℝ => u * u) h := by
          rw [cfc_mul (fun u : ℝ => u) (fun u : ℝ => u) h continuousOn_id continuousOn_id, hid]
        rw [h1, hr, ← mul_assoc, ← cfc_mul _ (fun u : ℝ => u * u) h hcr (by fun_prop),
          ← cfc_mul (fun u : ℝ => (u + ε)⁻¹ * (u * u)) _ h (hcr.mul (by fun_prop)) hcr]
      have h2 : ‖z * r‖ * ‖z * r‖ ≤ 1 := by
        rw [← CStarRing.norm_star_mul_self, e]
        refine norm_cfc_le zero_le_one fun u hu => ?_
        have hu0 := hsp u hu
        have hp := add_pos_of_nonneg_of_pos hu0 hε
        rw [Real.norm_of_nonneg (by positivity)]
        have h3 : (u + ε)⁻¹ * u ≤ 1 := by rw [inv_mul_le_iff₀ hp]; linarith
        have h4 : 0 ≤ (u + ε)⁻¹ * u := by positivity
        calc _ = ((u + ε)⁻¹ * u) * ((u + ε)⁻¹ * u) := by ring
          _ ≤ 1 := by nlinarith
      nlinarith [norm_nonneg (z * r)]
    -- the main term is at most `τ |z|`
    have hsq : ∀ w : M.toStarSubalgebra, 0 ≤ w → τ w < ∞ → CFC.sqrt w ∈ sqIntegrable τ :=
      fun w hw hw' => by
        rw [mem_sqIntegrable, (CFC.sqrt_nonneg w).isSelfAdjoint.star_eq,
          CFC.sqrt_mul_sqrt_self w hw]
        exact hw'
    have hsqe : ∀ w : M.toStarSubalgebra, 0 ≤ w →
        star (CFC.sqrt w) * CFC.sqrt w = w := fun w hw => by
      rw [(CFC.sqrt_nonneg w).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self w hw]
    have hbd : ∀ (w e : M.toStarSubalgebra), 0 ≤ w → τ w < ∞ → ‖e‖ ≤ 1 →
        (τ (star (CFC.sqrt w * e) * (CFC.sqrt w * e))).toReal ≤ (τ w).toReal :=
          fun w e hw hw' he => by
      refine ENNReal.toReal_mono hw'.ne ((hτ.1.map_star_mul_mul_le_right _ _).trans ?_)
      rw [hsqe w hw]
      refine mul_le_of_le_one_left' ?_
      have : ‖e * star e‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnNorm, CStarRing.norm_self_mul_star, NNReal.coe_one]
        nlinarith [norm_nonneg e]
      exact_mod_cast this
    have hw1 : ‖star (g * (z * r))‖ ≤ 1 := by
      rw [norm_star]
      exact (norm_mul_le _ _).trans (by
        nlinarith [norm_nonneg g, norm_nonneg (z * r)])
    have hhd : h ∈ domain τ :=
      finitePart_subset_domain (mem_finitePart.2 ⟨hh, lt_top_iff_ne_top.2 hfin⟩)
    have h2 : (hτ.1.linearMap ⟨g * (z * r) * h, hτ.1.mul_mem_domain_left _ hhd⟩).re ≤
        (τ h).toReal := by
      have e : star (CFC.sqrt h * star (g * (z * r))) * CFC.sqrt h = g * (z * r) * h := by
        rw [star_mul, star_star, mul_assoc, hsqe h hh]
      have h' := hAG (CFC.sqrt h) (CFC.sqrt h * star (g * (z * r)))
        (hsq h hh (lt_top_iff_ne_top.2 hfin))
        (hτ.1.mul_mem_sqIntegrable_right _ (hsq h hh (lt_top_iff_ne_top.2 hfin)))
        (by rw [e]; exact hτ.1.mul_mem_domain_left _ hhd)
      simp only [e, hsqe h hh] at h'
      linarith [hbd h _ hh (lt_top_iff_ne_top.2 hfin) hw1]
    have h3 : (hτ.1.linearMap ⟨g * (z * r), hτ.1.mul_mem_domain_right _ hgd⟩).re ≤
        (τ g).toReal := by
      have e : star (CFC.sqrt g) * (CFC.sqrt g * (z * r)) = g * (z * r) := by
        rw [← mul_assoc, hsqe g hg0]
      have h' := hAG (CFC.sqrt g * (z * r)) (CFC.sqrt g)
        (hτ.1.mul_mem_sqIntegrable_right _ (hsq g hg0 hgτ)) (hsq g hg0 hgτ)
        (by rw [e]; exact hτ.1.mul_mem_domain_right _ hgd)
      simp only [e, hsqe g hg0] at h'
      linarith [hbd g _ hg0 hgτ hzr]
    have edec : (⟨z, hz⟩ : domain τ) = ⟨star (a - a * g) * b, h1m⟩ +
        ⟨g * (z * r) * h, hτ.1.mul_mem_domain_left _ hhd⟩ +
          (ε : ℂ) • ⟨g * (z * r), hτ.1.mul_mem_domain_right _ hgd⟩ := by
      refine Subtype.ext ?_
      change z = star (a - a * g) * b + g * (z * r) * h + (ε : ℂ) • (g * (z * r))
      have e1 : g * (z * r) * h + (ε : ℂ) • (g * (z * r)) = g * z := by
        calc _ = g * z * (r * h + (ε : ℂ) • r) := by
              rw [mul_add, mul_smul_comm]; simp only [mul_assoc]
          _ = g * z := by rw [hrh, mul_one]
      rw [add_assoc, e1, star_sub, star_mul, hgs, sub_mul, mul_assoc, ← hzdef, sub_add_cancel]
    rw [edec, map_add, map_add, map_smul, Complex.add_re, Complex.add_re, smul_eq_mul,
      Complex.re_ofReal_mul]
    have h4 := mul_le_mul_of_nonneg_left h3 hε.le
    have : θ ^ 2 * c = θ ^ 2 * ((τ (star b * b)).toReal + 1) + θ ^ 2 := by rw [hc]; ring
    linarith
  have hbd : b ∈ domain τ := finitePart_subset_domain (mem_finitePart.2 ⟨hb, hbτ⟩)
  have hηs : star (CFC.sqrt b) = CFC.sqrt b := (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq
  have hηη : CFC.sqrt b * CFC.sqrt b = b := CFC.sqrt_mul_sqrt_self b hb
  have hη2 : CFC.sqrt b ^ 2 = b := by rw [sq, hηη]
  have hηsq : CFC.sqrt b ∈ sqIntegrable τ := by
    rw [mem_sqIntegrable, hηs, hηη]; exact hbτ
  have hg2 : ∀ w : M.toStarSubalgebra, traceGauge τ 2 w ^ 2 = τ (star w * w) := fun w => by
    rw [traceGauge_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hF2 : ∀ w : domain τ', Φ.Finv w ∈ sqIntegrable τ := fun w => by
    rw [← powIntegrable_two, ← traceGauge_lt_top_iff two_pos, Φ.gauge_Finv,
      traceGauge_lt_top_iff two_pos, powIntegrable_two]
    exact hτ'.1.domain_subset_sqIntegrable w.2
  -- `S` on `L²`
  obtain ⟨hSF, CS, hCS2⟩ := hS
  have hSbd : ∀ w : M.toStarSubalgebra, τ (star w * w) < ∞ →
      τ (star (S w) * S w) ≤ (CS : ℝ≥0∞) ^ 2 * τ (star w * w) := fun w hw => by
    have h := hCS2 w ((traceGauge_lt_top_iff two_pos).2 (by
      rw [powIntegrable_two]; exact mem_sqIntegrable.2 hw))
    calc _ = traceGauge τ 2 (S w) ^ 2 := (hg2 _).symm
      _ ≤ (CS * traceGauge τ 2 w) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, hg2]
  have hSsq : ∀ w : M.toStarSubalgebra, w ∈ sqIntegrable τ → S w ∈ sqIntegrable τ := fun w hw =>
    mem_sqIntegrable.2 ((hSbd w (mem_sqIntegrable.1 hw)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (mem_sqIntegrable.1 hw)))
  -- the ball averages of `b`, tested against `a`
  let P : ℝ≥0 → M.toStarSubalgebra := fun r => Φ.ballAvg D r ⟨b, hbd⟩
  let N : M.toStarSubalgebra → ℝ≥0∞ := fun a =>
    ⨆ (r : ℝ≥0) (_ : 0 < r), τ (CFC.sqrt a * P r * CFC.sqrt a)
  have hP0 : ∀ r, 0 < r → 0 ≤ P r := fun r hr =>
    (let ⟨_, h⟩ := hG; (h r hr ⟨b, hbd⟩ hb).1)
  set c : ℝ≥0 := C₁ * C₂ * κ * V ^ ((s / n : ℝ) - 1 / 2) with hc
  -- one scale by duality, for a test element `ξ`
  have hcore : ∀ (z y : domain τ) (ξ : M.toStarSubalgebra) (E : ℝ≥0∞), τ (star ξ * ξ) < ∞ →
      star (y : M.toStarSubalgebra) * S z ∈ domain τ →
      (∀ h, hτ.1.linearMap ⟨star (y : M.toStarSubalgebra) * S z, h⟩ =
        ((τ (star ξ * ξ)).toReal : ℂ)) →
      (∀ r : ℝ≥0, 0 < r → ((r : ℝ≥0∞) ^ (n : ℝ))⁻¹ *
        traceGauge τ 2 (star (Φ.corr z y) * D.ball r) ^ 2 ≤ CCS * τ (star ξ * ξ) * E) →
      τ (star ξ * ξ) ≤ (c : ℝ≥0∞) ^ 2 * CCS * E := by
    intro z y ξ E hξ hmem hlin hr
    set q := τ (star ξ * ξ) with hq
    obtain ⟨h1, h2⟩ := linearMap_star_mul_eq_corr Φ B S ⟨hSF, CS, hCS2⟩ z y
    obtain ⟨K, hK1, hK2⟩ := hC₂ H H' M M' τ τ' hτ hτ' Φ V D ρ B B' hB
    have h3 : q ≤ traceGauge τ 1 (star (Φ.corr z y) * Φ.Finv B) := by
      refine le_trans ?_ (hre (Φ.corr z y) (Φ.Finv B) (hF2 _) (hF2 _) h1)
      rw [← ENNReal.ofReal_toReal hξ.ne]
      exact ENNReal.ofReal_le_ofReal
        (by simpa using (congrArg Complex.re ((hlin _).symm.trans h2)).le)
    have h4 : traceGauge τ 1 (star (Φ.corr z y) * Φ.Finv B) ≤
        lorentzGauge τ (star (Φ.corr z y) * D.func (weightSymbol s ρ)) ((n / s : ℝ≥0) : ℝ≥0∞) ∞ *
          lorentzGauge τ K ((n / s).conjExponent : ℝ≥0∞) 1 := by
      rw [hK1, ← mul_assoc]
      exact traceGauge_one_mul_le_lorentzGauge hτ (n / s) hr1 _ _
    have h5 := hC₁ H M τ hτ V hV D ρ hρ (star (Φ.corr z y))
    have h6 : maxOrigin D (star (Φ.corr z y)) ≤ (CCS * q * E) ^ (2 : ℝ)⁻¹ :=
      iSup₂_le fun r hr0 => ENNReal.rpow_le_rpow (hr r hr0) (by positivity)
    have h5' := h5.trans (mul_le_mul' le_rfl h6)
    have h7 : q ≤ c * (CCS * q * E) ^ (2 : ℝ)⁻¹ := by
      calc q ≤ _ := h3.trans h4
        _ ≤ lorentzGauge τ (star (Φ.corr z y) * D.func (weightSymbol s ρ))
              ((n / s : ℝ≥0) : ℝ≥0∞) ∞ * (C₂ * ((κ * ρ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞)) := by
            gcongr
            exact hK2.trans (by gcongr)
        _ = C₂ * κ * (((ρ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) *
              lorentzGauge τ (star (Φ.corr z y) * D.func (weightSymbol s ρ))
                ((n / s : ℝ≥0) : ℝ≥0∞) ∞) := by push_cast; ring
        _ ≤ C₂ * κ * (C₁ * ((V ^ ((s / n : ℝ) - 1 / 2) : ℝ≥0) : ℝ≥0∞) *
              (CCS * q * E) ^ (2 : ℝ)⁻¹) := by
            exact mul_le_mul' le_rfl h5'
        _ = _ := by rw [hc]; push_cast; ring
    have h8 : q ^ 2 ≤ (c : ℝ≥0∞) ^ 2 * (CCS * q * E) := by
      calc q ^ 2 ≤ (c * (CCS * q * E) ^ (2 : ℝ)⁻¹) ^ 2 := by gcongr
        _ = _ := by
          rw [mul_pow]
          congr 1
          rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
            inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    rcases eq_or_ne q 0 with h0 | h0
    · rw [h0]; exact zero_le
    refine (ENNReal.mul_le_mul_iff_left h0 hξ.ne).1 ?_
    calc q * q = q ^ 2 := (sq q).symm
      _ ≤ _ := h8
      _ = _ := by ring
  have hsqrtstar : ∀ a : M.toStarSubalgebra, star (CFC.sqrt a) = CFC.sqrt a := fun a =>
    (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq
  have hcol : ∀ z : domain τ, τ (star (S z * CFC.sqrt b) * (S z * CFC.sqrt b)) ≤
      (c : ℝ≥0∞) ^ 2 * CCS * N (star (z : M.toStarSubalgebra) * z) := fun z => by
    have hSz := hSsq z (hτ.1.domain_subset_sqIntegrable z.2)
    have hξ : S z * CFC.sqrt b ∈ domain τ := by
      simpa [hηs] using hτ.1.mul_star_mem_domain hSz hηsq
    have hξ2 := mem_sqIntegrable.1 (hτ.1.domain_subset_sqIntegrable hξ)
    have hyd : S z * CFC.sqrt b * CFC.sqrt b ∈ domain τ := hτ.1.mul_mem_domain_right _ hξ
    have hm : star (S z * CFC.sqrt b * CFC.sqrt b) * S z ∈ domain τ :=
      hτ.1.mul_mem_domain_right _ (star_mem_domain hyd)
    refine hcore z ⟨_, hyd⟩ (S z * CFC.sqrt b) _ hξ2 hm (fun h => ?_) fun r hr => ?_
    · have h1 := hτ.1.linearMap_mul_comm (star_mem_domain hξ) (S z * CFC.sqrt b)
      have h2 := hτ.1.linearMap_mul_comm
        (hτ.1.mul_mem_domain_right (S z) (star_mem_domain hξ)) (CFC.sqrt b)
      have h3 := hτ.1.linearMap_apply_of_mem_finitePart
        (star_mul_self_mem_finitePart_iff.2 (mem_sqIntegrable.2 hξ2))
      rw [← h3]
      refine Eq.trans (congrArg hτ.1.linearMap (Subtype.ext ?_)) (h2.symm.trans
        (congrArg hτ.1.linearMap (Subtype.ext ?_)))
      · simp [hηs, mul_assoc]
      · simp [mul_assoc]
    · have h := (hCS z ⟨_, hξ⟩ (CFC.sqrt b) (CFC.sqrt_nonneg b).isSelfAdjoint
        (by rw [hη2]; exact hbd) r hr).1
      rw [hg2 (S z * CFC.sqrt b)] at h
      refine h.trans ?_
      gcongr
      simp only [hη2]
      exact le_iSup₂_of_le r hr le_rfl
  have hrow : ∀ z : domain τ, τ (star (CFC.sqrt b * S z) * (CFC.sqrt b * S z)) ≤
      (c : ℝ≥0∞) ^ 2 * CCS * N (z * star (z : M.toStarSubalgebra)) := fun z => by
    have hSz := hSsq z (hτ.1.domain_subset_sqIntegrable z.2)
    have hξ : CFC.sqrt b * S z ∈ domain τ := by
      simpa [hηs] using hτ.1.star_mul_mem_domain hSz hηsq
    have hξ2 := mem_sqIntegrable.1 (hτ.1.domain_subset_sqIntegrable hξ)
    have hyd : CFC.sqrt b * (CFC.sqrt b * S z) ∈ domain τ := hτ.1.mul_mem_domain_left _ hξ
    have hm : star (CFC.sqrt b * (CFC.sqrt b * S z)) * S z ∈ domain τ :=
      hτ.1.mul_mem_domain_right _ (star_mem_domain hyd)
    refine hcore z ⟨_, hyd⟩ (CFC.sqrt b * S z) _ hξ2 hm (fun h => ?_) fun r hr => ?_
    · rw [← hτ.1.linearMap_apply_of_mem_finitePart
        (star_mul_self_mem_finitePart_iff.2 (mem_sqIntegrable.2 hξ2))]
      exact congrArg hτ.1.linearMap (Subtype.ext (by simp [hηs, mul_assoc]))
    · have h := (hCS z ⟨_, hξ⟩ (CFC.sqrt b) (CFC.sqrt_nonneg b).isSelfAdjoint
        (by rw [hη2]; exact hbd) r hr).2
      rw [hg2 (CFC.sqrt b * S z)] at h
      refine h.trans ?_
      gcongr
      simp only [hη2]
      exact le_iSup₂_of_le r hr le_rfl
  -- `N` is monotone
  have hNmono : ∀ a a' : M.toStarSubalgebra, 0 ≤ a → a ≤ a' → N a ≤ N a' := fun a a' ha haa => by
    have hsw : ∀ d : M.toStarSubalgebra, 0 ≤ d → ∀ r, 0 < r →
        τ (CFC.sqrt d * P r * CFC.sqrt d) = τ (CFC.sqrt (P r) * d * CFC.sqrt (P r)) :=
      fun d hd r hr => by
        have h := hτ.1.map_star_mul_self (CFC.sqrt (P r) * CFC.sqrt d)
        simp only [star_mul, hsqrtstar] at h
        rwa [mul_assoc, ← mul_assoc (CFC.sqrt (P r)), CFC.sqrt_mul_sqrt_self (P r) (hP0 r hr),
          ← mul_assoc, mul_assoc (CFC.sqrt (P r)), ← mul_assoc (CFC.sqrt d),
          CFC.sqrt_mul_sqrt_self d hd, ← mul_assoc] at h
    refine iSup₂_mono fun r hr => ?_
    rw [hsw a ha r hr, hsw a' (ha.trans haa) r hr]
    refine hτ.1.mono ((CFC.sqrt_nonneg _).isSelfAdjoint.conjugate_nonneg ha) ?_
    exact (CFC.sqrt_nonneg _).isSelfAdjoint.conjugate_le_conjugate haa
  -- hypothesis (c)
  have hNT : ∀ a : M.toStarSubalgebra, N a ≤
      CG * ⨆ t, τ (CFC.sqrt a * T t b * CFC.sqrt a) := fun a => by
    obtain ⟨φ, hφ⟩ := hG
    refine iSup₂_le fun r hr => ?_
    obtain ⟨h1, h2⟩ := hφ r hr ⟨b, hbd⟩ hb
    have hsa := (CFC.sqrt_nonneg a).isSelfAdjoint
    have h3 : CFC.sqrt a * P r * CFC.sqrt a ≤
        (CG : ℝ) • (CFC.sqrt a * T (φ r) b * CFC.sqrt a) := by
      refine (hsa.conjugate_le_conjugate h2).trans_eq ?_
      rw [mul_smul_comm, smul_mul_assoc]
    refine (hτ.1.mono (hsa.conjugate_nonneg h1) h3).trans ?_
    rcases eq_or_ne CG 0 with h0 | h0
    · rw [h0, NNReal.coe_zero, zero_smul, hτ.1.map_zero]; exact zero_le
    have h4 : 0 ≤ T (φ r) b := by
      have h5 := smul_nonneg (inv_nonneg.2 (NNReal.coe_nonneg CG)) (h1.trans h2)
      rwa [smul_smul, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 h0), one_smul] at h5
    rw [hτ.1.map_nnreal_smul_of_nonneg _ (hsa.conjugate_nonneg h4)]
    gcongr
    exact le_iSup (fun t => τ (CFC.sqrt a * T t b * CFC.sqrt a)) (φ r)
  -- a sum with a small second term
  have htri : ∀ (θ : ℝ≥0) (p q : M.toStarSubalgebra), 0 < θ →
      τ (star (p + q) * (p + q)) ≤
        (1 + θ : ℝ≥0) * τ (star p * p) + (1 + θ⁻¹ : ℝ≥0) * τ (star q * q) := fun θ p q hθ => by
    have hp := star_mul_self_nonneg p
    have hq := star_mul_self_nonneg q
    rw [← hτ.1.map_nnreal_smul_of_nonneg _ hp, ← hτ.1.map_nnreal_smul_of_nonneg _ hq,
      ← hτ.1.map_add_of_nonneg (smul_nonneg (NNReal.coe_nonneg _) hp)
        (smul_nonneg (NNReal.coe_nonneg _) hq)]
    refine hτ.1.mono (star_mul_self_nonneg _) (sub_nonneg.1 ?_)
    have h := smul_nonneg (NNReal.coe_nonneg θ⁻¹) (star_mul_self_nonneg ((θ : ℝ) • p - q))
    refine h.trans_eq ?_
    have hθ' : (θ : ℝ) ≠ 0 := by exact_mod_cast hθ.ne'
    simp only [star_add, star_sub, star_smul, star_trivial, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_inv, add_smul, one_smul]
    rw [inv_mul_cancel₀ hθ', ← mul_assoc, inv_mul_cancel₀ hθ', one_mul]
    simp only [one_smul]
    abel
  have hlimit : ∀ (L Bd : ℝ≥0∞) (c₀ : ℝ≥0), (∀ δ : ℝ≥0, 0 < δ → ∀ θ : ℝ≥0, 0 < θ →
      L ≤ (1 + θ : ℝ≥0) * Bd + (1 + θ⁻¹ : ℝ≥0) * (c₀ * δ)) → L ≤ Bd := fun L Bd c₀ h => by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hBd => ?_
    lift Bd to ℝ≥0 using hBd.ne
    have hk : 0 < Bd + 2 * c₀ + 1 := by positivity
    set θ : ℝ≥0 := min 1 (ε / (Bd + 2 * c₀ + 1)) with hθdef
    have hθ : 0 < θ := lt_min one_pos (div_pos hε hk)
    refine (h (θ ^ 2) (by positivity) θ hθ).trans ?_
    norm_cast
    have h1 : θ ≤ 1 := min_le_left _ _
    have h2 : θ * (Bd + 2 * c₀ + 1) ≤ ε := (le_div_iff₀ hk).1 (min_le_right _ _)
    calc (1 + θ) * Bd + (1 + θ⁻¹) * (c₀ * θ ^ 2) = Bd + θ * Bd + c₀ * θ * (θ + 1) := by
          field_simp
      _ ≤ Bd + θ * Bd + c₀ * θ * (1 + 1) := by gcongr
      _ ≤ Bd + θ * (Bd + 2 * c₀ + 1) := by
          rw [add_assoc]
          gcongr
          calc θ * Bd + c₀ * θ * (1 + 1) ≤ θ * Bd + c₀ * θ * (1 + 1) + θ := le_self_add
            _ = _ := by ring
      _ ≤ Bd + ε := by gcongr
  -- approximation of `x` by elements of `L¹ ∩ M`
  have hx2 : τ (star x * x) < ∞ := by
    have h := (traceGauge_lt_top_iff two_pos).1 hx
    rwa [powIntegrable_two, mem_sqIntegrable] at h
  have hfinal : ∀ a : M.toStarSubalgebra, (c : ℝ≥0∞) ^ 2 * CCS * N a ≤
      ((C₁ * C₂ * κ * V ^ ((s / n : ℝ) - 1 / 2) * NNReal.sqrt (CCS * CG) : ℝ≥0) : ℝ≥0∞) ^ 2 *
        ⨆ t, τ (CFC.sqrt a * T t b * CFC.sqrt a) := fun a => by
    rw [← hc]
    calc _ ≤ (c : ℝ≥0∞) ^ 2 * CCS * (CG * ⨆ t, τ (CFC.sqrt a * T t b * CFC.sqrt a)) := by
          gcongr
          exact hNT a
      _ = _ := by
          have h : ((c * NNReal.sqrt (CCS * CG) : ℝ≥0) : ℝ≥0∞) ^ 2 = c ^ 2 * (CCS * CG) := by
            rw [← ENNReal.coe_pow, mul_pow, NNReal.sq_sqrt, ENNReal.coe_mul (c ^ 2),
              ENNReal.coe_pow c,
              ENNReal.coe_mul CCS]
          rw [h]
          ring
  have happ : ∀ δ : ℝ≥0, 0 < δ → ∃ z : domain τ,
      star (z : M.toStarSubalgebra) * z ≤ star x * x ∧
        (z : M.toStarSubalgebra) * star (z : M.toStarSubalgebra) ≤ x * star x ∧
        τ (star (S (x - z)) * S (x - z)) ≤ (CS : ℝ≥0∞) ^ 2 * δ := fun δ hδ => by
    obtain ⟨g, hg0, -, hg1, hgτ, hgle, hgδ⟩ := hconv x hx2 δ hδ
    have hgs : star g = g := hg0.isSelfAdjoint.star_eq
    refine ⟨⟨x * g, hτ.1.mul_mem_domain_left _
      (finitePart_subset_domain (mem_finitePart.2 ⟨hg0, hgτ⟩))⟩, ?_, ?_, ?_⟩
    · refine le_of_eq_of_le ?_ hgle
      simp [hgs, mul_assoc]
    · have h := star_right_conjugate_le_conjugate hg1 x
      rw [mul_one] at h
      refine le_of_eq_of_le ?_ h
      simp [hgs, mul_assoc]
    · refine (hSbd _ (hgδ.trans_lt ENNReal.coe_lt_top)).trans ?_
      gcongr
  constructor
  · refine le_trans ?_ (hfinal _)
    refine hlimit _ _ (‖CFC.sqrt b * star (CFC.sqrt b)‖₊ * CS ^ 2) fun δ hδ θ hθ => ?_
    obtain ⟨z, hz1, -, hz3⟩ := happ δ hδ
    have e : CFC.sqrt b * (star (S x) * S x) * CFC.sqrt b =
        star (S z * CFC.sqrt b + S (x - z) * CFC.sqrt b) *
          (S z * CFC.sqrt b + S (x - z) * CFC.sqrt b) := by
      rw [← add_mul, ← map_add, add_sub_cancel, star_mul, hηs]
      simp only [mul_assoc]
    rw [e]
    refine (htri θ _ _ hθ).trans ?_
    gcongr
    · refine (hcol z).trans ?_
      gcongr
      exact hNmono _ _ (star_mul_self_nonneg _) hz1
    · refine (hτ.1.map_star_mul_mul_le_right _ _).trans ?_
      rw [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]
      gcongr
  · refine le_trans ?_ (hfinal _)
    refine hlimit _ _ (‖star (CFC.sqrt b) * CFC.sqrt b‖₊ * CS ^ 2) fun δ hδ θ hθ => ?_
    obtain ⟨z, -, hz2, hz3⟩ := happ δ hδ
    have e : τ (CFC.sqrt b * (S x * star (S x)) * CFC.sqrt b) =
        τ (star (CFC.sqrt b * S z + CFC.sqrt b * S (x - z)) *
          (CFC.sqrt b * S z + CFC.sqrt b * S (x - z))) := by
      rw [← mul_add, ← map_add, add_sub_cancel, hτ.1.map_star_mul_self, star_mul, hηs]
      simp only [mul_assoc]
    rw [e]
    refine (htri θ _ _ hθ).trans ?_
    gcongr
    · refine (hrow z).trans ?_
      gcongr
      exact hNmono _ _ (mul_star_self_nonneg _) hz2
    · refine (hτ.1.map_star_mul_mul_le _ _).trans ?_
      rw [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]
      gcongr

end GSSpectral.Operator
