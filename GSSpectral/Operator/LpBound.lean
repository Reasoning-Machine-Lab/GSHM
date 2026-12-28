module

public import GSSpectral.Operator.LittlewoodPaley

/-!
# The truncated `L^p` bound over a concrete von Neumann algebra

Exponent `2t > 2`, bounded elements, finitely many bands; the constants do not depend on the number
of bands.

* `capNorm_le_of_oneScale` — square functions of the pieces (blueprint `P:sq` with `T:FS`);
* `traceGauge_sum_pieces_le` — the truncated `L^p` bound (blueprint `T:nc` (i)).

External axioms used: the two Khintchine inequalities and `maximalErgodic_dual`. The quadratic-form
bound at each scale and the bounded sign sums of the bands are hypotheses.
-/

@[expose] public section

open scoped ENNReal NNReal
open TauCeti

namespace GSSpectral.Operator

universe u

/-- Square functions of the pieces: the quadratic-form bound at each scale, for columns and rows,
gives the column∩row bound at exponent `2t`, through the maximal inequality for `T`. -/
theorem capNorm_le_of_oneScale :
    ∀ t : ℝ≥0, 1 < t → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsNSFTrace M τ → IsJXSemigroup M τ T →
      ∀ (n : ℕ) (z a : Fin n → M.toStarSubalgebra) (Q : ℝ≥0),
      (∀ i, traceGauge τ 2 (a i) < ∞) →
      (∀ i, ∀ b : M.toStarSubalgebra, 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * (star (a i) * a i) * CFC.sqrt b) ≤
          Q ^ 2 * ⨆ s, τ (CFC.sqrt (star (z i) * z i) * T s b * CFC.sqrt (star (z i) * z i))) →
      (∀ i, ∀ b : M.toStarSubalgebra, 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * (a i * star (a i)) * CFC.sqrt b) ≤
          Q ^ 2 * ⨆ s, τ (CFC.sqrt (z i * star (z i)) * T s b * CFC.sqrt (z i * star (z i)))) →
      capNorm τ (2 * t) a ≤ C * Q * capNorm τ (2 * t) z := by
  intro t ht
  have ht' : (1 : ℝ) < t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith
  have hq : 1 < t.conjExponent := by
    rw [NNReal.conjExponent, one_lt_div (tsub_pos_of_lt ht)]
    exact tsub_lt_self (one_pos.trans ht) one_pos
  have hqv : (t.conjExponent : ℝ) = t / (t - 1) := by
    rw [NNReal.conjExponent, NNReal.coe_div, NNReal.coe_sub ht.le, NNReal.coe_one]
  have hqq : t.conjExponent.conjExponent = t := by
    rw [← NNReal.coe_inj, NNReal.conjExponent, NNReal.coe_div, NNReal.coe_sub hq.le, hqv,
      NNReal.coe_one]
    field_simp
    ring
  obtain ⟨C, hC⟩ := maximalErgodic_dual.{u} t.conjExponent hq
  refine ⟨C + 1, fun H _ _ _ M τ T hτ hT n z a Q ha hcol hrow => ?_⟩
  -- the bound for positive families, used for columns and for rows
  have key : ∀ α ζ : Fin n → M.toStarSubalgebra, (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ ζ i) →
      (∀ i, τ (α i) < ∞) →
      (∀ i, ∀ b : M.toStarSubalgebra, 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * α i * CFC.sqrt b) ≤
          Q ^ 2 * ⨆ s, τ (CFC.sqrt (ζ i) * T s b * CFC.sqrt (ζ i))) →
      traceGauge τ (2 * t) (CFC.sqrt (∑ i, α i)) ≤
        (C + 1 : ℝ≥0) * Q * traceGauge τ (2 * t) (CFC.sqrt (∑ i, ζ i)) := by
    intro α ζ hα hζ hαfin hquad
    set A := ∑ i, α i with hAdef
    set Z := ∑ i, ζ i with hZdef
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => hα i
    have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ => hζ i
    have hτA : τ A < ∞ := by
      rw [hAdef, hτ.1.map_sum_of_nonneg _ fun i _ => hα i]
      exact ENNReal.sum_lt_top.2 fun i _ => hαfin i
    set X := τ (A ^ t) with hX
    have hXfin : X < ∞ := by
      have h : A ∈ powIntegrable τ 1 := by
        rw [mem_powIntegrable, CFC.abs_of_nonneg _ hA, CFC.nnrpow_one _ hA]; exact hτA
      have h' := powIntegrable_mono hτ.1.map_nnreal_smul_of_nonneg hτ.1.mono one_pos ht.le h
      rwa [mem_powIntegrable, CFC.abs_of_nonneg _ hA] at h'
    -- one scale summed over the scales, with the maximal inequality
    have hmax : ∀ b : M.toStarSubalgebra, 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * A * CFC.sqrt b) ≤
          Q ^ 2 * (C * traceGauge τ t Z * traceGauge τ t.conjExponent b) := by
      intro b hb hbfin
      have hpos : ∀ i ∈ Finset.univ, 0 ≤ CFC.sqrt b * α i * CFC.sqrt b := fun i _ =>
        (CFC.sqrt_nonneg b).isSelfAdjoint.conjugate_nonneg (hα i)
      rw [hAdef, Finset.mul_sum, Finset.sum_mul, hτ.1.map_sum_of_nonneg _ hpos]
      refine (Finset.sum_le_sum fun i _ => hquad i b hb hbfin).trans ?_
      rw [← Finset.mul_sum]
      gcongr
      -- choose one time for each index
      have hsup : ∀ i : Fin n, ⨆ s, τ (CFC.sqrt (ζ i) * T s b * CFC.sqrt (ζ i)) =
          ⨆ σ : Fin n → ℝ≥0, τ (CFC.sqrt (ζ i) * T (σ i) b * CFC.sqrt (ζ i)) := fun i =>
        (Function.Surjective.iSup_comp (f := fun σ : Fin n → ℝ≥0 => σ i) (fun x => ⟨fun _ => x, rfl⟩)
          (fun s : ℝ≥0 => τ (CFC.sqrt (ζ i) * T s b * CFC.sqrt (ζ i)))).symm
      simp only [hsup]
      rw [ENNReal.finsetSum_iSup fun σ ρ => ⟨fun i =>
        if τ (CFC.sqrt (ζ i) * T (σ i) b * CFC.sqrt (ζ i)) ≤
          τ (CFC.sqrt (ζ i) * T (ρ i) b * CFC.sqrt (ζ i)) then ρ i else σ i, fun i => by
            dsimp only
            split_ifs with h
            · exact ⟨h, le_rfl⟩
            · exact ⟨le_rfl, (not_le.1 h).le⟩⟩]
      refine iSup_le fun σ => ?_
      have := hC H M τ T hτ hT n ζ σ b hζ hb
      rwa [hqq] at this
    -- cut-off test operator `(A ^ (t - 1) - δ)₊`
    have hcut : ∀ δ : ℝ≥0, 0 < δ →
        X ≤ Q ^ 2 * (C * traceGauge τ t Z * X ^ (((t : ℝ) - 1) / t)) + δ * τ A := by
      intro δ hδ
      let f : ℝ≥0 → ℝ≥0 := fun x => x ^ ((t : ℝ) - 1) - δ
      have hpc : Continuous fun x : ℝ≥0 => x ^ ((t : ℝ) - 1) :=
        NNReal.continuous_rpow_const (by linarith)
      have hfc : Continuous f := hpc.sub continuous_const
      have hf0 : f 0 = 0 := by simp [f, NNReal.zero_rpow ht1]
      have hsc : Continuous fun x => NNReal.sqrt (f x) := NNReal.continuous_sqrt.comp hfc
      have hs0 : NNReal.sqrt (f 0) = 0 := by rw [hf0, NNReal.sqrt_zero]
      have hfle : ∀ x, f x ≤ x ^ ((t : ℝ) - 1) := fun x => tsub_le_self
      have hmulpow : ∀ x : ℝ≥0, x ^ ((t : ℝ) - 1) * x = x ^ (t : ℝ) := by
        intro x
        rcases eq_or_ne x 0 with rfl | hx
        · simp [NNReal.zero_rpow ht0.ne']
        · nth_rewrite 2 [← NNReal.rpow_one x]
          rw [← NNReal.rpow_add hx, sub_add_cancel]
      set b := cfcₙ f A with hb
      have hb0 : 0 ≤ b := cfcₙ_predicate f A
      have hsqrt : CFC.sqrt b = cfcₙ (fun x => NNReal.sqrt (f x)) A := by
        refine CFC.sqrt_unique ?_ (cfcₙ_predicate _ A)
        rw [← cfcₙ_mul _ _ A hsc.continuousOn hs0 hsc.continuousOn hs0]
        simp only [NNReal.mul_self_sqrt, hb]
      have hcomp : CFC.sqrt b * A * CFC.sqrt b = cfcₙ (fun x => f x * x) A := by
        rw [hsqrt]
        nth_rewrite 2 [← cfcₙ_id' ℝ≥0 A]
        rw [← cfcₙ_mul _ (fun x : ℝ≥0 => x) A hsc.continuousOn hs0 continuous_id'.continuousOn rfl,
          ← cfcₙ_mul (fun x => NNReal.sqrt (f x) * x) _ A (hsc.mul continuous_id').continuousOn
            (by simp) hsc.continuousOn hs0]
        congr 1
        funext x
        rw [mul_right_comm, NNReal.mul_self_sqrt]
      -- `b` has finite trace
      have hbfin : τ b < ∞ := by
        have hle : b ≤ cfcₙ (fun x => (‖A‖₊ ^ ((t : ℝ) - 1) * (δ ^ ((t : ℝ) - 1)⁻¹)⁻¹) * x) A := by
          refine cfcₙ_mono (fun x hx => ?_) hfc.continuousOn (by fun_prop) hf0 (by simp)
          have hxA : x ≤ ‖A‖₊ := by
            have := apply_le_nnNorm_cfcₙ_nnreal (fun x : ℝ≥0 => x) A hx
            rwa [cfcₙ_id' ℝ≥0 A] at this
          by_cases h : x ^ ((t : ℝ) - 1) ≤ δ
          · simp [f, tsub_eq_zero_of_le h]
          · have hx0 : δ ^ ((t : ℝ) - 1)⁻¹ ≤ x := by
              have := NNReal.rpow_le_rpow (not_le.1 h).le
                (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t - 1))
              rwa [NNReal.rpow_rpow_inv ht1] at this
            have hδ' : 0 < δ ^ ((t : ℝ) - 1)⁻¹ := NNReal.rpow_pos hδ
            calc f x ≤ ‖A‖₊ ^ ((t : ℝ) - 1) * 1 := by
                  rw [mul_one]
                  exact (hfle x).trans (NNReal.rpow_le_rpow hxA (by linarith))
              _ ≤ ‖A‖₊ ^ ((t : ℝ) - 1) * ((δ ^ ((t : ℝ) - 1)⁻¹)⁻¹ * x) := by
                  gcongr
                  rwa [← div_eq_inv_mul, one_le_div hδ']
              _ = _ := by ring
        rw [cfcₙ_const_mul_id _ A, NNReal.smul_def] at hle
        refine (hτ.1.mono hb0 hle).trans_lt ?_
        rw [hτ.1.map_nnreal_smul_of_nonneg _ hA]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top hτA
      -- its conjugate gauge is controlled by `X`
      have hbgauge : traceGauge τ t.conjExponent b ≤ X ^ (((t : ℝ) - 1) / t) := by
        rw [traceGauge_def, CFC.abs_of_nonneg _ hb0, hqv, inv_div]
        refine ENNReal.rpow_le_rpow (hτ.1.mono CFC.nnrpow_nonneg ?_)
          (div_nonneg (by linarith) ht0.le)
        have hqc : Continuous fun x : ℝ≥0 => NNReal.nnrpow x t.conjExponent :=
          NNReal.continuous_rpow_const (NNReal.coe_nonneg _)
        have hq0 : NNReal.nnrpow 0 t.conjExponent = 0 :=
          NNReal.zero_rpow (by rw [hqv]; exact div_ne_zero ht0.ne' ht1)
        rw [CFC.nnrpow_def, CFC.nnrpow_def, hb,
          ← cfcₙ_comp' (fun x => NNReal.nnrpow x t.conjExponent) f A hqc.continuousOn hq0
            hfc.continuousOn hf0]
        refine cfcₙ_mono (fun x _ => ?_) (hqc.comp hfc).continuousOn
          (NNReal.continuous_rpow_const ht0.le).continuousOn (by simp only [hf0, hq0])
          (NNReal.zero_rpow ht0.ne')
        calc (f x) ^ (t.conjExponent : ℝ) ≤ (x ^ ((t : ℝ) - 1)) ^ (t.conjExponent : ℝ) :=
              NNReal.rpow_le_rpow (hfle x) (NNReal.coe_nonneg _)
          _ = x ^ (t : ℝ) := by
              rw [← NNReal.rpow_mul, hqv]; congr 1; field_simp
      -- the error of the cut-off is at most `δ A`
      have hsplit : A ^ t ≤ CFC.sqrt b * A * CFC.sqrt b + (δ : ℝ) • A := by
        have hgc : Continuous fun x => f x * x := hfc.mul continuous_id
        rw [hcomp, ← NNReal.smul_def, ← cfcₙ_const_mul_id δ A,
          ← cfcₙ_add _ _ A hgc.continuousOn (by simp) (by fun_prop) (by simp), CFC.nnrpow_def]
        refine cfcₙ_mono (fun x _ => ?_) (NNReal.continuous_rpow_const ht0.le).continuousOn
          (hgc.add (by fun_prop)).continuousOn (NNReal.zero_rpow ht0.ne') (by simp)
        change x ^ (t : ℝ) ≤ f x * x + δ * x
        rw [← hmulpow, ← add_mul]
        gcongr
        exact le_tsub_add
      have hcpos : 0 ≤ CFC.sqrt b * A * CFC.sqrt b :=
        (CFC.sqrt_nonneg b).isSelfAdjoint.conjugate_nonneg hA
      calc X ≤ τ (CFC.sqrt b * A * CFC.sqrt b + (δ : ℝ) • A) :=
            hτ.1.mono CFC.nnrpow_nonneg hsplit
        _ = τ (CFC.sqrt b * A * CFC.sqrt b) + δ * τ A := by
            have hδA : 0 ≤ (δ : ℝ) • A := smul_nonneg δ.2 hA
            exact (hτ.1.map_add_of_nonneg hcpos hδA).trans
              (congrArg _ (hτ.1.map_nnreal_smul_of_nonneg δ hA))
        _ ≤ _ := by
            gcongr
            exact (hmax b hb0 hbfin).trans (by gcongr)
    -- remove the cut-off
    have hlim : X ≤ Q ^ 2 * (C * traceGauge τ t Z * X ^ (((t : ℝ) - 1) / t)) := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hκ : 0 < (τ A).toNNReal + 1 := by positivity
      refine (hcut (ε / ((τ A).toNNReal + 1)) (div_pos hε hκ)).trans ?_
      gcongr
      rw [← ENNReal.coe_toNNReal hτA.ne, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
        ENNReal.toNNReal_coe, div_mul_eq_mul_div, div_le_iff₀ hκ]
      gcongr
      exact le_self_add
    have hroot : X ^ (t : ℝ)⁻¹ ≤ Q ^ 2 * (C * traceGauge τ t Z) := by
      rcases eq_or_ne X 0 with h0 | h0
      · rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
      have hs : X = X ^ (t : ℝ)⁻¹ * X ^ (((t : ℝ) - 1) / t) := by
        rw [← ENNReal.rpow_add _ _ h0 hXfin.ne]
        nth_rewrite 1 [← ENNReal.rpow_one X]
        congr 1; field_simp; ring
      have hne0 : X ^ (((t : ℝ) - 1) / t) ≠ 0 := by
        simp [ENNReal.rpow_eq_zero_iff, h0, hXfin.ne]
      have hnet : X ^ (((t : ℝ) - 1) / t) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by linarith) ht0.le) hXfin.ne
      nth_rewrite 1 [hs] at hlim
      rw [← mul_assoc, ← mul_assoc] at hlim
      rw [← mul_assoc]
      exact (ENNReal.mul_le_mul_iff_left hne0 hnet).1 hlim
    -- square roots
    have hg : ∀ Y : M.toStarSubalgebra, 0 ≤ Y →
        traceGauge τ (2 * t) (CFC.sqrt Y) ^ (2 : ℝ) = traceGauge τ t Y := by
      intro Y hY
      have h1 : CFC.sqrt Y ^ (2 * t) = Y ^ t := by
        rw [CFC.sqrt_eq_nnrpow, CFC.nnrpow_nnrpow]
        congr 1
        rw [← mul_assoc, one_div, inv_mul_cancel₀ two_ne_zero, one_mul]
      have h2 : ((2 * t : ℝ≥0) : ℝ)⁻¹ * 2 = (t : ℝ)⁻¹ := by
        push_cast; field_simp
      rw [traceGauge_def, traceGauge_def, CFC.abs_of_nonneg _ (CFC.sqrt_nonneg Y),
        CFC.abs_of_nonneg _ hY, h1, ← ENNReal.rpow_mul, h2]
    refine (ENNReal.rpow_le_rpow_iff two_pos).1 ?_
    have hAX : traceGauge τ t A = X ^ (t : ℝ)⁻¹ := by
      rw [traceGauge_def, CFC.abs_of_nonneg _ hA]
    have hrhs : ((C + 1 : ℝ≥0) * Q * traceGauge τ (2 * t) (CFC.sqrt Z)) ^ (2 : ℝ) =
        ((C + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 * (Q : ℝ≥0∞) ^ 2 * traceGauge τ t Z := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        hg Z hZ, ENNReal.rpow_two, ENNReal.rpow_two]
    refine ((hg A hA).trans hAX).le.trans (le_of_le_of_eq ?_ hrhs.symm)
    calc X ^ (t : ℝ)⁻¹ ≤ Q ^ 2 * (C * traceGauge τ t Z) := hroot
      _ = C * Q ^ 2 * traceGauge τ t Z := by ring
      _ ≤ _ := by
          gcongr
          calc (C : ℝ≥0∞) ≤ (C + 1 : ℝ≥0) := by exact_mod_cast le_self_add
            _ ≤ ((C + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 := le_self_pow₀ (by simp) two_ne_zero
  have ha2 : ∀ i, τ (star (a i) * a i) < ∞ := fun i => by
    have := (traceGauge_lt_top_iff two_pos).1 (ha i)
    rw [powIntegrable_two] at this
    exact mem_sqIntegrable.1 this
  refine max_le ?_ ?_
  · exact (key _ _ (fun i => star_mul_self_nonneg (a i)) (fun i => star_mul_self_nonneg (z i)) ha2
      hcol).trans (by gcongr; exact le_max_left _ _)
  · exact (key _ _ (fun i => mul_star_self_nonneg (a i)) (fun i => mul_star_self_nonneg (z i))
      (fun i => by rw [← hτ.1.map_star_mul_self]; exact ha2 i) hrow).trans
      (by gcongr; exact le_max_right _ _)

/-- Truncated `L^p` bound, `p = 2t > 2`: `S i = Ψ_i A` are the pieces of the multiplier and `Θ i`
the enlarged bands. The bound does not depend on the number `n` of bands. -/
theorem traceGauge_sum_pieces_le :
    ∀ t : ℝ≥0, 1 < t → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsNSFTrace M τ → IsJXSemigroup M τ T →
      ∀ (n : ℕ) (Θ S : Fin n → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (K Q : ℝ≥0),
      (∀ i x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (Θ i x) < ∞) →
      (∀ i x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (S i x) < ∞) →
      (∀ i x, traceGauge τ 2 x < ∞ → Θ i (S i x) = S i x) →
      (∀ i x, traceGauge τ 2 x < ∞ → S i (Θ i x) = S i x) →
      (∀ (ε : Fin n → Bool) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ (2 * t) (∑ i, (if ε i then (1 : ℂ) else -1) • Θ i x) ≤
          K * traceGauge τ (2 * t) x) →
      (∀ i, ∀ x b : M.toStarSubalgebra, traceGauge τ 2 x < ∞ → 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * (star (S i x) * S i x) * CFC.sqrt b) ≤
          Q ^ 2 * ⨆ s, τ (CFC.sqrt (star x * x) * T s b * CFC.sqrt (star x * x))) →
      (∀ i, ∀ x b : M.toStarSubalgebra, traceGauge τ 2 x < ∞ → 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * (S i x * star (S i x)) * CFC.sqrt b) ≤
          Q ^ 2 * ⨆ s, τ (CFC.sqrt (x * star x) * T s b * CFC.sqrt (x * star x))) →
      ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ →
        traceGauge τ (2 * t) (∑ i, S i x) ≤ C * K ^ 2 * Q * traceGauge τ (2 * t) x := by
  intro t ht
  have hr : (2 : ℝ≥0) ≤ 2 * t := le_mul_of_one_le_right zero_le ht.le
  obtain ⟨C₁, hC₁⟩ := capNorm_le_of_signSum_le.{u} (2 * t) hr
  obtain ⟨C₂, hC₂⟩ := traceGauge_sum_le_capNorm.{u} (2 * t) hr
  obtain ⟨C₃, hC₃⟩ := capNorm_le_of_oneScale.{u} t ht
  refine ⟨C₂ * C₃ * C₁, fun H _ _ _ M τ T hτ hT n Θ S K Q hΘ2 hS2 hΘS hSΘ hsign hcol hrow x hx =>
    ?_⟩
  have hLr : ∀ y : M.toStarSubalgebra, traceGauge τ 2 y < ∞ → traceGauge τ (2 * t) y < ∞ :=
    fun y hy => (traceGauge_lt_top_iff (two_pos.trans_le hr)).2 <| powIntegrable_mono
      hτ.1.map_nnreal_smul_of_nonneg hτ.1.mono two_pos hr ((traceGauge_lt_top_iff two_pos).1 hy)
  -- lower Littlewood–Paley bound
  have h1 := hC₂ H M τ hτ n Θ K (fun i => S i x) hsign (fun i => hS2 i x hx) fun i => hΘS i x hx
  -- square functions of the pieces, `S i x = S i (Θ i x)`
  have h2 := hC₃ H M τ T hτ hT n (fun i => Θ i x) (fun i => S i x) Q (fun i => hS2 i x hx)
    (fun i b hb hb' => by simpa only [hSΘ i x hx] using hcol i (Θ i x) b (hΘ2 i x hx) hb hb')
    (fun i b hb hb' => by simpa only [hSΘ i x hx] using hrow i (Θ i x) b (hΘ2 i x hx) hb hb')
  -- upper Littlewood–Paley bound
  have h3 := hC₁ H M τ hτ n (fun i => Θ i x) _ (fun i => hLr _ (hΘ2 i x hx)) fun ε => hsign ε x hx
  calc _ ≤ C₂ * K * (C₃ * Q * (C₁ * (K * traceGauge τ (2 * t) x))) :=
        h1.trans (by gcongr; exact h2.trans (by gcongr))
    _ = _ := by push_cast; ring

end GSSpectral.Operator
