module

public import GSSpectral.Operator.QuadraticForm
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# The truncated `L^p` bound from hypotheses (a)–(d)

Concrete, truncated form of the Main Theorem (blueprint `T:nc`, `C:ncsg`). `k` is the number of
bands; no constant depends on it.

* `IsBandSystem` — hypothesis (a), with what the proof uses of (A2) and (A3);
* `IsSmoothAtScales` — the smoothness condition `E:K`, uniform over the scales;
* `traceGauge_sum_pieces_le_of_two_lt` — the bound for `2 < p < ∞`;
* `traceGauge_two_sum_pieces_le` — the bound for `p = 2`, without (c) and (d);
* `traceGauge_sum_pieces_le_of_lt_two` — the bound for `1 < p < 2`, by duality with `A*`.
-/

@[expose] public section

open scoped ENNReal NNReal
open TauCeti

namespace GSSpectral.Operator

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type v} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
  {M' : VonNeumannAlgebra H'} {τ' : M'.toStarSubalgebra → ℝ≥0∞} {n V : ℝ≥0}
  {hτ : IsTrace τ} {hτ' : IsTrace τ'}

/-! ## Definitions -/

/-- Hypothesis (a), `H:gen`, with what the proof uses of (A2) and (A3), for finitely many bands.
`ψ i`, `ϑ i ∈ L¹ ∩ M'` are the symbols `Ψ_i`, `Θ_i`, and `mult m = m(L)`. -/
structure IsBandSystem (Φ : FourierPair M τ M' τ' hτ hτ')
    (mult : (ℝ → ℂ) → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (θ : ℝ → ℂ) (a : ℝ)
    (A : M'.toStarSubalgebra) {k : ℕ} (κ : Fin k → ℝ) (ϑ ψ : Fin k → domain τ') : Prop where
  pos : ∀ i, 0 < κ i
  lacunary : ∀ i j, i < j → a * κ i ≤ κ j
  /-- `Θ_i = θ(κ_i⁻¹ L)`. -/
  symbol : ∀ i, Φ.IsMultiplier (ϑ i) (mult fun l => θ (l / κ i))
  /-- `m ↦ m(L)` is additive on the sign sums of the bands. -/
  map_signSum : ∀ (ε : Fin k → Bool) (z : M.toStarSubalgebra),
    mult (fun l => ∑ i, (if ε i then (1 : ℂ) else -1) * θ (l / κ i)) z =
      ∑ i, (if ε i then (1 : ℂ) else -1) • mult (fun l => θ (l / κ i)) z
  isSelfAdjoint_enlarged : ∀ i, IsSelfAdjoint (ϑ i : M'.toStarSubalgebra)
  isSelfAdjoint_piece : ∀ i, IsSelfAdjoint (ψ i : M'.toStarSubalgebra)
  /-- The reproducing identity `Θ_i Ψ_i = Ψ_i` (`L:repro`). -/
  reproducing : ∀ i, (ϑ i : M'.toStarSubalgebra) * ψ i = ψ i
  /-- `A` is decomposable: it commutes with the bands. -/
  commute_enlarged : ∀ i, Commute A (ϑ i : M'.toStarSubalgebra)
  commute_piece : ∀ i, Commute A (ψ i : M'.toStarSubalgebra)

/-- The smoothness condition `E:K`, uniform over the scales: `‖J^s_{ρ_i}[Ψ_i A]‖_{n/s,1} ≤ K ρ_i^s`
for every `i`. -/
def IsSmoothAtScales (Φ : FourierPair M τ M' τ' hτ hτ') (D : LengthPVM M τ n V) (s K : ℝ≥0)
    (A : M'.toStarSubalgebra) {k : ℕ} (ρ : Fin k → ℝ≥0) (ψ : Fin k → domain τ') : Prop :=
  ∀ i, 0 < ρ i ∧ ∃ B' : domain τ',
    Φ.IsBessel D s (ρ i) ⟨(ψ i : M'.toStarSubalgebra) * A, hτ'.mul_mem_domain_right A (ψ i).2⟩ B' ∧
      lorentzGauge τ' (B' : M'.toStarSubalgebra) ((n / s : ℝ≥0) : ℝ≥0∞) 1 ≤
        ((K * ρ i ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞)

/-! ## Results -/

/-- **Truncated Main Theorem, `2 < p < ∞`** (`C:ncsg`, `T:nc`(i)). `S i` acts as `Ψ_i A`. -/
theorem traceGauge_sum_pieces_le_of_two_lt :
    ∀ p n s : ℝ≥0, 2 < p → s < n → n < 2 * s →
      ∀ (N : ℕ) (θ : ℝ → ℂ) (α β a : ℝ), 0 < α → 1 < a → ContDiff ℝ N θ →
      tsupport θ ⊆ Set.Icc α β → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (H' : Type v) [NormedAddCommGroup H']
      [InnerProductSpace ℂ H'] [CompleteSpace H'] (M : VonNeumannAlgebra H)
      (M' : VonNeumannAlgebra H') (τ : M.toStarSubalgebra → ℝ≥0∞)
      (τ' : M'.toStarSubalgebra → ℝ≥0∞) (hτ : IsNSFTrace M τ) (hτ' : IsNSFTrace M' τ')
      (Φ : FourierPair M τ M' τ' hτ.1 hτ'.1) (V : ℝ≥0) (_ : 0 < V) (D : LengthPVM M τ n V)
      (mult : (ℝ → ℂ) → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
      (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (CHM CG CCS K : ℝ≥0)
      (A : M'.toStarSubalgebra) (k : ℕ) (κ : Fin k → ℝ) (ρ : Fin k → ℝ≥0)
      (ϑ ψ : Fin k → domain τ') (S : Fin k → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsBandSystem Φ mult θ a A κ ϑ ψ → HasMikhlinCalculus M τ p N CHM mult →
      IsJXSemigroup M τ T → Φ.DominatesBalls D T CG → Φ.CorrCauchySchwarz D CCS →
      IsSmoothAtScales Φ D s K A ρ ψ →
      (∀ i, Φ.IsMultiplier ⟨(ψ i : M'.toStarSubalgebra) * A,
        hτ'.1.mul_mem_domain_right A (ψ i).2⟩ (S i)) →
      ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ →
        traceGauge τ p (∑ i, S i x) ≤
          ((C * CHM ^ 2 * K * V ^ ((s / n : ℝ) - 1 / 2) * NNReal.sqrt (CCS * CG) : ℝ≥0) : ℝ≥0∞) *
            traceGauge τ p x := by
  intro p n s hp hsn hns N θ α β a hα ha hθ hsupp
  have ht : 1 < p / 2 := by rw [one_lt_div two_pos]; exact hp
  have h2t : 2 * (p / 2) = p := mul_div_cancel₀ p two_ne_zero
  obtain ⟨C₁, hC₁⟩ := signSum_le_of_hasMikhlinCalculus.{u} N θ α β a hα ha hθ hsupp
  obtain ⟨C₂, hC₂⟩ := quadraticForm_le_iSup_semigroup.{u, v} n s hsn hns
  obtain ⟨C₃, hC₃⟩ := traceGauge_sum_pieces_le.{u} (p / 2) ht
  refine ⟨C₃ * C₁ ^ 2 * C₂, ?_⟩
  intro H _ _ _ H' _ _ _ M M' τ τ' hτ hτ' Φ V hV D mult T CHM CG CCS K A k κ ρ ϑ ψ S hband hHM hT
    hdom hCS hsmooth hS x hx
  have hsq2 : ∀ y : M.toStarSubalgebra, traceGauge τ 2 y < ∞ ↔ τ (star y * y) < ∞ := fun y => by
    rw [traceGauge_lt_top_iff two_pos, powIntegrable_two, mem_sqIntegrable]
  -- `L¹ ∩ M` is dense in `L² ∩ M` for the `L²` norm
  have hdense : ∀ y : M.toStarSubalgebra, τ (star y * y) < ∞ → ∃ z : ℕ → domain τ,
      Filter.Tendsto (fun j => τ (star (y - z j) * (y - z j))) Filter.atTop (nhds 0) := by
    intro y hy
    set h := star y * y with hh
    have hh0 : 0 ≤ h := star_mul_self_nonneg y
    let f : ℕ → ℝ≥0 → ℝ≥0 := fun j t => min (((j : ℝ≥0) + 1) * t) 1
    let r : ℕ → ℝ≥0 → ℝ≥0 := fun j t => (1 - f j t) * t * (1 - f j t)
    have hf : ∀ j, Continuous (f j) := fun j => by fun_prop
    have hr : ∀ j, Continuous (r j) := fun j =>
      ((continuous_const.sub (hf j)).mul continuous_id).mul (continuous_const.sub (hf j))
    have hf' : ∀ j, Continuous fun t => 1 - f j t := fun j => continuous_const.sub (hf j)
    have hr' : ∀ j, Continuous fun t => t - r j t := fun j => continuous_id'.sub (hr j)
    have hrle : ∀ j t, r j t ≤ t := fun j t => by
      calc r j t ≤ 1 * t * 1 := by dsimp only [r]; gcongr <;> exact tsub_le_self
        _ = t := by ring
    have hranti : ∀ i j, i ≤ j → ∀ t, r j t ≤ r i t := fun i j hij t => by
      have h1 : f i t ≤ f j t := by dsimp only [f]; gcongr
      dsimp only [r]
      gcongr
    have hc0 : ∀ j, 0 ≤ cfc (f j) h := fun j => cfc_predicate _ _
    have hcsq : ∀ j, cfc (f j) h ∈ sqIntegrable τ := fun j => by
      rw [mem_sqIntegrable, (hc0 j).isSelfAdjoint.star_eq,
        ← cfc_mul _ _ h (hf j).continuousOn (hf j).continuousOn]
      have hle : cfc (fun t => f j t * f j t) h ≤ (((j : ℝ≥0) + 1 : ℝ≥0) : ℝ) • h := by
        rw [← NNReal.smul_def, ← cfc_const_mul_id ((j : ℝ≥0) + 1) h]
        refine cfc_mono (fun t _ => ?_) ((hf j).mul (hf j)).continuousOn (by fun_prop)
        calc f j t * f j t ≤ (((j : ℝ≥0) + 1) * t) * 1 :=
          mul_le_mul' (min_le_left _ _) (min_le_right _ _)
          _ = _ := mul_one _
      refine (hτ.1.mono (cfc_predicate _ _) hle).trans_lt ?_
      rw [hτ.1.map_nnreal_smul_of_nonneg _ hh0]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hy
    have hzmem : ∀ j, y * cfc (f j) h ∈ domain τ := fun j => by
      have := hτ.1.mul_star_mem_domain (mem_sqIntegrable.2 hy) (hcsq j)
      rwa [(hc0 j).isSelfAdjoint.star_eq] at this
    refine ⟨fun j => ⟨y * cfc (f j) h, hzmem j⟩, ?_⟩
    have hrest : ∀ j, star (y - y * cfc (f j) h) * (y - y * cfc (f j) h) = cfc (r j) h := by
      intro j
      have h1 : 1 - cfc (f j) h = cfc (fun t => 1 - f j t) h := by
        rw [sub_eq_iff_eq_add, ← cfc_add h (fun t => 1 - f j t) (f j) (hf' j).continuousOn
          (hf j).continuousOn, ← cfc_one ℝ≥0 h]
        refine cfc_congr fun t _ => ?_
        exact (tsub_add_cancel_of_le (min_le_right _ _)).symm
      have h2 : y - y * cfc (f j) h = y * cfc (fun t => 1 - f j t) h := by
        rw [← h1, mul_sub, mul_one]
      have h3 : 0 ≤ cfc (fun t => 1 - f j t) h := cfc_predicate _ _
      have h4 : cfc (r j) h = cfc (fun t => 1 - f j t) h * h * cfc (fun t => 1 - f j t) h := by
        nth_rewrite 3 [← cfc_id' ℝ≥0 h]
        rw [← cfc_mul (fun t => 1 - f j t) (fun t => t) h (hf' j).continuousOn
            continuous_id'.continuousOn,
          ← cfc_mul (fun t => (1 - f j t) * t) (fun t => 1 - f j t) h
            ((hf' j).mul continuous_id').continuousOn (hf' j).continuousOn]
      rw [h2, star_mul, h3.isSelfAdjoint.star_eq, h4, hh]
      simp only [mul_assoc]
    -- the complementary parts increase to `h`
    let e : ℕ → M.toStarSubalgebra := fun j => cfc (fun t => t - r j t) h
    have he0 : ∀ j, 0 ≤ e j := fun j => cfc_predicate _ _
    have hsplit : ∀ j, e j + cfc (r j) h = h := fun j => by
      change cfc (fun t => t - r j t) h + _ = _
      rw [← cfc_add h (fun t => t - r j t) (r j) (hr' j).continuousOn (hr j).continuousOn]
      nth_rewrite 2 [← cfc_id' ℝ≥0 h]
      exact cfc_congr fun t _ => tsub_add_cancel_of_le (hrle j t)
    have hemono : Monotone e := fun i j hij =>
      cfc_mono (fun t _ => tsub_le_tsub_left (hranti i j hij t) t)
        (hr' i).continuousOn (hr' j).continuousOn
    have hnorm : ∀ j : ℕ, ‖cfc (r j) h‖ ≤ 1 / ((j : ℝ) + 1) := fun j => by
      have : ‖cfc (r j) h‖₊ ≤ 1 / ((j : ℝ≥0) + 1) := by
        refine nnNorm_cfc_nnreal_le fun t _ => ?_
        rcases le_or_gt 1 (((j : ℝ≥0) + 1) * t) with h1 | h1
        · simp [r, f, min_eq_right h1]
        · refine (hrle j t).trans ?_
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact h1.le
      exact_mod_cast this
    have helim : Filter.Tendsto e Filter.atTop (nhds h) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have : e j - h = -cfc (r j) h := by nth_rewrite 1 [← hsplit j]; abel
      rw [this, norm_neg]
      exact hnorm j
    obtain ⟨σ, hσ⟩ := hτ.2.2.2
    have htend : Filter.Tendsto (fun j => τ (e j)) Filter.atTop (nhds (τ h)) := by
      have h1 := σ.tendsto (ι := ULift.{u} ℕ) (x := fun j => ⟨e j.down, he0 _⟩) (y := ⟨h, hh0⟩)
        (fun i j hij => hemono hij) (by
          refine ((ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
            ).continuous.tendsto _).comp ((continuous_subtypeVal.tendsto _).comp
              (helim.comp ?_))
          exact Filter.tendsto_atTop_atTop.2 fun b => ⟨⟨b⟩, fun a ha => ha⟩)
      have h2 : Filter.Tendsto (fun j : ℕ => (ULift.up.{u} j)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.2 fun b => ⟨b.down, fun a ha => ha⟩
      have h3 := h1.comp h2
      rw [← hσ h hh0] at h3
      exact h3.congr fun j => (hσ _ (he0 j)).symm
    have hrtr : ∀ j, τ (cfc (r j) h) = τ h - τ (e j) := fun j => by
      have h1 : τ (e j) + τ (cfc (r j) h) = τ h := by
        rw [← hτ.1.map_add_of_nonneg (he0 j) (cfc_predicate _ _), hsplit]
      have h2 : τ (e j) ≠ ∞ := ((le_self_add.trans_eq h1).trans_lt hy).ne
      rw [← h1, ENNReal.add_sub_cancel_left h2]
    simp only [hrest, hrtr]
    have h5 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := τ h)) htend (Or.inl hy.ne)
    rwa [tsub_self] at h5
  -- an `L²`-bounded map that vanishes on `L¹ ∩ M` vanishes on `L² ∩ M`
  have hext : ∀ (P : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (c : ℝ≥0),
      (∀ y, τ (star y * y) < ∞ → τ (star (P y) * P y) ≤ c * τ (star y * y)) →
      (∀ z : domain τ, P z = 0) → ∀ y, τ (star y * y) < ∞ → P y = 0 := by
    intro P c hP hz y hy
    obtain ⟨z, hzlim⟩ := hdense y hy
    have hle : ∀ j, τ (star (P y) * P y) ≤ c * τ (star (y - z j) * (y - z j)) := fun j => by
      have hzj := hτ.1.domain_subset_sqIntegrable (z j).2
      have h1 : y - z j ∈ sqIntegrable τ := by
        have := hτ.1.add_mem_sqIntegrable (mem_sqIntegrable.2 hy)
          (hτ.1.smul_mem_sqIntegrable (-1) hzj)
        simpa [sub_eq_add_neg] using this
      have h2 := hP _ (mem_sqIntegrable.1 h1)
      rwa [map_sub, hz, sub_zero] at h2
    have h0 : τ (star (P y) * P y) ≤ 0 := by
      have hlim := ENNReal.Tendsto.const_mul (a := (c : ℝ≥0∞)) hzlim (Or.inr ENNReal.coe_ne_top)
      rw [mul_zero] at hlim
      exact ge_of_tendsto' hlim hle
    have h1 := hτ.2.1.eq_zero (star_mul_self_nonneg _) (le_antisymm h0 zero_le)
    exact star_mul_self_eq_zero.1 h1
  -- the `L²` bound of a multiplier, squared
  have hbd : ∀ (B : domain τ') (R : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      Φ.IsMultiplier B R → ∃ c : ℝ≥0, ∀ y, τ (star y * y) < ∞ →
        τ (star (R y) * R y) ≤ c * τ (star y * y) := by
    intro B R hR
    obtain ⟨c, hc⟩ := hR.2
    refine ⟨c ^ 2, fun y hy => ?_⟩
    have h1 := ENNReal.rpow_le_rpow (hc y ((hsq2 y).2 hy)) zero_le_two
    rw [traceGauge_two, traceGauge_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.rpow_inv_rpow two_ne_zero, ENNReal.rpow_inv_rpow two_ne_zero, ENNReal.rpow_two] at h1
    exact_mod_cast h1
  have hsqF : ∀ w : domain τ, Φ.F w ∈ sqIntegrable τ' := fun w => by
    rw [← powIntegrable_two, ← traceGauge_lt_top_iff two_pos, Φ.gauge_F,
      traceGauge_lt_top_iff two_pos, powIntegrable_two]
    exact hτ.1.domain_subset_sqIntegrable w.2
  have hsqv : ∀ w : domain τ', Φ.Finv w ∈ sqIntegrable τ := fun w => by
    rw [← powIntegrable_two, ← traceGauge_lt_top_iff two_pos, Φ.gauge_Finv,
      traceGauge_lt_top_iff two_pos, powIntegrable_two]
    exact hτ'.1.domain_subset_sqIntegrable w.2
  have hNF : ∀ w : domain τ, τ' (star (Φ.F w) * Φ.F w) =
      τ (star (w : M.toStarSubalgebra) * w) := fun w => by
    have h := Φ.gauge_F w
    rw [traceGauge_two, traceGauge_two] at h
    exact ENNReal.rpow_left_injective (by norm_num : (2 : ℝ)⁻¹ ≠ 0) h
  have hNv : ∀ w : domain τ', τ (star (Φ.Finv w) * Φ.Finv w) =
      τ' (star (w : M'.toStarSubalgebra) * w) := fun w => by
    have h := Φ.gauge_Finv w
    rw [traceGauge_two, traceGauge_two] at h
    exact ENNReal.rpow_left_injective (by norm_num : (2 : ℝ)⁻¹ ≠ 0) h
  -- `‖𝓕 z - u‖₂ = ‖z - 𝓕⁻¹ u‖₂`
  have hiso : ∀ (z : domain τ) (w : domain τ'),
      τ' (star ((w : M'.toStarSubalgebra) - Φ.F z) * (w - Φ.F z)) =
        τ (star (Φ.Finv w - z) * (Φ.Finv w - z)) := by
    intro z w
    have hz := hτ.1.domain_subset_sqIntegrable z.2
    have hw := hτ'.1.domain_subset_sqIntegrable w.2
    have hd : Φ.Finv w - z ∈ sqIntegrable τ := by
      simpa [sub_eq_add_neg] using
        hτ.1.add_mem_sqIntegrable (hsqv w) (hτ.1.smul_mem_sqIntegrable (-1) hz)
    have hd' : (w : M'.toStarSubalgebra) - Φ.F z ∈ sqIntegrable τ' := by
      simpa [sub_eq_add_neg] using
        hτ'.1.add_mem_sqIntegrable hw (hτ'.1.smul_mem_sqIntegrable (-1) (hsqF z))
    have e₁ : hτ'.1.linearMap ⟨star (w : M'.toStarSubalgebra) * w,
          star_mul_self_mem_domain hw⟩ =
        hτ.1.linearMap ⟨star (Φ.Finv w) * Φ.Finv w, star_mul_self_mem_domain (hsqv w)⟩ := by
      rw [hτ.1.linearMap_apply_of_mem_finitePart (star_mul_self_mem_finitePart_iff.2 (hsqv w)),
        hτ'.1.linearMap_apply_of_mem_finitePart (star_mul_self_mem_finitePart_iff.2 hw), hNv]
    have e₂ : hτ'.1.linearMap ⟨star (Φ.F z) * Φ.F z, star_mul_self_mem_domain (hsqF z)⟩ =
        hτ.1.linearMap ⟨star (z : M.toStarSubalgebra) * z, star_mul_self_mem_domain hz⟩ := by
      rw [hτ.1.linearMap_apply_of_mem_finitePart (star_mul_self_mem_finitePart_iff.2 hz),
        hτ'.1.linearMap_apply_of_mem_finitePart (star_mul_self_mem_finitePart_iff.2 (hsqF z)), hNF]
    have e₃ := Φ.adjoint z w
    have e₄ := congrArg (starRingEnd ℂ) e₃
    rw [← hτ.1.linearMap_star, ← hτ'.1.linearMap_star] at e₄
    have e₅ : hτ'.1.linearMap ⟨star ((w : M'.toStarSubalgebra) - Φ.F z) * (w - Φ.F z),
          star_mul_self_mem_domain hd'⟩ =
        hτ.1.linearMap ⟨star (Φ.Finv w - z) * (Φ.Finv w - z), star_mul_self_mem_domain hd⟩ := by
      have h := congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) e₁ e₃) e₄) e₂
      simp only [← map_sub, ← map_add] at h
      refine (congrArg hτ'.1.linearMap (Subtype.ext ?_)).trans
        (h.trans (congrArg hτ.1.linearMap (Subtype.ext ?_)))
      · simp only [Submodule.coe_add, Submodule.coe_sub, star_mul, star_star, star_sub]
        noncomm_ring
      · simp only [Submodule.coe_add, Submodule.coe_sub, star_mul, star_star, star_sub]
        noncomm_ring
    rw [hτ.1.linearMap_apply_of_mem_finitePart (star_mul_self_mem_finitePart_iff.2 hd),
      hτ'.1.linearMap_apply_of_mem_finitePart (star_mul_self_mem_finitePart_iff.2 hd')] at e₅
    exact (ENNReal.toReal_eq_toReal_iff' (mem_sqIntegrable.1 hd').ne
      (mem_sqIntegrable.1 hd).ne).1 (by exact_mod_cast e₅)
  -- a multiplier acts on `𝓕⁻¹ u` through its symbol
  have hact : ∀ (B : domain τ') (R : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      Φ.IsMultiplier B R → ∀ w : domain τ', R (Φ.Finv w) =
        Φ.Finv ⟨(B : M'.toStarSubalgebra) * w, hτ'.1.mul_mem_domain_right _ B.2⟩ := by
    intro B R hR w
    obtain ⟨c, hc⟩ := hbd B R hR
    obtain ⟨z, hzlim⟩ := hdense _ (mem_sqIntegrable.1 (hsqv w))
    set y₀ := Φ.Finv ⟨(B : M'.toStarSubalgebra) * w, hτ'.1.mul_mem_domain_right _ B.2⟩ with hy₀
    set b := ‖star (B : M'.toStarSubalgebra) * B‖₊ with hb
    have hle : ∀ j, τ (star (R (Φ.Finv w) - y₀) * (R (Φ.Finv w) - y₀)) ≤
        (2 * (c + b) : ℝ≥0) * τ (star (Φ.Finv w - z j) * (Φ.Finv w - z j)) := fun j => by
      have hzj := hτ.1.domain_subset_sqIntegrable (z j).2
      have h1 : Φ.Finv w - z j ∈ sqIntegrable τ := by
        simpa [sub_eq_add_neg] using
          hτ.1.add_mem_sqIntegrable (hsqv w) (hτ.1.smul_mem_sqIntegrable (-1) hzj)
      let q : domain τ' := ⟨(B : M'.toStarSubalgebra) * (Φ.F (z j) - w),
        hτ'.1.mul_mem_domain_right _ B.2⟩
      have h2 : R (Φ.Finv w) - y₀ = R (Φ.Finv w - z j) + Φ.Finv q := by
        have h3 : Φ.Finv q = R (z j) - y₀ := by
          rw [hR.1 (z j), hy₀, ← map_sub]
          exact congrArg Φ.Finv (Subtype.ext (mul_sub _ _ _))
        rw [h3, map_sub]; abel
      have h4 : τ (star (Φ.Finv q) * Φ.Finv q) ≤
          b * τ (star (Φ.Finv w - z j) * (Φ.Finv w - z j)) := by
        rw [hNv q, ← hiso (z j) w]
        refine (hτ'.1.map_star_mul_mul_le _ _).trans_eq ?_
        rw [← neg_sub (w : M'.toStarSubalgebra) (Φ.F (z j)), star_neg, neg_mul_neg]
      rw [h2]
      refine (hτ.1.map_star_add_mul_add_le _ _).trans ?_
      calc _ ≤ 2 * (c * τ (star (Φ.Finv w - z j) * (Φ.Finv w - z j)) +
            b * τ (star (Φ.Finv w - z j) * (Φ.Finv w - z j))) := by
            gcongr
            exact hc _ (mem_sqIntegrable.1 h1)
        _ = _ := by push_cast; ring
    have h0 : τ (star (R (Φ.Finv w) - y₀) * (R (Φ.Finv w) - y₀)) ≤ 0 := by
      have hlim := ENNReal.Tendsto.const_mul (a := ((2 * (c + b) : ℝ≥0) : ℝ≥0∞)) hzlim
        (Or.inr ENNReal.coe_ne_top)
      rw [mul_zero] at hlim
      exact ge_of_tendsto' hlim hle
    have h1 := hτ.2.1.eq_zero (star_mul_self_nonneg _) (le_antisymm h0 zero_le)
    exact sub_eq_zero.1 (star_mul_self_eq_zero.1 h1)
  let Θ : Fin k → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra := fun i =>
    mult fun l => θ (l / κ i)
  have hpres : ∀ (B : domain τ') (R : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      Φ.IsMultiplier B R → ∀ y, traceGauge τ 2 y < ∞ → traceGauge τ 2 (R y) < ∞ := by
    intro B R hR y hy
    obtain ⟨c, hc⟩ := hR.2
    exact (hc y hy).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hy)
  have hψϑ : ∀ i, (ψ i : M'.toStarSubalgebra) * ϑ i = ψ i := fun i => by
    have h := congrArg star (hband.reproducing i)
    rwa [star_mul, (hband.isSelfAdjoint_enlarged i).star_eq,
      (hband.isSelfAdjoint_piece i).star_eq] at h
  -- composition of two multipliers minus one of them, on `L² ∩ M`
  have hcomp : ∀ (B₁ B₂ B : domain τ') (R₁ R₂ R : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      Φ.IsMultiplier B₁ R₁ → Φ.IsMultiplier B₂ R₂ → Φ.IsMultiplier B R →
      (B₁ : M'.toStarSubalgebra) * B₂ = B →
      ∀ y, traceGauge τ 2 y < ∞ → R₁ (R₂ y) = R y := by
    intro B₁ B₂ B R₁ R₂ R h₁ h₂ h₃ hB y hy
    obtain ⟨c₁, hc₁⟩ := hbd B₁ R₁ h₁
    obtain ⟨c₂, hc₂⟩ := hbd B₂ R₂ h₂
    obtain ⟨c₃, hc₃⟩ := hbd B R h₃
    have h := hext (R₁ ∘ₗ R₂ - R) (2 * (c₁ * c₂ + c₃)) (fun y hy => ?_) (fun z => ?_) y
      ((hsq2 y).1 hy)
    · exact sub_eq_zero.1 h
    · have h4 : τ (star (R₂ y) * R₂ y) < ∞ :=
        (hc₂ y hy).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hy)
      have h5 := hτ.1.map_star_add_mul_add_le (R₁ (R₂ y)) (-R y)
      rw [star_neg, neg_mul_neg, ← sub_eq_add_neg] at h5
      refine h5.trans ?_
      calc _ ≤ 2 * (c₁ * (c₂ * τ (star y * y)) + c₃ * τ (star y * y)) := by
            gcongr
            · exact (hc₁ _ h4).trans (by gcongr; exact hc₂ y hy)
            · exact hc₃ y hy
        _ = _ := by push_cast; ring
    · change R₁ (R₂ z) - R z = 0
      rw [h₂.1 z, hact B₁ R₁ h₁, h₃.1 z, sub_eq_zero]
      exact congrArg Φ.Finv (Subtype.ext (by simp only [← mul_assoc, hB]))
  have hΘS : ∀ i y, traceGauge τ 2 y < ∞ → Θ i (S i y) = S i y := fun i =>
    hcomp (ϑ i) _ _ (Θ i) (S i) (S i) (hband.symbol i) (hS i) (hS i)
      (by simp only [← mul_assoc, hband.reproducing i])
  have hSΘ : ∀ i y, traceGauge τ 2 y < ∞ → S i (Θ i y) = S i y := fun i =>
    hcomp _ (ϑ i) _ (S i) (Θ i) (S i) (hS i) (hband.symbol i) (hS i)
      (by simp only [mul_assoc, (hband.commute_enlarged i).eq]; simp only [← mul_assoc, hψϑ i])
  have hquad : ∀ i, ∀ y b : M.toStarSubalgebra, traceGauge τ 2 y < ∞ → 0 ≤ b → τ b < ∞ →
      τ (CFC.sqrt b * (star (S i y) * S i y) * CFC.sqrt b) ≤
          ((C₂ * K * V ^ ((s / n : ℝ) - 1 / 2) * NNReal.sqrt (CCS * CG) : ℝ≥0) : ℝ≥0∞) ^ 2 *
            ⨆ t, τ (CFC.sqrt (star y * y) * T t b * CFC.sqrt (star y * y)) ∧
      τ (CFC.sqrt b * (S i y * star (S i y)) * CFC.sqrt b) ≤
          ((C₂ * K * V ^ ((s / n : ℝ) - 1 / 2) * NNReal.sqrt (CCS * CG) : ℝ≥0) : ℝ≥0∞) ^ 2 *
            ⨆ t, τ (CFC.sqrt (y * star y) * T t b * CFC.sqrt (y * star y)) := fun i => by
    obtain ⟨hρ, B', hB', hle⟩ := hsmooth i
    exact hC₂ H H' M M' τ τ' hτ hτ' Φ V hV D T CG CCS K (ρ i) _ B' (S i) hρ hdom hCS hB' hle (hS i)
  have hmain := hC₃ H M τ T hτ hT k Θ S (C₁ * CHM)
    (C₂ * K * V ^ ((s / n : ℝ) - 1 / 2) * NNReal.sqrt (CCS * CG))
    (fun i => hpres _ _ (hband.symbol i)) (fun i => hpres _ _ (hS i)) hΘS hSΘ
    (fun ε y hy => by
      rw [h2t]
      exact_mod_cast hC₁ H M τ p CHM mult hHM k κ hband.pos hband.lacunary hband.map_signSum ε y hy)
    (fun i y b hy hb hb' => (hquad i y b hy hb hb').1)
    (fun i y b hy hb hb' => (hquad i y b hy hb hb').2) x hx
  rw [h2t] at hmain
  refine hmain.trans_eq ?_
  congr 1
  push_cast
  ring

open MeasureTheory Filter Topology in
/-- **Truncated Main Theorem, `p = 2`**. Only the bands, the calculus at `2` and the smoothness of
`A` are needed: no semigroup and no correlation hypothesis. -/
theorem traceGauge_two_sum_pieces_le :
    ∀ n s : ℝ≥0, s < n → n < 2 * s →
      ∀ (N : ℕ) (θ : ℝ → ℂ) (α β a : ℝ), 0 < α → 1 < a → ContDiff ℝ N θ →
      tsupport θ ⊆ Set.Icc α β → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (H' : Type v) [NormedAddCommGroup H']
      [InnerProductSpace ℂ H'] [CompleteSpace H'] (M : VonNeumannAlgebra H)
      (M' : VonNeumannAlgebra H') (τ : M.toStarSubalgebra → ℝ≥0∞)
      (τ' : M'.toStarSubalgebra → ℝ≥0∞) (hτ : IsNSFTrace M τ) (hτ' : IsNSFTrace M' τ')
      (Φ : FourierPair M τ M' τ' hτ.1 hτ'.1) (V : ℝ≥0) (_ : 0 < V) (D : LengthPVM M τ n V)
      (mult : (ℝ → ℂ) → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (CHM K : ℝ≥0)
      (A : M'.toStarSubalgebra) (k : ℕ) (κ : Fin k → ℝ) (ρ : Fin k → ℝ≥0)
      (ϑ ψ : Fin k → domain τ') (S : Fin k → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsBandSystem Φ mult θ a A κ ϑ ψ → HasMikhlinCalculus M τ 2 N CHM mult →
      IsSmoothAtScales Φ D s K A ρ ψ →
      (∀ i, Φ.IsMultiplier ⟨(ψ i : M'.toStarSubalgebra) * A,
        hτ'.1.mul_mem_domain_right A (ψ i).2⟩ (S i)) →
      ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ →
        traceGauge τ 2 (∑ i, S i x) ≤
          ((C * CHM ^ 2 * K * V ^ (s / n : ℝ) : ℝ≥0) : ℝ≥0∞) * traceGauge τ 2 x := by
  intro n s hsn hns N θ α β a hα ha hθ hsupp
  have hn : 0 < n := (zero_le (a := s)).trans_lt hsn
  have hs : 0 < s := by
    by_contra h
    rw [nonpos_iff_eq_zero.1 (not_lt.1 h), mul_zero] at hns
    exact absurd hns not_lt_zero
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hr1 : 1 < n / s := by rwa [one_lt_div hs]
  obtain ⟨Ck, hCk⟩ := exists_kernel_lorentzGauge_le.{u, v} n s hsn hns
  obtain ⟨C₁, hC₁⟩ := capNorm_le_of_signSum_le.{u} 2 le_rfl
  obtain ⟨C₂, hC₂⟩ := traceGauge_sum_le_capNorm.{u} 2 le_rfl
  obtain ⟨C₃, hC₃⟩ := signSum_le_of_hasMikhlinCalculus.{u} N θ α β a hα ha hθ hsupp
  refine ⟨C₂ * C₃ * (3 * Ck) * C₁ * C₃, fun H _ _ _ H' _ _ _ M M' τ τ' hτ hτ' Φ V hV D mult CHM K A
    k κ ρ ϑ ψ S hband hHM hsmooth hS x hx => ?_⟩
  -- elementary facts on the `L²` gauge
  have hlimE : ∀ (p q : ℝ≥0∞) (c : ℝ≥0), (∀ δ : ℝ≥0, 0 < δ → p ≤ q + c * δ) → p ≤ q := by
    intro p q c h
    refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
    refine (h (e / (c + 1)) (by positivity)).trans ?_
    gcongr
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_div_assoc', div_le_iff₀ (by positivity),
      mul_comm]
    gcongr
    exact le_self_add
  have hsqrt : ∀ (p q : ℝ≥0∞) (c : ℝ≥0),
      p ^ (2 : ℝ)⁻¹ ≤ c * q ^ (2 : ℝ)⁻¹ ↔ p ≤ (c : ℝ≥0∞) ^ 2 * q := by
    intro p q c
    have h : (c : ℝ≥0∞) * q ^ (2 : ℝ)⁻¹ = ((c : ℝ≥0∞) ^ 2 * q) ^ (2 : ℝ)⁻¹ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      norm_num
    rw [h, ENNReal.rpow_le_rpow_iff (by norm_num)]
  have hL2 : ∀ y : M.toStarSubalgebra, traceGauge τ 2 y < ∞ ↔ τ (star y * y) < ∞ := fun y => by
    rw [traceGauge_lt_top_iff two_pos, powIntegrable_two, mem_sqIntegrable]
  have hdom : ∀ z : domain τ, τ (star (z : M.toStarSubalgebra) * z) < ∞ := fun z =>
    mem_sqIntegrable.1 (hτ.1.domain_subset_sqIntegrable z.2)
  have hdom' : ∀ z : domain τ', τ' (star (z : M'.toStarSubalgebra) * z) < ∞ := fun z =>
    mem_sqIntegrable.1 (hτ'.1.domain_subset_sqIntegrable z.2)
  have hF : ∀ z : domain τ, τ' (star (Φ.F z) * Φ.F z) = τ (star (z : M.toStarSubalgebra) * z) :=
    fun z => by
      have h := Φ.gauge_F z
      rw [traceGauge_two, traceGauge_two] at h
      exact (ENNReal.rpow_left_injective (by norm_num : (2 : ℝ)⁻¹ ≠ 0)) h
  have hFi : ∀ v : domain τ', τ (star (Φ.Finv v) * Φ.Finv v) =
      τ' (star (v : M'.toStarSubalgebra) * v) := fun v => by
    have h := Φ.gauge_Finv v
    rw [traceGauge_two, traceGauge_two] at h
    exact (ENNReal.rpow_left_injective (by norm_num : (2 : ℝ)⁻¹ ≠ 0)) h
  have hzero : ∀ y : M.toStarSubalgebra, τ (star y * y) = 0 → y = 0 := fun y hy =>
    star_mul_self_eq_zero.1 (hτ.2.1.eq_zero (star_mul_self_nonneg y) hy)
  -- approximation of `L² ∩ M` by `L¹ ∩ M`, from normality
  have hap : ∀ y : M.toStarSubalgebra, τ (star y * y) < ∞ → ∀ δ : ℝ≥0, 0 < δ →
      ∃ z : domain τ, τ (star (y - z) * (y - z)) ≤ δ ∧
        traceGauge τ 1 (z : M.toStarSubalgebra) ≤ traceGauge τ 1 y := by
    intro y hy δ hδ
    set h := star y * y with hh
    have hh0 : 0 ≤ h := star_mul_self_nonneg y
    have hhd : h ∈ domain τ := star_mul_self_mem_domain (mem_sqIntegrable.2 hy)
    have hinvc : ∀ e : ℝ≥0, 0 < e → Continuous fun u : ℝ≥0 => (u + e)⁻¹ := fun e he =>
      Continuous.inv₀ (by fun_prop) fun u => (by positivity : 0 < u + e).ne'
    let g : ℝ≥0 → M.toStarSubalgebra := fun e => cfc (fun u : ℝ≥0 => (u + e)⁻¹) h
    let q : ℝ≥0 → M.toStarSubalgebra := fun e => cfc (fun u : ℝ≥0 => e * (u + e)⁻¹) h
    let r : ℝ≥0 → M.toStarSubalgebra := fun e =>
      cfc (fun u : ℝ≥0 => e * (u + e)⁻¹ * u * (e * (u + e)⁻¹)) h
    let X : ℝ≥0 → M.toStarSubalgebra := fun e =>
      cfc (fun u : ℝ≥0 => u - e * (u + e)⁻¹ * u * (e * (u + e)⁻¹)) h
    have hq0 : ∀ e, 0 ≤ q e := fun e => cfc_predicate _ _
    have hqc : ∀ e : ℝ≥0, 0 < e → Continuous fun u : ℝ≥0 => e * (u + e)⁻¹ := fun e he =>
      continuous_const.mul (hinvc e he)
    have hrc : ∀ e : ℝ≥0, 0 < e → Continuous fun u : ℝ≥0 => e * (u + e)⁻¹ * u * (e * (u + e)⁻¹) :=
      fun e he => ((hqc e he).mul continuous_id').mul (hqc e he)
    have hq1 : ∀ e u : ℝ≥0, 0 < e → e * (u + e)⁻¹ ≤ 1 := fun e u he => by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact le_add_self
    have hsand : ∀ p : ℝ≥0 → ℝ≥0, Continuous p →
        cfc p h * h * cfc p h = cfc (fun u => p u * u * p u) h := fun p hp => by
      calc _ = cfc p h * cfc (fun u : ℝ≥0 => u) h * cfc p h := by rw [cfc_id' ℝ≥0 h]
        _ = _ := by
            rw [← cfc_mul p (fun u => u) h hp.continuousOn continuous_id'.continuousOn,
              ← cfc_mul (fun u => p u * u) p h (hp.mul continuous_id').continuousOn
                hp.continuousOn]
    have hone : ∀ e, 0 < e → h * g e + q e = 1 := fun e he => by
      have h1 : h * g e = cfc (fun u : ℝ≥0 => u * (u + e)⁻¹) h := by
        nth_rewrite 1 [← cfc_id' ℝ≥0 h]
        rw [← cfc_mul _ _ h continuous_id'.continuousOn (hinvc e he).continuousOn]
      rw [h1, ← cfc_add h (fun u : ℝ≥0 => u * (u + e)⁻¹) _
        (continuous_id'.mul (hinvc e he)).continuousOn
        (hqc e he).continuousOn, ← cfc_const_one ℝ≥0 h]
      congr 1
      funext u
      rw [← add_mul, mul_inv_cancel₀ (by positivity : 0 < u + e).ne']
    have hr : ∀ e, 0 < e → q e * h * q e = r e := fun e he => hsand _ (hqc e he)
    have hrle : ∀ e u : ℝ≥0, 0 < e → e * (u + e)⁻¹ * u * (e * (u + e)⁻¹) ≤ u := fun e u he =>
      calc _ ≤ 1 * u * 1 := by gcongr <;> exact hq1 e u he
        _ = u := by ring
    have hXr : ∀ e, 0 < e → X e + r e = h := fun e he => by
      refine (cfc_add h (fun u : ℝ≥0 => u - e * (u + e)⁻¹ * u * (e * (u + e)⁻¹)) _
        (continuous_id'.sub (hrc e he)).continuousOn (hrc e he).continuousOn).symm.trans ?_
      refine Eq.trans ?_ (cfc_id' ℝ≥0 h)
      congr 1
      funext u
      exact tsub_add_cancel_of_le (hrle e u he)
    have hrn : ∀ e, 0 < e → ‖r e‖₊ ≤ e := fun e he => by
      refine nnNorm_cfc_nnreal_le fun u _ => ?_
      calc e * (u + e)⁻¹ * u * (e * (u + e)⁻¹) = e * (u * (u + e)⁻¹) * (e * (u + e)⁻¹) := by ring
        _ ≤ e * 1 * 1 := by
            gcongr
            · rw [← div_eq_mul_inv, div_le_one (by positivity)]
              exact le_self_add
            · exact hq1 e u he
        _ = e := by ring
    -- normality along `e = 1 / (k + 1)`
    obtain ⟨σ, hσ⟩ := hτ.2.2.2
    let e : ℕ → ℝ≥0 := fun k => ((k : ℝ≥0) + 1)⁻¹
    have he0 : ∀ k, 0 < e k := fun k => by positivity
    have hlim : Tendsto (fun k => τ (X (e k))) atTop (𝓝 (τ h)) := by
      have hX0 : ∀ k, 0 ≤ X (e k) := fun k => cfc_predicate _ _
      have hmono : Monotone fun i : ULift.{u} ℕ =>
          (⟨X (e i.down), hX0 _⟩ : Nonneg M.toStarSubalgebra) := by
        intro i j hij
        change X (e i.down) ≤ X (e j.down)
        refine cfc_mono (fun u _ => ?_) (continuous_id'.sub (hrc _ (he0 _))).continuousOn
          (continuous_id'.sub (hrc _ (he0 _))).continuousOn
        have hle : e j.down * (u + e j.down)⁻¹ ≤ e i.down * (u + e i.down)⁻¹ := by
          have h1 : e j.down ≤ e i.down := by
            have : i.down ≤ j.down := hij
            change ((j.down : ℝ≥0) + 1)⁻¹ ≤ ((i.down : ℝ≥0) + 1)⁻¹
            gcongr
          rw [← div_eq_mul_inv, ← div_eq_mul_inv,
            div_le_div_iff₀ (add_pos_of_nonneg_of_pos zero_le (he0 _))
            (add_pos_of_nonneg_of_pos zero_le (he0 _)), mul_add, mul_add,
            mul_comm (e j.down) (e i.down)]
          gcongr
        exact tsub_le_tsub_left (by gcongr) u
      have hconv : Tendsto (fun k => X (e k)) atTop (𝓝 h) := by
        have h0 : Tendsto (fun k => r (e k)) atTop (𝓝 0) := by
          refine squeeze_zero_norm (a := fun k => (e k : ℝ)) (fun k => hrn _ (he0 k)) ?_
          have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          simpa [e] using this
        have h1 : (fun k => X (e k)) = fun k => h - r (e k) :=
          funext fun k => eq_sub_of_add_eq (hXr _ (he0 k))
        rw [h1]
        simpa using tendsto_const_nhds.sub h0
      have hdown : Tendsto (ULift.down : ULift.{u} ℕ → ℕ) atTop atTop :=
        tendsto_atTop_atTop.2 fun b => ⟨⟨b⟩, fun _ hb => hb⟩
      have hT := σ.tendsto (y := ⟨h, hh0⟩) hmono
        (((ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H).continuous.comp
          continuous_subtypeVal).continuousAt.tendsto.comp (hconv.comp hdown))
      have hup : Tendsto (ULift.up : ℕ → ULift.{u} ℕ) atTop atTop :=
        tendsto_atTop_atTop.2 fun b => ⟨b.down, fun _ hb => hb⟩
      have hT' := hT.comp hup
      rw [hσ h hh0]
      refine hT'.congr fun k => ?_
      exact (hσ _ _).symm
    have hrlim : Tendsto (fun k => τ (r (e k))) atTop (𝓝 0) := by
      have h1 : (fun k => τ (r (e k))) = fun k => τ h - τ (X (e k)) := funext fun k => by
        have hadd : τ (X (e k)) + τ (r (e k)) = τ h := by
          rw [← hτ.1.map_add_of_nonneg (cfc_predicate _ _) (cfc_predicate _ _), hXr _ (he0 k)]
        have hfin : τ (X (e k)) ≠ ∞ := ne_top_of_le_ne_top hy.ne (hadd ▸ le_self_add)
        exact ENNReal.eq_sub_of_add_eq hfin (by rw [add_comm]; exact hadd)
      rw [h1]
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl hy.ne)
    obtain ⟨k, hk⟩ := (hrlim.eventually_lt_const (ENNReal.coe_pos.2 hδ)).exists
    have hqs : star (q (e k)) = q (e k) := (hq0 _).isSelfAdjoint.star_eq
    refine ⟨⟨y * (h * g (e k)), hτ.1.mul_mem_domain_left y (hτ.1.mul_mem_domain_right _ hhd)⟩,
      ?_, ?_⟩
    · have h1 : y - y * (h * g (e k)) = y * q (e k) := by
        rw [eq_sub_of_add_eq' (hone _ (he0 k)), mul_sub, mul_one]
      change τ (star (y - y * (h * g (e k))) * (y - y * (h * g (e k)))) ≤ δ
      rw [h1, star_mul, hqs, mul_assoc, ← mul_assoc (star y), ← hh, ← mul_assoc, hr _ (he0 k)]
      exact hk.le
    · rw [traceGauge_one, traceGauge_one]
      refine hτ.1.mono (CFC.abs_nonneg _) ?_
      refine CFC.sqrt_le_sqrt _ _ ?_
      change star (y * (h * g (e k))) * (y * (h * g (e k))) ≤ h
      have h2 : h * g (e k) = cfc (fun u : ℝ≥0 => u * (u + e k)⁻¹) h := by
        nth_rewrite 1 [← cfc_id' ℝ≥0 h]
        rw [← cfc_mul _ _ h continuous_id'.continuousOn (hinvc _ (he0 k)).continuousOn]
      have hc : Continuous fun u : ℝ≥0 => u * (u + e k)⁻¹ := continuous_id'.mul (hinvc _ (he0 k))
      have h3 : star (h * g (e k)) = h * g (e k) := by
        rw [h2]
        exact (cfc_predicate (R := ℝ≥0) _ h : (0 : M.toStarSubalgebra) ≤ _).isSelfAdjoint.star_eq
      rw [star_mul, h3, mul_assoc, ← mul_assoc (star y), ← hh, ← mul_assoc, h2]
      calc cfc (fun u : ℝ≥0 => u * (u + e k)⁻¹) h * h * cfc (fun u : ℝ≥0 => u * (u + e k)⁻¹) h
          = cfc (fun u : ℝ≥0 => u * (u + e k)⁻¹ * u * (u * (u + e k)⁻¹)) h :=
            hsand _ hc
        _ ≤ cfc (fun u : ℝ≥0 => u) h := by
            refine cfc_mono (fun u _ => ?_) ((hc.mul continuous_id').mul hc).continuousOn
              continuous_id'.continuousOn
            have h4 : u * (u + e k)⁻¹ ≤ 1 := by
              rw [← div_eq_mul_inv, div_le_one (add_pos_of_nonneg_of_pos zero_le (he0 k))]
              exact le_self_add
            calc _ ≤ 1 * u * 1 := by gcongr
              _ = u := by ring
        _ = h := cfc_id' ℝ≥0 h
  -- `𝓕` and `𝓕⁻¹` are inverse to each other in `L²`
  have hiso : ∀ (z : domain τ) (v : domain τ'),
      τ' (star (Φ.F z - v) * (Φ.F z - v)) =
        τ (star ((z : M.toStarSubalgebra) - Φ.Finv v) * ((z : M.toStarSubalgebra) - Φ.Finv v)) := by
    intro z v
    have hz := hτ.1.domain_subset_sqIntegrable z.2
    have hv := hτ'.1.domain_subset_sqIntegrable v.2
    have hFz : Φ.F z ∈ sqIntegrable τ' := mem_sqIntegrable.2 (by rw [hF]; exact hdom z)
    have hFv : Φ.Finv v ∈ sqIntegrable τ := mem_sqIntegrable.2 (by rw [hFi]; exact hdom' v)
    have hneg : ∀ {w : M.toStarSubalgebra}, w ∈ sqIntegrable τ → -w ∈ sqIntegrable τ := fun hw => by
      simpa using hτ.1.smul_mem_sqIntegrable (-1) hw
    have hneg' : ∀ {w : M'.toStarSubalgebra}, w ∈ sqIntegrable τ' → -w ∈ sqIntegrable τ' :=
      fun hw => by simpa using hτ'.1.smul_mem_sqIntegrable (-1) hw
    have hd : (z : M.toStarSubalgebra) - Φ.Finv v ∈ sqIntegrable τ := by
      rw [sub_eq_add_neg]; exact hτ.1.add_mem_sqIntegrable hz (hneg hFv)
    have hd' : Φ.F z - v ∈ sqIntegrable τ' := by
      rw [sub_eq_add_neg]; exact hτ'.1.add_mem_sqIntegrable hFz (hneg' hv)
    have e1 : hτ.1.linearMap ⟨_, star_mul_self_mem_domain hd⟩ =
        hτ.1.linearMap ⟨_, star_mul_self_mem_domain hz⟩ -
          hτ.1.linearMap ⟨star (z : M.toStarSubalgebra) * Φ.Finv v,
            hτ.1.star_mul_mem_domain hFv hz⟩ -
          hτ.1.linearMap ⟨star (Φ.Finv v) * (z : M.toStarSubalgebra),
            hτ.1.star_mul_mem_domain hz hFv⟩ +
          hτ.1.linearMap ⟨_, star_mul_self_mem_domain hFv⟩ := by
      rw [← map_sub, ← map_sub, ← map_add]
      refine congrArg _ (Subtype.ext ?_)
      simp only [Submodule.coe_add, Submodule.coe_sub, star_sub]
      noncomm_ring
    have e2 : hτ'.1.linearMap ⟨_, star_mul_self_mem_domain hd'⟩ =
        hτ'.1.linearMap ⟨_, star_mul_self_mem_domain hFz⟩ -
          hτ'.1.linearMap ⟨star (Φ.F z) * (v : M'.toStarSubalgebra),
            hτ'.1.star_mul_mem_domain hv hFz⟩ -
          hτ'.1.linearMap ⟨star (v : M'.toStarSubalgebra) * Φ.F z,
            hτ'.1.star_mul_mem_domain hFz hv⟩ +
          hτ'.1.linearMap ⟨_, star_mul_self_mem_domain hv⟩ := by
      rw [← map_sub, ← map_sub, ← map_add]
      refine congrArg _ (Subtype.ext ?_)
      simp only [Submodule.coe_add, Submodule.coe_sub, star_sub]
      noncomm_ring
    have hl : ∀ {w : M.toStarSubalgebra} (hw : w ∈ sqIntegrable τ),
        hτ.1.linearMap ⟨star w * w, star_mul_self_mem_domain hw⟩ = (τ (star w * w)).toReal :=
      fun hw => hτ.1.linearMap_apply_of_mem_finitePart (star_mul_self_mem_finitePart_iff.2 hw)
    have hl' : ∀ {w : M'.toStarSubalgebra} (hw : w ∈ sqIntegrable τ'),
        hτ'.1.linearMap ⟨star w * w, star_mul_self_mem_domain hw⟩ = (τ' (star w * w)).toReal :=
      fun hw => hτ'.1.linearMap_apply_of_mem_finitePart (star_mul_self_mem_finitePart_iff.2 hw)
    have h3 : hτ'.1.linearMap ⟨star (v : M'.toStarSubalgebra) * Φ.F z,
        hτ'.1.star_mul_mem_domain hFz hv⟩ = hτ.1.linearMap
          ⟨star (Φ.Finv v) * (z : M.toStarSubalgebra), hτ.1.star_mul_mem_domain hz hFv⟩ :=
      Φ.adjoint z v
    have h4 : hτ'.1.linearMap ⟨star (Φ.F z) * (v : M'.toStarSubalgebra),
        hτ'.1.star_mul_mem_domain hv hFz⟩ = hτ.1.linearMap
          ⟨star (z : M.toStarSubalgebra) * Φ.Finv v, hτ.1.star_mul_mem_domain hFv hz⟩ := by
      have h := congrArg (starRingEnd ℂ) h3
      rw [← hτ.1.linearMap_star, ← hτ'.1.linearMap_star] at h
      simpa using h
    rw [hl hd, hl hz, hl hFv] at e1
    rw [hl' hd', hl' hFz, hl' hv, h3, h4, hF, ← hFi, ← e1] at e2
    exact (ENNReal.toReal_eq_toReal_iff' (mem_sqIntegrable.1 hd').ne (mem_sqIntegrable.1 hd).ne).1
      (Complex.ofReal_injective e2)
  -- multipliers: `L²` bound in trace form, and the action on `𝓕⁻¹ v`
  have hbdd : ∀ (B : domain τ') (R : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      Φ.IsMultiplier B R → ∃ c : ℝ≥0, ∀ y, τ (star y * y) < ∞ →
        τ (star (R y) * R y) ≤ c * τ (star y * y) := by
    rintro B R ⟨-, c, hc⟩
    refine ⟨c ^ 2, fun y hy => ?_⟩
    have h := hc y ((hL2 y).2 hy)
    rw [traceGauge_two, traceGauge_two, hsqrt] at h
    exact_mod_cast h
  have hsubfin : ∀ (y : M.toStarSubalgebra) (δ : ℝ≥0) (z : domain τ),
      τ (star (y - z) * (y - z)) ≤ δ → τ (star (y - z) * (y - z)) < ∞ :=
    fun _ _ _ h => h.trans_lt ENNReal.coe_lt_top
  have hact : ∀ (B : domain τ') (R : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      Φ.IsMultiplier B R → ∀ v : domain τ', R (Φ.Finv v) =
        Φ.Finv ⟨(B : M'.toStarSubalgebra) * v, hτ'.1.mul_mem_domain_right v B.2⟩ := by
    intro B R hR v
    obtain ⟨c, hc⟩ := hbdd B R hR
    refine sub_eq_zero.1 (hzero _ (nonpos_iff_eq_zero.1
      (hlimE _ _ (2 * (c + ‖star (B : M'.toStarSubalgebra) * B‖₊)) fun δ hδ => ?_)))
    obtain ⟨z, hz, -⟩ := hap (Φ.Finv v) (by rw [hFi]; exact hdom' v) δ hδ
    let w : domain τ' := ⟨(B : M'.toStarSubalgebra) * Φ.F z, hτ'.1.mul_mem_domain_right _ B.2⟩ -
      ⟨(B : M'.toStarSubalgebra) * v, hτ'.1.mul_mem_domain_right v B.2⟩
    have hw : (w : M'.toStarSubalgebra) = B * (Φ.F z - v) := by
      simp only [w, Submodule.coe_sub, mul_sub]
    have hsplit : R (Φ.Finv v) - Φ.Finv ⟨(B : M'.toStarSubalgebra) * v,
        hτ'.1.mul_mem_domain_right v B.2⟩ = R (Φ.Finv v - z) + Φ.Finv w := by
      rw [map_sub, map_sub, hR.1 z]
      abel
    have h1 : τ (star (Φ.Finv w) * Φ.Finv w) ≤ ‖star (B : M'.toStarSubalgebra) * B‖₊ * δ := by
      rw [hFi, hw]
      refine (hτ'.1.map_star_mul_mul_le _ _).trans ?_
      gcongr
      rw [hiso]
      refine le_trans (le_of_eq ?_) hz
      rw [← neg_sub (Φ.Finv v), star_neg, neg_mul_neg]
    rw [hsplit, zero_add]
    refine (hτ.1.map_star_add_mul_add_le _ _).trans ?_
    calc _ ≤ 2 * ((c : ℝ≥0∞) * δ + ‖star (B : M'.toStarSubalgebra) * B‖₊ * δ) := by
          gcongr
          exact (hc _ (hsubfin _ δ z hz)).trans (by gcongr)
      _ = _ := by push_cast; ring
  -- an `L²`-bounded map that vanishes on `L¹ ∩ M` vanishes on `L² ∩ M`
  have hvan : ∀ R : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra,
      (∃ c : ℝ≥0, ∀ y, τ (star y * y) < ∞ → τ (star (R y) * R y) ≤ c * τ (star y * y)) →
      (∀ z : domain τ, R z = 0) → ∀ y, τ (star y * y) < ∞ → R y = 0 := by
    rintro R ⟨c, hc⟩ hR y hy
    refine hzero _ (nonpos_iff_eq_zero.1 (hlimE _ _ c fun δ hδ => ?_))
    obtain ⟨z, hz, -⟩ := hap y hy δ hδ
    have h := hc _ (hsubfin y δ z hz)
    rw [map_sub, hR z, sub_zero] at h
    rw [zero_add]
    exact h.trans (by gcongr)
  -- the kernel of a piece is in `L¹`
  set L : ℝ≥0 := Ck * K * V ^ (s / n : ℝ) with hL
  have hkernel : ∀ i, traceGauge τ 1 (Φ.Finv ⟨(ψ i : M'.toStarSubalgebra) * A,
      hτ'.1.mul_mem_domain_right A (ψ i).2⟩) ≤ L := by
    intro i
    obtain ⟨hρ, B', hB', hB'K⟩ := hsmooth i
    obtain ⟨Kop, hKop, hKle⟩ := hCk H H' M M' τ τ' hτ hτ' Φ V D (ρ i) _ B' hB'
    set W := D.func (weightSymbol s (ρ i)) with hW
    have hρs : ρ i ^ (s : ℝ) ≠ 0 := (NNReal.rpow_pos hρ).ne'
    have hanti : Antitone (singVal τ W) := fun c d hcd =>
      iInf_mono fun e => iInf_mono fun _ => iInf_mono' fun h =>
        ⟨h.trans (ENNReal.ofReal_le_ofReal hcd), le_rfl⟩
    -- the weight on the complement of a ball
    have hpt : ∀ t : ℝ≥0, 0 < t → ((t ^ ((s : ℝ) / n) : ℝ≥0) : ℝ≥0∞) * singVal τ W t ≤
        ((ρ i ^ (s : ℝ))⁻¹ * V ^ (s / n : ℝ) : ℝ≥0) := by
      intro t ht
      set R : ℝ≥0 := (t / V) ^ (n : ℝ)⁻¹ with hR
      have hR0 : 0 < R := NNReal.rpow_pos (by positivity)
      have hRn : R ^ (n : ℝ) = t / V := by rw [hR, NNReal.rpow_inv_rpow hnR.ne']
      have hP : IsStarProjection (D.ball R) :=
        ⟨Subtype.ext (D.pvm.isStarProjection_proj _ _).isIdempotentElem,
          Subtype.ext (D.pvm.isStarProjection_proj _ _).isSelfAdjoint⟩
      have hsing : singVal τ W t ≤ (((ρ i * R) ^ (-(s : ℝ)) : ℝ≥0) : ℝ≥0∞) := by
        refine iInf_le_of_le (1 - D.ball R) (iInf₂_le_of_le hP.one_sub ?_ ?_)
        · rw [sub_sub_cancel]
          refine (D.trace_ball_le R hR0).trans (le_of_eq ?_)
          rw [← ENNReal.coe_rpow_of_nonneg _ hnR.le, hRn, ← ENNReal.coe_mul,
            ENNReal.ofReal_coe_nnreal, mul_div_cancel₀ _ hV.ne']
        · let far : BoundedBorelFunction ℝ≥0 :=
            BoundedBorelFunction.indicator (Set.Ioi R) measurableSet_Ioi (weightSymbol s (ρ i))
          let near : BoundedBorelFunction ℝ≥0 :=
            BoundedBorelFunction.indicator (Set.Iic R) measurableSet_Iic 1
          have h1 : weightSymbol s (ρ i) = weightSymbol s (ρ i) * near + far := by
            ext y
            rcases le_or_gt y R with h | h
            · simp [near, far, h, not_lt.2 h]
            · simp [near, far, h, not_le.2 h]
          have h2 : W * (1 - D.ball R) = D.func far := by
            have h3 : W = W * D.ball R + D.func far := by
              have h4 : D.func near = D.ball R :=
                Subtype.ext (D.pvm.integral_indicator measurableSet_Iic)
              rw [← h4]
              exact Subtype.ext ((congrArg D.pvm.integral h1).trans
                ((map_add D.pvm.integral _ _).trans (by rw [map_mul]; rfl)))
            rw [mul_sub, mul_one, sub_eq_iff_eq_add']
            exact h3
          rw [h2, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
          refine D.pvm.norm_integral_le (NNReal.coe_nonneg _) fun y => ?_
          by_cases h : R < y
          · have h5 : ‖weightSymbol s (ρ i) y‖ ≤ ((ρ i * R) ^ (-(s : ℝ)) : ℝ≥0) := by
              rw [weightSymbol, BoundedBorelFunction.ofRealFunction_apply, Complex.norm_real,
                Real.norm_of_nonneg (by positivity), NNReal.coe_rpow, NNReal.coe_mul]
              have : (ρ i : ℝ) * R ≤ ρ i * y := by gcongr
              exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
            simpa [far, Set.indicator_apply, h] using h5
          · simp [far, h]
            positivity
      refine (mul_le_mul_right hsing _).trans (le_of_eq ?_)
      rw [← ENNReal.coe_mul, ENNReal.coe_inj]
      have ht4 : t = V * R ^ (n : ℝ) := by rw [hRn, mul_div_cancel₀ _ hV.ne']
      have h2 : t ^ ((s : ℝ) / n) = V ^ ((s : ℝ) / n) * R ^ (s : ℝ) := by
        rw [ht4, NNReal.mul_rpow, ← NNReal.rpow_mul]
        congr 2
        field_simp
      have hRs : R ^ (s : ℝ) ≠ 0 := (NNReal.rpow_pos hR0).ne'
      rw [h2, NNReal.rpow_neg, NNReal.mul_rpow, mul_inv]
      field_simp
    have hgauge : lorentzGauge τ W ((n / s : ℝ≥0) : ℝ≥0∞) ∞ ≤
        ((ρ i ^ (s : ℝ))⁻¹ * V ^ (s / n : ℝ) : ℝ≥0) := by
      have hns0 : n / s ≠ 0 := (div_pos hn hs).ne'
      have hexp : (((n / s : ℝ≥0) : ℝ≥0∞)⁻¹).toReal = (s : ℝ) / n := by
        rw [← ENNReal.coe_inv hns0, ENNReal.coe_toReal]
        push_cast
        rw [inv_div]
      have hrearr : ∀ y : ℝ, 0 < y → (volume.restrict (Set.Ioi (0 : ℝ))).decreasingRearrangement
          (‖singVal τ W ·‖ₑ) y ≤ singVal τ W y := by
        intro y hy
        rw [Measure.decreasingRearrangement_le_iff, Measure.restrict_apply' measurableSet_Ioi]
        have hsub : {b | singVal τ W y < ‖singVal τ W b‖ₑ} ∩ Set.Ioi 0 ⊆ Set.Ioc 0 y :=
          fun b ⟨hb, hb0⟩ => ⟨hb0, le_of_not_gt fun h => by
            have h' : singVal τ W y < singVal τ W b := by simpa using hb
            exact h'.not_ge (hanti h.le)⟩
        exact (measure_mono hsub).trans_eq (by rw [Real.volume_Ioc, sub_zero])
      rw [lorentzGauge, eLorentzNorm_eq_eLpNorm hanti.measurable.aestronglyMeasurable
        (by exact_mod_cast hns0), hexp]
      refine (eLpNorm_exponent_top
        (Measure.measurable_rpow_mul_decreasingRearrangement _ _ _).aestronglyMeasurable).le.trans
        (essSup_le_of_ae_le _ ?_)
      rw [multHaar_def]
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : (0 : ℝ) < y := hy
      lift y to ℝ≥0 using hy0.le
      have h := hpt y (by exact_mod_cast hy0)
      have hc : ENNReal.ofReal ((y : ℝ) ^ ((s : ℝ) / n)) =
          ((y ^ ((s : ℝ) / n) : ℝ≥0) : ℝ≥0∞) := by
        rw [← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal]
      simp only [eNorm_eq_self]
      refine le_trans ?_ h
      rw [hc]
      exact mul_le_mul_right (by simpa using hrearr y hy0) _
    rw [hKop]
    refine (traceGauge_one_mul_le_lorentzGauge hτ (n / s) hr1 W Kop).trans ?_
    calc _ ≤ (((ρ i ^ (s : ℝ))⁻¹ * V ^ (s / n : ℝ) : ℝ≥0) : ℝ≥0∞) *
          (Ck * ((K * ρ i ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞)) := by
          gcongr
          exact hKle.trans (by gcongr)
      _ = _ := by
          rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_inj, hL]
          field_simp
  -- so the pieces are bounded on `L²`, uniformly
  have hSdom : ∀ i (z : domain τ), τ (star (S i z) * S i z) ≤
      2 * (L : ℝ≥0∞) ^ 2 * τ (star (z : M.toStarSubalgebra) * z) := by
    intro i z
    set U : domain τ' := ⟨(ψ i : M'.toStarSubalgebra) * A, hτ'.1.mul_mem_domain_right A (ψ i).2⟩
      with hU
    refine hlimE _ _ (2 * ‖Φ.F z * star (Φ.F z)‖₊) fun δ hδ => ?_
    obtain ⟨y, hy, hy1⟩ := hap (Φ.Finv U) (by rw [hFi]; exact hdom' U) δ hδ
    have hFy : ‖star (Φ.F y) * Φ.F y‖₊ ≤ L ^ 2 := by
      have h1 : ‖Φ.F y‖₊ ≤ L := by
        have := (Φ.enorm_F_le y).trans (hy1.trans (hkernel i))
        rwa [eNorm_eq_nnNorm, ENNReal.coe_le_coe] at this
      rw [CStarRing.nnNorm_star_mul_self, sq]
      gcongr
    rw [(hS i).1 z, hFi]
    change τ' (star ((U : M'.toStarSubalgebra) * Φ.F z) * ((U : M'.toStarSubalgebra) * Φ.F z)) ≤ _
    have h2 : (U : M'.toStarSubalgebra) * Φ.F z =
        Φ.F y * Φ.F z + (U - Φ.F y) * Φ.F z := by rw [sub_mul, add_sub_cancel]
    rw [h2]
    refine (hτ'.1.map_star_add_mul_add_le _ _).trans ?_
    have h3 : τ' (star ((U : M'.toStarSubalgebra) - Φ.F y) * (U - Φ.F y)) ≤ δ := by
      rw [← neg_sub, star_neg, neg_mul_neg, hiso, ← neg_sub, star_neg, neg_mul_neg]
      exact hy
    calc _ ≤ 2 * (((L ^ 2 : ℝ≥0) : ℝ≥0∞) * τ' (star (Φ.F z) * Φ.F z) +
          ‖Φ.F z * star (Φ.F z)‖₊ * δ) := by
          gcongr
          · exact (hτ'.1.map_star_mul_mul_le _ _).trans (by gcongr)
          · exact (hτ'.1.map_star_mul_mul_le_right _ _).trans (by gcongr)
      _ = _ := by rw [hF]; push_cast; ring
  have hSL2 : ∀ i (y : M.toStarSubalgebra), τ (star y * y) < ∞ →
      τ (star (S i y) * S i y) ≤ ((3 * L : ℝ≥0) : ℝ≥0∞) ^ 2 * τ (star y * y) := by
    intro i y hy
    obtain ⟨c, hc⟩ := hbdd _ _ (hS i)
    refine (hlimE _ (8 * (L : ℝ≥0∞) ^ 2 * τ (star y * y)) (2 * c + 8 * L ^ 2)
      fun δ hδ => ?_).trans ?_
    · obtain ⟨z, hz, -⟩ := hap y hy δ hδ
      have hz2 : τ (star (z : M.toStarSubalgebra) * z) ≤ 2 * (τ (star y * y) + δ) := by
        have h : (z : M.toStarSubalgebra) = y + -(y - z) := by abel
        rw [h]
        refine (hτ.1.map_star_add_mul_add_le _ _).trans ?_
        rw [star_neg, neg_mul_neg]
        gcongr
      have h : S i y = S i (y - z) + S i z := by rw [← map_add, sub_add_cancel]
      rw [h]
      refine (hτ.1.map_star_add_mul_add_le _ _).trans ?_
      calc _ ≤ 2 * ((c : ℝ≥0∞) * δ + 2 * (L : ℝ≥0∞) ^ 2 * (2 * (τ (star y * y) + δ))) := by
            gcongr
            · exact (hc _ (hsubfin y δ z hz)).trans (by gcongr)
            · exact (hSdom i z).trans (by gcongr)
        _ = _ := by push_cast; ring
    · gcongr
      push_cast
      rw [mul_pow]
      gcongr
      norm_num
  -- `Θ_i S_i = S_i = S_i Θ_i` on `L² ∩ M`
  set Θ : Fin k → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra :=
    fun i => mult fun l => θ (l / κ i) with hΘ
  have hcomp : ∀ (R R' : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      (∃ c : ℝ≥0, ∀ y, τ (star y * y) < ∞ → τ (star (R y) * R y) ≤ c * τ (star y * y)) →
      (∃ c : ℝ≥0, ∀ y, τ (star y * y) < ∞ → τ (star (R' y) * R' y) ≤ c * τ (star y * y)) →
      ∀ Q : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra,
      (∃ c : ℝ≥0, ∀ y, τ (star y * y) < ∞ → τ (star (Q y) * Q y) ≤ c * τ (star y * y)) →
      ∃ c : ℝ≥0, ∀ y, τ (star y * y) < ∞ →
        τ (star ((R ∘ₗ R' - Q) y) * (R ∘ₗ R' - Q) y) ≤ c * τ (star y * y) := by
    rintro R R' ⟨c, hc⟩ ⟨c', hc'⟩ Q ⟨d, hd⟩
    refine ⟨2 * (c * c' + d), fun y hy => ?_⟩
    have h : (R ∘ₗ R' - Q) y = R (R' y) + -(Q y) := by
      rw [LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_add_neg]
    rw [h]
    refine (hτ.1.map_star_add_mul_add_le _ _).trans ?_
    rw [star_neg, neg_mul_neg]
    have h1 := hc' y hy
    calc _ ≤ 2 * ((c : ℝ≥0∞) * (c' * τ (star y * y)) + d * τ (star y * y)) := by
          gcongr
          · exact (hc _ (h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hy))).trans (by gcongr)
          · exact hd y hy
      _ = _ := by push_cast; ring
  have hΘS : ∀ i y, τ (star y * y) < ∞ → Θ i (S i y) = S i y := by
    intro i y hy
    refine sub_eq_zero.1 (hvan (Θ i ∘ₗ S i - S i) (hcomp _ _ (hbdd _ _ (hband.symbol i))
      (hbdd _ _ (hS i)) _ (hbdd _ _ (hS i))) (fun z => ?_) y hy)
    rw [LinearMap.sub_apply, LinearMap.comp_apply, (hS i).1 z, hact _ _ (hband.symbol i),
      sub_eq_zero]
    refine congrArg Φ.Finv (Subtype.ext ?_)
    simp only [← mul_assoc, hband.reproducing i]
  have hSΘ : ∀ i y, τ (star y * y) < ∞ → S i (Θ i y) = S i y := by
    intro i y hy
    refine sub_eq_zero.1 (hvan (S i ∘ₗ Θ i - S i) (hcomp _ _ (hbdd _ _ (hS i))
      (hbdd _ _ (hband.symbol i)) _ (hbdd _ _ (hS i))) (fun z => ?_) y hy)
    rw [LinearMap.sub_apply, LinearMap.comp_apply, (hband.symbol i).1 z, hact _ _ (hS i),
      (hS i).1 z, sub_eq_zero]
    refine congrArg Φ.Finv (Subtype.ext ?_)
    have h1 : (ψ i : M'.toStarSubalgebra) * ϑ i = ψ i := by
      have h := congrArg star (hband.reproducing i)
      rwa [star_mul, (hband.isSelfAdjoint_enlarged i).star_eq,
        (hband.isSelfAdjoint_piece i).star_eq] at h
    change (ψ i : M'.toStarSubalgebra) * A * ((ϑ i : M'.toStarSubalgebra) * Φ.F z) =
      (ψ i : M'.toStarSubalgebra) * A * Φ.F z
    rw [← mul_assoc, mul_assoc (ψ i : M'.toStarSubalgebra) A, (hband.commute_enlarged i).eq,
      ← mul_assoc, h1]
  -- the square function at exponent `2`
  have hcol : ∀ w : Fin k → M.toStarSubalgebra,
      capNorm τ 2 w = (∑ i, τ (star (w i) * w i)) ^ (2 : ℝ)⁻¹ := by
    intro w
    have hsq : ∀ Y : M.toStarSubalgebra, 0 ≤ Y →
        traceGauge τ 2 (CFC.sqrt Y) = τ Y ^ (2 : ℝ)⁻¹ := fun Y hY => by
      rw [traceGauge_two, (CFC.sqrt_nonneg Y).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self Y hY]
    rw [capNorm, colNorm, rowNorm,
      hsq _ (Finset.sum_nonneg fun i _ => star_mul_self_nonneg (w i)),
      hsq _ (Finset.sum_nonneg fun i _ => mul_star_self_nonneg (w i)),
      hτ.1.map_sum_of_nonneg _ fun i _ => star_mul_self_nonneg (w i),
      hτ.1.map_sum_of_nonneg _ fun i _ => mul_star_self_nonneg (w i)]
    simp only [← hτ.1.map_star_mul_self, max_self]
  have hx' := (hL2 x).1 hx
  have hsign := hC₃ H M τ 2 CHM mult hHM k κ hband.pos hband.lacunary hband.map_signSum
  have hΘ2 : ∀ i, τ (star (Θ i x) * Θ i x) < ∞ := fun i => by
    obtain ⟨c, hc⟩ := hbdd _ _ (hband.symbol i)
    exact (hc x hx').trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hx')
  have hS2 : ∀ i, τ (star (S i x) * S i x) < ∞ := fun i =>
    (hSL2 i x hx').trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hx')
  have h1 := hC₂ H M τ hτ k Θ (C₃ * CHM) (fun i => S i x)
    (fun ε y hy => by simpa only [ENNReal.coe_mul] using hsign ε y hy)
    (fun i => (hL2 _).2 (hS2 i)) fun i => hΘS i x hx'
  have h2 : capNorm τ 2 (fun i => S i x) ≤ (3 * L : ℝ≥0) * capNorm τ 2 fun i => Θ i x := by
    rw [hcol, hcol, hsqrt, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [hSΘ i x hx'] using hSL2 i (Θ i x) (hΘ2 i)
  have h3 := hC₁ H M τ hτ k (fun i => Θ i x) _ (fun i => (hL2 _).2 (hΘ2 i)) fun ε => hsign ε x hx
  calc _ ≤ C₂ * ((C₃ * CHM : ℝ≥0) : ℝ≥0∞) * (((3 * L : ℝ≥0) : ℝ≥0∞) *
        (C₁ * (C₃ * CHM * traceGauge τ 2 x))) := by
        refine h1.trans ?_
        gcongr
        exact h2.trans (by gcongr)
    _ = _ := by
        rw [hL]
        push_cast
        ring

set_option maxHeartbeats 1000000 in
/-- **Truncated Main Theorem, `1 < p < 2`** (`C:ncsg`, `T:nc`(ii)), by duality: the calculus is
assumed at `p'` and the smoothness for `A*`. `S i` acts as `Ψ_i A` and `S' i` as `Ψ_i A*`. -/
theorem traceGauge_sum_pieces_le_of_lt_two :
    ∀ p n s : ℝ≥0, 1 < p → p < 2 → s < n → n < 2 * s →
      ∀ (N : ℕ) (θ : ℝ → ℂ) (α β a : ℝ), 0 < α → 1 < a → ContDiff ℝ N θ →
      tsupport θ ⊆ Set.Icc α β → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (H' : Type v) [NormedAddCommGroup H']
      [InnerProductSpace ℂ H'] [CompleteSpace H'] (M : VonNeumannAlgebra H)
      (M' : VonNeumannAlgebra H') (τ : M.toStarSubalgebra → ℝ≥0∞)
      (τ' : M'.toStarSubalgebra → ℝ≥0∞) (hτ : IsNSFTrace M τ) (hτ' : IsNSFTrace M' τ')
      (Φ : FourierPair M τ M' τ' hτ.1 hτ'.1) (V : ℝ≥0) (_ : 0 < V) (D : LengthPVM M τ n V)
      (mult : (ℝ → ℂ) → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
      (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (CHM CG CCS K : ℝ≥0)
      (A : M'.toStarSubalgebra) (k : ℕ) (κ : Fin k → ℝ) (ρ : Fin k → ℝ≥0)
      (ϑ ψ : Fin k → domain τ') (S S' : Fin k → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsBandSystem Φ mult θ a A κ ϑ ψ → HasMikhlinCalculus M τ p.conjExponent N CHM mult →
      IsJXSemigroup M τ T → Φ.DominatesBalls D T CG → Φ.CorrCauchySchwarz D CCS →
      IsSmoothAtScales Φ D s K (star A) ρ ψ →
      (∀ i, Φ.IsMultiplier ⟨(ψ i : M'.toStarSubalgebra) * A,
        hτ'.1.mul_mem_domain_right A (ψ i).2⟩ (S i)) →
      (∀ i, Φ.IsMultiplier ⟨(ψ i : M'.toStarSubalgebra) * star A,
        hτ'.1.mul_mem_domain_right (star A) (ψ i).2⟩ (S' i)) →
      ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ →
        traceGauge τ p (∑ i, S i x) ≤
          ((C * CHM ^ 2 * K * V ^ ((s / n : ℝ) - 1 / 2) * NNReal.sqrt (CCS * CG) : ℝ≥0) : ℝ≥0∞) *
            traceGauge τ p x := by
  intro p n s hp1 hp2 hsn hns N θ α β a hα ha hθ hsupp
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
  obtain ⟨C₀, hC₀⟩ := traceGauge_sum_pieces_le_of_two_lt.{u, v} q n s hq2 hsn hns N θ α β a hα ha hθ
    hsupp
  obtain ⟨C₁, hC₁⟩ := trace_sqrt_mul_sqrt_le.{u} (q / 2) hq21
  refine ⟨NNReal.sqrt (C₁ + 1) * C₀, fun H _ _ _ H' _ _ _ M M' τ τ' hτ hτ' Φ V hV D mult T CHM CG
    CCS K A k κ ρ ϑ ψ S S' hband hHM hJX hdom hcs hsm hS hS' x hx => ?_⟩
  -- the bands also commute with `A*`
  have hband' : IsBandSystem Φ mult θ a (star A) κ ϑ ψ :=
    { hband with
      commute_enlarged := fun i => by
        have h := (hband.commute_enlarged i).star_star
        rwa [(hband.isSelfAdjoint_enlarged i).star_eq] at h
      commute_piece := fun i => by
        have h := (hband.commute_piece i).star_star
        rwa [(hband.isSelfAdjoint_piece i).star_eq] at h }
  have hmain := hC₀ H H' M M' τ τ' hτ hτ' Φ V hV D mult T CHM CG CCS K (star A) k κ ρ ϑ ψ S' hband'
    hHM hJX hdom hcs hsm hS'
  -- square integrability and the pairing `⟨b, a⟩ = τ(b* a)`
  have hmem2 : ∀ {y : M.toStarSubalgebra}, traceGauge τ 2 y < ∞ ↔ y ∈ sqIntegrable τ :=
      fun {y} => by
    rw [traceGauge_lt_top_iff two_pos, powIntegrable_two]
  have hmem2' : ∀ {y : M'.toStarSubalgebra}, traceGauge τ' 2 y < ∞ ↔ y ∈ sqIntegrable τ' :=
    fun {y} => by rw [traceGauge_lt_top_iff two_pos, powIntegrable_two]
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
  -- additivity and conjugate symmetry of the pairing
  have hip_conj : ∀ b c : L, ip b c = starRingEnd ℂ (ip c b) := fun b c => by
    simp only [hipdef]
    rw [← hτ.1.linearMap_star]
    exact congrArg _ (Subtype.ext (by simp))
  have hip_sum_right : ∀ (b : L) (c : Fin k → L), ip b (∑ i, c i) = ∑ i, ip b (c i) := fun b c =>
    map_sum (AddMonoidHom.mk' (ip b) (hip_add_right b)) c Finset.univ
  have hip_sum_left : ∀ (b : L) (c : Fin k → L), ip (∑ i, c i) b = ∑ i, ip (c i) b := fun b c =>
    map_sum (AddMonoidHom.mk' (fun v => ip v b) (fun v w => hip_add_left v w b)) c Finset.univ
  -- an `L²`-continuous functional that vanishes on `L¹ ∩ M` vanishes on `L² ∩ M`
  have hvan : ∀ (P : L → ℂ) (c : ℝ≥0∞), c ≠ ∞ →
      (∀ v, ‖P v‖ₑ ≤ c * traceGauge τ 2 (v : M.toStarSubalgebra)) →
      (∀ v w, P (v + w) = P v + P w) → (∀ v : L, (v : M.toStarSubalgebra) ∈ domain τ → P v = 0) →
      ∀ v, P v = 0 := fun P c hc hP hadd h0 v => by
    have hv := hτ.1.coe_mem_sqIntegrable v
    have hle : ∀ j, ‖P v‖ₑ ≤ c * traceGauge τ 2 ((v : M.toStarSubalgebra) - G (e j) v) :=
        fun j => by
      have hd := hGdom (e j) (he0 j) v hv
      let w : L := ⟨G (e j) v, hmk (hτ.1.domain_subset_sqIntegrable hd)⟩
      have h1 : P v = P (v - w) := by
        have h2 := hadd (v - w) w
        rwa [sub_add_cancel, h0 w hd, add_zero] at h2
      rw [h1]; exact hP (v - w)
    have h1 := ENNReal.Tendsto.const_mul (a := c) (hGlim v hv) (Or.inr hc)
    rw [mul_zero] at h1
    exact eNorm_eq_zero.1 (le_antisymm (ge_of_tendsto' h1 hle) zero_le)
  -- `S i` and `S' i` on `L² ∩ M`, and `⟨y, S i x⟩ = ⟨S' i y, x⟩`
  have hS2 : ∀ i (v : L), S i v ∈ sqIntegrable τ := fun i v => by
    obtain ⟨c, hc⟩ := (hS i).2
    have hv := hmem2.2 (hτ.1.coe_mem_sqIntegrable v)
    exact hmem2.1 ((hc _ hv).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hv))
  have hS2' : ∀ i (v : L), S' i v ∈ sqIntegrable τ := fun i v => by
    obtain ⟨c, hc⟩ := (hS' i).2
    have hv := hmem2.2 (hτ.1.coe_mem_sqIntegrable v)
    exact hmem2.1 ((hc _ hv).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hv))
  let R : Fin k → L → L := fun i v => ⟨S i v, hmk (hS2 i v)⟩
  let R' : Fin k → L → L := fun i v => ⟨S' i v, hmk (hS2' i v)⟩
  have hR : ∀ i v w, R i (v + w) = R i v + R i w := fun i v w =>
    Subtype.ext (map_add (S i) (v : M.toStarSubalgebra) w)
  have hR' : ∀ i v w, R' i (v + w) = R' i v + R' i w := fun i v w =>
    Subtype.ext (map_add (S' i) (v : M.toStarSubalgebra) w)
  have hbase : ∀ i (v w : L), (v : M.toStarSubalgebra) ∈ domain τ →
      (w : M.toStarSubalgebra) ∈ domain τ → ip w (R i v) = ip (R' i w) v := fun i v w hv hw => by
    have h1 := (hS i).1 ⟨v, hv⟩
    have h2 := (hS' i).1 ⟨w, hw⟩
    have h3 := Φ.adjoint ⟨w, hw⟩ ⟨(ψ i : M'.toStarSubalgebra) * A * Φ.F ⟨v, hv⟩,
      hτ'.1.mul_mem_domain_right _ (hτ'.1.mul_mem_domain_right A (ψ i).2)⟩
    have h4 := Φ.adjoint ⟨v, hv⟩ ⟨(ψ i : M'.toStarSubalgebra) * star A * Φ.F ⟨w, hw⟩,
      hτ'.1.mul_mem_domain_right _ (hτ'.1.mul_mem_domain_right (star A) (ψ i).2)⟩
    have h5 : ip (R i v) w = hτ.1.linearMap ⟨star (S i v) * w,
        hτ.1.mul_mem_domain_left _ hw⟩ := rfl
    have h6 : ip (R' i w) v = hτ.1.linearMap ⟨star (S' i w) * v,
        hτ.1.mul_mem_domain_left _ hv⟩ := rfl
    rw [hip_conj, h5, h6]
    simp only [h1, h2]
    rw [← h3, ← h4, ← hτ'.1.linearMap_star]
    refine congrArg hτ'.1.linearMap (Subtype.ext ?_)
    simp only [star_mul, star_star, (hband.isSelfAdjoint_piece i).star_eq]
    rw [(hband.commute_piece i).eq]
    simp only [mul_assoc]
  have hdual : ∀ i (v w : L), ip w (R i v) = ip (R' i w) v := fun i => by
    obtain ⟨c, hc⟩ := (hS i).2
    obtain ⟨c', hc'⟩ := (hS' i).2
    have hfin : ∀ v : L, traceGauge τ 2 (v : M.toStarSubalgebra) < ∞ := fun v =>
      hmem2.2 (hτ.1.coe_mem_sqIntegrable v)
    have hbd : ∀ v w : L, ‖ip w (R i v) - ip (R' i w) v‖ₑ ≤ ((c : ℝ≥0∞) + c') *
        traceGauge τ 2 (w : M.toStarSubalgebra) * traceGauge τ 2 (v : M.toStarSubalgebra) :=
      fun v w => by
        refine (eNorm_sub_le).trans ?_
        calc _ ≤ traceGauge τ 2 (w : M.toStarSubalgebra) *
                (c * traceGauge τ 2 (v : M.toStarSubalgebra)) +
              c' * traceGauge τ 2 (w : M.toStarSubalgebra) *
                traceGauge τ 2 (v : M.toStarSubalgebra) :=
            add_le_add ((hCS w (R i v)).trans (mul_le_mul' le_rfl (hc _ (hfin v))))
              ((hCS (R' i w) v).trans (mul_le_mul' (hc' _ (hfin w)) le_rfl))
          _ = _ := by ring
    have hcc : (c : ℝ≥0∞) + c' ≠ ∞ := by finiteness
    -- first `w ∈ L¹ ∩ M`, then all `w`
    have h1 : ∀ w : L, (w : M.toStarSubalgebra) ∈ domain τ → ∀ v,
        ip w (R i v) - ip (R' i w) v = 0 := fun w hw =>
      hvan (fun v => ip w (R i v) - ip (R' i w) v) _
        (ENNReal.mul_ne_top hcc (hfin w).ne) (fun v => hbd v w)
        (fun v v' => by simp only [hR, hip_add_right]; ring)
        (fun v hv => sub_eq_zero.2 (hbase i v w hv hw))
    intro v w
    refine sub_eq_zero.1 (hvan (fun w => ip w (R i v) - ip (R' i w) v) _
        (ENNReal.mul_ne_top hcc (hfin v).ne) (fun w => (hbd v w).trans_eq (by ring))
        (fun w w' => by simp only [hR', hip_add_left]; ring) (fun w hw => h1 w hw v) w)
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
  -- the sums `z = Σ S i x` and the bound `|⟨y, z⟩| ≤ N ‖y‖_q`
  let x₀ : L := ⟨x, hmk (hmem2.1 hx)⟩
  let z : L := ∑ i, R i x₀
  have hz : (z : M.toStarSubalgebra) = ∑ i, S i x := by
    exact map_sum L.subtype _ _
  let c₀ : ℝ≥0 := C₀ * CHM ^ 2 * K * V ^ ((s / n : ℝ) - 1 / 2) * NNReal.sqrt (CCS * CG)
  let N₀ : ℝ≥0∞ := NNReal.sqrt (C₁ + 1) * traceGauge τ p x * c₀
  have hN : ∀ y : L, ‖ip y z‖ₑ ≤ N₀ * traceGauge τ q (y : M.toStarSubalgebra) := fun y => by
    have h1 : ip y z = ip (∑ i, R' i y) x₀ := by
      rw [hip_sum_right, hip_sum_left]
      exact Finset.sum_congr rfl fun i _ => hdual i x₀ y
    have h2 : ((∑ i, R' i y : L) : M.toStarSubalgebra) = ∑ i, S' i y := by
      exact map_sum L.subtype _ _
    rw [h1]
    refine (hHolder x₀ _).trans ?_
    rw [h2]
    refine (mul_le_mul' le_rfl (hmain y (hmem2.2 (hτ.1.coe_mem_sqIntegrable y)))).trans_eq ?_
    simp only [N₀, c₀, x₀, mul_assoc]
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
