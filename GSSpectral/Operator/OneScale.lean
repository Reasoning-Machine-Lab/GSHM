module

public import GSSpectral.Operator.LpBound
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
public import TauCeti.Algebra.Star.Polarization

/-!
# The one-scale estimate over concrete von Neumann algebras

`domain τ` is `L¹ ∩ M`, so all elements below are bounded.

Differences from the blueprint's hypotheses:
* `FourierPair`: `D:Fourier` with `𝓕`, `𝓕⁻¹` defined on `L¹ ∩ M` only, contractive `L¹ → L^∞`,
  isometric for `L²`, and adjoint to each other. `D:Fourier` as printed sends `L² ∩ M` to bounded
  elements, which fails on `ℝⁿ`.
* `LengthPVM`: the length `D` through its spectral projections; only bounded weights occur.
* The Bessel potential `J^s_ρ B` of a symbol piece `B` is a bounded trace-class element `B'` with
  `𝓕⁻¹ B = (1 + ρ² D²)^{-s/2} 𝓕⁻¹ B'`. The paper only asks for finite Lorentz norm.
-/

@[expose] public section

open scoped ENNReal NNReal
open TauCeti

namespace GSSpectral.Operator

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type v} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-! ## Definitions -/

/-- Fourier structure (`D:Fourier`, corrected) between `(M, τ)` and `(M', τ')`: maps on `L¹ ∩ M` and
`L¹ ∩ M'`, contractive `L¹ → L^∞`, isometric in `L²`, and adjoint to each other. Together these say
that they extend to mutually inverse unitaries of `L²`. -/
structure FourierPair (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞)
    (M' : VonNeumannAlgebra H') (τ' : M'.toStarSubalgebra → ℝ≥0∞)
    (hτ : IsTrace τ) (hτ' : IsTrace τ') where
  /-- `𝓕` on `L¹ ∩ M`. -/
  F : domain τ →ₗ[ℂ] M'.toStarSubalgebra
  /-- `𝓕⁻¹` on `L¹ ∩ M'`. -/
  Finv : domain τ' →ₗ[ℂ] M.toStarSubalgebra
  enorm_F_le : ∀ x, ‖F x‖ₑ ≤ traceGauge τ 1 (x : M.toStarSubalgebra)
  enorm_Finv_le : ∀ y, ‖Finv y‖ₑ ≤ traceGauge τ' 1 (y : M'.toStarSubalgebra)
  gauge_F : ∀ x, traceGauge τ' 2 (F x) = traceGauge τ 2 (x : M.toStarSubalgebra)
  gauge_Finv : ∀ y, traceGauge τ 2 (Finv y) = traceGauge τ' 2 (y : M'.toStarSubalgebra)
  /-- `⟨𝓕 x, y⟩ = ⟨x, 𝓕⁻¹ y⟩`. -/
  adjoint : ∀ (x : domain τ) (y : domain τ'), hτ'.linearMap ⟨star (y : M'.toStarSubalgebra) * F x,
      hτ'.mul_mem_domain_right (F x) (star_mem_domain y.2)⟩ =
    hτ.linearMap ⟨star (Finv y) * (x : M.toStarSubalgebra),
      hτ.mul_mem_domain_left (star (Finv y)) x.2⟩

/-- The length operator `D` of (A5), given by its spectral measure on `[0, ∞)`: the projections lie
in `M` and `τ(E_[0,R]) ≤ V Rⁿ`. -/
structure LengthPVM (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞) (n V : ℝ≥0) where
  /-- The spectral measure `B ↦ χ_B(D)`. -/
  pvm : ProjValMeasure ℝ≥0 H
  mem : ∀ B hB, pvm.proj B hB ∈ M.toStarSubalgebra
  trace_ball_le : ∀ R : ℝ≥0, 0 < R →
    τ ⟨pvm.proj (Set.Iic R) measurableSet_Iic, mem _ _⟩ ≤ V * (R : ℝ≥0∞) ^ (n : ℝ)

variable {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
  {M' : VonNeumannAlgebra H'} {τ' : M'.toStarSubalgebra → ℝ≥0∞} {n V : ℝ≥0}

/-- The ball `E_[0,R]`. -/
def LengthPVM.ball (D : LengthPVM M τ n V) (R : ℝ≥0) : M.toStarSubalgebra :=
  ⟨D.pvm.proj (Set.Iic R) measurableSet_Iic, D.mem _ _⟩

/-- Bounded functions of `D` lie in `M`. -/
theorem LengthPVM.integral_mem (D : LengthPVM M τ n V) (f : BoundedBorelFunction ℝ≥0) :
    D.pvm.integral f ∈ M.toStarSubalgebra := by
  have hcl : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := M.isClosed
  refine BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on f
    (hcl.preimage D.pvm.continuous_integral) fun g => ?_
  rw [D.pvm.integral_ofSimpleFunc]
  exact sum_mem fun c _ => SMulMemClass.smul_mem c (D.mem _ _)

/-- The bounded function `f(D)`, as an element of `M`. -/
noncomputable def LengthPVM.func (D : LengthPVM M τ n V) (f : BoundedBorelFunction ℝ≥0) :
    M.toStarSubalgebra :=
  ⟨D.pvm.integral f, D.integral_mem f⟩

/-- The symbol `x ↦ (1 + ρ x)^{-s}`. -/
noncomputable def weightSymbol (s ρ : ℝ≥0) : BoundedBorelFunction ℝ≥0 :=
  BoundedBorelFunction.ofRealFunction (fun x => (1 + (ρ * x : ℝ)) ^ (-(s : ℝ)))
    (by fun_prop) ⟨1, zero_le_one, fun x => by
      rw [abs_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
        (neg_nonpos.2 s.2)⟩

/-- The symbol `x ↦ (1 + ρ² x²)^{-s/2}`. -/
noncomputable def besselSymbol (s ρ : ℝ≥0) : BoundedBorelFunction ℝ≥0 :=
  BoundedBorelFunction.ofRealFunction (fun x => (1 + (ρ * x : ℝ) ^ 2) ^ (-(s / 2 : ℝ)))
    (by fun_prop) ⟨1, zero_le_one, fun x => by
      rw [abs_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
        (neg_nonpos.2 (by positivity))⟩

/-- Maximal operator at the origin for `q = 2` (`D:maxo`):
`sup_{r > 0} (r^{-n} ‖z E_[0,r]‖₂²)^{1/2}`. -/
noncomputable def maxOrigin (D : LengthPVM M τ n V) (z : M.toStarSubalgebra) : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0) (_ : 0 < r),
    (((r : ℝ≥0∞) ^ (n : ℝ))⁻¹ * traceGauge τ 2 (z * D.ball r) ^ 2) ^ (2 : ℝ)⁻¹

namespace FourierPair

variable {hτ : IsTrace τ} {hτ' : IsTrace τ'}

theorem F_mul_mem (Φ : FourierPair M τ M' τ' hτ hτ') (x y : domain τ) :
    Φ.F x * Φ.F y ∈ domain τ' := by
  have h : ∀ z : domain τ, Φ.F z ∈ sqIntegrable τ' := fun z => by
    rw [← powIntegrable_two, ← traceGauge_lt_top_iff two_pos, Φ.gauge_F,
      traceGauge_lt_top_iff two_pos, powIntegrable_two]
    exact hτ.domain_subset_sqIntegrable z.2
  simpa using hτ'.mul_star_mem_domain (h x) (hτ'.star_mem_sqIntegrable (h y))

theorem F_mul_star_mem (Φ : FourierPair M τ M' τ' hτ hτ') (x y : domain τ) :
    Φ.F x * star (Φ.F y) ∈ domain τ' := by
  have h : ∀ z : domain τ, Φ.F z ∈ sqIntegrable τ' := fun z => by
    rw [← powIntegrable_two, ← traceGauge_lt_top_iff two_pos, Φ.gauge_F,
      traceGauge_lt_top_iff two_pos, powIntegrable_two]
    exact hτ.domain_subset_sqIntegrable z.2
  exact hτ'.mul_star_mem_domain (h x) (h y)

/-- Correlation `G(z, y) = 𝓕⁻¹[𝓕 y (𝓕 z)*]` (`D:correl`), for `z, y ∈ L¹ ∩ M`. -/
noncomputable def corr (Φ : FourierPair M τ M' τ' hτ hτ') (z y : domain τ) : M.toStarSubalgebra :=
  Φ.Finv ⟨Φ.F y * star (Φ.F z), Φ.F_mul_star_mem y z⟩

/-- `E_[0,r]` has finite trace. -/
theorem _root_.GSSpectral.Operator.LengthPVM.ball_mem (hτ : IsTrace τ) (D : LengthPVM M τ n V)
    (r : ℝ≥0) : D.ball r ∈ domain τ := by
  have h1 : D.ball (r + 1) ∈ domain τ := by
    refine finitePart_subset_domain (mem_finitePart.2 ⟨?_,
      (D.trace_ball_le (r + 1) (by positivity)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.rpow_lt_top_of_nonneg n.2 ENNReal.coe_ne_top))⟩)
    have h : D.ball (r + 1) = star (D.ball (r + 1)) * D.ball (r + 1) := by
      refine Subtype.ext ?_
      change D.pvm.proj _ _ = star (D.pvm.proj _ _) * D.pvm.proj _ _
      rw [(D.pvm.isSelfAdjoint_proj _ _).star_eq, D.pvm.proj_inter]
      exact D.pvm.proj_congr (Set.inter_self _).symm _ _
    rw [h]
    exact star_mul_self_nonneg _
  have h2 : D.ball r = D.ball r * D.ball (r + 1) := by
    refine Subtype.ext ?_
    change D.pvm.proj _ _ = D.pvm.proj _ _ * D.pvm.proj _ _
    rw [D.pvm.proj_inter]
    exact D.pvm.proj_congr
      (Set.inter_eq_left.2 (Set.Iic_subset_Iic.2 (le_add_of_nonneg_right zero_le_one))).symm _ _
  rw [h2]
  exact hτ.mul_mem_domain_left _ h1

/-- Ball average `Π_r b = r^{-n} 𝓕⁻¹[𝓕 E_[0,r] · 𝓕 b]` (`D:ball`), for `b ∈ L¹ ∩ M`. -/
noncomputable def ballAvg (Φ : FourierPair M τ M' τ' hτ hτ') (D : LengthPVM M τ n V) (r : ℝ≥0)
    (b : domain τ) : M.toStarSubalgebra :=
  ((r : ℝ) ^ (-(n : ℝ))) •
    Φ.Finv ⟨Φ.F ⟨D.ball r, D.ball_mem hτ r⟩ * Φ.F b, Φ.F_mul_mem _ _⟩

/-- `S` is the multiplier with symbol `B ∈ L¹ ∩ M'`: `𝓕[S z] = B 𝓕[z]` for `z ∈ L¹ ∩ M`, and `S` is
bounded on `L² ∩ M`, which determines it there. -/
def IsMultiplier (Φ : FourierPair M τ M' τ' hτ hτ') (B : domain τ')
    (S : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) : Prop :=
  (∀ z : domain τ, S z = Φ.Finv ⟨(B : M'.toStarSubalgebra) * Φ.F z,
      hτ'.mul_mem_domain_right (Φ.F z) B.2⟩) ∧
    ∃ C : ℝ≥0, ∀ z, traceGauge τ 2 z < ∞ → traceGauge τ 2 (S z) ≤ C * traceGauge τ 2 z

/-- `B'` is the Bessel potential `J^s_ρ B`: `𝓕⁻¹ B = (1 + ρ² D²)^{-s/2} 𝓕⁻¹ B'`. -/
def IsBessel (Φ : FourierPair M τ M' τ' hτ hτ') (D : LengthPVM M τ n V) (s ρ : ℝ≥0)
    (B B' : domain τ') : Prop :=
  Φ.Finv B = D.func (besselSymbol s ρ) * Φ.Finv B'

/-- Hypothesis (c), `H:SG`(ii): the semigroup dominates the ball averages. -/
def DominatesBalls (Φ : FourierPair M τ M' τ' hτ hτ') (D : LengthPVM M τ n V)
    (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (CG : ℝ≥0) : Prop :=
  ∃ φ : ℝ≥0 → ℝ≥0, ∀ r, 0 < r → ∀ b : domain τ, 0 ≤ (b : M.toStarSubalgebra) →
    0 ≤ Φ.ballAvg D r b ∧ Φ.ballAvg D r b ≤ (CG : ℝ) • T (φ r) b

/-- Hypothesis (d), `H:CS`: Cauchy–Schwarz for correlations, column and row forms, for
`z, ξ ∈ L¹ ∩ M` and self-adjoint `η ∈ L² ∩ M`. Open in general (Problem `P:CS`). -/
def CorrCauchySchwarz (Φ : FourierPair M τ M' τ' hτ hτ') (D : LengthPVM M τ n V) (CCS : ℝ≥0) :
    Prop :=
  ∀ (z ξ : domain τ) (η : M.toStarSubalgebra) (_ : IsSelfAdjoint η) (hη : η ^ 2 ∈ domain τ)
    (r : ℝ≥0), 0 < r →
    ((r : ℝ≥0∞) ^ (n : ℝ))⁻¹ * traceGauge τ 2 (star (Φ.corr z ⟨(ξ : M.toStarSubalgebra) * η,
        hτ.mul_mem_domain_right η ξ.2⟩) * D.ball r) ^ 2 ≤
      CCS * traceGauge τ 2 (ξ : M.toStarSubalgebra) ^ 2 *
        τ (CFC.sqrt (star (z : M.toStarSubalgebra) * z) * Φ.ballAvg D r ⟨η ^ 2, hη⟩ *
          CFC.sqrt (star (z : M.toStarSubalgebra) * z)) ∧
    ((r : ℝ≥0∞) ^ (n : ℝ))⁻¹ * traceGauge τ 2 (star (Φ.corr z ⟨η * (ξ : M.toStarSubalgebra),
        hτ.mul_mem_domain_left η ξ.2⟩) * D.ball r) ^ 2 ≤
      CCS * traceGauge τ 2 (ξ : M.toStarSubalgebra) ^ 2 *
        τ (CFC.sqrt ((z : M.toStarSubalgebra) * star (z : M.toStarSubalgebra)) *
          Φ.ballAvg D r ⟨η ^ 2, hη⟩ *
          CFC.sqrt ((z : M.toStarSubalgebra) * star (z : M.toStarSubalgebra)))

end FourierPair

/-! ## Results -/

/-- **Pairing formula** (`L:scale`(b)): `⟨S z, y⟩ = τ(G(z, y)* 𝓕⁻¹ B)` for `z, y ∈ L¹ ∩ M`. -/
theorem linearMap_star_mul_eq_corr {hτ : IsTrace τ} {hτ' : IsTrace τ'}
    (Φ : FourierPair M τ M' τ' hτ hτ') (B : domain τ')
    (S : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (hS : Φ.IsMultiplier B S) (z y : domain τ) :
    ∃ h : star (Φ.corr z y) * Φ.Finv B ∈ domain τ,
      hτ.linearMap ⟨star (y : M.toStarSubalgebra) * S z,
          hτ.mul_mem_domain_right (S z) (star_mem_domain y.2)⟩ =
        hτ.linearMap ⟨star (Φ.corr z y) * Φ.Finv B, h⟩ := by
  have hsq : ∀ u : domain τ', Φ.Finv u ∈ sqIntegrable τ := fun u => by
    rw [← powIntegrable_two, ← traceGauge_lt_top_iff two_pos, Φ.gauge_Finv,
      traceGauge_lt_top_iff two_pos, powIntegrable_two]
    exact hτ'.domain_subset_sqIntegrable u.2
  have hsq' : ∀ u : domain τ', (u : M'.toStarSubalgebra) ∈ sqIntegrable τ' := fun u =>
    hτ'.domain_subset_sqIntegrable u.2
  -- the second Parseval identity, by polarization
  have hdiag : ∀ u : domain τ',
      hτ.linearMap ⟨star (Φ.Finv u) * Φ.Finv u, hτ.star_mul_mem_domain (hsq u) (hsq u)⟩ =
        hτ'.linearMap ⟨star (u : M'.toStarSubalgebra) * u,
          hτ'.star_mul_mem_domain (hsq' u) (hsq' u)⟩ := fun u => by
    have h := Φ.gauge_Finv u
    rw [traceGauge_two, traceGauge_two] at h
    rw [hτ.linearMap_apply_of_mem_finitePart (star_mul_self_mem_finitePart_iff.2 (hsq u)),
      hτ'.linearMap_apply_of_mem_finitePart (star_mul_self_mem_finitePart_iff.2 (hsq' u)),
      (ENNReal.rpow_left_injective (by norm_num : (2 : ℝ)⁻¹ ≠ 0)) h]
  have hpol : ∀ u w : domain τ',
      hτ.linearMap ⟨star (Φ.Finv w) * Φ.Finv u, hτ.star_mul_mem_domain (hsq u) (hsq w)⟩ =
        hτ'.linearMap ⟨star (w : M'.toStarSubalgebra) * u,
          hτ'.star_mul_mem_domain (hsq' u) (hsq' w)⟩ := fun u w => by
    let m : domain τ' → domain τ := fun v =>
      ⟨star (Φ.Finv v) * Φ.Finv v, hτ.star_mul_mem_domain (hsq v) (hsq v)⟩
    let m' : domain τ' → domain τ' := fun v =>
      ⟨star (v : M'.toStarSubalgebra) * v, hτ'.star_mul_mem_domain (hsq' v) (hsq' v)⟩
    have p₁ : (4 : ℂ) • (⟨star (Φ.Finv w) * Φ.Finv u,
        hτ.star_mul_mem_domain (hsq u) (hsq w)⟩ : domain τ) =
        m (u + w) + Complex.I • m (u + Complex.I • w) - m (u - w) -
          Complex.I • m (u - Complex.I • w) :=
      Subtype.ext (by simpa [m] using star_mul_polarization (Φ.Finv w) (Φ.Finv u))
    have p₂ : (4 : ℂ) • (⟨star (w : M'.toStarSubalgebra) * u,
        hτ'.star_mul_mem_domain (hsq' u) (hsq' w)⟩ : domain τ') =
        m' (u + w) + Complex.I • m' (u + Complex.I • w) - m' (u - w) -
          Complex.I • m' (u - Complex.I • w) :=
      Subtype.ext (by simpa [m'] using
        star_mul_polarization (w : M'.toStarSubalgebra) (u : M'.toStarSubalgebra))
    have hm : ∀ v, hτ.linearMap (m v) = hτ'.linearMap (m' v) := hdiag
    have e₁ := congrArg hτ.linearMap p₁
    have e₂ := congrArg hτ'.linearMap p₂
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at e₁ e₂
    rw [hm, hm, hm, hm, ← e₂] at e₁
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) e₁
  refine ⟨hτ.star_mul_mem_domain (hsq B) (hsq _), ?_⟩
  refine Eq.trans ?_ (hpol B _).symm
  -- `⟨S z, y⟩ = ⟨B 𝓕 z, 𝓕 y⟩`
  set U : domain τ' := ⟨(B : M'.toStarSubalgebra) * Φ.F z, hτ'.mul_mem_domain_right (Φ.F z) B.2⟩
    with hU
  have h1 := congrArg (starRingEnd ℂ) (Φ.adjoint y U)
  rw [← hτ.linearMap_star, ← hτ'.linearMap_star] at h1
  have h2 := hτ'.linearMap_mul_comm (hτ'.mul_mem_domain_left (star (Φ.F y)) B.2) (Φ.F z)
  calc _ = _ := congrArg hτ.linearMap (Subtype.ext (by simp [hS.1 z, hU]))
    _ = _ := h1.symm
    _ = _ := congrArg hτ'.linearMap (Subtype.ext (by simp [hU, mul_assoc]))
    _ = _ := h2
    _ = _ := congrArg hτ'.linearMap (Subtype.ext (by simp [mul_assoc]))

end GSSpectral.Operator
