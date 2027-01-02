import GSSpectral.Operator.HeatBands
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Commutative
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Cutoff
import TauCeti.Analysis.VonNeumannAlgebra.BorelCalculus

/-!
# The sign bound for heat bands, semifinite trace

Approximation by finite algebras, as in `Scratch/NoDilationAssumption.tex`. For a projection `e`
of finite trace, the finite algebra is `N = eMe + ℂ(1 - e)`, inside `M` and on the same space `H`.

* `exists_corner`: the finite model (Lemma 1 of the note);
* `expSemigroup`: the semigroup `e^{-rt(1 - R)}`;
* `poisson_signSum_le`: the limits `w → ∞` and `e ↑ 1`;
* `heatBand_signSum_le_of_two_lt`: the limit `s → 0` and the sign bound.
-/

open scoped ENNReal NNReal ComplexOrder CStarAlgebra InnerProductSpace Pointwise
open TauCeti Filter Topology

namespace GSSpectral.Operator

universe u

/-! ## 1. The corner algebra -/

section Part1

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `eMe + ℂ(1 - e)`: the commutant of `M'` and of the operators `(1 - e) y (1 - e)`. -/
noncomputable def cornerAlgebra (M : VonNeumannAlgebra H) (e : H →L[ℂ] H) (he : IsStarProjection e) :
    VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (Set.centralizer (M : Set (H →L[ℂ] H)) ∪ {y | (1 - e) * y * (1 - e) = y})
  centralizer_centralizer' := by
    have hstar : ∀ y ∈ Set.centralizer (M : Set (H →L[ℂ] H)) ∪ {y | (1 - e) * y * (1 - e) = y},
        star y ∈ Set.centralizer (M : Set (H →L[ℂ] H)) ∪ {y | (1 - e) * y * (1 - e) = y} := by
      rintro y (hy | hy)
      · left
        intro m hm
        have := hy (star m) (star_mem (S := VonNeumannAlgebra H) hm)
        simpa using (congrArg star this).symm
      · right
        have h1 : star (1 - e) = 1 - e := he.one_sub.isSelfAdjoint
        have := congrArg star (show (1 - e) * y * (1 - e) = y from hy)
        simpa [h1, mul_assoc] using this
    have hS : (Set.centralizer (M : Set (H →L[ℂ] H)) ∪ {y | (1 - e) * y * (1 - e) = y}) ∪
        star (Set.centralizer (M : Set (H →L[ℂ] H)) ∪ {y | (1 - e) * y * (1 - e) = y}) =
        Set.centralizer (M : Set (H →L[ℂ] H)) ∪ {y | (1 - e) * y * (1 - e) = y} :=
      Set.union_eq_self_of_subset_right fun y hy => by simpa using hstar _ (Set.mem_star.1 hy)
    change Set.centralizer (Set.centralizer
      ((StarSubalgebra.centralizer ℂ _ : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H))) =
      ((StarSubalgebra.centralizer ℂ _ : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H))
    rw [StarSubalgebra.coe_centralizer, hS, Set.centralizer_centralizer_centralizer]

/-- Elements of the corner algebra: `x ∈ M` with `x = exe + ⟨ξ, xξ⟩ (1 - e)`, where `ξ` is a unit
vector with `eξ = 0`. -/
theorem mem_cornerAlgebra {M : VonNeumannAlgebra H} {e : H →L[ℂ] H} (he : IsStarProjection e)
    {ξ : H} (hξ : ‖ξ‖ = 1) (heξ : e ξ = 0) {x : H →L[ℂ] H} :
    x ∈ cornerAlgebra M e he ↔ x ∈ M ∧ x = e * x * e + (⟪ξ, x ξ⟫_ℂ) • (1 - e) := by
  have h1 : star (1 - e) = 1 - e := he.one_sub.isSelfAdjoint
  have hee : e * e = e := he.isIdempotentElem
  have hq : (1 - e) * (1 - e) = 1 - e := he.one_sub.isIdempotentElem
  have hmem : x ∈ cornerAlgebra M e he ↔
      ∀ g ∈ Set.centralizer (M : Set (H →L[ℂ] H)) ∪ {y | (1 - e) * y * (1 - e) = y},
        g * x = x * g ∧ star g * x = x * star g :=
    StarSubalgebra.mem_centralizer_iff ℂ
  rw [hmem]
  constructor
  · intro h
    have hxM : x ∈ M := by
      have : x ∈ Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) :=
        fun g hg => (h g (Or.inl hg)).1
      rwa [VonNeumannAlgebra.centralizer_centralizer] at this
    refine ⟨hxM, ?_⟩
    have hc : (1 - e) * x = x * (1 - e) := (h (1 - e) (Or.inr (by
      change (1 - e) * (1 - e) * (1 - e) = 1 - e
      rw [hq, hq]))).1
    have hexe : e * x = x * e := by
      have := hc
      rw [sub_mul, mul_sub, one_mul, mul_one] at this
      exact sub_right_injective this
    -- `x` acts as a scalar on the range of `1 - e`
    have hscal : ∀ v : H, x ((1 - e) v) = ⟪ξ, x ξ⟫_ℂ • (1 - e) v := by
      intro v
      have hqξ : (1 - e) ξ = ξ := by simp [heξ]
      have hr := (h (InnerProductSpace.rankOne ℂ ((1 - e) v) ξ) (Or.inr (by
        change (1 - e) * _ * (1 - e) = _
        ext z
        have h2 : ⟪ξ, (1 - e) z⟫_ℂ = ⟪ξ, z⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, h1,
            hqξ]
        have h3 : (1 - e) ((1 - e) v) = (1 - e) v :=
          congrArg (fun f : H →L[ℂ] H => f v) hq
        change (1 - e) (InnerProductSpace.rankOne ℂ ((1 - e) v) ξ ((1 - e) z)) = _
        rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, map_smul, h2, h3]))).1
      have : InnerProductSpace.rankOne ℂ ((1 - e) v) ξ (x ξ) =
          x (InnerProductSpace.rankOne ℂ ((1 - e) v) ξ ξ) :=
        congrArg (fun f : H →L[ℂ] H => f ξ) hr
      simp only [InnerProductSpace.rankOne_apply, map_smul,
        inner_self_eq_norm_sq_to_K, hξ] at this
      simpa using this.symm
    have hx1 : x * (1 - e) = ⟪ξ, x ξ⟫_ℂ • (1 - e) := by
      ext v
      simpa using hscal v
    calc x = x * e + x * (1 - e) := by rw [mul_sub, mul_one]; abel
      _ = _ := by rw [hx1, hexe, mul_assoc, hee]
  · rintro ⟨hxM, hx⟩
    have hpos : ∀ g ∈ Set.centralizer (M : Set (H →L[ℂ] H)) ∪ {y | (1 - e) * y * (1 - e) = y},
        g * x = x * g := by
      rintro g (hg | hg)
      · exact (hg x hxM).symm
      · have hg' : (1 - e) * g * (1 - e) = g := hg
        have heg : e * g = 0 := by
          have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
          rw [← hg', ← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]
        have hge : g * e = 0 := by
          have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
          rw [← hg', mul_assoc, h0, mul_zero]
        rw [hx]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one,
          one_mul, hge, heg, mul_assoc, mul_zero, sub_zero]
        simp only [← mul_assoc, hge, zero_mul]
    intro g hg
    refine ⟨hpos g hg, hpos _ ?_⟩
    rcases hg with hg | hg
    · left
      intro m hm
      have := hg (star m) (star_mem (S := VonNeumannAlgebra H) hm)
      simpa using (congrArg star this).symm
    · right
      have := congrArg star (show (1 - e) * g * (1 - e) = g from hg)
      simpa [h1, mul_assoc] using this

end Part1

/-! ## 2. Exponentials of completely positive maps -/

section Part2

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The one-parameter semigroup `c ↦ e^{c(a - 1)}` in a complex Banach algebra. -/
theorem exp_smul_sub_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a : A) :
    ∃ E : ℝ → A, (∀ c : ℝ, E c = NormedSpace.exp ((c : ℂ) • (a - 1))) ∧ E 0 = 1 ∧
      (∀ c d, E (c + d) = E c * E d) ∧ Continuous E ∧ ∀ c : ℝ, HasSum (fun m : ℕ => ((Real.exp (-c) * c ^ m / m.factorial : ℝ) : ℂ) • a ^ m)
        (E c) := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ _
  refine ⟨fun c => NormedSpace.exp ((c : ℂ) • (a - 1)), fun c => rfl, by simp, fun c d => ?_,
    NormedSpace.exp_continuous.comp (by fun_prop), fun c => ?_⟩
  · simp only [Complex.ofReal_add, add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left (c : ℂ)).smul_right (d : ℂ))
  · have h2 : (c : ℂ) • (a - 1) = algebraMap ℂ _ (-c : ℂ) + (c : ℂ) • a := by
      rw [Algebra.algebraMap_eq_smul_one, smul_sub, neg_smul]; abel
    have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((c : ℂ) • a)).const_smul
      (Complex.exp (-c))
    beta_reduce
    rw [h2, NormedSpace.exp_add_of_commute (Algebra.commutes _ _),
      ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, ← Algebra.smul_def]
    convert h3 using 2 with m
    rw [smul_pow, smul_smul, smul_smul]
    congr 1
    push_cast
    ring

/-- The exponentials `e^{-c(1 - R)}` of a unital completely positive map `R`. -/
theorem exists_cpExp {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (R : B →CP B) (hR1 : R 1 = 1) :
    ∃ E : ℝ≥0 → (B →CP B), (∀ x, E 0 x = x) ∧ (∀ c d x, E (c + d) x = E c (E d x)) ∧
      (∀ c, E c 1 = 1) ∧ (∀ x, Continuous fun c => E c x) ∧
      ∀ (c : ℝ≥0) x, HasSum (fun m : ℕ => (Real.exp (-c) * (c : ℝ) ^ m / m.factorial) •
        (⇑R)^[m] x) (E c x) := by
  have hcont : Continuous R := (R.isNPositive 1).continuous one_pos
  let Rc : B →L[ℂ] B := ⟨R.toLinearMap, hcont⟩
  have hRc : ∀ m x, (Rc ^ m) x = (⇑R)^[m] x := fun m x => by
    rw [FunLike.coe_pow_eq_iterate]; rfl
  obtain ⟨E, -, hE0, hEadd, hEcont, hEsum'⟩ := exp_smul_sub_one Rc
  have hEsum : ∀ (c : ℝ) x, HasSum (fun m : ℕ => (Real.exp (-c) * c ^ m / m.factorial) •
      (⇑R)^[m] x) (E c x) := by
    intro c x
    have h4 := (hEsum' c).mapL (ContinuousLinearMap.apply ℂ B x)
    convert h4 using 1
    · funext m
      rw [← hRc, ← Complex.coe_smul]
      rfl
    · rfl
  have hE1 : ∀ c, E c 1 = 1 := by
    intro c
    have hR1' : ∀ m, (⇑R)^[m] 1 = 1 := fun m => Function.iterate_fixed hR1 m
    have h := hEsum c 1
    simp only [hR1'] at h
    have h2 : HasSum (fun m : ℕ => Real.exp (-c) * c ^ m / m.factorial) 1 := by
      have := (NormedSpace.expSeries_div_hasSum_exp c).mul_left (Real.exp (-c))
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      simpa only [mul_div_assoc] using this
    simpa using h.unique (h2.smul_const (1 : B))
  have hRpow : ∀ m n, IsNPositive n (R.toLinearMap ^ m) := by
    intro m n
    induction m with
    | zero => exact IsNPositive.id n
    | succ m ih => rw [pow_succ]; exact ih.comp (R.isNPositive n)
  have hECP : ∀ (c : ℝ≥0) n, IsNPositive n (E c : B →ₗ[ℂ] B) := by
    intro c n A hA
    refine CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun x => ?_
    have h : HasSum (fun m : ℕ => (Real.exp (-(c : ℝ)) * (c : ℝ) ^ m / m.factorial) •
        ∑ i, ∑ j, star (x i) * (⇑R)^[m] (A i j) * x j)
        (∑ i, ∑ j, star (x i) * E c (A i j) * x j) := by
      simp only [Finset.smul_sum]
      refine hasSum_sum fun i _ => hasSum_sum fun j _ => ?_
      have := ((hEsum c (A i j)).mul_left (star (x i))).mul_right (x j)
      simpa only [mul_smul_comm, smul_mul_assoc] using this
    refine h.nonneg fun m => smul_nonneg (by positivity) ?_
    have := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (hRpow m n A hA) x
    simpa [pow_apply_eq_iterate] using this
  refine ⟨fun c => CompletelyPositiveMap.ofIsNPositive _ (hECP c), fun x => ?_, fun c d x => ?_,
    fun c => hE1 c, fun x => ?_, fun c x => hEsum c x⟩
  · change E ((0 : ℝ≥0) : ℝ) x = x
    rw [NNReal.coe_zero, hE0]
    rfl
  · change E ((c + d : ℝ≥0) : ℝ) x = E c (E d x)
    rw [NNReal.coe_add, hEadd]
    rfl
  · change Continuous fun c : ℝ≥0 => E c x
    exact (ContinuousLinearMap.apply ℂ B x).continuous.comp (hEcont.comp NNReal.continuous_coe)

/-- The semigroup `e^{-rt(1 - R)}` of a symmetric unital completely positive map `R`, for a finite
trace given by the functional `φ`. -/
theorem expSemigroup {M : VonNeumannAlgebra H} (φ : M.toStarSubalgebra →L[ℂ] ℂ)
    (hφtr : ∀ x y, φ (x * y) = φ (y * x))
    (R : M.toStarSubalgebra →CP M.toStarSubalgebra) (hR1 : R 1 = 1)
    (hsymm : ∀ x y, φ (R x * y) = φ (x * R y)) (r : ℝ≥0) :
    ∃ S : ℝ≥0 → (M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsJXSemigroup M (fun x => ENNReal.ofReal (φ x).re) S ∧ (∀ t, S t 1 = 1) ∧
      (∀ t, ∃ Φ : M.toStarSubalgebra →CP M.toStarSubalgebra, ∀ x, Φ x = S t x) ∧
      ∀ (t : ℝ≥0) x, HasSum (fun m : ℕ => (Real.exp (-(r * t : ℝ≥0)) * ((r * t : ℝ≥0) : ℝ) ^ m /
        m.factorial) • (⇑R)^[m] x) (S t x) := by
  obtain ⟨E, hE0, hEadd, hE1, hEc, hEsum⟩ := exists_cpExp R hR1
  have hEsymm : ∀ (c : ℝ≥0) x y, φ (E c x * y) = φ (x * E c y) := by
    intro c x y
    have hpow : ∀ (m : ℕ) x y, φ ((⇑R)^[m] x * y) = φ (x * (⇑R)^[m] y) := by
      intro m
      induction m with
      | zero => intro x y; rfl
      | succ m ih =>
        intro x y
        rw [Function.iterate_succ_apply, ih, hsymm, ← Function.iterate_succ_apply' (⇑R)]
    have h1 := ((hEsum c x).mul_right y).mapL φ
    have h2 := ((hEsum c y).mul_left x).mapL φ
    simp only [smul_mul_assoc, mul_smul_comm, ← Complex.coe_smul, map_smul] at h1 h2
    simp only [hpow] at h1
    exact h1.unique h2
  have hsq : ∀ x : M.toStarSubalgebra, 0 ≤ x →
      ∀ y, φ (CFC.sqrt x * y * CFC.sqrt x) = φ (x * y) := by
    intro x hx y
    rw [hφtr, ← mul_assoc, CFC.sqrt_mul_sqrt_self x]
  have hτ1 : ∀ (c : ℝ≥0) x, φ (E c x) = φ x := fun c x => by
    have := hEsymm c x 1
    rwa [mul_one, hE1, mul_one] at this
  refine ⟨fun t => (E (r * t)).toLinearMap,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun t => hE1 _, fun t => ⟨E (r * t), fun x => rfl⟩,
    fun t x => hEsum _ x⟩
  · ext1 x
    change E (r * 0) x = x
    rw [mul_zero, hE0]
  · intro s t
    ext1 x
    change E _ x = E _ (E _ x)
    rw [mul_add, hEadd]
  · intro t x
    exact CompletelyPositiveMapClass.norm_map_le_of_map_one (E (r * t)) (hE1 _) x
  · exact fun t x hx => ((E (r * t)).isNPositive 1).map_nonneg one_pos hx
  · intro t x _
    exact (congrArg (fun z : ℂ => ENNReal.ofReal z.re) (hτ1 _ x)).le
  · intro t x y hx hy _ _
    change ENNReal.ofReal (φ _).re = ENNReal.ofReal (φ _).re
    rw [hsq x hx, hsq y hy, hφtr y]
    exact congrArg (fun z : ℂ => ENNReal.ofReal z.re) (hEsymm _ x y).symm
  · intro x
    exact (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H).continuous.comp
      (continuous_subtypeVal.comp ((hEc x).comp (continuous_const.mul continuous_id)))

end Part2

/-! ## 3. Limits in `L^p` -/

section Part3

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An `L^p` bound passes to limits in measure. -/
theorem traceGauge_le_of_tendsto_singVal {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
    (hτ : IsNSFTrace M τ) {p : ℝ≥0} (hp : 0 < p) {z : M.toStarSubalgebra}
    {y : ℕ → M.toStarSubalgebra} {B : ℕ → ℝ≥0∞} {B₀ : ℝ≥0∞} (hB : ∀ j, traceGauge τ p (y j) ≤ B j)
    (hB₀ : Tendsto B atTop (𝓝 B₀))
    (hcheb : ∀ s : ℝ, 0 < s → Tendsto (fun j => singVal τ (z - y j) s) atTop (𝓝 0)) :
    traceGauge τ p z ≤ B₀ := by
  have hp' : (0 : ℝ) < p := hp
  have hanti : ∀ c : M.toStarSubalgebra, Antitone (singVal τ c) := fun c t t' htt =>
    iInf_mono fun e => iInf_mono fun _ =>
      iInf_mono' fun h => ⟨h.trans (ENNReal.ofReal_le_ofReal htt), le_rfl⟩
  have hmeas : ∀ c : M.toStarSubalgebra, Measurable (singVal τ c) := fun c => (hanti c).measurable
  have hBp : ∀ j, ∫⁻ t in Set.Ioi (0 : ℝ), singVal τ (y j) t ^ (p : ℝ) ≤ B j ^ (p : ℝ) := by
    intro j
    rw [lintegral_singVal_rpow H M τ hτ p hp]
    have := ENNReal.rpow_le_rpow (hB j) hp'.le
    rwa [traceGauge_def, ENNReal.rpow_inv_rpow hp'.ne'] at this
  have hs : ∀ s : ℝ, 0 < s → ∫⁻ t in Set.Ioi s, singVal τ z t ^ (p : ℝ) ≤ B₀ ^ (p : ℝ) := by
    intro s hs
    have h1 : ∀ t, Tendsto (fun j => (singVal τ z t - singVal τ (z - y j) s) ^ (p : ℝ))
        atTop (𝓝 (singVal τ z t ^ (p : ℝ))) := fun t => by
      have h2 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := singVal τ z t)) (hcheb s hs)
        (Or.inr ENNReal.zero_ne_top)
      rw [tsub_zero] at h2
      exact h2.ennrpow_const _
    have h2 : ∀ j, ∫⁻ t in Set.Ioi s, (singVal τ z t - singVal τ (z - y j) s) ^ (p : ℝ) ≤
        B j ^ (p : ℝ) := by
      intro j
      refine le_trans ?_ (hBp j)
      calc _ ≤ ∫⁻ t in Set.Ioi s, singVal τ (y j) (t - s) ^ (p : ℝ) := by
            refine MeasureTheory.setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
            refine ENNReal.rpow_le_rpow (tsub_le_iff_right.2 ?_) hp'.le
            have := singVal_add_le H M τ hτ (y j) (z - y j) (t - s) s (sub_pos.2 ht) hs
            rwa [add_sub_cancel, sub_add_cancel] at this
        _ = _ := by
            have hpre : (fun t : ℝ => t - s) ⁻¹' Set.Ioi 0 = Set.Ioi s := by
              ext t; simp
            rw [← hpre]
            exact (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume s)
              |>.setLIntegral_comp_preimage measurableSet_Ioi
                (((hmeas (y j)).pow_const (p : ℝ)))
    calc _ = ∫⁻ t in Set.Ioi s, liminf (fun j =>
            (singVal τ z t - singVal τ (z - y j) s) ^ (p : ℝ)) atTop :=
          MeasureTheory.lintegral_congr fun t => (h1 t).liminf_eq.symm
      _ ≤ liminf (fun j => ∫⁻ t in Set.Ioi s,
            (singVal τ z t - singVal τ (z - y j) s) ^ (p : ℝ)) atTop :=
          MeasureTheory.lintegral_liminf_le fun j => ((hmeas _).sub_const _).pow_const _
      _ ≤ liminf (fun j => B j ^ (p : ℝ)) atTop :=
          liminf_le_liminf (Eventually.of_forall h2)
      _ = _ := (hB₀.ennrpow_const (p : ℝ)).liminf_eq
  have hfin : ∫⁻ t in Set.Ioi (0 : ℝ), singVal τ z t ^ (p : ℝ) ≤ B₀ ^ (p : ℝ) := by
    have hU : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioi (1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion]
      exact ⟨fun h => exists_nat_one_div_lt h, fun ⟨n, hn⟩ => lt_trans (by positivity) hn⟩
    have hd : Monotone fun n : ℕ => Set.Ioi (1 / ((n : ℝ) + 1)) := fun m n hmn =>
      Set.Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity)
        (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
            linarith))
    rw [hU, MeasureTheory.setLIntegral_iUnion_of_directed _ hd.directed_le]
    exact iSup_le fun n => hs _ (by positivity)
  rw [lintegral_singVal_rpow H M τ hτ p hp] at hfin
  rw [traceGauge_def]
  exact (ENNReal.rpow_le_rpow hfin (by positivity)).trans_eq (ENNReal.rpow_rpow_inv hp'.ne' _)

/-- An `L^p` bound passes to limits in `L²`. -/
theorem traceGauge_le_of_tendsto {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
    (hτ : IsNSFTrace M τ) {p : ℝ≥0} (hp : 0 < p) {z : M.toStarSubalgebra}
    {y : ℕ → M.toStarSubalgebra} {B : ℝ≥0∞} (hB : ∀ j, traceGauge τ p (y j) ≤ B)
    (hlim : Tendsto (fun j => τ (star (z - y j) * (z - y j))) atTop (𝓝 0)) :
    traceGauge τ p z ≤ B := by
  have hanti : ∀ c : M.toStarSubalgebra, Antitone (singVal τ c) := fun c t t' htt =>
    iInf_mono fun e => iInf_mono fun _ =>
      iInf_mono' fun h => ⟨h.trans (ENNReal.ofReal_le_ofReal htt), le_rfl⟩
  -- Chebyshev
  have hcheb : ∀ s : ℝ, 0 < s → Tendsto (fun j => singVal τ (z - y j) s) atTop (𝓝 0) := by
    intro s hs
    have h1 : ∀ c : M.toStarSubalgebra, singVal τ c s ^ (2 : ℝ) ≤
        (ENNReal.ofReal s)⁻¹ * τ (star c * c) := by
      intro c
      have h2 := lintegral_singVal_rpow H M τ hτ 2 (by norm_num) c
      rw [CFC.abs_nnrpow_two] at h2
      rw [← h2, ← ENNReal.mul_le_iff_le_inv (by simpa using hs) ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal s * singVal τ c s ^ (2 : ℝ)
          = ∫⁻ _ in Set.Ioc (0 : ℝ) s, singVal τ c s ^ (2 : ℝ) := by
            rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
        _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) s, singVal τ c t ^ (2 : ℝ) :=
            MeasureTheory.setLIntegral_mono' measurableSet_Ioc fun t ht =>
              ENNReal.rpow_le_rpow (hanti c ht.2) (by norm_num)
        _ ≤ _ := by
            refine (MeasureTheory.lintegral_mono_set Set.Ioc_subset_Ioi_self).trans_eq ?_
            norm_num
    have h3 : Tendsto (fun j => singVal τ (z - y j) s ^ (2 : ℝ)) atTop (𝓝 0) := by
      have h4 := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal s)⁻¹) hlim
        (Or.inr (by simpa using hs))
      rw [mul_zero] at h4
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
        (fun _ => zero_le) (fun j => h1 _)
    have h5 := h3.ennrpow_const (2 : ℝ)⁻¹
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h5
    exact h5.congr fun j => ENNReal.rpow_rpow_inv two_ne_zero _
  exact traceGauge_le_of_tendsto_singVal hτ hp hB tendsto_const_nhds hcheb

/-- An `L^p` bound passes to limits in norm. -/
theorem traceGauge_le_of_tendsto_norm {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
    (hτ : IsNSFTrace M τ) {p : ℝ≥0} (hp : 0 < p) {z : M.toStarSubalgebra}
    {y : ℕ → M.toStarSubalgebra} {B : ℕ → ℝ≥0∞} {B₀ : ℝ≥0∞}
    (hB : ∀ j, traceGauge τ p (y j) ≤ B j) (hB₀ : Tendsto B atTop (𝓝 B₀))
    (hlim : Tendsto y atTop (𝓝 z)) : traceGauge τ p z ≤ B₀ := by
  refine traceGauge_le_of_tendsto_singVal hτ hp hB hB₀ fun s _ => ?_
  have h1 : Tendsto (fun j => ‖z - y j‖ₑ) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := z)).sub hlim
    rw [sub_self] at this
    simpa using this.eNorm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun j => ?_
  refine (iInf₂_le 1 (IsStarProjection.one _)).trans ((iInf_le _ ?_).trans_eq (by rw [mul_one]))
  rw [sub_self, hτ.1.map_zero]
  exact zero_le

end Part3

/-! ## 4. Projections of finite trace -/

section Part4

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Projections `e` of finite trace with `τ(a(1 - e))` small, for `a ≥ 0` of finite trace. -/
theorem exists_projection_of_nonneg {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
    (hτ : IsNSFTrace M τ) {a : M.toStarSubalgebra} (ha : 0 ≤ a) (haτ : τ a < ∞)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ e : M.toStarSubalgebra, IsStarProjection e ∧ τ e < ∞ ∧
      τ ((1 - e) * a * (1 - e)) ≤ δ := by
  have hsa : IsSelfAdjoint a := ha.isSelfAdjoint
  have hsaH : IsSelfAdjoint (a : H →L[ℂ] H) := congrArg Subtype.val hsa
  have : IsStarNormal (a : H →L[ℂ] H) := hsaH.isStarNormal
  -- the spectral projections `e k = 1_{[ε k, ∞)}(a)`
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hεanti : Antitone ε := fun k l hkl => by
    simp only [ε]; gcongr
  have hmeas : ∀ r : ℝ, MeasurableSet {z : spectrum ℂ (a : H →L[ℂ] H) | r ≤ ‖(z : ℂ)‖} := fun r =>
    (isClosed_le continuous_const (continuous_norm.comp continuous_subtypeVal)).measurableSet
  let e : ℕ → M.toStarSubalgebra := fun k => ⟨(a : H →L[ℂ] H).spectralCutoff (ε k), by
    rw [ContinuousLinearMap.spectralCutoff_eq_spectralPVM_proj _ _ (hmeas _)]
    exact VonNeumannAlgebra.spectralPVM_proj_mem (M := M) a.2 _⟩
  have he : ∀ k, IsStarProjection (e k) := fun k =>
    ⟨Subtype.ext ((a : H →L[ℂ] H).isStarProjection_spectralCutoff (ε k)).isIdempotentElem,
      Subtype.ext ((a : H →L[ℂ] H).isStarProjection_spectralCutoff (ε k)).isSelfAdjoint⟩
  have hcomm : ∀ k, a * e k = e k * a := fun k =>
    Subtype.ext ((a : H →L[ℂ] H).commute_spectralCutoff (ε k))
  have hmono : ∀ k l, k ≤ l → e k * e l = e k := fun k l hkl => by
    refine Subtype.ext ?_
    change (a : H →L[ℂ] H).spectralCutoff (ε k) * (a : H →L[ℂ] H).spectralCutoff (ε l) =
      (a : H →L[ℂ] H).spectralCutoff (ε k)
    rw [ContinuousLinearMap.spectralCutoff_eq_spectralPVM_proj _ _ (hmeas _),
      ContinuousLinearMap.spectralCutoff_eq_spectralPVM_proj _ _ (hmeas _)]
    exact ProjValMeasure.proj_mul_eq_left_of_subset _ (fun z hz => (hεanti hkl).trans hz) _ _
  -- finite trace: `e k = a b`
  have hfin : ∀ k, τ (e k) < ∞ := by
    intro k
    obtain ⟨b, hb⟩ : ∃ b : M.toStarSubalgebra, e k = a * b := by
      let g : BoundedBorelFunction (spectrum ℂ (a : H →L[ℂ] H)) :=
        BoundedBorelFunction.truncate (fun z : spectrum ℂ (a : H →L[ℂ] H) ↦ (z : ℂ)⁻¹)
          continuous_subtypeVal.measurable.inv (ε k)⁻¹
      have hprod : (a : H →L[ℂ] H).spectrumId * g = BoundedBorelFunction.indicator
          {z : spectrum ℂ (a : H →L[ℂ] H) | ε k ≤ ‖(z : ℂ)‖} (hmeas (ε k)) 1 := by
        ext z
        simp only [g, _root_.mul_apply, ContinuousLinearMap.spectrumId_apply,
          BoundedBorelFunction.indicator_apply, BoundedBorelFunction.truncate_apply]
        by_cases hz : z ∈ {z : spectrum ℂ (a : H →L[ℂ] H) | ε k ≤ ‖(z : ℂ)‖}
        · have hnorm_pos : 0 < ‖(z : ℂ)‖ := (hε k).trans_le hz
          have hle : z ∈ {y : spectrum ℂ (a : H →L[ℂ] H) | ‖(y : ℂ)⁻¹‖ ≤ (ε k)⁻¹} := by
            rw [Set.mem_ofPred_eq, norm_inv]
            exact (inv_le_inv₀ hnorm_pos (hε k)).mpr hz
          rw [Set.indicator_of_mem hle, Set.indicator_of_mem hz,
            _root_.one_apply, mul_inv_cancel₀ (norm_pos_iff.mp hnorm_pos)]
        · have hlt : ‖(z : ℂ)‖ < ε k := not_le.mp hz
          rw [Set.indicator_of_notMem hz]
          rcases eq_or_ne (z : ℂ) 0 with hz0 | hz0
          · rw [hz0, zero_mul]
          · have hgt : z ∉ {y : spectrum ℂ (a : H →L[ℂ] H) | ‖(y : ℂ)⁻¹‖ ≤ (ε k)⁻¹} := by
              rw [Set.mem_ofPred_eq, norm_inv, not_le]
              exact (inv_lt_inv₀ (hε k) (norm_pos_iff.mpr hz0)).mpr hlt
            rw [Set.indicator_of_notMem hgt, mul_zero]
      refine ⟨⟨(a : H →L[ℂ] H).borelCalculus g,
        VonNeumannAlgebra.borelCalculus_mem (M := M) a.2 g⟩, Subtype.ext ?_⟩
      change (a : H →L[ℂ] H).spectralCutoff (ε k) = a * (a : H →L[ℂ] H).borelCalculus g
      rw [ContinuousLinearMap.spectralCutoff_eq_spectralPVM_proj _ _ (hmeas _),
        ← ContinuousLinearMap.borelCalculus_indicator _ (hmeas _), ← hprod, map_mul,
        ContinuousLinearMap.borelCalculus_spectrumId]
    have hdom : e k ∈ domain τ := by
      rw [hb]
      exact hτ.1.mul_mem_domain_right _ (finitePart_subset_domain ⟨ha, haτ⟩)
    exact ((hτ.1.mem_domain_iff_of_nonneg (he k).nonneg).1 hdom).2
  -- `a e_k` increases to `a` in norm
  have hproj : ∀ q : M.toStarSubalgebra, IsStarProjection q → a * q = q * a → 0 ≤ a * q := by
    intro q hq hc
    have h1 : a * q = star q * a * q := by
      rw [hq.isSelfAdjoint.star_eq, ← hc, mul_assoc, hq.isIdempotentElem.eq]
    rw [h1]
    exact star_left_conjugate_nonneg ha q
  have hae0 : ∀ k, 0 ≤ a * e k := fun k => hproj _ (he k) (hcomm k)
  have hmono' : ∀ k l, k ≤ l → e l * e k = e k := fun k l hkl => by
    have := congrArg star (hmono k l hkl)
    rwa [star_mul, (he k).isSelfAdjoint.star_eq, (he l).isSelfAdjoint.star_eq] at this
  have haemono : Monotone fun k => a * e k := fun k l hkl => by
    change a * e k ≤ a * e l
    rw [← sub_nonneg, ← mul_sub]
    refine hproj _ ⟨?_, ?_⟩ (by rw [mul_sub, sub_mul, hcomm, hcomm])
    · change (e l - e k) * (e l - e k) = e l - e k
      rw [mul_sub, sub_mul, sub_mul, (he l).isIdempotentElem.eq, (he k).isIdempotentElem.eq,
        hmono k l hkl, hmono' k l hkl]
      abel
    · exact (he l).isSelfAdjoint.sub (he k).isSelfAdjoint
  have hlim : Tendsto (fun k => a * e k) atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [norm_sub_rev]
    exact (a : H →L[ℂ] H).norm_sub_mul_spectralCutoff_le (hε k).le
  have htr : Tendsto (fun k => τ (a * e k)) atTop (𝓝 (τ a)) := by
    obtain ⟨σ, hσ⟩ := hτ.2.2.2
    have hdown : Tendsto (ULift.down : ULift.{u} ℕ → ℕ) atTop atTop :=
      (ULift.orderIso : ULift.{u} ℕ ≃o ℕ).tendsto_atTop
    have hup : Tendsto (ULift.up : ℕ → ULift.{u} ℕ) atTop atTop :=
      (ULift.orderIso : ULift.{u} ℕ ≃o ℕ).symm.tendsto_atTop
    have h := σ.tendsto (ι := ULift.{u} ℕ) (x := fun i => ⟨a * e i.down, hae0 _⟩) (y := ⟨a, ha⟩)
      (fun i j hij => haemono hij)
      (((ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H).continuous.comp
        continuous_subtypeVal).continuousAt.tendsto.comp (hlim.comp hdown))
    have h' := h.comp hup
    rw [hσ a ha]
    exact h'.congr fun n => (hσ _ (hae0 n)).symm
  -- the remainder
  have hrem : ∀ k, (1 - e k) * a * (1 - e k) = a - a * e k := fun k => by
    rw [sub_mul, one_mul, ← hcomm, mul_sub, mul_one, sub_mul, mul_assoc a (e k) (e k),
      (he k).isIdempotentElem.eq, sub_self, sub_zero]
  have hle : ∀ k, a * e k ≤ a := fun k => haemono.ge_of_tendsto hlim k
  have hsub : ∀ k, τ (a - a * e k) = τ a - τ (a * e k) := fun k => by
    have h := hτ.1.map_add_of_nonneg (hae0 k) (sub_nonneg.2 (hle k))
    rw [add_sub_cancel] at h
    rw [h, ENNReal.add_sub_cancel_left ((hτ.1.mono (hae0 k) (hle k)).trans_lt haτ).ne]
  have h0 : Tendsto (fun k => τ (a - a * e k)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := τ a)) htr (Or.inl haτ.ne)
    rw [tsub_self] at this
    exact this.congr fun k => (hsub k).symm
  obtain ⟨k, hk⟩ := (h0.eventually (gt_mem_nhds hδ)).exists
  exact ⟨e k, he k, hfin k, (hrem k).symm ▸ hk.le⟩

/-- Finitely many elements of `L²` are approximated by their compressions to one projection of
finite trace. -/
theorem exists_projection {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
    (hτ : IsNSFTrace M τ) (n : ℕ) (y : ℕ → M.toStarSubalgebra)
    (hy : ∀ i, τ (star (y i) * y i) < ∞) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ e : M.toStarSubalgebra, IsStarProjection e ∧ τ e < ∞ ∧
      ∀ i < n, τ (star (y i - e * y i * e) * (y i - e * y i * e)) ≤ δ := by
  let a : M.toStarSubalgebra := ∑ i ∈ Finset.range n, (star (y i) * y i + y i * star (y i))
  have h0 : ∀ i, 0 ≤ star (y i) * y i + y i * star (y i) := fun i =>
    add_nonneg (star_mul_self_nonneg _) (mul_star_self_nonneg _)
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => h0 i
  have haτ : τ a < ∞ := by
    rw [hτ.1.map_sum_of_nonneg _ fun i _ => h0 i]
    refine ENNReal.sum_lt_top.2 fun i _ => ?_
    rw [hτ.1.map_add_of_nonneg (star_mul_self_nonneg _) (mul_star_self_nonneg _),
      ← hτ.1.map_star_mul_self]
    exact ENNReal.add_lt_top.2 ⟨hy i, hy i⟩
  obtain ⟨e, he, heτ, hed⟩ := exists_projection_of_nonneg hτ ha haτ
    (δ := δ / 4) (ENNReal.div_pos hδ.ne' (by norm_num))
  refine ⟨e, he, heτ, fun i hi => ?_⟩
  set q := 1 - e with hq
  have hqp : IsStarProjection q := he.one_sub
  have hqs : star q = q := hqp.isSelfAdjoint
  have hes : star e = e := he.isSelfAdjoint
  have hia : star (y i) * y i + y i * star (y i) ≤ a :=
    Finset.single_le_sum (f := fun i => star (y i) * y i + y i * star (y i)) (fun i _ => h0 i)
      (Finset.mem_range.2 hi)
  have hconj : ∀ b c : M.toStarSubalgebra, b ≤ c → q * b * q ≤ q * c * q := fun b c hbc => by
    simpa only [hqs] using star_left_conjugate_le_conjugate hbc q
  have h1 : τ (star (y i * q) * (y i * q)) ≤ δ / 4 := by
    refine le_trans (hτ.1.mono (star_mul_self_nonneg _) ?_) hed
    have := hconj _ _ ((le_add_of_nonneg_right (mul_star_self_nonneg (y i))).trans hia)
    simpa only [star_mul, hqs, mul_assoc] using this
  have h2 : τ (star (q * y i * e) * (q * y i * e)) ≤ δ / 4 := by
    rw [hτ.1.map_star_mul_self]
    refine le_trans (hτ.1.mono (mul_star_self_nonneg _) ?_) hed
    have h3 : y i * e * star (y i) ≤ y i * star (y i) := by
      simpa using star_right_conjugate_le_conjugate he.le_one (y i)
    have := hconj _ _ (h3.trans ((le_add_of_nonneg_left (star_mul_self_nonneg (y i))).trans hia))
    have h4 : q * y i * e * star (q * y i * e) = q * (y i * e * star (y i)) * q := by
      rw [star_mul, star_mul, hqs, hes]
      simp only [mul_assoc]
      rw [← mul_assoc e e, he.isIdempotentElem.eq]
    rwa [h4]
  have h3 : y i - e * y i * e = y i * q + q * y i * e := by
    rw [hq]; noncomm_ring
  rw [h3]
  refine (hτ.1.map_star_add_mul_add_le _ _).trans ?_
  calc 2 * (τ (star (y i * q) * (y i * q)) + τ (star (q * y i * e) * (q * y i * e)))
      ≤ 2 * (δ / 4 + δ / 4) := by gcongr
    _ = δ := by
      rw [← two_mul, ← mul_assoc]
      norm_num
      exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end Part4

/-! ## 5. Tools for the corner -/

section Part5

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The positive functional `x ↦ τ(hx)`, for `h ≥ 0` of finite trace. -/
theorem exists_density {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {τ : B → ℝ≥0∞} (hτ : IsTrace τ) {h : B} (hh : h ∈ finitePart τ) :
    ∃ ψ : B →ₚ[ℂ] ℂ, ∀ x (hx : h * x ∈ domain τ), ψ x = hτ.linearMap ⟨h * x, hx⟩ := by
  have hd : ∀ x, h * x ∈ domain τ := fun x =>
    hτ.mul_mem_domain_right x (finitePart_subset_domain hh)
  let f : B →ₗ[ℂ] ℂ :=
    { toFun := fun x => hτ.linearMap ⟨h * x, hd x⟩
      map_add' := fun x y => by
        rw [← map_add]
        exact congrArg _ (Subtype.ext (mul_add h x y))
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg _ (Subtype.ext (mul_smul_comm c h x)) }
  refine ⟨PositiveLinearMap.mk₀ f fun x hx => ?_, fun x hx => rfl⟩
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
  have h1 : h * star y ∈ domain τ := hd _
  have h2 : y * (h * star y) ∈ domain τ := hτ.mul_mem_domain_left _ h1
  have h3 : 0 ≤ y * (h * star y) := by
    rw [← mul_assoc]; exact star_right_conjugate_nonneg hh.1 y
  change 0 ≤ hτ.linearMap ⟨h * (star y * y), _⟩
  have h4 : hτ.linearMap ⟨h * (star y * y), hd _⟩ = hτ.linearMap ⟨y * (h * star y), h2⟩ := by
    rw [← hτ.linearMap_mul_comm h1 y]
    exact congrArg _ (Subtype.ext (mul_assoc _ _ _).symm)
  rw [h4, hτ.linearMap_apply_of_mem_finitePart ((hτ.mem_domain_iff_of_nonneg h3).1 h2)]
  exact_mod_cast ENNReal.toReal_nonneg

/-- `x ↦ τ(exe)` is normal. -/
theorem isNormalFunctional_corner {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
    (hτ : IsNSFTrace M τ) {e : M.toStarSubalgebra} (he : IsStarProjection e) (heτ : τ e < ∞)
    (f : M.toStarSubalgebra →ₗ[ℂ] ℂ) (hf : ∀ x, 0 ≤ x → f x = ((τ (e * x * e)).toReal : ℂ)) :
    M.IsNormalFunctional f := by
  intro ι _ _ _ x y hmono hlim
  have hes : star e = e := he.isSelfAdjoint
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hle : ∀ i, i₀ ≤ i → 0 ≤ x i - x i₀ := fun i hi => sub_nonneg.2 (hmono hi)
  have hconj : ∀ z : M.toStarSubalgebra, 0 ≤ z → 0 ≤ e * z * e := fun z hz => by
    simpa only [hes] using star_left_conjugate_nonneg hz e
  have hpt : ∀ v : H, Tendsto (fun i => (x i : H →L[ℂ] H) v) atTop (𝓝 ((y : H →L[ℂ] H) v)) := by
    rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto] at hlim
    exact hlim
  have hy : 0 ≤ y - x i₀ := by
    change (0 : H →L[ℂ] H) ≤ (y : H →L[ℂ] H) - x i₀
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro v
    have h1 : 0 ≤ ⟪((y : H →L[ℂ] H) - x i₀) v, v⟫_ℂ := by
      have h2 : Tendsto (fun i => ⟪((x i : H →L[ℂ] H) - x i₀) v, v⟫_ℂ) atTop
          (𝓝 ⟪((y : H →L[ℂ] H) - x i₀) v, v⟫_ℂ) :=
        ((hpt v).sub tendsto_const_nhds).inner tendsto_const_nhds
      refine ge_of_tendsto h2 ((eventually_ge_atTop i₀).mono fun i hi => ?_)
      have h3 : (0 : H →L[ℂ] H) ≤ (x i : H →L[ℂ] H) - x i₀ := hle i hi
      rw [ContinuousLinearMap.nonneg_iff_isPositive] at h3
      exact h3.inner_nonneg_left v
    obtain ⟨h2, h3⟩ := Complex.le_def.1 h1
    exact ⟨Complex.ext (by simp) (by simpa using h3), h2⟩
  have hτfin : ∀ z : M.toStarSubalgebra, 0 ≤ z → τ (e * z * e) ≠ ∞ := by
    intro z hz
    have h1 : e * z * e ∈ domain τ :=
      hτ.1.mul_mem_domain_left _ (finitePart_subset_domain ⟨he.nonneg, heτ⟩)
    exact ((hτ.1.mem_domain_iff_of_nonneg (hconj z hz)).1 h1).2.ne
  obtain ⟨σ, hσ⟩ := hτ.2.2.2
  have hdir : IsDirected (Set.Ici i₀) (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, h1, h2⟩ := exists_ge_ge a.1 b.1
    exact ⟨⟨c, le_trans a.2 h1⟩, h1, h2⟩⟩
  have h := σ.tendsto (ι := Set.Ici i₀)
    (x := fun i => ⟨e * (x i - x i₀) * e, hconj _ (hle i i.2)⟩)
    (y := ⟨e * (y - x i₀) * e, hconj _ hy⟩)
    (fun i j hij => by
      change e * (x i - x i₀) * e ≤ e * (x j - x i₀) * e
      have h1 : x i - x i₀ ≤ x j - x i₀ := sub_le_sub_right (hmono hij) _
      simpa only [hes] using star_left_conjugate_le_conjugate h1 e)
    (by
      rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
      intro v
      have h1 : Tendsto (fun i : Set.Ici i₀ => (x i : H →L[ℂ] H) ((e : H →L[ℂ] H) v)) atTop
          (𝓝 ((y : H →L[ℂ] H) ((e : H →L[ℂ] H) v))) :=
        (hpt _).comp (tendsto_comp_val_Ici_atTop.2 tendsto_id)
      exact ((e : H →L[ℂ] H).continuous.tendsto _).comp (h1.sub tendsto_const_nhds))
  have h2 : Tendsto (fun i : Set.Ici i₀ => f (x i - x i₀)) atTop (𝓝 (f (y - x i₀))) := by
    rw [hf _ hy]
    have h3 := (ENNReal.tendsto_toReal (by rw [← hσ]; exact hτfin _ hy)).comp h
    rw [← hσ] at h3
    refine ((Complex.continuous_ofReal.tendsto _).comp h3).congr fun i => ?_
    rw [hf _ (hle i i.2)]
    change ((σ _).toReal : ℂ) = _
    rw [← hσ]
  have h4 := h2.add_const (f (x i₀))
  simp only [← map_add, sub_add_cancel] at h4
  exact tendsto_comp_val_Ici_atTop.1 h4

/-- Star homomorphisms commute with powers of the absolute value. -/
theorem map_abs_nnrpow {B C : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (ρ : B →⋆ₙₐ[ℂ] C) {p : ℝ≥0} (hp : 0 < p)
    (y : B) : ρ (CFC.abs y ^ p) = CFC.abs (ρ y) ^ p := by
  have hcont : Continuous ρ := map_continuous ρ
  have habs : ρ (CFC.abs y) = CFC.abs (ρ y) := by
    rw [CFC.abs, CFC.abs, ← map_star, ← map_mul]
    exact NonUnitalStarAlgHomClass.map_cfcₙ (S := ℂ) ρ NNReal.sqrt (star y * y)
      (hφ := hcont) (ha := star_mul_self_nonneg y)
      (hφa := by rw [map_mul, map_star]; exact star_mul_self_nonneg (ρ y))
  rw [← habs]
  exact NonUnitalStarAlgHomClass.map_cfcₙ (S := ℂ) ρ (NNReal.nnrpow · p) (CFC.abs y)
    (hf₀ := NNReal.zero_rpow (by exact_mod_cast hp.ne'))
    (hφ := hcont) (ha := CFC.abs_nonneg y) (hφa := by rw [habs]; exact CFC.abs_nonneg (ρ y))

/-- A positive functional times a positive element is completely positive. -/
theorem isNPositive_smulRight {B C : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (f : B →ₗ[ℂ] ℂ)
    (hf : ∀ x, 0 ≤ x → 0 ≤ f x) {c : C} (hc : 0 ≤ c) (n : ℕ) : IsNPositive n (f.smulRight c) := by
  have h1 : IsNPositive n (LinearMap.toSpanSingleton ℂ C c) :=
    isNPositive_of_commDomain (fun a ha => by
      change 0 ≤ a • c
      exact smul_nonneg ha hc) n
  exact h1.comp (isNPositive_of_commCodomain hf n)

/-- `x ↦ exe` is completely positive. -/
theorem isNPositive_conj {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {e : B} (he : star e = e) (n : ℕ) :
    IsNPositive n (LinearMap.mulLeftRight ℂ (e, e)) := by
  intro A hA
  refine CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun x => ?_
  have := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hA fun i => e * x i
  simpa [star_mul, he, mul_assoc] using this

end Part5

/-! ## 6. The finite model `eMe + ℂ(1 - e)` -/

section Part6

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1000000 in
/-- **The finite model.** For a projection `e ≠ 1` of finite trace and a symmetric unital completely
positive map `Φ` on `M`, the finite algebra `N = eMe + ℂ(1 - e)` carries a trace `φ` and a symmetric
unital completely positive map `R` whose compression to `eMe` is `eΦ(·)e`, up to a coupling to the
extra point `1 - e`, of mass `w`. -/
theorem exists_corner {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
    (hτ : IsNSFTrace M τ) {e : M.toStarSubalgebra} (he : IsStarProjection e) (heτ : τ e < ∞)
    (he1 : e ≠ 1) {w : ℝ} (hw : 0 < w) (hwe : (τ e).toReal ≤ w)
    (Φ : M.toStarSubalgebra →CP M.toStarSubalgebra) (hΦ1 : Φ 1 = 1)
    (hΦs : ∀ a b (ha : a ∈ domain τ) (hb : b ∈ domain τ),
      hτ.1.linearMap ⟨Φ a * b, hτ.1.mul_mem_domain_left _ hb⟩ =
        hτ.1.linearMap ⟨a * Φ b, hτ.1.mul_mem_domain_right _ ha⟩) :
    ∃ (N : VonNeumannAlgebra H) (φ : N.toStarSubalgebra →L[ℂ] ℂ)
      (R : N.toStarSubalgebra →CP N.toStarSubalgebra)
      (ρ : N.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (χ : N.toStarSubalgebra →ₗ[ℂ] ℂ),
      IsNSFTrace N (fun x => ENNReal.ofReal (φ x).re) ∧ (∀ x y, φ (x * y) = φ (y * x)) ∧
      R 1 = 1 ∧ (∀ x y, φ (R x * y) = φ (x * R y)) ∧ (∀ y, ‖ρ y‖ ≤ ‖y‖) ∧
      (∀ p : ℝ≥0, 0 < p → ∀ y,
        traceGauge τ p (ρ y) ≤ traceGauge (fun x => ENNReal.ofReal (φ x).re) p y) ∧
      (∀ x, ∃ x', ρ x' = e * x * e ∧ χ x' = 0 ∧ ‖x'‖ ≤ ‖x‖ ∧ ∀ p : ℝ≥0, 0 < p →
        traceGauge (fun x => ENNReal.ofReal (φ x).re) p x' = traceGauge τ p (e * x * e)) ∧
      (∀ z, ρ (R z) = e * Φ (ρ z) * e + χ z • (e - e * Φ e * e)) ∧
      ∀ z, ‖χ (R z)‖ ≤ ‖χ z‖ + ‖z‖ * (τ e).toReal / w := by
  classical
  have hes : star e = e := he.isSelfAdjoint
  have hee : e * e = e := he.isIdempotentElem
  have heH : IsStarProjection (e : H →L[ℂ] H) :=
    ⟨congrArg Subtype.val hee, congrArg Subtype.val hes⟩
  have hef : e ∈ finitePart τ := ⟨he.nonneg, heτ⟩
  have hed : e ∈ domain τ := finitePart_subset_domain hef
  -- a unit vector orthogonal to the range of `e`
  obtain ⟨ξ, hξ, heξ⟩ : ∃ ξ : H, ‖ξ‖ = 1 ∧ (e : H →L[ℂ] H) ξ = 0 := by
    have h1 : (1 - (e : H →L[ℂ] H)) ≠ 0 := fun h =>
      he1 (Subtype.ext (sub_eq_zero.1 h).symm)
    obtain ⟨v, hv⟩ : ∃ v, (1 - (e : H →L[ℂ] H)) v ≠ 0 := by
      by_contra! h
      exact h1 (ContinuousLinearMap.ext h)
    have h2 : (e : H →L[ℂ] H) ((1 - (e : H →L[ℂ] H)) v) = 0 := by
      have h3 : (e : H →L[ℂ] H) * (1 - (e : H →L[ℂ] H)) = 0 := by
        rw [mul_sub, mul_one, heH.isIdempotentElem.eq, sub_self]
      exact congrArg (fun f : H →L[ℂ] H => f v) h3
    refine ⟨((‖(1 - (e : H →L[ℂ] H)) v‖⁻¹ : ℝ) : ℂ) • (1 - (e : H →L[ℂ] H)) v, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    · rw [map_smul, h2, smul_zero]
  have hξξ : ⟪ξ, ξ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ]; simp
  let N := cornerAlgebra M (e : H →L[ℂ] H) heH
  have hmem : ∀ {x : H →L[ℂ] H}, x ∈ N ↔
      x ∈ M ∧ x = e * x * e + (⟪ξ, x ξ⟫_ℂ) • (1 - (e : H →L[ℂ] H)) :=
    mem_cornerAlgebra heH hξ heξ
  have hle : N.toStarSubalgebra ≤ M.toStarSubalgebra := fun x hx => (hmem.1 hx).1
  let inc : N.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra := StarSubalgebra.inclusion hle
  have hinc : ∀ x, ((inc x : M.toStarSubalgebra) : H →L[ℂ] H) = x := fun x => rfl
  have hinj : ∀ x y, inc x = inc y → x = y := fun x y h =>
    Subtype.ext (congrArg (fun z : M.toStarSubalgebra => (z : H →L[ℂ] H)) h)
  -- the character `x ↦ ⟨ξ, xξ⟩`
  let c₀ : M.toStarSubalgebra →ₗ[ℂ] ℂ := M.innerLinearMap ξ ξ
  have hc₀ : ∀ x, c₀ x = ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ := fun x => M.innerLinearMap_apply ξ ξ x
  have hc₀pos : ∀ x, 0 ≤ x → 0 ≤ c₀ x := by
    intro x hx
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
    change 0 ≤ M.innerLinearMap ξ ξ _
    rw [M.innerLinearMap_star_mul, inner_self_eq_norm_sq_to_K]
    simp
  have hc₀e : ∀ x, c₀ (x * e) = 0 := fun x => by
    rw [hc₀]
    change ⟪ξ, (x : H →L[ℂ] H) ((e : H →L[ℂ] H) ξ)⟫_ℂ = 0
    rw [heξ, map_zero, inner_zero_right]
  have hc₀1 : c₀ 1 = 1 := by rw [hc₀]; exact hξξ
  have hc₀q : c₀ (1 - e) = 1 := by
    have h := hc₀e 1
    rw [one_mul] at h
    rw [map_sub, h, hc₀1, sub_zero]
  -- the decomposition of the elements of `N`
  have hdec : ∀ z, inc z = e * inc z * e + c₀ (inc z) • (1 - e) := fun z =>
    Subtype.ext (hmem.1 z.2).2
  have hq0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
  have hq0' : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
  have hez : ∀ z, e * inc z = e * inc z * e := fun z => by
    conv_lhs => rw [hdec z]
    rw [mul_add, mul_smul_comm, hq0, smul_zero, add_zero, ← mul_assoc, ← mul_assoc, hee]
  have hze : ∀ z, inc z * e = e * inc z * e := fun z => by
    conv_lhs => rw [hdec z]
    rw [add_mul, smul_mul_assoc, hq0', smul_zero, add_zero, mul_assoc, hee]
  have hc₀mul : ∀ x y, c₀ (inc x * inc y) = c₀ (inc x) * c₀ (inc y) := fun x y => by
    have h1 : inc x * inc y = inc x * inc y * e + c₀ (inc y) • (inc x * (1 - e)) := by
      conv_lhs => rw [hdec y]
      rw [mul_add, mul_smul_comm, mul_assoc (inc x) (inc y) e, hze y]
    have h2 : c₀ (inc x * (1 - e)) = c₀ (inc x) := by
      rw [mul_sub, mul_one, map_sub, hc₀e, sub_zero]
    rw [h1, map_add, map_smul, hc₀e, h2, zero_add, smul_eq_mul, mul_comm]
  -- elements `e a e + c (1 - e)` of `N`
  have hmk : ∀ (a : M.toStarSubalgebra) (c : ℂ),
      c₀ (e * a * e + c • (1 - e)) = c ∧
        ((e * a * e + c • (1 - e) : M.toStarSubalgebra) : H →L[ℂ] H) ∈ N := by
    intro a c
    have h1 : c₀ (e * a * e + c • (1 - e)) = c := by
      rw [map_add, map_smul, hc₀e, hc₀q, zero_add, smul_eq_mul, mul_one]
    refine ⟨h1, hmem.2 ⟨Subtype.property _, ?_⟩⟩
    have h2 : e * a * e + c • (1 - e) = e * (e * a * e + c • (1 - e)) * e +
        c₀ (e * a * e + c • (1 - e)) • (1 - e) := by
      rw [h1, mul_add, mul_smul_comm, hq0, smul_zero, add_zero]
      congr 1
      rw [← mul_assoc, ← mul_assoc, hee, mul_assoc (e * a), hee]
    exact congrArg Subtype.val h2
  -- the densities
  obtain ⟨φ₀, hφ₀⟩ := exists_density hτ.1 hef
  have hΦe0 : 0 ≤ Φ e := (Φ.isNPositive 1).map_nonneg one_pos he.nonneg
  have hΦe1 : Φ e ≤ 1 := by
    have h := (Φ.isNPositive 1).map_nonneg one_pos (sub_nonneg.2 he.le_one)
    change 0 ≤ Φ (1 - e) at h
    rw [map_sub, hΦ1] at h
    exact sub_nonneg.1 h
  have hconj : ∀ z : M.toStarSubalgebra, 0 ≤ z → 0 ≤ e * z * e := fun z hz => by
    simpa only [hes] using star_left_conjugate_nonneg hz e
  set g : M.toStarSubalgebra := e - e * Φ e * e with hg
  have hge : g = e * (1 - Φ e) * e := by
    rw [hg, mul_sub, mul_one, sub_mul, hee]
  have hg0 : 0 ≤ g := by rw [hge]; exact hconj _ (sub_nonneg.2 hΦe1)
  have hgle : g ≤ e := sub_le_self _ (hconj _ hΦe0)
  have hgf : g ∈ finitePart τ := hτ.1.mem_finitePart_of_le hef hg0 hgle
  have hgd : g ∈ domain τ := finitePart_subset_domain hgf
  obtain ⟨ψ, hψ⟩ := exists_density hτ.1 hgf
  have heg : e * g = g := by rw [hge, ← mul_assoc, ← mul_assoc, hee]
  have hgg : g * e = g := by rw [hge, mul_assoc, hee]
  -- the trace on the domain, extended by zero
  let t : M.toStarSubalgebra → ℂ := fun a => if h : a ∈ domain τ then hτ.1.linearMap ⟨a, h⟩ else 0
  have ht : ∀ a (h : a ∈ domain τ), t a = hτ.1.linearMap ⟨a, h⟩ := fun a h => dite_eq_left h
  have htadd : ∀ a b, a ∈ domain τ → b ∈ domain τ → t (a + b) = t a + t b := fun a b ha hb => by
    rw [ht a ha, ht b hb, ht _ (Submodule.add_mem _ ha hb), ← map_add]; rfl
  have htsmul : ∀ (c : ℂ) a, a ∈ domain τ → t (c • a) = c * t a := fun c a ha => by
    rw [ht a ha, ht _ (Submodule.smul_mem _ c ha), ← smul_eq_mul, ← map_smul]; rfl
  have htcomm : ∀ a b, a ∈ domain τ → t (a * b) = t (b * a) := fun a b ha => by
    rw [ht _ (hτ.1.mul_mem_domain_right b ha), ht _ (hτ.1.mul_mem_domain_left b ha)]
    exact hτ.1.linearMap_mul_comm ha b
  have hel : ∀ a, e * a ∈ domain τ := fun a => hτ.1.mul_mem_domain_right a hed
  have hφt : ∀ a, φ₀ a = t (e * a) := fun a => by rw [ht _ (hel a), hφ₀]
  have hψt : ∀ a, ψ a = t (g * a) := fun a => by
    rw [ht _ (hτ.1.mul_mem_domain_right a hgd), hψ]
  have htpos : ∀ a, a ∈ finitePart τ → t a = ((τ a).toReal : ℂ) := fun a ha => by
    rw [ht a (finitePart_subset_domain ha), hτ.1.linearMap_apply_of_mem_finitePart ha]
  have hφe : ∀ a, φ₀ a = t (e * a * e) := fun a => by
    rw [htcomm _ e (hel a), hφt, ← mul_assoc, hee]
  have hefin : ∀ a, 0 ≤ a → e * a * e ∈ finitePart τ := fun a ha =>
    (hτ.1.mem_domain_iff_of_nonneg (hconj a ha)).1 (hτ.1.mul_mem_domain_left _ hed)
  have hφ₀pos : ∀ a, 0 ≤ a → φ₀ a = ((τ (e * a * e)).toReal : ℂ) := fun a ha => by
    rw [hφe, htpos _ (hefin a ha)]
  have hψ1 : ψ 1 = ((τ g).toReal : ℂ) := by rw [hψt, mul_one, htpos g hgf]
  have hτg : (τ g).toReal ≤ (τ e).toReal := ENNReal.toReal_mono heτ.ne (hτ.1.mono hg0 hgle)
  -- the corner map on `M`
  let s : M.toStarSubalgebra →ₗ[ℂ] ℂ :=
    ((w⁻¹ : ℝ) : ℂ) • ((ψ : M.toStarSubalgebra →ₗ[ℂ] ℂ) + ((w - (τ g).toReal : ℝ) : ℂ) • c₀)
  have hs : ∀ a, s a = ((w⁻¹ : ℝ) : ℂ) * (ψ a + ((w - (τ g).toReal : ℝ) : ℂ) * c₀ a) := fun a => rfl
  have hwg : 0 ≤ w - (τ g).toReal := sub_nonneg.2 (hτg.trans hwe)
  have hspos : ∀ a, 0 ≤ a → 0 ≤ s a := fun a ha => by
    rw [hs]
    have h1 : (0 : ℂ) ≤ ((w⁻¹ : ℝ) : ℂ) := by exact_mod_cast (inv_pos.2 hw).le
    have h2 : (0 : ℂ) ≤ ((w - (τ g).toReal : ℝ) : ℂ) := by exact_mod_cast hwg
    exact mul_nonneg h1 (add_nonneg (map_nonneg ψ ha) (mul_nonneg h2 (hc₀pos a ha)))
  let K : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra := LinearMap.mulLeftRight ℂ (e, e)
  have hK : ∀ a, K a = e * a * e := fun a => by simp [K]
  let R₁ : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra :=
    K ∘ₗ Φ.toLinearMap ∘ₗ K + c₀.smulRight g + s.smulRight (1 - e)
  have hR₁ : ∀ a, R₁ a = e * Φ (e * a * e) * e + c₀ a • g + s a • (1 - e) := fun a => by
    change K (Φ (K a)) + c₀ a • g + s a • (1 - e) = _
    rw [hK, hK]
  have hR₁CP : ∀ n, IsNPositive n R₁ := fun n =>
    (((isNPositive_conj hes n).comp ((Φ.isNPositive n).comp (isNPositive_conj hes n))).add
      (isNPositive_smulRight c₀ hc₀pos hg0 n)).add
      (isNPositive_smulRight s hspos (sub_nonneg.2 he.le_one) n)
  have hR₁' : ∀ a, R₁ a = e * (Φ (e * a * e) + c₀ a • (1 - Φ e)) * e + s a • (1 - e) := fun a => by
    rw [hR₁, hge, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hR₁N : ∀ a, ((R₁ a : M.toStarSubalgebra) : H →L[ℂ] H) ∈ N := fun a => by
    rw [hR₁']; exact (hmk _ _).2
  have hR₁c : ∀ a, c₀ (R₁ a) = s a := fun a => by rw [hR₁']; exact (hmk _ _).1
  -- restriction to `N`
  let R₂ : N.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra :=
    { toFun := fun z => ⟨R₁ (inc z), hR₁N _⟩
      map_add' := fun x y => Subtype.ext (congrArg
        (fun z : M.toStarSubalgebra => (z : H →L[ℂ] H))
        ((congrArg R₁ (map_add inc x y)).trans (map_add R₁ _ _)))
      map_smul' := fun c x => Subtype.ext (congrArg
        (fun z : M.toStarSubalgebra => (z : H →L[ℂ] H))
        ((congrArg R₁ (map_smul inc c x)).trans (map_smul R₁ _ _))) }
  have hR₂ : ∀ z, inc (R₂ z) = R₁ (inc z) := fun z => rfl
  have hincpos : ∀ z, 0 ≤ inc z → 0 ≤ z := fun z hz => hz
  have hR₂CP : ∀ n, IsNPositive n R₂ := by
    intro n A hA
    refine CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun x => hincpos _ ?_
    have h1 : 0 ≤ (A.map inc).map R₁ :=
      hR₁CP n _ (CompletelyPositiveMapClass.isNPositive inc n A hA)
    have h2 := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp h1 fun i => inc (x i)
    simp only [map_sum, map_mul, map_star]
    exact h2
  -- the trace on `N`
  let φL : N.toStarSubalgebra →ₗ[ℂ] ℂ :=
    (φ₀ : M.toStarSubalgebra →ₗ[ℂ] ℂ) ∘ₗ inc.toAlgHom.toLinearMap +
      (w : ℂ) • (c₀ ∘ₗ inc.toAlgHom.toLinearMap)
  have hφL : ∀ z, φL z = φ₀ (inc z) + w * c₀ (inc z) := fun z => rfl
  have hincn : ∀ z, 0 ≤ z → 0 ≤ inc z := fun z hz => hz
  have hw' : (0 : ℂ) ≤ w := by exact_mod_cast hw.le
  have hφLpos : ∀ z, 0 ≤ z → 0 ≤ φL z := fun z hz => by
    rw [hφL]
    exact add_nonneg (map_nonneg φ₀ (hincn z hz)) (mul_nonneg hw' (hc₀pos _ (hincn z hz)))
  have hφLc : Continuous φL := map_continuous (PositiveLinearMap.mk₀ φL hφLpos)
  let φ : N.toStarSubalgebra →L[ℂ] ℂ := ⟨φL, hφLc⟩
  have hφ : ∀ z, φ z = φ₀ (inc z) + w * c₀ (inc z) := fun z => rfl
  have hφtr : ∀ x y, φ (x * y) = φ (y * x) := by
    intro x y
    rw [hφ, hφ, map_mul inc, map_mul inc, hc₀mul, hc₀mul, mul_comm (c₀ (inc x))]
    congr 1
    have h1 : ∀ x y, φ₀ (inc x * inc y) = t ((e * inc x) * (e * inc y)) := fun x y => by
      rw [hφt, ← mul_assoc, ← mul_assoc, hez x, mul_assoc (e * inc x) e e, hee]
    rw [h1, h1, htcomm _ _ (hel _)]
  -- values on positive elements
  have hτN : ∀ z, 0 ≤ z → ENNReal.ofReal (φ z).re =
      τ (e * inc z * e) + ENNReal.ofReal (w * (c₀ (inc z)).re) := by
    intro z hz
    rw [hφ, hφ₀pos _ (hincn z hz), Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      ENNReal.ofReal_add ENNReal.toReal_nonneg
        (mul_nonneg hw.le (Complex.le_def.1 (hc₀pos _ (hincn z hz))).1),
      ENNReal.ofReal_toReal (hefin _ (hincn z hz)).2.ne]
  have hφre : ∀ z, 0 ≤ z → 0 ≤ (φ z).re := fun z hz => (Complex.le_def.1 (hφLpos z hz)).1
  have hNtrace : IsTrace (fun z : N.toStarSubalgebra => ENNReal.ofReal (φ z).re) :=
    { map_add_of_nonneg := fun x y hx hy => by
        change ENNReal.ofReal (φ (x + y)).re = _
        rw [map_add, Complex.add_re, ENNReal.ofReal_add (hφre x hx) (hφre y hy)]
      map_nnreal_smul_of_nonneg := fun c x hx => by
        change ENNReal.ofReal (φ ((c : ℝ) • x)).re = _
        rw [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul,
          ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]
      map_star_mul_self := fun x => by
        rw [hφtr] }
  have hNfaith : IsFaithful (fun z : N.toStarSubalgebra => ENNReal.ofReal (φ z).re) := by
    intro z hz h0
    change ENNReal.ofReal (φ z).re = 0 at h0
    rw [hτN z hz, add_eq_zero] at h0
    have h1 : e * inc z * e = 0 := hτ.2.1 (hconj _ (hincn z hz)) h0.1
    have h2 : c₀ (inc z) = 0 := by
      have h3 := Complex.le_def.1 (hc₀pos _ (hincn z hz))
      have h4 : w * (c₀ (inc z)).re ≤ 0 := ENNReal.ofReal_eq_zero.1 h0.2
      have h5 : (c₀ (inc z)).re = 0 := le_antisymm (nonpos_of_mul_nonpos_right h4 hw) h3.1
      exact Complex.ext h5 h3.2.symm
    refine hinj _ _ ?_
    rw [hdec z, h1, h2, zero_smul, add_zero, map_zero]
  have hNnormal : N.IsNormalFunctional φL := by
    have h1 : N.IsNormalFunctional
        ((φ₀ : M.toStarSubalgebra →ₗ[ℂ] ℂ) ∘ₗ inc.toAlgHom.toLinearMap) :=
      fun ι _ _ _ x y hm hl => isNormalFunctional_corner hτ he heτ
        (φ₀ : M.toStarSubalgebra →ₗ[ℂ] ℂ) hφ₀pos ι (fun i => inc (x i)) (inc y) hm hl
    have h2 : N.IsNormalFunctional (c₀ ∘ₗ inc.toAlgHom.toLinearMap) :=
      N.isNormalFunctional_innerLinearMap ξ ξ
    exact fun ι _ _ _ x y hm hl => (h1 ι x y hm hl).add ((h2 ι x y hm hl).const_mul (w : ℂ))
  have hNSF : IsNSFTrace N (fun z => ENNReal.ofReal (φ z).re) :=
    ⟨hNtrace, hNfaith, hNtrace.isSemifinite_of_lt_top fun _ _ => ENNReal.ofReal_lt_top,
      VonNeumannAlgebra.NormalTrace.ofLinearMap φL
        (fun x => hφLpos _ (star_mul_self_nonneg x)) (fun x => hφtr _ _) hNnormal, fun x hx => rfl⟩
  -- the compression to `eMe`, multiplicative on `N`
  let ρ : N.toStarSubalgebra →⋆ₙₐ[ℂ] M.toStarSubalgebra :=
    { toFun := fun z => e * inc z * e
      map_smul' := fun c z => by
        rw [map_smul, mul_smul_comm, smul_mul_assoc]; rfl
      map_zero' := by rw [map_zero, mul_zero, zero_mul]
      map_add' := fun x y => by rw [map_add, mul_add, add_mul]
      map_mul' := fun x y => by
        rw [map_mul, ← hez x, ← hze y]; simp only [mul_assoc]
      map_star' := fun x => by rw [map_star, star_mul, star_mul, hes, mul_assoc] }
  have hρ : ∀ z, ρ z = e * inc z * e := fun z => rfl
  let χ : N.toStarSubalgebra →⋆ₙₐ[ℂ] ℂ :=
    { toFun := fun z => c₀ (inc z)
      map_smul' := fun c z => by rw [map_smul, map_smul]; rfl
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun x y => by rw [map_add, map_add]
      map_mul' := fun x y => by rw [map_mul, hc₀mul]
      map_star' := fun x => by
        rw [map_star, hc₀, hc₀, StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
        exact (inner_conj_symm _ _).symm }
  have hχ : ∀ z, χ z = c₀ (inc z) := fun z => rfl
  have hρpow : ∀ (p : ℝ≥0), 0 < p → ∀ y, ρ (CFC.abs y ^ p) = CFC.abs (ρ y) ^ p :=
    fun p hp y => map_abs_nnrpow ρ hp y
  have hχpow : ∀ (p : ℝ≥0), 0 < p → ∀ y, χ y = 0 → χ (CFC.abs y ^ p) = 0 := fun p hp y hy => by
    rw [map_abs_nnrpow χ hp y, hy, CFC.abs_zero, CFC.zero_nnrpow]
  refine ⟨N, φ, CompletelyPositiveMap.ofIsNPositive R₂ hR₂CP, (ρ : N.toStarSubalgebra →ₗ[ℂ] _),
    (χ : N.toStarSubalgebra →ₗ[ℂ] ℂ), hNSF, hφtr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- unital
    refine hinj _ _ ?_
    change R₁ (inc 1) = inc 1
    have hs1 : s 1 = 1 := by
      rw [hs, hψ1, hc₀1, mul_one, ← Complex.ofReal_add, add_sub_cancel, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hw.ne', Complex.ofReal_one]
    rw [map_one, hR₁, mul_one, hee, hc₀1, hs1, one_smul, one_smul, hg]
    abel
  · -- symmetric
    have hF : ∀ x y, t (e * Φ (e * inc x * e) * e * inc y) =
        t (e * Φ (e * inc y * e) * e * inc x) := by
      have h1 : ∀ x y, t (e * Φ (e * inc x * e) * e * inc y) =
          t (Φ (e * inc x * e) * (e * inc y * e)) := fun x y => by
        have h2 : e * Φ (e * inc x * e) * e * inc y =
            e * (Φ (e * inc x * e) * (e * inc y * e)) := by
          rw [← hez y]; simp only [mul_assoc]
        rw [h2, htcomm _ _ hed]
        congr 1
        simp only [mul_assoc, hee]
      have hd : ∀ x, e * inc x * e ∈ domain τ := fun x => hτ.1.mul_mem_domain_left _ hed
      intro x y
      rw [h1, h1, ht _ (hτ.1.mul_mem_domain_left _ (hd y)), hΦs _ _ (hd x) (hd y),
        ← ht, htcomm _ _ (hd x)]
    have hQ : ∀ x y, φ (R₂ x * y) = t (e * Φ (e * inc x * e) * e * inc y) +
        c₀ (inc x) * ψ (inc y) + (ψ (inc x) + ((w - (τ g).toReal : ℝ) : ℂ) * c₀ (inc x)) *
          c₀ (inc y) := by
      intro x y
      have h1 : e * (R₁ (inc x) * inc y) = e * Φ (e * inc x * e) * e * inc y +
          c₀ (inc x) • (g * inc y) := by
        rw [hR₁, ← mul_assoc, mul_add, mul_add, mul_smul_comm, mul_smul_comm, hq0, smul_zero,
          add_zero, heg, add_mul, smul_mul_assoc, ← mul_assoc, ← mul_assoc, hee]
      have h2 : c₀ (inc (R₂ x * y)) = s (inc x) * c₀ (inc y) := by
        rw [map_mul, hc₀mul, hR₂, hR₁c]
      have h3 : e * Φ (e * inc x * e) * e * inc y ∈ domain τ := by
        rw [mul_assoc, mul_assoc]; exact hel _
      rw [hφ, h2, map_mul, hR₂, hφt, h1, htadd _ _ h3
        (Submodule.smul_mem _ _ (hτ.1.mul_mem_domain_right _ hgd)),
        htsmul _ _ (hτ.1.mul_mem_domain_right _ hgd), ← hψt, hs, ← mul_assoc, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hw.ne', Complex.ofReal_one, one_mul]
    intro x y
    change φ (R₂ x * y) = φ (x * R₂ y)
    rw [hφtr x, hQ, hQ, hF x y]
    ring
  · -- contraction
    intro y
    change ‖((e * inc y * e : M.toStarSubalgebra))‖ ≤ ‖y‖
    have h1 : ‖e‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ he.nonneg).2 he.le_one
    calc _ ≤ ‖e‖ * ‖inc y‖ * ‖e‖ := norm_mul₃_le
      _ ≤ 1 * ‖inc y‖ * 1 := by gcongr
      _ = ‖y‖ := by rw [one_mul, mul_one]; rfl
  · -- gauges
    intro p hp y
    rw [traceGauge_def, traceGauge_def]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    change τ (CFC.abs (ρ y) ^ p) ≤ ENNReal.ofReal (φ (CFC.abs y ^ p)).re
    rw [hτN _ CFC.nnrpow_nonneg, ← hρ, hρpow p hp y]
    exact le_self_add
  · -- compressions
    intro x
    let x' : N.toStarSubalgebra := ⟨e * x * e + (0 : ℂ) • (1 - e), (hmk x 0).2⟩
    have hx' : inc x' = e * x * e := by
      change e * x * e + (0 : ℂ) • (1 - e) = _
      rw [zero_smul, add_zero]
    have hρx : ρ x' = e * x * e := by
      rw [hρ, hx']; simp only [mul_assoc, hee]
      rw [← mul_assoc e e, hee]
    have hχx : χ x' = 0 := by rw [hχ, hx', hc₀e]
    refine ⟨x', hρx, hχx, ?_, fun p hp => ?_⟩
    · have h1 : ‖e‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ he.nonneg).2 he.le_one
      calc ‖x'‖ = ‖inc x'‖ := rfl
        _ = ‖e * x * e‖ := by rw [hx']
        _ ≤ ‖e‖ * ‖x‖ * ‖e‖ := norm_mul₃_le
        _ ≤ 1 * ‖x‖ * 1 := by gcongr
        _ = ‖x‖ := by rw [one_mul, mul_one]
    · rw [traceGauge_def, traceGauge_def]
      congr 1
      change ENNReal.ofReal (φ (CFC.abs x' ^ p)).re = _
      rw [hτN _ CFC.nnrpow_nonneg, ← hρ, hρpow p hp, hρx, ← hχ, hχpow p hp _ hχx]
      simp
  · -- the compression of `R`
    intro z
    change e * R₁ (inc z) * e = e * Φ (e * inc z * e) * e + c₀ (inc z) • g
    rw [hR₁, mul_add, mul_add, mul_smul_comm, mul_smul_comm, hq0, smul_zero, add_zero, heg,
      add_mul, smul_mul_assoc, hgg]
    simp only [mul_assoc, hee]
    rw [← mul_assoc e e, hee]
  · -- the coupling
    intro z
    change ‖c₀ (R₁ (inc z))‖ ≤ ‖c₀ (inc z)‖ + ‖z‖ * (τ e).toReal / w
    have h1 : ‖ψ (inc z)‖ ≤ (τ e).toReal * ‖z‖ := by
      have h2 := (isNPositive_of_commCodomain (φ := (ψ : M.toStarSubalgebra →ₗ[ℂ] ℂ))
        (fun a ha => map_nonneg ψ ha) 2).norm_apply_le (inc z)
      change ‖ψ (inc z)‖ ≤ ‖ψ 1‖ * ‖z‖ at h2
      rw [hψ1, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg] at h2
      exact h2.trans (by gcongr)
    rw [hR₁c, hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hw).le]
    have h3 : ‖ψ (inc z) + ((w - (τ g).toReal : ℝ) : ℂ) * c₀ (inc z)‖ ≤
        (τ e).toReal * ‖z‖ + w * ‖c₀ (inc z)‖ := by
      refine (norm_add_le _ _).trans (add_le_add h1 ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwg]
      gcongr
      exact sub_le_self _ ENNReal.toReal_nonneg
    calc _ ≤ w⁻¹ * ((τ e).toReal * ‖z‖ + w * ‖c₀ (inc z)‖) := by gcongr
      _ = _ := by field_simp; ring

end Part6

/-! ## 7. The `L²` gauge -/

section Part7

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section CStar
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {τ : B → ℝ≥0∞}

/-- The `L²` gauge is the norm in the GNS space. -/
theorem traceGauge_two_eq (hτ : IsTrace τ) (y : hτ.sqIntegrableSubmodule) :
    traceGauge τ 2 (y : B) = ‖hτ.toGNS y‖ₑ := by
  have h1 : ‖hτ.toGNS y‖ₑ ^ (2 : ℝ) = τ (star (y : B) * y) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hτ.norm_toGNS_sq,
      ENNReal.ofReal_toReal (mem_sqIntegrable.1 (hτ.coe_mem_sqIntegrable y)).ne]
  rw [traceGauge_two, ← h1, ENNReal.rpow_rpow_inv two_ne_zero]

theorem traceGauge_two_lt_top_iff {y : B} : traceGauge τ 2 y < ∞ ↔ y ∈ sqIntegrable τ := by
  rw [traceGauge_lt_top_iff (by norm_num), powIntegrable_two]

/-- Triangle inequality in `L²`. -/
theorem traceGauge_two_add_le (hτ : IsTrace τ) (a b : B) :
    traceGauge τ 2 (a + b) ≤ traceGauge τ 2 a + traceGauge τ 2 b := by
  rcases eq_or_ne (traceGauge τ 2 a) ∞ with ha | ha
  · rw [ha, top_add]; exact le_top
  rcases eq_or_ne (traceGauge τ 2 b) ∞ with hb | hb
  · rw [hb, add_top]; exact le_top
  have ha' := traceGauge_two_lt_top_iff.1 ha.lt_top
  have hb' := traceGauge_two_lt_top_iff.1 hb.lt_top
  let a' : hτ.sqIntegrableSubmodule := ⟨a, ha'⟩
  let b' : hτ.sqIntegrableSubmodule := ⟨b, hb'⟩
  have h := traceGauge_two_eq hτ (a' + b')
  rw [map_add] at h
  exact h.trans_le ((eNorm_add_le _ _).trans_eq
    (congrArg₂ _ (traceGauge_two_eq hτ a').symm (traceGauge_two_eq hτ b').symm))

theorem traceGauge_two_smul (hτ : IsTrace τ) (c : ℂ) (a : B) :
    traceGauge τ 2 (c • a) = ‖c‖ₑ * traceGauge τ 2 a :=
  traceGauge_smul (fun c _ hx => hτ.map_nnreal_smul_of_nonneg c hx) (by norm_num) c a

theorem traceGauge_two_sub_le (hτ : IsTrace τ) (a b : B) :
    traceGauge τ 2 (a - b) ≤ traceGauge τ 2 a + traceGauge τ 2 b := by
  have h := traceGauge_two_add_le hτ a (-b)
  rwa [traceGauge_neg, ← sub_eq_add_neg] at h

theorem traceGauge_two_sum_le (hτ : IsTrace τ) {ι : Type*} (s : Finset ι) (f : ι → B) :
    traceGauge τ 2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceGauge τ 2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hτ.map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (traceGauge_two_add_le hτ _ _).trans (by gcongr)

/-- Left multiplication by a contraction is a contraction in `L²`. -/
theorem traceGauge_two_mul_le (hτ : IsTrace τ) {a : B} (ha : ‖a‖ ≤ 1) (b : B) :
    traceGauge τ 2 (a * b) ≤ traceGauge τ 2 b := by
  rw [traceGauge_two, traceGauge_two]
  refine ENNReal.rpow_le_rpow (hτ.mono (star_mul_self_nonneg _) ?_) (by norm_num)
  have h1 : star a * a ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg a),
      CStarRing.norm_star_mul_self]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans ha
  have h2 := star_left_conjugate_le_conjugate h1 b
  simpa only [star_mul, mul_one, mul_assoc] using h2

/-- An element is zero in the limit in `L²` as soon as its gauge is. -/
theorem tendsto_star_mul_self_of_traceGauge {z : ℕ → B}
    (h : Tendsto (fun j => traceGauge τ 2 (z j)) atTop (𝓝 0)) :
    Tendsto (fun j => τ (star (z j) * z j)) atTop (𝓝 0) := by
  have h1 := h.ennrpow_const (2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
  refine h1.congr fun j => ?_
  rw [traceGauge_two, ENNReal.rpow_inv_rpow two_ne_zero]

end CStar

/-- Countable triangle inequality in `L²`, for sums that converge in norm. -/
theorem traceGauge_two_le_tsum {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
    (hτ : IsNSFTrace M τ) {f : ℕ → M.toStarSubalgebra} {y : M.toStarSubalgebra} (h : HasSum f y) :
    traceGauge τ 2 y ≤ ∑' m, traceGauge τ 2 (f m) :=
  traceGauge_le_of_tendsto_norm hτ (by norm_num)
    (fun j => (traceGauge_two_sum_le hτ.1 (Finset.range j) f).trans (sum_le_tsum _))
    tendsto_const_nhds h.tendsto_sum_nat

/-- Compression by a projection is a contraction in `L^p`. -/
theorem traceGauge_conj_le {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
    (hτ : IsNSFTrace M τ) {p : ℝ≥0} (hp : 0 < p) {e : M.toStarSubalgebra} (he : IsStarProjection e)
    (x : M.toStarSubalgebra) : traceGauge τ p (e * x * e) ≤ traceGauge τ p x := by
  have hes : star e = e := he.isSelfAdjoint
  have he1 : ‖e‖ₑ ≤ 1 := by
    have h1 : ‖e‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ he.nonneg).2 he.le_one
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 h1
  have hleft : ∀ (a : M.toStarSubalgebra) (t : ℝ), singVal τ (e * a) t ≤ singVal τ a t := by
    intro a t
    refine iInf_mono fun q => iInf_mono fun _ => iInf_mono fun _ => ?_
    rw [mul_assoc]
    calc ‖e * (a * q)‖ₑ ≤ ‖e‖ₑ * ‖a * q‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_mul_le _ _)
      _ ≤ 1 * ‖a * q‖ₑ := by gcongr
      _ = _ := one_mul _
  rw [traceGauge_def, traceGauge_def, ← lintegral_singVal_rpow H M τ hτ p hp,
    ← lintegral_singVal_rpow H M τ hτ p hp]
  refine ENNReal.rpow_le_rpow (MeasureTheory.setLIntegral_mono' measurableSet_Ioi fun t ht =>
    ENNReal.rpow_le_rpow ?_ p.2) (by positivity)
  calc singVal τ (e * x * e) t ≤ singVal τ (x * e) t := by rw [mul_assoc]; exact hleft _ t
    _ = singVal τ (e * star x) t := by
      rw [← singVal_star H M τ hτ _ t ht, star_mul, hes]
    _ ≤ singVal τ (star x) t := hleft _ t
    _ = singVal τ x t := singVal_star H M τ hτ x t ht

end Part7

/-! ## 8. Discretization in time: the spectral estimate -/

section Part8

/-- `|e^{-K(1 - v)} - v^K| ≤ 8/K` for `0 ≤ v ≤ 1`. -/
theorem abs_exp_sub_pow_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) {K : ℕ} (hK : 2 ≤ K) :
    |Real.exp (K * (v - 1)) - v ^ K| ≤ 8 / K := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  set u := 1 - v with hu
  set b := Real.exp (v - 1) with hb
  have hvb : v ≤ b := by have := Real.add_one_le_exp (v - 1); linarith
  have hb0 : 0 < b := Real.exp_pos _
  have hexp : Real.exp ((k + 1 : ℕ) * (v - 1)) = b ^ (k + 1) := by rw [Real.exp_natCast_mul]
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  -- `b - v ≤ u²`
  have hbv : b - v ≤ u ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := v - 1) (by rw [abs_le]; constructor <;> linarith)
    have h2 := (abs_le.1 h).2
    have h3 : (v - 1) ^ 2 = u ^ 2 := by rw [hu]; ring
    linarith
  -- telescoping
  have htel : ∀ n : ℕ, b ^ (n + 1) - v ^ (n + 1) ≤ (n + 1) * (b ^ n * (b - v)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : v ^ (n + 1) ≤ b ^ (n + 1) := pow_le_pow_left₀ h0 hvb _
      have h3 : 0 ≤ b - v := sub_nonneg.2 hvb
      calc b ^ (n + 1 + 1) - v ^ (n + 1 + 1)
          = b * (b ^ (n + 1) - v ^ (n + 1)) + v ^ (n + 1) * (b - v) := by ring
        _ ≤ b * ((n + 1) * (b ^ n * (b - v))) + b ^ (n + 1) * (b - v) := by gcongr
        _ = ((n + 1 : ℕ) + 1) * (b ^ (n + 1) * (b - v)) := by push_cast; ring
  -- `(k u)² e^{-ku} ≤ 2`
  have hmax : (k * u) ^ 2 * b ^ k ≤ 2 := by
    have h2 : b ^ k = Real.exp (-(k * u)) := by
      rw [hb, ← Real.exp_natCast_mul]; congr 1; rw [hu]; ring
    have h3 : (k * u) ^ 2 / 2 ≤ Real.exp (k * u) := by
      have := Real.quadratic_le_exp_of_nonneg (x := k * u) (by positivity)
      have h4 : 0 ≤ k * u := by positivity
      linarith
    rw [h2, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  rw [hexp, abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ h0 hvb _))]
  refine (htel k).trans ?_
  have hk0 : (0 : ℝ) < k := by linarith
  have h5 : b ^ k * (b - v) ≤ 2 / k ^ 2 := by
    calc b ^ k * (b - v) ≤ b ^ k * u ^ 2 := by gcongr
      _ = (k * u) ^ 2 * b ^ k / k ^ 2 := by field_simp
      _ ≤ 2 / k ^ 2 := by gcongr
  have h6 : ((k : ℝ) + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  push_cast
  calc ((k : ℝ) + 1) * (b ^ k * (b - v)) ≤ (k + 1) * (2 / k ^ 2) := by gcongr
    _ ≤ _ := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

/-- `‖e^{-K(1 - V)} - V^K‖ ≤ 8/K` for `0 ≤ V ≤ 1`. -/
theorem norm_exp_sub_pow_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {V : A} (h0 : 0 ≤ V) (h1 : V ≤ 1) {K : ℕ} (hK : 2 ≤ K) :
    ‖NormedSpace.exp (((K : ℝ) : ℂ) • (V - 1)) - V ^ K‖ ≤ 8 / K := by
  have hsa : IsSelfAdjoint V := h0.isSelfAdjoint
  have h2 : ((K : ℝ) : ℂ) • (V - 1) = cfc (fun v : ℝ => K * (v - 1)) V := by
    rw [cfc_const_mul (K : ℝ) (fun v : ℝ => v - 1) V, cfc_sub (fun v : ℝ => v) (fun _ => 1) V,
      cfc_id' ℝ V, cfc_const_one ℝ V, Complex.coe_smul]
  have h3 : NormedSpace.exp (((K : ℝ) : ℂ) • (V - 1)) =
      cfc (fun v : ℝ => Real.exp (K * (v - 1))) V := by
    rw [h2, ← CFC.real_exp_eq_normedSpace_exp, ← cfc_comp' Real.exp (fun v : ℝ => K * (v - 1)) V]
  have h4 : V ^ K = cfc (fun v : ℝ => v ^ K) V := (cfc_pow_id (R := ℝ) V K).symm
  rw [h3, h4, ← cfc_sub _ _ V]
  refine norm_cfc_le (by positivity) fun v hv => ?_
  have hv0 : 0 ≤ v := spectrum_nonneg_of_nonneg h0 hv
  have hv1 : v ≤ 1 := by
    have := (le_algebraMap_iff_spectrum_le (r := (1 : ℝ)) (a := V)).1 (by simpa using h1) v hv
    exact this
  exact abs_exp_sub_pow_le hv0 hv1 hK

end Part8

/-! ## 9. The `L²` estimates -/

section Part9

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Discretization in time: `‖e^{-K(1 - T_s)} x - T_{Ks} x‖₂ ≤ (8/K) ‖x‖₂`. -/
theorem traceGauge_two_poisson_sub_le {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
    (hτ : IsNSFTrace M τ) {T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra}
    (hT : IsJXSemigroup M τ T) (s : ℝ≥0) {K : ℕ} (hK : 2 ≤ K) {x y : M.toStarSubalgebra}
    (hx : traceGauge τ 2 x < ∞)
    (hy : HasSum (fun m : ℕ => (Real.exp (-(K : ℝ)) * (K : ℝ) ^ m / m.factorial) • (⇑(T s))^[m] x)
      y) :
    traceGauge τ 2 (y - T (K * s) x) ≤ ENNReal.ofReal (8 / K) * traceGauge τ 2 x := by
  obtain ⟨U, hU, hUadd, hUs, hUn⟩ := semigroup_gns M τ T hτ hT
  let X : hτ.1.sqIntegrableSubmodule := ⟨x, traceGauge_two_lt_top_iff.1 hx⟩
  have hTK : ∀ m : ℕ, T (m * s) x = (⇑(T s))^[m] x := by
    intro m
    induction m with
    | zero => rw [Nat.cast_zero, zero_mul, hT.1]; rfl
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm, hT.2.1, LinearMap.comp_apply, ih,
        Function.iterate_succ_apply']
  have hit : ∀ m : ℕ, ∃ h : (⇑(T s))^[m] x ∈ hτ.1.sqIntegrableSubmodule,
      hτ.1.toGNS ⟨_, h⟩ = (U s ^ m) (hτ.1.toGNS X) := by
    intro m
    induction m with
    | zero => exact ⟨X.2, rfl⟩
    | succ m ih =>
      obtain ⟨h, h1⟩ := ih
      obtain ⟨h2, h3⟩ := hU s ⟨_, h⟩
      refine ⟨by rw [Function.iterate_succ_apply']; exact h2, ?_⟩
      rw [pow_succ']
      change _ = U s ((U s ^ m) (hτ.1.toGNS X))
      rw [← h1, h3]
      congr 1
      exact Subtype.ext (Function.iterate_succ_apply' _ _ _)
  have hV0 : 0 ≤ U s := by
    have h : U s = star (U (s / 2)) * U (s / 2) := by rw [hUs, ← hUadd, add_halves]
    rw [h]; exact star_mul_self_nonneg _
  have hV1 : U s ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hV0).1 (hUn s)
  obtain ⟨E, hE, -, -, -, hEsum⟩ := exp_smul_sub_one (U s)
  have hnorm : ‖E K - U s ^ K‖ ≤ 8 / K := by rw [hE]; exact norm_exp_sub_pow_le hV0 hV1 hK
  let c : ℕ → ℝ := fun m => Real.exp (-(K : ℝ)) * (K : ℝ) ^ m / m.factorial
  let Q : ℕ → (hτ.1.GNS →L[ℂ] hτ.1.GNS) := fun j =>
    ∑ m ∈ Finset.range j, (c m : ℂ) • U s ^ m - U s ^ K
  have hQ : Tendsto Q atTop (𝓝 (E K - U s ^ K)) := (hEsum K).tendsto_sum_nat.sub_const _
  have hpart : ∀ j, traceGauge τ 2 (∑ m ∈ Finset.range j, c m • (⇑(T s))^[m] x - T (K * s) x) ≤
      ‖Q j‖ₑ * traceGauge τ 2 x := by
    intro j
    let Z : ℕ → hτ.1.sqIntegrableSubmodule := fun m => ⟨(⇑(T s))^[m] x, (hit m).choose⟩
    have hZ : ∀ m, hτ.1.toGNS (Z m) = (U s ^ m) (hτ.1.toGNS X) := fun m => (hit m).choose_spec
    let W : hτ.1.sqIntegrableSubmodule := ∑ m ∈ Finset.range j, (c m : ℂ) • Z m - Z K
    have hW : (W : M.toStarSubalgebra) =
        ∑ m ∈ Finset.range j, c m • (⇑(T s))^[m] x - T (K * s) x := by
      rw [hTK]
      simp only [W, Z, Submodule.coe_sub, Submodule.coe_sum, Complex.coe_smul]
      exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ => rfl) rfl
    have hWG : hτ.1.toGNS W = Q j (hτ.1.toGNS X) := by
      simp only [W, Q, map_sub, map_sum, map_smul, hZ]
      change _ = (∑ m ∈ Finset.range j, (c m : ℂ) • U s ^ m) (hτ.1.toGNS X) -
        (U s ^ K) (hτ.1.toGNS X)
      congr 1
      exact (map_sum (ContinuousLinearMap.apply ℂ hτ.1.GNS (hτ.1.toGNS X))
        (fun m => (c m : ℂ) • U s ^ m) _).symm
    rw [← hW, traceGauge_two_eq hτ.1, hWG, show traceGauge τ 2 x = _ from traceGauge_two_eq hτ.1 X]
    exact (Q j).le_opENorm _
  have hB : Tendsto (fun j => ‖Q j‖ₑ * traceGauge τ 2 x) atTop
      (𝓝 (‖E K - U s ^ K‖ₑ * traceGauge τ 2 x)) :=
    ENNReal.Tendsto.mul_const hQ.eNorm (Or.inr hx.ne)
  refine (traceGauge_le_of_tendsto_norm hτ (by norm_num) hpart hB
    (hy.tendsto_sum_nat.sub_const _)).trans ?_
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- Dominated convergence for the Poisson weights. -/
theorem tendsto_poisson_tail (c : ℝ≥0) {D : ℝ≥0∞} (hD : D ≠ ∞) :
    Tendsto (fun j : ℕ => ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ) ^ m /
      m.factorial) * (((m : ℝ≥0∞) + 1) ^ 2 *
        if m ≤ j then ENNReal.ofReal (1 / ((j : ℝ) + 1)) else 1 + D)) atTop (𝓝 0) := by
  let μ : MeasureTheory.Measure ℕ := MeasureTheory.Measure.count
  let b : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ) ^ m / m.factorial) *
    (((m : ℝ≥0∞) + 1) ^ 2 * (1 + D))
  have hδ : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [ENNReal.ofReal_zero] at this
  have hδ1 : ∀ j : ℕ, ENNReal.ofReal (1 / ((j : ℝ) + 1)) ≤ 1 + D := fun j => by
    refine le_trans (ENNReal.ofReal_le_one.2 ?_) le_self_add
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hbfin : ∫⁻ m, b m ∂μ ≠ ∞ := by
    rw [MeasureTheory.lintegral_count]
    have h1 : ∀ m : ℕ, b m ≤ ENNReal.ofReal ((4 * (c : ℝ)) ^ m / m.factorial) * (1 + D) := by
      intro m
      simp only [b]
      rw [← mul_assoc]
      gcongr
      have h2 : ((m : ℝ≥0∞) + 1) ^ 2 = ENNReal.ofReal (((m : ℝ) + 1) ^ 2) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      rw [h2, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
      have h4 : ((m : ℝ) + 1) ^ 2 ≤ 4 ^ m := by
        calc ((m : ℝ) + 1) ^ 2 ≤ (2 ^ m) ^ 2 := by gcongr
          _ = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h5 : Real.exp (-(c : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
      calc Real.exp (-(c : ℝ)) * (c : ℝ) ^ m / m.factorial * ((m : ℝ) + 1) ^ 2
          ≤ 1 * (c : ℝ) ^ m / m.factorial * 4 ^ m := by gcongr
        _ = _ := by rw [mul_pow]; ring
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h1)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ (by finiteness)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
      (Real.summable_pow_div_factorial _)]
    exact ENNReal.ofReal_ne_top
  have h := MeasureTheory.tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun (j m : ℕ) => ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ) ^ m / m.factorial) *
      (((m : ℝ≥0∞) + 1) ^ 2 * if m ≤ j then ENNReal.ofReal (1 / ((j : ℝ) + 1)) else 1 + D))
    (f := fun _ => 0) b (fun _ => measurable_of_countable _)
    (fun j => Eventually.of_forall fun m => by
      simp only [b]
      gcongr
      split_ifs
      · exact hδ1 j
      · exact le_rfl) hbfin
    (Eventually.of_forall fun m => by
      have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp (-(c : ℝ)) *
        (c : ℝ) ^ m / m.factorial)) (ENNReal.Tendsto.const_mul (a := ((m : ℝ≥0∞) + 1) ^ 2) hδ
          (Or.inr (by finiteness))) (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero, mul_zero] at h1
      refine h1.congr' ((eventually_ge_atTop m).mono fun j hj => ?_)
      simp only [ite_eq_left hj])
  simpa only [μ, MeasureTheory.lintegral_count, MeasureTheory.lintegral_zero] using h

/-- The iterates of the finite model stay close to those of `Φ` in `L²`. -/
theorem corner_iterate_le {M N : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
    (hτ : IsNSFTrace M τ) {e : M.toStarSubalgebra} (he : IsStarProjection e)
    {w t : ℝ} (Φ : M.toStarSubalgebra →CP M.toStarSubalgebra) (hΦ1 : Φ 1 = 1)
    (hΦ2 : ∀ y, traceGauge τ 2 (Φ y) ≤ traceGauge τ 2 y)
    {R : N.toStarSubalgebra →CP N.toStarSubalgebra} (hR1 : R 1 = 1)
    {ρ : N.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra} {χ : N.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hρR : ∀ z, ρ (R z) = e * Φ (ρ z) * e + χ z • (e - e * Φ e * e))
    (hχR : ∀ z, ‖χ (R z)‖ ≤ ‖χ z‖ + ‖z‖ * t / w) (hw : 0 < w) (ht : 0 ≤ t)
    {x : M.toStarSubalgebra} {x' : N.toStarSubalgebra} (hx : ρ x' = e * x * e) (hχ : χ x' = 0)
    (hxx : ‖x'‖ ≤ ‖x‖) (k : ℕ) (Δ : ℝ≥0∞)
    (hΔ : ∀ m ≤ k, traceGauge τ 2 ((⇑Φ)^[m] x - e * (⇑Φ)^[m] x * e) ≤ Δ)
    (hΔ' : ENNReal.ofReal (‖x‖ * t / w) * traceGauge τ 2 e ≤ Δ) :
    traceGauge τ 2 ((⇑Φ)^[k] x - ρ ((⇑R)^[k] x')) ≤ ((k : ℝ≥0∞) + 1) ^ 2 * Δ := by
  have hRn : ∀ m : ℕ, ‖(⇑R)^[m] x'‖ ≤ ‖x‖ := by
    intro m
    induction m with
    | zero => exact hxx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (CompletelyPositiveMapClass.norm_map_le_of_map_one R hR1 _).trans ih
  have hχm : ∀ m : ℕ, ‖χ ((⇑R)^[m] x')‖ ≤ m * (‖x‖ * t / w) := by
    intro m
    induction m with
    | zero => simp [hχ]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine (hχR _).trans ?_
      have h1 : ‖(⇑R)^[m] x'‖ * t / w ≤ ‖x‖ * t / w := by gcongr; exact hRn m
      push_cast
      linarith
  have he1 : ‖e‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ he.nonneg).2 he.le_one
  have hΦe0 : 0 ≤ Φ e := (Φ.isNPositive 1).map_nonneg one_pos he.nonneg
  have hΦe1 : 0 ≤ 1 - Φ e := by
    have h := (Φ.isNPositive 1).map_nonneg one_pos (sub_nonneg.2 he.le_one)
    change 0 ≤ Φ (1 - e) at h
    rwa [map_sub, hΦ1] at h
  have hg : traceGauge τ 2 (e - e * Φ e * e) ≤ traceGauge τ 2 e := by
    have h1 : e - e * Φ e * e = e * (1 - Φ e) * e := by
      rw [mul_sub, mul_one, sub_mul, he.isIdempotentElem.eq]
    rw [h1]
    refine traceGauge_two_mul_le hτ.1 ?_ e
    have h2 : ‖1 - Φ e‖ ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ hΦe1).2 (sub_le_self _ hΦe0)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) he1).trans h2)
  induction k with
  | zero => simpa [hx] using hΔ 0 le_rfl
  | succ k ih =>
    have ih' := ih fun m hm => hΔ m (hm.trans k.le_succ)
    set y := (⇑Φ)^[k] x with hy
    set z := (⇑R)^[k] x' with hz
    have h0 : (⇑Φ)^[k + 1] x = Φ y := Function.iterate_succ_apply' _ _ _
    have h1 : (⇑Φ)^[k + 1] x - ρ ((⇑R)^[k + 1] x') =
        (Φ y - e * Φ y * e) + e * Φ (y - ρ z) * e - χ z • (e - e * Φ e * e) := by
      rw [h0, Function.iterate_succ_apply', hρR, map_sub, mul_sub, sub_mul]
      abel
    have h2 : traceGauge τ 2 (e * Φ (y - ρ z) * e) ≤ ((k : ℝ≥0∞) + 1) ^ 2 * Δ :=
      (traceGauge_conj_le hτ (by norm_num) he _).trans ((hΦ2 _).trans ih')
    have h3 : traceGauge τ 2 (χ z • (e - e * Φ e * e)) ≤ k * Δ := by
      rw [traceGauge_two_smul hτ.1]
      have h4 : ‖χ z‖ₑ ≤ k * ENNReal.ofReal (‖x‖ * t / w) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
        exact ENNReal.ofReal_le_ofReal (hχm k)
      calc _ ≤ (k * ENNReal.ofReal (‖x‖ * t / w)) * traceGauge τ 2 e := by gcongr
        _ = k * (ENNReal.ofReal (‖x‖ * t / w) * traceGauge τ 2 e) := mul_assoc _ _ _
        _ ≤ _ := by gcongr
    have h5 := hΔ (k + 1) le_rfl
    rw [h0] at h5
    rw [h1]
    refine (traceGauge_two_sub_le hτ.1 _ _).trans ?_
    calc _ ≤ (Δ + ((k : ℝ≥0∞) + 1) ^ 2 * Δ) + k * Δ := by
          gcongr
          exact (traceGauge_two_add_le hτ.1 _ _).trans (by gcongr)
      _ = (1 + ((k : ℝ≥0∞) + 1) ^ 2 + k) * Δ := by ring
      _ ≤ (1 + ((k : ℝ≥0∞) + 1) ^ 2 + k + (k + 2)) * Δ :=
          mul_le_mul' le_self_add le_rfl
      _ = _ := by push_cast; ring

end Part9

/-! ## 10. The sign bound -/

section Part10

set_option maxHeartbeats 1000000 in
/-- The sign bound for the semigroup `e^{-t(1 - T_s)/s}`, infinite trace. -/
theorem poisson_signSum_le {p C : ℝ≥0} (hp : 0 < p)
    (hfin : ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsNSFTrace M τ → τ 1 < ∞ → IsJXSemigroup M τ T → (∀ t, T t 1 = 1) →
      (∀ t, ∃ Φ : M.toStarSubalgebra →CP M.toStarSubalgebra, ∀ x, Φ x = T t x) →
      ∀ (k₀ : ℤ) (n : ℕ) (ε : Fin n → Bool) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
      traceGauge τ p (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) •
        (T (4 ^ (k₀ + i)) x - T (4 ^ (k₀ + i + 1)) x)) ≤ C * traceGauge τ p x)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞} (hτ : IsNSFTrace M τ)
    (hτ1 : τ 1 = ∞) (Φ : M.toStarSubalgebra →CP M.toStarSubalgebra) (hΦ1 : Φ 1 = 1)
    (hΦ2 : ∀ y, traceGauge τ 2 (Φ y) ≤ traceGauge τ 2 y)
    (hΦs : ∀ a b (ha : a ∈ domain τ) (hb : b ∈ domain τ),
      hτ.1.linearMap ⟨Φ a * b, hτ.1.mul_mem_domain_left _ hb⟩ =
        hτ.1.linearMap ⟨a * Φ b, hτ.1.mul_mem_domain_right _ ha⟩)
    (r : ℝ≥0) (k₀ : ℤ) (n : ℕ) (ε : Fin n → Bool) (x : M.toStarSubalgebra)
    (hx : traceGauge τ 2 x < ∞) (Y : ℤ → M.toStarSubalgebra)
    (hY : ∀ i : ℤ, HasSum (fun m : ℕ => (Real.exp (-(r * 4 ^ i : ℝ≥0)) *
      ((r * 4 ^ i : ℝ≥0) : ℝ) ^ m / m.factorial) • (⇑Φ)^[m] x) (Y i)) :
    traceGauge τ p (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) • (Y (k₀ + i) - Y (k₀ + i + 1))) ≤
      C * traceGauge τ p x := by
  have hit2 : ∀ m : ℕ, traceGauge τ 2 ((⇑Φ)^[m] x) ≤ traceGauge τ 2 x := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih => rw [Function.iterate_succ_apply']; exact (hΦ2 _).trans ih
  let D : ℝ≥0∞ := 2 * traceGauge τ 2 x
  have hD : D ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hx.ne
  -- the error at time `4 ^ i`
  let err : ℕ → ℤ → ℝ≥0∞ := fun j i => ∑' m : ℕ, ENNReal.ofReal
    (Real.exp (-((r * 4 ^ i : ℝ≥0) : ℝ)) * ((r * 4 ^ i : ℝ≥0) : ℝ) ^ m / m.factorial) *
      (((m : ℝ≥0∞) + 1) ^ 2 * if m ≤ j then ENNReal.ofReal (1 / ((j : ℝ) + 1)) else 1 + D)
  have herr : ∀ i, Tendsto (fun j => err j i) atTop (𝓝 0) := fun i => tendsto_poisson_tail _ hD
  -- the approximants
  have happ : ∀ j : ℕ, ∃ z : M.toStarSubalgebra, traceGauge τ p z ≤ C * traceGauge τ p x ∧
      traceGauge τ 2 (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) •
        (Y (k₀ + i) - Y (k₀ + i + 1)) - z) ≤
        ∑ i : Fin n, (err j (k₀ + i) + err j (k₀ + i + 1)) := by
    intro j
    set δ : ℝ≥0∞ := ENNReal.ofReal (1 / ((j : ℝ) + 1)) with hδ
    have hδ0 : 0 < δ := ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨e, he, heτ, hed⟩ := exists_projection hτ (j + 1) (fun m => (⇑Φ)^[m] x)
      (fun m => mem_sqIntegrable.1 (traceGauge_two_lt_top_iff.1 ((hit2 m).trans_lt hx)))
      (δ := δ ^ (2 : ℝ)) (ENNReal.rpow_pos hδ0 ENNReal.ofReal_ne_top)
    have hed' : ∀ m ≤ j, traceGauge τ 2 ((⇑Φ)^[m] x - e * (⇑Φ)^[m] x * e) ≤ δ := by
      intro m hm
      rw [traceGauge_two]
      exact (ENNReal.rpow_le_rpow (hed m (Nat.lt_succ_of_le hm)) (by norm_num)).trans_eq
        (ENNReal.rpow_rpow_inv two_ne_zero _)
    have he1 : e ≠ 1 := fun h => by rw [h, hτ1] at heτ; exact lt_irrefl _ heτ
    have heG : traceGauge τ 2 e ≠ ∞ := by
      refine (traceGauge_two_lt_top_iff.2 (mem_sqIntegrable.2 ?_)).ne
      rwa [he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq]
    set t := (τ e).toReal with ht
    have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
    set G := (traceGauge τ 2 e).toReal with hG
    have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
    let w : ℝ := t + 1 + ‖x‖ * t * G * (j + 1)
    have hw0 : 0 ≤ ‖x‖ * t * G * (j + 1) := by positivity
    have hw : 0 < w := by change 0 < t + 1 + _; linarith
    have hcoup : ENNReal.ofReal (‖x‖ * t / w) * traceGauge τ 2 e ≤ δ := by
      rw [← ENNReal.ofReal_toReal heG, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← hG, div_mul_eq_mul_div, div_le_div_iff₀ hw (by positivity)]
      change _ ≤ 1 * (t + 1 + ‖x‖ * t * G * (j + 1))
      linarith
    obtain ⟨N, φ, R, ρ, χ, hN, hφtr, hR1, hRs, hρn, hρp, hcomp, hρR, hχR⟩ :=
      exists_corner hτ he heτ he1 hw (by change t ≤ t + 1 + _; linarith) Φ hΦ1 hΦs
    obtain ⟨x', hx', hχ', hxn, hxp⟩ := hcomp x
    obtain ⟨S, hSJX, hS1, hSCP, hSsum⟩ := expSemigroup φ hφtr R hR1 hRs r
    let ρc : N.toStarSubalgebra →L[ℂ] M.toStarSubalgebra :=
      ρ.mkContinuous 1 fun y => by rw [one_mul]; exact hρn y
    -- errors
    have hE : ∀ i : ℤ, traceGauge τ 2 (Y i - ρ (S (4 ^ i) x')) ≤ err j i := by
      intro i
      have h1 := (hY i).sub ((hSsum (4 ^ i) x').mapL ρc)
      refine (traceGauge_two_le_tsum hτ h1).trans (tsum_le_tsum fun m => ?_)
      have h2 : ρc ((Real.exp (-((r * 4 ^ i : ℝ≥0) : ℝ)) * ((r * 4 ^ i : ℝ≥0) : ℝ) ^ m /
          m.factorial) • (⇑R)^[m] x') = (Real.exp (-((r * 4 ^ i : ℝ≥0) : ℝ)) *
            ((r * 4 ^ i : ℝ≥0) : ℝ) ^ m / m.factorial) • ρ ((⇑R)^[m] x') := by
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
        rfl
      have h0 : 0 ≤ Real.exp (-((r * 4 ^ i : ℝ≥0) : ℝ)) * ((r * 4 ^ i : ℝ≥0) : ℝ) ^ m /
          m.factorial := by positivity
      beta_reduce
      rw [h2, ← smul_sub, ← Complex.coe_smul, traceGauge_two_smul hτ.1, ← ofReal_norm,
        Complex.norm_real, Real.norm_of_nonneg h0]
      gcongr
      refine corner_iterate_le hτ he Φ hΦ1 hΦ2 hR1 hρR hχR hw ht0 hx' hχ' hxn m _ ?_ ?_
      · intro l hl
        split_ifs with hm
        · exact hed' l (hl.trans hm)
        · refine le_trans ?_ (le_add_self : D ≤ 1 + D)
          refine (traceGauge_two_sub_le hτ.1 _ _).trans ?_
          have h3 := (traceGauge_conj_le hτ (p := 2) (by norm_num) he ((⇑Φ)^[l] x)).trans (hit2 l)
          calc _ ≤ traceGauge τ 2 x + traceGauge τ 2 x := add_le_add (hit2 l) h3
            _ = D := (two_mul _).symm
      · refine hcoup.trans ?_
        split_ifs
        · exact le_rfl
        · refine le_trans (ENNReal.ofReal_le_one.2 ?_) le_self_add
          rw [div_le_one (by positivity)]
          linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    refine ⟨ρ (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) •
      (S (4 ^ (k₀ + i)) x' - S (4 ^ (k₀ + i + 1)) x')), ?_, ?_⟩
    · refine (hρp p hp _).trans ((hfin H N _ S hN ENNReal.ofReal_lt_top hSJX hS1 hSCP k₀ n ε x'
        ?_).trans ?_)
      · rw [traceGauge_two]
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
      · rw [hxp p hp]
        gcongr
        exact traceGauge_conj_le hτ hp he x
    · rw [map_sum, ← Finset.sum_sub_distrib]
      refine (traceGauge_two_sum_le hτ.1 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_smul, ← smul_sub, traceGauge_two_smul hτ.1]
      have h1 : ‖(if ε i then (1 : ℂ) else -1)‖ₑ = 1 := by split_ifs <;> simp
      rw [h1, one_mul, map_sub, sub_sub_sub_comm]
      exact (traceGauge_two_sub_le hτ.1 _ _).trans (add_le_add (hE _) (hE _))
  choose z hz hzE using happ
  refine traceGauge_le_of_tendsto hτ hp hz (tendsto_star_mul_self_of_traceGauge ?_)
  have h0 : Tendsto (fun j => ∑ i : Fin n, (err j (k₀ + i) + err j (k₀ + i + 1))) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      (herr (k₀ + i)).add (herr (k₀ + i + 1))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hzE

set_option maxHeartbeats 1000000 in
/-- **The sign bound for heat bands, semifinite trace, `p > 2`.** No dilation is assumed: the
semigroup is unital, symmetric and completely positive. -/
theorem heatBand_signSum_le_of_two_lt :
    ∀ p : ℝ≥0, 2 < p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsNSFTrace M τ → IsJXSemigroup M τ T → (∀ t, T t 1 = 1) →
      (∀ t, ∃ Φ : M.toStarSubalgebra →CP M.toStarSubalgebra, ∀ x, Φ x = T t x) →
      ∀ (k₀ : ℤ) (n : ℕ) (ε : Fin n → Bool) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
      traceGauge τ p (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) •
        (T (4 ^ (k₀ + i)) x - T (4 ^ (k₀ + i + 1)) x)) ≤ C * traceGauge τ p x := by
  intro p hp
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  obtain ⟨C, hC⟩ := heatBand_signSum_le_of_finite.{u} p (lt_trans (by norm_num) hp)
  refine ⟨C, fun H _ _ _ M τ T hτ hT hT1 hCP k₀ n ε x hx => ?_⟩
  rcases eq_or_ne (τ 1) ∞ with hτ1 | hτ1
  swap
  · exact hC H M τ T hτ hτ1.lt_top hT hT1 hCP k₀ n ε x hx
  choose Φ hΦ using hCP
  obtain ⟨U, hU, hUadd, hUs, hUn⟩ := semigroup_gns M τ T hτ hT
  -- `T_t` is a contraction of `L²`
  have hT2 : ∀ t y, traceGauge τ 2 (T t y) ≤ traceGauge τ 2 y := by
    intro t y
    rcases eq_or_ne (traceGauge τ 2 y) ∞ with hy | hy
    · rw [hy]; exact le_top
    let y' : hτ.1.sqIntegrableSubmodule := ⟨y, traceGauge_two_lt_top_iff.1 hy.lt_top⟩
    obtain ⟨h, h1⟩ := hU t y'
    rw [show traceGauge τ 2 y = _ from traceGauge_two_eq hτ.1 y',
      show traceGauge τ 2 (T t y) = _ from traceGauge_two_eq hτ.1 ⟨_, h⟩, ← h1,
      ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (((U t).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hUn t)))
  -- symmetry on the domain of the trace
  have hTs : ∀ t a b (ha : a ∈ domain τ) (hb : b ∈ domain τ),
      hτ.1.linearMap ⟨Φ t a * b, hτ.1.mul_mem_domain_left _ hb⟩ =
        hτ.1.linearMap ⟨a * Φ t b, hτ.1.mul_mem_domain_right _ ha⟩ := by
    intro t a b ha hb
    let a' : hτ.1.sqIntegrableSubmodule :=
      ⟨star a, hτ.1.domain_subset_sqIntegrable (star_mem_domain ha)⟩
    let b' : hτ.1.sqIntegrableSubmodule := ⟨b, hτ.1.domain_subset_sqIntegrable hb⟩
    obtain ⟨h1, h2⟩ := hU t a'
    obtain ⟨h3, h4⟩ := hU t b'
    have h5 : ⟪U t (hτ.1.toGNS a'), hτ.1.toGNS b'⟫_ℂ = ⟪hτ.1.toGNS a', U t (hτ.1.toGNS b')⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hUs]
    rw [h2, h4, hτ.1.inner_toGNS, hτ.1.inner_toGNS, hτ.1.bitrace_apply, hτ.1.bitrace_apply] at h5
    have h6 : star (T t (star a)) = Φ t a := by
      rw [← hΦ, ((Φ t).isNPositive 1).map_star one_pos a |> fun h =>
        (show Φ t (star a) = star (Φ t a) from h), star_star]
    refine Eq.trans ?_ (h5.trans ?_)
    · refine congrArg _ (Subtype.ext ?_)
      change Φ t a * b = star (T t (star a)) * b
      rw [h6]
    · refine congrArg _ (Subtype.ext ?_)
      change star (star a) * T t b = a * Φ t b
      rw [star_star, hΦ]
  have hTfun : ∀ s, (⇑(Φ s) : M.toStarSubalgebra → M.toStarSubalgebra) = ⇑(T s) := fun s =>
    funext (hΦ s)
  -- time steps `4 ^ k₀ / 4 ^ (l + 1)`
  let s : ℕ → ℝ≥0 := fun l => 4 ^ k₀ / 4 ^ (l + 1)
  have hs0 : ∀ l, s l ≠ 0 := fun l => by positivity
  have hE : ∀ l : ℕ, ∃ Y : ℤ → M.toStarSubalgebra, ∀ i : ℤ,
      HasSum (fun m : ℕ => (Real.exp (-((s l)⁻¹ * 4 ^ i : ℝ≥0)) *
        (((s l)⁻¹ * 4 ^ i : ℝ≥0) : ℝ) ^ m / m.factorial) • (⇑(Φ (s l)))^[m] x) (Y i) := by
    intro l
    obtain ⟨E, -, -, -, -, hEsum⟩ := exists_cpExp (Φ (s l)) ((hΦ _ 1).trans (hT1 _))
    exact ⟨fun i => E ((s l)⁻¹ * 4 ^ i) x, fun i => hEsum _ x⟩
  choose Y hY using hE
  have hstep : ∀ l : ℕ, traceGauge τ p (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) •
      (Y l (k₀ + i) - Y l (k₀ + i + 1))) ≤ C * traceGauge τ p x := fun l =>
    poisson_signSum_le hp0 hC hτ hτ1 (Φ (s l)) ((hΦ _ 1).trans (hT1 _))
      (fun y => by rw [hΦ]; exact hT2 _ y) (hTs _) _ k₀ n ε x hx (Y l) (hY l)
  -- `Y l → T` in `L²`
  have hdisc : ∀ (l i : ℕ), traceGauge τ 2 (T (4 ^ (k₀ + i)) x - Y l (k₀ + i)) ≤
      ENNReal.ofReal (8 / 4 ^ l) * traceGauge τ 2 x := by
    intro l i
    let K : ℕ := 4 ^ (l + 1 + i)
    have hKs : (s l)⁻¹ * 4 ^ (k₀ + i) = (K : ℝ≥0) := by
      simp only [s, K]
      rw [zpow_add₀ (by norm_num), zpow_natCast, pow_add]
      push_cast
      field_simp
      ring
    have hK4 : 4 ^ l ≤ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hK2 : 2 ≤ K := by
      calc 2 ≤ 4 ^ 1 := by norm_num
        _ ≤ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 := hY l (k₀ + i)
    rw [hKs, hTfun] at h1
    have h2 := traceGauge_two_poisson_sub_le hτ hT (s l) hK2 hx (by simpa using h1)
    have h3 : (K : ℝ≥0) * s l = 4 ^ (k₀ + i) := by
      rw [← hKs, mul_comm, ← mul_assoc, mul_inv_cancel₀ (hs0 l), one_mul]
    rw [h3] at h2
    rw [← traceGauge_neg, neg_sub]
    refine h2.trans ?_
    gcongr
    exact_mod_cast hK4
  refine traceGauge_le_of_tendsto hτ hp0 hstep (tendsto_star_mul_self_of_traceGauge ?_)
  have hbound : ∀ l : ℕ, traceGauge τ 2 (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) •
      (T (4 ^ (k₀ + i)) x - T (4 ^ (k₀ + i + 1)) x) -
      ∑ i : Fin n, (if ε i then (1 : ℂ) else -1) • (Y l (k₀ + i) - Y l (k₀ + i + 1))) ≤
      ∑ _i : Fin n, (ENNReal.ofReal (8 / 4 ^ l) * traceGauge τ 2 x +
        ENNReal.ofReal (8 / 4 ^ l) * traceGauge τ 2 x) := by
    intro l
    rw [← Finset.sum_sub_distrib]
    refine (traceGauge_two_sum_le hτ.1 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← smul_sub, traceGauge_two_smul hτ.1]
    have h1 : ‖(if ε i then (1 : ℂ) else -1)‖ₑ = 1 := by split_ifs <;> simp
    rw [h1, one_mul, sub_sub_sub_comm]
    have h2 := hdisc l (i + 1)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at h2
    exact (traceGauge_two_sub_le hτ.1 _ _).trans (add_le_add (hdisc l i) h2)
  have hlim : Tendsto (fun l : ℕ => ENNReal.ofReal (8 / 4 ^ l) * traceGauge τ 2 x) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun l : ℕ => (8 : ℝ) / 4 ^ l) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have h2 := ENNReal.Tendsto.mul_const (b := traceGauge τ 2 x) (ENNReal.tendsto_ofReal h1)
      (Or.inr hx.ne)
    rwa [ENNReal.ofReal_zero, zero_mul] at h2
  have h0 : Tendsto (fun l : ℕ => ∑ _i : Fin n, (ENNReal.ofReal (8 / 4 ^ l) * traceGauge τ 2 x +
      ENNReal.ofReal (8 / 4 ^ l) * traceGauge τ 2 x)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun _ _ => hlim.add hlim
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hbound

end Part10

end GSSpectral.Operator
