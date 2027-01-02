import GSSpectral.Operator.SignBound
import TauCeti.Analysis.VonNeumannAlgebra.SpatialTensor

/-!
# The `L^p` bound from a size condition on the kernel

No Mikhlin calculus and no Cauchy-Schwarz hypothesis for correlations. The operator `S` has the
kernel `K (g ⊗ f) = τ(g · S f)` on the algebraic tensor square of `L² ∩ M` (`IsKernel`).

* `existsUnique_kernel`, `kernel_eq_of_smooth`, `kernel_adjoint`: the quantisation principle;
* `oneScale_of_rings`: the one-scale bound, by Cauchy-Schwarz in each ring of the kernel;
* `heatBand_kernel_of_two_lt`, `heatBand_kernel_of_lt_two`: the main theorems.
-/

open scoped ENNReal NNReal ComplexOrder CStarAlgebra TensorProduct InnerProductSpace ComplexConjugate
open TauCeti UniformSpace

namespace GSSpectral.Operator

universe u

section Kernel

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}

/-- `K` is the kernel of `S`: `K (g ⊗ f) = τ(g · S f)`, with `g` the output leg. -/
def IsKernel (hτ : IsTrace τ) (S : M.toStarSubalgebra → M.toStarSubalgebra)
    (K : hτ.sqIntegrableSubmodule ⊗[ℂ] hτ.sqIntegrableSubmodule →ₗ[ℂ] ℂ) : Prop :=
  ∀ g f : hτ.sqIntegrableSubmodule, ∃ h : (g : M.toStarSubalgebra) * S f ∈ domain τ,
    K (g ⊗ₜ f) = hτ.linearMap ⟨_, h⟩

/-- `x` is smooth for `D`: all powers of `D` apply to `x`. -/
def IsSmooth (hτ : IsTrace τ) (D : hτ.GNS →ₗ.[ℂ] hτ.GNS) (x : hτ.sqIntegrableSubmodule) : Prop :=
  ∃ ξ : ℕ → hτ.GNS, ξ 0 = hτ.toGNS x ∧ ∀ k, (ξ k, ξ (k + 1)) ∈ D.graph

/-- The vector `c ⊗ z` of `L²(M) ⊗ L²(M)`. -/
noncomputable def pairVec (hτ : IsTrace τ) (c z : hτ.sqIntegrableSubmodule) :
    Completion (hτ.GNS ⊗[ℂ] hτ.GNS) :=
  ((hτ.toGNS c ⊗ₜ[ℂ] hτ.toGNS z : hτ.GNS ⊗[ℂ] hτ.GNS) : Completion (hτ.GNS ⊗[ℂ] hτ.GNS))

/-- The heat kernel at time `r²` dominates `r⁻ⁿ P r`. For functions on `ℝⁿ`, `P r` is the cut-off to
`|x - y| ≤ r`. For matrix-valued functions it also multiplies the values, `c ⊗ z ↦ z(x) c(y)`: the
right side vanishes when `z(x) c(y) = 0`. -/
def HeatDominatesBands (hτ : IsTrace τ)
    (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (n C₁ : ℝ≥0)
    (P : ℝ≥0 → Completion (hτ.GNS ⊗[ℂ] hτ.GNS) →L[ℂ] Completion (hτ.GNS ⊗[ℂ] hτ.GNS)) : Prop :=
  ∀ r, 0 < r → ∀ c z : hτ.sqIntegrableSubmodule, 0 ≤ (c : M.toStarSubalgebra) →
    ‖P r (pairVec hτ c z)‖ₑ ^ 2 ≤ C₁ * (r : ℝ≥0∞) ^ (n : ℝ) *
      τ (CFC.sqrt (star (z : M.toStarSubalgebra) * z) * T (r ^ 2) ((c : M.toStarSubalgebra) ^ 2) *
        CFC.sqrt (star (z : M.toStarSubalgebra) * z))

/-- The kernel `K` is a sum of pieces `R i` of size `β i` inside `P (r i)`, measured from both
sides, with `∑ rᵢ^{n/2} βᵢ ≤ B`. -/
def HasRings (hτ : IsTrace τ) (n B : ℝ≥0)
    (P : ℝ≥0 → Completion (hτ.GNS ⊗[ℂ] hτ.GNS) →L[ℂ] Completion (hτ.GNS ⊗[ℂ] hτ.GNS))
    (K : hτ.sqIntegrableSubmodule ⊗[ℂ] hτ.sqIntegrableSubmodule →ₗ[ℂ] ℂ) : Prop :=
  ∃ (r β : ℕ → ℝ≥0) (R : ℕ → hτ.sqIntegrableSubmodule ⊗[ℂ] hτ.sqIntegrableSubmodule →ₗ[ℂ] ℂ),
    (∀ i, 0 < r i) ∧ ∑' i, (r i : ℝ≥0∞) ^ (n / 2 : ℝ) * β i ≤ B ∧
    (∀ g f, HasSum (fun i => R i (g ⊗ₜ f)) (K (g ⊗ₜ f))) ∧
    ∀ (i : ℕ) (w c z z' g g' : hτ.sqIntegrableSubmodule), 0 ≤ (c : M.toStarSubalgebra) →
      (z' : M.toStarSubalgebra) = star (z : M.toStarSubalgebra) →
      (g : M.toStarSubalgebra) = c * star (w : M.toStarSubalgebra) →
      (g' : M.toStarSubalgebra) = w * c →
      ‖R i (g ⊗ₜ z)‖ₑ ≤ β i * ‖hτ.toGNS w‖ₑ * ‖P (r i) (pairVec hτ c z)‖ₑ ∧
      ‖R i (g' ⊗ₜ z')‖ₑ ≤ β i * ‖hτ.toGNS w‖ₑ * ‖P (r i) (pairVec hτ c z)‖ₑ

/-- Every operator that maps `L² ∩ M` to itself has exactly one kernel. -/
theorem existsUnique_kernel (hτ : IsTrace τ) (S : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
    (hS : ∀ z, traceGauge τ 2 z < ∞ → traceGauge τ 2 (S z) < ∞) :
    ∃! K, IsKernel hτ S K := by
  have hL2 : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ ↔ x ∈ sqIntegrable τ := fun x => by
    rw [traceGauge_lt_top_iff (by norm_num), powIntegrable_two]
  have hmem : ∀ g f : hτ.sqIntegrableSubmodule, (g : M.toStarSubalgebra) * S f ∈ domain τ :=
    fun g f => by
      have h := hτ.star_mul_mem_domain ((hL2 _).1 (hS f ((hL2 _).2 (hτ.coe_mem_sqIntegrable f))))
        (hτ.star_mem_sqIntegrable (hτ.coe_mem_sqIntegrable g))
      rwa [star_star] at h
  refine ⟨TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun g f : hτ.sqIntegrableSubmodule => hτ.linearMap ⟨_, hmem g f⟩) ?_ ?_ ?_ ?_),
    fun g f => ⟨hmem g f, rfl⟩,fun K hK => TensorProduct.ext' fun g f => ?_⟩
  · intro g g' f
    rw [← map_add]
    exact congrArg _ (Subtype.ext (by simp [add_mul]))
  · intro c g f
    rw [← map_smul]
    exact congrArg _ (Subtype.ext (by simp))
  · intro g f f'
    rw [← map_add]
    exact congrArg _ (Subtype.ext (by simp [mul_add]))
  · intro c g f
    rw [← map_smul]
    exact congrArg _ (Subtype.ext (by simp))
  · obtain ⟨h, hh⟩ := hK g f
    simp [hh]

/-- The kernel of an `L²`-bounded operator is determined by its values on smooth elements. -/
theorem kernel_eq_of_smooth (hτ : IsTrace τ) (D : hτ.GNS →ₗ.[ℂ] hτ.GNS)
    (hD : Dense {ξ | ∃ x, IsSmooth hτ D x ∧ hτ.toGNS x = ξ})
    (S₁ S₂ : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (Q : ℝ≥0)
    (h₁ : ∀ z, traceGauge τ 2 z < ∞ → traceGauge τ 2 (S₁ z) ≤ Q * traceGauge τ 2 z)
    (h₂ : ∀ z, traceGauge τ 2 z < ∞ → traceGauge τ 2 (S₂ z) ≤ Q * traceGauge τ 2 z)
    (K₁ K₂ : hτ.sqIntegrableSubmodule ⊗[ℂ] hτ.sqIntegrableSubmodule →ₗ[ℂ] ℂ)
    (hK₁ : IsKernel hτ S₁ K₁) (hK₂ : IsKernel hτ S₂ K₂)
    (h : ∀ g f, IsSmooth hτ D g → IsSmooth hτ D f → K₁ (g ⊗ₜ f) = K₂ (g ⊗ₜ f)) : K₁ = K₂ := by
  have hL2 : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ ↔ x ∈ sqIntegrable τ := fun x => by
    rw [traceGauge_lt_top_iff (by norm_num), powIntegrable_two]
  have hnorm : ∀ x : hτ.sqIntegrableSubmodule,
      ‖hτ.toGNS x‖ = (traceGauge τ 2 (x : M.toStarSubalgebra)).toReal := fun x => by
    rw [← Real.sqrt_sq (norm_nonneg (hτ.toGNS x)), hτ.norm_toGNS_sq, traceGauge_two,
      ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, one_div]
  -- `|τ(g · S f)| ≤ Q ‖g‖₂ ‖f‖₂`
  have hbd : ∀ S : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra,
      (∀ z, traceGauge τ 2 z < ∞ → traceGauge τ 2 (S z) ≤ Q * traceGauge τ 2 z) →
      ∀ K, IsKernel hτ S K → ∀ g f, ‖K (g ⊗ₜ f)‖ ≤ Q * ‖hτ.toGNS g‖ * ‖hτ.toGNS f‖ := by
    intro S hS K hK g f
    obtain ⟨hd, hKv⟩ := hK g f
    have hf := (hL2 _).2 (hτ.coe_mem_sqIntegrable f)
    have hSf : S f ∈ sqIntegrable τ :=
      (hL2 _).1 ((hS f hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf))
    have hg := hτ.star_mem_sqIntegrable (hτ.coe_mem_sqIntegrable g)
    have h1 : K (g ⊗ₜ f) = ⟪hτ.toGNS ⟨_, hg⟩, hτ.toGNS ⟨_, hSf⟩⟫_ℂ := by
      rw [hKv, hτ.inner_toGNS, hτ.bitrace_apply]
      exact congrArg _ (Subtype.ext (by simp))
    have h2 : ‖hτ.toGNS ⟨_, hg⟩‖ = ‖hτ.toGNS g‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hτ.norm_toGNS_sq, hτ.norm_toGNS_sq]
      exact congrArg _ (hτ.map_star_star_mul_star _)
    have h3 : ‖hτ.toGNS ⟨_, hSf⟩‖ ≤ Q * ‖hτ.toGNS f‖ := by
      rw [hnorm, hnorm, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.coe_lt_top hf).ne (hS f hf)
    calc ‖K (g ⊗ₜ f)‖ ≤ ‖hτ.toGNS ⟨_, hg⟩‖ * ‖hτ.toGNS ⟨_, hSf⟩‖ := by
          rw [h1]; exact norm_inner_le_norm _ _
      _ ≤ ‖hτ.toGNS g‖ * (Q * ‖hτ.toGNS f‖) := by rw [h2]; gcongr
      _ = _ := by ring
  -- a functional bounded in the `L²` norm that vanishes on smooth elements is zero
  have hzero : ∀ (φ : hτ.sqIntegrableSubmodule →ₗ[ℂ] ℂ) (c : ℝ), 0 ≤ c →
      (∀ g, ‖φ g‖ ≤ c * ‖hτ.toGNS g‖) → (∀ g, IsSmooth hτ D g → φ g = 0) → ∀ g, φ g = 0 := by
    intro φ c hc hφ h0 g
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := hD.exists_dist_lt (hτ.toGNS g)
      (show 0 < ε / (c + 1) by positivity)
    rw [dist_eq_norm, ← map_sub] at hlt
    calc ‖φ g‖ = ‖φ (g - x)‖ := by rw [map_sub, h0 x hx, sub_zero]
      _ ≤ c * ‖hτ.toGNS (g - x)‖ := hφ _
      _ ≤ (c + 1) * (ε / (c + 1)) := by gcongr; linarith
      _ = 0 + ε := by field_simp; ring
  have hF : ∀ g f, ‖(K₁ - K₂) (g ⊗ₜ f)‖ ≤ 2 * Q * ‖hτ.toGNS g‖ * ‖hτ.toGNS f‖ := fun g f => by
    rw [LinearMap.sub_apply]
    linarith [norm_sub_le (K₁ (g ⊗ₜ f)) (K₂ (g ⊗ₜ f)), hbd S₁ h₁ K₁ hK₁ g f, hbd S₂ h₂ K₂ hK₂ g f]
  have hsm : ∀ f, IsSmooth hτ D f → ∀ g, (K₁ - K₂) (g ⊗ₜ f) = 0 := fun f hf =>
    hzero ((K₁ - K₂) ∘ₗ (TensorProduct.mk ℂ _ _).flip f) (2 * Q * ‖hτ.toGNS f‖) (by positivity)
      (fun g => (hF g f).trans_eq (by ring)) fun g hg => by simp [h g f hg hf]
  refine TensorProduct.ext' fun g f => sub_eq_zero.1 ?_
  exact hzero ((K₁ - K₂) ∘ₗ TensorProduct.mk ℂ _ _ g) (2 * Q * ‖hτ.toGNS g‖) (by positivity)
    (fun f => hF g f) (fun f hf => hsm f hf g) f

/-- The kernel of the adjoint `S'` of `S`: `K' (f ⊗ g) = conj (K (g* ⊗ f*))`. -/
theorem kernel_adjoint (hτ : IsTrace τ) (S S' : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
    (hS : ∀ x y, traceGauge τ 2 x < ∞ → traceGauge τ 2 y < ∞ →
        ∀ (h : star y * S x ∈ domain τ) (h' : star (S' y) * x ∈ domain τ),
        hτ.linearMap ⟨_, h⟩ = hτ.linearMap ⟨_, h'⟩)
    (K K' : hτ.sqIntegrableSubmodule ⊗[ℂ] hτ.sqIntegrableSubmodule →ₗ[ℂ] ℂ)
    (hK : IsKernel hτ S K) (hK' : IsKernel hτ S' K') (f g f' g' : hτ.sqIntegrableSubmodule)
    (hf : (f' : M.toStarSubalgebra) = star (f : M.toStarSubalgebra))
    (hg : (g' : M.toStarSubalgebra) = star (g : M.toStarSubalgebra)) :
    K' (f ⊗ₜ g) = conj (K (g' ⊗ₜ f')) := by
  have hL2 : ∀ x : hτ.sqIntegrableSubmodule, traceGauge τ 2 (x : M.toStarSubalgebra) < ∞ :=
    fun x => by
      rw [traceGauge_lt_top_iff (by norm_num), powIntegrable_two]
      exact hτ.coe_mem_sqIntegrable x
  obtain ⟨h, hKv⟩ := hK g' f'
  obtain ⟨h', hKv'⟩ := hK' f g
  have h1 : star (g : M.toStarSubalgebra) * S f' ∈ domain τ := by rwa [← hg]
  have e : star (star (S' g) * (f' : M.toStarSubalgebra)) = f * S' g := by
    rw [hf, star_mul, star_star, star_star]
  have h2 : star (S' g) * (f' : M.toStarSubalgebra) ∈ domain τ := by
    have := star_mem_domain h'
    rwa [← e, star_star] at this
  have h3 := hS f' g (hL2 _) (hL2 _) h1 h2
  have h4 := hτ.linearMap_star ⟨_, h2⟩
  rw [hKv, hKv']
  simp only [hg]
  rw [h3, ← h4]
  exact congrArg _ (Subtype.ext e.symm)

set_option maxHeartbeats 1000000 in
-- one long proof: the same estimate for columns and for rows
/-- **One scale.** Column and row bounds from the size of the kernel: Cauchy-Schwarz in each ring,
then domination by the heat kernel. -/
theorem oneScale_of_rings (hτ : IsNSFTrace M τ)
    (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (n C₁ B : ℝ≥0)
    (P : ℝ≥0 → Completion (hτ.1.GNS ⊗[ℂ] hτ.1.GNS) →L[ℂ] Completion (hτ.1.GNS ⊗[ℂ] hτ.1.GNS))
    (S : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
    (K : hτ.1.sqIntegrableSubmodule ⊗[ℂ] hτ.1.sqIntegrableSubmodule →ₗ[ℂ] ℂ)
    (hS : ∀ z, traceGauge τ 2 z < ∞ → traceGauge τ 2 (S z) < ∞) (hK : IsKernel hτ.1 S K)
    (hP : HeatDominatesBands hτ.1 T n C₁ P) (hR : HasRings hτ.1 n B P K)
    (z b : M.toStarSubalgebra) (hz : traceGauge τ 2 z < ∞) (hb : 0 ≤ b) (hbτ : τ b < ∞) :
    τ (CFC.sqrt b * (star (S z) * S z) * CFC.sqrt b) ≤ (NNReal.sqrt C₁ * B : ℝ≥0) ^ 2 *
        ⨆ t, τ (CFC.sqrt (star z * z) * T t b * CFC.sqrt (star z * z)) ∧
    τ (CFC.sqrt b * (S z * star (S z)) * CFC.sqrt b) ≤ (NNReal.sqrt C₁ * B : ℝ≥0) ^ 2 *
        ⨆ t, τ (CFC.sqrt (z * star z) * T t b * CFC.sqrt (z * star z)) := by
  have hL2 : ∀ x : M.toStarSubalgebra, traceGauge τ 2 x < ∞ ↔ x ∈ sqIntegrable τ := fun x => by
    rw [traceGauge_lt_top_iff (by norm_num), powIntegrable_two]
  obtain ⟨r, β, R, hr, hβ, hsum, hring⟩ := hR
  -- `c = √b`
  have hcs : star (CFC.sqrt b) = CFC.sqrt b := (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq
  have hcc : CFC.sqrt b * CFC.sqrt b = b := CFC.sqrt_mul_sqrt_self b hb
  have hcL : CFC.sqrt b ∈ sqIntegrable τ := by rwa [mem_sqIntegrable, hcs, hcc]
  have hzL : z ∈ sqIntegrable τ := (hL2 _).1 hz
  have hSL : S z ∈ sqIntegrable τ := (hL2 _).1 (hS z hz)
  let c : hτ.1.sqIntegrableSubmodule := ⟨CFC.sqrt b, hcL⟩
  have hnorm : ∀ w : hτ.1.sqIntegrableSubmodule,
      ‖hτ.1.toGNS w‖ₑ ^ 2 = τ (star (w : M.toStarSubalgebra) * w) := fun w => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hτ.1.norm_toGNS_sq,
      ENNReal.ofReal_toReal (show _ < ∞ from hτ.1.coe_mem_sqIntegrable w).ne]
  -- sum over the rings, domination by the heat kernel, division by `‖w‖₂`
  have hcore : ∀ (w v : hτ.1.sqIntegrableSubmodule) (a : ℕ → ℂ),
      HasSum a (⟪hτ.1.toGNS w, hτ.1.toGNS w⟫_ℂ) →
      (∀ i, ‖a i‖ₑ ≤ β i * ‖hτ.1.toGNS w‖ₑ * ‖P (r i) (pairVec hτ.1 c v)‖ₑ) →
      τ (star (w : M.toStarSubalgebra) * w) ≤ (NNReal.sqrt C₁ * B : ℝ≥0) ^ 2 *
        ⨆ t, τ (CFC.sqrt (star (v : M.toStarSubalgebra) * v) * T t b *
          CFC.sqrt (star (v : M.toStarSubalgebra) * v)) := by
    intro w v a ha hai
    set X := ⨆ t, τ (CFC.sqrt (star (v : M.toStarSubalgebra) * v) * T t b *
      CFC.sqrt (star (v : M.toStarSubalgebra) * v)) with hX
    set W := ‖hτ.1.toGNS w‖ₑ with hW
    have hPX : ∀ i, ‖P (r i) (pairVec hτ.1 c v)‖ₑ ≤
        (r i : ℝ≥0∞) ^ (n / 2 : ℝ) * (NNReal.sqrt C₁ * X ^ (2⁻¹ : ℝ)) := fun i => by
      rw [← ENNReal.rpow_le_rpow_iff two_pos, ENNReal.rpow_two]
      refine (hP (r i) (hr i) c v (CFC.sqrt_nonneg b)).trans ?_
      have e1 : ((c : M.toStarSubalgebra)) ^ 2 = b := by rw [sq]; exact hcc
      rw [e1, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, div_mul_cancel₀ _ two_ne_zero,
        inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_two, ← ENNReal.coe_pow,
        NNReal.sq_sqrt, mul_comm (C₁ : ℝ≥0∞), mul_assoc]
      gcongr
      exact le_iSup (fun t => τ (CFC.sqrt (star (v : M.toStarSubalgebra) * v) * T t b *
        CFC.sqrt (star (v : M.toStarSubalgebra) * v))) _
    have hWW : W * W ≤ W * ((NNReal.sqrt C₁ * B : ℝ≥0) * X ^ (2⁻¹ : ℝ)) := by
      calc W * W = ‖⟪hτ.1.toGNS w, hτ.1.toGNS w⟫_ℂ‖ₑ := by
            rw [← ofReal_norm, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm,
              ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
        _ ≤ ∑' i, ‖a i‖ₑ := by rw [← ha.tsum_eq]; exact eNorm_tsum_le_tsum_eNorm
        _ ≤ ∑' i, (r i : ℝ≥0∞) ^ (n / 2 : ℝ) * β i * (W * (NNReal.sqrt C₁ * X ^ (2⁻¹ : ℝ))) := by
            refine tsum_le_tsum fun i => (hai i).trans ?_
            calc _ ≤ β i * W * ((r i : ℝ≥0∞) ^ (n / 2 : ℝ) *
                  (NNReal.sqrt C₁ * X ^ (2⁻¹ : ℝ))) := by gcongr; exact hPX i
              _ = _ := by ring
        _ ≤ B * (W * (NNReal.sqrt C₁ * X ^ (2⁻¹ : ℝ))) := by
            rw [ENNReal.tsum_mul_right]; gcongr
        _ = _ := by rw [ENNReal.coe_mul]; ring
    have hWle : W ≤ (NNReal.sqrt C₁ * B : ℝ≥0) * X ^ (2⁻¹ : ℝ) := by
      rcases eq_or_ne W 0 with h0 | h0
      · rw [h0]; exact zero_le
      · exact (ENNReal.mul_le_mul_iff_right h0 eNorm_ne_top).1 hWW
    calc τ (star (w : M.toStarSubalgebra) * w) = W ^ 2 := (hnorm w).symm
      _ ≤ ((NNReal.sqrt C₁ * B : ℝ≥0) * X ^ (2⁻¹ : ℝ)) ^ 2 := by gcongr
      _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_two (X ^ _), ← ENNReal.rpow_mul,
          inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  constructor
  · -- columns: `w = (S z) c`, `‖w‖₂² = τ(c w* · S z)`
    let w : hτ.1.sqIntegrableSubmodule := ⟨S z * CFC.sqrt b, hτ.1.mul_mem_sqIntegrable_right _ hSL⟩
    let v : hτ.1.sqIntegrableSubmodule := ⟨z, hzL⟩
    let v' : hτ.1.sqIntegrableSubmodule := ⟨star z, hτ.1.star_mem_sqIntegrable hzL⟩
    let g : hτ.1.sqIntegrableSubmodule := ⟨CFC.sqrt b * star (S z * CFC.sqrt b),
      hτ.1.mul_mem_sqIntegrable_left _ (hτ.1.star_mem_sqIntegrable w.2)⟩
    let g' : hτ.1.sqIntegrableSubmodule := ⟨S z * CFC.sqrt b * CFC.sqrt b,
      hτ.1.mul_mem_sqIntegrable_right _ w.2⟩
    have hKw : K (g ⊗ₜ v) = ⟪hτ.1.toGNS w, hτ.1.toGNS w⟫_ℂ := by
      obtain ⟨h, hKv⟩ := hK g v
      have h1 := hτ.1.linearMap_mul_comm (hτ.1.star_mul_mem_domain hSL w.2) (CFC.sqrt b)
      rw [hKv, hτ.1.inner_toGNS, hτ.1.bitrace_apply]
      refine (congrArg _ (Subtype.ext ?_)).trans (h1.symm.trans (congrArg _ (Subtype.ext ?_)))
      · exact mul_assoc _ _ _
      · exact mul_assoc _ _ _
    have h := hcore w v _ (hKw ▸ hsum g v) fun i =>
      (hring i w c v v' g g' (CFC.sqrt_nonneg b) rfl rfl rfl).1
    have e : star (S z * CFC.sqrt b) * (S z * CFC.sqrt b) =
        CFC.sqrt b * (star (S z) * S z) * CFC.sqrt b := by
      rw [star_mul, hcs]; simp only [mul_assoc]
    rw [← e]
    exact h
  · -- rows: `w = (S z)* c`, `‖w‖₂² = τ(w c · S z)`
    have hSL' := hτ.1.star_mem_sqIntegrable hSL
    let w : hτ.1.sqIntegrableSubmodule :=
      ⟨star (S z) * CFC.sqrt b, hτ.1.mul_mem_sqIntegrable_right _ hSL'⟩
    let v : hτ.1.sqIntegrableSubmodule := ⟨star z, hτ.1.star_mem_sqIntegrable hzL⟩
    let v' : hτ.1.sqIntegrableSubmodule := ⟨z, hzL⟩
    let g : hτ.1.sqIntegrableSubmodule := ⟨CFC.sqrt b * star (star (S z) * CFC.sqrt b),
      hτ.1.mul_mem_sqIntegrable_left _ (hτ.1.star_mem_sqIntegrable w.2)⟩
    let g' : hτ.1.sqIntegrableSubmodule := ⟨star (S z) * CFC.sqrt b * CFC.sqrt b,
      hτ.1.mul_mem_sqIntegrable_right _ w.2⟩
    have hwstar : star (star (S z) * CFC.sqrt b) = CFC.sqrt b * S z := by
      rw [star_mul, star_star, hcs]
    have hKw : K (g' ⊗ₜ v') = ⟪hτ.1.toGNS w, hτ.1.toGNS w⟫_ℂ := by
      obtain ⟨h, hKv⟩ := hK g' v'
      have h1 := hτ.1.linearMap_star_mul_comm w.2 w.2
      rw [hKv, hτ.1.inner_toGNS, hτ.1.bitrace_apply]
      refine (congrArg _ (Subtype.ext ?_)).trans h1.symm
      change star (S z) * CFC.sqrt b * CFC.sqrt b * S z =
        star (S z) * CFC.sqrt b * star (star (S z) * CFC.sqrt b)
      rw [hwstar, mul_assoc _ (CFC.sqrt b) (S z)]
    have h := hcore w v _ (hKw ▸ hsum g' v') fun i =>
      (hring i w c v v' g g' (CFC.sqrt_nonneg b) (star_star z).symm rfl rfl).2
    have e : star (star (S z) * CFC.sqrt b) * (star (S z) * CFC.sqrt b) =
        CFC.sqrt b * (S z * star (S z)) * CFC.sqrt b := by
      rw [hwstar]; simp only [mul_assoc]
    rw [← e]
    simpa only [v, star_star] using h

end Kernel

/-- **Main Theorem, `2 < p < ∞`.** The size condition is on the kernels `K k` of `D_k A`, where
`D_k = T_{4^k} - T_{4^{k+1}}`. -/
theorem heatBand_kernel_of_two_lt :
    ∀ p : ℝ≥0, 2 < p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (hτ : IsNSFTrace M τ)
      (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (n C₁ B Q : ℝ≥0)
      (P : ℝ≥0 → Completion (hτ.1.GNS ⊗[ℂ] hτ.1.GNS) →L[ℂ] Completion (hτ.1.GNS ⊗[ℂ] hτ.1.GNS))
      (A : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
      (K : ℤ → hτ.1.sqIntegrableSubmodule ⊗[ℂ] hτ.1.sqIntegrableSubmodule →ₗ[ℂ] ℂ),
      IsJXSemigroup M τ T →
      -- the semigroup is unital and completely positive
      (∀ t, T t 1 = 1) →
      (∀ t, ∃ Ψ : M.toStarSubalgebra →CP M.toStarSubalgebra, ∀ x, Ψ x = T t x) →
      HeatDominatesBands hτ.1 T n C₁ P →
      -- `A` commutes with the semigroup and is bounded on `L²`
      (∀ t x, traceGauge τ 2 x < ∞ → A (T t x) = T t (A x)) →
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (A x) ≤ Q * traceGauge τ 2 x) →
      -- size of the kernel of `D_k A`, uniform in the scale
      (∀ k : ℤ, IsKernel hτ.1 ((T (4 ^ k) - T (4 ^ (k + 1))).comp A) (K k) ∧
        HasRings hτ.1 n B P (K k)) →
      ∀ (N : ℕ) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ p (((T (4 ^ (-N : ℤ)) - T (4 ^ (N + 1 : ℤ))) ^ 3) (A x)) ≤
          ((C * (Q + NNReal.sqrt C₁ * B) : ℝ≥0) : ℝ≥0∞) * traceGauge τ p x := by
  intro p hp
  obtain ⟨C₀, hC₀⟩ := heatBand_multiplier_le_of_two_lt.{u} p hp
  have h2p : 2 < 2 * p := lt_mul_of_one_lt_right (by norm_num) (lt_trans (by norm_num) hp)
  obtain ⟨KS, hKS⟩ := heatBand_signSum_le_of_two_lt.{u} (2 * p) h2p
  refine ⟨C₀ * (KS + 1) ^ 2, fun H _ _ _ M τ hτ T n C₁ B Q P A K hT hT1 hCP hP hcomm h2 hK N x hx =>
    ?_⟩
  obtain ⟨U, hU, -⟩ := semigroup_gns M τ T hτ hT
  have hL2 : ∀ y : M.toStarSubalgebra, traceGauge τ 2 y < ∞ ↔ y ∈ hτ.1.sqIntegrableSubmodule :=
    fun y => by
      rw [traceGauge_lt_top_iff (by norm_num), powIntegrable_two]; rfl
  -- `D_k A` maps `L² ∩ M` to itself
  have hS : ∀ (k : ℤ) y, traceGauge τ 2 y < ∞ →
      traceGauge τ 2 (((T (4 ^ k) - T (4 ^ (k + 1))).comp A) y) < ∞ := fun k y hy => by
    have hAy := (hL2 _).1 ((h2 y hy).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hy))
    exact (hL2 _).2 (Submodule.sub_mem _ (hU _ ⟨_, hAy⟩).1 (hU _ ⟨_, hAy⟩).1)
  have hone := fun k => oneScale_of_rings hτ T n C₁ B P ((T (4 ^ k) - T (4 ^ (k + 1))).comp A) (K k)
    (hS k) (hK k).1 hP (hK k).2
  have hle : NNReal.sqrt C₁ * B ≤ Q + NNReal.sqrt C₁ * B := le_add_self
  refine (hC₀ H M τ T A KS (Q + NNReal.sqrt C₁ * B) hτ hT (hKS H M τ T hτ hT hT1 hCP) hcomm
    (fun y hy => (h2 y hy).trans ?_)
    (fun k z c hz hc hcτ => ((hone k z c hz hc hcτ).1).trans ?_)
    (fun k z c hz hc hcτ => ((hone k z c hz hc hcτ).2).trans ?_) N x hx).trans_eq ?_
  · gcongr; exact le_self_add
  · gcongr
  · gcongr
  · push_cast; ring

/-- **Main Theorem, `1 < p < 2`.** The size condition is on the kernels `K' k` of `D_k A'`, where
`A'` is the adjoint of `A`; `kernel_adjoint` expresses them by the kernel of `A`. -/
theorem heatBand_kernel_of_lt_two :
    ∀ p : ℝ≥0, 1 < p → p < 2 → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (hτ : IsNSFTrace M τ)
      (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (n C₁ B Q : ℝ≥0)
      (P : ℝ≥0 → Completion (hτ.1.GNS ⊗[ℂ] hτ.1.GNS) →L[ℂ] Completion (hτ.1.GNS ⊗[ℂ] hτ.1.GNS))
      (A A' : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
      (K' : ℤ → hτ.1.sqIntegrableSubmodule ⊗[ℂ] hτ.1.sqIntegrableSubmodule →ₗ[ℂ] ℂ),
      IsJXSemigroup M τ T →
      -- the semigroup is unital and completely positive
      (∀ t, T t 1 = 1) →
      (∀ t, ∃ Ψ : M.toStarSubalgebra →CP M.toStarSubalgebra, ∀ x, Ψ x = T t x) →
      HeatDominatesBands hτ.1 T n C₁ P →
      -- `A'` is the adjoint of `A` on `L²`
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (A x) < ∞) →
      (∀ x y, traceGauge τ 2 x < ∞ → traceGauge τ 2 y < ∞ →
        ∀ (h : star y * A x ∈ domain τ) (h' : star (A' y) * x ∈ domain τ),
        hτ.1.linearMap ⟨_, h⟩ = hτ.1.linearMap ⟨_, h'⟩) →
      -- `A'` commutes with the semigroup and is bounded on `L²`
      (∀ t x, traceGauge τ 2 x < ∞ → A' (T t x) = T t (A' x)) →
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (A' x) ≤ Q * traceGauge τ 2 x) →
      -- size of the kernel of `D_k A'`, uniform in the scale
      (∀ k : ℤ, IsKernel hτ.1 ((T (4 ^ k) - T (4 ^ (k + 1))).comp A') (K' k) ∧
        HasRings hτ.1 n B P (K' k)) →
      ∀ (N : ℕ) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ p (((T (4 ^ (-N : ℤ)) - T (4 ^ (N + 1 : ℤ))) ^ 3) (A x)) ≤
          ((C * (Q + NNReal.sqrt C₁ * B) : ℝ≥0) : ℝ≥0∞) * traceGauge τ p x := by
  intro p hp1 hp2
  obtain ⟨C₀, hC₀⟩ := heatBand_multiplier_le_of_lt_two.{u} p hp1 hp2
  have hq : 1 < p.conjExponent := (NNReal.HolderConjugate.conjExponent hp1).symm.lt
  obtain ⟨KS, hKS⟩ := heatBand_signSum_le_of_two_lt.{u} (2 * p.conjExponent)
    (lt_mul_of_one_lt_right (by norm_num) hq)
  refine ⟨C₀ * (KS + 1) ^ 2, fun H _ _ _ M τ hτ T n C₁ B Q P A A' K' hT hT1 hCP hP hA hadj hcomm h2
    hK N x hx => ?_⟩
  obtain ⟨U, hU, -⟩ := semigroup_gns M τ T hτ hT
  have hL2 : ∀ y : M.toStarSubalgebra, traceGauge τ 2 y < ∞ ↔ y ∈ hτ.1.sqIntegrableSubmodule :=
    fun y => by
      rw [traceGauge_lt_top_iff (by norm_num), powIntegrable_two]; rfl
  -- `D_k A'` maps `L² ∩ M` to itself
  have hS : ∀ (k : ℤ) y, traceGauge τ 2 y < ∞ →
      traceGauge τ 2 (((T (4 ^ k) - T (4 ^ (k + 1))).comp A') y) < ∞ := fun k y hy => by
    have hAy := (hL2 _).1 ((h2 y hy).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hy))
    exact (hL2 _).2 (Submodule.sub_mem _ (hU _ ⟨_, hAy⟩).1 (hU _ ⟨_, hAy⟩).1)
  have hone := fun k => oneScale_of_rings hτ T n C₁ B P ((T (4 ^ k) - T (4 ^ (k + 1))).comp A')
    (K' k) (hS k) (hK k).1 hP (hK k).2
  have hle : NNReal.sqrt C₁ * B ≤ Q + NNReal.sqrt C₁ * B := le_add_self
  refine (hC₀ H M τ T A A' KS (Q + NNReal.sqrt C₁ * B) hτ hT hA hadj (hKS H M τ T hτ hT hT1 hCP)
    hcomm (fun y hy => (h2 y hy).trans ?_)
    (fun k z c hz hc hcτ => ((hone k z c hz hc hcτ).1).trans ?_)
    (fun k z c hz hc hcτ => ((hone k z c hz hc hcτ).2).trans ?_) N x hx).trans_eq ?_
  · gcongr; exact le_self_add
  · gcongr
  · gcongr
  · push_cast; ring

end GSSpectral.Operator
