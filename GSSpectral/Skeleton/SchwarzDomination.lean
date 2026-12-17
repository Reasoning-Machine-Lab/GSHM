module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Row Schwarz domination of localized actions ⇒ Cauchy–Schwarz for correlations (row form)

The correlation is the coefficient of an action: `τ(𝒢(z,y)^* k) = ⟨𝔄_k z, y⟩`, where `𝔄_k`
acts on `𝓜` by `𝓕[𝔄_k z] = 𝓕[k] 𝓕[z]`. By `L²` duality, the row form of Hypothesis `H:CS`
reduces to the row Schwarz domination `(𝔄_k z)(𝔄_k z)^* ≤ Π_r(z z^*)` for kernels `k` localized
in the ball (`E_r k = k`, `‖k‖₂² ≤ r⁻ⁿ`). This domination follows from block positivity of the
action, invariance and symmetry of the ball average, by an off-diagonal block bound.

Lean checks the off-diagonal block bound (a real discriminant argument, from first principles)
and the chain to `H:CS`(r) with `C_CS = 1`. The structural inputs are the fields of
`ActionDominationData`; they are proved on paper, not in Lean.
-/

@[expose] public section

namespace GSSpectral

/-- **Off-diagonal block bound** (blueprint `L:offdiag`). If `0 ≤ a - 2tβ + t²δ` for every real
`t`, and `δ ≤ dβ` with `0 ≤ d`, then `β ≤ d a`.

For `[[A, B], [B^*, D]] ≥ 0` tested at `(x, -t B^* x)`: `a = ⟨A x, x⟩`, `β = ‖B^* x‖²`,
`δ = ⟨D B^* x, B^* x⟩ ≤ ‖D‖ β`; the conclusion is `B B^* ≤ ‖D‖ A` at `x`. -/
theorem offdiag_le_of_block_nonneg {a β δ d : ℝ} (hd : 0 ≤ d) (hδ : δ ≤ d * β)
    (hblock : ∀ t : ℝ, 0 ≤ a - 2 * t * β + t ^ 2 * δ) : β ≤ d * a := by
  rcases hd.eq_or_lt with rfl | hd
  · -- `d = 0`: then `δ ≤ 0`, and `0 ≤ a - 2tβ` for every `t > 0` forces `β ≤ 0`
    rw [zero_mul] at hδ ⊢
    by_contra! hβ
    have ht := hblock ((|a| + 1) / (2 * β))
    have h2 : 2 * ((|a| + 1) / (2 * β)) * β = |a| + 1 := by field_simp
    have h3 : ((|a| + 1) / (2 * β)) ^ 2 * δ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hδ
    linarith [le_abs_self a]
  · -- `d > 0`: take `t = 1/d` and use `t²δ ≤ t²dβ = tβ`
    have ht := hblock (1 / d)
    have h1 : (1 / d) ^ 2 * δ ≤ (1 / d) ^ 2 * (d * β) :=
      mul_le_mul_of_nonneg_left hδ (sq_nonneg _)
    have h2 : (1 / d) ^ 2 * (d * β) = β / d := by field_simp
    have h3 : 2 * (1 / d) * β = 2 * (β / d) := by ring
    have h4 : β / d ≤ a := by linarith
    rwa [div_le_iff₀ hd, mul_comm] at h4

/-- Scalar quantities and structural inputs of the row Schwarz domination of localized actions
(blueprint `H:actdom`). Elements `z : E`, kernels `k : Ker`, positive test operators `b : Test`,
Hilbert-space vectors `x : Vec` (for the operator order), test elements `ξ : Xi`. -/
structure ActionDominationData where
  /-- the elements `z` (bounded elements of `L² ∩ Lᵖ(𝓜)`) -/
  E : Type
  /-- the kernels `k` -/
  Ker : Type
  /-- the positive test operators `b ∈ L¹ ∩ L^∞(𝓜)` -/
  Test : Type
  /-- the vectors `x` of the Hilbert space on which `𝓜` acts -/
  Vec : Type
  /-- the test elements `ξ ∈ L²(𝓜)` -/
  Xi : Type
  /-- the exponent `n` of `(A5)`: `τ(E_{[0,R]}) ≤ C_vol Rⁿ` -/
  n : ℝ
  /-- `loc r k`: `k` is localized in the ball of radius `r`, `E_r k = k` and `‖k‖₂² ≤ r⁻ⁿ` -/
  loc : ℝ → Ker → Prop
  /-- `qA r z x = ⟨(E_r ⋆ z z^*) x, x⟩` -/
  qA : ℝ → E → Vec → ℝ
  /-- `qB k z x = ‖(𝔄_k z)^* x‖² = ⟨(𝔄_k z)(𝔄_k z)^* x, x⟩` -/
  qB : Ker → E → Vec → ℝ
  /-- `qDB k z x = ⟨D (𝔄_k z)^* x, (𝔄_k z)^* x⟩` with `D = (k^* k) ⋆ 1` -/
  qDB : Ker → E → Vec → ℝ
  /-- `normD k = ‖(k^* k) ⋆ 1‖` -/
  normD : Ker → ℝ
  /-- `rowQ k z b = τ((𝔄_k z)(𝔄_k z)^* b)` -/
  rowQ : Ker → E → Test → ℝ
  /-- `topQ r z b = τ((E_r ⋆ z z^*) b)` -/
  topQ : ℝ → E → Test → ℝ
  /-- `ballQ r z b = τ(z z^* Π_r b)` -/
  ballQ : ℝ → E → Test → ℝ
  /-- `corrQ r z b ξ = r⁻ⁿ ‖𝒢(z, b^{1/2} ξ)^* E_r‖₂²` -/
  corrQ : ℝ → E → Test → Xi → ℝ
  /-- `normξ ξ = ‖ξ‖₂` -/
  normξ : Xi → ℝ
  normD_nonneg : ∀ k, 0 ≤ normD k
  topQ_nonneg : ∀ r z b, 0 ≤ topQ r z b
  /-- Block positivity (P2) of the action, applied to `[[z z^*, z], [z^*, 1]] ≥ 0` with the
  block kernel `[[E_r, k], [k^*, k^* k]] ≥ 0`, tested at `(x, -t (𝔄_k z)^* x)` -/
  block : ∀ r k z x, loc r k → ∀ t : ℝ, 0 ≤ qA r z x - 2 * t * qB k z x + t ^ 2 * qDB k z x
  /-- operator norm: `⟨D y, y⟩ ≤ ‖D‖ ‖y‖²` at `y = (𝔄_k z)^* x` -/
  opnorm : ∀ k z x, qDB k z x ≤ normD k * qB k z x
  /-- positivity of `τ(· b)`: the operator order passes to the trace against `b` -/
  trace_mono : ∀ r k z b c, 0 ≤ c → (∀ x, qB k z x ≤ c * qA r z x) →
    rowQ k z b ≤ c * topQ r z b
  /-- Invariance (I): `(k^* k) ⋆ 1 ≤ τ(k^* k) = ‖k‖₂² ≤ r⁻ⁿ` -/
  invariance : ∀ r k, loc r k → normD k ≤ r ^ (-n)
  /-- `E_r ⋆ = rⁿ Π_r` and symmetry (S) of the ball average: `τ(Π_r(a) b) = τ(a Π_r(b))` -/
  ball_symm : ∀ r z b, 0 < r → topQ r z b = r ^ n * ballQ r z b
  /-- The correlation is the coefficient of the action, `τ(𝒢(z,y)^* k) = ⟨𝔄_k z, y⟩`; with `L²`
  duality over the localized kernels and Cauchy–Schwarz in `ξ` -/
  corr_le_of_action : ∀ r z b ξ M, (∀ k, loc r k → rowQ k z b ≤ M) →
    corrQ r z b ξ ≤ normξ ξ ^ 2 * M

namespace ActionDominationData

variable (H : ActionDominationData)

/-- **Row Schwarz domination of localized actions by the ball average** (blueprint `L:rowdom`):
`τ((𝔄_k z)(𝔄_k z)^* b) ≤ τ(z z^* Π_r b)` for `k` localized in the ball of radius `r`. -/
theorem row_domination {r : ℝ} {k : H.Ker} {z : H.E} {b : H.Test} (hr : 0 < r)
    (hk : H.loc r k) : H.rowQ k z b ≤ H.ballQ r z b := by
  -- off-diagonal block bound at each vector: `(𝔄_k z)(𝔄_k z)^* ≤ ‖(k^* k) ⋆ 1‖ (E_r ⋆ z z^*)`
  have hx : ∀ x, H.qB k z x ≤ H.normD k * H.qA r z x := fun x =>
    offdiag_le_of_block_nonneg (H.normD_nonneg k) (H.opnorm k z x) (H.block r k z x hk)
  calc H.rowQ k z b ≤ H.normD k * H.topQ r z b := H.trace_mono r k z b _ (H.normD_nonneg k) hx
    _ ≤ r ^ (-H.n) * H.topQ r z b :=
        mul_le_mul_of_nonneg_right (H.invariance r k hk) (H.topQ_nonneg r z b)
    _ = H.ballQ r z b := by
        rw [H.ball_symm r z b hr, ← mul_assoc, ← Real.rpow_add hr, neg_add_cancel,
          Real.rpow_zero, one_mul]

/-- **Cauchy–Schwarz for correlations, row form, with `C_CS = 1`** (blueprint `C:CSrow`):
`r⁻ⁿ ‖𝒢(z, b^{1/2} ξ)^* E_r‖₂² ≤ ‖ξ‖₂² τ(z z^* Π_r b)`. -/
theorem corr_cs_row {r : ℝ} {z : H.E} {b : H.Test} {ξ : H.Xi} (hr : 0 < r) :
    H.corrQ r z b ξ ≤ H.normξ ξ ^ 2 * H.ballQ r z b :=
  H.corr_le_of_action r z b ξ _ fun _ hk => H.row_domination hr hk

end ActionDominationData

end GSSpectral
