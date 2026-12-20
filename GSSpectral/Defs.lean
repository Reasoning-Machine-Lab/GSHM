module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Data structures of the formalization

The structures `LPData` (with `LPData.Θ`) and `EndpointData`, kept apart from the results about
them so that `GSSpectral/Notation.lean` can import them and every module stating results can
import the notation. Results: `Elementary/Reproducing.lean`, `Skeleton/Endpoint.lean`.
-/

@[expose] public section

open Finset

namespace GSSpectral

/-- Littlewood–Paley data on a set `X`: bands `E i`, cutoffs `Ψ i`. -/
structure LPData (X : Type*) where
  /-- the bands `E_i` -/
  E : ℤ → Set X
  /-- the cutoffs `Ψ_i = Ψ ∘ T_i⁻¹` -/
  Ψ : ℤ → X → ℝ
  nonneg : ∀ i x, 0 ≤ Ψ i x
  supp : ∀ i x, x ∉ E i → Ψ i x = 0
  /-- bands two or more steps apart are disjoint (strengthens `E_i ∩ E_{i+2} = ∅`) -/
  disj : ∀ i k : ℤ, 2 ≤ |i - k| → Disjoint (E i) (E k)
  /-- partition of unity -/
  sum_one : ∀ x, HasSum (fun i => Ψ i x) 1

namespace LPData

variable {X : Type*} (D : LPData X)

/-- `Θ_j = Ψ_{j-1} + Ψ_j + Ψ_{j+1}`, written as a sum over the shifts `k ∈ {-1,0,1}`. -/
def Θ (j : ℤ) (x : X) : ℝ := ∑ k ∈ Icc (-1 : ℤ) 1, D.Ψ (j + k) x

end LPData

/-- Quantities and inputs of Proposition `P:reduce` for a fixed exponent `p`.

`x` ranges over `EX` (`L² ∩ Lᵖ(𝓜)` in the note) and the test element `y` over `EY`
(`L² ∩ L^{p'}(𝓜)`); `normX` and `normY` are the `Lᵖ` and `L^{p'}` norms. The field `hp`
records `1 < p`; `p = ∞` is not a real number, so `1 < p < ∞` is exactly `hp`. -/
structure EndpointData (p : ℝ) where
  /-- `1 < p < ∞` -/
  hp : 1 < p
  /-- the class of `x` (`L² ∩ Lᵖ(𝓜)` in the note) -/
  EX : Type
  /-- the class of `y` (`L² ∩ L^{p'}(𝓜)` in the note) -/
  EY : Type
  /-- `normX x = ‖x‖_{Lᵖ(𝓜)}` -/
  normX : EX → ℝ
  /-- `normY y = ‖y‖_{L^{p'}(𝓜)}` -/
  normY : EY → ℝ
  /-- `normAx x = ‖A x‖_{Lᵖ(𝓜)}` -/
  normAx : EX → ℝ
  /-- `pairAbs x y = |⟨A x, y⟩_τ|` -/
  pairAbs : EX → EY → ℝ
  /-- `pairScale j x y = |⟨Ψ̂_j A X_j, Y_j⟩_τ|` -/
  pairScale : ℤ → EX → EY → ℝ
  /-- `normW j x y = ‖W_j‖_{L^{n/s,∞}(𝓜)}` -/
  normW : ℤ → EX → EY → ℝ
  /-- `normK j = ‖K_j‖_{L^{(n/s)',1}(𝓜)}` -/
  normK : ℤ → ℝ
  /-- the scale `ρ_j = (μ(Ω_j)/μ(Ω_0))^{1/n}` -/
  ρ : ℤ → ℝ
  /-- the smoothness order -/
  s : ℝ
  /-- the smoothness constant `K(A)` -/
  KA : ℝ
  /-- the Hausdorff–Young constant `C_{n/s}` of Lemma `L:HY` -/
  CHY : ℝ
  normX_nonneg : ∀ x, 0 ≤ normX x
  normY_nonneg : ∀ y, 0 ≤ normY y
  pairScale_nonneg : ∀ j x y, 0 ≤ pairScale j x y
  normW_nonneg : ∀ j x y, 0 ≤ normW j x y
  ρ_pos : ∀ j, 0 < ρ j
  KA_nonneg : 0 ≤ KA
  CHY_nonneg : 0 ≤ CHY
  /-- Lemma `L:decomp` (decomposition into scales) with the triangle inequality -/
  decomp : ∀ x y, Summable (fun j => pairScale j x y) →
    pairAbs x y ≤ ∑' j, pairScale j x y
  /-- Lemma `L:scale`(b) (`⟨Ψ̂_j A X_j, Y_j⟩ = τ(W_j^* K_j)`) with the Hölder step `E:Holder`
  (Lemma `L:onescale`; its exponent identity is `holder_exponent`, not used here); the
  counterpart of the kernel formula and the Lorentz Hölder step in the proof of
  Grafakos–Slavíková Theorem 2.2 -/
  holder : ∀ j x y, pairScale j x y ≤ normW j x y * normK j
  /-- Lemma `L:kernel` (kernel bound); the counterpart of the Grafakos–Slavíková bound
  `‖(1+|y|)^s k_j‖_{L^{(n/s)',1}} ≤ C K` -/
  kernel : ∀ j, normK j ≤ 2 ^ (s / 2) * CHY * ρ j ^ s * KA
  /-- `L² ∩ L^{p'}` is norming for `Lᵖ` -/
  norming : ∀ x B, 0 ≤ B → (∀ y, normY y ≤ 1 → pairAbs x y ≤ B) → normAx x ≤ B

end GSSpectral
