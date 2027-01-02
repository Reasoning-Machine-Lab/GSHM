module

public import GSSpectral.Operator.Setting
public import TauCeti.Analysis.CStarAlgebra.Trace.Domain
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap

/-!
# External axioms

The only place where results from the literature that this project does not prove are stated as
axioms (CLAUDE.md §1.4). Each is a `Prop` over the concrete objects of
`GSSpectral/Operator/Setting.lean`; its docstring gives the source and how the Lean statement
differs from the printed one. In every axiom the constant is chosen before the algebra, so it
depends only on the exponent, as in the literature. Only bounded elements occur.

* `khintchine_capNorm_le_radMoment`, `radMoment_le_khintchine_capNorm` — noncommutative
  Khintchine inequalities for `r ≥ 2` (blueprint `Ext:Kh`, parts (i), (iv) of `H:Kh`);
* `maximalErgodic_dual` — Junge–Xu maximal inequality for symmetric semigroups, dual finite form
  (blueprint `Ext:JX`);
* `lorentz_hausdorffYoung` — Hausdorff–Young in Lorentz spaces (blueprint `Ext:HY`, used by `L:HY`);
* `singVal_star`, `singVal_add_le`, `lintegral_singVal_rpow`,
  `traceGauge_one_mul_le_lintegral_singVal` — Fack–Kosaki properties of singular values
  (blueprint `Ext:FK`);
* `martingaleTransform_le` — Pisier–Xu bound for martingale transforms, finite trace (blueprint
  `Ext:mart`);
* `finiteTrace_rotaDilation` — Rota's dilation property of symmetric completely positive
  semigroups, finite trace (blueprint `Ext:rota`);
* `traceGauge_interpolation` — complex interpolation between `L²` and `L^q` (blueprint `Ext:interp`).
-/

@[expose] public section

open scoped ENNReal NNReal ComplexOrder CStarAlgebra
open TauCeti

namespace GSSpectral.Operator

universe u v w

/-- **Noncommutative Khintchine inequality, upper bound for the square function, `r ≥ 2`.**
Source: G. Pisier and Q. Xu, *Non-commutative `L^p`-spaces*, Handbook of the Geometry of Banach
Spaces, Vol. 2 (2003), 1459–1517, Theorem 6.1 (i): for a semifinite von Neumann algebra and
`2 ≤ p < ∞`, `‖a‖_{L^p(ℓ²_C) ∩ L^p(ℓ²_R)} ≤ ‖Σ εₙ aₙ‖_{L^p(Ω; L^p(M))} ≤ B_p ‖a‖_{…∩…}`
(left constant `1`). Due to Lust-Piquard (C. R. Acad. Sci. Paris 303 (1986)) for Schatten classes
and Lust-Piquard–Pisier (Ark. Mat. 29 (1991)) in general; also Pisier–Xu, Comm. Math. Phys. 189
(1997), Theorem 2.8 (i). Blueprint `H:Kh`(i).
Difference from the printed statement: only bounded elements of finite `L^r` gauge; the
constant `1` is weakened to some `C`. -/
axiom khintchine_capNorm_le_radMoment :
    ∀ r : ℝ≥0, 2 ≤ r → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ → ∀ (n : ℕ) (z : Fin n → M.toStarSubalgebra),
      (∀ i, traceGauge τ r (z i) < ∞) → capNorm τ r z ≤ C * radMoment τ r z

/-- **Noncommutative Khintchine inequality, lower bound for the square function, `r ≥ 2`.**
Source: Pisier–Xu, Handbook (2003), Theorem 6.1 (i), right inequality with constant `B_p`.
Same difference as `khintchine_capNorm_le_radMoment` (bounded elements only). Blueprint
`H:Kh`(iv). -/
axiom radMoment_le_khintchine_capNorm :
    ∀ r : ℝ≥0, 2 ≤ r → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ → ∀ (n : ℕ) (z : Fin n → M.toStarSubalgebra),
      (∀ i, traceGauge τ r (z i) < ∞) → radMoment τ r z ≤ C * capNorm τ r z

/-- **Junge–Xu maximal inequality for symmetric semigroups, dual finite form.**
Source: M. Junge and Q. Xu, *Noncommutative maximal ergodic theorems*, J. Amer. Math. Soc. 20
(2007), 385–439, Corollary 5.11 i): for a semigroup with (0.I)–(0.IV) and `1 < p < ∞`,
`‖sup⁺_t T_t x‖_p ≤ C'_p ‖x‖_p`; for positive `x` this gives a positive `B ∈ L^p` with
`T_t x ≤ B` for all `t` and `‖B‖_p ≤ C'_p ‖x‖_p` (Section 2).
Difference from the printed statement: this is the consequence obtained by pairing with positive
`a_i` and Hölder, `Σᵢ τ(aᵢ^{1/2} T_{tᵢ}(b) aᵢ^{1/2}) ≤ τ((Σᵢ aᵢ) B) ≤ ‖Σᵢ aᵢ‖_{p'} ‖B‖_p`, for
bounded `aᵢ, b`. It avoids asserting a bounded majorant. It is the form used by Lemma `L:SGNM`
and Theorem `T:FS`. -/
axiom maximalErgodic_dual :
    ∀ p : ℝ≥0, 1 < p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsNSFTrace M τ → IsJXSemigroup M τ T →
      ∀ (n : ℕ) (a : Fin n → M.toStarSubalgebra) (s : Fin n → ℝ≥0) (b : M.toStarSubalgebra),
      (∀ i, 0 ≤ a i) → 0 ≤ b →
      ∑ i, τ (CFC.sqrt (a i) * T (s i) b * CFC.sqrt (a i)) ≤
        C * traceGauge τ p.conjExponent (∑ i, a i) * traceGauge τ p b

/-- **Hausdorff–Young in Lorentz spaces** (blueprint `L:HY`), for every linear map with the two
bounds its proof uses. Source: the proof of `L:HY`, which interpolates the two bounds below by the real method
`(·,·)_{θ,1}`, `θ = 2/r'`: G. Pisier and Q. Xu, *Non-commutative `L^p`-spaces*, Handbook of the
Geometry of Banach Spaces, Vol. 2 (2003), 1459–1517, Corollary 2.2 (real interpolation of
noncommutative `L^p` reduces to interpolation on `(0, ∞)`), together with
`(L¹, L²)_{θ,1} = L^{r,1}` and `(L^∞, L²)_{θ,1} = L^{r',1}` on `(0, ∞)` with constants depending
only on `r` (J. Bergh and J. Löfström, *Interpolation Spaces*, Springer 1976, Theorem 5.3.1).
Difference from the printed statement: stated for any `F` defined on the trace domain
`L¹ ∩ M̂` (`TauCeti.domain τ₂`) with `‖F b‖_∞ ≤ ‖b‖_1` and `‖F b‖_2 ≤ ‖b‖_2`, instead of the
inverse Fourier transform; only bounded elements. -/
axiom lorentz_hausdorffYoung :
    ∀ r : ℝ≥0, 1 < r → r < 2 → ∃ C : ℝ≥0,
      ∀ (H₁ : Type v) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        (H₂ : Type w) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
        (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂)
        (τ₁ : M₁.toStarSubalgebra → ℝ≥0∞) (τ₂ : M₂.toStarSubalgebra → ℝ≥0∞),
        IsNSFTrace M₁ τ₁ → IsNSFTrace M₂ τ₂ →
        ∀ F : domain τ₂ →ₗ[ℂ] M₁.toStarSubalgebra,
        (∀ b, ‖F b‖ₑ ≤ traceGauge τ₂ 1 (b : M₂.toStarSubalgebra)) →
        (∀ b, traceGauge τ₁ 2 (F b) ≤ traceGauge τ₂ 2 (b : M₂.toStarSubalgebra)) →
        ∀ b, lorentzGauge τ₁ (F b) (r.conjExponent : ℝ≥0∞) 1 ≤
          C * lorentzGauge τ₂ (b : M₂.toStarSubalgebra) r 1

/-- **Singular values of the adjoint**: `λ(t; a*) = λ(t; a)` for `t > 0`.
Source: T. Fack and H. Kosaki, *Generalized s-numbers of τ-measurable operators*, Pacific J. Math.
123 (1986), 269–300, Lemma 2.5 (ii). `singVal` is their Definition 2.1.
Difference from the printed statement: only bounded elements, instead of τ-measurable operators;
the parts `μ_t(T) = μ_t(|T|)` and `μ_t(αT) = |α| μ_t(T)` are not included. -/
axiom singVal_star :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (a : M.toStarSubalgebra) (t : ℝ), 0 < t → singVal τ (star a) t = singVal τ a t

/-- **Singular values of a sum**: `λ(s + t; a + b) ≤ λ(s; a) + λ(t; b)` for `s, t > 0`.
Source: Fack–Kosaki, Pacific J. Math. 123 (1986), Lemma 2.5 (v).
Difference from the printed statement: only bounded elements. -/
axiom singVal_add_le :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (a b : M.toStarSubalgebra) (s t : ℝ), 0 < s → 0 < t →
      singVal τ (a + b) (s + t) ≤ singVal τ a s + singVal τ b t

/-- **Trace of a power through singular values**: `∫₀^∞ λ(t; a)^p dt = τ(|a|^p)` for `0 < p < ∞`.
Source: Fack–Kosaki, Pacific J. Math. 123 (1986), Corollary 2.8, with `f(x) = x^p`.
Difference from the printed statement: only bounded elements and only the powers `f(x) = x^p`,
instead of every continuous increasing `f` with `f(0) = 0`. Both sides may be infinite. -/
axiom lintegral_singVal_rpow :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (p : ℝ≥0), 0 < p → ∀ a : M.toStarSubalgebra,
      ∫⁻ t in Set.Ioi (0 : ℝ), singVal τ a t ^ (p : ℝ) = τ (CFC.abs a ^ p)

/-- **Trace inequality for products**: `‖ab‖_1 ≤ ∫₀^∞ λ(t; a) λ(t; b) dt`.
Source: Fack–Kosaki, Pacific J. Math. 123 (1986), Theorem 4.2 (iii), `∫₀^t f(μ_s(TS)) ds ≤
∫₀^t f(μ_s(T) μ_s(S)) ds` for increasing `f` with `s ↦ f(e^s)` convex.
Difference from the printed statement: only bounded elements; it is the case `f(x) = x` with
`t → ∞` (monotone convergence), where the left side is `‖ab‖_1` by Corollary 2.8 with `p = 1`. -/
axiom traceGauge_one_mul_le_lintegral_singVal :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ a b : M.toStarSubalgebra, traceGauge τ 1 (a * b) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), singVal τ a t * singVal τ b t

/-- **Martingale transforms, finite trace, `1 < p < ∞`.**
Source: G. Pisier and Q. Xu, Comm. Math. Phys. 189 (1997), Theorem 2.1.
Difference from the printed statement: only bounded elements; any finite trace instead of a
normalized one; a finite decreasing chain of trace-preserving conditional expectations, read
backwards as a filtration (for a finite trace their ranges are von Neumann subalgebras); the
consequence obtained by using the equivalence with the square function twice, since coefficients
of modulus at most `1` do not increase the square function. Blueprint `Ext:mart`. -/
axiom martingaleTransform_le :
    ∀ p : ℝ≥0, 1 < p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ → τ 1 < ∞ →
      ∀ E : ℕ → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra,
      (∀ m, IsTraceExpectation M τ (E m)) → (∀ j k, j ≤ k → (E j).comp (E k) = E k) →
      ∀ (n : ℕ) (c : ℕ → ℂ), (∀ i, ‖c i‖ ≤ 1) → ∀ x : M.toStarSubalgebra,
      traceGauge τ p (∑ i ∈ Finset.range n, c i • (E i x - E (i + 1) x) + c n • E n x) ≤
        C * traceGauge τ p x

/-- **Symmetric Markov semigroups on a finite algebra have Rota's dilation.**
Source: Y. Dabrowski, arXiv:1006.4351, Theorem 20 and Remark 21 (every `T_{t/2}` is factorizable),
with U. Haagerup and M. Musat, arXiv:1009.0778, Theorem 5.3 (the square `T_t` of a selfadjoint
factorizable map has Rota's dilation property).
Difference from the printed statements: the two theorems are combined; any finite trace instead
of a normalized one; only finitely many powers. -/
axiom finiteTrace_rotaDilation :
    ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsNSFTrace M τ → τ 1 < ∞ → IsJXSemigroup M τ T → (∀ t, T t 1 = 1) →
      (∀ t, ∃ Φ : M.toStarSubalgebra →CP M.toStarSubalgebra, ∀ x, Φ x = T t x) →
      HasRotaDilation M τ T

/-- **Interpolation between `L²` and `L^q`** for operators on `L^p(M)`.
Source: `[L^∞(M), L¹(M)]_{1/p} = L^p(M)`, `1 ≤ p ≤ ∞`, quoted as (2.4) in M. Junge, C. Le Merdy and
Q. Xu, Astérisque 305 (2006), arXiv:math/0601645.
Difference from the printed statement: the endpoints are `L²` and `L^q`, by the reiteration theorem
for complex interpolation; it is the consequence for one linear map, defined on the bounded
elements of `L²`, which are dense in `L^p` for `2 ≤ p < ∞`. -/
axiom traceGauge_interpolation :
    ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (p q : ℝ≥0) (θ : ℝ), 2 < q → 0 < θ → θ < 1 → (p : ℝ)⁻¹ = (1 - θ) / 2 + θ / q →
      ∀ (S : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (B₀ B₁ : ℝ≥0),
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (S x) ≤ B₀ * traceGauge τ 2 x) →
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ q (S x) ≤ B₁ * traceGauge τ q x) →
      ∀ x, traceGauge τ 2 x < ∞ →
        traceGauge τ p (S x) ≤ (B₀ : ℝ≥0∞) ^ (1 - θ) * (B₁ : ℝ≥0∞) ^ θ * traceGauge τ p x

end GSSpectral.Operator
