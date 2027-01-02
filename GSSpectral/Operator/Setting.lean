module

public import TauCeti.Analysis.VonNeumannAlgebra.Trace
public import TauCeti.Analysis.CStarAlgebra.Trace.Gauge
public import TauCeti.Analysis.CStarAlgebra.Trace.LowerSemicontinuous
public import TauCeti.MeasureTheory.Function.Lorentz
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Concrete operator setting for the cited inputs

The objects over which the external axioms (`GSSpectral/External.lean`) are stated. Only bounded
operators occur: `L^p` quantities are TauCeti's `traceGauge τ p b = τ(|b|^p)^{1/p}` on elements of
a concrete von Neumann algebra (or a C⋆-algebra).

* `colNorm`, `rowNorm`, `capNorm` — column, row and column∩row norms (blueprint `D:sqnorms`);
* `radMoment` — Rademacher moment `(𝔼‖Σ εᵢ zᵢ‖_r^r)^{1/r}`;
* `singVal`, `lorentzGauge` — generalized singular values and noncommutative Lorentz gauges;
* `mikNorm`, `HasMikhlinCalculus` — Mikhlin norm and Hypothesis `H:HM` (a hypothesis of the
  Main Theorem, not an external input);
* `IsNSFTrace` — normal semifinite faithful trace;
* `IsJXSemigroup` — the hypotheses of Junge–Xu, Corollary 5.11;
* `IsTraceExpectation`, `HasRotaDilation` — trace-preserving conditional expectations and
  Rota's dilation property, for the martingale route.
-/

@[expose] public section

open scoped ENNReal NNReal
open TauCeti

namespace GSSpectral.Operator

universe u

section CStar

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Column norm `‖(Σᵢ zᵢ* zᵢ)^{1/2}‖_{L^r}` of a finite family (blueprint `D:sqnorms`). -/
noncomputable def colNorm (τ : B → ℝ≥0∞) (r : ℝ≥0) {n : ℕ} (z : Fin n → B) : ℝ≥0∞ :=
  traceGauge τ r (CFC.sqrt (∑ i, star (z i) * z i))

/-- Row norm `‖(Σᵢ zᵢ zᵢ*)^{1/2}‖_{L^r}` of a finite family (blueprint `D:sqnorms`). -/
noncomputable def rowNorm (τ : B → ℝ≥0∞) (r : ℝ≥0) {n : ℕ} (z : Fin n → B) : ℝ≥0∞ :=
  traceGauge τ r (CFC.sqrt (∑ i, z i * star (z i)))

/-- Column∩row norm: the larger of the column and row norms (blueprint `D:sqnorms`). -/
noncomputable def capNorm (τ : B → ℝ≥0∞) (r : ℝ≥0) {n : ℕ} (z : Fin n → B) : ℝ≥0∞ :=
  max (colNorm τ r z) (rowNorm τ r z)

/-- Rademacher moment `(𝔼_ε ‖Σᵢ εᵢ zᵢ‖_r^r)^{1/r}`, the expectation over the `2^n` sign vectors
(`true ↦ +1`, `false ↦ -1`). -/
noncomputable def radMoment (τ : B → ℝ≥0∞) (r : ℝ≥0) {n : ℕ} (z : Fin n → B) : ℝ≥0∞ :=
  ((∑ ε : Fin n → Bool,
      traceGauge τ r (∑ i, (if ε i then (1 : ℂ) else -1) • z i) ^ (r : ℝ)) / 2 ^ n) ^
    (r : ℝ)⁻¹

/-- Generalized singular value (Fack–Kosaki) `λ(t; a) = inf {‖a e‖ : e projection, τ(1 - e) ≤ t}`
of a bounded element. -/
noncomputable def singVal (τ : B → ℝ≥0∞) (a : B) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (e : B) (_ : IsStarProjection e) (_ : τ (1 - e) ≤ ENNReal.ofReal t), ‖a * e‖ₑ

/-- Noncommutative Lorentz gauge `‖a‖_{L^{p,q}}`: TauCeti's Lorentz gauge of `t ↦ λ(t; a)` on
`(0, ∞)`. Since `λ(·; a)` is nonincreasing and right continuous, its decreasing rearrangement is
itself, so this is the usual definition `‖t^{1/p} λ(t; a)‖_{L^q(dt/t)}`. -/
noncomputable def lorentzGauge (τ : B → ℝ≥0∞) (a : B) (p q : ℝ≥0∞) : ℝ≥0∞ :=
  eLorentzNorm (singVal τ a) p q (MeasureTheory.volume.restrict (Set.Ioi 0))

end CStar

/-- Mikhlin norm `‖m‖_{Mik,N} = max_{k ≤ N} sup_{λ > 0} |λ^k m^{(k)}(λ)|` (blueprint, before
`H:HM`). -/
noncomputable def mikNorm (N : ℕ) (m : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (_ : k ≤ N) (l : ℝ) (_ : 0 < l),
    ‖((l : ℂ) ^ k) * iteratedDerivWithin k m (Set.Ioi 0) l‖ₑ

section VN

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `τ` is a normal, semifinite, faithful trace on the concrete von Neumann algebra `M`: a trace
in the C⋆ sense (`TauCeti.IsTrace`), faithful, semifinite, and on positive elements the values
of a normal trace (`VonNeumannAlgebra.NormalTrace`). -/
def IsNSFTrace (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞) : Prop :=
  IsTrace τ ∧ IsFaithful τ ∧ IsSemifinite τ ∧
    ∃ σ : VonNeumannAlgebra.NormalTrace M, ∀ (x : M.toStarSubalgebra) (hx : 0 ≤ x), τ x = σ ⟨x, hx⟩

/-- The hypotheses of Junge–Xu, Corollary 5.11, for a semigroup `(T_t)_{t ≥ 0}` on `M`
(Junge–Xu 2007, conditions (0.I)–(0.IV), with `T_0 = id` and continuity in `t`):
* the semigroup law and `T_0 = id`;
* (0.I) contraction on `M`; (0.II) positive; (0.III) `τ ∘ T_t ≤ τ` on positive elements;
* (0.IV) symmetry, stated on positive elements of `L² ∩ M` as
  `τ(x^{1/2} T_t(y) x^{1/2}) = τ(y^{1/2} T_t(x) y^{1/2})`; by linearity and polarization this
  gives `τ(T_t(y)* x) = τ(y* T_t(x))` on `L² ∩ M`;
* `t ↦ T_t x` continuous in the strong operator topology. This is stronger than the
  w*-continuity assumed by Junge–Xu (the orbits are bounded, and on bounded sets strong
  convergence implies σ-weak convergence), so the hypothesis here implies theirs. -/
def IsJXSemigroup (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞)
    (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) : Prop :=
  T 0 = LinearMap.id ∧ (∀ s t, T (s + t) = (T s).comp (T t)) ∧
    (∀ t x, ‖T t x‖ ≤ ‖x‖) ∧
    (∀ t x, 0 ≤ x → 0 ≤ T t x) ∧
    (∀ t x, 0 ≤ x → τ (T t x) ≤ τ x) ∧
    (∀ t x y, 0 ≤ x → 0 ≤ y → traceGauge τ 2 x < ∞ → traceGauge τ 2 y < ∞ →
      τ (CFC.sqrt x * T t y * CFC.sqrt x) = τ (CFC.sqrt y * T t x * CFC.sqrt y)) ∧
    ∀ x, Continuous fun t => ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
      ((T t x : M.toStarSubalgebra) : H →L[ℂ] H)

/-- **Hypothesis `H:HM` (Mikhlin calculus)** at exponent `r`, with order `N` and constant `C`, for a
multiplier action `mult m = m(L)`. A hypothesis of the Main Theorem, open in general (Problem
`P:HM`); never stated in `GSSpectral/External.lean`. -/
def HasMikhlinCalculus (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞) (r : ℝ≥0)
    (N : ℕ) (C : ℝ≥0) (mult : (ℝ → ℂ) → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) : Prop :=
  ∀ (m : ℝ → ℂ) (z : M.toStarSubalgebra), ContDiffOn ℝ N m (Set.Ioi 0) →
    traceGauge τ 2 z < ∞ → traceGauge τ r (mult m z) ≤ C * mikNorm N m * traceGauge τ r z

/-- `E` is a trace-preserving conditional expectation of `M` onto its range: unital, positive,
a bimodule map over its range, and `τ ∘ E = τ` on positive elements. -/
structure IsTraceExpectation (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞)
    (E : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) : Prop where
  map_one : E 1 = 1
  nonneg : ∀ x, 0 ≤ x → 0 ≤ E x
  bimodule : ∀ x y z, E (E x * y * E z) = E x * E y * E z
  trace_eq : ∀ x, 0 ≤ x → τ (E x) = τ x

/-- **Rota's dilation property** of a semigroup `T` on `M`, with a finite horizon `m₀`: `M` embeds
by a trace-preserving `π` into a larger algebra `N`, and `T_{mt}` is `E m` for a decreasing chain
of conditional expectations, followed by the conditional expectation `P` onto `π(M)`.
Not a hypothesis of any theorem: it is the conclusion of `finiteTrace_rotaDilation`. -/
def HasRotaDilation (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞)
    (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∀ m₀ : ℕ, ∃ (K : Type u) (_ : NormedAddCommGroup K)
    (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K) (N : VonNeumannAlgebra K)
    (τN : N.toStarSubalgebra → ℝ≥0∞) (π : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (E : ℕ → N.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra)
    (P : N.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra),
    IsNSFTrace N τN ∧ (∀ x, 0 ≤ x → τN (π x) = τ x) ∧
    (∀ m, IsTraceExpectation N τN (E m)) ∧ (∀ j k, j ≤ k → (E j).comp (E k) = E k) ∧
    IsTraceExpectation N τN P ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ m₀ → ∀ x, π (T (m * t) x) = P (E m (π x))

end VN

end GSSpectral.Operator
