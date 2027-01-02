import GSSpectral

/-!
# Statement lock

Every `\lean{}`-tagged theorem of the blueprint is pinned here to its exact statement.
`#lock_stmt n : T` elaborates `T` and fails unless the stored type of `n` is the same
expression up to bound-variable names (`Expr.eqv`) **and** every binder has the same bracket
(`()` / `{}` / `[]` / `⦃⦄`), which `Expr.eqv` alone ignores. So drift in argument order,
argument types, bracket kind, or an unfolded definition (e.g. `D.Cp` written out) fails the build.
Notations are erased by elaboration, so they cannot drift at this level; the statements below
are nevertheless written with the canonical notations of `GSSpectral/Notation.lean`.

Changing a statement here requires explicit approval (CLAUDE.md §4, Statement Lock).
-/

open Lean Elab Command Meta

/-- `true` iff the two expressions, assumed `Expr.eqv`, carry the same binder brackets. -/
partial def sameBinderInfo : Expr → Expr → Bool
  | .forallE _ d b bi, .forallE _ d' b' bi' =>
      bi == bi' && sameBinderInfo d d' && sameBinderInfo b b'
  | .lam _ d b bi, .lam _ d' b' bi' => bi == bi' && sameBinderInfo d d' && sameBinderInfo b b'
  | .app f a, .app f' a' => sameBinderInfo f f' && sameBinderInfo a a'
  | .letE _ t v b _, .letE _ t' v' b' _ =>
      sameBinderInfo t t' && sameBinderInfo v v' && sameBinderInfo b b'
  | .mdata _ e, e' => sameBinderInfo e e'
  | e, .mdata _ e' => sameBinderInfo e e'
  | .proj _ _ e, .proj _ _ e' => sameBinderInfo e e'
  | _, _ => true

/-- `#lock_stmt n : T` fails unless the declaration `n` has exactly the statement `T`. -/
syntax (name := lockStmt) "#lock_stmt " ident " : " term : command

@[command_elab lockStmt]
def elabLockStmt : CommandElab
  | `(#lock_stmt $id:ident : $t) => liftTermElabM do
      let n ← realizeGlobalConstNoOverloadWithInfo id
      let stored := (← getConstInfo n).type
      let expected ← Term.elabType t
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then
        throwError "#lock_stmt {n}: the expected statement has unresolved metavariables"
      unless stored.eqv expected do
        throwError "#lock_stmt {n}: statement drift.\nstored:{indentExpr stored}\n\
          expected:{indentExpr expected}"
      unless sameBinderInfo stored expected do
        throwError "#lock_stmt {n}: binder brackets differ (implicit/explicit/instance)."
  | _ => throwUnsupportedSyntax

universe u_1

open GSSpectral MeasureTheory Metric Module
open scoped ENNReal

/-! ## Elementary lemmas (content.tex: `L:repro`, `L:orth`, `L:radAvg`, `L:weight`, `L:exponent`) -/

#lock_stmt LPData.reproducing :
  ∀ {X : Type u_1} (D : LPData X) (j : ℤ) (x : X), Θ̂[D] j x * Ψ̂[D] j x = Ψ̂[D] j x

#lock_stmt LPData.theta_le_one : ∀ {X : Type u_1} (D : LPData X) (j : ℤ) (x : X), Θ̂[D] j x ≤ 1

#lock_stmt LPData.sum_theta :
  ∀ {X : Type u_1} (D : LPData X) (x : X), HasSum (fun j => Θ̂[D] j x) 3

#lock_stmt LPData.sum_theta_sq_le :
  ∀ {X : Type u_1} (D : LPData X) (x : X),
    Summable (fun j => Θ̂[D] j x ^ 2) ∧ ∑' j, Θ̂[D] j x ^ 2 ≤ 3

#lock_stmt radAvg_le :
  ∀ {r : ℝ}, 0 < r → ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ} {C : ℝ},
    (∀ ε, 0 ≤ f ε) → (∀ ε, f ε ≤ C) → radAvg r f ≤ C

#lock_stmt weight_cmp :
  ∀ {δ t s : ℝ}, 0 ≤ δ → 0 ≤ t → 0 ≤ s →
    (1 + δ * t) ^ s ≤ 2 ^ (s / 2) * (1 + δ ^ 2 * t ^ 2) ^ (s / 2)

#lock_stmt holder_exponent :
  ∀ {n s : ℝ}, 0 < s → s < n → 1 / ((n / s) / (n / s - 1)) - 1 = -(s / n)

/-! ## Spectral Littlewood–Paley bounds (content.tex: `T:LPup`, `T:LPlowdir`) -/

#lock_stmt LPInputs.upper_col :
  ∀ {r : ℝ} (L : LPInputs r), 2 ≤ r ∨ L.comm → ∀ (z : L.E), ⨆ N, L.col z N ≤ L.CK * L.CMT * L.norm z

#lock_stmt LPInputs.upper_row :
  ∀ {r : ℝ} (L : LPInputs r), 2 ≤ r → ∀ (z : L.E), ⨆ N, L.row z N ≤ L.CK * L.CMT * L.norm z

#lock_stmt LPInputs.upper_mix :
  ∀ {r : ℝ} (L : LPInputs r), r < 2 → ∀ (z : L.E), ⨆ N, L.mix z N ≤ L.CK * L.CMT * L.norm z

#lock_stmt LPDirect.lower_col_direct :
  ∀ {r : ℝ} {L : LPInputs r} (D : LPDirect L), L.comm →
    ∀ (z : L.E), L.norm z ≤ L.CMT * D.CKu * D.sqColΨ z

#lock_stmt LPDirect.lower_cap_direct :
  ∀ {r : ℝ} {L : LPInputs r} (D : LPDirect L), 2 ≤ r →
    ∀ (z : L.E), L.norm z ≤ L.CMT * D.CKu * D.sqCapΨ z

#lock_stmt LPDirect.lower_mix_direct :
  ∀ {r : ℝ} {L : LPInputs r} (D : LPDirect L), r < 2 →
    ∀ (z : L.E), L.norm z ≤ L.CMT * D.CKu * D.sqMixΨ z

/-! ## Two-sided Littlewood–Paley property (content.tex: `H:LP`, `C:RtoLP`) -/

#lock_stmt LPInputs.upper_cap :
  ∀ {r : ℝ} (L : LPInputs r), 2 ≤ r → ∀ (z : L.E),
    (⨆ N, L.col z N) ≤ L.CK * L.CMT * L.norm z ∧
      (⨆ N, L.row z N) ≤ L.CK * L.CMT * L.norm z

#lock_stmt LPDirect.twoSided_cap :
  ∀ {r : ℝ} {L : LPInputs r} (D : LPDirect L), 2 ≤ r → ∀ (z : L.E),
    ((⨆ N, L.col z N) ≤ L.CK * L.CMT * L.norm z ∧
      (⨆ N, L.row z N) ≤ L.CK * L.CMT * L.norm z) ∧
      L.norm z ≤ L.CMT * D.CKu * D.sqCapΨ z

#lock_stmt LPDirect.twoSided_col :
  ∀ {r : ℝ} {L : LPInputs r} (D : LPDirect L), L.comm → ∀ (z : L.E),
    (⨆ N, L.col z N) ≤ L.CK * L.CMT * L.norm z ∧
      L.norm z ≤ L.CMT * D.CKu * D.sqColΨ z

#lock_stmt LPDirect.twoSided_mix :
  ∀ {r : ℝ} {L : LPInputs r} (D : LPDirect L), r < 2 → ∀ (z : L.E),
    (⨆ N, L.mix z N) ≤ L.CK * L.CMT * L.norm z ∧
      L.norm z ≤ L.CMT * D.CKu * D.sqMixΨ z

/-! ## Classical route (examples.tex: `D:corr`, `P:Cp`, `T:main`) -/

#lock_stmt EndpointData.Cp : {p : ℝ} → EndpointData p → ℝ → Prop

#lock_stmt CorrData.Cp_holds :
  ∀ {p : ℝ} {D : EndpointData p} (H : CorrData D), D.Cp (H.Cq * H.C₂ * H.CFS * H.CLPX * H.CLPY)

#lock_stmt CorrData.endpoint_corr :
  ∀ {p : ℝ} {D : EndpointData p} (H : CorrData D) (x : D.EX),
    D.normAx x ≤ 2 ^ (D.s / 2) * D.CHY * (H.Cq * H.C₂ * H.CFS * H.CLPX * H.CLPY) * D.KA * D.normX x

#lock_stmt CorrData.endpoint_corr_dual :
  ∀ {p : ℝ} {D : EndpointData p}
    (Mq I : ℤ → D.EX → D.EY → ℝ) (SqX : D.EX → ℝ) (SqMY SqY : D.EY → ℝ)
    (Cq C₂ CFS CLPX CLPY : ℝ), 0 ≤ Cq → 0 ≤ C₂ → 0 ≤ CFS → 0 ≤ CLPX → 0 ≤ CLPY →
    (∀ x, 0 ≤ SqX x) → (∀ y, 0 ≤ SqMY y) →
    (∀ j x y, ρ[D] j ^ D.s * D.normW j x y ≤ Cq * Mq j x y) →
    (∀ j x y, Mq j x y ≤ C₂ * I j x y) →
    (∀ x y, Summable (fun j => I j x y) ∧ ∑' j, I j x y ≤ SqMY y * SqX x) →
    (∀ y, SqMY y ≤ CFS * SqY y) →
    (∀ x, SqX x ≤ CLPX * D.normX x) →
    (∀ y, SqY y ≤ CLPY * D.normY y) → ∀ (x : D.EX),
    D.normAx x ≤ 2 ^ (D.s / 2) * D.CHY * (Cq * C₂ * CFS * CLPX * CLPY) * D.KA * D.normX x

/-! ## Row Schwarz domination (content.tex: `L:offdiag`, `L:rowdom`, `C:CSrow`) -/

#lock_stmt offdiag_le_of_block_nonneg :
  ∀ {a β δ d : ℝ}, 0 ≤ d → δ ≤ d * β →
    (∀ t : ℝ, 0 ≤ a - 2 * t * β + t ^ 2 * δ) → β ≤ d * a

#lock_stmt ActionDominationData.row_domination :
  ∀ (H : ActionDominationData) {r : ℝ} {k : H.Ker} {z : H.E} {b : H.Test},
    0 < r → H.loc r k → H.rowQ k z b ≤ H.ballQ r z b

#lock_stmt ActionDominationData.corr_cs_row :
  ∀ (H : ActionDominationData) {r : ℝ} {z : H.E} {b : H.Test} {ξ : H.Xi},
    0 < r → H.corrQ r z b ξ ≤ H.normξ ξ ^ 2 * H.ballQ r z b

/-! ## Classical reference (classical.tex: `GS:L21o`, `GS:L21`, `GS:pw`, `GS:T22`) -/

#lock_stmt Classical.lemma21_origin :
  ∀ {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {s q : ℝ},
    0 < s → s < finrank ℝ E → (finrank ℝ E : ℝ) / s < q →
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ g : E → ℝ≥0∞, AEMeasurable g μ → ∀ A : ℝ≥0∞,
      (∀ r > 0, ∫⁻ y in ball 0 r, g y ^ q ∂μ ≤ A ^ q * μ (ball 0 r)) → ∀ a : ℝ≥0∞,
      a * μ {y | a < g y / ENNReal.ofReal ((1 + ‖y‖) ^ s)} ^ (s / finrank ℝ E) ≤ C * A

#lock_stmt Classical.lemma21 :
  ∀ {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {s q : ℝ},
    0 < s → s < finrank ℝ E → (finrank ℝ E : ℝ) / s < q →
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E → ℝ≥0∞, Measurable f → ∀ (x : E) (j : ℤ) (A : ℝ≥0∞),
      (∀ r > 0, ∫⁻ z in ball x r, f z ^ q ∂μ ≤ A ^ q * μ (ball x r)) → ∀ a : ℝ≥0∞,
      a * μ {y | a < f (x + (2 : ℝ) ^ (-j) • y) / ENNReal.ofReal ((1 + ‖y‖) ^ s)} ^
        (s / finrank ℝ E) ≤ C * A

#lock_stmt Classical.GSData.pointwise :
  ∀ {p : ℝ} (D : Classical.GSData p) (f : D.F) (j : ℤ) (x : D.Pt),
    D.DT f j x ≤ D.C21 * D.CK * D.K * D.MTh f j x

#lock_stmt Classical.GSData.endpoint_ge_two :
  ∀ {p : ℝ} (D : Classical.GSData p), 2 ≤ p → ∀ (f : D.F),
    D.normTf f ≤ D.CLP * (D.C21 * D.CK * D.K) * D.CFS * D.CLPΘ * D.normF f

#lock_stmt Classical.GSData.endpoint_dual :
  ∀ {p : ℝ} (D : Classical.GSData p), 2 ≤ p → ∀ {X : Type} (normT norm : X → ℝ≥0∞),
    (∀ B, (∀ g, D.normTf g ≤ B * D.normF g) → ∀ x, normT x ≤ B * norm x) → ∀ (x : X),
    normT x ≤ D.CLP * (D.C21 * D.CK * D.K) * D.CFS * D.CLPΘ * norm x

/-! ## External axioms (`GSSpectral/External.lean`; content.tex: `H:Kh`, `T:JX`, `T:RI`) -/

universe u v w

open scoped NNReal

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.khintchine_capNorm_le_radMoment :
    ∀ r : ℝ≥0, 2 ≤ r → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ → ∀ (n : ℕ) (z : Fin n → M.toStarSubalgebra),
      (∀ i, traceGauge τ r (z i) < ∞) → capNorm τ r z ≤ C * radMoment τ r z

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.radMoment_le_khintchine_capNorm :
    ∀ r : ℝ≥0, 2 ≤ r → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ → ∀ (n : ℕ) (z : Fin n → M.toStarSubalgebra),
      (∀ i, traceGauge τ r (z i) < ∞) → radMoment τ r z ≤ C * capNorm τ r z

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.maximalErgodic_dual :
    ∀ p : ℝ≥0, 1 < p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsNSFTrace M τ → IsJXSemigroup M τ T →
      ∀ (n : ℕ) (a : Fin n → M.toStarSubalgebra) (s : Fin n → ℝ≥0) (b : M.toStarSubalgebra),
      (∀ i, 0 ≤ a i) → 0 ≤ b →
      ∑ i, τ (CFC.sqrt (a i) * T (s i) b * CFC.sqrt (a i)) ≤
        C * traceGauge τ p.conjExponent (∑ i, a i) * traceGauge τ p b

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.lorentz_hausdorffYoung :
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

/-! ### Fack–Kosaki properties of singular values (content.tex: `Ext:FK`) -/

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.singVal_star :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (a : M.toStarSubalgebra) (t : ℝ), 0 < t → singVal τ (star a) t = singVal τ a t

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.singVal_add_le :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (a b : M.toStarSubalgebra) (s t : ℝ), 0 < s → 0 < t →
      singVal τ (a + b) (s + t) ≤ singVal τ a s + singVal τ b t

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.lintegral_singVal_rpow :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (p : ℝ≥0), 0 < p → ∀ a : M.toStarSubalgebra,
      ∫⁻ t in Set.Ioi (0 : ℝ), singVal τ a t ^ (p : ℝ) = τ (CFC.abs a ^ p)

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.traceGauge_one_mul_le_lintegral_singVal :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ a b : M.toStarSubalgebra, traceGauge τ 1 (a * b) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), singVal τ a t * singVal τ b t

/-! ## Concrete Littlewood–Paley inequalities (`GSSpectral/Operator/LittlewoodPaley.lean`;
content.tex: `S:concreteLP`) -/

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.trace_sqrt_mul_sqrt_le :
    ∀ p : ℝ≥0, 1 < p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ a b : M.toStarSubalgebra, 0 ≤ a → 0 ≤ b →
      τ (CFC.sqrt a * b * CFC.sqrt a) ≤
        C * traceGauge τ p.conjExponent a * traceGauge τ p b

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.capNorm_le_of_signSum_le :
    ∀ r : ℝ≥0, 2 ≤ r → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (n : ℕ) (z : Fin n → M.toStarSubalgebra) (B : ℝ≥0∞),
      (∀ i, traceGauge τ r (z i) < ∞) →
      (∀ ε : Fin n → Bool, traceGauge τ r (∑ i, (if ε i then (1 : ℂ) else -1) • z i) ≤ B) →
      capNorm τ r z ≤ C * B

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.traceGauge_sum_le_capNorm :
    ∀ r : ℝ≥0, 2 ≤ r → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (n : ℕ) (Θ : Fin n → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (K : ℝ≥0)
        (w : Fin n → M.toStarSubalgebra),
      (∀ (ε : Fin n → Bool) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ r (∑ i, (if ε i then (1 : ℂ) else -1) • Θ i x) ≤ K * traceGauge τ r x) →
      (∀ i, traceGauge τ 2 (w i) < ∞) → (∀ i, Θ i (w i) = w i) →
      traceGauge τ r (∑ i, w i) ≤ C * K * capNorm τ r w

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.signSum_le_of_hasMikhlinCalculus :
    ∀ (N : ℕ) (θ : ℝ → ℂ) (α β a : ℝ), 0 < α → 1 < a → ContDiff ℝ N θ →
      tsupport θ ⊆ Set.Icc α β → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (r CHM : ℝ≥0)
      (mult : (ℝ → ℂ) → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      HasMikhlinCalculus M τ r N CHM mult →
      ∀ (n : ℕ) (κ : Fin n → ℝ), (∀ i, 0 < κ i) → (∀ i j, i < j → a * κ i ≤ κ j) →
      (∀ (ε : Fin n → Bool) (z : M.toStarSubalgebra),
        mult (fun l => ∑ i, (if ε i then (1 : ℂ) else -1) * θ (l / κ i)) z =
          ∑ i, (if ε i then (1 : ℂ) else -1) • mult (fun l => θ (l / κ i)) z) →
      ∀ (ε : Fin n → Bool) (z : M.toStarSubalgebra), traceGauge τ 2 z < ∞ →
        traceGauge τ r (∑ i, (if ε i then (1 : ℂ) else -1) • mult (fun l => θ (l / κ i)) z) ≤
          C * CHM * traceGauge τ r z

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.littlewoodPaley_of_hasMikhlinCalculus :
    ∀ r : ℝ≥0, 2 ≤ r → ∀ (N : ℕ) (θ : ℝ → ℂ) (α β a : ℝ), 0 < α → 1 < a → ContDiff ℝ N θ →
      tsupport θ ⊆ Set.Icc α β → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (CHM : ℝ≥0)
      (mult : (ℝ → ℂ) → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsNSFTrace M τ → HasMikhlinCalculus M τ r N CHM mult →
      ∀ (n : ℕ) (κ : Fin n → ℝ) (Ψ : Fin n → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      (∀ i, 0 < κ i) → (∀ i j, i < j → a * κ i ≤ κ j) →
      (∀ (ε : Fin n → Bool) (z : M.toStarSubalgebra),
        mult (fun l => ∑ i, (if ε i then (1 : ℂ) else -1) * θ (l / κ i)) z =
          ∑ i, (if ε i then (1 : ℂ) else -1) • mult (fun l => θ (l / κ i)) z) →
      (∀ i z, traceGauge τ 2 z < ∞ → traceGauge τ 2 (mult (fun l => θ (l / κ i)) z) < ∞) →
      (∀ i z, traceGauge τ 2 z < ∞ → traceGauge τ 2 (Ψ i z) < ∞) →
      (∀ i z, traceGauge τ 2 z < ∞ → mult (fun l => θ (l / κ i)) (Ψ i z) = Ψ i z) →
      ∀ z : M.toStarSubalgebra, traceGauge τ 2 z < ∞ →
        capNorm τ r (fun i => mult (fun l => θ (l / κ i)) z) ≤ C * CHM * traceGauge τ r z ∧
        traceGauge τ r (∑ i, Ψ i z) ≤ C * CHM * capNorm τ r (fun i => Ψ i z)

/-! ## Truncated `L^p` bound (`GSSpectral/Operator/LpBound.lean`; content.tex: `CLP:sq`,
`CLP:pieces`) -/

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.capNorm_le_of_oneScale :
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
      capNorm τ (2 * t) a ≤ C * Q * capNorm τ (2 * t) z

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.traceGauge_sum_pieces_le :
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
        traceGauge τ (2 * t) (∑ i, S i x) ≤ C * K ^ 2 * Q * traceGauge τ (2 * t) x

/-! ## One-scale estimate and truncated Main Theorem (`GSSpectral/Operator/OneScale.lean`,
`OneScaleBound.lean`, `QuadraticForm.lean`, `MainBound.lean`; content.tex: `S:concreteOS`) -/

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.linearMap_star_mul_eq_corr :
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {H' : Type v} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
      {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞} {M' : VonNeumannAlgebra H'}
      {τ' : M'.toStarSubalgebra → ℝ≥0∞}
      {hτ : IsTrace τ} {hτ' : IsTrace τ'}
    (Φ : FourierPair M τ M' τ' hτ hτ') (B : domain τ')
    (S : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (_ : Φ.IsMultiplier B S) (z y : domain τ),
      ∃ h : star (Φ.corr z y) * Φ.Finv B ∈ domain τ,
      hτ.linearMap ⟨star (y : M.toStarSubalgebra) * S z,
          hτ.mul_mem_domain_right (S z) (star_mem_domain y.2)⟩ =
        hτ.linearMap ⟨star (Φ.corr z y) * Φ.Finv B, h⟩

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.lorentzGauge_mul_weight_le_maxOrigin :
    ∀ n s : ℝ≥0, s < n → n < 2 * s → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ → ∀ (V : ℝ≥0), 0 < V →
      ∀ (D : LengthPVM M τ n V) (ρ : ℝ≥0), 0 < ρ → ∀ z : M.toStarSubalgebra,
      ((ρ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) *
          lorentzGauge τ (z * D.func (weightSymbol s ρ)) ((n / s : ℝ≥0) : ℝ≥0∞) ∞ ≤
        C * ((V ^ ((s / n : ℝ) - 1 / 2) : ℝ≥0) : ℝ≥0∞) * maxOrigin D z

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.traceGauge_one_mul_le_lorentzGauge :
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℝ≥0∞}
      (_ : IsNSFTrace M τ) (r : ℝ≥0) (_ : 1 < r)
    (a b : M.toStarSubalgebra),
      traceGauge τ 1 (a * b) ≤
      lorentzGauge τ a (r : ℝ≥0∞) ∞ * lorentzGauge τ b (r.conjExponent : ℝ≥0∞) 1

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.exists_kernel_lorentzGauge_le :
    ∀ n s : ℝ≥0, s < n → n < 2 * s → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (H' : Type v) [NormedAddCommGroup H']
      [InnerProductSpace ℂ H'] [CompleteSpace H'] (M : VonNeumannAlgebra H)
      (M' : VonNeumannAlgebra H') (τ : M.toStarSubalgebra → ℝ≥0∞)
      (τ' : M'.toStarSubalgebra → ℝ≥0∞) (hτ : IsNSFTrace M τ) (hτ' : IsNSFTrace M' τ')
      (Φ : FourierPair M τ M' τ' hτ.1 hτ'.1) (V : ℝ≥0) (D : LengthPVM M τ n V) (ρ : ℝ≥0)
      (B B' : domain τ'), Φ.IsBessel D s ρ B B' →
      ∃ K : M.toStarSubalgebra, Φ.Finv B = D.func (weightSymbol s ρ) * K ∧
        lorentzGauge τ K ((n / s).conjExponent : ℝ≥0∞) 1 ≤
          C * lorentzGauge τ' (B' : M'.toStarSubalgebra) ((n / s : ℝ≥0) : ℝ≥0∞) 1

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.quadraticForm_le_iSup_semigroup :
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
              ⨆ t, τ (CFC.sqrt (x * star x) * T t b * CFC.sqrt (x * star x))

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.traceGauge_sum_pieces_le_of_two_lt :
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
            traceGauge τ p x

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.traceGauge_two_sum_pieces_le :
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
          ((C * CHM ^ 2 * K * V ^ (s / n : ℝ) : ℝ≥0) : ℝ≥0∞) * traceGauge τ 2 x

open TauCeti GSSpectral.Operator in
#lock_stmt Operator.traceGauge_sum_pieces_le_of_lt_two :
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
            traceGauge τ p x

open TauCeti GSSpectral.Operator in
open scoped ComplexOrder CStarAlgebra in
#lock_stmt Operator.martingaleTransform_le :
    ∀ p : ℝ≥0, 1 < p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ → τ 1 < ∞ →
      ∀ E : ℕ → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra,
      (∀ m, IsTraceExpectation M τ (E m)) → (∀ j k, j ≤ k → (E j).comp (E k) = E k) →
      ∀ (n : ℕ) (c : ℕ → ℂ), (∀ i, ‖c i‖ ≤ 1) → ∀ x : M.toStarSubalgebra,
      traceGauge τ p (∑ i ∈ Finset.range n, c i • (E i x - E (i + 1) x) + c n • E n x) ≤
        C * traceGauge τ p x

open TauCeti GSSpectral.Operator in
open scoped ComplexOrder CStarAlgebra in
#lock_stmt Operator.finiteTrace_rotaDilation :
    ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsNSFTrace M τ → τ 1 < ∞ → IsJXSemigroup M τ T → (∀ t, T t 1 = 1) →
      (∀ t, ∃ Φ : M.toStarSubalgebra →CP M.toStarSubalgebra, ∀ x, Φ x = T t x) →
      HasRotaDilation M τ T

open TauCeti GSSpectral.Operator in
open scoped ComplexOrder CStarAlgebra in
#lock_stmt Operator.traceGauge_interpolation :
    ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (p q : ℝ≥0) (θ : ℝ), 2 < q → 0 < θ → θ < 1 → (p : ℝ)⁻¹ = (1 - θ) / 2 + θ / q →
      ∀ (S : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (B₀ B₁ : ℝ≥0),
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (S x) ≤ B₀ * traceGauge τ 2 x) →
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ q (S x) ≤ B₁ * traceGauge τ q x) →
      ∀ x, traceGauge τ 2 x < ∞ →
        traceGauge τ p (S x) ≤ (B₀ : ℝ≥0∞) ^ (1 - θ) * (B₁ : ℝ≥0∞) ^ θ * traceGauge τ p x

open TauCeti GSSpectral.Operator in
open scoped ComplexOrder CStarAlgebra in
#lock_stmt Operator.heatBand_signSum_le_of_finite :
    ∀ p : ℝ≥0, 1 < p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra),
      IsNSFTrace M τ → τ 1 < ∞ → IsJXSemigroup M τ T → (∀ t, T t 1 = 1) →
      (∀ t, ∃ Φ : M.toStarSubalgebra →CP M.toStarSubalgebra, ∀ x, Φ x = T t x) →
      ∀ (k₀ : ℤ) (n : ℕ) (ε : Fin n → Bool) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
      traceGauge τ p (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) •
        (T (4 ^ (k₀ + i)) x - T (4 ^ (k₀ + i + 1)) x)) ≤ C * traceGauge τ p x

open TauCeti GSSpectral.Operator in
open scoped ComplexOrder CStarAlgebra in
#lock_stmt Operator.traceGauge_sum_le :
    ∀ p : ℝ≥0, 2 ≤ p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ {ι : Type} (s : Finset ι) (y : ι → M.toStarSubalgebra),
      traceGauge τ p (∑ i ∈ s, y i) ≤ C * ∑ i ∈ s, traceGauge τ p (y i)

open TauCeti GSSpectral.Operator in
open scoped ComplexOrder CStarAlgebra in
#lock_stmt Operator.traceGauge_sum_apply_le_capNorm :
    ∀ p : ℝ≥0, 2 ≤ p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞), IsNSFTrace M τ →
      ∀ (n : ℕ) (D : Fin n → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (K : ℝ≥0),
      (∀ (ε : Fin n → Bool) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ p (∑ i, (if ε i then (1 : ℂ) else -1) • D i x) ≤ K * traceGauge τ p x) →
      ∀ a : Fin n → M.toStarSubalgebra, (∀ i, traceGauge τ 2 (a i) < ∞) →
        traceGauge τ p (∑ i, D i (a i)) ≤ C * K * capNorm τ p a

open TauCeti GSSpectral.Operator in
open scoped ComplexOrder CStarAlgebra in
#lock_stmt Operator.semigroup_gns :
    ∀ {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
    (hτ : IsNSFTrace M τ) (hT : IsJXSemigroup M τ T),
    ∃ U : ℝ≥0 → (hτ.1.GNS →L[ℂ] hτ.1.GNS),
      (∀ t (x : hτ.1.sqIntegrableSubmodule), ∃ h : T t x ∈ hτ.1.sqIntegrableSubmodule,
        U t (hτ.1.toGNS x) = hτ.1.toGNS ⟨T t x, h⟩) ∧
      (∀ s t, U (s + t) = U s * U t) ∧ (∀ t, star (U t) = U t) ∧ ∀ t, ‖U t‖ ≤ 1

open TauCeti GSSpectral.Operator in
open scoped ComplexOrder CStarAlgebra in
#lock_stmt Operator.heatBand_multiplier_le_of_two_lt :
    ∀ p : ℝ≥0, 2 < p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
      (A : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (K Q : ℝ≥0),
      IsNSFTrace M τ → IsJXSemigroup M τ T →
      -- signs do not matter at the exponent `2p` (Step 1)
      (∀ (k₀ : ℤ) (n : ℕ) (ε : Fin n → Bool) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ (2 * p) (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) •
          (T (4 ^ (k₀ + i)) x - T (4 ^ (k₀ + i + 1)) x)) ≤ K * traceGauge τ (2 * p) x) →
      -- `A` commutes with the semigroup and is bounded on `L²`
      (∀ t x, traceGauge τ 2 x < ∞ → A (T t x) = T t (A x)) →
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (A x) ≤ Q * traceGauge τ 2 x) →
      -- one scale (Step 3): columns, then rows
      (∀ (k : ℤ) (z b : M.toStarSubalgebra), traceGauge τ 2 z < ∞ → 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * (star (T (4 ^ k) (A z) - T (4 ^ (k + 1)) (A z)) *
            (T (4 ^ k) (A z) - T (4 ^ (k + 1)) (A z))) * CFC.sqrt b) ≤
          Q ^ 2 * ⨆ s, τ (CFC.sqrt (star z * z) * T s b * CFC.sqrt (star z * z))) →
      (∀ (k : ℤ) (z b : M.toStarSubalgebra), traceGauge τ 2 z < ∞ → 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * ((T (4 ^ k) (A z) - T (4 ^ (k + 1)) (A z)) *
            star (T (4 ^ k) (A z) - T (4 ^ (k + 1)) (A z))) * CFC.sqrt b) ≤
          Q ^ 2 * ⨆ s, τ (CFC.sqrt (z * star z) * T s b * CFC.sqrt (z * star z))) →
      ∀ (N : ℕ) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ p (((T (4 ^ (-N : ℤ)) - T (4 ^ (N + 1 : ℤ))) ^ 3) (A x)) ≤
          C * (K + 1) ^ 2 * Q * traceGauge τ p x

open TauCeti GSSpectral.Operator in
open scoped ComplexOrder CStarAlgebra in
#lock_stmt Operator.heatBand_multiplier_le_of_lt_two :
    ∀ p : ℝ≥0, 1 < p → p < 2 → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
      (A A' : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (K Q : ℝ≥0)
      (hτ : IsNSFTrace M τ), IsJXSemigroup M τ T →
      -- `A'` is the adjoint of `A` on `L²`
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (A x) < ∞) →
      (∀ x y, traceGauge τ 2 x < ∞ → traceGauge τ 2 y < ∞ →
        ∀ (h : star y * A x ∈ domain τ) (h' : star (A' y) * x ∈ domain τ),
        hτ.1.linearMap ⟨_, h⟩ = hτ.1.linearMap ⟨_, h'⟩) →
      -- signs do not matter at the exponent `2p'` (Step 1)
      (∀ (k₀ : ℤ) (n : ℕ) (ε : Fin n → Bool) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ (2 * p.conjExponent) (∑ i : Fin n, (if ε i then (1 : ℂ) else -1) •
          (T (4 ^ (k₀ + i)) x - T (4 ^ (k₀ + i + 1)) x)) ≤
            K * traceGauge τ (2 * p.conjExponent) x) →
      -- `A'` commutes with the semigroup and is bounded on `L²`
      (∀ t x, traceGauge τ 2 x < ∞ → A' (T t x) = T t (A' x)) →
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (A' x) ≤ Q * traceGauge τ 2 x) →
      -- one scale (Step 3): columns, then rows
      (∀ (k : ℤ) (z b : M.toStarSubalgebra), traceGauge τ 2 z < ∞ → 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * (star (T (4 ^ k) (A' z) - T (4 ^ (k + 1)) (A' z)) *
            (T (4 ^ k) (A' z) - T (4 ^ (k + 1)) (A' z))) * CFC.sqrt b) ≤
          Q ^ 2 * ⨆ s, τ (CFC.sqrt (star z * z) * T s b * CFC.sqrt (star z * z))) →
      (∀ (k : ℤ) (z b : M.toStarSubalgebra), traceGauge τ 2 z < ∞ → 0 ≤ b → τ b < ∞ →
        τ (CFC.sqrt b * ((T (4 ^ k) (A' z) - T (4 ^ (k + 1)) (A' z)) *
            star (T (4 ^ k) (A' z) - T (4 ^ (k + 1)) (A' z))) * CFC.sqrt b) ≤
          Q ^ 2 * ⨆ s, τ (CFC.sqrt (z * star z) * T s b * CFC.sqrt (z * star z))) →
      ∀ (N : ℕ) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ p (((T (4 ^ (-N : ℤ)) - T (4 ^ (N + 1 : ℤ))) ^ 3) (A x)) ≤
          C * (K + 1) ^ 2 * Q * traceGauge τ p x

/-! ## The Main Theorem by heat bands and the size of the kernel (`GSSpectral/Operator/KernelMain.lean`;
content.tex: `C:ncsg`, `K:sign`, `K:one`, `K:mt`, `K:mt2`) -/

open TauCeti GSSpectral.Operator in
open scoped ComplexOrder CStarAlgebra TensorProduct in
open UniformSpace in
#lock_stmt Operator.heatBand_kernel_of_two_lt :
    ∀ p : ℝ≥0, 2 < p → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (hτ : IsNSFTrace M τ)
      (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (n C₁ B Q : ℝ≥0)
      (P : ℝ≥0 → Completion (hτ.1.GNS ⊗[ℂ] hτ.1.GNS) →L[ℂ] Completion (hτ.1.GNS ⊗[ℂ] hτ.1.GNS))
      (A : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
      (K : ℤ → hτ.1.sqIntegrableSubmodule ⊗[ℂ] hτ.1.sqIntegrableSubmodule →ₗ[ℂ] ℂ),
      IsJXSemigroup M τ T →
      (∀ t, T t 1 = 1) →
      (∀ t, ∃ Ψ : M.toStarSubalgebra →CP M.toStarSubalgebra, ∀ x, Ψ x = T t x) →
      HeatDominatesBands hτ.1 T n C₁ P →
      (∀ t x, traceGauge τ 2 x < ∞ → A (T t x) = T t (A x)) →
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (A x) ≤ Q * traceGauge τ 2 x) →
      (∀ k : ℤ, IsKernel hτ.1 ((T (4 ^ k) - T (4 ^ (k + 1))).comp A) (K k) ∧
        HasRings hτ.1 n B P (K k)) →
      ∀ (N : ℕ) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ p (((T (4 ^ (-N : ℤ)) - T (4 ^ (N + 1 : ℤ))) ^ 3) (A x)) ≤
          ((C * (Q + NNReal.sqrt C₁ * B) : ℝ≥0) : ℝ≥0∞) * traceGauge τ p x

open TauCeti GSSpectral.Operator in
open scoped ComplexOrder CStarAlgebra TensorProduct in
open UniformSpace in
#lock_stmt Operator.heatBand_kernel_of_lt_two :
    ∀ p : ℝ≥0, 1 < p → p < 2 → ∃ C : ℝ≥0, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
      (τ : M.toStarSubalgebra → ℝ≥0∞) (hτ : IsNSFTrace M τ)
      (T : ℝ≥0 → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra) (n C₁ B Q : ℝ≥0)
      (P : ℝ≥0 → Completion (hτ.1.GNS ⊗[ℂ] hτ.1.GNS) →L[ℂ] Completion (hτ.1.GNS ⊗[ℂ] hτ.1.GNS))
      (A A' : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
      (K' : ℤ → hτ.1.sqIntegrableSubmodule ⊗[ℂ] hτ.1.sqIntegrableSubmodule →ₗ[ℂ] ℂ),
      IsJXSemigroup M τ T →
      (∀ t, T t 1 = 1) →
      (∀ t, ∃ Ψ : M.toStarSubalgebra →CP M.toStarSubalgebra, ∀ x, Ψ x = T t x) →
      HeatDominatesBands hτ.1 T n C₁ P →
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (A x) < ∞) →
      (∀ x y, traceGauge τ 2 x < ∞ → traceGauge τ 2 y < ∞ →
        ∀ (h : star y * A x ∈ domain τ) (h' : star (A' y) * x ∈ domain τ),
        hτ.1.linearMap ⟨_, h⟩ = hτ.1.linearMap ⟨_, h'⟩) →
      (∀ t x, traceGauge τ 2 x < ∞ → A' (T t x) = T t (A' x)) →
      (∀ x, traceGauge τ 2 x < ∞ → traceGauge τ 2 (A' x) ≤ Q * traceGauge τ 2 x) →
      (∀ k : ℤ, IsKernel hτ.1 ((T (4 ^ k) - T (4 ^ (k + 1))).comp A') (K' k) ∧
        HasRings hτ.1 n B P (K' k)) →
      ∀ (N : ℕ) (x : M.toStarSubalgebra), traceGauge τ 2 x < ∞ →
        traceGauge τ p (((T (4 ^ (-N : ℤ)) - T (4 ^ (N + 1 : ℤ))) ^ 3) (A x)) ≤
          ((C * (Q + NNReal.sqrt C₁ * B) : ℝ≥0) : ℝ≥0∞) * traceGauge τ p x
