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
