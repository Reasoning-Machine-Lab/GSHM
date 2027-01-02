import GSSpectral
import Tests.StatementLock

/-!
# Verification gate

Compile-time checks over **every** declaration of the `GSSpectral.*` modules. `lake build` fails if

1. a declaration depends on an axiom outside `standardAxioms ++ externalAxioms` (this includes
   `sorryAx` and the axioms added by `native_decide`);
2. the axioms declared in the project are not exactly `externalAxioms`;
3. a declaration is `opaque`, `unsafe` or `partial`;
4. a definition or structure is new, missing, or differs from its entry in `fingerprints`
   (a changed body, or an added field, which would be a new assumption).

The exact statements of the theorems are checked by `Tests/StatementLock.lean`, imported above.

A fingerprint is the kernel hash of the type and body (for a structure: of the types of its
constructors). It does not see binder names or bracket kinds. A Lean or Mathlib upgrade may change
the hashes without any change in this project; on a mismatch the error prints the current entry.

This file is locked by `.claude/hooks/guard_spec.py`. Changing `externalAxioms` or `fingerprints`
requires explicit approval (CLAUDE.md §1.4, §9).
-/

open Lean Elab Command

namespace GSSpectral.Verify

/-- The axioms of Lean's standard classical logic. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The approved axioms of `GSSpectral/External.lean`. -/
def externalAxioms : List Name := [
  ``Operator.khintchine_capNorm_le_radMoment,
  ``Operator.radMoment_le_khintchine_capNorm,
  ``Operator.maximalErgodic_dual,
  ``Operator.lorentz_hausdorffYoung,
  ``Operator.singVal_star,
  ``Operator.singVal_add_le,
  ``Operator.lintegral_singVal_rpow,
  ``Operator.traceGauge_one_mul_le_lintegral_singVal,
  ``Operator.martingaleTransform_le,
  ``Operator.finiteTrace_rotaDilation,
  ``Operator.traceGauge_interpolation]

/-- The approved definitions and structures, with their fingerprints. -/
def fingerprints : List (Name × UInt64) := [
  (`GSSpectral.ActionDominationData, 4715879951330296008),
  (`GSSpectral.Classical.GSData, 412966792446045746),
  (`GSSpectral.CorrData, 5386650465129020581),
  (`GSSpectral.EndpointData, 3396795473964934258),
  (`GSSpectral.EndpointData.Cp, 12640410313190123903),
  (`GSSpectral.LPData, 18122797079204234099),
  (`GSSpectral.LPData.Θ, 438001581160569241),
  (`GSSpectral.LPDirect, 8192970049145646363),
  (`GSSpectral.LPDuality, 5496721916499545080),
  (`GSSpectral.LPInputs, 173015219658810059),
  (`GSSpectral.Operator.besselSymbol, 6322706706755899668),
  (`GSSpectral.Operator.capNorm, 10004636002864137675),
  (`GSSpectral.Operator.colNorm, 17824314429493160292),
  (`GSSpectral.Operator.cornerAlgebra, 7314889205708181798),
  (`GSSpectral.Operator.FourierPair, 13499498477276832834),
  (`GSSpectral.Operator.FourierPair.ballAvg, 6425930064117336708),
  (`GSSpectral.Operator.FourierPair.corr, 7095421543635317263),
  (`GSSpectral.Operator.FourierPair.CorrCauchySchwarz, 14526427142359239656),
  (`GSSpectral.Operator.FourierPair.DominatesBalls, 7457244950321474724),
  (`GSSpectral.Operator.FourierPair.IsBessel, 14528364757428377131),
  (`GSSpectral.Operator.FourierPair.IsMultiplier, 3795551229870944371),
  (`GSSpectral.Operator.HasMikhlinCalculus, 17544743658570094267),
  (`GSSpectral.Operator.HasRings, 12943318089470166995),
  (`GSSpectral.Operator.HasRotaDilation, 16588589131996732900),
  (`GSSpectral.Operator.HeatDominatesBands, 7518103832415744387),
  (`GSSpectral.Operator.IsBandSystem, 5872020353673690119),
  (`GSSpectral.Operator.IsJXSemigroup, 11514822110315286919),
  (`GSSpectral.Operator.IsKernel, 9619062779584725291),
  (`GSSpectral.Operator.IsNSFTrace, 3838776277643581367),
  (`GSSpectral.Operator.IsSmooth, 15442531010593037470),
  (`GSSpectral.Operator.IsSmoothAtScales, 16380972183072981835),
  (`GSSpectral.Operator.IsTraceExpectation, 8673830090895320605),
  (`GSSpectral.Operator.LengthPVM, 15348411493355809205),
  (`GSSpectral.Operator.LengthPVM.ball, 2885863835211746217),
  (`GSSpectral.Operator.LengthPVM.func, 12214578981905444997),
  (`GSSpectral.Operator.lorentzGauge, 6251170394686555391),
  (`GSSpectral.Operator.maxOrigin, 4278150615550256643),
  (`GSSpectral.Operator.mikNorm, 9719057048824273276),
  (`GSSpectral.Operator.pairVec, 2220285989291645165),
  (`GSSpectral.Operator.radMoment, 12023427156499627879),
  (`GSSpectral.Operator.rowNorm, 10034203564740187225),
  (`GSSpectral.Operator.singVal, 6437474685101617038),
  (`GSSpectral.Operator.weightSymbol, 12903799881584142510),
  (`GSSpectral.radAvg, 4006211595602881258)]

/-- `true` for declarations that Lean generates from a structure or a notation. -/
def isGenerated (env : Environment) (n : Name) (type : Expr) : Bool :=
  n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n ||
    (n matches .str _ "ctorIdx" | .str _ "noConfusionType") ||
    type.isConstOf ``ParserDescr || type.isConstOf ``TrailingParserDescr

/-- The fingerprint of a definition or inductive type; `none` for any other declaration. -/
def fingerprint? (env : Environment) : ConstantInfo → Option UInt64
  | .defnInfo d =>
      if isGenerated env d.name d.type then none else some (mixHash d.type.hash d.value.hash)
  | .inductInfo d => some <| d.ctors.foldl (init := d.type.hash) fun h c =>
      mixHash h ((env.find? c).elim 0 (·.type.hash))
  | _ => none

/-- Runs all checks and throws one error listing every violation. -/
def verify : CoreM Unit := do
  let env ← getEnv
  let allowed := standardAxioms ++ externalAxioms
  let mut errors : Array MessageData := #[]
  let mut declared : NameSet := {}
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    unless (`GSSpectral).isPrefixOf env.header.moduleNames[i]! do continue
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | throwError "declaration {n} not found"
      count := count + 1
      if ci.isUnsafe then errors := errors.push m!"unsafe declaration: {n}"
      if ci.isPartial then errors := errors.push m!"partial declaration: {n}"
      if ci matches .opaqueInfo _ then errors := errors.push m!"opaque declaration: {n}"
      if ci matches .axiomInfo _ then
        declared := declared.insert n
        unless externalAxioms.contains n do errors := errors.push m!"unapproved axiom: {n}"
      let bad := (← collectAxioms n).filter (!allowed.contains ·)
      unless bad.isEmpty do errors := errors.push m!"{n} depends on forbidden axioms {bad}"
      if let some h := fingerprint? env ci then
        seen := seen.insert n
        match fingerprints.lookup n with
        | none => errors := errors.push m!"unapproved definition:\n  (`{n}, {h}),"
        | some h' => unless h == h' do
            errors := errors.push m!"definition changed (expected {h'}):\n  (`{n}, {h}),"
  if count == 0 then errors := errors.push "no GSSpectral declarations found"
  for n in externalAxioms do
    unless declared.contains n do errors := errors.push m!"approved axiom not declared: {n}"
  for (n, _) in fingerprints do
    unless seen.contains n do errors := errors.push m!"approved definition missing: {n}"
  unless errors.isEmpty do
    throwError "verification failed ({errors.size} problems)\n\
      {MessageData.joinSep errors.toList "\n"}"

run_cmd liftCoreM verify

end GSSpectral.Verify
