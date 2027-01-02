module

public import GSSpectral.Elementary.Reproducing
public import GSSpectral.Skeleton.LittlewoodPaley
public import GSSpectral.Operator.LittlewoodPaley

/-!
# Spectral Littlewood–Paley: definitions, properties, and bounds

This module collects the Littlewood–Paley surface of the project (blueprint `S:LPtheory`).

## Definition (spectral decomposition)
* `GSSpectral.LPData` — bands `E_j`, cutoffs `Ψ_j`, disjointness and partition of unity
  (blueprint `D:LP`, `Defs.lean`).
* `GSSpectral.LPData.Θ` / notation `Θ̂[D] j` — the enlarged cutoff `Θ_j = Ψ_{j-1}+Ψ_j+Ψ_{j+1}`
  (blueprint `D:LP`).

## Elementary properties
* `LPData.reproducing` — `Θ_j Ψ_j = Ψ_j` (blueprint `L:repro`).
* `LPData.theta_le_one`, `LPData.sum_theta`, `LPData.sum_theta_sq_le` — almost orthogonality
  `0 ≤ Θ_j ≤ 1`, `∑_j Θ_j = 3`, `∑_j Θ_j^2 ≤ 3` (blueprint `L:orth`).
* `LPData.sum_lintegral_theta_sq_le` — integrated `L²` square-function bound.
* `radAvg`, `radAvg_le`, `avg_le_radAvg` — Rademacher averages / power means
  (blueprint `L:radAvg`).

## Abstract $L^p$ bounds (deductions from explicit inputs)
* `LPInputs` — exponent `r`, norms, and the analytic inputs: Rademacher property `mt` (`H:MT`)
  and Khintchine fields `khinCol/khinRow/khinMix` (`H:Kh`).
* `LPInputs.upper_col/upper_row/upper_mix` — upper Littlewood–Paley bounds (blueprint `T:LPup`).
* `LPDirect` — randomization/Fatou/reverse-Khintchine data for the direct lower bound.
* `LPDirect.lower_col_direct/lower_cap_direct/lower_mix_direct` — direct lower bounds
  (blueprint `T:LPlowdir`).
* `LPDuality.lower_col/lower_cap` — dual-route lower bounds (blueprint `T:LPlow`).

## Concrete operator $L^p$ bounds (bounded elements, `r ≥ 2`)
* `Operator.capNorm_le_of_signSum_le`, `Operator.traceGauge_sum_le_capNorm`,
  `Operator.signSum_le_of_hasMikhlinCalculus`, `Operator.littlewoodPaley_of_hasMikhlinCalculus`
  — truncated concrete Littlewood–Paley bounds from Mikhlin calculus and Khintchine/JX axioms.

The theorems below package the abstract two-sided property used by the main chain (`H:LP`,
`C:RtoLP`) as checked deductions from the Rademacher property and Khintchine inputs.
-/

@[expose] public section

namespace GSSpectral

namespace LPInputs

variable {r : ℝ}

/-- **Property `H:LP` (upper, column∩row norm, `r ≥ 2`)** as a checked deduction: the
Rademacher property and the column/row Khintchine bounds give the two-sided-capable upper
square-function bound at exponent `r ≥ 2`. This is the upper half of Corollary `C:RtoLP`. -/
theorem upper_cap (L : LPInputs r) (h : 2 ≤ r) (z : L.E) :
    (⨆ N, L.col z N) ≤ L.CK * L.CMT * L.norm z ∧
      (⨆ N, L.row z N) ≤ L.CK * L.CMT * L.norm z :=
  ⟨L.upper_col (Or.inl h) z, L.upper_row h z⟩

end LPInputs

namespace LPDirect

variable {r : ℝ} {L : LPInputs r}

/-- **Corollary `C:RtoLP` / property `H:LP` (`r ≥ 2`)**, packaged form: the Rademacher property
(`LPInputs.mt`) and the Khintchine inputs yield the two-sided Littlewood–Paley bounds at an
exponent `r ≥ 2` (upper column∩row for `Θ_j z`, lower column∩row for `Ψ_j z`), with the
explicit constants of Theorems `T:LPup` and `T:LPlowdir`. -/
theorem twoSided_cap (D : LPDirect L) (h : 2 ≤ r) (z : L.E) :
    ((⨆ N, L.col z N) ≤ L.CK * L.CMT * L.norm z ∧
      (⨆ N, L.row z N) ≤ L.CK * L.CMT * L.norm z) ∧
      L.norm z ≤ L.CMT * D.CKu * D.sqCapΨ z :=
  ⟨L.upper_cap h z, D.lower_cap_direct h z⟩

/-- **Corollary `C:RtoLP`** in the commutative/column case: upper column bound and lower
column bound. -/
theorem twoSided_col (D : LPDirect L) (h : L.comm) (z : L.E) :
    (⨆ N, L.col z N) ≤ L.CK * L.CMT * L.norm z ∧
      L.norm z ≤ L.CMT * D.CKu * D.sqColΨ z :=
  ⟨L.upper_col (Or.inr h) z, D.lower_col_direct h z⟩

/-- **Corollary `C:RtoLP`** in the `r < 2` case: upper column+row bound and lower column+row
bound. -/
theorem twoSided_mix (D : LPDirect L) (h : r < 2) (z : L.E) :
    (⨆ N, L.mix z N) ≤ L.CK * L.CMT * L.norm z ∧
      L.norm z ≤ L.CMT * D.CKu * D.sqMixΨ z :=
  ⟨L.upper_mix h z, D.lower_mix_direct h z⟩

end LPDirect

end GSSpectral
