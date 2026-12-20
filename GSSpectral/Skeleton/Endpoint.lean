module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import GSSpectral.Notation

/-!
# Endpoint estimate from `(C_p)` (blueprint `P:reduce`) as a deduction

The structure `EndpointData` records the scalar quantities in the proof of Proposition `P:reduce`
of the blueprint (`blueprint/src/content.tex`) and, as fields, the scale-localized results
(blueprint Section `S:C`) that the proof uses.
No global axioms are introduced: every input is an explicit hypothesis, so
`#print axioms endpoint` shows only Lean's own axioms.

What is checked: the deduction of Proposition `P:reduce` from Lemmas `L:decomp`, `L:scale`(b),
`L:kernel`, the Hölder step `E:Holder` (together: Lemma `L:onescale`, the local step `hscale`),
the norming property of `L^{p'}` and the correlation estimate `(C_p)` (Definition `D:corr`),
including the bookkeeping of the scale factors `ρ_j^{± s}` and of the constants.

`(C_p)` is a hypothesis (`hCp`) here. It is derived from the fields of `CorrData` in
`Correlation.lean` (`CorrData.Cp_holds`, Proposition `P:Cp`), and `CorrData.endpoint_corr`
is Theorem `T:main`.

What is *not* checked: the fields themselves (they are proved on paper in the blueprint,
Section `S:C`, not in Lean).
-/

@[expose] public section

namespace GSSpectral

namespace EndpointData

variable {p : ℝ}

/-- **Definition `D:corr`**: the correlation estimate `(C_p)` with constant `Ccorr`. A predicate,
not a field: `CorrData.Cp_holds` (Proposition `P:Cp`) derives it from structure fields. -/
def Cp (D : EndpointData p) (Ccorr : ℝ) : Prop :=
  ∀ x y, Summable (fun j => ρ[D] j ^ D.s * D.normW j x y) ∧
    ∑' j, ρ[D] j ^ D.s * D.normW j x y ≤ Ccorr * D.normX x * D.normY y

/-- **Proposition `P:reduce`** (endpoint estimate from `(C_p)`):
`‖A x‖_p ≤ 2^{s/2} C_{n/s} C_corr K(A) ‖x‖_p`. -/
theorem endpoint (D : EndpointData p) (Ccorr : ℝ) (hC : 0 ≤ Ccorr) (hCp : D.Cp Ccorr)
    (x : D.EX) :
    D.normAx x ≤ 2 ^ (D.s / 2) * D.CHY * Ccorr * D.KA * D.normX x := by
  set c := 2 ^ (D.s / 2) * D.CHY * D.KA with hc
  have hc0 : 0 ≤ c := by
    have : (0 : ℝ) ≤ 2 ^ (D.s / 2) := Real.rpow_nonneg (by norm_num) _
    have := D.CHY_nonneg
    have := D.KA_nonneg
    positivity
  -- each scale is bounded by `c · ρ_j^s ‖W_j‖`
  have hscale : ∀ j y, D.pairScale j x y ≤ c * (ρ[D] j ^ D.s * D.normW j x y) := by
    intro j y
    calc D.pairScale j x y ≤ D.normW j x y * D.normK j := D.holder j x y
      _ ≤ D.normW j x y * (2 ^ (D.s / 2) * D.CHY * ρ[D] j ^ D.s * D.KA) :=
          mul_le_mul_of_nonneg_left (D.kernel j) (D.normW_nonneg j x y)
      _ = c * (ρ[D] j ^ D.s * D.normW j x y) := by rw [hc]; ring
  have hmain : ∀ y, D.normY y ≤ 1 →
      D.pairAbs x y ≤ c * Ccorr * D.normX x := by
    intro y hy
    obtain ⟨hsum, hbound⟩ := hCp x y
    have hsumc : Summable (fun j => c * (ρ[D] j ^ D.s * D.normW j x y)) := hsum.mul_left c
    have hsumS : Summable (fun j => D.pairScale j x y) :=
      Summable.of_nonneg_of_le (fun j => D.pairScale_nonneg j x y) (fun j => hscale j y) hsumc
    calc D.pairAbs x y ≤ ∑' j, D.pairScale j x y := D.decomp x y hsumS
      _ ≤ ∑' j, c * (ρ[D] j ^ D.s * D.normW j x y) :=
          hsumS.tsum_le_tsum (fun j => hscale j y) hsumc
      _ = c * ∑' j, ρ[D] j ^ D.s * D.normW j x y := tsum_mul_left
      _ ≤ c * (Ccorr * D.normX x * D.normY y) :=
          mul_le_mul_of_nonneg_left hbound hc0
      _ ≤ c * (Ccorr * D.normX x * 1) := by
          apply mul_le_mul_of_nonneg_left _ hc0
          exact mul_le_mul_of_nonneg_left hy (mul_nonneg hC (D.normX_nonneg x))
      _ = c * Ccorr * D.normX x := by ring
  have hB : 0 ≤ c * Ccorr * D.normX x := mul_nonneg (mul_nonneg hc0 hC) (D.normX_nonneg x)
  calc D.normAx x ≤ c * Ccorr * D.normX x := D.norming x _ hB hmain
    _ = 2 ^ (D.s / 2) * D.CHY * Ccorr * D.KA * D.normX x := by rw [hc]; ring

end EndpointData

end GSSpectral
