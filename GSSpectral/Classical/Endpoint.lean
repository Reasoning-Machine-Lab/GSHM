module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Grafakos–Slavíková, Theorem 2.2 (the endpoint `s ∈ (n/2, n)`) as a deduction

`GSData` records the quantities in the proof of GS Theorem 2.2, in the paper's notation, and,
as fields, the steps of the proof that are not proved here. Lean checks the order of the steps,
that the bound is pointwise in `x` before the square functions are taken, and the constants.

Steps of the paper (Remark `R:classical` of the main blueprint numbers them GS1–GS6):

* `GS12` — GS1 (`Δ_j T_σ f(x) = ∫ (Δ_j^Θ f)(x + 2^{-j} y) k_j(y) dy`) followed by GS2
  (Hölder in `L^{n/s,∞}_y × L^{(n/s)',1}_y` at the fixed point `x`);
* `GS3` — GS Lemma 2.1 with `q ∈ (n/s, 2)`. **Proved** in `GSSpectral.Classical.lemma21`
  (with the weak norm and the maximal function written out);
* `GS4` — `‖(1+|y|)^s k_j‖_{L^{(n/s)',1}} ≤ C K` (weight comparison `GSSpectral.weight_cmp`,
  Hausdorff–Young in Lorentz spaces, Bessel potentials);
* `sq_le` — the square-function norm `‖(∑_j |F_j|²)^{1/2}‖_{L^p}` is monotone and homogeneous;
* `lp_lower`, `lp_upper` — the Littlewood–Paley theorem for `Δ_j` and `Δ_j^Θ`;
* `fs` — the Fefferman–Stein inequality in `L^{p/q}(ℓ^{2/q})`, used for `p ≥ 2 > q`;
* GS6 (duality for `p < 2`) — `GSData.endpoint_dual`.
-/

@[expose] public section

namespace GSSpectral.Classical

/-- Quantities and inputs of the proof of GS Theorem 2.2 for a fixed exponent `p`. -/
structure GSData (p : ℝ) where
  /-- points of `ℝⁿ` -/
  Pt : Type
  /-- the class of `f` (Schwartz functions) -/
  F : Type
  /-- `normF f = ‖f‖_{Lᵖ}` -/
  normF : F → ℝ
  /-- `normTf f = ‖T_σ f‖_{Lᵖ}` -/
  normTf : F → ℝ
  /-- `DT f j x = |Δ_j T_σ f(x)|` -/
  DT : F → ℤ → Pt → ℝ
  /-- `DTh f j x = |Δ_j^Θ f(x)|` -/
  DTh : F → ℤ → Pt → ℝ
  /-- `MTh f j x = M_{L^q}(Δ_j^Θ f)(x)` -/
  MTh : F → ℤ → Pt → ℝ
  /-- `wn f j x = ‖(Δ_j^Θ f)(x + 2^{-j} y) / (1+|y|)^s‖_{L^{n/s,∞}_y}` -/
  wn : F → ℤ → Pt → ℝ
  /-- `kn j = ‖(1+|y|)^s k_j‖_{L^{(n/s)',1}}`, `k_j = [Ψ̂ σ(2^j ·)]^∨` -/
  kn : ℤ → ℝ
  /-- `Sq G = ‖(∑_j |G_j|²)^{1/2}‖_{Lᵖ}` -/
  Sq : (ℤ → Pt → ℝ) → ℝ
  /-- `K = sup_j ‖(I-Δ)^{s/2}[Ψ̂ σ(2^j ·)]‖_{L^{n/s,1}}` -/
  K : ℝ
  /-- the constant of Lemma 2.1 -/
  C21 : ℝ
  /-- the constant of the kernel bound GS4 -/
  CK : ℝ
  /-- the Littlewood–Paley constants for `Δ_j` (lower) and `Δ_j^Θ` (upper) -/
  CLP : ℝ
  CLPΘ : ℝ
  /-- the Fefferman–Stein constant -/
  CFS : ℝ
  DT_nonneg : ∀ f j x, 0 ≤ DT f j x
  MTh_nonneg : ∀ f j x, 0 ≤ MTh f j x
  kn_nonneg : ∀ j, 0 ≤ kn j
  K_nonneg : 0 ≤ K
  C21_nonneg : 0 ≤ C21
  CK_nonneg : 0 ≤ CK
  CLP_nonneg : 0 ≤ CLP
  CFS_nonneg : 0 ≤ CFS
  /-- GS1 + GS2: kernel formula for `Δ_j T_σ f(x)` and Lorentz Hölder at the point `x` -/
  GS12 : ∀ f j x, DT f j x ≤ wn f j x * kn j
  /-- GS3: Lemma 2.1 (proved as `GSSpectral.Classical.lemma21`) -/
  GS3 : ∀ f j x, wn f j x ≤ C21 * MTh f j x
  /-- GS4: the kernel bound -/
  GS4 : ∀ j, kn j ≤ CK * K
  /-- the square-function norm is monotone and homogeneous -/
  sq_le : ∀ (G H : ℤ → Pt → ℝ) (c : ℝ), 0 ≤ c → (∀ j x, 0 ≤ G j x ∧ G j x ≤ c * H j x) →
    Sq G ≤ c * Sq H
  /-- Littlewood–Paley, lower bound for `T_σ f = ∑_j Δ_j T_σ f` -/
  lp_lower : ∀ f, normTf f ≤ CLP * Sq (DT f)
  /-- Fefferman–Stein in `L^{p/q}(ℓ^{2/q})`; needs `p/q > 1` and `2/q > 1`, used for `p ≥ 2` -/
  fs : 2 ≤ p → ∀ f, Sq (MTh f) ≤ CFS * Sq (DTh f)
  /-- Littlewood–Paley, upper bound for `Δ_j^Θ` -/
  lp_upper : ∀ f, Sq (DTh f) ≤ CLPΘ * normF f

namespace GSData

variable {p : ℝ} (D : GSData p)

/-- **The pointwise bound** of the proof of GS Theorem 2.2:
`|Δ_j T_σ f(x)| ≤ C K M_{L^q}(Δ_j^Θ f)(x)`. -/
theorem pointwise (f : D.F) (j : ℤ) (x : D.Pt) :
    D.DT f j x ≤ D.C21 * D.CK * D.K * D.MTh f j x :=
  calc D.DT f j x ≤ D.wn f j x * D.kn j := D.GS12 f j x
    _ ≤ (D.C21 * D.MTh f j x) * (D.CK * D.K) :=
        mul_le_mul (D.GS3 f j x) (D.GS4 j) (D.kn_nonneg j)
          (mul_nonneg D.C21_nonneg (D.MTh_nonneg f j x))
    _ = D.C21 * D.CK * D.K * D.MTh f j x := by ring

/-- **GS Theorem 2.2 for `p ≥ 2`**: `‖T_σ f‖_p ≤ C_LP C₂₁ C_K K C_FS C_LP^Θ ‖f‖_p`. -/
theorem endpoint_ge_two (hp : 2 ≤ p) (f : D.F) :
    D.normTf f ≤ D.CLP * (D.C21 * D.CK * D.K) * D.CFS * D.CLPΘ * D.normF f := by
  have hc : 0 ≤ D.C21 * D.CK * D.K :=
    mul_nonneg (mul_nonneg D.C21_nonneg D.CK_nonneg) D.K_nonneg
  have h1 : D.Sq (D.DT f) ≤ D.C21 * D.CK * D.K * D.Sq (D.MTh f) :=
    D.sq_le _ _ _ hc fun j x => ⟨D.DT_nonneg f j x, D.pointwise f j x⟩
  calc D.normTf f ≤ D.CLP * D.Sq (D.DT f) := D.lp_lower f
    _ ≤ D.CLP * (D.C21 * D.CK * D.K * (D.CFS * (D.CLPΘ * D.normF f))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left ?_ hc)) D.CLP_nonneg
        exact (D.fs hp f).trans (mul_le_mul_of_nonneg_left (D.lp_upper f) D.CFS_nonneg)
    _ = _ := by ring

/-- **GS6, duality**: for `p < 2`, the bound for `T_σ` on `Lᵖ` follows from the bound for its
adjoint `T_{σ̄}` on `L^{p'}`, `p' > 2`, whose symbol has the same constant `K`. `D` is the data of
`T_{σ̄}` on `L^{p'}`; `normT` and `norm` are `‖T_σ f‖_p` and `‖f‖_p` on the `Lᵖ` side, and `hdual`
is the duality step. -/
theorem endpoint_dual (hp : 2 ≤ p) {X : Type} (normT norm : X → ℝ)
    (hdual : ∀ B, (∀ g, D.normTf g ≤ B * D.normF g) → ∀ x, normT x ≤ B * norm x) (x : X) :
    normT x ≤ D.CLP * (D.C21 * D.CK * D.K) * D.CFS * D.CLPΘ * norm x :=
  hdual _ (D.endpoint_ge_two hp) x

end GSData

end GSSpectral.Classical
