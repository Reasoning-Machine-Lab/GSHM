module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Algebra.BigOperators.Field

/-!
# Littlewood–Paley inequalities for the spectral decomposition (blueprint `S:LPtheory`)

Upper and lower square-function bounds for the spectral Littlewood–Paley pieces `Θ̂_j`, `Ψ̂_j`
(Theorems `T:LPup`, `T:LPlow`), derived from cited results taken as hypotheses:

* `H:Kh` — noncommutative Khintchine inequality (Lust-Piquard 1986, Lust-Piquard–Pisier 1991;
  classical for commutative `𝓜`): column and row norms for `r ≥ 2`, the column+row norm for
  `r < 2`;
* `H:MT` — the Rademacher multiplier bound;
* Lemma `L:colHolder`, Lemma `L:mixHolder` (Hölder for the column+row norm against the
  column∩row norm, the easy half of the Pisier–Xu duality), Lemma `L:decomp` with `A = I`,
  and the norming property; these are proved on paper in the blueprint.

The direct lower bounds (Theorem `T:LPlowdir`, structure `LPDirect`) use instead the reverse
half of `H:Kh` (the Rademacher average is bounded by the square function in the correct norm)
and the randomization identity `𝔼_ε ∑_k ε_k Θ̂_k (∑_j ε_j Ψ̂_j z) = ∑_j Ψ̂_j z`; they need
`H:MT` only at the exponent `r` itself.

The norms are real numbers, as in `EndpointData`. What is checked: the finite Rademacher
averaging (`radAvg_le`, `avg_le_radAvg`), the supremum over truncations, the exponent arithmetic (`conj_ge_two`,
`conj_lt_two`), the chaining and the constants. What is not checked: the fields.
-/

@[expose] public section

namespace GSSpectral

/-- Rademacher average `(𝔼_ε f(ε)^r)^{1/r}` over the `2^n` sign vectors `ε : Fin n → Bool`. -/
noncomputable def radAvg (r : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ((∑ ε, f ε ^ r) / 2 ^ n) ^ (1 / r)

/-- **Lemma `L:radAvg`**: a Rademacher average of values in `[0, C]` is at most `C`. -/
lemma radAvg_le {r : ℝ} (hr : 0 < r) {n : ℕ} {f : (Fin n → Bool) → ℝ} {C : ℝ}
    (h0 : ∀ ε, 0 ≤ f ε) (hC : ∀ ε, f ε ≤ C) : radAvg r f ≤ C := by
  have hC0 : 0 ≤ C := (h0 fun _ => true).trans (hC fun _ => true)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hsum : ∑ ε, f ε ^ r ≤ 2 ^ n * C ^ r := by
    calc ∑ ε, f ε ^ r ≤ ∑ _ε : Fin n → Bool, C ^ r :=
          Finset.sum_le_sum fun ε _ => Real.rpow_le_rpow (h0 ε) (hC ε) hr.le
      _ = 2 ^ n * C ^ r := by simp
  have havg : (∑ ε, f ε ^ r) / 2 ^ n ≤ C ^ r := by
    rw [div_le_iff₀ h2]; linarith
  have hnn : 0 ≤ (∑ ε, f ε ^ r) / 2 ^ n :=
    div_nonneg (Finset.sum_nonneg fun ε _ => Real.rpow_nonneg (h0 ε) _) h2.le
  calc radAvg r f ≤ (C ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow hnn havg (by positivity)
    _ = C := by rw [one_div, Real.rpow_rpow_inv hC0 hr.ne']

/-- **Lemma `L:radAvg`** (power means): for `r ≥ 1` the arithmetic mean of nonnegative values
is at most their Rademacher `r`-average. -/
lemma avg_le_radAvg {r : ℝ} (hr : 1 ≤ r) {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (h0 : ∀ ε, 0 ≤ f ε) : (∑ ε, f ε) / 2 ^ n ≤ radAvg r f := by
  have hw : ∑ _ε : Fin n → Bool, (1 / 2 ^ n : ℝ) = 1 := by
    simp [Finset.card_univ]
  have key := Real.arith_mean_le_rpow_mean Finset.univ (fun _ => (1 / 2 ^ n : ℝ)) f
    (fun _ _ => by positivity) hw (fun ε _ => h0 ε) hr
  have e1 : ∑ ε, (1 / 2 ^ n : ℝ) * f ε = (∑ ε, f ε) / 2 ^ n := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ε _ => by ring
  have e2 : ∑ ε, (1 / 2 ^ n : ℝ) * f ε ^ r = (∑ ε, f ε ^ r) / 2 ^ n := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ε _ => by ring
  rw [e1, e2] at key
  exact key

/-- **Lemma `L:conj`**: if `1/r + 1/r' = 1` and `1 < r ≤ 2`, then `2 ≤ r'`. -/
lemma conj_ge_two {r r' : ℝ} (hr : 1 < r) (hconj : 1 / r + 1 / r' = 1) (h : r ≤ 2) :
    2 ≤ r' := by
  have hr0 : 0 < r := by linarith
  have hinv : 1 / r' = 1 - 1 / r := by linarith
  have hlt : 1 / r < 1 := by rw [div_lt_one hr0]; exact hr
  have hr'0 : 0 < r' := by
    have : 0 < 1 / r' := by linarith
    exact one_div_pos.mp this
  have hge : 1 / 2 ≤ 1 / r := one_div_le_one_div_of_le hr0 h
  have : 1 / r' ≤ 1 / 2 := by linarith
  exact (one_div_le_one_div hr'0 (by norm_num)).mp this

/-- **Lemma `L:conj`**: if `1/r + 1/r' = 1` and `2 < r`, then `r' < 2`. -/
lemma conj_lt_two {r r' : ℝ} (hconj : 1 / r + 1 / r' = 1) (h : 2 < r) :
    r' < 2 := by
  have hr0 : 0 < r := by linarith
  have hinv : 1 / r' = 1 - 1 / r := by linarith
  have hlt : 1 / r < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) h
  have hr'0 : 0 < r' := by
    have : 0 < 1 / r' := by linarith
    exact one_div_pos.mp this
  have : 1 / 2 < 1 / r' := by linarith
  exact (one_div_lt_one_div (by norm_num) hr'0).mp this

/-- Inputs of the upper Littlewood–Paley bound (Theorem `T:LPup`) for one exponent `r`. -/
structure LPInputs (r : ℝ) where
  /-- `1 < r < ∞` -/
  hr : 1 < r
  /-- the class of `z` (`L² ∩ L^r(𝓜)` in the note) -/
  E : Type
  /-- `norm z = ‖z‖_{L^r(𝓜)}` -/
  norm : E → ℝ
  /-- `signSum z N ε = ‖∑_{|j| ≤ N} ε_j Θ̂_j z‖_{L^r(𝓜)}`, the `2N+1` signs indexed by `Fin` -/
  signSum : E → (N : ℕ) → (Fin (2 * N + 1) → Bool) → ℝ
  /-- `col z N = ‖(∑_{|j| ≤ N} (Θ̂_j z)^* Θ̂_j z)^{1/2}‖_{L^r(𝓜)}` -/
  col : E → ℕ → ℝ
  /-- `row z N = ‖(∑_{|j| ≤ N} Θ̂_j z (Θ̂_j z)^*)^{1/2}‖_{L^r(𝓜)}` -/
  row : E → ℕ → ℝ
  /-- `mix z N`: the column+row norm of `(Θ̂_j z)_{|j| ≤ N}` (infimum over decompositions) -/
  mix : E → ℕ → ℝ
  /-- `𝓜` is commutative -/
  comm : Prop
  /-- the Khintchine constant -/
  CK : ℝ
  /-- the Rademacher multiplier constant `C_MT(r)` -/
  CMT : ℝ
  norm_nonneg : ∀ z, 0 ≤ norm z
  signSum_nonneg : ∀ z N ε, 0 ≤ signSum z N ε
  CK_nonneg : 0 ≤ CK
  CMT_nonneg : 0 ≤ CMT
  /-- Hypothesis `H:MT` (Rademacher multipliers) -/
  mt : ∀ z N ε, signSum z N ε ≤ CMT * norm z
  /-- Hypothesis `H:Kh`, column part: `r ≥ 2` (Lust-Piquard) or commutative `𝓜` (classical) -/
  khinCol : 2 ≤ r ∨ comm → ∀ z N, col z N ≤ CK * radAvg r (signSum z N)
  /-- Hypothesis `H:Kh`, row part, `r ≥ 2` (Lust-Piquard) -/
  khinRow : 2 ≤ r → ∀ z N, row z N ≤ CK * radAvg r (signSum z N)
  /-- Hypothesis `H:Kh`, column+row part, `r < 2` (Lust-Piquard–Pisier) -/
  khinMix : r < 2 → ∀ z N, mix z N ≤ CK * radAvg r (signSum z N)

namespace LPInputs

variable {r : ℝ} (L : LPInputs r)

/-- **Theorem `T:LPup`**, column norm (`r ≥ 2` or commutative `𝓜`). -/
theorem upper_col (h : 2 ≤ r ∨ L.comm) (z : L.E) :
    ⨆ N, L.col z N ≤ L.CK * L.CMT * L.norm z :=
  ciSup_le fun N =>
    calc _ ≤ L.CK * radAvg r (L.signSum z N) := L.khinCol h z N
      _ ≤ L.CK * (L.CMT * L.norm z) := mul_le_mul_of_nonneg_left
          (radAvg_le (by linarith [L.hr]) (L.signSum_nonneg z N) (L.mt z N)) L.CK_nonneg
      _ = L.CK * L.CMT * L.norm z := by ring

/-- **Theorem `T:LPup`**, row norm (`r ≥ 2`). -/
theorem upper_row (h : 2 ≤ r) (z : L.E) :
    ⨆ N, L.row z N ≤ L.CK * L.CMT * L.norm z :=
  ciSup_le fun N =>
    calc _ ≤ L.CK * radAvg r (L.signSum z N) := L.khinRow h z N
      _ ≤ L.CK * (L.CMT * L.norm z) := mul_le_mul_of_nonneg_left
          (radAvg_le (by linarith [L.hr]) (L.signSum_nonneg z N) (L.mt z N)) L.CK_nonneg
      _ = L.CK * L.CMT * L.norm z := by ring

/-- **Theorem `T:LPup`**, column+row norm (`r < 2`). -/
theorem upper_mix (h : r < 2) (z : L.E) :
    ⨆ N, L.mix z N ≤ L.CK * L.CMT * L.norm z :=
  ciSup_le fun N =>
    calc _ ≤ L.CK * radAvg r (L.signSum z N) := L.khinMix h z N
      _ ≤ L.CK * (L.CMT * L.norm z) := mul_le_mul_of_nonneg_left
          (radAvg_le (by linarith [L.hr]) (L.signSum_nonneg z N) (L.mt z N)) L.CK_nonneg
      _ = L.CK * L.CMT * L.norm z := by ring

end LPInputs

/-- Inputs of the lower Littlewood–Paley bound (Theorem `T:LPlow`): `L` on `L^r` for `z`,
`L'` on `L^{r'}` for the test element `y`. -/
structure LPDuality {r r' : ℝ} (L : LPInputs r) (L' : LPInputs r') where
  /-- `r'` is the conjugate exponent -/
  conj : 1 / r + 1 / r' = 1
  /-- `pair z y = |⟨z, y⟩_τ|` -/
  pair : L.E → L'.E → ℝ
  /-- `pairScale j z y = |τ((Θ̂_j y)^* Ψ̂_j z)|` -/
  pairScale : ℤ → L.E → L'.E → ℝ
  /-- `sqColΨ z = ‖(Ψ̂_j z)‖_{L^r(ℓ²_c)}` -/
  sqColΨ : L.E → ℝ
  /-- `sqCapΨ z = max(‖(Ψ̂_j z)‖_{L^r(ℓ²_c)}, ‖(Ψ̂_j z)‖_{L^r(ℓ²_r)})` -/
  sqCapΨ : L.E → ℝ
  sqColΨ_nonneg : ∀ z, 0 ≤ sqColΨ z
  sqCapΨ_nonneg : ∀ z, 0 ≤ sqCapΨ z
  /-- Lemma `L:decomp` with `A = I`, with the triangle inequality -/
  decomp : ∀ z y, Summable (fun j => pairScale j z y) → pair z y ≤ ∑' j, pairScale j z y
  /-- Lemma `L:colHolder` (column–column Hölder) -/
  colHolder : ∀ z y, Summable (fun j => pairScale j z y) ∧
    ∑' j, pairScale j z y ≤ (⨆ N, L'.col y N) * sqColΨ z
  /-- Lemma `L:mixHolder` (column+row against column∩row) -/
  mixHolder : ∀ z y, Summable (fun j => pairScale j z y) ∧
    ∑' j, pairScale j z y ≤ (⨆ N, L'.mix y N) * sqCapΨ z
  /-- `L² ∩ L^{r'}` is norming for `L^r` -/
  norming : ∀ z B, 0 ≤ B → (∀ y, L'.norm y ≤ 1 → pair z y ≤ B) → L.norm z ≤ B

namespace LPDuality

variable {r r' : ℝ} {L : LPInputs r} {L' : LPInputs r'} (H : LPDuality L L')

/-- **Theorem `T:LPlow`**, column norm (`r ≤ 2` or commutative `𝓜`):
`‖z‖_r ≤ C_K C_MT(r') ‖(Ψ̂_j z)‖_{L^r(ℓ²_c)}`. -/
theorem lower_col (h : r ≤ 2 ∨ L'.comm) (z : L.E) :
    L.norm z ≤ L'.CK * L'.CMT * H.sqColΨ z := by
  have h' : 2 ≤ r' ∨ L'.comm := h.imp_left (conj_ge_two L.hr H.conj)
  have hC : 0 ≤ L'.CK * L'.CMT := mul_nonneg L'.CK_nonneg L'.CMT_nonneg
  refine H.norming z _ (mul_nonneg hC (H.sqColΨ_nonneg z)) fun y hy => ?_
  obtain ⟨hs, hb⟩ := H.colHolder z y
  calc H.pair z y ≤ ∑' j, H.pairScale j z y := H.decomp z y hs
    _ ≤ (L'.CK * L'.CMT * L'.norm y) * H.sqColΨ z :=
        hb.trans (mul_le_mul_of_nonneg_right (L'.upper_col h' y) (H.sqColΨ_nonneg z))
    _ ≤ (L'.CK * L'.CMT * 1) * H.sqColΨ z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hC) (H.sqColΨ_nonneg z)
    _ = L'.CK * L'.CMT * H.sqColΨ z := by ring

/-- **Theorem `T:LPlow`**, column∩row norm (`r > 2`):
`‖z‖_r ≤ C_K C_MT(r') max(‖(Ψ̂_j z)‖_{L^r(ℓ²_c)}, ‖(Ψ̂_j z)‖_{L^r(ℓ²_r)})`. -/
theorem lower_cap (h : 2 < r) (z : L.E) :
    L.norm z ≤ L'.CK * L'.CMT * H.sqCapΨ z := by
  have h' : r' < 2 := conj_lt_two H.conj h
  have hC : 0 ≤ L'.CK * L'.CMT := mul_nonneg L'.CK_nonneg L'.CMT_nonneg
  refine H.norming z _ (mul_nonneg hC (H.sqCapΨ_nonneg z)) fun y hy => ?_
  obtain ⟨hs, hb⟩ := H.mixHolder z y
  calc H.pair z y ≤ ∑' j, H.pairScale j z y := H.decomp z y hs
    _ ≤ (L'.CK * L'.CMT * L'.norm y) * H.sqCapΨ z :=
        hb.trans (mul_le_mul_of_nonneg_right (L'.upper_mix h' y) (H.sqCapΨ_nonneg z))
    _ ≤ (L'.CK * L'.CMT * 1) * H.sqCapΨ z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hC) (H.sqCapΨ_nonneg z)
    _ = L'.CK * L'.CMT * H.sqCapΨ z := by ring

end LPDuality

/-- Inputs of the direct lower Littlewood–Paley bounds (Theorem `T:LPlowdir`) on `L^r`.
For `z` and `N`, `w z N ε` is the random sum `w_ε = ∑_{|j| ≤ N} ε_j Ψ̂_j z`. -/
structure LPDirect {r : ℝ} (L : LPInputs r) where
  /-- the random sum `w_ε = ∑_{|j| ≤ N} ε_j Ψ̂_j z` -/
  w : L.E → (N : ℕ) → (Fin (2 * N + 1) → Bool) → L.E
  /-- `normTrunc z N = ‖∑_{|j| ≤ N} Ψ̂_j z‖_{L^r(𝓜)}` -/
  normTrunc : L.E → ℕ → ℝ
  /-- `sqColΨ z = ‖(Ψ̂_j z)‖_{L^r(ℓ²_c)}` -/
  sqColΨ : L.E → ℝ
  /-- `sqCapΨ z = ‖(Ψ̂_j z)‖_{L^r(ℓ²_{c∩r})}` -/
  sqCapΨ : L.E → ℝ
  /-- `sqMixΨ z = ‖(Ψ̂_j z)‖_{L^r(ℓ²_{c+r})}` -/
  sqMixΨ : L.E → ℝ
  /-- the constant of the reverse Khintchine inequality -/
  CKu : ℝ
  sqColΨ_nonneg : ∀ z, 0 ≤ sqColΨ z
  sqCapΨ_nonneg : ∀ z, 0 ≤ sqCapΨ z
  sqMixΨ_nonneg : ∀ z, 0 ≤ sqMixΨ z
  CKu_nonneg : 0 ≤ CKu
  /-- the randomization identity `𝔼_ε ∑_k ε_k Θ̂_k w_ε = ∑_{|j| ≤ N} Ψ̂_j z` (Lemma `L:repro`)
  with the triangle inequality -/
  rep : ∀ z N, normTrunc z N ≤ (∑ ε, L.signSum (w z N ε) N ε) / 2 ^ (2 * N + 1)
  /-- the Fatou property: `∑_{|j| ≤ N} Ψ̂_j z → z` in `L²`, hence in measure -/
  fatou : ∀ z B, (∀ N, normTrunc z N ≤ B) → L.norm z ≤ B
  /-- Hypothesis `H:Kh`(vi), reverse half, commutative `𝓜` -/
  khinUpCol : L.comm → ∀ z N, radAvg r (fun ε => L.norm (w z N ε)) ≤ CKu * sqColΨ z
  /-- Hypothesis `H:Kh`(iv), reverse half, `r ≥ 2` (Lust-Piquard) -/
  khinUpCap : 2 ≤ r → ∀ z N, radAvg r (fun ε => L.norm (w z N ε)) ≤ CKu * sqCapΨ z
  /-- Hypothesis `H:Kh`(v), reverse half, `r < 2` (Lust-Piquard–Pisier) -/
  khinUpMix : r < 2 → ∀ z N, radAvg r (fun ε => L.norm (w z N ε)) ≤ CKu * sqMixΨ z

namespace LPDirect

variable {r : ℝ} {L : LPInputs r} (D : LPDirect L)

/-- **Theorem `T:LPlowdir`**, column norm (commutative `𝓜`). -/
theorem lower_col_direct (h : L.comm) (z : L.E) :
    L.norm z ≤ L.CMT * D.CKu * D.sqColΨ z := by
  refine D.fatou z _ fun N => ?_
  have hpos : (0 : ℝ) < 2 ^ (2 * N + 1) := by positivity
  have hsum : (∑ ε, L.signSum (D.w z N ε) N ε) / 2 ^ (2 * N + 1) ≤
      L.CMT * ((∑ ε, L.norm (D.w z N ε)) / 2 ^ (2 * N + 1)) := by
    rw [mul_div_assoc', Finset.mul_sum]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun ε _ => L.mt (D.w z N ε) N ε) hpos.le
  calc D.normTrunc z N ≤ _ := D.rep z N
    _ ≤ _ := hsum
    _ ≤ L.CMT * radAvg r (fun ε => L.norm (D.w z N ε)) :=
        mul_le_mul_of_nonneg_left
          (avg_le_radAvg L.hr.le fun ε => L.norm_nonneg _) L.CMT_nonneg
    _ ≤ L.CMT * (D.CKu * D.sqColΨ z) :=
        mul_le_mul_of_nonneg_left (D.khinUpCol h z N) L.CMT_nonneg
    _ = L.CMT * D.CKu * D.sqColΨ z := by ring

/-- **Theorem `T:LPlowdir`**, column∩row norm (`r ≥ 2`). -/
theorem lower_cap_direct (h : 2 ≤ r) (z : L.E) :
    L.norm z ≤ L.CMT * D.CKu * D.sqCapΨ z := by
  refine D.fatou z _ fun N => ?_
  have hpos : (0 : ℝ) < 2 ^ (2 * N + 1) := by positivity
  have hsum : (∑ ε, L.signSum (D.w z N ε) N ε) / 2 ^ (2 * N + 1) ≤
      L.CMT * ((∑ ε, L.norm (D.w z N ε)) / 2 ^ (2 * N + 1)) := by
    rw [mul_div_assoc', Finset.mul_sum]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun ε _ => L.mt (D.w z N ε) N ε) hpos.le
  calc D.normTrunc z N ≤ _ := D.rep z N
    _ ≤ _ := hsum
    _ ≤ L.CMT * radAvg r (fun ε => L.norm (D.w z N ε)) :=
        mul_le_mul_of_nonneg_left
          (avg_le_radAvg L.hr.le fun ε => L.norm_nonneg _) L.CMT_nonneg
    _ ≤ L.CMT * (D.CKu * D.sqCapΨ z) :=
        mul_le_mul_of_nonneg_left (D.khinUpCap h z N) L.CMT_nonneg
    _ = L.CMT * D.CKu * D.sqCapΨ z := by ring

/-- **Theorem `T:LPlowdir`**, column+row norm (`r < 2`). -/
theorem lower_mix_direct (h : r < 2) (z : L.E) :
    L.norm z ≤ L.CMT * D.CKu * D.sqMixΨ z := by
  refine D.fatou z _ fun N => ?_
  have hpos : (0 : ℝ) < 2 ^ (2 * N + 1) := by positivity
  have hsum : (∑ ε, L.signSum (D.w z N ε) N ε) / 2 ^ (2 * N + 1) ≤
      L.CMT * ((∑ ε, L.norm (D.w z N ε)) / 2 ^ (2 * N + 1)) := by
    rw [mul_div_assoc', Finset.mul_sum]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun ε _ => L.mt (D.w z N ε) N ε) hpos.le
  calc D.normTrunc z N ≤ _ := D.rep z N
    _ ≤ _ := hsum
    _ ≤ L.CMT * radAvg r (fun ε => L.norm (D.w z N ε)) :=
        mul_le_mul_of_nonneg_left
          (avg_le_radAvg L.hr.le fun ε => L.norm_nonneg _) L.CMT_nonneg
    _ ≤ L.CMT * (D.CKu * D.sqMixΨ z) :=
        mul_le_mul_of_nonneg_left (D.khinUpMix h z N) L.CMT_nonneg
    _ = L.CMT * D.CKu * D.sqMixΨ z := by ring

end LPDirect

end GSSpectral
