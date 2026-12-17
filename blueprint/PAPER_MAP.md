# Map of the paper

A guide to `src/content.tex`, the main blueprint. Section numbers follow the printed PDF.

## How the paper is built
The Main Theorem bounds a multiplier A on L^p(𝓜), 1<p<∞, in a semifinite von Neumann algebra with no group. For p ≥ 2 the proof is one chain, where X_j = Θ_j x:

‖Ax‖_p ≲ ‖(Ψ_jAx)‖_{c∩r} = ‖(Ψ_jAX_j)‖_{c∩r} ≲ [smoothness of A]·‖(X_j)‖_{c∩r} ≲ [smoothness of A]·‖x‖_p.

The case p<2 follows by duality.

| Section | Role |
|---|---|
| §1 Introduction | The question, Main Theorem, Theorem C, the chain, the role of the maximal operator, and the dictionary with GS. |
| §2 Fourier structure | The stage: the two algebras, the Fourier transform, the abelian subalgebra and its spectrum, the length operator and its ball projections. |
| §3 Maximal inequalities | Maximal tools that need no translations: the maximal operator at the origin, Lemma 2.1 at the origin, and the majorant and Fefferman–Stein substitute from the maximal ergodic theorem. |
| §4 Spectral Littlewood–Paley theory | The whole chain: decomposition, LP bounds (outer inequalities), one-scale estimate and square functions of the pieces (middle inequality), and the L^p bound. |
| §5 The Main Theorem | Supplies the abstract properties from conditions on one generator and concludes; examples. |
| §6 Open problems | The Mikhlin calculus and Cauchy–Schwarz for correlations in general. |
| Status, appendices | Proof and Lean status, glossary, Lean map, comparison with GS, extra material. |

## §1 Introduction
**Why.** The reader should see the result, its hypotheses, and how each classical ingredient is replaced before any definitions.
**Accomplishes.** It states:
- a self-contained Main Theorem;
- an explained Theorem C;
- the chain of inequalities and where the maximal operator enters;
- the matrix-example obstruction;
- the GS comparison table.

## §2 Fourier structure
**Why.** On ℝⁿ the Fourier transform, the frequency variable and balls are given. Here there are only two algebras, so everything must be built from them.
**Accomplishes.**
- The Fourier structure (A1). Hausdorff–Young and Plancherel give the Parseval identities.
- The abelian subalgebra 𝒵 with spectrum X, where frequencies live, and the functional calculus of operators affiliated with it.
- The length operator D (A5), whose ball projections E_{[0,R]} have trace ≲ Rⁿ and replace balls.
- Lorentz spaces and Bessel potentials, needed for the smoothness condition.

## §3 Maximal inequalities
**Why.** The middle inequality needs a maximal-function argument, the role Fefferman–Stein plays in GS. Semifinite 𝓜 has no translations and no vector-valued Fefferman–Stein inequality, so a different maximal theory is required.
**Accomplishes.** Two maximal results built only from D and a Markov semigroup.
- **3.1 Ball averages and the maximal operator at the origin.** Π_r b and 𝓜_q, defined from E_{[0,R]}.
- **3.2 Lemma 2.1 at the origin.** ρ^s‖z(1+ρD)^{-s}‖_{L^{n/s,∞}} ≲ 𝓜_q(z), uniformly in ρ, from the volume bound alone.
- **3.3 The Markov semigroup and the majorant property.** Hypothesis: e^{-tL} is τ-symmetric Markov and dominates the ball averages. With the Junge–Xu maximal ergodic theorem this gives one majorant B ≥ Π_r b for all r, with ‖B‖_u ≲ ‖b‖_u.
- **3.4 The Fefferman–Stein substitute.**
  - Σ_j sup_r τ(a_jΠ_rb) ≤ C‖Σa_j‖_t‖b‖_{t'}.
  - It is weaker than Fefferman–Stein, since the supremum is taken after the trace.
  - It is exactly what the square-function step needs.

## §4 Spectral Littlewood–Paley theory
**Why.** The proof compares ‖Ax‖_p and ‖x‖_p with square functions of dyadic pieces. Without a group the pieces live on the spectrum of 𝒵. In noncommutative 𝓜 the right square-function norm is column∩row, not column. This section builds the pieces, proves both LP bounds, and bounds the square function of the pieces of Ax.
**Accomplishes.** Theorem C and the L^p bound from (LP_{p_*}), Cauchy–Schwarz and (M_u).
- **4.1 Spectral decomposition and scale.** The bands Ω_j, the maps T_j, the pieces Ψ_j and Θ_j, the scale ρ_j (the analogue of 2^j), and the reproducing identity Ψ_j = Ψ_jΘ_j.
- **4.2 The multiplier and the scale decomposition.**
  - Ψ_jAx = Ψ_jAX_j and Ax = Σ_jΨ_jAX_j: the equality in the chain.
  - ⟨Ax,y⟩ = Σ_j⟨Ψ_jAX_j,Y_j⟩ holds but is never estimated term by term.
- **4.3 Square-function norms.** Column, row, column∩row and column+row.
- **4.4 Bands from a generator and the Mikhlin calculus.** Θ_j = θ(κ_j^{-1}L̂), and L has a Mikhlin calculus. This makes every sign combination Σε_jΘ_j bounded.
- **4.5 Khintchine and the Rademacher property.** Khintchine links Rademacher sums with square functions, and the Mikhlin calculus gives (R_r).
- **4.6 Upper and lower bounds.**
  - (R_r) gives the upper bound by sign averaging and the lower bound by randomisation.
  - Packaged as (LP_r): the outer inequalities of the chain. This is Theorem C.
  - No maximal operator is used here.
- **4.7 The one-scale estimate.**
  - The smoothness condition sup_j ρ_j^{-s}‖J^s_{ρ_j}[Ψ_jA]‖_{L^{n/s,1}}.
  - The kernel bound, via Hausdorff–Young and a weight comparison; this is the only place A enters.
  - The kernel formula: each scale is a trace pairing of the kernel with the correlation G(z,y). Hölder in dual Lorentz spaces then bounds it.
- **4.8 Square functions of the pieces.**
  - The Cauchy–Schwarz hypothesis for correlations replaces GS's base points.
  - The one-scale bound plus Lemma 2.1 at the origin bounds the quadratic form τ(|Ψ_jAz|²b) by ball averages of b.
  - The Fefferman–Stein substitute sums over j. This is the middle inequality.
- **4.9 The L^p bound.** The chain, from (LP_{p_*}), Cauchy–Schwarz and (M_u), with duality for p<2.

## §5 The Main Theorem
**Why.** The L^p bound assumes abstract properties. They must be derived from checkable conditions on one generator.
**Accomplishes.**
- Conditions (a)–(d) on L̂ give (LP_{p_*}) (through the Mikhlin calculus and Rademacher property) and (M_u) (through the maximal ergodic theorem). The Main Theorem follows.
- Examples: ℝⁿ, recovering GS, and stratified groups.

## §6 Open problems
**Why.** Two conditions are proved only in examples.
**Accomplishes.** It asks when the H^∞ calculus improves to a Mikhlin calculus, and for which noncommutative structures Cauchy–Schwarz for correlations holds.

## Status and appendices
- **Status:** what is proved on paper, checked in Lean, a Lean input, or open.
- **Glossary:** every symbol with where it is introduced.
- **Lean correspondence.**
- **Comparison with GS:** step by step.
- **Material not needed for the proofs:** almost orthogonality, the formalisation gap, the matrix-valued counterexample.
