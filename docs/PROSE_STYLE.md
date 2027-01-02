# Prose style for mathematical texts

Applies to every `.tex` file and every mathematical text written for readers. Part 1 is the author's rules, word for word.
Part 2 describes the style of the author's arXiv papers. Where the two disagree, Part 1 wins.

## Part 1. Rules

### Forbidden Patterns
- NEVER mention Lean tactics, variable names from code (e.g., `h1`, `hx`, `hab`), or Mathlib lemma names in prose.
- NEVER narrate mechanical algebra ("rearranging terms", "substituting into the equation", "applying transitivity"). State the conclusion directly.
- NEVER use AI filler words ("crucially", "delve", "notably", "moreover", "it is worth noting", "straightforwardly").

### Required Style
- Write in concise, active mathematical English (Bourbaki / Rudin / Tao style).
- State the key mathematical insight of each step first, then justify it in 1–2 sentences.
- Match the exact notation defined in the informal LaTeX source—do not invent new symbols.
- Keep paragraphs short (3–5 sentences max). Omit trivial steps that a graduate mathematician can verify mentally.

## Part 2. Style of the papers

Taken from the introductions of six joint papers (2014–2025) and proofs from three of them. Where the papers differ, follow
the 2015 paper on unimodular groups and the 2025 paper on noncommutative spaces.

**Introduction**
1. Open with the classical theorem on the circle or on ℝⁿ, with its formula displayed.
2. Give the history author by author, one sentence each: who proved what, and where.
3. State the aim in one sentence: "The aim of this paper is to…" or "In this paper we…".
4. Display the main estimate, with the range of indices at the end of the display.
5. Say which known theorem it recovers in a special case.
6. Say what is not done or remains open.
7. End with "The paper is organised as follows", section by section.

**Sentences**
- Use "we": "we obtain", "we get", "we show", "we recall", "Let us first fix the notation".
- Connectors: Then, Thus, Now, Hence, Therefore, Consequently. "In particular" introduces a special case.
- "i.e." before a restated formula; "namely"; "a noncommutative analogue of"; "see e.g." before references.
- British spelling: generalisation, organised, analogue, quantisation.

**Statements**
- Hypotheses first ("Let 1 < p ≤ 2. Suppose…"), then "Then we have", then one displayed estimate.
- Explain "≲" once. Write operator norms in full, from L^p(M) to L^q(M).
- After a theorem, say in one or two sentences what it becomes for p = 2, for ℝⁿ, or for a commutative algebra.

**Proofs**
- Name the tool, give one displayed chain of inequalities, and say after it which result was used where.
- Close with "This completes the proof."

**Habits of the papers that are not copied:** "Moreover", "It is easy to see", "by an easy calculation", "straightforward",
paragraphs of more than five sentences.

**Lean.** Names of Lean theorems appear only in `\lean{}` tags and in a Lean correspondence table.

## Example

*Before:*

> Moreover, it is worth noting that by `hring` and `hP` each term is at most β‖ξ‖‖P(η⊗z)‖. Substituting this into the sum and
> rearranging terms, we get the claim.

*After:*

> Each ring is controlled by the heat kernel at its own radius. Indeed, by the ring condition and the heat domination the
> i-th term is at most C₁^{1/2} β_i r_i^{n/2} X^{1/2} ‖ξ‖. Summing over i, we obtain the claim.
