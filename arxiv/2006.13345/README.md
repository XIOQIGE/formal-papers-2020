# Curious Convergent Series of Integers with Missing Digits (`arxiv-2006.13345`)

Lean 4 formalization of Melvyn B. Nathanson's paper on harmonic series of positive integers with
missing digits in generalized $\mathcal{G}$-adic numeration systems (bounded and unbounded
quotient regimes, extending Kempner's 1914 theorem).

## Source & Attribution

- **Title**: *Curious convergent series of integers with missing digits*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2020 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.13345 (`arXiv:2006.13345v5`, submitted 2020-06-23, revised 2021-01-03); Integers 21A (2021), A18, 1-9
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All compiled definitions, lemmas, theorems, corollaries, remarks, and worked examples across
Sections 1–3 of `main.tex` (`arXiv:2006.13345v5`) are formalized completely in
`namespace Papers.arxiv_2006_13345` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`s and no additional axioms. The open problem noted at the end of
Section 2 (convergence or divergence when $I(k) \sim \log_2 k$) remains open, as in the paper.
See [Formalization Notes](#formalization-notes) for a proof-step note on Section 2, proof of
Theorem 1 (whose theorem statement holds verbatim without extra hypotheses).

The formalization reuses the shared $\mathcal{G}$-adic numeration API
(`PaperLib.NumberTheory.Additive.GAdic.Basic`) and asymptotic natural density API
(`PaperLib.Combinatorics.Additive.ProgressionDensity`).

## Module Map

- `Papers/arxiv_2006_13345/Defs.lean`: proper digit filters (`IsProperDigitFilter`), missing-digit
  blocks and sets (`missingDigitsBlock`, `missingDigitsSet`), base-$g$ and decimal Kempner sets
  (`baseMissingDigitSet`, `decimalMissingDigitSet`), and counting-function / asymptotic-density
  bridges (`countingFn`).
- `Papers/arxiv_2006_13345/BlockCounting.lean`: active/inactive index finsets (`activeRange`,
  `inactiveRange`), exact block emptiness and two-sided cardinality bounds (Lemma 1), and
  normalized product identities.
- `Papers/arxiv_2006_13345/DensitySeries.lean`: convergence of $\sum_{a \in A} 1/a$ implies
  asymptotic density zero (Lemma 2), failure of the converse via prime numbers, and
  block-partition harmonic-series summability tools.
- `Papers/arxiv_2006_13345/BoundedQuotients.lean`: bounded-quotient convergence and divergence
  criteria (Theorem 1).
- `Papers/arxiv_2006_13345/KempnerAndBinary.lean`: Kempner's theorem for every base $g \ge 2$ and
  digit $0 \le c < g$ (including $c = 0$), binary prescribed-digit convergence and divergence
  (Corollary 1), non-constant-base witnesses on `Nat.GAdic.alternatingSeq`, and the proof-step
  counterexample `theorem_converges_proof_step_counterexample`.
- `Papers/arxiv_2006_13345/UnboundedQuotients.lean`: unbounded quotients (`HasUnboundedQuotients`),
  divergence of $\sum_{i \in I} |U_i| / d_i$ under bounded quotients, exact finiteness criterion
  for missing-digit sets, super-logarithmic index-growth implication, Weierstrass product
  inequality, unbounded-quotient divergence theorem (Theorem 2), and the triangular-power worked
  example $g_i = 2^{i(i+1)/2}$, $d_i = 2^{i+1}$.

## Main Results Correspondence

| Paper result (`main.tex`, `arXiv:2006.13345v5`) | Lean declaration (`Papers.arxiv_2006_13345`) |
| :--- | :--- |
| Section 1: Kempner's theorem (base $g \ge 2$, decimal) | `kempner_base_hasAsymptoticDensity_zero_and_summable`, `kempner_decimal_hasAsymptoticDensity_zero_and_summable` |
| Section 2, Lemma 1 | `missingDigitsBlock_eq_empty_iff`, `card_missingDigitsBlock_le`, `card_missingDigitsBlock_le_and_le_two_mul` |
| Section 2, Lemma 2 & primes remark | `hasAsymptoticDensity_zero_of_summable_recip`, `exists_hasAsymptoticDensity_zero_and_not_summable_recip` |
| Section 2, Theorem 1 | `hasAsymptoticDensity_zero_and_summable_recip_of_isBoundedQuotients`, `not_summable_recip_of_isBoundedQuotients`, `isBoundedQuotients_converges_and_diverges` |
| Section 2, Corollary 1 (binary prescribed digits) | `binaryPrescribedDigitSet_summable`, `binaryPrescribedDigitSet_not_summable` |
| Section 3, bounded-quotient ratio divergence & finiteness criterion | `hasUnboundedQuotients_of_summable_card_div_quotBase`, `missingDigitsSet_finite_iff` |
| Section 3, super-logarithmic growth remark | `hasUnboundedQuotients_of_log_rpow_le_countingFn_of_not_summable`, `limsup_quotBase_eq_top_of_log_rpow_le_countingFn_of_not_summable` |
| Section 3, Weierstrass inequality (Eq. (12)) & Theorem 2 | `one_sub_sum_le_prod_one_sub`, `hasUnboundedQuotients_and_not_summable_recip_of_summable_card_div_quotBase` |
| Section 3, worked example $g_i = 2^{i(i+1)/2}$ | `triPowSeq_missingZero_hasUnboundedQuotients_and_not_summable` |

## Formalization Notes

Source: Melvyn B. Nathanson, *"Curious convergent series of integers with missing digits"*,
`arXiv:2006.13345v5` (*Integers* 21A (2021), A18, 1–9; compiled source `main.tex`).

### 1. Intermediate block lower bound in the proof of Theorem 1 (Section 2, `main.tex` lines 390–401)

- **Location**: Section 2, proof of Theorem 1 (`main.tex`, lines 390–401).
- **Statement discrepancy**: In the divergence half of the proof, Lemma 1(b) is applied termwise to
  every index $k \ge k_1$ to deduce
  $$\frac{|A_k|}{g_{k+1}} \ge \frac{1}{2} \frac{1}{\prod_{i=0}^k d_i} \prod_{\substack{i=0 \\ i \in I}}^k (d_i - |U_i|) \prod_{\substack{i=0 \\ i \notin I}}^k d_i = \frac{1}{2} \prod_{\substack{i=0 \\ i \in I}}^k \left(1 - \frac{|U_i|}{d_i}\right) \ge \frac{1}{2} \frac{1}{k^{1-\delta}}.$$
  However, Lemma 1(b) requires $A_k \neq \emptyset$. Under the standing hypotheses of Theorem 1, an
  active index $k \in I$ is permitted to satisfy $U_k = [1, d_k - 1]$, in which case
  $A_k = \emptyset$ by Lemma 1(a) and the termwise inequality fails at that $k$ (LHS $= 0$,
  RHS $> 0$).
- **Formal counterexample**: `Papers.arxiv_2006_13345.theorem_converges_proof_step_counterexample`
  in `Papers/arxiv_2006_13345/KempnerAndBinary.lean` constructs $g_i = 3^i$ ($d = 3$),
  $I = \{9^{m+1} : m \ge 0\}$, $U_i = \{1, 2\}$ for all $i$, $\delta = 1/2$, and $k_1 = k = 9$,
  verifying all standing and local hypotheses of Theorem 1 while proving $A_9 = \emptyset$ and
  refuting the intermediate lower bound $\frac{1}{2} k^{-(1-\delta)} \le |A_k|/g_{k+1}$ at
  $k = 9$ ($1/6 \not\le 0$).
- **Repair**: The theorem statement itself holds verbatim without any additional hypothesis.
  Restricting Lemma 1(b) to nonempty blocks $A_k \neq \emptyset$ (as done in the proof of
  Theorem 2 in Section 3) repairs the argument: every empty block satisfies $k \in I$, so the upper
  bound $I(k) \le \frac{(1-\delta)\log k}{\log d}$ ensures that any dyadic window $[M, 2M)$ with
  $M \ge \max(k_1, 128)$ contains at most $I(2M) \le M/2$ empty blocks and hence at least $M/2$
  nonempty blocks, whose combined contribution is at least
  $\frac{M}{2} \cdot \frac{1}{2} (2M)^{-(1-\delta')} \to \infty$ as $M \to \infty$
  (where $\delta' = \min(\delta, 1/2)$). This repaired proof is formalized in
  `Papers.arxiv_2006_13345.not_summable_recip_of_isBoundedQuotients`.
