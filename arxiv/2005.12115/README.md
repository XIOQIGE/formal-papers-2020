# Formalization of `arXiv:2005.12115v5`

Lean 4 formalization of Joshua Zelinsky's paper *Must a Primitive Non-Deficient Number Always Have a
Small Component?* (`arXiv:2005.12115v5`). All mathematical theorems are proved unconditionally
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and no axiomatized external theorems.

## Source & Attribution

- **Title**: *Must a Primitive Non-Deficient Number Always Have a Small Component?*
- **Author**: Joshua Zelinsky
- **Copyright**: Copyright © 2026 Joshua Zelinsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.12115 (`arXiv:2005.12115v5`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying notes in this README are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Module Map

All modules live under `namespace Papers.arxiv_2005_12115`:

- [Defs.lean](Papers/arxiv_2005_12115/Defs.lean): exact prime-power components, radical inequality
  $p^{a+1} < 2 R(n)$, Section 3 sets ($A_1, A, B, C, C_O, C_M, D$), Proposition 16 predicates,
  counting function `countUpTo`, open conjectures (Conjectures 1, 10–15, 18 and Question 17), and
  non-vacuity checks.
- [AnalyticBounds.lean](Papers/arxiv_2005_12115/AnalyticBounds.lean): indexed prime-factorization
  bridges, Lemma 5 (Grün's bound, Equations (5)–(6)), Lemma 7 (Equation (9)), Lemma 8 (abundancy
  quotient bound), and Lemma 9 (generalized Puchta bound).
- [PrimitiveNonDeficient.lean](Papers/arxiv_2005_12115/PrimitiveNonDeficient.lean): Lemma 3
  (two-prime classification), Proposition 6 (even primitive non-deficient tight bound $2^{a+1} < R$
  and Fermat-prime sharpness), Lemma 4 ($k = 3$ and $k = 4$), and headline **Theorem 2**
  ($p^{a+1} < 2 k R$, Equation (1)).
- [OddPerfect.lean](Papers/arxiv_2005_12115/OddPerfect.lean): secondary headline
  **Proposition 16** (odd primitive non-deficient dichotomy, Equations (14)–(15)), Section 1 Nielsen
  corollary (Equations (2)–(3)), and concrete paper witnesses ($4164647056479$, $945$, $7425$,
  $4095$, and $3^2 \cdot 5^4 \cdot 11^3 \cdot 137^2 \cdot 31873$).
- [DensityAndWeakProperties.lean](Papers/arxiv_2005_12115/DensityAndWeakProperties.lean): Section 3
  natural density $1$ of $A_1 \subseteq A$, unconditional lower natural density $\ge 1/100$ of $B$
  (showing $B$ does not have natural density $0$), and infinitude of $D$ via consecutive-prime
  squarefree products.

## Source Correspondence

| Compiled Item (`arXiv:2005.12115v5`, `main.tex`) | Lean Declaration(s) (`Papers.arxiv_2005_12115`) |
| :--- | :--- |
| Conjecture 1 (`main.tex:100`) | `TightRadicalBoundConjecture`, `TightRadicalBoundConjectureIndexed`, `tightRadicalBoundConjecture_iff_indexed` |
| Section 1 counterexample $4164647056479$ (`main.tex:105`) | `counterexample_without_factor_two` |
| **Theorem 2**, Equation (1) (`main.tex:109`) | `exists_prime_pow_lt_two_mul_card_mul_radical_of_primitiveNonDeficient`, `exists_prime_pow_lt_two_mul_card_mul_radical_of_primitiveNonDeficient_indexed` |
| Section 1 Nielsen corollary, Equations (2)–(3) (`main.tex:129-135`) | `exists_prime_pow_lt_radical_rpow_of_lt_radical_pow` |
| Lemma 3 (`main.tex:147`) | `primitiveNonDeficient_two_pow_mul_prime_iff`, `primitiveNonDeficient_two_pow_mul_prime_iff_nat`, `deficient_of_odd_of_card_primeFactors_eq_two`, `deficient_of_odd_of_card_primeFactors_le_two` |
| Lemma 4 (`main.tex:152`) | `exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_three`, `exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_four`, `exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_three_or_four` |
| Lemma 5, Equations (5)–(6) (`main.tex:162`) | `grun_minFac_bound_of_not_deficient`, `grun_minFac_bound_indexed`, `minFac_add_two_le_card_primeFactors_of_not_deficient`, `minFac_add_two_le_card_primeFactors_indexed` |
| Proposition 6 (`main.tex:194`) | `two_pow_succ_lt_radical_of_even_primitiveNonDeficient`, `even_primitiveNonDeficient_satisfiesRadicalInequality`, `fermat_prime_two_pow_succ_eq_radical_sub_two` |
| Lemma 7, Equation (9) (`main.tex:201`) | `one_div_one_sub_mul_lt_one_add_succ_mul` |
| Lemma 8 (`main.tex:210`) | `abundancyIndex_div_div_prime_le`, `abundancyIndex_div_div_prime_le_of_isExactComponent` |
| Lemma 9 (`main.tex:223`) | `generalized_puchta_bound`, `generalized_puchta_bound_indexed` |
| Section 3 density $1$ of $A$ (`main.tex:293`) | `hasAsymptoticDensity_radicalSubSet`, `hasAsymptoticDensity_setA`, `tendsto_countUpTo_div_radicalSubSet`, `tendsto_countUpTo_div_setA` |
| Section 3 density remark on $B$ (`main.tex:293`) | `eventually_lower_density_setB`, `not_hasAsymptoticDensity_setB_zero`, `not_tendsto_countUpTo_div_setB_zero` (see [Formalization Notes](#formalization-notes)) |
| Conjectures 10–15 (`main.tex:296-321`) | `Conjecture10`, `Conjecture11`, `Conjecture12`, `Conjecture13`, `Conjecture14`, `Conjecture15` |
| **Proposition 16**, Equations (14)–(15) (`main.tex:327`) | `odd_primitiveNonDeficient_dichotomy`, `odd_primitiveNonDeficient_greatestPrimeFactor_or_small_component`, `odd_primitiveNonDeficient_dichotomy_indexed` |
| Section 3 examples after Proposition 16 (`main.tex:376`) | `nine_hundred_forty_five_satisfies_both_dichotomy_bounds`, `seven_thousand_four_hundred_twenty_five_satisfies_first_not_second`, `four_thousand_ninety_five_satisfies_both`, `witness_31873_fails_first_satisfies_second` |
| Question 17 (`main.tex:378`) | `Question17` |
| Infinitude of $D$ and Conjecture 18 (`main.tex:384-386`) | `exists_squarefree_mem_setD_gt`, `infinite_setD`, `Conjecture18` |

## Formalization Notes

All theorems, counterexamples, and refinements below are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical Mathlib and `PaperLib`
types (`Nat.PrimitiveNonDeficient`, `Nat.abundancyIndex`, `Nat.abundancyEulerProd`,
`UniqueFactorizationMonoid.radical`, `Nat.greatestPrimeFactor`,
`ProbabilityTheory.HasAsymptoticDensity`, and `Chebyshev`).

### 1. Section 3 Natural Density Remark for $B$ (`main.tex:293`)

In Section 3 (`main.tex:293`), after defining
$A = \{n > 0 \mid \exists p^a \parallel n,\ p^{a+1} < 2 R(n)\}$ and
$B = \{n > 0 \mid \forall p^a \parallel n,\ p^{a+1} < 2 R(n)\}$, the manuscript remarks that $A$ has
natural density $1$ and $B$ has natural density $0$.

- While $A$ indeed has natural density $1$ (`hasAsymptoticDensity_setA`,
  `tendsto_countUpTo_div_setA`), the set $B$ does **not** have natural density $0$: every squarefree
  integer $n$ whose largest prime factor satisfies $P_1(n) < \sqrt{2 n}$ lies in $B$, and by
  Billingsley's distribution theorem for largest prime factors the proportion of integers with
  $P_1(n) \le n^{1/2}$ is $1 - \log 2 \approx 0.3069 > 0$.
- In `DensityAndWeakProperties.lean`, we prove unconditionally via Chebyshev's upper bound
  $\theta(x) \le (\log 4) x$ and Abel summation that $B$ has lower natural density at least
  $1 / 100$ (`eventually_lower_density_setB`), and hence neither has natural density $0$
  (`not_hasAsymptoticDensity_setB_zero`) nor satisfies $B(x) / x \to 0$
  (`not_tendsto_countUpTo_div_setB_zero`).
- None of the paper's main theorems (Theorem 2, Proposition 16, Lemmas 3–9, or the infinitude of
  $D$) depend on this remark.

### 2. Section 3 Example $945$ After Proposition 16 (`main.tex:376`)

Immediately following Proposition 16, the manuscript remarks at `main.tex:376` that $945$ satisfies
Equation (14) ($p_k < \sqrt{R(n)}$) but not Equation (15)
($\exists p^a \parallel n,\ p^{a+1} < (k + 2 + p_1)(p_k - 1)$).

- For $945 = 3^3 \cdot 5 \cdot 7$, we have $k = 3$, $p_1 = 3$, $p_k = 7$, and $R(945) = 105$. While
  the prime factors $3$ and $7$ give $3^4 = 81 \ge 48$ and $7^2 = 49 \ge 48$, the middle factor $5$
  satisfies $5^{1+1} = 25 < (3 + 2 + 3)(7 - 1) = 48$, so $945$ satisfies **both** Equations (14)
  and (15), i.e., $945 \in D$ (`nine_hundred_forty_five_satisfies_both_dichotomy_bounds`).
- An explicit odd primitive non-deficient number that does satisfy Equation (14) and fail
  Equation (15) is $7425 = 3^3 \cdot 5^2 \cdot 11$, where $11 < \sqrt{165}$ while
  $3^4 = 81$, $5^3 = 125$, and $11^2 = 121$ all exceed $(3 + 2 + 3)(11 - 1) = 80$
  (`seven_thousand_four_hundred_twenty_five_satisfies_first_not_second`).

### 3. Generalizations and Proof Details

- **Lemma 9 (`generalized_puchta_bound`)**: The formalization proves the bound
  $p^{a+1} < \max\bigl(2(k + 2 + p_1)/\alpha,\ k(k + 1)\bigr)$ for every primitive non-deficient
  number $n$ and every $\alpha > 0$ with $H(n) \ge 2 + \alpha$, removing the auxiliary side
  conditions $(p_1, k) \ne (3, 3)$ and $\alpha < 1$ stated in the manuscript.
- **Proposition 16 proof typos**: Two minor algebraic typographical slips in the manuscript's
  intermediate calculation (`main.tex:351` writing $2 p_k (p_1 - 1) \cdots (p_{k-1} - 1)$ with an
  extra factor $2$, and `main.tex:362` omitting the leading $2$ in the contradiction step) do not
  affect the argument; the Lean proof in `odd_primitiveNonDeficient_dichotomy` carries out the exact
  divisibility step cleanly with $R + y = 2 Q' p_k$.
- **Open conjectures**: Conjectures 1, 10–15, 18 and Question 17 are encoded faithfully as `Prop`
  definitions in `Defs.lean` and are not assumed as axioms anywhere.
