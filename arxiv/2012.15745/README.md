# About One Matrix of Composite Numbers and Her Applications

Lean 4 formalization of Ilshat Garipov's preprint *"About one matrix of composite numbers and her
applications"* (`arXiv:2012.15745v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled text of `GaripovII.tex`
(`arXiv:2012.15745v1`).

### 1. Theorem 2.1 — Missing Finiteness Hypothesis on Nonzero Matrix Rank

- **Source location**: `GaripovII.tex`, Section 2, Theorem 2.1 (`line 212`).
- **Note**: Theorem 2.1 states that if an infinite matrix $A$ has nonzero rank, then its
  induced infinite determinant exists and equals $0$. Without the requirement that the rank of $A$
  be finite ($0 < \mathrm{rank}(A) < \infty$), the statement does not hold: for the infinite
  identity matrix $I = (\delta_{k,n})_{k,n \in \mathbb{N}^+}$, every $m \times m$ leading principal
  submatrix has rank $m$ (hence nonzero rank for $m \ge 1$) and determinant $1$, so the leading
  principal minors converge to $1 \neq 0$.
- **Lean counterexample & amended theorem** ([Matrix.lean](Papers/arxiv_2012_15745/Matrix.lean)):
  - Counterexample: `infIdentity_rank_eq` and `infIdentity_not_hasInfiniteDet_zero` prove that
    `((1 : Matrix ℕ+ ℕ+ ℝ).submatrix (finSuccPNat m) (finSuccPNat m)).rank = m` for every $m$ and
    `¬ HasInfiniteDet (1 : Matrix ℕ+ ℕ+ ℝ) 0`.
  - Amended statement: `hasInfiniteDet_zero_of_finite_pos_rank` proves that if $A$ has at least one
    positive-rank leading principal submatrix and uniformly bounded leading-submatrix rank
    $\exists r, \forall m, \mathrm{rank}(A_{m \times m}) \le r$, then `HasInfiniteDet A 0` (which
    applies to $T$ since $\mathrm{rank}(T_{m \times m}) = 1$ for all $m \ge 1$).

### 2. Conclusion 4.2 — First Column $n = 1$ Maps to the Prime $f(1) = 5$

- **Source location**: `GaripovII.tex`, Section 4, Conclusion 4.2 (`line 516`).
- **Note**: Conclusion 4.2 states that each column of $T$ comprising not defining elements
  corresponds one-to-one with a composite number of the form $6h \pm 1$ ($h \in \mathbb{N}^+$). Under
  the column map $n \mapsto f(n) = 3n + \frac{3 - (-1)^n}{2}$, every entry of column $n = 1$ is
  $a(k; 1) = 5 \cdot p(k)$ and hence is divisible by $5$ and not defining (`Property 2.4`), whereas
  $f(1) = 5$ is prime rather than composite.
- **Lean witness & repaired bijection** ([Structure.lean](Papers/arxiv_2012_15745/Structure.lean)):
  - Witness: `isNotDefiningCol_one` and `notDefiningCol_one_prime_value` establish
    `IsNotDefiningCol 1 ∧ (sixCoprimeSeq 1).Prime` (with `sixCoprimeSeq 1 = 5`).
  - Repaired bijection: `notDefiningColTailEquivCompositeSixCoprime` constructs the explicit
    equivalence `{n : ℕ+ // 1 < n ∧ IsNotDefiningCol n} ≃ {c : ℕ // ¬ c.Prime ∧ ∃ h : ℕ+, c = 6 * (h : ℕ) + 1 ∨ c = 6 * (h : ℕ) - 1}`
    via $n \mapsto f(n)$.

### 3. Theorem 4.19 — Missing Lower Bound $(x + 1)^2 \ge 3$ for Negative $x$

- **Source location**: `GaripovII.tex`, Section 4, Theorem 4.19 (`lines 700–707`).
- **Note**: Theorem 4.19 states that for all $x \in \mathbb{R}$,
  $$x^2 \ge 3 \implies \pi((x + 1)^2) - \pi(x^2) = \pi_{\mathrm{M}_T}((x + 1)^4) - \pi_{\mathrm{M}_T}(x^4),$$
  and its proof infers $(x + 1)^2 > 3$ from $x^2 \ge 3$. For negative real numbers such as
  $x = -2$, we have $x^2 = 4 \ge 3$ while $(x + 1)^2 = 1 < 3$, yielding
  $$\pi((-2 + 1)^2) - \pi((-2)^2) = \pi(1) - \pi(4) = 0 - 2 = -2,$$
  whereas
  $$\pi_{\mathrm{M}_T}((-2 + 1)^4) - \pi_{\mathrm{M}_T}((-2)^4) = \pi_{\mathrm{M}_T}(1) - \pi_{\mathrm{M}_T}(16) = 0 - 0 = 0 \neq -2.$$
- **Lean counterexample & amended theorems** ([Asymptotics.lean](Papers/arxiv_2012_15745/Asymptotics.lean)):
  - Counterexample: `theorem_4_19_counterexample` proves
    `¬ (∀ x : ℝ, 3 ≤ x ^ 2 → (Nat.primeCounting ⌊(x + 1) ^ 2⌋₊ : ℝ) - (Nat.primeCounting ⌊x ^ 2⌋₊ : ℝ) = (leadingCounting ((x + 1) ^ 4) : ℝ) - (leadingCounting (x ^ 4) : ℝ))`
    at $x = -2$.
  - Amended statements: `primeCounting_sq_sub_eq_leadingCounting_quartic_sub` proves the identity
    under `3 ≤ x ^ 2` and `3 ≤ (x + 1) ^ 2`, and
    `primeCounting_sq_sub_eq_leadingCounting_quartic_sub_of_nonneg` proves it for all $x \ge 0$
    with $3 \le x^2$.

## Source & Attribution

- **Title**: *About one matrix of composite numbers and her applications*
- **Author(s)**: Ilshat Garipov
- **Copyright**: Copyright © 2020 Ilshat Garipov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.15745 (`arXiv:2012.15745v1`); arXiv math.GM (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, properties, corollaries, conclusions, and theorems in
Sections 1–5 of `GaripovII.tex` (`arXiv:2012.15745v1`) are formalized and proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or `sorry`.
Three source statements whose literal hypotheses admit counterexamples—Theorem 2.1 (requiring finite
nonzero rank), Conclusion 4.2 (excluding column $n = 1$, where $f(1) = 5$ is prime), and
Theorem 4.19 (requiring $(x + 1)^2 \ge 3$ alongside $x^2 \ge 3$)—are accompanied by explicit
counterexamples and proved under sharp amended hypotheses (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 1 (Construction of $T$) | [Matrix.lean](Papers/arxiv_2012_15745/Matrix.lean) | `shiftedPrime`, `sixCoprimeSeq`, `tMatrixEntry`, Hermite floor identities (`hermite_floor_identity`, `hermite_floor_two`), Theorem 1.1 (`tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq`), Definitions 1.1–1.4 (`IsDefining`, `definingSet`, `IsNotDefining`, `notDefiningSet`, `IsLeadingAt`, `leadingSet`, `tMatrix`, `tMatrixStar`), Lemma 1.1 (`sixCoprimeSeq_odd`, `sixCoprimeSeq_even`, `mem_range_sixCoprimeSeq_iff`). |
| Section 2 (Basic Properties of $T$) | [Matrix.lean](Papers/arxiv_2012_15745/Matrix.lean) | Properties 2.1–2.9 (`tMatrix_row_infinite`, `tMatrix_col_infinite`, `tFiniteSubmatrix_rank_eq_one`, `tLeadingSubmatrix_rank_eq_one`, `tMatrixReal_hasInfiniteDet_zero`, `first_row_notDefining_and_leading`, `exists_leading_off_diagonal`, `disjoint_definingSet_notDefiningSet`, `leadingSet_inter_notDefiningSet`, `shiftedPrime_sq_strictMono`, `isSemiprime_of_mem_definingSet`), Definition 2.1 (`IsSemiprime`), Theorem 2.1 (`hasInfiniteDet_zero_of_finite_pos_rank`, `infIdentity_not_hasInfiniteDet_zero`). |
| Section 3 (Number- & Set-Theoretic Preliminaries) | [Structure.lean](Papers/arxiv_2012_15745/Structure.lean) | Property 3.1 (`prime_gt_three_six_coprime`), Theorems 3.2–3.10 (`infinite_primes_six_mul_add_one`, `infinite_primes_six_mul_sub_one`, `infinite_primes`, `infinite_diff_finite`, `countable_infinite_diff_finite`, `countable_iUnion_of_countable`, `countable_infinite_iUnion`, `countable_biUnion_finite`, `countable_infinite_biUnion_finite`, `countable_subset_of_countable`, `countable_union_of_countable`, `countable_infinite_union_of_countable`, `unique_prime_factorization`). |
| Section 4 (Basic Theorems, Lemma 4.1–Theorem 4.12) | [Structure.lean](Papers/arxiv_2012_15745/Structure.lean) | Lemma 4.1 (`mem_tMatrixSet_six_coprime`), Lemma 4.2 & `#_k(a)` (`existsUnique_leading_in_row`, `leadingCol`, `rowPosInRow`), Theorem 4.3 (`isLeadingAt_iff_corner_eq`), Theorem 4.4 (`col_has_notDefining_iff_all_notDefining`), Corollary 4.5 (`col_has_defining_iff_all_tail_defining`), Lemmas 4.6–4.7 (`existsUnique_leading_in_defining_col`, `col_has_defining_iff_prime`), Conclusions 4.1–4.2 (`definingColEquivPrimeGtFive`, `definingColEmbeddingPrime`, `notDefiningColTailEquivCompositeSixCoprime`, `notDefiningCol_one_prime_value`), Theorems 4.8–4.10 (countability and infinitude of $\widetilde{T}, \mathrm{M}_T, nD_T, D_T, D_{T,6h\pm 1}, nD_{T,6h\pm 1}$: `*_countable`, `*_infinite`, `*_countable_infinite`), Theorem 4.11 (`transition_down_defining`), Theorem 4.12 & Comment (`singular_submatrix_between_notDefiningCols`, `exists_consecutive_notDefiningCols_no_defining_between`). |
| Section 4 (Counting & Asymptotics, Prop. 4.13–Cor. 4.25) | [Asymptotics.lean](Papers/arxiv_2012_15745/Asymptotics.lean) | `leadingCounting`, Proposition 4.13 (`real_eq_floor_add_fract`, `real_eq_int_add_fract_unique`), Properties 4.14–4.17 (`floor_le_self`, `fract_nonneg_and_lt_one`, `primeCounting_floor_eq_primeCounting_intFloor`, `leadingCounting_eq_leadingCounting_intFloor`), Theorem 4.18 (`primeCounting_eq_leadingCounting_add_two`), Theorem 4.19 (`theorem_4_19_counterexample`, `primeCounting_sq_sub_eq_leadingCounting_quartic_sub`), Proposition 4.20 (`leadingCounting_chebyshev_bounds`), Corollary 4.21 (`shiftedPrime_sq_chebyshev_bounds`), Proposition 4.22 (`leadingCounting_explicit_bounds`, `leadingCounting_eventually_bounds`), Theorem 4.23 (`primeCounting_isEquivalent_div_log`), Proposition 4.24 (`leadingCounting_isEquivalent_two_sqrt_div_log`), Corollary 4.25 (`primeCounting_isEquivalent_half_sqrt_mul_leadingCounting`). |
| Section 5 ($T$-Matrix Sieve Algorithm & Complexity) | [SieveAlgorithm.lean](Papers/arxiv_2012_15745/SieveAlgorithm.lean) | Theorem 5.1 (`not_prime_mem_tMatrixSet_of_six_coprime`, `mem_tMatrixSet_iff_not_prime_six_coprime`), executable Algorithm №1 (`sieveStepJ1`, `sieveStepJ2`, `sieveBinarySearch`, `tMatrixSieve`, `mem_tMatrixSieve_iff`, `tMatrixSieve_pairwise_lt`), Theorem 5.2 (`mertens_second_formula_explicit`, `mertens_second_formula_isBigO`, `meisselMertens_eulerMascheroni_series`), Proposition 5.3 (`rowEntriesUpTo_lt`, `sum_crossedOutCount_isBigO`, `sieveWorkCount_isBigO`), Proposition 5.4 (`stepTwoSeqJ1_eq_tMatrixEntry`, `stepTwoSeqJ2Int_eq_tMatrixEntry`, `crossedOut_range_eq_Icc`), Proposition 5.5 (`sieveArrayLen_eq_card_sixCoprime_add_one`), Corollary 5.6 (`sieveArrayLen_lt_self`, `sieveArrayLen_isBigO`). |
