# On the Degree of Boolean Functions as Polynomials over $\mathbb{Z}_m$

Lean 4 formalization of Xiaoming Sun, Yuan Sun, Jiaheng Wang, Kewen Wu, Zhiyu Xia, and Yufan Zheng's ICALP 2020 paper on lower and upper bounds for the modular
polynomial degree $\deg_m(f)$ of Boolean functions over $\mathbb{Z}_m$, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the Degree of Boolean Functions as Polynomials over $\mathbb{Z}_{m}$*
- **Author(s)**: Xiaoming Sun, Yuan Sun, Jiaheng Wang, Kewen Wu, Zhiyu Xia, Yufan Zheng
- **Copyright**: Copyright © Xiaoming Sun, Yuan Sun, Jiaheng Wang, Kewen Wu, Zhiyu Xia, and Yufan Zheng (retained under CC BY 3.0).
- **Source**: `lipics-icalp-2020-100`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.100; LIPIcs ICALP 2020
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ and an integer modulus $m \ge 2$, the modular
degree $\deg_m(f)$ is the minimum total degree of a multilinear polynomial over $\mathbb{Z}_m$
representing $f$ on $\{0, 1\}^n$. This formalization establishes all main theorems and supporting
lemmas of the paper:

1. **Prime-power moduli, symmetric functions (`Theorem 1.3`)**: For prime $p$, $k \ge 1$, and
   sufficiently large $n \ge O(p^2 k^2)$, every non-trivial symmetric Boolean function $f$ on $n$
   bits satisfies $\deg_{p^k}(f) \ge (p - 1) k$, and this bound is tight.
2. **Prime-power moduli, general non-degenerate functions (`Theorem 1.4`)**: For prime $p$,
   $k \ge 1$, and sufficiently large $n$, every non-degenerate Boolean function $f$ on $n$ bits
   satisfies $\deg_{p^k}(f) \ge (p - 1) k$, proved via Simon's sensitivity theorem and hypergraph
   Ramsey theory (`Lemma 3.6`, `Theorem 3.9`).
3. **Composite moduli, symmetric lower bound (`Theorem 1.5`)**: For any composite $m$ with distinct
   prime factors $p, q$ and any non-trivial symmetric Boolean function $f$ on $n$ bits,
   $$\deg_m(f) \ge \frac{n}{2 + \frac{1}{p - 1} + \frac{1}{q - 1}},$$
   proved via the Kronecker factorization of the modulo-$p$ Mahler matrix $A_{p^t}$, binomial
   submatrix invertibility, the Fine–Wilf periodicity lemma, and the prime-modulus degree dichotomy
   (`Lemma 4.5`).
4. **Square-free composite moduli, symmetric upper bound (`Theorem 1.6`)**: For any square-free
   composite $m$ and any $\varepsilon > 0$, there exist arbitrarily large $n$ and non-trivial
   symmetric Boolean functions $f$ on $n$ bits with $\deg_m(f) \le (1/2 + \varepsilon) n$.

## Module Structure

- `Papers/lipics_icalp_2020_100.lean`: Root export module.
- `Papers/lipics_icalp_2020_100/Basics.lean`: Boolean function subclasses, multilinear polynomial
  representation over $\mathbb{Z}$ and $\mathbb{Z}_m$, CRT decomposition, restrictions, Simon's
  sensitivity bound, periodicity, and base-$m$ period.
- `Papers/lipics_icalp_2020_100/Mahler.lean`: Forward difference operators, Mahler expansions,
  Wilson's theorem, and the exact modular degree of $\mathrm{MOD}_{p^t}^a$.
- `Papers/lipics_icalp_2020_100/PrimePower.lean`: Lucas's theorem, periodicity from low degree,
  exact and lower bounds from base period, negative binomial determinant, and Theorem 1.3.
- `Papers/lipics_icalp_2020_100/Ramsey.lean`: Hypergraph Ramsey numbers, Erdős–Rado stepping-up
  bound, symmetric restriction extraction, and Theorem 1.4.
- `Papers/lipics_icalp_2020_100/Composite.lean`: The modulo-$p$ Mahler matrix $A_{p^t}$, Kronecker
  factorization, binomial submatrix invertibility, Fine–Wilf periodicity, Lemma 4.5, and
  Theorem 1.5.
- `Papers/lipics_icalp_2020_100/UpperBound.lean`: Kronecker's approximation lemma (`Lemma 4.6`)
  and Theorem 1.6.

## Formalized Results

| Paper Result | Lean Declaration (`Papers.lipics_icalp_2020_100.*`) | Module |
| :--- | :--- | :--- |
| Fact 2.1 (Unique multilinear polynomial) | `existsUnique_multilinear_rep`, `repPoly_eq_mobiusPoly`, `totalDegree_repPoly_eq`, `totalDegree_repPoly_zmod` | `Basics` |
| Definition 2.2 ($\deg(f)$, $\deg_m(f)$) | `intDegree`, `modDegree`, `intDegree_eq_degree` | `Basics` |
| Fact 2.3 (CRT max property) | `modDegree_mul_of_coprime`, `modDegree_le_of_dvd` | `Basics` |
| Definition 2.4 & Fact 2.5 (Restriction) | `restrictFun`, `modDegree_restrictFun_le` | `Basics` |
| Definition 2.6 & Theorem 2.7 (Simon's bound) | `simon_sensitivity_lower_bound` | `Basics` |
| Definition 2.8 (Periodicity & $\pi_m(f)$) | `IsPeriodic`, `basePeriod`, `modFun`, `naeFun`, `basePeriod_three_naeFun_three`, `basePeriod_three_naeFun_four` | `Basics` |
| Theorem 2.9 (Mahler expansion) | `existsUnique_mahler_expansion` | `Mahler` |
| Fact 2.10 ($\deg_m(f)$ via Mahler coeffs) | `modDegree_le_iff_mahlerCoeff`, `modDegree_eq_sup_mahlerCoeff` | `Mahler` |
| Example 2.11 ($\mathrm{NAE}_3$, $\mathrm{NAE}_4$) | `example_2_11` | `Mahler` |
| Theorem 2.12 (Wilson's theorem) | `wilson_fwdDiff_dvd`, `wilson_mahlerCoeffZ_dvd`, `modDegree_le_of_isPeriodic_prime_pow` | `Mahler` |
| Theorem 2.13 ($\deg_{p^k}(\mathrm{MOD}_{p^t}^0)$) | `fwdDiff_dvdIndicator_leading_modEq`, `modDegree_modFun_zero` | `Mahler` |
| Equation (1) & Corollary 2.14 ($\deg_{p^k}(\mathrm{MOD}_{p^t}^a)$) | `modIndicator_mahler_shift`, `modDegree_modFun` | `Mahler` |
| Theorem 3.1 (Lucas's theorem) | `lucas_theorem` | `PrimePower` |
| Lemma 3.2 (Low degree implies periodicity) | `isPeriodic_of_modDegree_le_prime_pow_sub_one` | `PrimePower` |
| Lemma 3.3 ($\deg_p(f)$ from $\pi_p(f)$) | `modDegree_eq_of_basePeriod_prime` | `PrimePower` |
| Proposition 3.5 ($\det C_m = \pm 1$) | `negBinomMatrix`, `det_negBinomMatrix` | `PrimePower` |
| Lemma 3.4 ($\deg_{p^k}(f)$ from $\pi_p(f)$) | `modDegree_ge_of_basePeriod_prime_pow`, `modDegree_ge_of_basePeriod_prime_pow_int` | `PrimePower` |
| Theorem 1.3 (Symmetric $\deg_{p^k}(f) \ge (p-1)k$) | `theorem_1_3`, `theorem_1_3_tight`, `symPrimePowThreshold_le_sq` | `PrimePower` |
| Definition 3.8 & Theorem 3.9 (Hypergraph Ramsey) | `hypergraphRamsey`, `exists_isHypergraphRamsey`, `hypergraphRamsey_two_le`, `hypergraphRamsey_le_two_pow` | `Ramsey` |
| Lemma 3.6 (Symmetric restriction extraction) | `exists_symmetric_restriction_of_thresh`, `lemma_3_6` | `Ramsey` |
| Theorem 1.4 (Non-degenerate $\deg_{p^k}(f) \ge (p-1)k$) | `theorem_1_4`, `theorem_1_4_tight` | `Ramsey` |
| Equation (4), (6) & Proposition 4.1 ($A_{p^t}$ Kronecker) | `modMatrix`, `sum_modMatrix_mul_choose`, `modMatrix_eq_mahlerCoeff_modIndicator`, `modMatrix_mulVec_eq_mahlerCoeff`, `modMatrix_kronecker`, `modMatrix_eq_kroneckerMap` | `Composite` |
| Proposition 4.3 (Binomial submatrix invertibility) | `isUnit_det_binomSubmatrix` | `Composite` |
| Lemma 4.2 (Non-zero entry of $A_p w$) | `exists_modMatrix_mulVec_ne_zero` | `Composite` |
| Lemma 4.4 (Fine–Wilf periodicity) | `fine_wilf_periodicity` | `Composite` |
| Lemma 4.5 ($\deg_p(f) \ge \min\{n/2, (1-1/p)\pi_p(f)\}$) | `modDegree_prime_ge_min` | `Composite` |
| Theorem 1.5 (Composite lower bound) | `theorem_1_5` | `Composite` |
| Lemma 4.6 (Kronecker approximation corollary) | `kronecker_fract_gt_one_sub` | `UpperBound` |
| Theorem 1.6 (Square-free composite upper bound) | `theorem_1_6` | `UpperBound` |

## Upstream Library Reuse

This formalization builds directly on canonical definitions and theorems from `Mathlib`, `TauCeti`,
`Cslib`, and `CslibFrontier`:

- `Cslib.BitString`, `Cslib.BooleanFunction`, `Cslib.BitString.weight`, `Cslib.BitString.bitVal`,
  `Cslib.QueryComplexity.degree`, `Cslib.QueryComplexity.sensitivity` (`Cslib` / `CslibFrontier`).
- `Cslib.BitString.mobius` and `Cslib.BitString.totalDegree` (`CslibFrontier.Foundations.BooleanAnalysis`).
- `Cslib.BitString.card_relevant_le_sensitivity_mul_four_pow` (Simon's theorem, `CslibFrontier.Computability.QueryComplexity.RelevantCoordinates`).
- `TauCeti.kronecker_approximation_nat` (Kronecker's approximation theorem, `TauCeti.NumberTheory.DiophantineApproximation.Kronecker`).
- `Real.exists_pi_nat_abs_mul_sub_lt` (Dirichlet's simultaneous approximation theorem),
  `Matrix.det_vandermonde`, `Nat.stirlingSecond`, and `Matrix.kroneckerMap` (`Mathlib`).

## Formalization Notes

1. **Threshold exponent $\mu$ in Theorem 1.3**: In the source paper, Theorem 1.3 sets
   $\mu = \lceil \log_p((p - 1)k - 1) \rceil$ and requires
   $n \ge (k - 1)\varphi(p^\mu) + p^\mu - 1$. At $p = 2, k = 3$, this literal formula gives
   $\mu = \lceil \log_2 2 \rceil = 1$ and threshold $n = 3$, where the non-trivial symmetric
   function $\mathrm{NAE}_3$ has $\deg_8(\mathrm{NAE}_3) = 2 < (2 - 1)\cdot 3 = 3$
   (verified in `Papers.lipics_icalp_2020_100.theorem_1_3_literal_mu_counterexample`). The step in
   the proof requiring $(p - 1)k - 1 \le p^\mu - 1$ needs $p^\mu \ge (p - 1)k$, i.e.,
   $\mu = \lceil \log_p((p - 1)k) \rceil$ (`symPrimePowMu p k := Nat.clog p ((p - 1) * k)`). With
   this sharp adjustment, Theorem 1.3 holds for all primes $p$ and all $k \ge 1$ (`theorem_1_3`),
   retaining the paper's quadratic threshold bound $n \ge O(p^2 k^2)$ (`symPrimePowThreshold_le_sq`).

2. **Index range in Theorem 2.12 and scaling in Lemma 3.4**: Wilson's divisibility
   $p^j \mid \alpha_\ell$ in Theorem 2.12 holds for the periodic extension of $f$ at all
   $\ell \ge j \varphi(p^t) + p^t$ (`wilson_fwdDiff_dvd`), and therefore for the Mahler coefficients
   of $f$ at every in-domain index $\ell \le n$ (`wilson_mahlerCoeffZ_dvd`), yielding the degree
   upper bound `modDegree_le_of_isPeriodic_prime_pow`. If $f$ is zero-padded beyond $n$, the
   divisibility need not hold at indices $\ell > n$ (verified in
   `Papers.lipics_icalp_2020_100.theorem_2_12_padded_counterexample`). In Lemma 3.4, expressing
   the lower bound as $(k - 1)\varphi(p^t) + p^{t-1}$ (`modDegree_ge_of_basePeriod_prime_pow`)
   uniformly covers $k = 1$ as well as $k \ge 2$, and agrees with $(k - 2)\varphi(p^t) + p^t$ over
   $\mathbb{Z}$ (`modDegree_ge_of_basePeriod_prime_pow_int`); in the rank argument, dividing the
   relevant Mahler coefficients by $p^{k-1}$ yields the non-vanishing leading entry modulo $p$.

3. **Boundary index in Lemma 4.2**: The paper states Lemma 4.2 for $n < p - 1$, whereas Subcase
   II-1 of Lemma 4.5 applies it with $q = \lfloor n / p^{t-1} \rfloor$, which can reach $p - 1$.
   Our proof of `exists_modMatrix_mulVec_ne_zero` establishes Lemma 4.2 for all $1 \le n \le p - 1$,
   covering the boundary case cleanly without modification to Lemma 4.5 or Theorem 1.5.

4. **Unconditional proof of Theorem 1.6**: The source proof of Theorem 1.6 invokes Kronecker's
   lemma (`Lemma 4.6`, formalized as `kronecker_fract_gt_one_sub`) on the tuple
   $(1, \log q / \log p_1, \dots, \log q / \log p_k)$. For $k \ge 2$, $\mathbb{Q}$-linear
   independence of reciprocals of prime logarithms does not follow from unique factorization alone
   (and is open for $k \ge 3$ by Schanuel's conjecture). We prove `theorem_1_6` unconditionally by
   applying Dirichlet's simultaneous approximation theorem (`Real.exists_pi_nat_abs_mul_sub_lt`)
   to $(\log p_1 / \log p_2, \dots, \log p_1 / \log p_k)$ together with the elementary irrationality
   of $\log p_1 / \log p_2$, directly producing prime powers $p_1^{r_1}, \dots, p_k^{r_k}$ within a
   multiplicative factor $1 + \varepsilon$ of one another.
