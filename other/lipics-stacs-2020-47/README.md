# On Computing Multilinear Polynomials Using Multi-r-ic Depth Four Circuits

Lean 4 formalization of Suryajith Chillara, *On Computing Multilinear Polynomials Using Multi-r-ic Depth Four Circuits* (LIPIcs STACS 2020, DOI: https://doi.org/10.4230/LIPIcs.STACS.2020.47).

## Source & Attribution

- **Title**: *On Computing Multilinear Polynomials Using Multi-r-ic Depth Four Circuits*
- **Author(s)**: Suryajith Chillara
- **Copyright**: Copyright © Suryajith Chillara (retained under CC BY 3.0).
- **Source**: `lipics-stacs-2020-47`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2020.47; LIPIcs STACS 2020
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/lipics_stacs_2020_47/Defs.lean`](Papers/lipics_stacs_2020_47/Defs.lean) — syntactic multi-$r$-ic depth-four (`ΣΠΣΠ`) circuits (`DepthFourCircuit`, `IsMultiRic`, `HasBottomSupport`, `Computes`), projected shifted skew partial derivatives (`projShiftedSkewSpace`, `gammaMeasure`), sub-additivity (`Proposition 3`), monomial distance (`Definition 4`), and preservation under zero-restrictions and variable projections.
- [`Papers/lipics_stacs_2020_47/Families.lean`](Papers/lipics_stacs_2020_47/Families.lean) — explicit multilinear polynomial families $f_{n,\alpha,k}$ (`fPoly`) and $P_{n,\alpha,k}$ (`pPoly`), multilinearity, and exact total degree $k(2\alpha + 1)$.
- [`Papers/lipics_stacs_2020_47/Combinatorics.lean`](Papers/lipics_stacs_2020_47/Combinatorics.lean) — factorial ratio estimate (`Lemma 5`), strong inclusion-exclusion / Chung–Erdős union bound (`Lemma 6`), binomial inequalities, and the generalized Hamming / Gilbert–Varshamov packing bound (`Claim 10`).
- [`Papers/lipics_stacs_2020_47/UpperBound.lean`](Papers/lipics_stacs_2020_47/UpperBound.lean) — pair-merging preprocessing (`exists_processed_factorization`) and upper bounds on $\Gamma_{k,\ell}$ for low-bottom-support multi-$r$-ic depth-four circuits (`Lemma 8`, `Lemma 9`).
- [`Papers/lipics_stacs_2020_47/LowerBound.lean`](Papers/lipics_stacs_2020_47/LowerBound.lean) — $Y$-partial derivatives of $f_{n,\alpha,k}$ (`Observation 1`), monomial distance lower bound (`Claim 11`), shifted-ball counts and overlap bounds (`Claim 13`, `Claim 14`, `Lemma 12`), and the lower bound on $\Gamma_{k,\ell}(f_{n,\alpha,k})$ (`Lemma 15`).
- [`Papers/lipics_stacs_2020_47/Theorem16.lean`](Papers/lipics_stacs_2020_47/Theorem16.lean) — $\exp(\Omega(k \log n))$ size lower bound for low-bottom-support multi-$r$-ic depth-four circuits computing $f_{n,\alpha,k}$ (`Theorem 16`) and its joint non-vacuity witness (`theorem16_nonvacuity_witness`).
- [`Papers/lipics_stacs_2020_47/RandomRestriction.lean`](Papers/lipics_stacs_2020_47/RandomRestriction.lean) — random zero-restriction lemmas (`Lemma 7`, `Lemma 17`), the main $\exp(\Omega(\log^2 n))$ size lower bound for syntactically multi-$r$-ic depth-four circuits ($r < n^{0.2}$) computing an explicit multilinear polynomial on $n^{O(1)}$ variables of degree $\Theta(\log^2 n)$ (`Theorem 1`), and its joint non-vacuity witness (`theorem1_nonvacuity_witness`).

## Main Results

| Source Item | Lean Declaration (`Papers.lipics_stacs_2020_47.*`) |
|---|---|
| Theorem 1 | `theorem1_multiRic_depthFour_lowerBound`, `theorem1_multiRic_depthFour_lowerBound_explicit` |
| Definition 2 | `DepthFourCircuit.IsMultiRicVec`, `DepthFourCircuit.IsMultiRic` |
| Proposition 3 | `gammaMeasure_add_le` |
| Definition 4 | `monomialDist`, `monomialDist_worked_example` |
| Lemma 5 | `lemma5_factorial_ratio`, `abs_log_factorial_div_sub_le` |
| Lemma 6 | `lemma6_strong_inclusion_exclusion`, `card_biUnion_ge_of_second_moment` |
| Lemma 7 | `lemma7_random_restriction_projection` (counterexample: `lemma7_counterexample_zeroProb_ge`) |
| Observation 1 | `observation1_pderiv_fPoly`, `evalYZero_pderivY_fPoly` |
| Lemma 8 | `lemma8_gammaMeasure_prod_le`, `gammaMeasure_prod_le_sum_choose` (counterexample: `lemma8_counterexample_t_lt_k`) |
| Lemma 9 | `lemma9_gammaMeasure_circuit_le`, `lemma9_gammaMeasure_circuit_le_sum_choose` |
| Claim 10 | `claim10_exists_hamming_packing` |
| Claim 11 | `claim11_monomialDist_pderiv_fPoly` |
| Lemma 12 | `lemma12_card_shiftedUnion_ge`, `card_shiftedUnion_ge_min` (counterexample: `lemma12_counterexample_without_lambda_ge_one`) |
| Claim 13 | `claim13_card_shiftedBall` |
| Claim 14 | `claim14_card_shiftedBall_inter_le` |
| Lemma 15 | `lemma15_gammaMeasure_fPoly_ge`, `lemma15_gammaMeasure_fPoly_ge_min`, `lemma15_gammaMeasure_fPoly_ge_card` |
| Theorem 16 | `theorem16_lowBottomSupport_lowerBound`, `theorem16_lowBottomSupport_lowerBound_explicit` |
| Lemma 17 | `lemma17_random_restriction_bottomSupport` |

## Formalization Notes

Every headline theorem (`Theorem 1` and `Theorem 16`) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Five minor statement details in `paper.md` (LIPIcs STACS 2020, DOI `10.4230/LIPIcs.STACS.2020.47`) are clarified and repaired below, accompanied by compiling witnesses for the repaired intermediate lemmas:

1. **Lemma 6 (`paper.md:128` vs. `paper.md:277–313`) — unordered-pairs convention in the overlap sum.**
   While the display in Lemma 6 writes $\sum_{i,j \in [t],\, i \neq j} |W_i \cap W_j| \le \lambda \sum_{i \in [t]} |W_i|$, the proof of Lemma 12 (`paper.md:277, 284, 313`) bounds $\binom{t}{2} \le \frac{t^2}{2}$ unordered pairs in $T_2$ and applies Lemma 6 with $\lambda = T_2 / T_1$ to obtain the factor $1 / (4\lambda)$ (since $1 + 2\lambda \le 4\lambda$ for $\lambda \ge 1$). `Papers.lipics_stacs_2020_47.lemma6_strong_inclusion_exclusion` formalizes the unordered-pairs hypothesis $\sum_{i < j} |W_i \cap W_j| \le \lambda \sum_i |W_i|$, while `Papers.lipics_stacs_2020_47.card_biUnion_ge_of_second_moment` records the sharp Chung–Erdős bound $\frac{1}{1+c}\sum_i |W_i|$ for the ordered-pair sum.

2. **Lemma 7 (`paper.md:149` vs. `paper.md:410`) — direction of the zero-probability inequality.**
   The statement of Lemma 7 (`paper.md:149`) writes that $\rho$ sets each variable to zero independently with probability *at least* $1 - p$. Taking zero probability $1$ ($q = 0$) satisfies $1 \ge 1 - p$, yet almost surely yields $\rho(P_{n,\alpha,k}) = 0$, of which $f_{n,\alpha,k} \ne 0$ is not a projection; this is witnessed by `Papers.lipics_stacs_2020_47.lemma7_counterexample_zeroProb_ge`. As used in the proof (`paper.md:410`) and in the proof of Theorem 1 (`paper.md:392`), the hypothesis is zero probability *at most* $1 - p$ (equivalently, survival probability $q \ge p$). Under this repaired hypothesis, `Papers.lipics_stacs_2020_47.lemma7_random_restriction_projection` proves the exact $1 - 2^{-N_0}$ probability bound.

3. **Lemma 8 (`paper.md:171`) and preprocessing (`paper.md:163–169`) — the boundary case $t < k$ and pair merging.**
   The statement of Lemma 8 omits the assumption $k \le t$. When $t < k$ we have $\binom{t}{k} = 0$, whereas taking $t = 0$, $k = 1$, $\ell = 1$, $\mu = 1$, $m = 5$, and $T = y_0$ gives $\Gamma_{1,1}(T) \ge 1 > 0 = \binom{0}{1}\binom{5}{2}\cdot 2$, witnessed by `Papers.lipics_stacs_2020_47.lemma8_counterexample_t_lt_k`. We prove Lemma 8 both with $k \le t$ (`Papers.lipics_stacs_2020_47.lemma8_gammaMeasure_prod_le`) and unconditionally with $\binom{t}{\min(t, k)}$ (`Papers.lipics_stacs_2020_47.gammaMeasure_prod_le_sum_choose`), so `Papers.lipics_stacs_2020_47.lemma9_gammaMeasure_circuit_le` requires no extra per-term assumption. For the preprocessing step (`paper.md:163–169`), greedily merging any two factors whose $Z$-monomial supports sum to at most $\mu$ (`Papers.lipics_stacs_2020_47.exists_processed_factorization`) achieves the exact factor count bound $t \le \lfloor 2mr/\mu \rfloor$ without a $+1$ edge case.

4. **Lemma 12 (`paper.md:259`) and Lemma 15 — omitted $\lambda \ge 1$ and $4\Delta(d - k) \le m$ hypotheses.**
   The proof of Lemma 12 (`paper.md:297–307`) requires $\lambda = \frac{t}{2(m/\ell)^\Delta} \ge 1$ (and $(d - k)^2 = o(m)$, $\Delta^2 = o(m)$ so $(1 - (d - k)/m)^\Delta$ is bounded below). Without $\lambda \ge 1$, the stated lower bound $\frac{1}{2}(m/\ell)^\Delta \binom{m - (d - k)}{\ell}$ can exceed $t\binom{m - (d - k)}{\ell}$ (and even the Singleton bound $|P| \le n^{2k - \Delta_0 + 1}$, `Papers.lipics_stacs_2020_47.card_packing_le_singleton`); a concrete counterexample with $m = 10$, $d - k = 2$, $\ell = 1$, $\Delta = 1$, and $t = 1$ ($8 < 40$) is proved in `Papers.lipics_stacs_2020_47.lemma12_counterexample_without_lambda_ge_one`. We formalize both the repaired exact statement under $\lambda \ge 1$ and $4\Delta(d-k) \le m$ (`Papers.lipics_stacs_2020_47.lemma12_card_shiftedUnion_ge`) and the unconditional Chung–Erdős lower bound $\frac{1}{2}\min\bigl(|P|, ((m - (d - k))/\ell)^\Delta\bigr)\binom{m - (d - k)}{\ell}$ (`Papers.lipics_stacs_2020_47.card_shiftedUnion_ge_min`). Likewise, `Papers.lipics_stacs_2020_47.lemma15_gammaMeasure_fPoly_ge` inherits Lemma 12's $\lambda \ge 1$ and $4\Delta(d - k) \le m$ repairs, alongside the unconditional Chung–Erdős form `Papers.lipics_stacs_2020_47.lemma15_gammaMeasure_fPoly_ge_min` and direct cardinality lower bound `Papers.lipics_stacs_2020_47.lemma15_gammaMeasure_fPoly_ge_card`.

5. **Theorem 16 (`paper.md:336, 357–365`) — integer-rounding tolerance on $\alpha$ and internal proof parameters.**
   Because $\alpha \in \mathbb{N}$ is a natural number while $\mathrm{alphaTarget}(n) = \frac{(2 - \delta)\log n}{0.9\,\delta\,\log(2/(1 - \varepsilon))}$ (with $\delta = 0.25$ and $\varepsilon = 0.8$) is real-valued, `Papers.lipics_stacs_2020_47.theorem16_lowBottomSupport_lowerBound` and `Papers.lipics_stacs_2020_47.theorem16_lowBottomSupport_lowerBound_explicit` replace the real equality $\alpha = \mathrm{alphaTarget}(n)$ with the integer-rounding tolerance $|(\alpha : \mathbb{R}) - \mathrm{alphaTarget}(n)| \le 1$. Moreover, the factor $0.9$ in the denominator of $\mathrm{alphaTarget}(n)$ makes $(2/(1 - \varepsilon))^{\delta \alpha k} = n^{(2 - \delta)k / 0.9} > n^{(2 - \delta)k}$ (exceeding the Singleton bound $n^{(2 - \delta)k + 1}$ on $|P|$ for large $k$) and therefore violates $\lambda \ge 1$ at the internal choices $\Delta_0 = 0.25 k$ and $\ell = 0.1 m$. Nevertheless, Theorem 16 holds for any integer $\alpha$ satisfying $|(\alpha : \mathbb{R}) - \mathrm{alphaTarget}(n)| \le 1$ and every $k \ge 1$: choosing internal proof parameters $\ell = \lfloor m / 200 \rfloor$ and $\Delta_0 = 1$ (for $k \le 10$) or $\Delta_0 = \lfloor (k + 9) / 10 \rfloor$ (for $k \ge 11$) inside the universal Chung–Erdős bound `Papers.lipics_stacs_2020_47.lemma15_gammaMeasure_fPoly_ge_min` yields the explicit lower bound $s \ge \exp(\frac{1}{4} k \log n)$ in `Papers.lipics_stacs_2020_47.theorem16_lowBottomSupport_lowerBound_explicit`.
