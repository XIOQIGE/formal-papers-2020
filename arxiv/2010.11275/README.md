# Formalization of *Determinant of $\mathbb{F}_p$-hypergeometric solutions under ample reduction* (`arXiv:2010.11275v1`)

## Source & Attribution

- **Title**: *Determinant of $\mathbb F_p$-hypergeometric solutions under ample reduction*
- **Author(s)**: Alexander Varchenko
- **Copyright**: Copyright © 2020 Alexander Varchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.11275 (`arXiv:2010.11275v1`); arXiv math.AG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes Sections 2–8 of `arXiv:2010.11275v1` (`main.tex`, terminating at `\end{document}` on line 2528; uncompiled trailing draft material after `\end{document}` is excluded) inside `namespace Papers.arxiv_2010_11275`. Every compiled theorem in the paper — including the Section 7.1 complex hypergeometric arrangement determinant (`complex_hypergeom_det_repaired`, `complex_hypergeom_det_nonresonant`, proved via `Complex.varchenko_arrangement_beta_determinant` in `PaperLib.Analysis.SpecialFunctions.SimplexBeta.VarchenkoDeterminant`), the KZ differential equations for $I^{[l]}(z)$, $\mathfrak{sl}_2$ tensor representation and Casimir intertwining, $\Gamma_{\mathbb{F}_p}$ via Morita's $p$-adic Gamma function, the $n = 2$ complex and $\mathbb{F}_p$ beta formulas, leading-term classification under $>_\sigma$, linear independence over $\mathbb{F}_p(z)$ and $\mathbb{F}_p[z^p]$, the repaired $\mathbb{F}_p$-hypergeometric determinant formulas (`det_hypergeomCoordMatrix_repaired`, `det_hypergeomCoordMatrix_factorial`), the trivial-bundle isomorphism over $(\mathbb{F}_p^n)^o$ (`singTrivialBundleEquiv`), uniqueness (`eq_hypergeomSol_of_idLead_of_degreeOf_lt`), $L$-admissible filtration (`lAdmissibleModule_exponentM_eq_hypergeomModule`), completeness under ample reduction (`kzSolutionModule_eq_hypergeomModule_of_ampleReduction`), and every discrepancy counterexample under [Formalization Notes](#formalization-notes) — is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

### Paper Modules (`Papers/arxiv_2010_11275/`)

| Module | Sections / Topics | Key Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2010_11275/Defs.lean) | Sec. 2.1, 2.3–2.5: KZ equations, $\mathbb{F}_p$-integrals, $M_i$, $I^{[l]}(z)$, ample reduction | `omegaMat`, `IsKZSolution`, `fpIntegral`, `mvFpIntegral`, `exponentM`, `masterPoly`, `hypergeomSol`, `hypergeomRank`, `HasAmpleReduction`, `frobeniusSubring`, `hypergeomModule` |
| [HypergeomSolutions.lean](Papers/arxiv_2010_11275/HypergeomSolutions.lean) | Sec. 2.4–2.6, 3.1: Theorem 2.1, Lemmas 2.3, 2.5, 3.1, Sec. 2.6 example | `hypergeomSol_isKZSolution`, `hypergeomRank_lt`, `ampleReduction_of_prime_eq`, `ampleReduction_subset_sum_bounds`, `example_n2_p3_q2`, `hypergeomSol_isHomogeneous`, `hypergeomSol_coeff_eq`, `hypergeomSol_coeff_ne_zero_iff`, `hypergeomSol_coeff_weight_eq` |
| [Sl2Representation.lean](Papers/arxiv_2010_11275/Sl2Representation.lean) | Sec. 3.2–3.3: `TauCeti.Sl2Std` irreducibility, $V[-2]$, $\mathrm{Sing}\,V[-2]$, $\Omega_{ij}^{\mathfrak{sl}_2}$ | `sl2Std_isSl2Triple`, `sl2StdLowerBasis`, `sl2Std_irreducible`, `sl2TensorSpace`, `weightMinusTwoSubspace`, `singWeightMinusTwoSubspace`, `coordToWeightMinusTwoEquiv`, `finrank_singWeightMinusTwoSubspace`, `iotaTensorPoly_hypergeomSol_mem_sing`, `casimirSl2Op_intertwines_omegaMat` |
| [FpGammaBeta.lean](Papers/arxiv_2010_11275/FpGammaBeta.lean) | Sec. 4: complex beta, $(x!)_p$, $\Gamma_{\mathbb{F}_p}$, Lemmas 4.1–4.2, Theorem 4.3, $\mathbb{F}_p$-beta | `complex_beta_integral`, `complex_kz_two_solution_beta`, `complex_kz_two_solution_paper_typo_counterexample`, `padicFactorial`, `fpGammaNat`, `fpGamma`, `fpGamma_eq_toZMod_moritaGamma`, `fpGamma_mul_one_sub_general`, `fpGamma_mul_one_sub`, `fpGamma_mul_one_sub_paper_counterexample`, `moritaGamma_succ_paper_sign_counterexample`, `lem_ga_repaired`, `thm_beta_repaired`, `fpBetaIntegral` |
| [LeadingTerm.lean](Papers/arxiv_2010_11275/LeadingTerm.lean) | Sec. 5: $>_\sigma$ order, Lemma 5.1, Theorem 5.3, Corollaries 5.2, 5.4–5.6, Sec. 5.3 example | `sigmaLexLt`, `scalarSigmaLeadMon`, `sigmaLeadMon`, `omegaMatM`, `IsLeadingSystemSol`, `kzSolution_idLeadCoeff_omegaMatM`, `isLeadingSystemSol_iff`, `homogeneous_kzSolution_deg_mod`, `card_projective_leadingSystemSol`, `example53_kzSolution_mem_span` |
| [HypergeomLeadingTerm.lean](Papers/arxiv_2010_11275/HypergeomLeadingTerm.lean) | Sec. 6 & Theorem 2.2: $i(l)$, Theorem 6.1, Lemma 6.2, Corollary 6.3, Sec. 6.4 example | `leadIndex`, `idLeadMon_hypergeomSol`, `hypergeomSol_idLeadCoeff_repaired`, `hypergeomSol_sigmaLeadCoeff_repaired`, `leadIndex_strictAnti`, `leadIndex_of_ampleReduction`, `linearIndependent_hypergeomSol_fractionRing`, `linearIndependent_hypergeomSol_frobenius`, `example64_l1_s34_repaired` |
| [DeterminantDiffEq.lean](Papers/arxiv_2010_11275/DeterminantDiffEq.lean) | Sec. 7.1, 7.2, 7.4: Theorem 7.1, $(w_j)$, $c(z)$, Lemmas 7.4–7.6 | `complex_hypergeom_det_repaired`, `complex_hypergeom_det_nonresonant`, `singBasis`, `hypergeomCoordMatrix`, `fpGamma_prod_div_eq_factorial`, `trace_omegaMatM_sing`, `det_hypergeomCoordMatrix_isScalarDetDiffEq`, `yZeroPoly_isScalarDetDiffEq`, `sub_pow_dvd_of_isScalarDetDiffEq` |
| [DeterminantFormula.lean](Papers/arxiv_2010_11275/DeterminantFormula.lean) | Sec. 7.2–7.5: Theorem 7.2, Lemma 7.3, Corollary 7.7, non-vacuity | `det_hypergeomCoordMatrix_ne_zero`, `scalarSigmaLeadCoeff_id_det_hypergeomCoordMatrix`, `sub_pow_dvd_det_hypergeomCoordMatrix`, `det_hypergeomCoordMatrix_repaired`, `det_hypergeomCoordMatrix_factorial`, `singFiberLinearEquiv`, `singTrivialBundleEquiv`, `ample_three_point_nonvacuity` |
| [SolutionSpaceProperties.lean](Papers/arxiv_2010_11275/SolutionSpaceProperties.lean) | Sec. 8: Theorems 8.1–8.3 (uniqueness, $L$-admissible filtration, ample completeness) | `eq_hypergeomSol_of_idLead_of_degreeOf_lt`, `eq_hypergeomSol_rank_of_idLead`, `IsLAdmissible`, `lAdmissibleModule`, `mem_lAdmissibleModule_zero_iff`, `lAdmissibleModule_exponentM_eq_hypergeomModule`, `kzSolutionModule_eq_hypergeomModule_of_ampleReduction` |

### Upstream Reusable Dependencies

- `PaperLib.Analysis.SpecialFunctions.SimplexBeta.VarchenkoDeterminant` and its supporting `SimplexBeta.ArrangementBeta*` modules: complex reciprocal Gamma, ray-power branch choices, regularized arrangement beta integrals (`Complex.regArrangementBetaEntry`), $n = 2$ explicit evaluation, sharpness counterexamples, and an unconditional proof of Varchenko's general arrangement beta determinant theorem `Complex.varchenko_arrangement_beta_determinant`.
- `PaperLib.NumberTheory.Padics.MoritaGamma`: `Nat.coprimeFactorial`, `PadicInt.moritaSeq`, and `PadicInt.moritaGamma` with prime-power congruences, functional equation, and reflection law.
- `TauCeti.Algebra.Lie.Sl2.Standard`: canonical highest-weight representation `TauCeti.Sl2Std`, used directly as $V_{m_j}$ over $\mathbb{F}_p$ with `TauCeti.Sl2Std.{diag,raise,lower,basis,isSl2Triple_diag_raise_lower}`.

## Formalization Notes

Several formulas in `arXiv:2010.11275v1` (`main.tex`, stopping at `\end{document}` on line 2528) require sign, exponent, degree-bound, or regularization adjustments under the paper's standing assumptions; each is accompanied by an explicit Lean counterexample theorem and a proved repaired formulation inside `namespace Papers.arxiv_2010_11275`.

### 1. Typo in Two-Point Complex Hypergeometric Formula (Eq. (4.3), Section 4.1)

- **Location**: `main.tex`, Section 4.1, Eq. (4.3) (line 1098).
- **Discrepancy**: The numerator of Eq. (4.3) displays $\Gamma(-m_1/q + 1)\,\Gamma(-m_1/q + 1)$ with $m_1$ repeated in the second factor, instead of $\Gamma(-m_1/q + 1)\,\Gamma(-m_2/q + 1)$ (which appears in the positive-integer specialization Eq. (4.5) at line 1139).
- **Counterexample**: [`complex_kz_two_solution_paper_typo_counterexample`](Papers/arxiv_2010_11275/FpGammaBeta.lean) at prime $q = 5$, $m = (1, 3)$, $z = (0, 1)$ with unit branch coefficients shows the repeated-factor expression differs from the beta integral value since $\Gamma(4/5) \neq \Gamma(2/5)$.
- **Repaired statement**: [`complex_kz_two_solution_beta`](Papers/arxiv_2010_11275/FpGammaBeta.lean).

### 2. Sign Normalization of $\Gamma_p(x + 1)$ and $\Gamma_{\mathbb{F}_p}(k + 1)$, and Downstream Quotients (Sections 4.2–4.3, 6.1, 7.2–7.3, 8.1)

- **Root cause** (`main.tex`, Section 4.2, lines 1150–1163): From $\Gamma_p(x) = (-1)^x \prod_{1 \le j < x,\, (j, p) = 1} j$ and $\Gamma_{\mathbb{F}_p}(0) = 1$, $\Gamma_{\mathbb{F}_p}(1) = -1$, for positive integers $x$ one obtains $\Gamma_p(x + 1) = (-1)^{x + 1}(x!)_p$ in $\mathbb{Z}_p$ rather than $\Gamma_p(x + 1) = (-1)^x (x!)_p$ printed at line 1155. Consequently, for an odd prime $p$ and $0 \le k < p$,
  $$\Gamma_{\mathbb{F}_p}(k + 1) = (-1)^{k + 1} k!,$$
  and every quotient of $n$ numerator values $\Gamma_{\mathbb{F}_p}(A_1 + 1)\cdots \Gamma_{\mathbb{F}_p}(A_n + 1)$ by one denominator value $\Gamma_{\mathbb{F}_p}(\sum A_k - (n - 1)p + 1)$ has sign $(-1)^{\sum A_k + n - (\sum A_k - (n - 1)p + 1)} = (-1)^{(n - 1)(p + 1)} = +1$ relative to the factorial quotient, rather than $(-1)^{n - 1}$.
- **$p$-adic Counterexample**: [`moritaGamma_succ_paper_sign_counterexample`](Papers/arxiv_2010_11275/FpGammaBeta.lean) in $\mathbb{Z}_3$ at $x = 1$ (comparing `PadicInt.moritaGamma 3 (1 + 1)` against `(-1)^1 * Nat.coprimeFactorial 3 1`).

This sign shift propagates through five downstream displays:

1. **Lemma 4.2 (Eq. (4.6), lines 1184–1203)**:
   - *Discrepancy*: The last equality prints $(-1)^A \frac{\Gamma_{\mathbb{F}_p}(A+1)\Gamma_{\mathbb{F}_p}(B+1)}{\Gamma_{\mathbb{F}_p}(A+B-p+1)}$ instead of $(-1)^{A+1}$.
   - *Counterexample*: [`lem_ga_paper_sign_counterexample`](Papers/arxiv_2010_11275/FpGammaBeta.lean) at $p = 3, A = 2, B = 2$, where $A! B! / (A + B - p)! = 2!\,2!/1! = 4 \equiv 1 \pmod 3$, so $(-1)^{A+1} A! B! / (A + B - p)! = 2 \in \mathbb{F}_3$ (matching $B\binom{B-1}{A+B-p} = 2$) while $(-1)^A \frac{\Gamma_{\mathbb{F}_3}(3)\Gamma_{\mathbb{F}_3}(3)}{\Gamma_{\mathbb{F}_3}(2)} = 1 \in \mathbb{F}_3$.
   - *Repaired statement*: [`lem_ga_repaired`](Papers/arxiv_2010_11275/FpGammaBeta.lean).
2. **Theorem 4.3 (Eq. (4.9), lines 1246–1267)**:
   - *Discrepancy*: The prefactors $(-1)^{M_2}$ and $(-1)^{M_1}$ are shifted by $-1$, so the true prefactors in the $\Gamma_{\mathbb{F}_p}$ form are $(-1)^{M_2 + 1}$ and $(-1)^{M_1 + 1}$.
   - *Counterexample*: [`thm_beta_paper_sign_counterexample`](Papers/arxiv_2010_11275/FpGammaBeta.lean) at $n = 2, p = 7, q = 3, m = (2, 2)$ ($M = (4, 4)$, ample reduction).
   - *Repaired statement*: [`thm_beta_repaired`](Papers/arxiv_2010_11275/FpGammaBeta.lean).
3. **Theorem 6.1 (Eq. (6.2), lines 1690–1715) and Eq. (8.1) (lines 2174–2186)**:
   - *Discrepancy*: Applying Lemma 4.2 in Eq. (6.2) replaces $(-1)^{\sum_{j=1}^i M_j}$ by $(-1)^{1 + \sum_{j=1}^i M_j}$. In Eq. (8.1) (where the parenthesized vector is negated relative to Eq. (6.2)), the printed prefactor $(-1)^{M_{i(l)} + 1}$ omits $\sum_{j=1}^{i(l) - 1} M_j$ in the exponent (so the true prefactor matching that negated vector is $(-1)^{\sum_{j=1}^{i(l)} M_j}$).
   - *Counterexamples*: [`thm_tle_paper_sign_counterexample`](Papers/arxiv_2010_11275/HypergeomLeadingTerm.lean) at $n = 6, p = 13, q = 3, m = (2, 2, 2, 1, 1, 1), l = 1$ (testing Eq. (6.2)), and [`le_ter_paper_sign_counterexample`](Papers/arxiv_2010_11275/SolutionSpaceProperties.lean) at $n = 3, p = 7, q = 3, m = (2, 2, 2), l = 1$ (testing Eq. (8.1)).
   - *Repaired statements*: [`hypergeomSol_idLeadCoeff_repaired`](Papers/arxiv_2010_11275/HypergeomLeadingTerm.lean) and [`hypergeomSol_idLeadTerm_repaired`](Papers/arxiv_2010_11275/HypergeomLeadingTerm.lean).
4. **Eq. (7.5) (lines 1915–1921), Theorem 7.2 (Eq. (7.4), lines 1894–1911), and Lemma 7.3 (Eq. (7.8), lines 1938–1959)**:
   - *Discrepancy*:
     - In Eq. (7.5), the $\Gamma_{\mathbb{F}_p}$-quotient equals $+\frac{M_1!\cdots M_n!}{(\sum M_k - (n-1)p)!}$ without $(-1)^{n - 1}$.
     - Consequently, the factorial form of $\det c(z)$ carries $(-1)^{n - 1}$ (`det_hypergeomCoordMatrix_factorial`), so the $\Gamma_{\mathbb{F}_p}$ form Eq. (7.4) requires the same prefactor $(-1)^{n - 1}$.
     - In Eq. (7.8), taking the product of the $n - 1$ leading coefficients from Eq. (6.2) multiplies the paper's prefactor by $(-1)^{n - 1}$, shifting $n(n - 1)/2$ in the exponent of $(-1)$ to $(n - 1)(n - 2)/2$ in $\Gamma_{\mathbb{F}_p}$ form (equivalently, keeping $n(n - 1)/2$ when multiplying by $(-1)^{n - 1}$ in factorial form).
   - *Counterexamples*: [`ga_fact_paper_sign_counterexample`](Papers/arxiv_2010_11275/DeterminantDiffEq.lean), [`thm_det_paper_sign_counterexample`](Papers/arxiv_2010_11275/DeterminantFormula.lean), and [`lem_nonz_paper_sign_counterexample`](Papers/arxiv_2010_11275/DeterminantFormula.lean), all at $n = 2, p = 7, q = 3, m = (2, 2)$.
   - *Repaired statements*: [`fpGamma_prod_div_eq_factorial`](Papers/arxiv_2010_11275/DeterminantDiffEq.lean), [`scalarSigmaLeadCoeff_id_det_hypergeomCoordMatrix`](Papers/arxiv_2010_11275/DeterminantFormula.lean), [`det_hypergeomCoordMatrix_repaired`](Papers/arxiv_2010_11275/DeterminantFormula.lean), and [`det_hypergeomCoordMatrix_factorial`](Papers/arxiv_2010_11275/DeterminantFormula.lean).

### 3. Domain Restriction in the $\mathbb{F}_p$-Gamma Reflection Formula (Section 4.2)

- **Location**: `main.tex`, Section 4.2, unnumbered display (line 1178).
- **Discrepancy**: After extending $\Gamma_{\mathbb{F}_p}$ to $\mathbb{Z}$ by $p$-periodicity, the display writes $\Gamma_{\mathbb{F}_p}(x)\,\Gamma_{\mathbb{F}_p}(1 - x) = (-1)^x$ for all $x \in \mathbb{Z}$. For an odd prime $p$, the left-hand side is $p$-periodic whereas $(-1)^x$ changes sign under $x \mapsto x + p$; more precisely, the product equals $-1$ when $p \mid x$ (so it fails for even multiples of $p$) and equals $(-1)^{x \bmod p}$ when $p \nmid x$ (so it fails whenever $\lfloor x / p \rfloor$ is odd).
- **Counterexample**: [`fpGamma_mul_one_sub_paper_counterexample`](Papers/arxiv_2010_11275/FpGammaBeta.lean) at $p = 3$ for $x = 0$, $x = 4$, and $x = -1$.
- **Repaired statements**: [`fpGamma_mul_one_sub_general`](Papers/arxiv_2010_11275/FpGammaBeta.lean) (all $x \in \mathbb{Z}$) and [`fpGamma_mul_one_sub`](Papers/arxiv_2010_11275/FpGammaBeta.lean) ($1 \le x < p$).

### 4. Parameter Typo in Section 6.4 Example ($I^{[1]}_{s_{3,4}}$)

- **Location**: `main.tex`, Section 6.4, lines 1795–1800.
- **Discrepancy**: For $q = 3, p = 13, m = (2, 2, 2, 1, 1, 1)$ ($M = (8, 8, 8, 4, 4, 4)$), $l = 1$, and $s_{3,4} = (1, 2, 4, 3, 5, 6)$, the threshold index for $l = 1$ in the $s_{3,4}$-order is the 4th variable $z_3$ with exponent parameter $M_3 = 8$. Lines 1798–1799 print $-\binom{4}{3}((1 - 3/4) f^{(3)}v + f^{(5)}v + f^{(6)}v)$ (using $M_4 = 4$) instead of $-\binom{8}{3}((1 - 3/8) f^{(3)}v + f^{(5)}v + f^{(6)}v)$.
- **Counterexample**: [`example64_s34_l1_paper_typo_counterexample`](Papers/arxiv_2010_11275/HypergeomLeadingTerm.lean).
- **Repaired statement**: [`example64_l1_s34_repaired`](Papers/arxiv_2010_11275/HypergeomLeadingTerm.lean).

### 5. Column-Shift Sign and Endpoint Regularization in Complex Determinant Theorem (Theorem 7.1, Eq. (7.1), Section 7.1)

- **Location**: `main.tex`, Section 7.1, Theorem 7.1 and Eq. (7.1) (lines 1854–1870).
- **Discrepancies**:
  1. The underlying determinant formula in Varchenko's cited `[V1, V2, V3]` uses columns $l = 1, \dots, n - 1$ ($\det_{j,l=1}^{n-1} \alpha_l \int_{z_j}^{z_{j+1}} \Phi(t,z) \frac{dt}{t - z_l}$). Because $\sum_{l=1}^n \alpha_l \int_{z_j}^{z_{j+1}} \Phi(t, z) \frac{dt}{t - z_l} = 0$, replacing the first $n - 1$ columns $l \in \{1, \dots, n - 1\}$ by the last $n - 1$ columns $l + 1 \in \{2, \dots, n\}$ multiplies the $(n - 1) \times (n - 1)$ determinant by $(-1)^{n - 1}$.
  2. With $0 < m_k < q$, the integrand $\Phi(t, z)/(t - z_{l+1})$ has endpoint exponent $-m_{l+1}/q - 1 < -1$, so the literal Lebesgue integral diverges at endpoints and represents its analytic continuation / endpoint regularization (`Complex.regArrangementBetaEntry`, via Pochhammer/integration by parts).
- **Counterexamples**: [`thm_det_C_paper_sign_counterexample`](Papers/arxiv_2010_11275/DeterminantDiffEq.lean) at $n = 2, q = 3, m = (1, 1), z = (0, 1), c_- = c_+ = (1, 1)$ for the $(-1)^{n - 1}$ sign, and `Complex.not_intervalIntegrable_arrangementBeta_neg_half` (in `PaperLib.Analysis.SpecialFunctions.SimplexBeta.VarchenkoDeterminant`) for non-integrability of the unregularized integrand at $\alpha_k = -1/2$.
- **Repaired statements**: [`complex_hypergeom_det_repaired`](Papers/arxiv_2010_11275/DeterminantDiffEq.lean) and [`complex_hypergeom_det_nonresonant`](Papers/arxiv_2010_11275/DeterminantDiffEq.lean).

### 6. Individual Variable Degree Bound in Uniqueness Theorem (Theorem 8.1, Section 8.1)

- **Location**: `main.tex`, Section 8.1, Theorem 8.1 (lines 2191–2196).
- **Discrepancy**: For $1 \le l < r$, requiring only that $I(z)$ be a homogeneous polynomial KZ solution with the same $\mathrm{id}$-leading term as $I^{[l]}(z)$ does not force $I(z) = I^{[l]}(z)$: for any $l' > l$, adding $z_n^{(l' - l)p} I^{[l']}(z)$ yields another homogeneous polynomial KZ solution of the same total degree $\delta_l$ whose $\mathrm{id}$-leading monomial is $<_{\mathrm{id}}$-smaller than that of $I^{[l]}(z)$, so the $\mathrm{id}$-leading term is unchanged. Uniqueness holds when all coordinate polynomials satisfy $\deg_{z_j} I_a < p$ (or unconditionally at top rank $l = r$).
- **Counterexample**: [`thm_uniq_unbounded_deg_counterexample`](Papers/arxiv_2010_11275/SolutionSpaceProperties.lean) at $n = 6, p = 13, q = 3, m = (2, 2, 2, 1, 1, 1), l = 1$, using $I(z) = I^{[1]}(z) + z_6^{13} I^{[2]}(z)$.
- **Repaired statements**: [`eq_hypergeomSol_of_idLead_of_degreeOf_lt`](Papers/arxiv_2010_11275/SolutionSpaceProperties.lean) and [`eq_hypergeomSol_rank_of_idLead`](Papers/arxiv_2010_11275/SolutionSpaceProperties.lean).

### 7. Variable-Subscript Typo in Eq. (8.6) and Index Shift in Theorem 8.2 (Section 8.2)

- **Location**: `main.tex`, Section 8.2, Eq. (8.6) (line 2248) and Theorem 8.2 (lines 2274–2278).
- **Discrepancies**:
  1. Eq. (8.6) prints $\partial^{L_j + 1} I / \partial z_i^{L_j + 1} = 0$ (with subscript $z_i$) rather than $\partial^{L_j + 1} I / \partial z_j^{L_j + 1} = 0$.
  2. In characteristic $p$, the condition $\partial^{L_j + 1} I_a / \partial z_j^{L_j + 1} = 0$ of Eq. (8.6) holds if and only if every monomial $z_1^{d_1}\cdots z_n^{d_n}$ in the support of $I_a$ satisfies $d_j \bmod p \le L_j$ (i.e., $r_j \le L_j$ when writing $d_j = q_j p + r_j$ with $0 \le r_j < p$, allowing arbitrary $\mathbb{F}_p[z^p]$-multiples; proved in `iterate_pderiv_eq_zero_iff`). Theorem 8.2 sets $L = (M_1 + 1, \dots, M_n + 1)$, which admits solutions whose remainder $r_j$ equals $M_j + 1$ when $M_j + 1 < p$, whereas line 2294 of the proof uses $r_j \le M_j$, i.e., $L = (M_1, \dots, M_n)$.
- **Counterexample**: [`thm_L_adm_plus_one_counterexample`](Papers/arxiv_2010_11275/SolutionSpaceProperties.lean) at $n = 2, p = 5, q = 3, m = (2, 2)$ ($M = (1, 1)$, rank $r = 0$, so $\mathcal{M} = 0$, whereas $I(z) = (z_1 - z_2)^2 (1, -1)$ lies in $\mathcal{M}_{(M_1 + 1, M_2 + 1)} = \mathcal{M}_{(2, 2)}$).
- **Repaired statement**: [`lAdmissibleModule_exponentM_eq_hypergeomModule`](Papers/arxiv_2010_11275/SolutionSpaceProperties.lean).

## Verification

To verify the full formalization on the pinned Lean 4 toolchain:

```bash
lake build --no-ansi -q
```
