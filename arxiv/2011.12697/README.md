# Adaptive Covariance Estimation for Multi-Dimensional Lévy Processes (`arXiv:2011.12697`)

Lean 4 formalization of Katerina Papagiannouli, *A Lepskiĭ-type stopping rule for the covariance
estimation of multi-dimensional Lévy processes* (`arXiv:2011.12697`, compiled source
`EstimationAdaptiveLep.tex`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using canonical Mathlib, TauCeti, and PaperLib carriers.

## Source & Attribution

- **Title**: *A Lepskiĭ-type stopping rule for the covariance estimation of multi-dimensional Lévy processes*
- **Author(s)**: Katerina Papagiannouli
- **Copyright**: Copyright © 2020 Katerina Papagiannouli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.12697 (`arXiv:2011.12697`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, and
stopping-rule algorithms in Sections 1–6 and Appendix A of `EstimationAdaptiveLep.tex` are
formalized in Lean 4 under `namespace Papers.arxiv_2011_12697` and verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 7 (Numerical experiments)
consists of synthetic simulation plots (`phiLevy*.png`, `estimator*.png`, `OracleStartEst*.png`)
rather than mathematical claims; Figure 1 (`SE.png`) in Section 4 illustrates the U-shaped
stochastic error addressed by the oracle start construction.

Several source formulas and statements contain mathematical or typographical discrepancies; for
each such item, a concrete counterexample disproving the literal statement and a sharp repaired
theorem are proved and documented in [Formalization Notes](#formalization-notes). In particular,
Lemmas 2.5, 2.9, 3.2, 4.1, and 4.7, Proposition 5.1, Corollaries 2.11, 4.2, and 4.5,
Theorem 5.2, and Algorithms 1–2 are paired with refuting counterexamples to their literal forms
and mechanized repaired versions capturing the intended results. The recalled background minimax
statement Eq. (3.5) (`L425-428`, cited from `[papagiannouli2020]`) uses `minimaxRate` (Eq. (3.6))
and `optimalFreq` (Eq. (3.7)) defined in `Defs.lean`, while `covRowInfNorm` and
`InLevyCoJumpClass` formalize the explicit signed row-sum norm formula of Definition 3.1
(`L397`, see [Formalization Notes](#formalization-notes)).

## Canonical Upstream Carriers

- `EuclideanSpace ℝ (Fin 2)` for $\mathbb{R}^2$ and inner products `⟪·, ·⟫`.
- `ProbabilityTheory.LevyTriplet 2`, `ProbabilityTheory.levyKhintchineExponent`,
  `ProbabilityTheory.levyKhintchineSemigroup`, `ProbabilityTheory.IsLevyTripletProcess`,
  `ProbabilityTheory.IsLevyProcess`, and `ProbabilityTheory.HasLevySemigroupLaw`
  (`PaperLib.Probability.LevyProcess.LevyKhintchine`).
- `MeasureTheory.charFun` (`Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic`) and
  `ProbabilityTheory.multivariateGaussian` (`Mathlib.Probability.Distributions.Gaussian.Multivariate`).
- `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_abs_le`
  (`TauCeti.Probability.Moments.Bernstein`) for Bernstein concentration.
- Empirical process concentration and chaining infrastructure from
  `PaperLib.Probability.EmpiricalProcess.{Bousquet, Bracketing, L2Bracketing, Symmetrization, Chaining}`.

## Module Inventory

| Module | Source Coverage | Key Public Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv-2011.12697.lean](Papers/arxiv_2011_12697/) | Top-level export | Re-exports all 11 modules |
| [Defs.lean](Papers/arxiv_2011_12697/Defs.lean) | Sec. 1–5 definitions | `diagVec`, `antiDiagVec`, `diagonalSet`, `antiDiagonalSet`, `logWeight`, `IsQuasiMonotoneCharFun`, `empiricalCharFun2D`, `normalizedEmpiricalCharFun`, `truncatedInvCharFun`, `truncatedCharFun`, `InLevyCoJumpClass`, `spectralCovEst`, `deterministicError`, `stochasticError`, `minimaxRate`, `optimalFreq`, `lepskiStoppingIndex1`, `lepskiStoppingIndex2`, `HasOptimalStoppingAssumption`, `stochasticBoundTrue`, `stochasticBoundEmp`, `monotoneStochasticBound`, `oracleStart`, `empOracleStart`, `repairedBalancingIndex` |
| [Concentration.lean](Papers/arxiv_2011_12697/Concentration.lean) | Sec. 2 & App. A | `exists_literalNormCharFun_uncentered`, `integral_normalizedEmpiricalCharFun_eq_zero`, `lemma_bernstein`, `lemma_talagrand_explicit`, `lemma_talagrand`, `bracketingEntropyIntegral`, `thm_ecf_bound`, `thm_ecf` |
| [UniformCharFun.lean](Papers/arxiv_2011_12697/UniformCharFun.lean) | Sec. 2 (Lemmas 2.4–2.6) | `lemma_countable`, `thm_ecf_bound_antiDiag`, `lemma_uniform_literal_counterexample`, `lemma_uniform_diag`, `lemma_uniform_antiDiag`, `favorableEventDiag`, `favorableEventAntiDiag`, `lemma_set`, `lemma_set_inter` |
| [NeumannLemma.lean](Papers/arxiv_2011_12697/NeumannLemma.lean) | Sec. 2.1 (Lemma 2.7 / Neumann 1997, Lem. 2.1) | `lemma_neumann_2_1`, `norm_neumannTruncInvCharFun_le`, `integrable_neumannTruncInvCharFun` |
| [TruncatedCharFun.lean](Papers/arxiv_2011_12697/TruncatedCharFun.lean) | Sec. 2.1 (Lemma 2.9, Corollary 2.11, Eq. (2.4)) | `inequality_literal_counterexample`, `cor_emptotrue_literal_counterexample`, `lemma_nk_literal_counterexample_strong`, `inequality_upper_on_favorable`, `inequality_on_favorable_large_locus`, `cor_emptotrue_large_locus`, `cor_emptotrue_antiDiag_large_locus`, `lemma_nk_large_locus`, `lemma_nk_all_diag` |
| [TruncatedMoment.lean](Papers/arxiv_2011_12697/TruncatedMoment.lean) | Sec. 2.1 (Lemma 2.10) | `lemma_unk_diag_pow`, `lemma_unk_diag`, `lemma_unk_antiDiag_pow`, `lemma_unk_antiDiag` |
| [LepskiStopping.lean](Papers/arxiv_2011_12697/LepskiStopping.lean) | Sec. 3 (Definition 3.1–Lemma 3.7, Algorithms 1–2, Eqs. (4.9), (5.2)) | `norm_trueCharFun_eq_exp_cov_jump`, `nonvacuity_inLevyCoJumpClass`, `exists_errordecomposition_counterexample`, `repaired_errordecomposition`, `errordecomposition_on_nonzero`, `deterministicError_abs_le_detErrorEnvelope`, `remark_trian`, `lemma_errorthm`, `nonvacuity_lepski_errorthm`, `algo1_literal_infinite_loop_bug`, `algo1Run_eq_lepskiStoppingIndex1`, `algo2_literal_condition_bug`, `algo2Run_eq_lepskiStoppingIndex2` |
| [StochasticError.lean](Papers/arxiv_2011_12697/StochasticError.lean) | Sec. 4 (Lemma 4.1, `L629`) | `stochasticerror_step_counterexample`, `stochasticerror_n_one_counterexample`, `stochasticerror_union_counterexample`, `truncatedCharFun_max_inv_counterexample`, `abs_log_norm_one_add_le_two_mul`, `stochasticError_abs_le_on_favorable`, `stochasticError_abs_le_stochasticBoundTrue_on_favorable`, `lemma_stochasticerror_repaired` |
| [WhbStochasticError.lean](Papers/arxiv_2011_12697/WhbStochasticError.lean) | Sec. 4 (Eq. (4.4), Corollary 4.2) | `stochastictcf_le_on_favorable`, `stochastictcf_repaired`, `whbstocherror_literal_counterexample`, `whbstocherror_levy_literal_counterexample`, `cor_whbstocherror_repaired_of_moment_le`, `cor_whbstocherror_repaired`, `cor_whbstocherror_tcf_repaired` |
| [BalancingPrinciple.lean](Papers/arxiv_2011_12697/BalancingPrinciple.lean) | Sec. 5 (Proposition 5.1, Theorem 5.2, Eqs. (5.6), (5.9), (5.13)) | `exists_truncatedCharFun_not_antitone`, `prop_as2_repaired`, `bound_factor_counterexample`, `monotoneStochasticBound_stochasticBoundEmp_monotoneOn`, `stobalance_literal_counterexample`, `stobalance_repaired`, `literalBalancingIndex_counterexample`, `repairedBalancingIndex_spec`, `result1_const_five_counterexample`, `theorem_result1_repaired`, `theorem_result1_oracle_comparison`, `theorem_result1_probabilistic`, `theorem_result1_probabilistic_oracle`, `theorem_result1_spectralCovEst`, `nonvacuity_balancing_principle`, `nonvacuity_balancing_spectralCovEst` |
| [OracleStart.lean](Papers/arxiv_2011_12697/OracleStart.lean) | Sec. 2 Remarks & Sec. 4 (Lemmas 4.3–4.4, Corollary 4.5, Lemma 4.7) | `remark_quasimonoton_gaussian_diag`, `isQuasiMonotoneCharFun_gaussian_of_cov_offDiag_zero`, `not_isQuasiMonotoneCharFun_gaussian_of_cov_offDiag_ne_zero`, `isQuasiMonotoneCharFun_of_exp_decay`, `isQuasiMonotoneCharFun_of_poly_decay`, `isQuasiMonotoneCharFun_compoundPoisson`, `oracleStart_mem_interval`, `oracleStart_lt_optimalFreq`, `lemma_stomonoton`, `supse_literal_counterexample`, `cor_supse_gaussian`, `whpstochasticerror_literal_counterexample`, `whpstochasticerror_zero_counterexample`, `whpstochasticerror_repaired_of_exists`, `whpstochasticerror_repaired_of_cov_pos`, `lemma_whpstochasticerror_repaired` |

## Verification Status

All modules build cleanly with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and pass Lean 4 module-system, linter, and static checks.
See [Formalization Notes](#formalization-notes) for the complete inventory of source statement discrepancies and
formalized repairs.

## Formalization Notes

This document records mathematical and algorithmic statement discrepancies observed while
formalizing Katerina Papagiannouli, *A Lepskiĭ-type stopping rule for the covariance estimation of
multi-dimensional Lévy processes* (`arXiv:2011.12697`, compiled source `EstimationAdaptiveLep.tex`),
together with mechanized counterexamples and sharp repaired formulations proved in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Section 2: Characteristic Function Concentration

1. **Normalization factor in Eq. (2.1) (`EstimationAdaptiveLep.tex:217`)**:
   The display writes $C_n(\mathbf{u}) := n^{-1/2}(\sum_{j=1}^n e^{i\langle\mathbf{u}, \Delta_j^n\mathbf{X}\rangle} - \mathbb{E}[e^{i\langle\mathbf{u}, \mathbf{X}_{1/n}\rangle}])$, omitting the factor $n$ multiplying the expectation.
   - **Disproof**: `Papers.arxiv_2011_12697.exists_literalNormCharFun_uncentered` proves that `Papers.arxiv_2011_12697.literalNormCharFun` has nonzero expectation $(2 - 1)/\sqrt{2}$ at $\mathbf{u} = 0$ and $n = 2$.
   - **Repair**: `Papers.arxiv_2011_12697.normalizedEmpiricalCharFun` subtracts $n \phi_n(\mathbf{u})$ (`Papers.arxiv_2011_12697.normalizedEmpiricalCharFun_eq_sum_centered`, `Papers.arxiv_2011_12697.integral_normalizedEmpiricalCharFun_eq_zero`), under which `Papers.arxiv_2011_12697.thm_ecf` (Theorem 2.3) holds.

2. **Quasi-monotonicity for correlated Gaussian triplets (Assumption 1, `EstimationAdaptiveLep.tex:234-250`)**:
   Remark (a) notes $|\phi_n(\mathbf{u})| \geq e^{-CU^2/(2n)}$ on the diagonal $\mathcal{A}$, while Assumption 1 requires the same envelope function $g(U)$ on both $\mathcal{A}$ and $\tilde{\mathcal{A}}$. For bivariate Gaussian processes with off-diagonal covariance $C^{12} \neq 0$, the diagonal modulus decays at rate $\frac{1}{2}(C^{11}+2C^{12}+C^{22})U^2/n$ whereas the anti-diagonal modulus decays at rate $\frac{1}{2}(C^{11}-2C^{12}+C^{22})U^2/n$.
   - **Formalized clarification & counterexample**: `Papers.arxiv_2011_12697.remark_quasimonoton_gaussian_diag` proves the diagonal bound unconditionally; `Papers.arxiv_2011_12697.isQuasiMonotoneCharFun_gaussian_of_cov_offDiag_zero` proves `Papers.arxiv_2011_12697.IsQuasiMonotoneCharFun` when $C^{12} = 0$; and `Papers.arxiv_2011_12697.not_isQuasiMonotoneCharFun_gaussian_of_cov_offDiag_ne_zero` (witnessed by `Papers.arxiv_2011_12697.exists_gaussian_not_isQuasiMonotoneCharFun`) proves that `IsQuasiMonotoneCharFun` fails whenever $C^{12} \neq 0$.

3. **Threshold margin $\beta < t$ and $\kappa$ lower bound (Lemma 2.5, `EstimationAdaptiveLep.tex:295-302`; Lemma 2.6, `EstimationAdaptiveLep.tex:305`)**:
   Lemma 2.5 states the $n^{-(t-\beta)^2/c_1}$ tail bound for arbitrary $t > 0$ and $\beta > 0$. When $t \leq \beta$, the exponent $-(t-\beta)^2/c_1$ does not force small tail probability even though the event probability can decay much more slowly. Furthermore, Lemma 2.6 sets $\kappa \geq 4(\sqrt{p c_1} + \beta)$ (with $c_1 = 32$ in our explicit Talagrand constants from Lemma A.2).
   - **Disproof**: For every $c_1 > 0$, `Papers.arxiv_2011_12697.lemma_uniform_literal_counterexample` exhibits the symmetric two-point distribution $\mu_0 = \frac{1}{2}(\delta_{(0,0)} + \delta_{(\pi,0)})$ with $t = 1$ and $\beta = 1 + \sqrt{11 c_1}$ (giving $(t-\beta)^2/c_1 = 11$), for which the deviation event at $U = 1$ has probability bounded below by $\frac{1}{2} n^{-10}$ for every even sample size $n = 2r \geq 2000$ (proved via the symmetric Bernoulli tail lower bound), defeating any $C n^{-(t-\beta)^2/c_1} = C n^{-11}$ bound.
   - **Repair**: `Papers.arxiv_2011_12697.lemma_uniform_diag` and `Papers.arxiv_2011_12697.lemma_uniform_antiDiag` establish the uniform tail bound under $\beta < t$, and `Papers.arxiv_2011_12697.lemma_set` / `Papers.arxiv_2011_12697.lemma_set_inter` prove the favorable-event bounds under $4(\sqrt{32p} + \beta) \leq \kappa$.

### Section 2.1: Truncated Empirical Characteristic Function

4. **Small-locus failure and sharp constants in Lemma 2.9, Corollary 2.11, and Eq. (2.4) (`EstimationAdaptiveLep.tex:347-380`)**:
   On the small-characteristic-function locus $\mathcal{A}_1 = \{\mathbf{u} \in \mathcal{A} : |\phi_n(\mathbf{u})| \leq \frac{3\kappa}{4}\sqrt{\frac{\log n}{n}}(w(U))^{-1}\}$, setting $|\phi_n(\mathbf{u})|$ very small forces $|1/\tilde{\phi}_n(\mathbf{u}) - 1/\phi_n(\mathbf{u})|$ arbitrarily close to $|1/\phi_n(\mathbf{u})|$ (exceeding $\frac{1}{2}|1/\phi_n(\mathbf{u})|$ and violating $\frac{1}{2}|\phi_n(\mathbf{u})|^{-1} \leq |\tilde{\phi}_n(\mathbf{u})|^{-1}$), even on the favorable event $\mathcal{E}$ with $\kappa \geq 4(\sqrt{32p}+\beta)$. (In the proof at lines 1330 and 1356, $|\frac{3\kappa}{4} - \frac{\kappa}{2}|$ gives $\frac{1}{4}$ relative to $\frac{\kappa}{2}$ only when $|\phi_n(\mathbf{u})| \leq \frac{3\kappa}{4}$, which diverges from $\frac{1}{2}|\phi_n(\mathbf{u})|^{-1}$, and line 1356 writes $\geq 2|\phi_n|$ instead of $\geq \frac{2}{3}|\phi_n|$.)
   - **Disproofs**: `Papers.arxiv_2011_12697.inequality_literal_counterexample`, `Papers.arxiv_2011_12697.cor_emptotrue_literal_counterexample`, `Papers.arxiv_2011_12697.lemma_nk_literal_counterexample_strong`, and `Papers.arxiv_2011_12697.lemma_nk_literal_counterexample`.
   - **Repairs**:
     - On the large loci $\mathcal{A}_2, \tilde{\mathcal{A}}_2$ with $\kappa \geq 4(\sqrt{32p} + \beta)$: `Papers.arxiv_2011_12697.inequality_on_favorable_large_locus`, `Papers.arxiv_2011_12697.cor_emptotrue_large_locus`, `Papers.arxiv_2011_12697.cor_emptotrue_antiDiag_large_locus`, and `Papers.arxiv_2011_12697.lemma_nk_large_locus` prove the literal constants $9\kappa^2/16$ and $1/4$.
     - Across the entire diagonal $\mathcal{A}$ (with $\phi_n(\mathbf{u}) \neq 0$): `Papers.arxiv_2011_12697.inequality_upper_on_favorable` proves the upper bound $|\tilde{\phi}_n(\mathbf{u})|^{-1} \leq \frac{3}{2}|\phi_n(\mathbf{u})|^{-1}$; `Papers.arxiv_2011_12697.lemma_nk_all_diag` establishes the sharp global constants $225\kappa^2/64$ and $25/4$; and `Papers.arxiv_2011_12697.lemma_unk_diag_pow`, `Papers.arxiv_2011_12697.lemma_unk_diag`, `Papers.arxiv_2011_12697.lemma_unk_antiDiag_pow`, and `Papers.arxiv_2011_12697.lemma_unk_antiDiag` prove the uniform moment bounds (Lemma 2.10) for all powers $2q \geq 2$.

### Section 3: Error Decomposition and Lepskiĭ Algorithms

5. **Nonvanishing indicator mismatch in Eq. (3.4) / Lemma 3.2 (`EstimationAdaptiveLep.tex:410-424`)**:
   The estimator $\widehat{C}^{12}_n(U_n)$ uses separate indicators $\mathds{1}(\widehat{\phi}_n(\tilde{\mathbf{u}}_n) \neq 0)$ and $\mathds{1}(\widehat{\phi}_n(\mathbf{u}_n) \neq 0)$, whereas Eq. (3.4) uses a joint indicator $\mathds{1}(\widehat{\phi}_n(\tilde{\mathbf{u}}_n) \neq 0, \widehat{\phi}_n(\mathbf{u}_n) \neq 0)$. When one empirical characteristic value vanishes and the other does not (with norm $\neq 1$), Eq. (3.2) can fail.
   - **Disproof**: `Papers.arxiv_2011_12697.exists_errordecomposition_counterexample`.
   - **Repair**: `Papers.arxiv_2011_12697.repairedStochasticError` uses separate indicators, yielding the unconditional decomposition `Papers.arxiv_2011_12697.repaired_errordecomposition`; on the joint nonvanishing locus, `Papers.arxiv_2011_12697.errordecomposition_on_nonzero` verifies the literal decomposition.

6. **Loop update in Algorithm 1 (`EstimationAdaptiveLep.tex:478`) and acceptance condition in Algorithm 2 (`EstimationAdaptiveLep.tex:535-536`)**:
   Algorithm 1 omits incrementing $j := j + 1$ inside the `while` loop, preventing termination when $K \geq 1$. Algorithm 2 checks $\geq$ instead of $\leq$ and accepts $j$ on the first index $k \in \{j+1,\dots,K\}$ rather than requiring all $k \in \{j+1,\dots,K\}$ to satisfy $|\widehat{C}^{12}_{n,j} - \widehat{C}^{12}_{n,k}| \leq 2Aw_n(k)$.
   - **Disproofs**: `Papers.arxiv_2011_12697.algo1_literal_infinite_loop_bug` and `Papers.arxiv_2011_12697.algo2_literal_condition_bug`.
   - **Repairs**: `Papers.arxiv_2011_12697.algo1Run_eq_lepskiStoppingIndex1` and `Papers.arxiv_2011_12697.algo2Run_eq_lepskiStoppingIndex2`.

7. **Row-sum norm definition in Definition 3.1 (`EstimationAdaptiveLep.tex:397` vs `L451`) and recalled bound Eq. (3.5) (`L425-428`)**:
   Definition 3.1 (`L397`) explicitly defines $\|C\|_\infty = \max(|C^{11}+C^{12}|, |C^{21}+C^{22}|)$ (maximum signed row sum), whereas `L451` refers to $\| \cdot \|_\infty$ as the maximum *absolute* row sum. `Papers.arxiv_2011_12697.covRowInfNorm` and `Papers.arxiv_2011_12697.InLevyCoJumpClass` follow the explicit formula in `L397`, which suffices for the deterministic bias bound Eq. (5.2) and for $|C_{\mathrm{sum}}| \leq 2\|C\|_\infty$, whereas symmetric matrices such as $\bigl(\begin{smallmatrix} 100 & -100 \\ -100 & 100 \end{smallmatrix}\bigr)$ have $\|C\|_\infty = 0$ under `L397` while diagonal entries remain large (relevant to the background minimax rate Eq. (3.5) recalled from `[papagiannouli2020]`).

### Section 4: Stochastic Error Analysis and Oracle Start

8. **Intermediate log bound, $n = 1$, and $\mathcal{E} \cup \tilde{\mathcal{E}}$ vs $\mathcal{E} \cap \tilde{\mathcal{E}}$ in Lemma 4.1 and Eq. (4.2) (`EstimationAdaptiveLep.tex:573-604`)**:
   Three issues arise in Lemma 4.1: (i) line 595 implicitly uses $|\log|1+z_1| - \log|1+z_2|| \leq |z_1| + |z_2|$ for $|z_i| \leq 1/2$, which fails when $z_1 = -1/2, z_2 = 0$ ($\log 2 > 1/2$); (ii) at $n = 1$, $\sqrt{n \log n} = 0$ while the integral of $|H_1(U)|$ can be strictly positive; and (iii) the integral is taken over the union $\mathcal{E} \cup \tilde{\mathcal{E}}$ instead of the intersection $\mathcal{E} \cap \tilde{\mathcal{E}}$, leaving the empirical anti-diagonal (or diagonal) characteristic value uncontrolled on one branch.
   - **Disproofs**: `Papers.arxiv_2011_12697.stochasticerror_step_counterexample`, `Papers.arxiv_2011_12697.stochasticerror_n_one_counterexample`, and `Papers.arxiv_2011_12697.stochasticerror_union_counterexample`.
   - **Repairs**: `Papers.arxiv_2011_12697.abs_log_norm_one_add_le_two_mul` proves $|\log\|1+z\|| \leq 2\|z\|$ for $\|z\| \leq 1/2$, and `Papers.arxiv_2011_12697.lemma_stochasticerror_repaired` and `Papers.arxiv_2011_12697.stochastictcf_repaired` prove the expectation bounds on $\mathcal{E} \cap \tilde{\mathcal{E}}$ for $n \geq 2$ on the threshold-large locus.

9. **Omitted denominator and threshold hypothesis in Corollary 4.2 (`EstimationAdaptiveLep.tex:606-614`)**:
   Corollary 4.2 states $\mathbb{P}[|H_n(U)| > C U^{-2}(n \log n)^{1/2}(w(U))^{-1}] \lesssim n^{-p}$ for all $U$, omitting the factor $\max(|\phi_n(\mathbf{u})|^{-1}, |\phi_n(\tilde{\mathbf{u}})|^{-1})$ (or $|\tilde{\phi}_n|^{-1}$) and the threshold condition $\kappa_n n^{-1/2} \leq \min(|\phi_n(\mathbf{u})|, |\phi_n(\tilde{\mathbf{u}})|)$.
   - **Disproofs**: `Papers.arxiv_2011_12697.whbstocherror_literal_counterexample` (fixed bivariate Gaussian law) and `Papers.arxiv_2011_12697.whbstocherror_levy_literal_counterexample` (bivariate Gaussian Lévy model in `InLevyCoJumpClass 4 1`).
   - **Repairs**: `Papers.arxiv_2011_12697.cor_whbstocherror_repaired_of_moment_le`, `Papers.arxiv_2011_12697.cor_whbstocherror_repaired`, and `Papers.arxiv_2011_12697.cor_whbstocherror_tcf_repaired`.

10. **Diagonal-vs-antidiagonal inverse maximum (`EstimationAdaptiveLep.tex:629`)**:
    Line 629 states $|\tilde{\phi}_n(\mathbf{u})|^{-1} \vee |\tilde{\phi}_n(\tilde{\mathbf{u}})|^{-1} = |\tilde{\phi}_n(\mathbf{u})|^{-1}$. Whenever a Lévy triplet has negative off-diagonal covariance $C^{12} < 0$, $|\phi_n(\mathbf{u})| > |\phi_n(\tilde{\mathbf{u}})|$ (so $|\phi_n(\mathbf{u})|^{-1} < |\phi_n(\tilde{\mathbf{u}})|^{-1}$); likewise, on discrete samples within the favorable intersection $\mathcal{E} \cap \tilde{\mathcal{E}}$ and the joint large locus $\mathcal{A}_2 \times \tilde{\mathcal{A}}_2$, $|\tilde{\phi}_n(\tilde{\mathbf{u}})|^{-1}$ can strictly exceed $|\tilde{\phi}_n(\mathbf{u})|^{-1}$.
    - **Disproof**: `Papers.arxiv_2011_12697.truncatedCharFun_max_inv_counterexample` refutes literal `L629` for both `trueCharFun` (when $C^{12} < 0$) and `truncatedCharFun` on a positive-probability subset of $\mathcal{E} \cap \tilde{\mathcal{E}}$ on $\mathcal{A}_2 \times \tilde{\mathcal{A}}_2$.
    - **Formalized scope**: The general symmetric stochastic bounds retain $\max(|\phi_n(\mathbf{u})|^{-1}, |\phi_n(\tilde{\mathbf{u}})|^{-1})$, while `Papers.arxiv_2011_12697.stochasticError_abs_le_stochasticBoundTrue_on_favorable` and `Papers.arxiv_2011_12697.theorem_result1_spectralCovEst` state explicitly the diagonal dominance hypothesis `‖φ (diagVec U)‖ ≤ ‖φ (antiDiagVec U)‖`.

11. **Proof algebra typos in Lemma 4.4 (`EstimationAdaptiveLep.tex:688-728`)**:
    While the statement of Lemma 4.4 holds asymptotically (`Papers.arxiv_2011_12697.lemma_stomonoton`), lines 704, 709, and 713 of the proof contain typographical slips: line 704 writes $(U_n / U_{\mathrm{start}})^2 \leq 1$ and $w(U_n)/w(U_{\mathrm{start}}) > 1$ (opposite to $U_{\mathrm{start}} < U_n$ and decreasing $w$), line 709 writes a spurious factor $C_{\mathrm{sum}}$ multiplying $h(U_{\mathrm{start}}) - h(U_n)$, and line 713 writes $C_{\mathrm{sum}} K$ in place of $C_{\mathrm{sum}} + K$.
    - **Formalized proof**: `Papers.arxiv_2011_12697.lemma_stomonoton` proves the statement directly without those intermediate slips.

12. **Monotone-hull equality in Corollary 4.5 / Eq. (4.16) (`EstimationAdaptiveLep.tex:731-743`)**:
    Corollary 4.5 asserts $s_n(U_n) = s_n^*(U_n) := \sup_{U_{\mathrm{start}}^{\mathrm{oracle}} \leq v \leq U_n} s_n(v)$ for general Lévy processes in $\mathcal{L}_M^r$ (Definition 3.1). While an infinitely divisible Lévy characteristic function $\phi_n(v, v)$ never vanishes (`trueCharFun_ne_zero`) and $s_n(v)$ never blows up, a compound Poisson component in `InLevyCoJumpClass` with a jump at $(2\pi / U_n, 0)$ causes $|\phi_n(v, v)|$ to dip sharply (while remaining strictly positive) at the intermediate frequency $v = U_n / 2 \in (U_{\mathrm{start}}^{\mathrm{oracle}}, U_n)$, making $s_n(U_n / 2) > s_n(U_n)$.
    - **Disproof**: `Papers.arxiv_2011_12697.supse_literal_counterexample`.
    - **Repair / verified Gaussian scope**: `Papers.arxiv_2011_12697.cor_supse_gaussian` proves the exact equality $s_n(U_n) = s_n^*(U_n)$ for bivariate Gaussian Lévy processes with $C_{\mathrm{sum}} > 0$.

13. **Data-driven oracle start tail bound in Lemma 4.7 (`EstimationAdaptiveLep.tex:752-770`)**:
    Lemma 4.7 derives $\mathbb{P}[|\widehat{\phi}_n(\widehat{U}_{\mathrm{start}}^{\mathrm{oracle}})| \leq c] \geq 1 - \exp(-2(c+1)^2 n)$ by applying Hoeffding's inequality to $|e^{i\langle\mathbf{u}, Y_j\rangle}| = 1$ around its mean $1$. For a zero Lévy triplet ($\tau = 0$), $|\widehat{\phi}_n(U)| = 1 > c$ everywhere for $c \in (0, 1)$, so the event has probability $0$; even for a nonzero compound Poisson triplet with $\mathbb{P}[\Delta_j^n\mathbf{X} = 0] > 0$, the event fails with non-vanishing positive probability $\mathbb{P}[\forall j, \Delta_j^n\mathbf{X} = 0]$ independent of $\exp(-2(c+1)^2 n)$.
    - **Disproofs**: `Papers.arxiv_2011_12697.whpstochasticerror_zero_counterexample` and `Papers.arxiv_2011_12697.whpstochasticerror_literal_counterexample`.
    - **Repairs**: `Papers.arxiv_2011_12697.whpstochasticerror_repaired_of_exists` (whenever some $U_0 > 0$ satisfies $|\phi_n(U_0, U_0)| \leq c/2$) and `Papers.arxiv_2011_12697.whpstochasticerror_repaired_of_cov_pos` / `Papers.arxiv_2011_12697.lemma_whpstochasticerror_repaired` (for any Lévy triplet with $C_{\mathrm{sum}} > 0$), establishing an explicit exponential tail bound via Bernstein's inequality (`Papers.arxiv_2011_12697.lemma_bernstein`, Lemma A.1).

### Section 5: Balancing Principle

14. **Factored constant threshold $C \geq 1/2$ in Eq. (5.6) / Eq. (5.11) (`EstimationAdaptiveLep.tex:809, 838`)**:
    Lines 809 and 838 rewrite $|\widehat{C}^{12}_n(U) - C^{12}| \leq \tilde{s}_n(U) + d(U)$ as $|\widehat{C}^{12}_n(U) - C^{12}| \leq 2C(\frac{\gamma(n)}{\theta(U)}\frac{(w(U))^{-1}}{|\tilde{\phi}_n(U)|} + d(U))$ for arbitrary $C > 0$, multiplying the bias term $d(U)$ by $2C$. When $0 < C < 1/2$, $2C < 1$ shrinks $d(U)$ and the factored bound can fail.
    - **Disproof**: `Papers.arxiv_2011_12697.bound_factor_counterexample`.
    - **Repair**: `Papers.arxiv_2011_12697.prop_as2_repaired` establishes the unfactored bound for all $C \geq 0$ and the factored $2C(\dots + d(U))$ form under $1/2 \leq C$ and $0 \leq d(U)$.

15. **Antitonicity of $|\tilde{\phi}_n(U)|$ in Proposition 5.1 item 4 (`EstimationAdaptiveLep.tex:849`)**:
    Item 4 of Proposition 5.1 asserts that $|\tilde{\phi}_n(U)|$ is non-increasing on $\mathcal{U} = [U_{\mathrm{start}}^{\mathrm{oracle}}, U_{\mathrm{end}}]$. For discrete samples, $|\widehat{\phi}_n(U)|$ and hence $|\tilde{\phi}_n(U)|$ can oscillate and increase between larger frequencies.
    - **Disproof**: `Papers.arxiv_2011_12697.exists_truncatedCharFun_not_antitone` exhibits a concrete sample above both `oracleStart` and `empOracleStart` where $|\tilde{\phi}_n(U_1)| < |\tilde{\phi}_n(U_2)|$ for $U_1 < U_2$.
    - **Repair**: `Papers.arxiv_2011_12697.prop_as2_repaired` establishes the estimation error bound, and monotonicity is restored using the running supremum `Papers.arxiv_2011_12697.monotoneStochasticBound` (`Papers.arxiv_2011_12697.monotoneStochasticBound_stochasticBoundEmp_monotoneOn`).

16. **Omitted deterministic term in Eq. (5.13) (`EstimationAdaptiveLep.tex:870`)**:
    Line 870 writes $6 \min_U \{s_n(U) + d(U)\} \leq 6 s_n(U_{\mathrm{bal}})$, omitting $+ d(U_{\mathrm{bal}})$.
    - **Disproof**: `Papers.arxiv_2011_12697.stobalance_literal_counterexample`.
    - **Repair**: `Papers.arxiv_2011_12697.stobalance_repaired` proves the repaired chain including $+ d(U_{\mathrm{bal}})$ and the consequent bound $\leq 24 s_n(U_{\mathrm{bal}})$.

17. **Orientation and weight exponent in Eq. (5.9) (`EstimationAdaptiveLep.tex:821-823`)**:
    Eq. (5.9) defines $U_{\widehat{j}} = \max\{U_i : \forall U_j \leq U_i, |\widehat{C}^{12}_{n,j} - \widehat{C}^{12}_{n,i}| \leq \frac{8C\gamma(n)}{\theta(U_j)} \frac{w(U_j)}{|\tilde{\phi}_n(U_j)|}\}$. This places $w(U_j)$ in the numerator instead of $(w(U_j))^{-1}$, tests $U_j \leq U_i$ rather than larger indices $U_j \geq U_i$ where the stochastic error dominates, omits the monotone hull $\tilde{s}_n^*$, and takes $\max$ rather than $\min$, allowing $U_{\widehat{j}}$ to pick a small-frequency biased index or an uncontrolled large-frequency index.
    - **Disproof**: `Papers.arxiv_2011_12697.literalBalancingIndex_counterexample`.
    - **Repair**: `Papers.arxiv_2011_12697.repairedBalancingIndex` selects the smallest grid index $i \leq K$ satisfying $|\widehat{C}^{12}_{n,j} - \widehat{C}^{12}_{n,i}| \leq 4 \tilde{s}_n^*(U_j)$ for all $j \in \{i,\dots,K\}$ (`Papers.arxiv_2011_12697.repairedBalancingIndex_spec`).

18. **Constant factor $5$ vs $6$ and polynomial tail probability in Theorem 5.2 (`EstimationAdaptiveLep.tex:874-895`)**:
    Theorem 5.2 states $|\widehat{C}^{12}_{n,\widehat{j}} - C^{12}| \leq 5\tilde{s}_n(U_{\mathrm{bal}})$ with probability $\geq 1 - a(n) = 1 - \exp(-2(c+1)^2 n)$. This relies on an arithmetic slip in Eq. (5.14) (`L890-891`), combining $4\tilde{s}_n(U_{\mathrm{bal}})$ from Eq. (5.10) with $2\tilde{s}_n(U_{\mathrm{bal}})$ from the balancing step ($4 + 2 = 6$, not $5$), and inherits the exponential probability $1 - a(n)$ from the refuted Lemma 4.7.
    - **Disproof**: `Papers.arxiv_2011_12697.result1_const_five_counterexample` constructs a concrete $K = 1$ grid attaining $|\widehat{C}^{12}_{n,\widehat{j}} - C^{12}| = 6\tilde{s}_n(U_{\mathrm{bal}}) > 5\tilde{s}_n(U_{\mathrm{bal}})$.
    - **Repair**: `Papers.arxiv_2011_12697.theorem_result1_repaired`, `Papers.arxiv_2011_12697.theorem_result1_oracle_comparison`, `Papers.arxiv_2011_12697.theorem_result1_probabilistic`, and `Papers.arxiv_2011_12697.theorem_result1_probabilistic_oracle` prove the sharp constant $6$ deterministic and high-probability adaptive oracle inequalities. The end-to-end spectral-estimator theorem `Papers.arxiv_2011_12697.theorem_result1_spectralCovEst` replaces Theorem 5.2's literal exponential probability $1 - a(n) = 1 - \exp(-2(c+1)^2 n)$ with the polynomial tail bound $1 - C_{\mathrm{tail}} n^{-p}$ from Lemma 2.6, together with the `largeLocusDiag` grid/interval hypotheses, the uniform second-moment bound `M₂`, and the diagonal-dominance condition `‖φ (diagVec (U i))‖ ≤ ‖φ (antiDiagVec (U i))‖`, inhabited by `Papers.arxiv_2011_12697.nonvacuity_balancing_principle` and the Gaussian Lévy witness `Papers.arxiv_2011_12697.nonvacuity_balancing_spectralCovEst`.
