# Eigenvector Decomposition and Numerical Oscillations in Parabolic PDEs (`arXiv:2012.14640v1`)

Formalization in Lean 4 (`v4.36.0`, `module` system, standard Lean axioms) of Corban Harwood and Ethan Jensen, *Eigenvector decomposition to determine the existence, shape, and location of numerical oscillations in Parabolic PDEs* (`FinalDraft.tex`, `arXiv:2012.14640v1`, December 2020).

## Formalization Notes

Reference source: `FinalDraft.tex` (`arXiv:2012.14640v1`, Corban
Harwood and Ethan Jensen, *Eigenvector decomposition to determine the existence, shape, and location
of numerical oscillations in Parabolic PDEs*, December 2020).

### 1. Appendix Corollary 6.1, Case (1) (`u_t = u_{xx} - \rho u^2`)

- **Source location**: `FinalDraft.tex`, Section 4.3, Table 2 (line 382), and Appendix Corollary
  6.1, Case (1) (lines 304–315).
- **Note**: The corollary states that positive definiteness (nonnegative
  eigenvalues) of the nonlinear step matrix $M - \rho\,\mathrm{diag}(\vec{u}_n)$ for
  $\vec{u}_n \ge 0$ is guaranteed by positive definiteness of the linearization $M$ about $u_0 = 0$.
  In the proof (lines 313–314), the paper computes $M - (M - \rho\,\mathrm{diag}(\vec{u}_n)) =
  \rho\,\mathrm{diag}(\vec{u}_n)$—which has the opposite sign from the difference
  $(M - \rho\,\mathrm{diag}(\vec{u}_n)) - M = -\rho\,\mathrm{diag}(\vec{u}_n)$ required by
  Theorem 6—so subtracting a positive diagonal term from a positive definite matrix
  $M$ can produce negative eigenvalues.
- **Counterexample (`Papers.arxiv_2012_14640.erratum_case1_counterexample`)**: Take $k = 2$, the genuine
  Forward Euler diffusion matrix $M = I + \frac{1}{5} T_0$ (which is strictly positive definite and
  satisfies the Forward Euler nonnegative eigenvalue bound $r = 1/5 \le 1/4$), $\rho = 1 > 0$, and
  $\vec{u}_n = (1, 1)$ ($0 < u_i \le 1$). Tested against $v = (1, -1)$, $v^T (M -
  \rho\,\mathrm{diag}(\vec{u}_n)) v < 0$, so $M - \rho\,\mathrm{diag}(\vec{u}_n)$ is not
  positive definite.
- **Formalization**:
  - `Papers.arxiv_2012_14640.repaired_case1_upperBound` (and `Papers.arxiv_2012_14640.repaired_case1_forwardEuler`
    / `repaired_case1_forwardEuler_of_le`): assuming a uniform upper bound $u_i \le \hat{u}$ and
    $(M - \rho \hat{u} I) \succ 0$ (e.g., $r \le \frac{1}{4} - \frac{1}{4}\rho \Delta t \hat{u}$
    for Forward Euler) yields $(M - \rho\,\mathrm{diag}(\vec{u}_n)) - (M - \rho \hat{u} I) =
    \rho(\hat{u} I - \mathrm{diag}(\vec{u}_n)) \succeq 0$, hence $(M - \rho\,\mathrm{diag}(\vec{u}_n))
    \succ 0$.
  - `Papers.arxiv_2012_14640.repaired_case1_implicit`: treating the reaction term implicitly gives
    $(I - (r T_0 - \rho\,\mathrm{diag}(\vec{u}_n)))^{-1} \succ 0$ unconditionally for $r \ge 0$,
    $\rho \ge 0$, and $\vec{u}_n \ge 0$.

### 2. Table 2 and Appendix Corollary 6.1, Case (2) (`u_t = u_{xx} - \rho u(1 - u)`)

- **Source location**: `FinalDraft.tex`, Table 2 (line 385) and Appendix Corollary 6.1,
  Case (2) (lines 317–324).
- **Statement and proof discrepancy**:
  1. For $f_-(u) = -\rho u(1 - u)$ with $\rho > 0$, $f_-'(1) = +\rho$
     (`Papers.arxiv_2012_14640.deriv_fisherNegReaction_one`) while $f_-'(0) = -\rho$
     (`Papers.arxiv_2012_14640.deriv_fisherNegReaction_zero`), so $u_0 = 1$ is unstable for $u_t = \delta
     u_{xx} - \rho u(1 - u)$; Table 2's linearization $u_t = \delta u_{xx} - \rho u$ at $u_0 = 1$
     corresponds to the standard Fisher–KPP reaction $f_+(u) = +\rho u(1 - u)$
     (`Papers.arxiv_2012_14640.deriv_fisherPosReaction_one`).
  2. In the proof (line 322), $(M - \rho I) - (M - \rho(I - \mathrm{diag}(\vec{u}_n)))$ equals
     $-\rho\,\mathrm{diag}(\vec{u}_n)$ rather than $+\mathrm{diag}(\vec{u}_n)$.
- **Formalization**:
  - `Papers.arxiv_2012_14640.repaired_case2_written`: reversing the subtraction direction to $(M - \rho(I -
    \mathrm{diag}(\vec{u}_n))) - (M - \rho I) = \rho\,\mathrm{diag}(\vec{u}_n) \succeq 0$ shows
    that the written matrix conclusion $(M - \rho(I - \mathrm{diag}(\vec{u}_n))) \succ 0$ holds
    from $(M - \rho I) \succ 0$ whenever $\rho \ge 0$ and $\vec{u}_n \ge 0$.
  - `Papers.arxiv_2012_14640.repaired_case2_fisherKPP`: for the standard Fisher–KPP discretization $M +
    \rho(I - \mathrm{diag}(\vec{u}_n))$, $(M + \rho I) \succ 0$ is not needed; $(M - \rho I) \succ
    0$ implies $(M + \rho(I - \mathrm{diag}(\vec{u}_n))) \succ 0$ for all $\rho \ge 0$ and $u_i
    \le 2$ (in particular $0 \le u_i \le 1$).

### 3. Table 2 and Appendix Corollary 6.1, Case (3) (`u_t = u_{xx} - \rho u(1 - u)(a - u)`)

- **Source location**: `FinalDraft.tex`, Table 2 (lines 388–392) and Appendix Corollary 6.1,
  Case (3) (lines 326–337).
- **Statement and proof discrepancies**:
  1. For $f(u) = -\rho u(1 - u)(a - u)$, the exact derivatives at $u_0 = 0$ and $u_0 = 1$ are
     $-\rho a$ (`Papers.arxiv_2012_14640.deriv_fitzHughNagumoReaction_zero`) and $-\rho(1 - a)$
     (`Papers.arxiv_2012_14640.deriv_fitzHughNagumoReaction_one`), respectively, rather than $+\rho a$ and
     $+\rho(1 - a)$ as written in Table 2 (lines 388, 391) and proof lines 330, 332
     (`deriv_fitzHughNagumoReaction_zero_ne`, `deriv_fitzHughNagumoReaction_one_ne`).
  2. Lines 328, 333, and 335 omit parentheses around $(I - \mathrm{diag}(\vec{u}_n))$ in
     $(I - \mathrm{diag}(\vec{u}_n))(aI - \mathrm{diag}(\vec{u}_n))$.
  3. Even with parentheses restored, lines 333–336 subtract the nonlinear matrix from the
     linearization rather than the reverse, and line 334 asserts $\rho(2a - (1 + a)x + x^2) \ge 0$
     for $0 \le a \le 1$ and $0 < x < 1$, which fails for e.g. $a = 1/10$ or $a = 0$ at $x = 1/2$
     (`Papers.arxiv_2012_14640.erratum_case3_ineq_counterexample`).
- **Counterexamples**:
  - `Papers.arxiv_2012_14640.erratum_case3_written_lin_counterexample`: with $k = 2$, Forward Euler $M =
    I + \frac{1}{5} T_0$, $\rho = 2$, $a = 3/4$, and $\vec{u}_n = (1/10, 1/10)$, all of $M$, $M +
    \rho a I$, and $M + \rho(1 - a) I$ are strictly positive definite, yet both the parenthesized
    nonlinear matrix $M - \rho(I - \mathrm{diag}(\vec{u}_n))(aI - \mathrm{diag}(\vec{u}_n))$ and
    the unparenthesized matrix $M - \rho(I - \mathrm{diag}(\vec{u}_n)(aI - \mathrm{diag}(\vec{u}_n)))$
    have negative Rayleigh quotient at $v = (1, -1)$ and fail positive definiteness.
  - `Papers.arxiv_2012_14640.erratum_case3_true_u1_lin_counterexample`: with $k = 2$, $M = I +
    \frac{1}{10} T_0$, $\rho = 2$, $a = 3/4 > 1/2$, and $\vec{u}_n = (1/10, 1/10)$, even the
    corrected $u_0 = 1$ linearization $M - \rho(1 - a)I$ is positive definite, yet $M - \rho(I -
    \mathrm{diag}(\vec{u}_n))(aI - \mathrm{diag}(\vec{u}_n))$ still fails positive definiteness.
- **Formalization**:
  - `Papers.arxiv_2012_14640.repaired_case3_about_zero`: around $u_0 = 0$, $(M - \rho a I) \succ 0$
    implies $(M - \rho(I - \mathrm{diag}(\vec{u}_n))(aI - \mathrm{diag}(\vec{u}_n))) \succ 0$ for
    all $\rho \ge 0$ and $0 \le u_i \le 1 + a$.
  - `Papers.arxiv_2012_14640.repaired_case3_about_one`: around $u_0 = 1$, $(M - \rho(1 - a) I) \succ 0$
    implies $(M - \rho(I - \mathrm{diag}(\vec{u}_n))(aI - \mathrm{diag}(\vec{u}_n))) \succ 0$ for
    all $\rho \ge 0$ and $0 \le u_i \le 1$ under the sharp threshold $a \le 1/2$ (proven tight by
    `erratum_case3_true_u1_lin_counterexample`).

## Source & Attribution

- **Title**: Eigenvector decomposition to determine the existence, shape, and location of numerical oscillations in Parabolic PDEs
- **Authors**: Ethan Jensen, R. Corban Harwood (preprint author line: Corban Harwood and Ethan Jensen)
- **Copyright**: Copyright © 2020 the author(s), retained under the Creative Commons Attribution 4.0 International license
- **Source**: [arXiv:2012.14640v1](https://arxiv.org/abs/2012.14640v1) (`arXiv:math.NA`, submitted 2020-12-29; staged TeX source `FinalDraft.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Per Section 5 of CC BY 4.0, the source work and this formalization are provided as-is and without warranties of any kind.
- **Modifications / Adaptation Notice**: All Lean 4 modules (`Papers/arxiv_2012_14640.lean` and `Papers/arxiv_2012_14640/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint. Mathematical definitions, theorems, and proofs were translated and formalized in Lean 4, with repaired statements and counterexamples added for discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formal mathematical definitions, lemmas, theorems, corollaries, spectral bounds, and analytical table entries in `FinalDraft.tex` (Sections 2.1–2.3, Section 3, Sections 4.1–4.3, Appendix, Table 1, and Table 2) are formalized, together with concrete `k = 2` and `k = 3` numerical-scheme witnesses. Qualitative discussion and figure descriptions in Sections 4.2, 4.4, 4.5, and 5 (numerical plots in Figures 1–5) are outside formal theorem scope; Section 4.2's phenomenon is backed by rigorous `k = 3` Forward Euler theorems (`forwardEuler_three_half_demonstration_witness`, `forwardEuler_three_decay_dominance_witness`).
- **Formalization Notes**:
  - In Table 1 (lines 352, 355), the source prints 5-decimal values for RK3 (`0.39902`, `0.62819`) and RK5 (`0.54515`, `0.80426`). The formalization defines the exact critical roots `rk3NonnegCrit`, `rk3BalCrit`, `rk5NonnegCrit`, `rk5BalCrit` and proves strict 5-decimal rational enclosures (`39901/100000 < rk3NonnegCrit < 39902/100000`, `62818/100000 < rk3BalCrit < 62819/100000`, `54515/100000 < rk5NonnegCrit < 54516/100000`, `80426/100000 < rk5BalCrit < 80427/100000`).
  - Appendix Theorem 4 requires invertibility of the denominator matrix $q(B)$ (tacit well-definedness of $q^{-1}(B)$); invertibility of $B$ itself is not needed.
  - See `## Formalization Notes` for verified statement and proof discrepancies in Appendix Corollary 6.1 and Table 2.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2012_14640.lean](Papers/arxiv_2012_14640/) | Root umbrella re-exporting all five paper modules |
| [Toeplitz.lean](Papers/arxiv_2012_14640/Toeplitz.lean) | Central difference $O(\Delta x^2)$ consistency, $T_0$, eigenvalues $\lambda_j$, sine matrix $S$, Lemmas 1 and 2 |
| [RationalSchemes.lean](Papers/arxiv_2012_14640/RationalSchemes.lean) | Appendix Theorem 4, semi-discrete ODE exponential, affine stepping, Taylor–RK polynomials, implicit denominator invertibility |
| [Oscillations.lean](Papers/arxiv_2012_14640/Oscillations.lean) | Discrete finite sine transform, spectral expansion, Theorem 3 (Fundamental Theorem of Numerical Oscillations), even-RK/BE positivity, odd-RK/CN antitone oscillation shape |
| [BalancedCondition.lean](Papers/arxiv_2012_14640/BalancedCondition.lean) | Balanced eigenvalue condition, envelope dominance and decay, all 12 Table 1 thresholds (FE, RK3, RK5, CN), Section 4.2 `k = 3` witnesses |
| [NonlinearStability.lean](Papers/arxiv_2012_14640/NonlinearStability.lean) | Lemma 5, Theorem 6, Table 2 derivatives, Corollary 6.1 counterexamples & adjusted formulations |

## Source Correspondence

| Source location (`FinalDraft.tex`) | Mathematical result | Lean declaration(s) |
|:--- |:--- |:--- |
| Sec. 2.1–2.2 (lines 36–39) | Second central difference & $O(\Delta x^2)$ Taylor error | `Papers.arxiv_2012_14640.secondCentralDiff`, `secondCentralDiff_sub_iteratedDeriv_two_isBigO`, `secondCentralDiff_grid_eq_laplacianToeplitz` |
| Sec. 2.2 (lines 40–54) | Toeplitz matrix $T_0$, eigenvalues $\lambda_j$, eigenvectors $S$ | `Papers.arxiv_2012_14640.laplacianToeplitz`, `laplacianToeplitzEig`, `sineEigMatrix`, `mulVec_laplacianToeplitz_discreteSineMode` |
| Sec. 2.2, Lemma 1 (lines 55–67) | $S^T S = \frac{k+1}{2} I$ and $S^{-1} = \frac{2}{k+1} S$ | `Papers.arxiv_2012_14640.sineEigMatrix_transpose_mul_self`, `isSymm_sineEigMatrix`, `sineEigMatrix_inv` |
| Sec. 2.2, Lemma 2 (lines 70–78) | Column-reversal symmetry $S_{n,j} = (-1)^{n+1} S_{n, k+1-j}$ | `Papers.arxiv_2012_14640.discreteSineMode_rev`, `sineEigMatrix_rev`, `sineEigMatrix_rev_pow` |
| Sec. 2.3 (lines 80–97) | Semi-discrete ODE $e^{tA} u_0$, FE/RK/BE/CN schemes | `Papers.arxiv_2012_14640.hasDerivAt_exp_smul_mulVec`, `exp_smul_step_mulVec`, `taylorPoly`, `backwardEulerDenom`, `crankNicolsonNum`, `crankNicolsonDenom` |
| Sec. 3, Eq. (1) (lines 106–125) | Affine steady state $(I - M)^{-1} B$ & sine expansion | `Papers.arxiv_2012_14640.affineStepSeq_eq_pow_sub_steady_of_isUnit`, `isUnit_one_sub_of_tendsto_pow_zero`, `eq_sum_smul_dstCoeff`, `affineStepSeq_rational_spectral_expansion` |
| Sec. 3, Theorem 3 (lines 100–129) | Fundamental Theorem of Numerical Oscillations | `Papers.arxiv_2012_14640.IsModalOscillationFree`, `fundamental_theorem_numerical_oscillations`, `fundamental_theorem_numerical_oscillations_of_tendsto_pow_zero`, `modal_oscillation_alternates_of_neg` |
| Sec. 3.1 (lines 132–136) | Even-order RK & Backward Euler positive spectrum | `Papers.arxiv_2012_14640.taylorPoly_even_pos`, `backwardEulerEval_pos`, `isModalOscillationFree_even_taylorRK`, `isModalOscillationFree_backwardEuler` |
| Sec. 3.2 (lines 137–141) | Increasing symbols & high-frequency oscillation suffix | `Papers.arxiv_2012_14640.taylorPoly_odd_strictMono`, `crankNicolsonEval_strictMonoOn`, `strictAnti_odd_taylorRK_eig`, `strictAnti_crankNicolson_eig`, `odd_taylorRK_eig_neg_suffix`, `crankNicolson_eig_neg_suffix` |
| Sec. 4.1 (lines 143–158) | Balanced eigenvalue condition & envelope decay dominance | `Papers.arxiv_2012_14640.IsBalancedEigSpectrum`, `IsBalancedAmplitude`, `IsBalancedEigenvalueCond`, `balanced_mode_pair_identity`, `balanced_term_abs_le`, `balanced_relative_amplitude_tendsto_zero` |
| Sec. 4.1 & Table 1 (lines 162–171, 344–360) | Heat eq. thresholds (FE, RK3, RK5, CN) & RK stability | `Papers.arxiv_2012_14640.forwardEuler_nonneg_iff`, `forwardEuler_balanced_iff`, `crankNicolson_nonneg_iff`, `crankNicolson_balanced_iff`, `rk3NonnegCrit`, `rk3_nonneg_iff`, `rk3BalCrit`, `rk3_balanced_iff`, `rk3_stable_iff_balanced`, `rk5NonnegCrit`, `rk5_nonneg_iff`, `rk5BalCrit`, `rk5_balanced_iff`, `rk5_stable_iff_balanced` |
| Sec. 4.1 & Table 1 (lines 173–176, 361–371) | Linear reaction-diffusion thresholds (FE, CN) | `Papers.arxiv_2012_14640.forwardEuler_reactionDiffusion_nonneg_iff`, `forwardEuler_reactionDiffusion_balanced_iff`, `crankNicolson_reactionDiffusion_nonneg_iff`, `crankNicolson_reactionDiffusion_balanced_iff` |
| Sec. 4.2 (lines 187–197) | Smooth vs. noisy IC demonstration (`k = 3`, FE) | `Papers.arxiv_2012_14640.forwardEuler_three_half_demonstration_witness`, `forwardEuler_three_decay_dominance_witness` |
| Appendix Theorem 4 (lines 240–280) | Eigenpairs of rational matrix functions $p(B) q^{-1}(B)$ | `Papers.arxiv_2012_14640.rationalStepMatrix`, `mulVec_rationalStepMatrix_of_mulVec_eq_smul`, `hasEigenvector_rationalStepMatrix` |
| Appendix Lemma 5 (lines 282–292) | $A \succ 0$ and $(B - A) \succ 0 \implies B \succ 0$ | `Papers.arxiv_2012_14640.posDef_of_sub_posDef`, `posDef_of_sub_posSemidef` |
| Appendix Theorem 6 (lines 294–302) | Nonlinear comparison $M - N(\hat{u}) \succ 0 \implies M - N(u_n) \succ 0$ | `Papers.arxiv_2012_14640.nonlinear_stepMatrix_posDef`, `nonlinear_stepMatrix_posDef_of_posSemidef` |
| Sec. 4.3, Table 2 & Appendix Corollary 6.1 (lines 198–209, 304–337, 375–396) | Nonlinear reaction derivatives, counterexamples, & repaired comparison bounds | `Papers.arxiv_2012_14640.quadReaction`, `fisherNegReaction`, `fisherPosReaction`, `fitzHughNagumoReaction`, `erratum_case1_counterexample`, `erratum_case3_ineq_counterexample`, `erratum_case3_written_lin_counterexample`, `erratum_case3_true_u1_lin_counterexample`, `repaired_case1_upperBound`, `repaired_case1_implicit`, `repaired_case2_written`, `repaired_case2_fisherKPP`, `repaired_case3_about_zero`, `repaired_case3_about_one` |
