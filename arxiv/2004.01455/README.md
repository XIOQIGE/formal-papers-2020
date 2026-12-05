# Subspace Minimization Conjugate Gradient Methods Based on $p$-Regularization Models

Formalization in Lean 4 of *New subspace minimization conjugate gradient methods based on regularization model for unconstrained optimization* (`arXiv:2004.01455v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `template.tex` of `arXiv:2004.01455v1`.

### 1. Theorem 2.2 (, eqs. (2.10)–(2.12)): Indefinite Curvature

- **Source statement (`arXiv:2004.01455v1`, Section 2.1)**: Theorem 2.2 is stated for an arbitrary symmetric matrix $H \in \mathbb{R}^{n \times n}$ and symmetric positive definite matrix $A \in \mathbb{R}^{n \times n}$, asserting that $x^*$ is a global minimizer of (2.3) if and only if $(H + \sigma (z^*)^{p-2} A)x^* = -c$ and $H + \sigma (z^*)^{p-2} A \succeq 0$, where $z^*$ is "the unique non-negative root" of the secular equation (2.12), and claiming in the preceding paragraph that $\beta = 0$ implies $x^* = 0$ is the unique global minimizer.
- **Note**: When $H$ is indefinite, both claims can fail:
  1. *Hard case ($\beta = 0$, $c = 0$)*: For $n = 1$, $H = [-1]$, $A = [1]$, $c = 0$, $\sigma = 1$, $p = 3$ (all standing assumptions $H^\top = H$, $A \succ 0$, $\sigma > 0$, $p > 2$ hold), $z^* = 0$ is the unique nonnegative root of the secular equation, yet $H + \sigma (z^*)^{p-2} A = [-1]$ is not positive semidefinite, $x = 0$ is not a global minimizer, and $x = [1]$ (with $\|x\|_A = 1 \ne 0$) is a global minimizer.
  2. *Non-uniqueness of secular roots ($\beta \ne 0$)*: For $n = 1$, $H = [-3]$, $A = [1]$, $c = [1]$, $\sigma = 1$, $p = 3$, the secular equation admits three distinct positive roots $z_2 = (3 - \sqrt{5})/2 < z_3 = (3 + \sqrt{5})/2 < z_1 = (3 + \sqrt{13})/2$, and the sub-critical root $z_2$ fails second-order positive semidefiniteness.
- **Formalization & counterexamples (`Papers/arxiv_2004_01455/Subproblem2D.lean`)**:
  - Counterexamples: `theorem2_2_hard_case_disproof` and `theorem2_2_multiple_roots_disproof`.
  - Repaired general symmetric statement: `scaledPRegMinimizer_iff_symmetric`, which replaces $z^*$ in (2.10)–(2.11) by $\|x^*\|_A$.
  - Secular characterization: `scaledPRegMinimizer_iff_posDef_secular` and `existsUnique_nonneg_secular_root_of_posDef`, which hold whenever $H \succ 0$ and $A \succ 0$ (the regime used throughout Sections 2.2 and 3).

### 2. Equation (3.23) and Lemma 4.1 (, , eq. (4.3)): Boundary $\xi_3 = 1$

- **Source statement (`arXiv:2004.01455v1`, Sections 3.1 & 4)**: Equation (3.23) allows $0 \le \xi_3 \le 1$, and Lemma 4.1 proves $g_k^T d_k \le -c_1 \|g_k\|^2$ with $c_1 = \min\{\frac{1}{2}, 1 - \xi_3, \frac{2}{3\xi_2}, \frac{1}{3\xi_2}, \frac{2}{5\xi_2}\}$, which is then used in Section 5 as a strict descent condition ($c_1 > 0$).
- **Note**: When $\xi_3 = 1$, one has $1 - \xi_3 = 0$, so $c_1 = 0$ and Case 3 (Hestenes–Stiefel fallback) permits $g_k^T d_k = 0$ with $g_k \ne 0$.
- **Formalization & counterexample (`Papers/arxiv_2004_01455/Direction.lean`)**:
  - Counterexample: `case3_xi3_one_non_descent_witness` exhibits $g_k = (1, 1)$, $s_{k-1} = (1, 0)$, $y_{k-1} = (1, 1)$ with $\xi_3 = 1$, where Case 3 produces $d_k = (1, -1)$ satisfying $g_k^T d_k = 0$ and $c_1 = 0$.
  - Formalization: `lemma4_1` holds under `SMCGDirParams.IsValidWeak` ($0 \le \xi_3 \le 1$), while strict descent (`lemma4_1_strict_descent`) and convergence (`theorem5_3`, `theorem5_4`) require `SMCGDirParams.IsValid` ($0 \le \xi_3 < 1$).

### 3. Closed-Form Formula for $Q_{k+1}$ in Theorem 5.3 (, display before eq. (5.4))

- **Source statement (`arXiv:2004.01455v1`, Section 5)**: In the proof of Theorem 5.3, for $k \ge 1$ the source writes an exact piecewise formula for $Q_{k+1}$ with constant $\eta$ that evaluates to $1 + \bmod(k, l) + (l + 1)\sum_{i=1}^{\lfloor k/l \rfloor} \eta^i$ when $\bmod(k, l) \ne 0$.
- **Note**: Because $Q_1 = 2.0$ (`eq:1.7`) and $\eta_k$ is chosen dynamically at multiples of $l$ (`eq:1.8`), the piecewise identity has an off-by-one discrepancy even at $l = 20, k = 1$: the recurrence gives $Q_1 = 2$, $\eta_1 = 1$, and $Q_2 = 3$, whereas the displayed formula gives $1 + 1 + 21 \cdot 0 = 2$.
- **Formalization & counterexample (`Papers/arxiv_2004_01455/LineSearch.lean`)**:
  - Counterexample: `zhQ_k1_formula_disproof`.
  - The uniform upper bound `eq:5.4`, $Q_{k+1} \le 1 + (l + 1)/(1 - 0.999)$, holds for all $k \ge 0$ and is proved in `zhQ_upper_bound`.

### 4. Equation (5.6) in Theorem 5.4 (, eq. (5.6))

- **Source statement (`arXiv:2004.01455v1`, Section 5)**: In the proof of Theorem 5.4, the source writes $0 < (C_{k+1} - f(x^*)) / (C_k - f(x^*)) < 1$ for all $k \ge 0$.
- **Note**: At $k = 0$, the modified initialization $C_1 = \min\{C_0, f_1 + 1.0\}$ (`eq:1.7`) allows $C_1 = C_0$ whenever $C_0 \le f_1 + 1.0$, in which case $(C_1 - f(x^*)) / (C_0 - f(x^*)) = 1$.
- **Formalization & counterexample (`Papers/arxiv_2004_01455/LineSearch.lean`, `Papers/arxiv_2004_01455/Convergence.lean`)**:
  - Counterexample: `smcgPR_joint_witness_and_eq5_6_disproof` (and `zhLineSearch_half_sq_witness`) constructs a trajectory with $C_0 = f_0 = 1/2$ and $f_1 = 1/8$, giving $C_1 = C_0$ and ratio $1$ at $k = 0$.
  - For all $k \ge 1$, the strict inequality $C_{k+1} < C_k$ holds (`lemma5_1_strict_antitone`), and combining the $k \ge 1$ geometric decay of $C_k - f(x^*)$ with the $k = 1$ step $f_1 < C_0 = f_0$ establishes Theorem 5.4 (`theorem5_4`).

## Source & Attribution

- **Title**: *New subspace minimization conjugate gradient methods based on regularization model for unconstrained optimization*
- **Author(s)**: Ting Zhao, Hongwei Liu, Zexian Liu
- **Copyright**: Copyright © 2020 Ting Zhao, Hongwei Liu, Zexian Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.01455 (`arXiv:2004.01455v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All theoretical definitions, lemmas, propositions, remarks, algorithms, and theorems in Sections 2–5 of `arXiv:2004.01455v1` are formalized and proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no extra axioms:

- **Whole-space and 2D $p$-regularized subproblems (Section 2 & Section 3.1)**:
  - General Euclidean and $A$-scaled global optimality characterizations (Theorem 2.1, amended Theorem 2.2, Inference 2.3, Remark 1) built on the reusable carrier API in `PaperLib.Optimization.TrustRegion.RegularizedQuadratic`.
  - Two-dimensional subspace reductions for $A = H$ and $A = I$ (eqs. (2.15)–(2.21)), explicit $2 \times 2$ inverse formulas, and closed-form cubic ($p = 3$) and Cardano quartic ($p = 4$, via `Real.signedCbrt` from `PaperLib.Analysis.Real.CardanoCubic`) radial secular roots (eqs. (3.8)–(3.17)).
- **Initial stepsizes and modified Zhang–Hager nonmonotone Wolfe line search (Section 3.2 & Section 5)**:
  - Quadratic interpolation stepsizes, adaptive Barzilai–Borwein initial stepsizes, dynamic weight updates $\eta_k$ with window $l = \max\{20, n\}$, uniform denominator bound $Q_{k+1} \le 1 + (l + 1)/(1 - 0.999)$ (eq. (5.4)), step-length existence, objective dominance $f(x_k) \le C_k$ and monotonicity of $C_k$ (Lemma 5.1), and step-length lower bound (Lemma 5.2, eq. (5.1), both single-step `lemma5_2` and trajectory-level `isSMCGPRTraj_step_lower_bound`).
- **Search directions, Algorithm 1, and descent bounds (Section 3.1 & Section 4)**:
  - Switching ratios $t_k, \theta_k, r_{k-1}, \bar{r}_{k-1}$, ill-conditioning and collinearity checks, `SMCG_PR1` and `SMCG_PR2` directions, Hestenes–Stiefel fallback, restart counter transitions (Algorithm 1), sufficient descent (Lemma 4.1, eq. (4.3)), and gradient-norm comparability (Lemma 4.2, eq. (4.6), both single-step `lemma4_2` and trajectory-level `isSMCGPRTraj_dir_norm_le`).
- **Global and $R$-linear convergence (Section 5)**:
  - Global gradient convergence $\lim_{k \to \infty} \|g(x_k)\| = 0$ (Theorem 5.3, eq. (5.2)).
  - Optimal solution set closedness and convexity, metric-distance global error bound via `Metric.infDist` with nearest-point and Hilbert-projection equivalences (Definition 1, eq. (5.5), `HasGlobalErrorBound`, `exists_mem_argMinSet_dist_eq_infDist`, `hasGlobalErrorBound_iff_metricProj`), parameter bound $\kappa_f \le L$ without convexity assumptions (Remark 4, `remark4_kappa_le_L`), strong convexity implication (Remark 5), constant optimal value (Remark 6), and $R$-linear objective convergence $f(x_k) - f(x^*) \le \theta^k (f(x_0) - f(x^*))$ (Theorem 5.4).

Section 6 numerical experiments on the CUTEr test collection (Figures 1–12 and Tables 1–2) are empirical performance benchmarks and are not formalized, though the Section 6 hyperparameter tuple is instantiated in the non-collinear Case 1 witness `smcgDir_case1_subspace_witness` and the joint trajectory non-vacuity witness `smcgPR_joint_witness_and_eq5_6_disproof`.

Four minor statement discrepancies identified during formalization of `arXiv:2004.01455v1` are recorded with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

- `PaperLib/Optimization/TrustRegion/RegularizedQuadratic.lean`: reusable Euclidean and $A$-scaled $p$-regularized quadratic subproblem theory, congruence reduction via `CFC.sqrt`, spectral and radial secular equations, and sharpness witnesses.
- `Papers/arxiv_2004_01455.lean`: top-level umbrella importing all four paper modules.
- `Papers/arxiv_2004_01455/Subproblem2D.lean`: Section 2 & Section 3.1 subspace subproblem reductions, closed-form $2 \times 2$ coordinates, and radial roots.
- `Papers/arxiv_2004_01455/LineSearch.lean`: Section 3.2 & Section 5 initial stepsizes, modified Zhang–Hager sequence bounds, and Lemmas 5.1–5.2.
- `Papers/arxiv_2004_01455/Direction.lean`: Section 3.1 & Section 4 search directions, Algorithm 1 counter logic, and Lemmas 4.1–4.2.
- `Papers/arxiv_2004_01455/Convergence.lean`: Section 4–5 trajectory invariants, Theorems 5.3–5.4, Definition 1, Remarks 4–6, and Case 1 / trajectory non-vacuity witnesses.
