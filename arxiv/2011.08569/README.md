# `arxiv-2011.08569` — Aug-PDG: Linear Convergence of Convex Optimization with Inequality Constraints

Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) formalization of:

> Min Meng and Xiuxian Li, *Aug-PDG: Linear Convergence of Convex Optimization with Inequality Constraints*, `arXiv:2011.08569v1` (`Linear_Convergence_Nonlinear_Constriants.tex`).

## Formalization Notes

Source file: `Linear_Convergence_Nonlinear_Constriants.tex` (Min Meng and Xiuxian Li, *Aug-PDG: Linear Convergence of Convex Optimization with Inequality Constraints*, `arXiv:2011.08569v1`). All equation numbers below follow the compiled LaTeX numbering of the preprint.

---

### Note 1: "Unique Feasible Solution" vs. "Unique Optimal Solution" in Assumption 1

1. **Source location (`Linear_Convergence_Nonlinear_Constriants.tex`, Section 3.1, Assumption 1, lines 340–342)**:
   - Assumption 1 states: "The problem (1) has a unique feasible solution $x^*$, and at $x^*$, the linear independence constraint qualification (LICQ) holds at $x^*$, i.e., $\{\nabla g_i(x^*) \mid i \in \mathcal{I}\}$ is linearly independent, where $\mathcal{I} := \{i \in [m] \mid g_i(x^*) = 0\}$ is the so-called active set at $x^*$."

2. **Mathematical explanation of the discrepancy**:
   - In problem (1), $x^*$ denotes the unique **optimal** solution (minimizer of $f$ over $\{x \in \mathbb{R}^n \mid g(x) \le 0\}$), rather than the unique **feasible** solution. Indeed, if $g_i$ are $C^1$ and $\{\nabla g_i(x^*) \mid i \in \mathcal{I}\}$ is linearly independent with $\mathcal{I} \neq \emptyset$, then $J_{\mathcal{I}}$ has full row rank so there exists $d \in \mathbb{R}^n$ with $J_{\mathcal{I}} d = -\mathbf{1}_{|\mathcal{I}|}$, making $x^* + t d$ strictly feasible for all sufficiently small $t > 0$; thus a problem with a unique feasible point cannot simultaneously satisfy LICQ with $\mathcal{I} \neq \emptyset$.
   - Moreover, as proved in `unique_optimal_of_isKKT_of_quadGrowth`, uniqueness of the optimal solution $x^*$ follows automatically once $(x^*, \lambda^*)$ is a KKT point, the constraints $g_i$ are convex, and $f$ satisfies quadratic gradient growth (Assumption 2).

3. **Compiling Lean counterexample ([`ErrataCounterexamples.lean`](Papers/arxiv_2011_08569/ErrataCounterexamples.lean))**:
   - `erratum1_unique_optimal_not_unique_feasible` exhibits $f(x) = (x - 1)^2$ subject to $g_0(x) = x \le 0$ on `EuclideanSpace ℝ (Fin 1)`, which satisfies KKT optimality at $(x^*, \lambda^*) = (0, 2)$, active LICQ at $x^* = 0$, quadratic gradient growth ($\mu = 2$), smoothness, and bounded constraint gradient, with unique optimal point $x^* = 0$, while $x = -1 \neq x^*$ is also feasible ($g_0(-1) = -1 \le 0$).

4. **Amended statement ([`Assumptions.lean`](Papers/arxiv_2011_08569/Assumptions.lean))**:
   - `HasActiveLICQ` formalizes the active-set LICQ condition at the KKT optimal point $x^*$, and `unique_optimal_of_isKKT_of_quadGrowth` establishes global uniqueness of the optimal point $x^*$.

---

### Note 2: Missing Square on $l$ in the Statement Formula for $a_1$ in Theorem 1

1. **Source location (`Linear_Convergence_Nonlinear_Constriants.tex`, Section 3.1, Theorem 1, line 387 vs. Section 3.2, equation (28), line 488)**:
   - Line 387 prints: $a_1 := 2l + 4\theta_1^2$.
   - Line 488 (equation (28)) uses: $= a_1 \alpha^2 \|x_k - x^*\|^2 + a_2 \alpha^2 \|\lambda_k - \lambda^*\|^2$, where $a_1 = 2l^2 + 4\theta_1^2$ and $a_2 = 4 B_g^2$.

2. **Mathematical explanation of the discrepancy**:
   - In Section 3.2 (lines 484–488), bounding $2\alpha^2 \|\nabla f(x_k) - \nabla f(x^*)\|^2 \le 2\alpha^2 l^2 \|x_k - x^*\|^2$ requires $a_1 = 2l^2 + 4\theta_1^2$, whereas the parameter list in Theorem 1 (line 387) omits the exponent on $l$ and writes $2l + 4\theta_1^2$. When $l > 1$, $2l + 4\theta_1^2 < 2l^2 + 4\theta_1^2$.

3. **Compiling Lean counterexample ([`ErrataCounterexamples.lean`](Papers/arxiv_2011_08569/ErrataCounterexamples.lean))**:
   - `erratum2_paramA1_linear_lt_quadratic` verifies for $l = 2$ and $\theta_1 = 0$ that $2l + 4\theta_1^2 = 4 < 8 = 2l^2 + 4\theta_1^2$.

4. **Amended definition ([`Assumptions.lean`](Papers/arxiv_2011_08569/Assumptions.lean))**:
   - `paramA1 l θ₁ := 2 * l ^ 2 + 4 * θ₁ ^ 2` uses the quadratic Lipschitz term $2l^2$ matching equation (28).

---

### Note 3: Stepsize Upper Bound $\frac{2\mu}{b_1 + 2a_4\delta}$ vs. $\frac{2(\mu - a_3\delta)}{b_1 + 2a_4\delta}$ in Theorem 1

1. **Source location (`Linear_Convergence_Nonlinear_Constriants.tex`, Section 3.1, Theorem 1, equation (13) at line 382 and $c_1$ at line 393)**:
   - Equation (13) (line 382) prints:
     $$\alpha < \min\left\{1, \rho, \frac{2\mu}{b_1 + 2a_4\delta}, \frac{\kappa\delta}{2b_2 + 4a_5\delta}, \frac{1 - \pi^*}{2\rho(b_2 + 2a_5\delta)}\right\}.$$
   - Line 393 defines: $c_1 := \mu\alpha - a_3\delta\alpha - b_1\alpha^2/2 - a_4\delta\alpha^2$.

2. **Mathematical explanation of the discrepancy**:
   - Factoring $c_1$ gives $c_1 = \alpha \bigl((\mu - a_3\delta) - \frac{1}{2}(b_1 + 2a_4\delta)\alpha\bigr)$. Ensuring $c_1 > 0$ (and $Q_1 + \gamma I_n \preceq 0$ at line 637, as stated in Remark 1 at line 400) requires $\alpha < \frac{2(\mu - a_3\delta)}{b_1 + 2a_4\delta}$. Because $\delta > 0$ and $a_3 > 0$, the printed threshold $\frac{2\mu}{b_1 + 2a_4\delta}$ is strictly larger than $\frac{2(\mu - a_3\delta)}{b_1 + 2a_4\delta}$, so stepsizes in the interval $\bigl(\frac{2(\mu - a_3\delta)}{b_1 + 2a_4\delta}, \frac{2\mu}{b_1 + 2a_4\delta}\bigr)$ satisfy the printed bound while yielding $c_1 < 0$.

3. **Compiling Lean counterexample ([`ErrataCounterexamples.lean`](Papers/arxiv_2011_08569/ErrataCounterexamples.lean))**:
   - `erratum3_exists_alpha_printed_bound_rateC1_neg` proves that for any admissible parameters with $0 < \delta < \mu / (2a_3)$, there exists $\alpha > 0$ strictly below $\frac{2\mu}{b_1 + 2a_4\delta}$ for which `rateC1` is strictly negative.

4. **Amended definition ([`Assumptions.lean`](Papers/arxiv_2011_08569/Assumptions.lean))**:
   - `ValidAlpha` enforces $\alpha < 2(\mu - a_3\delta) / (b_1 + 2a_4\delta)$, from which `rateC1_pos` proves $0 < c_1$.

---

### Note 4: Multiplier Norm Term in Equation (38) ($\theta_1 = \rho B_g^2 + L_g \|\lambda^*\|$ vs. $\tilde{\theta}_1$)

1. **Source location (`Linear_Convergence_Nonlinear_Constriants.tex`, Section 3.1, line 387 and Section 3.2, equation (38), line 552)**:
   - Line 387 defines: $\theta_1 := \rho B_g^2 + L_g \|\lambda^*\|$.
   - Equation (38) (line 552) claims: $\|\nabla_x U(x_k, \lambda_k) - \nabla_x U(x^*, \lambda_k)\| \le \theta_1 \|x_k - x^*\|$.

2. **Mathematical explanation of the discrepancy**:
   - Expanding $\nabla_x U_\rho(x_k, \lambda_k) - \nabla_x U_\rho(x^*, \lambda_k)$ produces the second sum
     $$\sum_{i=1}^m [\rho g_i(x^*) + \lambda_{i,k}]_+ \bigl(\nabla g_i(x_k) - \nabla g_i(x^*)\bigr),$$
     whose coefficients are bounded by $[\rho g_i(x^*) + \lambda_{i,k}]_+ \le \lambda_{i,k}$ (since $g_i(x^*) \le 0$ and $\lambda_{i,k} \ge 0$), rather than $\lambda_i^*$. When $\lambda^* = 0$ and $L_g > 0$, the unshifted expression $\rho B_g^2 + L_g \|\lambda^*\|$ reduces to $\rho B_g^2$ and fails to control the $L_g \|\lambda_k\|$ contribution. Along the Lyapunov sublevel set where $\|\lambda_k - \lambda^*\| \le \sqrt{C} d_0$, the triangle inequality gives $\|\lambda_k\| \le \|\lambda^*\| + \sqrt{C} d_0$, yielding the valid upper bound $\tilde{\theta}_1 := \rho B_g^2 + L_g(\|\lambda^*\| + \sqrt{C} d_0)$.

3. **Compiling Lean counterexample ([`ErrataCounterexamples.lean`](Papers/arxiv_2011_08569/ErrataCounterexamples.lean))**:
   - `erratum4_same_dual_grad_diff_exceeds_unshifted_theta1` exhibits the smooth convex constraint $g_0(x) = \sqrt{1 + x^2} - \sqrt{2}$ on `EuclideanSpace ℝ (Fin 1)` with objective $f(x) = (x - 1)^2$, KKT pair $(x^*, \lambda^*) = (1, 0)$, active LICQ ($\nabla g_0(1) = \frac{1}{\sqrt{2}} e_0 \neq 0$), $\rho = 1$, $B_g = 1$, and $L_g = 1$. Evaluating the same-dual gradient difference at $x = 0$ and $x^* = 1$ with common dual iterate $\lambda = 2$ gives
     $$\|\nabla_x U_\rho(0, 2) - \nabla_x U_\rho(1, 2)\| = \sqrt{2} > 1 = (\rho B_g^2 + L_g \|\lambda^*\|) \|0 - 1\|.$$

4. **Amended definitions and theorem ([`Assumptions.lean`](Papers/arxiv_2011_08569/Assumptions.lean), [`GradientBounds.lean`](Papers/arxiv_2011_08569/GradientBounds.lean))**:
   - `theta1Tilde` defines $\tilde{\theta}_1 = \rho B_g^2 + L_g(\|\lambda^*\| + \sqrt{C} d_0)$, and `norm_augPenalty_grad_primal_same_dual_le` proves equation (38) with `theta1Tilde`.

---

### Note 5: $L_g^2$ vs. $B_g^2$ in the Qu–Li Matrix Inequality and the $c_3$ / $\delta$ Bounds

1. **Source location (`Linear_Convergence_Nonlinear_Constriants.tex`, Section 3.2, line 656, equation (14) at line 385, and $c_3$ at line 395)**:
   - Line 656 states: "By Lemma 6 in Qu & Li (2019), $L_g^2(I - \Xi_{\mathcal{I}^c}) + \Xi_{\mathcal{I}^c} J_{\mathcal{I}^c} J_{\mathcal{I}^c}^\top + J_{\mathcal{I}^c} J_{\mathcal{I}^c}^\top \Xi_{\mathcal{I}^c} \succeq 0$."
   - Equation (14) (line 385) prints:
     $$\delta < \min\left\{\frac{\mu}{2a_3}, \frac{1 - \pi^*}{2\rho(\kappa + 8B_g^2 + L_g^2(1 - \pi^*))}, B_g^{-1}\right\}.$$
   - Line 395 prints: $c_3 := \frac{\alpha}{2\rho}(1 - \pi^*) - (\delta\alpha\kappa + b_2\alpha^2 + 2a_5\delta\alpha^2)/2 - 4\alpha\delta B_g^2$.

2. **Mathematical explanation of the discrepancy**:
   - The matrix $J_{\mathcal{I}^c}$ is a submatrix of the Jacobian $J$ of $g$ at $x^*$, whose operator norm is bounded by $B_g$ (equation (11)), whereas $L_g$ is the gradient Lipschitz constant of $\nabla g$ (which vanishes for affine constraints and can be arbitrarily small independently of $\|J_{\mathcal{I}^c}\|$). Consequently, $L_g^2(I - \Xi_{\mathcal{I}^c}) + \Xi_{\mathcal{I}^c} J_{\mathcal{I}^c} J_{\mathcal{I}^c}^\top + J_{\mathcal{I}^c} J_{\mathcal{I}^c}^\top \Xi_{\mathcal{I}^c}$ is not positive semidefinite in general; replacing $L_g^2$ by $B_g^2 \ge \|J_{\mathcal{I}^c}\|^2$ makes the inequality true.
   - Propagating $B_g^2$ into the Schur-complement estimate (line 666) gives
     $$\Theta_2 + \phi I - \Theta_3^\top (\Theta_1 + \phi I)^{-1} \Theta_3 \preceq \frac{\alpha}{\rho}(1 - \delta \rho B_g^2)(\tilde{\Xi}_{\mathcal{I}^c} - I) + \phi I + 8\alpha\delta B_g^2 I,$$
     where $-\alpha \delta B_g^2 (\tilde{\Xi}_{\mathcal{I}^c} - I) = +\alpha \delta B_g^2 (I - \tilde{\Xi}_{\mathcal{I}^c}) \succeq \alpha \delta B_g^2 (1 - \pi^*) I$ carries a positive sign, requiring the additional $-\frac{1}{2}\alpha\delta B_g^2(1 - \pi^*)$ term in $c_3$ and $B_g^2$ in place of $L_g^2$ in the upper bound (14) on $\delta$.

3. **Compiling Lean counterexamples ([`ErrataCounterexamples.lean`](Papers/arxiv_2011_08569/ErrataCounterexamples.lean))**:
   - `erratum5_quLi_gram_with_Lg_sq_neg` constructs affine constraints $g_0(x) = x_0$ and $g_1(x) = x_0 + x_1$ on `EuclideanSpace ℝ (Fin 2)` ($L_g = 0$, $J = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$), diagonal weights $d = (0, 1)$, and vector $w = (3, -1)$, for which the expression with $L_g^2 = 0$ evaluates to $-2 < 0$.
   - `erratum5_quLi_gram_with_pos_Lg_sq_neg` uses the same Jacobian $J$, weights $d$, and vector $w$ with strictly positive $L_g = 1/3 > 0$, showing that the expression still evaluates to $1 - 2 = -1 < 0$.

4. **Amended definitions and theorem ([`Assumptions.lean`](Papers/arxiv_2011_08569/Assumptions.lean), [`GradientBounds.lean`](Papers/arxiv_2011_08569/GradientBounds.lean))**:
   - `quLi_diag_gram_nonneg` proves $0 \le B_g^2 \sum_i (1 - d_i) w_i^2 + 2 \sum_i d_i w_i (M M^\top w)_i$ whenever $\|M\| \le B_g$ and $d_i \in [0, 1]$, and `ValidDelta` and `rateC3` incorporate the corrected $B_g^2$ and $-\frac{1}{2}\alpha\delta B_g^2(1 - \pi^*)$ terms.

---

### Note 6: Radius-Dependent Stepsize Quantification in the Semi-Global Stability Corollary

1. **Source location (`Linear_Convergence_Nonlinear_Constriants.tex`, Section 3.1, Definition 1 at lines 371–376 and Theorem 1 at lines 379–396)**:
   - Definition 1 defines semi-global linear stability for a **fixed** map $z(t + 1) = \phi(z(t))$ (`IsSemiGlobalLinearStableOn`: for every $h > 0$, there exist $C > 0$ and $\gamma \in (0, 1)$ such that the fixed map $\phi$ contracts on the ball of radius $h$).
   - In Theorem 1, however, the admissible stepsize $\alpha$ in equation (13) (and coupling parameter $\delta$ in equation (14)) depend on the initial radius $d_0$ through $\pi^*$ (and through $\tilde{\theta}_1$ from Note 4).

2. **Formalization treatment ([`Algorithm.lean`](Papers/arxiv_2011_08569/Algorithm.lean), [`Convergence.lean`](Papers/arxiv_2011_08569/Convergence.lean))**:
   - `IsSemiGlobalLinearStableOn` in `Algorithm.lean` formalizes Definition 1 faithfully for a fixed map $\phi$.
   - `augPdgMap_semiGlobal_radius` in `Convergence.lean` states the exact radius-dependent stepsize corollary proved by Theorem 1: for every radius $h > 0$, there exist stepsize $\alpha > 0$, constant $C > 0$, and rate $\gamma \in (0, 1)$ such that every trajectory of `augPdgMap f g ρ α` initialized with $\lambda_0 \ge 0$ and $\|z_0 - z^*\| \le h$ decays linearly with factor $(1 - \gamma)^t$.

---

### Standing-Assumption and Routine Formalization Notes

- **Nonempty active set (`(activeSet g x*).Nonempty`)**: Theorem 1 defines $\kappa := \lambda_{\min}(J_{\mathcal{I}} J_{\mathcal{I}}^\top) > 0$ (equation (9), line 346) and divides by $\kappa$ in $a_3$ (line 387), which presupposes that the active constraint set $\mathcal{I}$ at $x^*$ is nonempty; this is stated explicitly as `(hI : (activeSet g xStar).Nonempty)` in `augPdgSeq_linear_convergence` and `augPdgMap_semiGlobal_radius`.
- **Standard parameter positivity and initial dual nonnegativity**: $0 < \rho$ (line 290) and $\lambda_0 \ge 0$ (line 305) are passed explicitly as hypotheses.
- **Dimension of $e_i$ in Section 2 prose**: Line 297 describes $e_i$ as an "$n$-dimensional vector with the $i$th entry being 1 and others 0" inside a sum over $i \in [m]$; in equation (6) and `hasGradientAt_augPenalty_dual`, $e_i$ is formalized in `EuclideanSpace ℝ (Fin m)`.

## Source & Attribution

- **Title**: *Aug-PDG: Linear Convergence of Convex Optimization with Inequality Constraints*
- **Author(s)**: Min Meng, Xiuxian Li
- **Copyright**: Copyright © 2020 Min Meng, Xiuxian Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.08569 (`arXiv:2011.08569v1`); arXiv math.OC (2020), submitted 2020-11-17
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, assumptions, lemmas, theorems, and examples in Sections 1–4 of `Linear_Convergence_Nonlinear_Constriants.tex` (`arXiv:2011.08569v1`). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `sorry` or external theorem axioms, with all declarations isolated inside `namespace Papers.arxiv_2011_08569`.

- **Repaired parameters and assumptions**: Five statement and proof discrepancies in the preprint (detailed in `## Formalization Notes` and backed by compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2011_08569/ErrataCounterexamples.lean)), together with the radius-dependent stepsize quantification in Note 6, are documented and reflected in the main convergence theorem (`augPdgSeq_linear_convergence`), stability corollary (`augPdgMap_semiGlobal_radius`), and parameter-existence theorem (`exists_validDelta_validAlpha`).
- **Section 4 example and numerical plots**: The Section 4 optimization model (Problem (53))—its objective, quadratic and box constraints, global convexity, gradients, and KKT/LICQ conditions—is formalized in [`ApplicationExample.lean`](Papers/arxiv_2011_08569/ApplicationExample.lean), together with a globally gradient-bounded nonlinearly constrained witness instantiating Theorem 1 (`witness_augPdgSeq_linear_convergence`, `witness_augPdgMap_semiGlobal_radius`). Empirical simulation plots (`Figure 1`, `figure.eps`) lie outside the formal proof scope.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`AugmentedLagrangian.lean`](Papers/arxiv_2011_08569/AugmentedLagrangian.lean) | Problem setup (`toNonlinearProgram`, `IsFeasible`, `activeSet`, `IsKKT`), augmented penalty `augPenalty` ($U_\rho$) and augmented Lagrangian `augLagrangian` ($L$), primal convexity, dual concavity, exact primal/dual gradients (3)–(6), supporting-hyperplane inequalities (30) & (34), and the positive-part mean-value lemma (`posPartSlope`, `exists_posPart_sub_eq_mul`, Lemma 3). |
| [`Algorithm.lean`](Papers/arxiv_2011_08569/Algorithm.lean) | Discrete-time `Aug-PDG` update (`augPdgStep`, `augPdgMap`, `augPdgSeq`) in (7a)–(7b), invariance of the nonnegative dual orthant (`augPdgSeq_dual_nonneg`, Lemma 1), fixed-point characterization of KKT pairs (`isFixedPoint_augPdgStep_iff_isKKT`, Lemma 2), and discrete-time semi-global and global linear stability (`IsSemiGlobalLinearStableOn`, `IsGlobalLinearStableOn`, Definition 1). |
| [`Assumptions.lean`](Papers/arxiv_2011_08569/Assumptions.lean) | Assumptions 1–3 (`HasActiveLICQ`, `jacobianMat`, `activeJacobianMat`, `kappaParam`, `existsUnique_kktMultiplier`, `HasQuadraticGradGrowth`, `unique_optimal_of_isKKT_of_quadGrowth`, `lgParam`, `bgParam`, Jacobian and Lipschitz bounds (11)–(12)), coupled Lyapunov matrix `lyapunovMat` ($Q_\delta$), condition number `condQDelta` ($C$), repaired parameters (`piStarVal`, `theta1Tilde`, `paramA1`–`paramA5`, `paramB1`, `paramB2`, `rateC1`–`rateC3`, `ValidDelta`, `ValidAlpha`), and parameter existence (`exists_validDelta_validAlpha`). |
| [`GradientBounds.lean`](Papers/arxiv_2011_08569/GradientBounds.lean) | Lyapunov function `lyapunovVal` ($V_\delta$) and its eigenvalue sandwich (`lyapunovVal_lower`, `lyapunovVal_upper`, `norm_sq_le_condQDelta_mul`), primal/dual gradient bounds (27), (33), and repaired (38) (`norm_augPenalty_grad_primal_sub_le`, `norm_augPenalty_grad_primal_same_dual_le`, `norm_augPenalty_grad_dual_sq_le`), coordinatewise linearizations `xiLamCoord` (39)–(40) and `tildeXiCoord` (43)–(44), and the repaired Qu–Li diagonal Gram matrix inequality (`quLi_diag_gram_nonneg`). |
| [`Convergence.lean`](Papers/arxiv_2011_08569/Convergence.lean) | One-step Lyapunov contraction (`lyapunovVal_succ_le`, inequalities (45)–(52)), the main semi-global linear convergence theorem (`augPdgSeq_linear_convergence`, Theorem 1), and the radius-dependent semi-global stability corollary (`augPdgMap_semiGlobal_radius`). |
| [`ApplicationExample.lean`](Papers/arxiv_2011_08569/ApplicationExample.lean) | Section 4 power-system constrained optimization model (53) (`powerSystemObj`, `powerSystemQuadCon`, `powerSystemLowerCon`, `powerSystemUpperCon`, convexity, gradients, and KKT/LICQ analysis) and a non-degenerate nonlinearly constrained witness instantiating Theorem 1 (`witness_augPdgSeq_linear_convergence`, `witness_augPdgMap_semiGlobal_radius`). |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2011_08569/ErrataCounterexamples.lean) | Compiling Lean counterexamples and sharpness verifications on genuine Euclidean optimization carriers for Notes 1–5 in `## Formalization Notes`. |

## Source Correspondence Table

| Source item (`Linear_Convergence_Nonlinear_Constriants.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1, Problem (1) (lines 258–260) | `toNonlinearProgram`, `IsFeasible`, `activeSet`, `IsKKT`, `isKKTPoint_toNonlinearProgram_iff` | Bridges $\min_{x \in \mathbb{R}^n} \{f(x) \mid g(x) \le 0\}$ to `Optimization.NonlinearProgram`. |
| Section 2, equations (3)–(6) (lines 288–296) | `augPenalty`, `augLagrangian`, `convexOn_augPenalty_primal`, `concaveOn_augPenalty_dual`, `hasGradientAt_augPenalty_primal`, `hasGradientAt_augPenalty_dual`, `hasGradientAt_augLagrangian_primal`, `hasGradientAt_augLagrangian_dual` | Augmented penalty $U_\rho(x, \lambda)$, primal convexity, dual concavity, and exact Fréchet gradients. |
| Section 2, equations (7a)–(7b) (lines 298–304) | `augPdgStep`, `augPdgStep_eq_grad_augLagrangian`, `augPdgMap`, `augPdgSeq`, `augPdgSeq_eq_iterate` | Discrete-time `Aug-PDG` iteration on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`. |
| Section 2, Lemma 1 (lines 308–310) | `augPdgSeq_dual_nonneg` | Invariance of $\lambda_k \ge 0$ for $0 < \rho$, $0 \le \alpha \le \rho$, and $\lambda_0 \ge 0$. |
| Section 2, Lemma 2 (lines 318–320) | `isFixedPoint_augPdgStep_iff_isKKT` | Equivalence between fixed points of `Aug-PDG` (7) and KKT points of (1) for $0 < \rho, \alpha$. |
| Section 3.1, Assumption 1 & eq. (9) (lines 340–347) | `HasActiveLICQ`, `hasActiveLICQ_iff_hasLICQ`, `jacobianMat`, `activeJacobianMat`, `posDef_activeGram`, `kappaParam`, `kappaParam_pos`, `existsUnique_kktMultiplier` | Repaired from unique feasible point to unique optimal point (Note 1); proves $J_{\mathcal{I}} J_{\mathcal{I}}^\top \succ 0$, $\kappa > 0$, and KKT multiplier uniqueness. |
| Section 3.1, Assumption 2 & eq. (10) (lines 349–354) | `HasQuadraticGradGrowth`, `hasQuadraticGradGrowth_of_strongConvexOn`, `unique_optimal_of_isKKT_of_quadGrowth` | Quadratic gradient growth $(\nabla f(x) - \nabla f(x^*))^\top (x - x^*) \ge \mu \|x - x^*\|^2$, implied by strong convexity and guaranteeing global optimality uniqueness. |
| Section 3.1, Assumption 3 & eqs. (11)–(12) (lines 358–368) | `lgParam`, `bgParam`, `l2_opNorm_jacobianMat_le`, `norm_g_sub_le`, `kappaParam_le_bgParam_sq` | $l$-smoothness of $f$, $L_{gi}$-smoothness and $B_{gi}$-gradient bounds for $g_i$, $\|J\| \le B_g$, and $\|g(x) - g(y)\| \le B_g \|x - y\|$. |
| Section 3.1, Definition 1 (lines 371–376) | `IsSemiGlobalLinearStableOn`, `IsSemiGlobalLinearStable`, `IsGlobalLinearStableOn`, `IsGlobalLinearStable`, `IsGlobalLinearStableOn.isSemiGlobalLinearStableOn` | Discrete-time semi-global and global linear stability for $z(t + 1) = \phi(z(t))$. |
| Section 3.1, Theorem 1 & eqs. (13)–(16) (lines 379–396) | `lyapunovMat`, `posDef_lyapunovMat`, `condQDelta`, `ValidDelta`, `ValidAlpha`, `exists_validDelta_validAlpha`, `augPdgSeq_linear_convergence`, `augPdgMap_semiGlobal_radius` | Semi-global linear convergence $\|x_k - x^*\|^2 + \|\lambda_k - \lambda^*\|^2 \le C (1 - \gamma)^k d_0^2$ with repaired parameters (Notes 2–5) and radius-dependent stepsize corollary (Note 6). |
| Section 3.2, Lemma 3 (lines 407–409) | `posPartSlope`, `posPartSlope_mem_Icc`, `posPart_sub_eq_posPartSlope_mul`, `exists_posPart_sub_eq_mul` | Secant slope $\xi \in [0, 1]$ satisfying $[y]_+ - [y^*]_+ = \xi (y - y^*)$. |
| Section 3.2, proof bounds (17)–(52) (lines 415–673) | `lyapunovVal`, `lyapunovVal_lower`, `lyapunovVal_upper`, `norm_sq_le_condQDelta_mul`, `norm_augPenalty_grad_primal_sub_le`, `norm_augPenalty_grad_primal_same_dual_le`, `norm_augPenalty_grad_dual_sq_le`, `xiLamCoord`, `grad_augPenalty_primal_dual_diff_eq`, `tildeXiCoord`, `augPenalty_dual_diff_eq`, `quLi_diag_gram_nonneg`, `lyapunovVal_succ_le` | Coupled quadratic Lyapunov function $V_{\delta, k}$, primal/dual gradient bounds, inactive-constraint damping, Qu–Li matrix inequality, and one-step contraction $V_{\delta, k+1} \le (1 - \gamma) V_{\delta, k}$. |
| Section 4, Problem (53) (lines 680–695) | `powerSystemObj`, `powerSystemQuadCon`, `powerSystemLowerCon`, `powerSystemUpperCon`, `convexOn_powerSystemObj`, `convexOn_powerSystemQuadCon`, `isKKT_powerSystemOneBus`, `hasActiveLICQ_powerSystemOneBus`, `witness_augPdgSeq_linear_convergence`, `witness_augPdgMap_semiGlobal_radius` | Convexity, gradients, and KKT/LICQ properties of the Section 4 optimization model (53), plus an explicit nonlinearly constrained witness for Theorem 1. |
