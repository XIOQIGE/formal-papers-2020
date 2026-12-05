# Controllability maximization of large-scale systems using projected gradient method

## Formalization Notes

All references below are to the compiled LaTeX source `bare_jrnl.tex` (`arXiv:2002.04262v1`).

### 1. Dimension requirement $n \ge 2$ in the strict trace-inverse lower bound

- **Source location**: Section II, p. 2 (`bare_jrnl.tex`, line 643, `arXiv:2002.04262v1`).
- **Source statement**: For a controllable system with state dimension $n$,
  $$\mathrm{tr}(\mathcal{C}_T^{-1}(B)) > \frac{n}{\mathrm{tr}(\mathcal{C}_T(B))}.$$
- **Formalization note**: Applying the Cauchy–Schwarz inequality to the $n$ positive eigenvalues $\lambda_1, \dots, \lambda_n > 0$ of the symmetric positive definite controllability Gramian $\mathcal{C}_T(B)$ gives
  $$\left(\sum_{i=1}^n \lambda_i\right)\left(\sum_{i=1}^n \lambda_i^{-1}\right) \ge n^2, \qquad \text{hence} \qquad \mathrm{tr}(\mathcal{C}_T^{-1}(B)) \ge \frac{n^2}{\mathrm{tr}(\mathcal{C}_T(B))}.$$
  When $n \ge 2$, $n^2 > n$ yields the strict inequality $\mathrm{tr}(\mathcal{C}_T^{-1}(B)) > n / \mathrm{tr}(\mathcal{C}_T(B))$. When $n = 1$, every controllable system has a $1 \times 1$ positive scalar Gramian $\mathcal{C}_T(B) = (\lambda_1)$ with $\lambda_1 > 0$, so $\mathrm{tr}(\mathcal{C}_T^{-1}(B)) = \lambda_1^{-1} = 1 / \mathrm{tr}(\mathcal{C}_T(B))$ holds with equality.
- **Lean declarations (`Papers/arxiv_2002_04262/ControllabilityObjective.lean`)**:
  - `exists_controllable_fin_one_trace_inv_eq_div_trace`: constructs a controllable $1$-dimensional system ($n = 1$, $A = (0)$, $B = (1)$, $T = 1$) where $\mathcal{C}_1(B)$ is positive definite and $\mathrm{tr}(\mathcal{C}_1^{-1}(B)) = 1 / \mathrm{tr}(\mathcal{C}_1(B))$.
  - `card_sq_div_trace_le_trace_inv_ctsControllabilityGramian`: proves $|n|^2 / \mathrm{tr}(\mathcal{C}_T(B)) \le \mathrm{tr}(\mathcal{C}_T^{-1}(B))$ for every nonempty finite state type $n$.
  - `card_div_trace_lt_trace_inv_ctsControllabilityGramian`: proves the strict inequality $|n| / \mathrm{tr}(\mathcal{C}_T(B)) < \mathrm{tr}(\mathcal{C}_T^{-1}(B))$ under the explicit hypothesis $2 \le |n|$.

### 2. Missing exponent $2$ in the partial Frobenius norm decomposition `(17)`

- **Source location**: Section III-B, equation `(17)` (`bare_jrnl.tex`, line 985, `arXiv:2002.04262v1`).
- **Source statement**:
  $$\|X\|_F^2 = \|X\|_{\Gamma_{<0}(B)}^2 + \|X\|_{\Gamma_{[0,1]}(B)} + \|X\|_{\Gamma_{>1}(B)}^2.$$
- **Formalization note**: The middle term $\|X\|_{\Gamma_{[0,1]}(B)}$ typographically omits the exponent $2$; the squared term $\|X\|_{\Gamma_{[0,1]}(B)}^2$ is used immediately afterward on lines 1002–1003 in the proof of Theorem 4.
- **Lean declaration (`Papers/arxiv_2002_04262/SparseBoxProjection.lean`)**:
  - `frobenius_norm_sq_eq_neg_add_unit_add_gtOne`: proves the exact decomposition $\|X\|_F^2 = \|X\|_{\Gamma_{<0}(B)}^2 + \|X\|_{\Gamma_{[0,1]}(B)}^2 + \|X\|_{\Gamma_{>1}(B)}^2$.

## Source & Attribution

- **Title**: *Controllability maximization of large-scale systems using projected gradient method*
- **Author(s)**: Kazuhiro Sato, Akiko Takeda
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2002.04262 (`arXiv:2002.04262v1`); arXiv math.OC (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This formalization covers all theoretical definitions, lemmas, propositions, remarks, algorithms, and main theorems in Sections I–III (together with the theoretical full-support optimality property for Problem 2 noted in Section IV) of `arXiv:2002.04262v1` in Lean 4 (`v4.36.0`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Continuous-time controllability Gramian and objective properties (Sections I–II, IV)**:
  - Characterization of controllability via positive definiteness of $\mathcal{C}_T(B) = \int_0^T e^{A(T - t)} B B^\top e^{A^\top(T - t)}\,dt$ and minimum-energy steering $x_T^\top \mathcal{C}_T^{-1}(B) x_T$.
  - Rayleigh–Ritz eigenvalue bounds and the sharp trace-inverse lower bound $\mathrm{tr}(\mathcal{C}_T^{-1}(B)) \ge n^2 / \mathrm{tr}(\mathcal{C}_T(B))$ (strict for $n \ge 2$).
  - Unboundedness below of minimizing $h(B) = -\mathrm{tr}(\mathcal{C}_T(B))$ over $\|B\|_0 \le s$ without box constraints, motivating Problems 1 and 2, plus positive box-scaling invariance, non-convexity under $\ell^1$ norm relaxation, monotonicity of the optimal value in the sparsity budget $s$, and strict optimality of the all-ones matrix in Problem 2 for Metzler systems when $s \ge nm$.
  - Smoothness, gradient formula $\nabla h(B) = -2 \left(\int_0^T e^{A^\top(T - t)} e^{A(T - t)}\,dt\right) B$, strict concavity on $T > 0$, global Lipschitz constant $L(A, T) = 2 \int_0^T \|\exp(A(T - t))\|_F^2\,dt$ of $\nabla h$, and entrywise monotonicity for Metzler matrices $A$.
- **Exact projections onto sparse box constraints (Section III-A & III-B)**:
  - Decomposition of $Z_s \cap W$ and $Z_s \cap W_{[0,1]}$ into finite unions of convex polyhedra.
  - Closed-form projection identities $\mathrm{P}_{Z_s \cap W} = \mathrm{P}_W \circ \mathrm{P}_{Z_s}$ and $\mathrm{P}_{Z_s \cap W_{[0,1]}} = \mathrm{P}_{\le 1} \circ \mathrm{P}_{Z_s} \circ \mathrm{P}_{\ge 0}$, together with explicit counterexamples showing that $\mathrm{P}_W \circ \mathrm{P}_{Z_s} \ne \mathrm{P}_{Z_s} \circ \mathrm{P}_W$ and $\mathrm{P}_{Z_s \cap W_{[0,1]}} \ne \mathrm{P}_{\ge 0} \circ \mathrm{P}_{Z_s} \circ \mathrm{P}_{\le 1}$.
- **Kurdyka–Łojasiewicz exponent $1/2$ and Algorithm 1 convergence (Section III)**:
  - Proof that $I_{Z_s \cap W} + h$ and $I_{Z_s \cap W_{[0,1]}} + h$ satisfy the subdifferential Kurdyka–Łojasiewicz inequality with exponent $\theta = 1/2$ at every feasible point, established via a general finite polyhedral union + self-adjoint quadratic KL theorem (`PaperLib.Optimization.VariationalAnalysis.PolyhedralQuadraticKL`).
  - Global finite-length convergence and locally R-linear convergence of every sequence generated by Algorithm 1 with step parameter $t > L(A, T)$ to a stationary point, accompanied by an explicit non-degenerate witness on a $2 \times 1$ Metzler Laplacian system.

Section IV's numerical experiments (MATLAB `sprandn`/`sprand` sparse random and Watts–Strogatz networks, including the empirical rank observation in Remark 3) and Section V (Conclusion) are empirical or summary material outside the scope of the formal proofs.

## Module Overview

All formalization modules live under `namespace Papers.arxiv_2002_04262`:

- `Papers/arxiv_2002_04262/ControllabilityObjective.lean` — Continuous-time controllability Gramian, minimum-energy steering, Rayleigh–Ritz and trace-inverse bounds, objective $h(B) = -\mathrm{tr}(\mathcal{C}_T(B))$, gradient, strict concavity, global Lipschitz gradient constant $L(A, T)$, and Metzler monotonicity.
- `Papers/arxiv_2002_04262/SparseBoxProjection.lean` — Sparse ball $Z_s$, symmetric and nonnegative unit boxes $W, W_{[0,1]}$, compactness, finite polyhedral union decompositions, partial Frobenius norms, and exact projection composition theorems.
- `Papers/arxiv_2002_04262/ProjectedGradientConvergence.lean` — Problems 1 and 2, scaling, $\ell^1$ non-convexity, sparsity monotonicity, Metzler full-support optimality, KL exponent $1/2$, and abstract projected-gradient KL convergence.
- `Papers/arxiv_2002_04262/Algorithm1Convergence.lean` — Algorithm 1 (projected gradient iteration), composite closed-form update characterizations, global finite-length and locally R-linear convergence to stationary points, and a non-degenerate Metzler witness.
- `## Formalization Notes` — Formalization notes on minor statement discrepancies in `arXiv:2002.04262v1`.
