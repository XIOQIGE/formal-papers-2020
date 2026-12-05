# An MCMC Method for Uncertainty Set Generation via Operator-Theoretic Metrics

Lean 4 formalization of Anand Srinivasan and Naoya Takeishi, *An MCMC Method for Uncertainty Set Generation via Operator-Theoretic Metrics* (`arXiv:2006.03795v1`).

## Source & Attribution

- **Title**: *An MCMC Method for Uncertainty Set Generation via Operator-Theoretic Metrics*
- **Author(s)**: Anand Srinivasan, Naoya Takeishi
- **Copyright**: Copyright © 2020 Anand Srinivasan, Naoya Takeishi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.03795 (`arXiv:2006.03795v1`); DOI: https://doi.org/10.1109/CDC42340.2020.9304222; 2020 59th IEEE Conference on Decision and Control (CDC), 2020, pp. 2714-2719
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record formula discrepancies and statement clarifications identified during formalization of Anand Srinivasan and Naoya Takeishi, *An MCMC Method for Uncertainty Set Generation via Operator-Theoretic Metrics* (`arXiv:2006.03795v1`, `root.tex`).

### 1. Order-2 Trajectory Kernel in Section IV.F, Formulation 2 (`arXiv:2006.03795v1`, `root.tex` lines 363–375)

#### Note

In Section IV.F (Formulation 2, `root.tex` lines 363–375), the trajectory Hamiltonian is defined using the cosine-similarity pseudo-metric $d_k(X, X_0)$ from Section IV.B (`root.tex` line 271), and the $m = 2$ trajectory kernel is written (`root.tex` lines 371–374) as:
$$k^{2, T, \lambda}(X, X_0) = \sum_{i, j \in [1, T]} \det \begin{bmatrix} k(x_i, x_j) & k(x_i, x_{0,j}) \\ k(x_{0,i}, x_j) & k(x_{0,i}, x_{0,j}) \end{bmatrix}.$$
When $X_0 = X$, every $2 \times 2$ matrix in the sum has identical rows and identical columns:
$$\begin{bmatrix} k(x_i, x_j) & k(x_i, x_j) \\ k(x_i, x_j) & k(x_i, x_j) \end{bmatrix},$$
whose determinant vanishes identically for every pair $(i, j)$ and every trajectory $X$. Consequently, $k^{2, T, \lambda}(X, X) = 0$ identically for all trajectories $X$, so the denominator $k(X, X)\,k(X_0, X_0)$ in $d_k(X, X_0) = \sqrt{1 - k(X, X_0)^2 / (k(X, X)\,k(X_0, X_0))}$ vanishes identically and Cauchy–Schwarz ($k(X, X_0)^2 \le k(X, X)\,k(X_0, X_0)$) fails whenever $k^{2, T, \lambda}(X, X_0) \ne 0$.

#### Lean Counterexample

In `Papers/arxiv_2006_03795/TrajectoryKernelAndExamples.lean`:

- `Papers.arxiv_2006_03795.paperTrajKernel2_self_eq_zero` proves `paperTrajKernel2 k X X = 0` for every trajectory $X : \mathrm{Fin}\,T \to (\mathrm{Fin}\,d \to \mathbb{R})$ and every kernel $k$.
- `Papers.arxiv_2006_03795.paperTrajKernel2_counterexample` constructs the concrete length-$1$ trajectories $X_0 = (1, 0)$ and $X_{0,0} = (0, 1)$ in $\mathbb{R}^2$ under the standard Euclidean inner-product kernel $k(x, y) = \langle x, y \rangle$, where `paperTrajKernel2 k X X₀ = 1` while `paperTrajKernel2 k X X = 0` and `paperTrajKernel2 k X₀ X₀ = 0`, violating Cauchy–Schwarz (`1 ^ 2 > 0 * 0`) and making the normalization denominator vanish.

#### Amended Formulation

Consistent with Formulation 1 (Eq. (10), `root.tex` lines 353–359) and the Binet–Cauchy trajectory kernels of Vishwanathan *et al.* (2004) and Ishikawa *et al.* (2018), the order-$m$ trajectory kernel is the trace of the $m$-th exterior power (`Matrix.compound m`) of the $T \times T$ trajectory cross-Gram matrix $G_{\mathrm{traj}}(X, X_0)_{i, j} = e^{-\lambda (i + j)/2} k(x_i, x_{0, j})$ (`Papers.arxiv_2006_03795.bcTrajKernel`), which for $m = 2, \lambda = 0$ sums the principal minors
$$\sum_{\{i, j\} \subseteq [T],\, |\{i, j\}| = 2} \det \begin{bmatrix} k(x_i, x_{0,i}) & k(x_i, x_{0,j}) \\ k(x_j, x_{0,i}) & k(x_j, x_{0,j}) \end{bmatrix}$$
(`Papers.arxiv_2006_03795.bcTrajKernel_two_zero_eq_sum_det`). For any feature-map kernel $k(x, y) = \langle \Phi(x), \Phi(y) \rangle$, `bcTrajKernel_symm`, `bcTrajKernel_self_nonneg`, and `bcTrajKernel_sq_le` prove symmetry, self-kernel nonnegativity, and the Cauchy–Schwarz inequality $k_{\mathrm{BC}}^{m, T, \lambda}(X, X_0)^2 \le k_{\mathrm{BC}}^{m, T, \lambda}(X, X)\,k_{\mathrm{BC}}^{m, T, \lambda}(X_0, X_0)$.

### 2. Infinite-Horizon Convergence Boundary and Gelfand Decay Bound in Section IV.A (`arXiv:2006.03795v1`, Eqs. (5)–(6), `root.tex` lines 245–265)

#### Note

Three details in the Section IV.A convergence discussion are clarified in the formalization:

1. **Undiscounted boundary $\rho(K) = 1$ (`root.tex` line 249):** The text states that the undiscounted kernel in Eq. (5) converges as $T \to \infty$ for semi-stable operators with $\rho(\mathcal{K}) \le 1$. On the boundary $\rho(K) = 1$, however, the identity operator $K = I_d$ ($d \ge 1$) has constant summands $(I_d^t)^{\mathsf{T}} I_d^t = I_d$, so the undiscounted degree-$1$ kernel grows linearly as $k_K^{1, T, 0}(I_d, I_d) = T \cdot d \to +\infty$. Strict stability $\rho(K) < 1$ (or positive discounting $\lambda > 0$) is needed for convergence.
2. **Intermediate Gelfand inequality (`root.tex` line 262):** The convergence sketch writes $\|e^{-\lambda t/2} K^t\|_F = e^{-\lambda t/2}\|K^t\|_F < e^{-\lambda t/2}\rho(K)^t$. The strict bound $\|K^t\|_F < \rho(K)^t$ does not hold in general (for instance, $\|I_d^t\|_F = \sqrt{d} \ge 1 = \rho(I_d)^t$ and $\rho(K) \le \|K\|_F$ in general). Gelfand's spectral radius formula instead provides $\|K^t\|_F^{1/t} \to \rho(K)$, so for any $r > \rho(K)$ there exists $C > 0$ with $\|K^t\|_F \le C r^t$ for all $t \in \mathbb{N}$; choosing $\rho(K) < r < e^{\lambda/2}$ yields geometric decay $\|e^{-\lambda t/2} K^t\|_F \le C q^t$ with $q = e^{-\lambda/2} r \in [0, 1)$.
3. **Nilpotent guard $\rho(K) = 0$ (`root.tex` line 264):** The threshold $\lambda > 2 \log \rho(K)$ presupposes $\rho(K) > 0$. When $\rho(K) = 0$, the series converges for every $\lambda \in \mathbb{R}$ because $\rho(K) = 0 < e^{\lambda/2}$.

#### Lean Formalization

In `Papers/arxiv_2006_03795/InfiniteHorizonConvergence.lean`:

- `Papers.arxiv_2006_03795.matrixSpectralRadius_one`, `koopmanKernel_one_zero_one`, and `tendsto_koopmanKernel_one_zero_one_atTop` prove $\rho(I_d) = 1$ and $k_K^{1, T, 0}(I_d, I_d) = T \cdot d \to +\infty$ for $d \ge 1$, while `infKoopmanKernel_one_pos_one` evaluates the limit $d / (1 - e^{-\lambda})$ for any $\lambda > 0$.
- `Papers.arxiv_2006_03795.matrixSpectralRadius_le_frobeniusNorm`, `tendsto_frobeniusNorm_pow_one_div`, `exists_frobeniusNorm_pow_le`, and `exists_discounted_pow_geom_bound` establish the rigorous Gelfand geometric decay bound under the unified condition `matrixSpectralRadius K = 0 ∨ 2 * Real.log (matrixSpectralRadius K) < lambda` (equivalent to $\rho(K) < e^{\lambda/2}$ by `matrixSpectralRadius_lt_exp_half_iff`).
- `Papers.arxiv_2006_03795.summable_koopmanGramTerm` and `tendsto_koopmanKernel` prove absolute summability and full convergence of Eq. (6) as $T \to \infty$ for all $\lambda \in \mathbb{R}$ meeting this threshold.

### 3. Reflective Leapfrog Step-Size Preservation and Momentum Updates in Section IV.E, Algorithm 1 (`arXiv:2006.03795v1`, `root.tex` lines 321–343)

#### Note

In Algorithm 1 (`BoundedLeapfrog`, `root.tex` lines 321–331), the inner `while` loop updates `K, R, \epsilon ← Step(K, R, \epsilon, f, a, b)`, where `Step` (`root.tex` line 341) returns remaining step size `0` once the step completes inside $[a, b]$. Reusing the same variable $\epsilon$ for both the fixed leapfrog step size and the remaining sub-step time overwrites $\epsilon$ with `0` after the first outer iteration, leaving subsequent iterations `i = 2, ..., L` and the closing half-momentum update (`root.tex` line 329) with step size `0`. In addition, the outer `for i ← 1 to L` loop omits the momentum updates between consecutive reflective position steps.

#### Lean Formalization

In `Papers/arxiv_2006_03795/ReflectiveHMC.lean`, the formalization keeps the outer step size $\epsilon$ separate from the inner remaining drift time (`Papers.arxiv_2006_03795.reflectiveStep` and `reflectiveDrift`), and defines `boundedLeapfrog` as the $L$-fold iterate of `boundedLeapfrogStep`, where each iteration performs a half-momentum kick, reflective position drift over the full step $\epsilon$, and a closing half-momentum kick. This matches standard Störmer–Verlet leapfrog in the interior (`boundedLeapfrogStep_eq_interior`, `boundedLeapfrogStep_eq_leapfrogStep_of_interior`) and satisfies specular time-reversal involutivity across boundary bounces (`reflectiveStep_boundary_involutive`).

### 4. Perron–Frobenius Pushforward Variable and Eq. (2) Cross-Covariance Ordering in Section III.B (`arXiv:2006.03795v1`, Eqs. (1)–(3), `root.tex` lines 188–208 and 517)

#### Note

Two notational conventions in Section III.B are clarified in the formalization:

1. **Perron–Frobenius pushforward density (`root.tex` line 192):** The inline display writes $p^+(x) = \mathcal{P}p(x) = \int_\Omega p(y \mid x)\,p(x)\,\mathrm{d}\mu(x)$, reusing $x$ as both the output state and the integration variable. The intended right-adjoint pushforward at next state $y$ is $p^+(y) = (\mathcal{P}p)(y) = \int_\Omega p(y \mid x)\,p(x)\,\mathrm{d}\mu(x)$.
2. **Cross-covariance ordering in Eq. (2) vs. Section V.B (`root.tex` lines 200–207 and 517):** Line 200 defines $\mathcal{C}_{XY} := \mathbb{E}_{XY}[\Phi(X) \otimes \Phi(Y)]$ and Eq. (2) writes $\mathcal{K} \simeq C_{XY}(C_{XX} + \epsilon \mathcal{I})^{-1}$, while Section V.B (`root.tex` line 517) computes the Koopman matrix as $K = Y X^{\mathsf{T}} (X X^{\mathsf{T}})^\dagger$. Under column-vector observables $\Phi(F(x)) = K \Phi(x)$, the future-past cross-covariance satisfies $C_{YX} = K C_{XX}$, whereas $C_{XY} = C_{XX} K^{\mathsf{T}}$.

#### Lean Formalization

In `Papers/arxiv_2006_03795/TransferOperators.lean`:

- `Papers.arxiv_2006_03795.perronFrobeniusMat` defines `(perronFrobeniusMat P ρ) y = ∑ x, P x y * ρ x`, proving exact bilinear duality with `stochasticKoopmanMat` (`sum_mul_stochasticKoopmanMat_eq_sum_perronFrobeniusMat_mul`) and total-mass conservation (`sum_perronFrobeniusMat`).
- `Papers.arxiv_2006_03795.crossCovMat_future_past_eq_mul` and `crossCovMat_past_future_eq_mul_transpose` prove $C_{YX} = K C_{XX}$ and $C_{XY} = C_{XX} K^{\mathsf{T}}$, and `dmdKoopmanEst_eq_of_linear_observable` and `dmdKoopmanEst_zero_eq_of_linear_observable` apply `dmdKoopmanEst` to $C_{YX}$ in agreement with `root.tex` line 517.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2006_03795` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external axioms or unproven conjecture hypotheses.

The formalization covers the operator-theoretic definitions, kernel and pseudo-metric properties, infinite-horizon convergence theory, Hamiltonian Monte Carlo (HMC) and reflective HMC integrators, trajectory kernels, and analytical properties of the 2D LTI and Duffing oscillator test systems from `arXiv:2006.03795v1` (`root.tex`). Empirical Monte Carlo sample scatter plots (Figures 1–3) are represented by exact theorems proving the underlying dynamical classification, perturbation sensitivity, equilibrium structure, and Lyapunov energy dissipation laws rather than numerical pseudo-random trajectories.

## Module Overview

| Module | Paper Section | Key Formalized Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2006_03795.TransferOperators` | Section III.A–III.C (Eq. (1), Eqs. (2)–(4)) | Deterministic Koopman composition operator (`koopmanEval`, `koopmanLin`), eigenfunction iteration, finite-state stochastic Koopman & Perron–Frobenius duality (`stochasticKoopmanMat`, `perronFrobeniusMat`), Tikhonov-regularized cross-covariance DMD/EDMD estimators (`dmdKoopmanEst`, `dmdPerronFrobeniusEst`), Frobenius trace kernel (`traceKernel`), and Perron–Frobenius Binet–Cauchy kernel (`pfBinetCauchyKernel`). |
| `Papers.arxiv_2006_03795.KoopmanKernel` | Section IV.A (Eqs. (5)–(6)) & Section IV.F Formulation 1 (Eq. (10)) | Discounted and undiscounted finite-horizon Koopman Gram matrices and exterior-power compound trace kernels (`koopmanGram`, `koopmanKernel`, `undiscountedKoopmanKernel`), principal-minor expansion (`koopmanKernel_eq_sum_principalMinor`), stacked observability factorization (`obsBlockMatrix`, `koopmanKernel_eq_compound_inner`), Cauchy–Schwarz (`koopmanKernel_sq_le`), and strict self-kernel positivity (`one_le_koopmanKernel_self`). |
| `Papers.arxiv_2006_03795.InfiniteHorizonConvergence` | Section IV.A (Eqs. (5)–(6) as $T \to \infty$) | Matrix spectral radius (`matrixSpectralRadius`), Gelfand asymptotic power decay (`tendsto_frobeniusNorm_pow_one_div`), convergence of `koopmanGram` and `koopmanKernel` as $T \to \infty$ for $\lambda > 2 \log \rho(K)$ (`tendsto_koopmanGram`, `tendsto_koopmanKernel`), inherited Cauchy–Schwarz and lower bounds, and divergence at $\lambda = 0$, $\rho(K) = 1$ (`tendsto_koopmanKernel_one_zero_one_atTop`). |
| `Papers.arxiv_2006_03795.KernelPseudoMetric` | Section IV.B (Eq. (7)) | Cosine-similarity kernel pseudo-metric (`kernelPseudoMetric`), triangle inequality via orthogonal rank-1 projectors (`kernelPseudoMetric_triangle`), kernel-metric uncertainty sets (`uncertaintySet`), kernel likelihoods (`kernelLikelihood`), Beta and truncated exponential distance densities (`betaDistanceDensity`, `truncExpDistanceDensity`), and exactness of von Neumann rejection sampling (`rejectionAcceptedLaw_kernelLikelihood_eq_rejectionTargetMeasure`). |
| `Papers.arxiv_2006_03795.HamiltonianMonteCarlo` | Section IV.C (Eqs. (8)–(9)) & Section IV.D | Euclidean-Frobenius isometric equivalence (`matEuclideanEquiv`), Koopman potential and separable Hamiltonian (`koopmanPotential`, `koopmanHamiltonian`), global finiteness and continuity for truncated exponential distance densities (`continuous_koopmanPotential_truncExp`), reversibility and target-posterior invariance (`invariant_koopmanHmcKernel_likelihood`), zero-potential free-drift HMC (`leapfrogTrajectory_zero_grad`, `invariant_zeroPotential_hmcKernel`), and parallel independent chains (`parallelChainKernel`). |
| `Papers.arxiv_2006_03795.ReflectiveHMC` | Section IV.E & Algorithm 1 | Orthogonal hyperplane momentum reflection (`reflectMomentum`), involutivity and Koopman Hamiltonian preservation (`koopmanHamiltonian_reflectMomentum`), boundary-hit existence via the intermediate value theorem (`exists_boundary_hit_upper`, `exists_boundary_hit_lower`), `reflectiveStep` and `boundedLeapfrog` (Algorithm 1), time-reversal involution across specular bounces (`reflectiveStep_boundary_involutive`), and spectral radius constraint sets (`spectralConstraintSet`). |
| `Papers.arxiv_2006_03795.TrajectoryKernelAndExamples` | Section IV.F Formulation 2 & Section V (Eq. (11), Eq. (12)) | Diagonal vanishing of the literal order-2 trajectory kernel (`paperTrajKernel2_self_eq_zero`, `paperTrajKernel2_counterexample`), repaired Binet–Cauchy trajectory kernel (`bcTrajKernel`, `bcTrajKernel_sq_le`), 2D LTI matrix exponential discretization and center vs. spiral sensitivity (`ltiDiscretize`, `tendsto_kernelPseudoMetric_traceKernel_spiralMat2D`), and unforced Duffing oscillator equilibria and Lyapunov energy dissipation (`duffingField`, `duffingEnergy`, `hasDerivAt_duffingEnergy`). |
