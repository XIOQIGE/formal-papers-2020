# Hierarchical Low-Rank Approximation of Regularized Wasserstein Distance

Lean 4 formalization of Mohammad Motamed, *Hierarchical Low-Rank Approximation of Regularized Wasserstein Distance* (`arXiv:2004.12511v1`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `Fast_Sink.tex` of version `arXiv:2004.12511v1` (*Hierarchical Low-Rank Approximation of Regularized Wasserstein Distance*, Mohammad Motamed).

### 1. Asymptotic Smoothness Constants for the Weighted $p = 2$ Gaussian Kernel and Intermediate Gaussian Bound

- **Source location**: Section 3.1, Eq. (15) (`Fast_Sink.tex`, `arXiv:2004.12511v1`, lines 897–899, 921–924, and 929–930).
- **Statement in source**:
  1. For $p = 2$, the paper states that the asymptotic smoothness bound Eq. (15) holds for both $\kappa(x, y) = \exp(-\lambda(x - y)^2)$ and $\hat{\kappa}(x, y) = (x - y)^2 \exp(-\lambda(x - y)^2)$ with constants $c_0 = 1$, $\alpha = 2$, $\beta = 0$, and $s = 0$ (lines 897–899 and 929–930).
  2. In the derivation for $\kappa(x, y)$ (line 923), the intermediate inequality $\exp(-z^2 / 2) \le |z|^{-m}$ is used for $z = \sqrt{\lambda}(x - y) \neq 0$ and $m \in \mathbb{N}$.
- **Note**:
  1. While the resulting bound $|\partial_x^m \exp(-\lambda(x - y)^2)| \le 2^m m! |x - y|^{-m}$ for $\kappa$ is true for all $\lambda \ge 0$, $x \neq y$, and $m \in \mathbb{N}$ (proved directly via Cauchy's integral estimate on the circle $|w - x| = |x - y| / 2$), the intermediate inequality $\exp(-z^2/2) \le |z|^{-m}$ fails for $m \ge 3$ (for example, at $m = 4$ and $z = 2$, $|z|^{-4} = 1/16 < e^{-2}$).
  2. Because $\hat{\kappa}(x, y) = \lambda^{-1} (\sqrt{\lambda}(x - y))^2 \exp(-(\sqrt{\lambda}(x - y))^2)$ scales as $\lambda^{-1}$ (or carries spatial dimension $|x - y|^2$), the unweighted constant $c_0 = 1$ with $s = 0$ cannot hold uniformly over $\lambda > 0$. At $\lambda = 1/8$, $x = 2$, $y = 0$, and $m = 1$,
     $$|\partial_x \hat{\kappa}(2, 0)| = 2 e^{-1/2} > 1 = 1 \cdot 1! \cdot 2^1 \cdot 1^0 \cdot |2 - 0|^{-1}.$$
- **Formalized counterexamples and amended bounds** (`Papers/arxiv_2004_12511/AsymptoticSmoothness.lean`):
  - Counterexamples: `not_exp_neg_half_sq_le_abs_inv_pow` ($m = 4$, $z = 2$) and `not_isAsymptoticallySmoothWith_gaussianWeightedKernel_unit` ($\lambda = 1/8$, $x = 2$, $y = 0$, $m = 1$).
  - Proved exact bound for $\kappa$: `isAsymptoticallySmoothWith_gaussianKernel` ($c_0 = 1, \alpha = 2, \beta = 0, s = 0$ for all $\lambda \ge 0$).
  - Amended bounds for $\hat{\kappa}$:
    - `isAsymptoticallySmoothWith_gaussianWeightedKernel_s_zero`: $c_0 = 9 / (e \lambda)$, $\alpha = 2$, $\beta = 0$, $s = 0$ for all $\lambda > 0$ (which recovers $c_0 = 1$ whenever $\lambda \ge 9 / e$, including $\lambda = 50$ used in Section 4, proved in `isAsymptoticallySmoothWith_gaussianWeightedKernel_unit_of_ge`).
    - `isAsymptoticallySmoothWith_gaussianWeightedKernel_s_neg_two`: $c_0 = 9 / 4$, $\alpha = 2$, $\beta = 0$, $s = -2$ uniformly for all $\lambda \ge 0$.

### 2. Factor of $2$ in the Chebyshev Nodal Polynomial and Pointwise Interpolation Error Bounds

- **Source location**: Section 3.2.3, Eqs. (15) and (26) (`Fast_Sink.tex`, `arXiv:2004.12511v1`, lines 1488–1489, 1502–1504, and 1532–1534).
- **Statement in source**:
  For $r \ge 1$ Chebyshev interpolation nodes $\{\hat{x}_k\}_{k=1}^r$ on $[a, b] = [\min_{i \in \tau} x_i, \max_{i \in \tau} x_i]$ with $\mathrm{diam}(\tau) = b - a$, the paper states
  $$\omega(x) = \prod_{k=1}^r (x - \hat{x}_k) \le \left(\frac{\mathrm{diam}(\tau)}{4}\right)^r$$
  and deduces the pointwise error bound
  $$|\kappa(x, y) - \kappa^{(r)}(x, y)| \le c_0 \, r^\beta \, \mathrm{dist}(\tau, \sigma)^{-s} \left(\frac{\alpha}{4} \eta\right)^r.$$
- **Note**:
  Because the $r$-th Chebyshev polynomial $T_r$ has leading coefficient $2^{r-1}$ (for $r \ge 1$), the monic Chebyshev nodal polynomial on $[a, b]$ satisfies
  $$\omega(x) = 2 \left(\frac{b - a}{4}\right)^r T_r\!\left(\frac{2x - (a + b)}{b - a}\right),$$
  whose maximum modulus on $[a, b]$ is $2 (\mathrm{diam}(\tau)/4)^r$ (attained at $x = b$). Moreover, by Chebyshev's extremal property for monic polynomials of degree $r$, no choice of $r \ge 1$ real interpolation nodes can achieve a uniform bound below $2 (\mathrm{diam}(\tau)/4)^r$ when $a < b$. Consequently, the pointwise interpolation error can exceed the unmultiplied bound by up to a factor of $2$: for the asymptotically smooth kernel $\kappa(x, y) = (y - x)^{-1}$ (which satisfies Eq. (15) with $c_0 = 1, \alpha = 1, \beta = 0, s = 1$), on $[a, b] = [0, 1]$, $y = 2$, and $r = 1$ ($\hat{x}_1 = 1/2$, $\eta = 1$),
  $$|\kappa(1, 2) - \kappa^{(1)}(1, 2)| = \left|1 - \frac{2}{3}\right| = \frac{1}{3} > \frac{1}{4} = 1 \cdot 1^0 \cdot 1^{-1} \cdot \left(\frac{1}{4} \cdot 1\right)^1.$$
- **Formalized counterexamples and amended bounds** (`Papers/arxiv_2004_12511/HierarchicalApprox.lean`):
  - Counterexamples: `eval_nodalPoly_affineChebyshevZeroNode_right` (exact value $2((b-a)/4)^r$ at $x = b$), `exists_mem_Icc_abs_nodalPoly_ge_two_mul` (lower bound $2((b-a)/4)^r$ for arbitrary real nodes), and `exists_asymptoticallySmooth_interpError_gt_paper_bound` (kernel $(y - x)^{-1}$ at $x = 1, y = 2, r = 1$).
  - Repaired sharp bounds: `abs_eval_nodalPoly_affineChebyshevZeroNode_le` ($|\omega(x)| \le 2 (\mathrm{diam}(\tau)/4)^r$) and `abs_kernel_sub_chebyshevKernelApprox_le` ($|\kappa(x, y) - \kappa^{(r)}(x, y)| \le 2 c_0 r^\beta \mathrm{dist}(\tau, \sigma)^{-s} (\frac{\alpha}{4}\eta)^r$). The exponential convergence factor $(\frac{\alpha}{4}\eta)^r$, admissibility threshold $\eta < 4/\alpha$, and logarithmic local-rank scaling $r = \mathcal{O}(\log n_k)$ remain unaffected (with $c$ replaced by $2c$ in Eq. (26)).

### 3. Strict Positivity of Marginals for Sinkhorn Diagonal Scaling and Iteration Convergence

- **Source location**: Section 2.1 (`Fast_Sink.tex`, `arXiv:2004.12511v1`, lines 231–234) and Section 2.2, Eqs. (8)–(13) (`Fast_Sink.tex`, lines 575–628).
- **Statement in source**:
  Probability vectors $\mathbf{f}, \mathbf{g}$ are taken in the closed probability simplex $\Sigma_n = \{ \mathbf{f} \in \mathbb{R}_+^n : \mathbf{f}^\top \mathbf{1}_n = 1 \}$, which permits zero entries. Eqs. (8)–(11) then write the regularized optimal plan $P_\lambda$ as a positive diagonal scaling $P_\lambda = \mathrm{diag}(\mathbf{u}) Q \mathrm{diag}(\mathbf{v})$ with $\mathbf{u}_i = \exp(\lambda \hat{\mathbf{f}}_i) > 0$, $\mathbf{v}_j = \exp(\lambda \hat{\mathbf{g}}_j) > 0$, and Eqs. (12)–(13) solve the nonlinear scaling system via Sinkhorn's iterative entrywise divisions.
- **Note**:
  Because every entry of the Gibbs kernel $Q_{ij} = \exp(-\lambda C_{ij})$ is strictly positive, any strictly positive diagonal scaling $\mathrm{diag}(\mathbf{u}) Q \mathrm{diag}(\mathbf{v})$ over nonempty finite index sets has strictly positive row and column sums. Consequently, no strictly positive scaling pair $(\mathbf{u}, \mathbf{v})$ can achieve a boundary marginal with $f_i = 0$ or $g_j = 0$ (and the Lagrangian derivative $\lambda^{-1}\log P_{ij}$ and Sinkhorn divisions are likewise singular when a marginal vanishes). The existence, uniqueness, and $\lambda \to \infty$ / $\lambda \to 0^+$ limit theorems for $P_\lambda$ (Eqs. (4)–(7)) hold over all of $\Sigma_n$, while the positive diagonal scaling and Sinkhorn iteration convergence theorems (Eqs. (8)–(13)) require strictly positive marginals ($\forall i, f_i > 0$ and $\forall j, g_j > 0$).
- **Formalized witnesses and guarded theorems** (`Papers/arxiv_2004_12511/OptimalTransport.lean`):
  - Boundary witnesses: `pos_marginals_of_pos_scaling` and `not_exists_pos_scaling_boundary_simplex` (showing no positive scaling exists for $\mathbf{f} = (1, 0), \mathbf{g} = (1/2, 1/2) \in \Sigma_2$).
  - Guarded scaling and convergence theorems: `exists_pos_scaling_regOptimalPlan`, `tendsto_sinkhornPlan_regOptimalPlan`, and `tendsto_sinkhornStoppingResidual_zero`.

### 4. Cluster Bounding-Interval Separation and Non-Degenerate Interpolation Intervals

- **Source location**: Section 3.2.3, Eq. (22) (`Fast_Sink.tex`, `arXiv:2004.12511v1`, lines 1494–1499).
- **Statement in source**:
  For clusters $\tau, \sigma$, the error derivation states that for every $x \in [\min_{i \in \tau} x_i, \max_{i \in \tau} x_i]$ and $y \in [\min_{j \in \sigma} y_j, \max_{j \in \sigma} y_j]$, $|x - y| \ge \mathrm{dist}(\tau, \sigma)$, and interpolates on affine Chebyshev nodes in $[\min_{i \in \tau} x_i, \max_{i \in \tau} x_i]$.
- **Note**:
  Without assuming that the cluster bounding intervals are disjoint (as holds automatically for contiguous 1D tree partitions) or that the admissibility ratio satisfies $\eta(\tau, \sigma) < 2$, positive separation $\mathrm{dist}(\tau, \sigma) > 0$ alone allows interleaved clusters where a point $y_j$ ($j \in \sigma$) lies inside $[\min_{i \in \tau} x_i, \max_{i \in \tau} x_i]$. For example, on $x = (0, 2, 4)$ with $\tau = \{0, 2\}$ and $\sigma = \{1\}$, $\mathrm{dist}(\tau, \sigma) = 2 > 0$ and $\eta(\tau, \sigma) = 2$, while $2 \in [0, 4]$ satisfies $|2 - x_1| = 0 < 2$. Assuming either disjoint bounding intervals or $\eta(\tau, \sigma) < 2$ guarantees $|a - y_j| \ge \mathrm{dist}(\tau, \sigma)$ for all $a \in [\min_{i \in \tau} x_i, \max_{i \in \tau} x_i]$ and $j \in \sigma$. In addition, defining distinct affine Chebyshev interpolation nodes on $[\min_{i \in \tau} x_i, \max_{i \in \tau} x_i]$ requires a non-degenerate cluster interval $\min_{i \in \tau} x_i < \max_{i \in \tau} x_i$.
- **Formalized witnesses and guarded theorems** (`Papers/arxiv_2004_12511/HierarchicalApprox.lean`):
  - Interleaved-cluster witness: `exists_interleaved_clusters_abs_sub_lt_clusterDist` ($x = (0, 2, 4)$, $\tau = \{0, 2\}$, $\sigma = \{1\}$).
  - Guarded distance and accuracy bounds: `clusterDist_le_abs_sub_of_separated`, `clusterDist_le_abs_sub_of_admissibilityRatio_lt_two`, `clusterDist_le_abs_sub_of_separated_or_admissibilityRatio_lt_two`, `abs_kernel_sub_hMatrix_le_of_admissible`, and `frobenius_norm_sub_hMatrix_le_of_optimalLocalRank`.

### 5. Standing Symmetry of One-Dimensional Cost Matrices in Algorithm 1

- **Source location**: Section 2.1 (`Fast_Sink.tex`, lines 350–361) and Section 3.3, Algorithm 1 (`Fast_Sink.tex`, lines 1704–1721).
- **Note**:
  Algorithm 1 calls the non-transposed matvec procedure `MVM1(Q_H, u)` in the $\mathbf{v}$-update rather than transposing $Q_{\mathrm{H}}$ (compare $Q^\top \mathbf{u}$ in Eq. (12)). This agrees with the exact Sinkhorn equations under the paper's standing assumption that the one-dimensional cost matrices $C^{(k)}$ are symmetric (e.g., the $L^p$ costs in Eq. (17)), which is made explicit as `hCsym : ∀ k, (C k)ᵀ = C k` in `algSinkhornOutput_exact_of_fixedPoint` (`Papers/arxiv_2004_12511/ComplexityAndAlgorithm.lean`).

## Source & Attribution

- **Title**: *Hierarchical Low-Rank Approximation of Regularized Wasserstein Distance*
- **Author(s)**: Mohammad Motamed
- **Copyright**: Copyright © 2020 Mohammad Motamed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.12511 (`arXiv:2004.12511v1`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, error estimates, complexity recurrences, algorithmic exactness results, and Section 4 sign-splitting loss comparisons are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Four local statement refinements and one standing-convention clarification in `arXiv:2004.12511v1` are documented with compiling witnesses in `## Formalization Notes`:
1. The weighted $p = 2$ Gaussian kernel $\hat{\kappa}(x, y) = (x - y)^2 \exp(-\lambda(x - y)^2)$ requires a $\lambda$-dependent leading constant $c_0 = 9 / (e \lambda)$ when $s = 0$ (or $s = -2$ uniformly in $\lambda \ge 0$), and the intermediate step $\exp(-z^2/2) \le |z|^{-m}$ fails for $m \ge 3$ (while the claimed bound for $\kappa(x, y) = \exp(-\lambda(x - y)^2)$ holds unconditionally).
2. The Chebyshev nodal polynomial bound $\max_{x \in [a, b]} |\prod_{k=1}^r (x - \hat{x}_k)| \le 2 (\mathrm{diam}(\tau)/4)^r$ carries a sharp factor of $2$, which propagates into the pointwise interpolation error bound and adaptive local rank formula (Eq. (26)) without changing the convergence rate $(\alpha \eta / 4)^r$ or admissibility threshold $\eta < 4/\alpha$.
3. The positive diagonal scaling characterization and Sinkhorn iteration convergence in Section 2.2 (Eqs. (8)–(13)) require strictly positive marginals ($\forall i, f_i > 0$ and $\forall j, g_j > 0$).
4. The bounding-interval distance estimate $|x - y| \ge \mathrm{dist}(\tau, \sigma)$ in Section 3.2.3 requires disjoint cluster bounding intervals or $\eta(\tau, \sigma) < 2$, together with non-degenerate cluster intervals $\min_{i \in \tau} x_i < \max_{i \in \tau} x_i$ for affine Chebyshev interpolation.
5. Algorithm 1's non-transposed `MVM1(Q_H, u)` call relies on symmetry of the one-dimensional cost matrices $C^{(k)}$ (`hCsym`).

Empirical numerical experiments, plots, and CPU timings in Section 4 (Figures 4–6) are outside the scope of formal proof; the signal model, sign-splitting normalization, and theoretical loss inequalities ($d_{\mathrm{W}} \le d_{\mathrm{S}}$ and $d_{\mathrm{W}}(\mathbf{f}, \mathbf{f}) = 0$) are formalized.

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2004_12511` across the six modules under `Papers/arxiv_2004_12511/`.

| Module | Source sections & items (`Fast_Sink.tex`, `arXiv:2004.12511v1`) | Main formalized content |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2004_12511/Basic.lean) | Sec. 2.1, Sec. 2.2 (Eqs. (8), (14)), Sec. 3.1 Definition 2 (Eq. (15)) | Probability simplex $\Sigma_n$, metric matrix cone $\mathcal{M}^{n \times n}$, entrywise exponential, Gibbs kernels $Q, \hat{Q}$, asymptotic smoothness predicates |
| [`OptimalTransport.lean`](Papers/arxiv_2004_12511/OptimalTransport.lean) | Sec. 2.1–2.2, Proposition 1, Eqs. (1)–(14) | Transport polytope, Kantorovich OT $T_C$, $p$-Wasserstein distance $W_p$, entropy $H(P)$, strict convexity & unique minimizer $P_\lambda$, regularization limits ($\lambda \to \infty$ max-entropy plan, $T_C^\lambda \to T_C$, $S_{p,\lambda} \to W_p$, and $\lambda \to 0^+$ limit $P_\lambda \to \mathbf{f}\mathbf{g}^\top$), Sinkhorn divergence $S_{p,\lambda} \ge W_p$, diagonal scaling characterization $P_\lambda = U Q V$, Lagrangian stationarity, $S_{p,\lambda} = (\mathbf{u}^\top \hat{Q} \mathbf{v})^{1/p}$, stopping residual, Sinkhorn iteration convergence, and boundary simplex witnesses |
| [`KroneckerDecomp.lean`](Papers/arxiv_2004_12511/KroneckerDecomp.lean) | Sec. 3.1 Definition 1, Assumption A1 (Eqs. (16)–(17)), Appendix Lemmas 1–2, Sec. 3.2.1 Propositions 2–3 (Eqs. (18)–(20)), Eq. (21) | All-ones Kronecker sum $A \oplus B$ and associativity, recursive $d$-fold Kronecker products/sums, entrywise exponential & Hadamard identities, separable $Q$ and $\hat{Q}$ representations, $L^p$ regular-grid decomposition, exact recursive Kronecker matvec algorithm, 1D matvec count $\tilde{n}_k = \prod_{i \neq k} n_i$, and Step 1 cost formulas |
| [`AsymptoticSmoothness.lean`](Papers/arxiv_2004_12511/AsymptoticSmoothness.lean) | Sec. 3.1 Definition 2 (Eq. (15)), Assumption A2, $L^p$ and $p = 2$ kernels | Physicists' Hermite derivative identity for Gaussian kernels, exact $p = 2$ Gaussian asymptotic smoothness $(c_0 = 1, \alpha = 2, \beta = 0, s = 0)$ via Cauchy's integral estimate, repaired weighted-Gaussian bounds ($s = 0$ and $s = -2$), general $L^p$ ($p \in [1, \infty)$) asymptotic smoothness for $\kappa_p$ and $\hat{\kappa}_p$, and compiling counterexamples for Item 1 of `## Formalization Notes` |
| [`HierarchicalApprox.lean`](Papers/arxiv_2004_12511/HierarchicalApprox.lean) | Sec. 3.2.2 (Parts I–III) & Sec. 3.2.3, Eqs. (22)–(26) | Cluster diameter/distance, admissibility, separation and $\eta < 2$ distance lower bounds with interleaved-cluster witness, barycentric Lagrange Chebyshev low-rank factorization $L R^\top$ of rank $\le r$, block partition & H-matrix assembly/matvec, local-interval Cauchy remainder, sharp monic Chebyshev nodal polynomial bound, compiling counterexamples for Item 2 of `## Formalization Notes`, repaired pointwise & end-to-end adaptive-rank global Frobenius error bounds, and local rank scaling $r = \mathcal{O}(\log n_k)$ |
| [`ComplexityAndAlgorithm.lean`](Papers/arxiv_2004_12511/ComplexityAndAlgorithm.lean) | Sec. 3.2.4 (Eqs. (27)–(28)), Sec. 3.3 (Algorithm 1), Sec. 4 (Eqs. (29)–(30)) | Concrete recursive quadtree matrix families $\mathcal{H}_q, \mathcal{N}_q, \mathcal{R}_q$ with exact matvec, closed forms for $W_{\mathcal{N}}(q)$ and exact/asymptotic $W_{\mathcal{H}}(q)$, adaptive-rank $\mathcal{O}(n_k \log^2 n_k)$, $\mathcal{O}(n \log^2 n)$ per-iteration, and $\mathcal{O}(n \log^3 n)$ overall complexity bounds, Algorithm 1 procedures `MVM1`/`MVM2` and exactness, three-pulse signal & sign-splitting loss bounds $d_{\mathrm{W}} \le d_{\mathrm{S}}$, and joint intended-domain witnesses |
