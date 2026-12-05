# Entropy-Regularized Optimal Transport on Multivariate Normal and $q$-Normal Distributions

Formalization in Lean 4 (`namespace Papers.arxiv_2012_10623`) of Qijun Tong and Kei Kobayashi, *Entropy-regularized optimal transport on multivariate normal and q-normal distributions* (`arXiv:2012.10623`, submitted 2020-12-19, updated 2021-03-09), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Formalization Notes

The notes below record five compiled-source mathematical discrepancies identified while formalizing Qijun Tong and Kei Kobayashi, *Entropy-regularized optimal transport on multivariate normal and $q$-normal distributions* (`arXiv:2012.10623`, 2021-03-09 revision, `paper_eng.tex`), together with the amended statements and verified counterexamples on genuine carriers under standard Lean axioms.

---

### 1. Theorem 3.3, Closed-Form Cost Formula (`paper_eng.tex:291-295`): Extra Factor of $\pi$

- **Source statement**: In Theorem 3.3, the closed-form display for $C_{\lambda}(P, Q)$ with $P = \mathcal{N}(\mu_1, \Sigma_1)$, $Q = \mathcal{N}(\mu_2, \Sigma_2)$, and regularization parameter $4\lambda$ contains the term $-2\lambda n \log(2\pi\lambda)$:
  $$C_{\lambda}(P, Q) = \|\mu_1 - \mu_2\|^2 + \mathrm{tr}\!\left(\Sigma_1 + \Sigma_2 - 2(\Sigma_1^{1/2}\Sigma_2\Sigma_1^{1/2} + \lambda^2 I)^{1/2}\right) - 2\lambda \log|(\Sigma_1^{1/2}\Sigma_2\Sigma_1^{1/2} + \lambda^2 I)^{1/2} - \lambda I| - 2\lambda n \log(2\pi\lambda) - 4\lambda n \log(2\pi) - 2\lambda n.$$
- **Note**: Substituting the optimal joint Gaussian $\mathcal{N}(\mu, \Sigma_{\mathrm{joint}})$ whose block determinant satisfies $\det \Sigma_{\mathrm{joint}} = (2\lambda)^n \det(\Sigma_\lambda^{\mathrm{sym}})$ into $\int \|x-y\|^2 d\pi - 4\lambda \mathrm{Ent}(\pi)$ yields $-2\lambda n \log(2\lambda)$ rather than $-2\lambda n \log(2\pi\lambda)$, an exact offset of $-2\lambda n \log \pi$. Notably, the relative-entropy display in Theorem 3.3 (`paper_eng.tex:299`) for $\tilde{C}_\lambda(P, Q)$ matches the corrected formula.
- **Amended formalization & counterexample (`GaussianEntropicOT.lean`)**:
  - Amended formula `gaussianEntropicClosedForm` proved equal to `entropicOTCost` in `entropicOTCost_multivariateGaussian`, and reconciled with the $\tilde{C}_\lambda$ display (`paper_eng.tex:299`) in `entropicTransportCost_multivariateGaussian`.
  - Exact offset `paperGaussianEntropicClosedForm_eq_sub` and counterexample `paperGaussianEntropicClosedForm_ne_counterexample` on `EuclideanSpace ℝ (Fin 1)` with $\lambda = 1$, $\mu_1 = \mu_2 = 0$, and $\Sigma_1 = \Sigma_2 = 1$.

---

### 2. Proof of Corollary 3.3.2 (`paper_eng.tex:532-541`): Log-Determinant Coefficient $-\lambda/2$ vs. $-2\lambda$

- **Source statement**: In the proof of Corollary 3.3.2, lines 532–540 write the variable spectral part of $C_{\lambda}(P, Q)$ as
  $$\sum_{i=1}^n \left(-2(\nu_i + \lambda^2)^{1/2} - \frac{\lambda}{2}\log\left\{(\nu_i + \lambda^2)^{1/2} - \lambda\right\}\right) + (\text{constant}),$$
  using coefficient $-\lambda/2$ (`paperCor1ConcaveProfile`) instead of the coefficient $-2\lambda$ from Theorem 3.3 (`paper_eng.tex:293`).
- **Note**: Because $\log\det\left((\Sigma_1^{1/2}\Sigma_2\Sigma_1^{1/2} + \lambda^2 I)^{1/2} - \lambda I\right)$ depends on the relative eigenbases of $\Sigma_1$ and $\Sigma_2$ even when the eigenvalues of $\Sigma_1$ and $\Sigma_2$ are fixed, replacing $-2\lambda$ by $-\lambda/2$ changes differences $C_\lambda(P, Q) - C_\lambda(P, Q')$ by $-\frac{3\lambda}{2}\log\left(\det \Sigma_\lambda^{\mathrm{sym}} / \det (\Sigma_\lambda^{\mathrm{sym}})'\right) \neq 0$. Both profiles (`cor1ConcaveProfile` and `paperCor1ConcaveProfile`) are strictly concave on $\mathbb{R}$, so the alignment extremality conclusion of Corollary 3.3.2 itself remains completely valid.
- **Amended formalization & counterexample (`MatrixLogMajorization.lean`, `GaussianEntropicOT.lean`)**:
  - Exact spectral decomposition `gaussianEntropicClosedForm_eq_sum_cor1ConcaveProfile`, concavity `concaveOn_cor1ConcaveProfile` and `concaveOn_paperCor1ConcaveProfile`, and alignment bounds `entropicOTCost_multivariateGaussian_aligned_bounds`.
  - Counterexample `paperCor1ConcaveProfile_sum_ne_counterexample` on `Fin 2` with $\lambda = 1$, $\mu_1 = \mu_2 = 0$, $\Sigma_1 = \mathrm{diag}(1, 4)$, $\Sigma_2 = \mathrm{diag}(1, 4)$, and $\Sigma_2' = \mathrm{diag}(4, 1)$.

---

### 3. Corollary 4.5.1 (`paper_eng.tex:662-665`): Missing Marginal Scale Factor

- **Source statement**: For $X = (X_1, X_2)^{\mathrm{T}} \sim \mathcal{N}_q(\mu, \Sigma)$ on $\mathbb{R}^n$ with $1 < q < 1 + \frac{2}{n+2}$ and block partition $\mu = (\mu_1, \mu_2)$, $\Sigma = \begin{pmatrix} \Sigma_{11} & \Sigma_{12} \\ \Sigma_{21} & \Sigma_{22} \end{pmatrix}$ ($\dim X_1 = p$), Corollary 4.5.1 states that $X_1 \sim \mathcal{N}_{1 + \frac{2(q-1)}{2 - (n-p)(q-1)}}(\mu_1, \Sigma_{11})$.
- **Note**: Converting $\mathcal{N}_q(\mu, \Sigma)$ via $q = 1 + \frac{2}{\nu + n}$ to a Student-$t$ distribution $t_\nu(\mu, \frac{\nu+n}{2\nu}\Sigma)$ (`paper_eng.tex:622-625`), marginalizing via Lemma 4.5 to $t_\nu(\mu_1, \frac{\nu+n}{2\nu}\Sigma_{11})$, and converting back from $p$-variate $t_\nu$ to $q'$-normal ($\nu + p$ in place of $\nu + n$) yields the scaled matrix
  $$\gamma_{\mathrm{marg}}\,\Sigma_{11}, \qquad \gamma_{\mathrm{marg}} = \frac{\nu + n}{\nu + p} = \frac{2}{2 - (n - p)(q - 1)},$$
  rather than unscaled $\Sigma_{11}$. When $p < n$ and $1 < q$, $\gamma_{\mathrm{marg}} > 1$.
- **Amended formalization & counterexample (`StudentTAndQNormal.lean`)**:
  - Repaired marginalization `qNormalMeasure_map_fst` and `qNormalMeasure_map_snd` using `qNormalMarginalParam` and `qNormalMarginalScaleFactor`.
  - Counterexample `qNormalMeasure_map_fst_ne_unscaled_counterexample` on `Fin 1 ⊕ Fin 1` ($n = 2$, $p = 1$) at $q = 5/4$, $\mu = 0$, $\Sigma = I_2$, proved by comparing `TauCeti.covMatrix`.

---

### 4. Theorem 4.6 (`paper_eng.tex:666-690`): Coupling Order $\tilde{q}$ and Joint Scale Factor

- **Source statement**: For $n$-variate $q$-normal marginals $P = \mathcal{N}_q(\mu_1, \Sigma_1)$ and $Q = \mathcal{N}_q(\mu_2, \Sigma_2)$ ($1 < q < 1 + \frac{2}{n+2}$), Theorem 4.6 sets $\tilde{q} = -\frac{2(q-1)}{2 - n(q-1)}$ and states that the optimal coupling of $\inf_{\pi \in \Pi(P, Q)} \int \|x-y\|^2 \pi(x, y)\,dx\,dy - 2\lambda S_{1 + \tilde{q}}(\pi)$ is
  $$\mathcal{N}_{1 - \tilde{q}}\left(\begin{pmatrix}\mu_1 \\ \mu_2\end{pmatrix}, \begin{pmatrix}\Sigma_1 & \Sigma_{\tilde{\lambda}} \\ \Sigma_{\tilde{\lambda}}^{\mathrm{T}} & \Sigma_2\end{pmatrix}\right).$$
- **Note**:
  1. For a $2n$-variate $(1 - \tilde{q})$-normal distribution to have $n$-variate $q$-normal marginals, Corollary 4.5.1 (with total dimension $2n$ and marginal dimension $n$) requires $1 + \frac{2(-\tilde{q})}{2 + n\tilde{q}} = q$, whose unique solution is
     $$\tilde{q} = -\frac{2(q - 1)}{2 + n(q - 1)} \qquad \text{(}\texttt{correctedTildeQ}\text{)},$$
     with $2 + n(q - 1)$ rather than $2 - n(q - 1)$ in the denominator (`paperTildeQ`). Indeed, with $\tilde{q}_{\mathrm{paper}} = -\frac{2(q-1)}{2 - n(q-1)}$, a $2n$-variate $(1 - \tilde{q}_{\mathrm{paper}})$-normal distribution has $n$-variate marginals of order $q' \neq q$ (and infinite second moment when $q$ is near $1 + \frac{2}{n+2}$).
  2. Furthermore, matching the marginal scale matrices $\Sigma_1$ and $\Sigma_2$ requires multiplying the joint block scale matrix by $\gamma_{\mathrm{joint}} = \frac{2}{2 + n(q - 1)}$ (`qNormalJointScaleFactor`), giving
     $$\mathcal{N}_{1 - \tilde{q}}\left(\begin{pmatrix}\mu_1 \\ \mu_2\end{pmatrix}, \gamma_{\mathrm{joint}}\begin{pmatrix}\Sigma_1 & \Sigma_{\tilde{\lambda}} \\ \Sigma_{\tilde{\lambda}}^{\mathrm{T}} & \Sigma_2\end{pmatrix}\right),$$
     where $\tilde{\lambda} > 0$ uniquely solves $\gamma_{\mathrm{joint}}\,\tilde{\lambda}\,C_{1-\tilde{q}}(\gamma_{\mathrm{joint}}\,\Sigma_{\mathrm{joint}}(\tilde{\lambda}))^{\tilde{q}} = \lambda(1 + \tilde{q})$.
  3. In the proof (`paper_eng.tex:738-739`), $|\Sigma|$ for the $2n \times 2n$ block matrix equals $\prod_{i=1}^n 2\tilde{\lambda}\big((\tau_i^2 + \tilde{\lambda}^2)^{1/2} - \tilde{\lambda}\big)$ (product over $n$ eigenvalues of $\Sigma_1^{1/2}\Sigma_2\Sigma_1^{1/2}$, proved in `det_jointCovOpt`), not a product indexed to $2n$.
- **Amended formalization & counterexample (`TsallisQNormalOT.lean`)**:
  - Existence and uniqueness `existsUnique_tsallis_tilde_lambda`, global Tsallis OT optimality `tsallisOTCost_qNormalMeasure_eq`, and strict coupling uniqueness `tsallisOTPlanObj_eq_tsallisJointCoupling_iff` using `correctedTildeQ` and `qNormalJointScaleFactor`.
  - Counterexample `paperTildeQ_marginal_mismatch_counterexample` on `Fin 1` at $q = 3/2$, $\mu_1 = \mu_2 = 0$, $\Sigma_1 = \Sigma_2 = 1$, proving `paperTildeQ 1 (3/2) = -2/3` and that no positive-definite $2 \times 2$ matrix $M$ yields first marginal $\mathcal{N}_{3/2}(0, 1)$ from $\mathcal{N}_{1 - (-2/3)}(0, M)$.

---

### 5. Lemma 5.2, Dual Functional (`paper_eng.tex:768-778`): Missing $-1$ Shift in the Entropic Dual

- **Source statement**: Lemma 5.2 (and similarly proof lines `785`, `796`) writes the Lebesgue-reference dual functional as
  $$\mathcal{A}_{\lambda}(P, Q) = \sup_{\alpha \in L_1(P),\, \beta \in L_1(Q)} \left\{ \int \alpha(x)\,p(x)\,dx + \int \beta(y)\,q(y)\,dy - \lambda \int \exp\left(\frac{\alpha(x) + \beta(y) - \|x - y\|^2}{\lambda}\right) dx\,dy \right\},$$
  and asserts $\mathcal{A}_\lambda(P, Q) = C_\lambda(P, Q)$.
- **Note**: For $f(r) = \lambda r \log r$ on $[0, \infty)$ (the Shannon-entropy regularization term relative to Lebesgue measure), the convex conjugate is $f^*(s) = \lambda \exp(s / \lambda - 1)$, not $\lambda \exp(s / \lambda)$. Omitting the $-1$ inside $\exp(\cdot)$ shifts the dual supremum strictly downward by $\lambda$: for any admissible $(\alpha, \beta)$, $\mathcal{A}_{\lambda,\mathrm{paper}}(\alpha, \beta) \le C_\lambda(P, Q) - \lambda$, so strong duality holds with value $C_\lambda(P, Q) - \lambda < C_\lambda(P, Q)$ (matching also the missing $-1$ in the proof's functional derivative at `paper_eng.tex:796`, which has no effect on the normalized kernel $\pi^*$ once $\int \pi^*(x, y)\,dy = p(x)$ is enforced).
- **Amended formalization & counterexample (`KantorovichEstimator.lean`, `EntropicDualStrongDuality.lean`)**:
  - Repaired dual `correctedEntropicDualObj` (with `- 1` inside `Real.exp`) vs. unshifted `paperEntropicDualObj`, offset relation `paperEntropicDualObj_eq_correctedEntropicDualObj_sub`, weak duality `correctedEntropicDualObj_le_entropicOTCost`, unshifted bound `paperEntropicDualObj_le_entropicOTCost_sub_lam`, general `(P, Q)` strong duality `sSup_correctedEntropicDualObj` and `entropicOTCost_eq_sSup_correctedEntropicDualObj`, general unshifted-dual gap `sSup_paperEntropicDualObj_eq_sub_lam`, estimator strong duality `sSup_correctedEntropicDualObj_kantorovichEstimator`, and `TauCeti.entropicDualValue` bridge `correctedEntropicDualObj_eq_entropicDualValue_add`.
  - Counterexample `paperEntropicDualObj_strict_gap_counterexample` on `EuclideanSpace ℝ (Fin 1)` with $\lambda = 1$, $P = \mathcal{N}(0, 1)$, and $Q = P \star \phi_1 = \mathcal{N}(0, 3/2)$, proving that the supremum of `paperEntropicDualObj 1 P Q α β` equals $C_1(P, Q) - 1 < C_1(P, Q)$.

## Source & Attribution

- **Title**: *Entropy-regularized optimal transport on multivariate normal and q-normal distributions*
- **Author(s)**: Qijun Tong, Kei Kobayashi
- **Copyright**: Copyright © 2020–2021 Qijun Tong, Kei Kobayashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10623 (`arXiv:2012.10623`, submitted 2020-12-19, updated 2021-03-09); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and algorithmic stability/convergence results from Sections 2–6 of `arXiv:2012.10623` (2021-03-09 revision, `paper_eng.tex`) are formalized and machine-checked **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Empirical Monte Carlo tables and visualizations in Section 3 (Figures 1–3) and Sections 6.1–6.2 (Tables 1–4) lie outside the mathematical theorem scope.

Five compiled-source formula and proof-display discrepancies in `arXiv:2012.10623` are documented in `## Formalization Notes` together with their amended statements and verified counterexamples.

## Module Architecture

| Module | Contents & Source Coverage |
|:--- |:--- |
| [`Papers.arxiv_2012_10623`](Papers/arxiv_2012_10623/) | Umbrella module re-exporting all submodules below. |
| [`Defs.lean`](Papers/arxiv_2012_10623/Defs.lean) | Core definitions and unfolding lemmas: measurable-map bridge for `TauCeti.mongeCost` & entropic OT (Sec. 2), Bures matrix operators & spectral profiles (Sec. 3), $q$-calculus, $q$-normal / Student-$t$ densities & measures, Tsallis differential entropy & Tsallis OT (Sec. 4), Kantorovich estimator, dual functionals, barycenter cost, SPD manifold operators & Newton--Schulz iteration (Secs. 5–6). |
| [`MatrixBures.lean`](Papers/arxiv_2012_10623/MatrixBures.lean) | Positive definiteness, Schur complement, explicit block precision matrix, decoupled quadratic form, Riccati polar uniqueness, ascending eigenvalue monotonicity (Corollary 3.3.1), and zero-/infinite-noise limits. |
| [`MatrixLogMajorization.lean`](Papers/arxiv_2012_10623/MatrixLogMajorization.lean) | Strict concavity of `cor1ConcaveProfile` & `paperCor1ConcaveProfile`, compound-matrix & Lidskii two-sided Gel'fand--Naimark log-majorization, alignment extremality (Corollary 3.3.2), and proof-display coefficient counterexample. |
| [`GaussianEntropicOT.lean`](Papers/arxiv_2012_10623/GaussianEntropicOT.lean) | Shannon-vs-relative-entropy OT bridge (Sec. 2.6), quadratic coupling cost trace identity (Lemma 3.1), Gaussian differential entropy & maximum entropy (Lemma 3.2), explicit optimal Gaussian coupling & closed forms (Theorem 3.3), uniqueness, unmodified closed-form counterexample, and measure-level Corollaries 3.3.1 and 3.3.2. |
| [`StudentTAndQNormal.lean`](Papers/arxiv_2012_10623/StudentTAndQNormal.lean) | Student-$t$ Gamma-scale Gaussian mixture, moments & block marginals (Lemma 4.5), $q$-normal/Student-$t$ equivalence (Definition 4.2), Rényi/Tsallis maximum entropy (Lemma 4.4), repaired $q$-normal block marginals (Corollary 4.5.1), and unscaled-marginal counterexample. |
| [`TsallisQNormalOT.lean`](Papers/arxiv_2012_10623/TsallisQNormalOT.lean) | Joint $(1 - \tilde{q})$-normal coupling `tsallisJointCoupling`, fixed-point existence & uniqueness, global optimality & uniqueness for Tsallis OT between $q$-normal measures (Theorem 4.6), and counterexample for `paperTildeQ`. |
| [`KantorovichEstimator.lean`](Papers/arxiv_2012_10623/KantorovichEstimator.lean) | Kantorovich estimator regularity, smooth convolution density, exact value, quantitative KL gap & uniqueness, Gaussian specialization (Theorem 5.1), weak entropic duality, estimator dual attainment, bridge to `TauCeti.entropicDualValue`, and unshifted-dual counterexample. |
| [`EntropicDualStrongDuality.lean`](Papers/arxiv_2012_10623/EntropicDualStrongDuality.lean) | Monotone cost truncation on `TauCeti.entropicTransportCost` and `TauCeti.entropicDualValue`, unconditional general `(P, Q)` strong Legendre--Fenchel duality (Lemma 5.2), and general `-lam` shift identity for `paperEntropicDualObj`. |
| [`BarycenterAndSPDAlgorithms.lean`](Papers/arxiv_2012_10623/BarycenterAndSPDAlgorithms.lean) | Entropic cost symmetry, $m = 1$ barycenter minimization (Definition 6.1), Gaussian simultaneous diagonalizability, affine-invariant SPD metric, gradient & exponential retraction stability (Section 6.3, Algorithm 1), and global Newton--Schulz convergence to `CFC.sqrt A` (Section 6.4, Algorithm 2). |

## Source Correspondence

- **Section 2 (Preliminary, Definitions 2.1–2.6, L165–228)**: Pushforward measure (`MeasureTheory.Measure.map`), optimal transport maps (`TauCeti.mongeCost`, `TauCeti.IsMongeMinimizer`, `mongeCost_eq_iInf_measurable`), couplings (`TauCeti.IsCoupling`), Kantorovich & Wasserstein problems (`TauCeti.transportCost`, `TauCeti.transportCost_le_mongeCost`, `TauCeti.wassersteinEDist`), Shannon and relative-entropy OT (`entropicOTCost`, `TauCeti.entropicTransportCost`), and equivalence of minimizers (`entropicOTPlanObj_eq_entropicOTCost_iff_entropicTransportCost`).
- **Section 3 (Multivariate Normal Entropic OT, L229–588)**: Lemma 3.1 (`integral_sqDist_coupling_eq_trace`), Lemma 3.2 (`relDiffEntropy_le_multivariateGaussian`, `relDiffEntropy_eq_multivariateGaussian_iff`), Theorem 3.3 (`isCoupling_jointGaussianCoupling`, `entropicOTCost_multivariateGaussian`, `entropicOTPlanObj_eq_entropicOTCost_multivariateGaussian_iff`, `entropicTransportCost_multivariateGaussian`, `unique_crossCov_of_riccati`), Corollary 3.3.1 (`eigenvaluesInc_symCrossCovOpt`, `strictAntiOn_eigenvaluesInc_symCrossCovOpt`, zero/infinite-noise limits), and Corollary 3.3.2 (`gelfandNaimark_log_majorization`, `entropicOTCost_multivariateGaussian_aligned_bounds`, `entropicTransportCost_multivariateGaussian_aligned_bounds`).
- **Section 4 (Tsallis Extension, L590–747)**: Definition 4.1 $q$-logarithm and $q$-exponential (`qLogReal`, `qExpReal` bridged to `InformationTheory.qLog`/`qExp`), Definition 4.2 $q$-normal and Student-$t$ distributions (`qNormalMeasure`, `studentTMeasure`, `qNormalMeasure_eq_studentTMeasure`), Definition 4.3 Tsallis differential entropy (`tsallisDiffEntropy`), Lemma 4.4 (`renyiDiffEntropy_le_qNormalPDFReal`, `tsallisDiffEntropy_le_qNormalPDFReal`), Lemma 4.5 (`studentTMeasure_map_fst`, `studentTMeasure_map_snd`), Corollary 4.5.1 (`qNormalMeasure_map_fst`, `qNormalMeasure_map_snd`), and Theorem 4.6 (`existsUnique_tsallis_tilde_lambda`, `tsallisOTCost_qNormalMeasure_eq`, `tsallisOTPlanObj_eq_tsallisJointCoupling_iff`).
- **Section 5 (Kantorovich Estimator & Duality, L749–818)**: Theorem 5.1 (`kantorovichEstimator_properties`, `entropicOTCost_kantorovichEstimator_eq`, `entropicOTCost_kantorovichEstimator_add_klDiv_le`, `entropicOTCost_eq_kantorovichEstimator_iff`, `entropicOTCost_kantorovichEstimator_le`, `kantorovichEstimator_multivariateGaussian`, `kantorovichEstimator_multivariateGaussian_diagonal`) and Lemma 5.2 (`correctedEntropicDualObj_le_entropicOTCost`, `sSup_entropicDualValue_sqDistCost`, `sSup_correctedEntropicDualObj`, `entropicOTCost_eq_sSup_correctedEntropicDualObj`, `sSup_paperEntropicDualObj_eq_sub_lam`, `isGreatest_correctedEntropicDualObj_kantorovichEstimator_of_pos`, `sSup_correctedEntropicDualObj_kantorovichEstimator`, `correctedEntropicDualObj_eq_entropicDualValue_add`).
- **Section 6 (Barycenters & SPD Algorithms, L883–997)**: Definition 6.1 barycenter objective (`shannonBarycenterCost`, `entropicOTCost_sqDistCost_comm`, `shannonBarycenterCost_unique_kantorovichEstimator_le`), Section 6.3 / Algorithm 1 SPD metric & gradient descent (`spdInnerProduct_*`, `spdInnerProduct_spdGrad_eq_fderiv`, `posDef_spdRetraction`, `posDef_spdGradUpdate`, `hasDerivAt_spdRetraction`), and Section 6.4 / Algorithm 2 Newton--Schulz convergence (`newtonSchulzErr_succ`, `norm_newtonSchulzErr_le`, `tendsto_newtonSchulzApprox_sqrt`).
