# Boundary Behaviour of the Span Metric and Its Higher-Order Curvatures (`arXiv:2011.15022v1`)

Lean 4 formalization of Amar Deep Sarkar, *"Boundary behaviour of the Span metric and its higher-order curvatures"*, `arXiv:2011.15022v1` (30 November 2020), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record a statement discrepancy encountered while formalizing Amar Deep Sarkar, *"Boundary behaviour of the Span metric and its higher-order curvatures"*, `arXiv:2011.15022v1` (30 November 2020), together with its Lean 4 counterexample and amended theorems.

### 1. Quadratic Pullback Exponent in Theorem 1.1

- **Compiled source location (`arXiv:2011.15022v1`)**: `main.tex`, Section 1, Theorem 1.1 (, lines 283–289), and Section 3, Proof of Theorem 1.1 (line 605).
- **Description**: In Section 1 (`main.tex`, lines 231, 236–240, and 252), the span metric is defined as the quadratic conformal metric $s_D(z)\,|dz|^2$ with extremal density
  \[
  s_D(\zeta):= \sup\bigl\{ |f'(\zeta)|^2: f \in \mathcal{D}(D) \text{ and } \mathcal{D}(f) \le \pi \bigr\},
  \]
  satisfying the conformal pullback identity $(\phi^* s_{D_2})(z) = s_{D_2}(\phi(z))\,|\phi'(z)|^2 = s_{D_1}(z)$ and evaluating on the open unit disk $\mathbb{D} = B(0, 1)$ to $s_{\mathbb{D}}(z) = 1/(1 - |z|^2)^2$. In the proof of Theorem 1.1 (`main.tex`, line 605), evaluating the pullback under the inverse affine scaling map $T_j^{-1}(w) = (-\psi(p_j))w + p_j$ at $w = 0$ is written with exponent $1$ as
  \[
  s_D(p_j)(-\psi(p_j)) = s_{D_j}(0)
  \]
  rather than $s_D(p_j)(-\psi(p_j))^2 = s_{D_j}(0)$ (a similar omission of the square on conformal derivative factors appears in intermediate display ratios on lines 469–479, 510, and 534, where the surrounding statements Proposition 3.2, Lemma 3.3, and Theorem 3.4 remain valid as stated). Because of the omitted square on line 605, Theorem 1.1 (`main.tex`, line 286) writes $s_D(z) \approx 1/\mathrm{dist}(z, \partial D)$ for $z$ close to $p$ rather than $s_D(z) \approx 1/\mathrm{dist}(z, \partial D)^2$ (or $\sqrt{s_D(z)} \approx 1/\mathrm{dist}(z, \partial D)$ for the length element $ds = \sqrt{s_D(z)}\,|dz|$).
- **Lean 4 counterexample on intended-domain carriers (`BoundaryComparability.lean`)**: The open unit disk $D = \mathbb{D} = B(0, 1)$ is a finitely connected bounded planar Jordan domain (`Papers.arxiv_2011_15022.isFinitelyConnectedJordanDomain_unitDisk`) and $p = 1 \in \partial\mathbb{D}$ is a $C^2$-smooth boundary point (`Papers.arxiv_2011_15022.isC2BoundaryPoint_unitDisk_one`). For real radii $r \in (0, 1)$, $s_{\mathbb{D}}(r) = 1/(1 - r^2)^2$ (`Papers.arxiv_2011_15022.spanMetric_unitDisk_ofReal`) and $\mathrm{dist}(r, \partial\mathbb{D}) = 1 - r$ (`Papers.arxiv_2011_15022.infDist_frontier_unitDisk_ofReal`), so
  \[
  \frac{s_{\mathbb{D}}(r)}{1 / \mathrm{dist}(r, \partial\mathbb{D})} = \frac{1 - r}{(1 - r^2)^2} = \frac{1}{(1 - r)(1 + r)^2} \longrightarrow +\infty \quad \text{as } r \to 1^-,
  \]
  proved in `Papers.arxiv_2011_15022.tendsto_spanMetric_div_inv_infDist_unitDisk_atTop`. Consequently, $s_{\mathbb{D}}(z)$ is not uniformly comparable to $1/\mathrm{dist}(z, \partial\mathbb{D})$ on $U \cap \mathbb{D}$ for any open neighborhood $U$ of $1$ (`Papers.arxiv_2011_15022.not_exists_nhds_uniformlyComparableOn_spanMetric_inv_infDist_unitDisk` and `Papers.arxiv_2011_15022.counterexample_mainThm1_unrepaired`).
- **Amended statements proved (`BoundaryComparability.lean`)**:
  - **Exact boundary limits**: $\lim_{D \ni z \to p} s_D(z)(-\psi(z))^2 = s_{\mathcal{H}}(0) = \|\nabla\psi(p)\|^2 / 4$ (`Papers.arxiv_2011_15022.tendsto_spanMetric_mul_neg_definingFun_sq`), $\lim_{D \ni z \to p} s_D(z)\,\mathrm{dist}(z, \partial D)^2 = 1/4$ (`Papers.arxiv_2011_15022.tendsto_spanMetric_mul_infDist_frontier_sq`), and $\lim_{D \ni z \to p} \sqrt{s_D(z)}\,\mathrm{dist}(z, \partial D) = 1/2$ (`Papers.arxiv_2011_15022.tendsto_sqrt_spanMetric_mul_infDist_frontier`).
  - **Local comparability near $p \in \partial D$**: $s_D(z) \approx 1/\mathrm{dist}(z, \partial D)^2$ (`Papers.arxiv_2011_15022.exists_isOpen_uniformlyComparableOn_spanMetric_inv_infDist_sq`) and $\sqrt{s_D(z)} \approx 1/\mathrm{dist}(z, \partial D)$ (`Papers.arxiv_2011_15022.exists_isOpen_uniformlyComparableOn_sqrt_spanMetric_inv_infDist`) on $U \cap D$ for an open neighborhood $U \ni p$.
  - **Global comparability on bounded $C^2$-smooth finitely connected Jordan domains**: $s_D \approx 1/\mathrm{dist}(\cdot, \partial D)^2 \approx c_D^2 \approx K_D(\cdot, 1)^2$ and $\sqrt{s_D} \approx 1/\mathrm{dist}(\cdot, \partial D) \approx c_D \approx K_D(\cdot, 1)$ everywhere on $D$ (`Papers.arxiv_2011_15022.uniformlyComparableOn_spanMetric_inv_infDist_sq`, `Papers.arxiv_2011_15022.uniformlyComparableOn_spanMetric_caratheodoryReiffenOn_sq`, `Papers.arxiv_2011_15022.uniformlyComparableOn_spanMetric_kobayashiMetric_sq`, and their square-root counterparts).

## Source & Attribution

- **Title**: *Boundary behaviour of the Span metric and its higher-order curvatures*
- **Author(s)**: Amar Deep Sarkar
- **Copyright**: Copyright © 2020 Amar Deep Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.15022 (`arXiv:2011.15022v1`); arXiv math.CV (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, and corollary in `arXiv:2011.15022v1` (Sections 1–3) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, `megatheorem` declarations, or unproved hypotheses:

- **Section 1 (Introduction & Main Results)**:
  - Pointed Dirichlet Hilbert space $\mathcal{D}_\zeta(D)$, reproducing kernel $M(z, \zeta)$, reduced Bergman kernel $\tilde{K}_D(z, \zeta)$, extremal span metric $s_D(z)\,|dz|^2$, conformal invariance, diagonal identity $s_D(z) = \pi\,\tilde{K}_D(z, z)$, real-analyticity, and closed-form formulas on $\mathbb{D}$, Euclidean balls, $\mathbb{H}$, and arbitrary open half-spaces $\mathcal{H}$.
  - Higher-order curvatures $\kappa_n(z : s_D) = -(n+1)!\,s_D(z)^{-(n+1)(n+2)/2} \det[\partial_z^j \partial_{\bar z}^k s_D(z)]_{j,k=0}^n$, Gaussian curvature $\kappa_1(z : s_D) = -\Delta \log s_D(z) / (2 s_D(z))$, conformal invariance of $\kappa_n$, and constant evaluation $\kappa_n(z : s_D) = -\bigl(\prod_{k=1}^{n+1} k!\bigr)^2$ on simply connected proper planar domains.
  - **Theorem 1.1**: exact boundary asymptotic limits $\lim_{D \ni z \to p} s_D(z)(-\psi(z))^2 = s_{\mathcal{H}}(0) = \|\nabla\psi(p)\|^2 / 4$ and $\lim_{D \ni z \to p} s_D(z)\,\mathrm{dist}(z, \partial D)^2 = 1/4$, local uniform comparability $s_D(z) \approx 1/\mathrm{dist}(z, \partial D)^2$ (and length-element comparability $\sqrt{s_D(z)} \approx 1/\mathrm{dist}(z, \partial D)$) near $C^2$-smooth boundary points of finitely connected Jordan domains, global uniform comparability with the quasi-hyperbolic, Carathéodory, and Kobayashi metrics on bounded $C^2$-smooth Jordan domains, and a unit-disk counterexample documenting the missing exponent $2$ in the preprint's literal display (see `## Formalization Notes`).
  - **Theorem 1.2**: boundary limit $\lim_{D \ni z \to p} \kappa_n(z : s_D) = -\bigl(\prod_{k=1}^{n+1} k!\bigr)^2$ (and $\kappa_1 \to -4$) at any $C^2$-smooth boundary point $p \in \partial D$ of a finitely connected bounded planar Jordan domain $D$.
- **Section 2 (Scaling of Planar Domains)**:
  - Local $C^2$ defining functions, affine scaling maps $T_n(z) = (z - p_n)/(-\psi(p_n))$, locally uniform convergence $\psi_n \to \psi_\infty$, local Hausdorff convergence of closed and open sets in $\mathbb{C}$, compact absorption and exterior exclusion, and Carathéodory kernel convergence of $D_n' = T_n(U \cap D)$ and $D_n = T_n(D)$ to the limiting half-space $\mathcal{H}$ (including Carathéodory's kernel convergence theorem for normalized Riemann maps and conformal radii).
- **Section 3 (Localization & Convergence on Scaled Domains)**:
  - Canonical outer-curve and disjoint-hole decomposition of $l$-connected planar Jordan domains, hole inversion, Schoenflies/Carathéodory boundary extension, **Lemma 3.1**, **Lemma 3.3**, and **Proposition 3.2**.
  - **Theorem 3.4**, **Proposition 3.5**, **Corollary 3.6**, and **Corollary 3.7**.
  - Joint multiply-connected instantiations on $2$-connected planar annuli $B(c, R) \setminus \overline{B}(c, r)$ and `standardAnnulus = B(0, 2) \ closedBall(0, 1)` at both outer and inner $C^2$-smooth boundary points.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2011.15022v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2011_15022`) |
|:--- |:--- |:--- |
| §1: Dirichlet space, reduced Bergman kernel, span metric | `Papers/arxiv_2011_15022/SpanMetric.lean` | `MemDirichlet`, `DirichletSpace`, `exactBergmanSubspace`, `reducedBergmanKernel`, `dirichletReproducingKernel`, `spanMetric`, `spanMetric_anti`, `spanMetric_pullback`, `spanMetric_eq_pi_mul_reducedBergmanKernel` |
| §1 & §3: Model domains, real-analyticity, metric comparisons | `Papers/arxiv_2011_15022/SpanMetricModels.lean` | `reducedBergmanKernel_unitDisk`, `spanMetric_unitDisk`, `spanMetric_ball`, `spanMetric_upperHalfPlane`, `openHalfSpace`, `reducedBergmanKernel_openHalfSpace`, `spanMetric_openHalfSpace`, `spanMetric_eq_inv_conformalRadius_sq`, `reducedBergmanPolar`, `analyticOnNhd_real_spanMetric`, `eqOn_of_analyticOnNhd_prod_conj_of_diag_eq`, `UniformlyComparableOn`, `caratheodoryReiffenOn_le_kobayashiMetric` |
| §1: Higher-order curvatures & conformal invariance | `Papers/arxiv_2011_15022/HigherCurvature.lean` | `iteratedWirtinger_eq_iteratedBivarPartial`, `spanJetEntry`, `spanJetMatrix`, `spanHigherCurvature`, `spanGaussianCurvature`, `spanGaussianCurvature_eq_neg_laplacian_log_div`, `spanHigherCurvature_conformal_invariant`, `spanHigherCurvature_of_isSimplyConnected` |
| §2: $C^2$ boundary geometry & affine scaling | `Papers/arxiv_2011_15022/ScalingBasic.lean` | `IsLocalC2DefiningFunction`, `IsC2BoundaryPoint`, `IsC2SmoothDomain`, `scalingMap`, `scaledDomain`, `scaledLocalDomain`, `scaledDefiningFun`, `limitNormalVec`, `limitDefiningFun`, `limitHalfSpace`, `IsLocalC2DefiningFunction.tendstoLocallyUniformly_scaledDefiningFun` |
| §2: Local Hausdorff convergence of scaled domains | `Papers/arxiv_2011_15022/ScalingHausdorff.lean` | `localHausdorffDist`, `TendstoClosedLocalHausdorff`, `TendstoOpenLocalHausdorff`, `IsLocalC2DefiningFunction.tendstoOpenLocalHausdorff_scaledLocalDomain`, `IsLocalC2DefiningFunction.tendstoOpenLocalHausdorff_scaledDomain` |
| §1 & §2: Boundary-distance asymptotics & exterior balls | `Papers/arxiv_2011_15022/BoundaryDistance.lean` | `infDist_frontier_eq_infDist_compl`, `IsLocalC2DefiningFunction.tendsto_neg_div_infDist_frontier`, `IsC2SmoothDomain.exists_uniform_exterior_ball` |
| §2 & §3: Carathéodory kernel convergence theorem | `Papers/arxiv_2011_15022/KernelConvergence.lean` | `TendstoCaratheodoryKernel`, `IsLocalC2DefiningFunction.tendstoCaratheodoryKernel_scaledDomain`, `hasConformalMap_invFunOn_of_isNormalizedRiemannMapOn`, `tendsto_conformalRadius_of_tendstoCaratheodoryKernel`, `tendstoLocallyUniformlyOn_of_tendstoCaratheodoryKernel` |
| §3: $l$-connected Jordan domains & Lemma 3.1 | `Papers/arxiv_2011_15022/JordanDomains.lean` | `IsLConnectedJordanDomain`, `IsFinitelyConnectedJordanDomain`, `IsUpperHalfPlaneLConnectedDomain`, `exists_localizationHomeomorphism`, `halfDiskToUpperHalfPlane` |
| §3: Proposition 3.2 & Lemma 3.3 (localization) | `Papers/arxiv_2011_15022/Localization.lean` | `spanMetric_ball_inter_upperHalfPlaneSet`, `IsUpperHalfPlaneLConnectedDomain.exists_ball_isSimplyConnected_tendsto_spanMetric_div`, `IsLConnectedJordanDomain.exists_isSimplyConnected_tendsto_spanMetric_div`, `IsFinitelyConnectedJordanDomain.exists_isSimplyConnected_tendsto_spanMetric_div` |
| §3 & §1: Theorem 3.4, Prop 3.5, Cor 3.6–3.7, Theorem 1.2 | `Papers/arxiv_2011_15022/ScaledConvergence.lean` | `tendsto_spanMetric_scaledDomain`, `tendstoUniformlyOn_reducedBergmanKernel_scaledDomain`, `tendstoUniformlyOn_iteratedBivarPartial_reducedBergmanKernel_scaledDomain`, `tendstoUniformlyOn_iteratedFDeriv_reducedBergmanKernel_scaledDomain`, `tendstoUniformlyOn_spanMetric_scaledDomain`, `tendstoUniformlyOn_iteratedWirtinger_spanMetric_scaledDomain`, `tendsto_spanHigherCurvature_scaledDomain`, `tendsto_spanHigherCurvature_nhdsWithin`, `tendsto_spanGaussianCurvature_nhdsWithin` |
| §1 & §3: Theorem 1.1 & global metric comparability | `Papers/arxiv_2011_15022/BoundaryComparability.lean` | `counterexample_mainThm1_unrepaired`, `tendsto_spanMetric_mul_neg_definingFun_sq`, `tendsto_spanMetric_mul_infDist_frontier_sq`, `exists_isOpen_uniformlyComparableOn_spanMetric_inv_infDist_sq`, `uniformlyComparableOn_spanMetric_inv_infDist_sq`, `uniformlyComparableOn_spanMetric_caratheodoryReiffenOn_sq`, `uniformlyComparableOn_spanMetric_kobayashiMetric_sq` |
| Capstone & multiply-connected annulus witnesses | `Papers/arxiv_2011_15022/MainResults.lean`, `Papers/arxiv_2011_15022.lean` | `standardAnnulus`, `annulus_joint_boundary_and_global_behaviour`, `standardAnnulus_joint_main_results` |
