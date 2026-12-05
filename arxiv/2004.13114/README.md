# Coverage Improvement of Wireless Sensor Networks via Spatial Profile Information

Lean 4 formalization of Kaushlendra Pandey and Abhishek Gupta, *"Coverage Improvement of Wireless Sensor Networks via Spatial Profile Information"* (`arXiv:2004.13114v1`, compiled source `CovImpCorrelationv12.2.tex`).

## Formalization Notes

The notes below record mathematical statement discrepancies and boundary clarifications between the compiled LaTeX source (`CovImpCorrelationv12.2.tex`, `arXiv:2004.13114v1`) and the verified statements in `Papers.arxiv_2004_13114`. Compiling counterexamples are proved in [`ExponentialProfile.lean`](Papers/arxiv_2004_13114/ExponentialProfile.lean) and exact boundary theorems in [`IntersectionAndCover.lean`](Papers/arxiv_2004_13114/IntersectionAndCover.lean).

### 1. Inequality and Set Equality in Lemma 1 and Lemma 2 (`CovImpCorrelationv12.2.tex:181-208`)

- **Source statement** (`CovImpCorrelationv12.2.tex:181-192` and `CovImpCorrelationv12.2.tex:202-208`): Given a spatial variation bound $|\Theta(\mathbf{x}) - \Theta(\mathbf{y})| \le f(\|\mathbf{x} - \mathbf{y}\|, w)$ (Eq. (2), `CovImpCorrelationv12.2.tex:170-172`) and radial inverse $R(\tau, w) = f^{-1}(\tau, w)$ (Eq. (3), `CovImpCorrelationv12.2.tex:188-190`), Lemma 1 writes
  $$\mathsf{P}(\mathbf{x}, \tau) = \{\mathbf{y} : |\Theta(\mathbf{y}) - \Theta(\mathbf{x})| < \tau\} = \mathcal{B}(\mathbf{x}, R(\tau, w)),$$
  and Lemma 2 writes the corresponding union over a set $\mathsf{A}$ as
  $$\mathsf{P}(\mathsf{A}, \tau) = \{\mathbf{y} : |\Theta(\mathbf{y}) - \Theta(\mathbf{x})| < \tau \text{ for at least a point } \mathbf{x} \in \mathsf{A}\} = \mathsf{A} \oplus \mathcal{B}(\mathbf{0}, R(\tau, w)).$$
- **Note**: Two issues prevent set equality as written for an arbitrary field $\Theta$ satisfying Eq. (2):
  1. Equation (2) is an upper bound $|\Theta(\mathbf{x}) - \Theta(\mathbf{y})| \le f(\|\mathbf{x} - \mathbf{y}\|, w)$ rather than an identity, so a smoothly or slowly varying field (such as $\Theta \equiv 0$) can satisfy $|\Theta(\mathbf{y}) - \Theta(\mathbf{x})| < \tau$ on a strictly larger set than $\mathcal{B}(\mathbf{x}, R(\tau, w))$, and Lemma 2 inherits the same conflation for $\mathsf{A} \oplus \mathcal{B}(\mathbf{0}, R(\tau, w))$.
  2. Even for the worst-case profile bound $f(\|\mathbf{y} - \mathbf{x}\|, w) \le \tau$, the radial inversion equivalence $f(d, w) \le \tau \iff d \le R(\tau, w)$ characterizes the closed ball $\mathcal{B}(\mathbf{x}, R(\tau, w))$ with a non-strict inequality.
- **Formalized statements & counterexample**:
  - For Lemma 1, [`uncertaintyRegion_eq_closedBall`](Papers/arxiv_2004_13114/SpatialProfile.lean#L127-L132) proves $\{\mathbf{y} \mid f(\mathrm{dist}(\mathbf{y}, \mathbf{x}), w) \le \tau\} = \mathcal{B}(\mathbf{x}, R(\tau, w))$ for all $\tau \ge 0$, and [`abs_sub_le_of_mem_closedBall`](Papers/arxiv_2004_13114/SpatialProfile.lean#L137-L143) proves $|\Theta(\mathbf{y}) - \Theta(\mathbf{x})| \le \tau$ for every $\mathbf{y} \in \mathcal{B}(\mathbf{x}, R(\tau, w))$.
  - For Lemma 2, [`setPredictionRegion_eq_add_closedBall`](Papers/arxiv_2004_13114/SpatialProfile.lean#L174-L178) proves $\bigcup_{\mathbf{x} \in \mathsf{A}} \{\mathbf{y} \mid f(\mathrm{dist}(\mathbf{y}, \mathbf{x}), w) \le \tau\} = \mathsf{A} \oplus \mathcal{B}(\mathbf{0}, R(\tau, w))$, [`exists_abs_sub_le_of_mem_add_closedBall`](Papers/arxiv_2004_13114/SpatialProfile.lean#L182-L188) proves the guaranteed pointwise $\tau$-accuracy on $\mathsf{A} \oplus \mathcal{B}(\mathbf{0}, R(\tau, w))$, and [`sensedRegion_eq_exact_add_closedBall`](Papers/arxiv_2004_13114/SpatialProfile.lean#L421-L436) establishes Eq. (4) for the $\tau$-tolerance sensed region.
  - [`erratum_lemma1_counterexample`](Papers/arxiv_2004_13114/ExponentialProfile.lean#L324-L356) constructs the constant zero field $\Theta \equiv 0$ with $A = 1$, $w = 1$, and $\tau = 2$ (where $R(2, 1) = \ln 2$), showing that $\Theta$ satisfies Eq. (2) while $\{\mathbf{y} \in \mathbb{R}^2 : |\Theta(\mathbf{y}) - \Theta(\mathbf{0})| < 2\} = \mathbb{R}^2 \ne \mathcal{B}(\mathbf{0}, R(2, 1))$.

### 2. Sign Typo in Lemma 3 (`CovImpCorrelationv12.2.tex:249-255`)

- **Source statement** (`CovImpCorrelationv12.2.tex:250-254`): The display equation for the probability that a point $\mathbf{z} \in \mathbb{R}^2$ is $\tilde{\xi}$-covered by exactly $k$ sensors is printed as
  $$\mathbb{P}[\gamma_k(\mathbf{z})] = \exp(-\lambda \pi R_{\mathrm{S}}^2(\tau)) \frac{(-\lambda \pi R_{\mathrm{S}}^2(\tau))^k}{k!}.$$
- **Note**: The numerator contains a stray minus sign $(-\lambda \pi R_{\mathrm{S}}^2(\tau))^k$, which makes the printed expression strictly negative whenever $k$ is odd and $\lambda R_{\mathrm{S}}(\tau) > 0$. Theorem 1 (`CovImpCorrelationv12.2.tex:260-265`) immediately uses the intended positive sign $(\lambda \pi R_{\mathrm{S}}^2(\tau))^k$.
- **Formalized statements & counterexample**:
  - [`prob_isExactKCovered_real`](Papers/arxiv_2004_13114/SensedAreaFraction.lean#L337-L348) and [`prob_isExactKCovered`](Papers/arxiv_2004_13114/SensedAreaFraction.lean#L353-L358) prove the Poisson probability $\exp(-\lambda \pi R_{\mathrm{eff}}^2) (\lambda \pi R_{\mathrm{eff}}^2)^k / k!$.
  - [`erratum_lemma3_counterexample`](Papers/arxiv_2004_13114/ExponentialProfile.lean#L362-L372) shows at $\lambda = 1$, $R_{\mathrm{eff}} = 1$, $k = 1$ that the printed expression is strictly negative while the true probability is strictly positive.

### 3. Exponent Typo in Remark 2, Eq. (8) (`CovImpCorrelationv12.2.tex:372-379`)

- **Source statement** (`CovImpCorrelationv12.2.tex:372-379`): At the optimal density $\lambda^{\mathrm{opt}} = \frac{m}{\pi (R_{\mathrm{S}}(\tau) + r)^2}$, Eq. (8) prints the maximum $m$-intersection probability as
  $$\mu_m(\tau)_{\mathrm{max}} = m e^{-m} / m!.$$
- **Note**: Substituting $\lambda = \lambda^{\mathrm{opt}}$ into Theorem 2 (Eq. (7), `CovImpCorrelationv12.2.tex:364-369`) gives Poisson parameter $\lambda^{\mathrm{opt}} \pi (R_{\mathrm{S}}(\tau) + r)^2 = m$, so the numerator is $m^m e^{-m} / m!$ rather than $m e^{-m} / m!$. For every $m \ge 2$, $m < m^m$.
- **Formalized statements & counterexample**:
  - [`mIntersectionProb_optDensity`](Papers/arxiv_2004_13114/IntersectionAndCover.lean#L276-L293) and [`mIntersectionProb_le_max`](Papers/arxiv_2004_13114/IntersectionAndCover.lean#L297-L330) prove attainment and global optimality of [`maxMIntersectionProb`](Papers/arxiv_2004_13114/IntersectionAndCover.lean#L257-L258) (`maxMIntersectionProb m` $= m^m e^{-m} / m!$, with $0^0 = 1$ at $m = 0$).
  - [`erratum_remark4_counterexample`](Papers/arxiv_2004_13114/ExponentialProfile.lean#L377-L383) verifies at $m = 2$ that $2 e^{-2} / 2! < 2^2 e^{-2} / 2!$.

### 4. Boundary Case $m = 0$ in Theorem 3, Eq. (11) (`CovImpCorrelationv12.2.tex:434-442`)

- **Source statement** (`CovImpCorrelationv12.2.tex:434-441`): Theorem 3 (Eq. (11)) writes the $\tau$-tolerance $m$-cover probability as
  $$\beta_m(\tau) = \mathbf{1}(R_{\mathrm{S}}(\tau) > r)\,\exp\!\left(-\lambda \pi (R_{\mathrm{S}}(\tau) - r)^2\right) \frac{\left(\lambda \pi (R_{\mathrm{S}}(\tau) - r)^2\right)^m}{m!}.$$
- **Note**: For every $m \ge 1$, the indicator factor $\mathbf{1}(R_{\mathrm{S}}(\tau) > r)$ is exact—including at the equal-radius boundary $R_{\mathrm{S}}(\tau) = r$, where the closed-ball erosion is the singleton $\{\mathbf{0}\}$ of Lebesgue area $0$, so almost surely no sensor covers $\mathcal{B}(\mathbf{0}, r)$. At $m = 0$ when $R_{\mathrm{S}}(\tau) \le r$, however, almost surely zero sensors cover $\mathcal{B}(\mathbf{0}, r)$, so the true probability is $\beta_0(\tau) = 1$, whereas the printed indicator formula evaluates to $0$.
- **Formalized statements**:
  - [`mCoverProb_eq`](Papers/arxiv_2004_13114/IntersectionAndCover.lean#L562-L573) proves the printed Eq. (11) formula for all $1 \le m$ (covering $r < R_{\mathrm{eff}}$, $r = R_{\mathrm{eff}}$, and $R_{\mathrm{eff}} < r$).
  - [`mCoverProb_zero_eq`](Papers/arxiv_2004_13114/IntersectionAndCover.lean#L577-L584) proves the exact $m = 0$ formula $\beta_0(\tau) = \exp(-\lambda \pi (R_{\mathrm{eff}} - r)^2)$ for $r < R_{\mathrm{eff}}$ and $\beta_0(\tau) = 1$ for $R_{\mathrm{eff}} \le r$ (which yields Corollary 4, Eq. (12), via $\beta(\tau) = 1 - \beta_0(\tau)$).

## Source & Attribution

- **Title**: *Coverage Improvement of Wireless Sensor Networks via Spatial Profile Information*
- **Author(s)**: Kaushlendra Pandey, Abhishek Gupta
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2004.13114 (`arXiv:2004.13114v1`); arXiv cs.IT (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, intermediate lemmas, theorems, corollaries, non-vacuity witnesses, and formalization notes counterexamples in `Papers.arxiv_2004_13114` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

- **Ambient space & stochastic geometry carriers**: Sensor locations are modeled on the Euclidean plane `Plane := EuclideanSpace ℝ (Fin 2)` equipped with Lebesgue area `MeasureTheory.volume`, Euclidean closed balls `Metric.closedBall`, pointwise Minkowski sum `A + B`, Minkowski morphological erosion `erosion A B = (Aᶜ + B)ᶜ`, homogeneous Poisson point configurations `ProbabilityTheory.PointConfig Plane` under `ProbabilityTheory.poissonConfigMeasure lam volume`, and the Boolean germ-grain set `ProbabilityTheory.germGrainSet`.
- **Analytical & numerical scope**: Sections II and III (all definitions, Remarks 1–2, Lemmas 1–3, Theorems 1–3, Corollaries 1–4, and the coverage improvement factor) as well as Section IV's exponential spatial profile model (Eqs. (13)–(14), with explicit $A > 0$, $w > 0$ guards and clarifying Eq. (14)'s notation $R_{\mathrm{S}}(\tau, w)$ as the incremental tolerance radius $R(\tau, w)$), parameter monotonicity, `w → ∞` asymptotics, and an explicit non-constant 2D field witness are formalized in full. Section IV's four simulation figures (`Figs. 1–4`: `tau_saf_n1.pdf`, `m_vacancy_1.pdf`, `m_cover_1.pdf`, `beta_m_vary_r.pdf`) plot numerical curves of these closed-form expressions rather than stating additional mathematical theorems.
- **Source discrepancies**: Four minor statement discrepancies and boundary clarifications in `arXiv:2004.13114v1` (`CovImpCorrelationv12.2.tex`) are documented with compiling counterexamples or boundary theorems and proved in their sharp forms; see `## Formalization Notes`.

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`SpatialProfile.lean`](Papers/arxiv_2004_13114/SpatialProfile.lean) | Section II (Eqs. (1)–(4), Remark 1, Lemmas 1–2, Definitions 1–2) | `Plane`, `IsSpatialProfileBounded`, `IsToleranceRadius`, `uncertaintyRegion_eq_closedBall`, `abs_sub_le_of_mem_closedBall`, `setPredictionRegion_eq_add_closedBall`, `exists_abs_sub_le_of_mem_add_closedBall`, `closedBall_zero_add_closedBall_zero`, `erosion_closedBall_zero`, `sensedRegion_eq_exact_add_closedBall`, `IsToleranceCovered`, `IsExactKCovered` |
| [`SensedAreaFraction.lean`](Papers/arxiv_2004_13114/SensedAreaFraction.lean) | Section III.A–B (Eqs. (5)–(6), Lemma 3, Theorem 1, Corollaries 1–2) | `prob_isExactKCovered`, `prob_isExactKCovered_real`, `atMostMSensedAreaFraction_eq_bochner_integral`, `atMostMSensedAreaFraction_eq`, `sensedAreaFraction_eq`, `tendsto_atMostMSensedAreaFraction_atTop`, `vacantAreaFraction_eq`, `vacantAreaFraction_eq_uncovered`, `coverageImprovementFactor_eq` |
| [`IntersectionAndCover.lean`](Papers/arxiv_2004_13114/IntersectionAndCover.lean) | Section III.C–F (Eqs. (7)–(12), Theorems 2–3, Remark 2, Corollaries 3–4) | `intersectingSensorCount_eq_windowCount`, `mIntersectionProb_eq`, `optIntersectionDensity`, `maxMIntersectionProb`, `mIntersectionProb_optDensity`, `mIntersectionProb_le_max`, `optIntersectionDensity_strictAnti_right`, `optIntersectionDensity_strictAnti_left`, `intersectionProb_eq`, `hasSum_mIntersectionProb`, `coveringBallSensorCount_eq_windowCount_erosion`, `mCoverProb_eq`, `mCoverProb_zero_eq`, `coverProb_eq`, `hasSum_mCoverProb` |
| [`ExponentialProfile.lean`](Papers/arxiv_2004_13114/ExponentialProfile.lean) | Section IV (Eqs. (13)–(14)) & Formalization notes | `expToleranceFn`, `expToleranceRadius`, `isToleranceRadius_expProfile`, `expToleranceRadius_mono_tol`, `expToleranceRadius_anti_rate`, `tendsto_expToleranceRadius_atTop`, `expSafFormula_ge_zeroTol`, `expCifFormula_ge_one`, `sampleField`, `intendedDomainWitness`, `erratum_lemma1_counterexample`, `erratum_lemma3_counterexample`, `erratum_remark4_counterexample` |
