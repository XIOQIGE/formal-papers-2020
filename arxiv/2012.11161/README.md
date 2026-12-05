# Communication and Localization with Extremely Large Lens Antenna Array (`arXiv:2012.11161v1`)

Lean 4 formalization of *Communication and Localization with Extremely Large Lens Antenna Array* (`arXiv:2012.11161v1`) inside `namespace Papers.arxiv_2012_11161`, proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero external megatheorems.

## Formalization Notes

All references below cite the compiled manuscript `paper.tex` (`arXiv:2012.11161v1`) by Jie Yang, Yong Zeng, Shi Jin, Chao-Kai Wen, and Pingping Xu. Each discrepancy is backed by compiling counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine ExLens parameters together with amended theorems used throughout the formalization.

---

### 1. Lemma 1 & Appendix B: Fixed-Focal-Radius Far-Field Limit (`θ ≠ 0`)

* **Compiled source**: `paper.tex:435–448` (Lemma 1, eq. (12)) and `paper.tex:1338–1373` (Appendix B, eqs. (62)–(65)).
* **Note**: Lemma 1 states that at fixed focal radius `F`, letting `d → ∞` (and `F₀ → ∞` for Design 2) yields
  $$\lim_{d, F_0 \to \infty} a(\theta, d, \phi) = D_y\,\mathrm{sinc}\bigl(\tilde{D}_y(\sin\theta - \sin\phi)\bigr),$$
  and Appendix B assumes $\alpha \to 0$ in that limit (`paper.tex:1346`). From Table I (`paper.tex:385`), $\alpha = \frac{\pi \sin^2\theta}{\lambda F} - \frac{\pi \cos^2\phi}{\lambda d}$ (plus $\frac{\pi}{\lambda F_0}$ for Design 2) converges as $d, F_0 \to \infty$ to $\frac{\pi \sin^2\theta}{\lambda F}$, which is nonzero whenever $F < \infty$ and $\theta \neq 0$. Thus, `a(θ, d, φ)` does not converge to `D_y sinc(D̃_y (sin θ - sin φ))` at fixed finite `F` when `θ ≠ 0`.
* **Lean counterexamples** (`Papers/arxiv_2012_11161/ResponseAnalysis.lean`, `λ = 0.01`, `F = 5`, `D_y = 1`, `θ = φ = π/6`):
  * `Papers.arxiv_2012_11161.re_jaClosed_five_pi_zero_one_lt_one` (`Re (jaClosed (5π) 0 1) < 1`)
  * `Papers.arxiv_2012_11161.jaClosed_fixed_F_ne_farField_witness`
  * `Papers.arxiv_2012_11161.not_tendsto_arrayResponseClosed_eq_farField_design1`
  * `Papers.arxiv_2012_11161.not_tendsto_arrayResponseClosed_eq_farField_design2`
* **Proved repairs** (`Papers/arxiv_2012_11161/ResponseAnalysis.lean`):
  * General condition `α → 0`: `tendsto_arrayResponseClosed_of_tendsto_alpha_zero`
  * Joint large-`F` limits (`d, F → ∞` and `d, F, F₀ → ∞`): `tendsto_arrayResponseClosed_design1_atTop`, `tendsto_arrayResponseClosed_design2_atTop`
  * Fixed-`F` broadside (`θ = 0`) limits: `tendsto_arrayResponseClosed_design1_theta_zero`, `tendsto_arrayResponseClosed_design2_theta_zero`
  * Exact fixed-`F` non-`sinc` limit: `tendsto_arrayResponseClosed_fixed_F_design1`, `tendsto_arrayResponseClosed_fixed_F_design2`

---

### 2. Lemma 2 & Appendix C: Focusing Window Formulas at Finite `F`

* **Compiled source**: `paper.tex:476–492` (Lemma 2, eqs. (15)–(16)) and `paper.tex:1414–1448` (Appendix C).
* **Note**: Lemma 2 writes exact equalities $v_c = \sin\phi$, $\Delta v = \frac{D_y\cos^2\phi}{d}$ (Design 1) and $\Delta v = D_y\bigl|\frac{1}{F_0} - \frac{\cos^2\phi}{d}\bigr|$ (Design 2). Appendix C derives these via first-order Taylor approximations in the large-focal-radius regime $F, F_0, d \gg D_y$. At finite `F`, the exact window edges $v_1, v_2$ defined by $\xi_1 = 0$ and $\xi_2 = 0$ satisfy the exact quadratic root formulas derived in Appendix C, whose center `(v₁ + v₂)/2` and width `|v₁ - v₂|` differ strictly from the asymptotic expressions.
* **Lean counterexamples** (`Papers/arxiv_2012_11161/ResponseAnalysis.lean`):
  * `Papers.arxiv_2012_11161.windowWidth_design1_ne_approx` (`F = 5, D_y = 1, d = 7, φ = 0`)
  * `Papers.arxiv_2012_11161.windowWidth_design2_ne_approx` (`F = 5, F₀ = 15, D_y = 1, d = 50, φ = 0`)
  * `Papers.arxiv_2012_11161.windowCenter_design2_ne_sin` (`F = 5, F₀ = 15, D_y = 1, d = 50, φ = π/6`)
  * Standing-assumption witness (`v₁, v₂ ∈ (-1, 1)` and unique `Complex.erf` zeros): `Papers.arxiv_2012_11161.window_uniqueness_cond_witness`
* **Proved repairs** (`Papers/arxiv_2012_11161/ResponseAnalysis.lean`):
  * Exact finite-`F` formulas: `windowCenter_eq_w6`, `windowWidth_eq_w7`, `windowWidth_eq_rationalized`
  * Asymptotic convergence as `F → ∞`: `tendsto_windowCenter_atTop`, `tendsto_windowWidth_atTop`

---

### 3. Section IV-A & Section VI-A: Complex vs. Real Gain Parameterization in the Fisher Matrix

* **Compiled source**: `paper.tex:627–667` (Section IV-A, eqs. (19)–(22)) and `paper.tex:1015–1016` (Section VI-A).
* **Note**:
  1. Equations (19)–(20) treat the complex path gains $g_l \in \mathbb{C}$ as single scalar coordinates in a $3L \times 3L$ real-part matrix $\frac{2}{\sigma^2}\mathcal{R}\{\partial \mathbf{h}^{\mathrm{H}}/\partial \bm{\eta}_l \cdot \partial \mathbf{h}/\partial \bm{\eta}_{l'}\}$ rather than separating $(\mathrm{Re}\,g_l, \mathrm{Im}\,g_l)$ into real coordinates of a $4L \times 4L$ Fisher matrix.
  2. Equation (21) writes $\mathbb{E}\{(\hat{\bm{\eta}} - \bm{\eta})^{\mathrm{H}}(\hat{\bm{\eta}} - \bm{\eta})\} \ge \mathbf{F}^{-1}(\bm{\eta})$, comparing a scalar trace expectation against a matrix inverse.
  3. Lines `1015–1016` index the $(2k-1, 2k-1)$ and $(2k, 2k)$ entries of $\mathbf{F}^{-1}(\bm{\eta})$ for $\mathrm{CRLB}(\mathbf{d})$ and $\mathrm{CRLB}(\bm{\phi})$ instead of the two polar parameter slots in the $4L$-dimensional real parameter vector $(\mathrm{Re}\,g_l, \mathrm{Im}\,g_l, d_l, \phi_l)_{l=1}^L$.
  Using the `3 × 3` matrix with single complex coordinate `g` drops the imaginary-gain row/column and therefore omits both the `Im(g)` variance and the Fisher cross-coupling between `Im(g)` and `d`.
* **Lean counterexamples** (`Papers/arxiv_2012_11161/PositionSensing.lean`, 5-antenna Design 1 channel with `λ = 1, F = 20, D_y = 2, σ = 1, d = 80, φ = 0, g ≠ 0` where both `paperComplexFIM3` and `exLensFisherMatrix` are `PosDef`):
  * `Papers.arxiv_2012_11161.paperComplexFIM3_gain_inv_lt_mvue_mse`: `(paperComplexFIM3 ...)⁻¹ 0 0` is strictly smaller (by a factor of `2`) than the exact MSE `σ² / ‖a‖²` of the globally unbiased complex-gain MVUE `complexGainMVUE`.
  * `Papers.arxiv_2012_11161.paperComplexFIM3_dist_inv_lt_exLensFisherMatrix_inv`: `(paperComplexFIM3 ...)⁻¹ 1 1` is strictly smaller than the true distance CRLB `(exLensFisherMatrix ...)⁻¹ (0, 2) (0, 2)`.
* **Proved repairs** (`Papers/arxiv_2012_11161/PositionSensing.lean`, `Papers/arxiv_2012_11161/PositionSensingEstimator.lean`, & `PaperLib/InformationTheory/FisherInformation/GaussianModel.lean`):
  * Full `4L`-real parameterization `(Re g_l, Im g_l, d_l, φ_l)` in `exLensChannelOfRealParams`, `4L × 4L` real Slepian–Bangs Fisher matrix `exLensFisherMatrix`, polar-to-Cartesian Jacobian `polarToCartJacobian` and inverse `polarToCartInvJacobian`, and Cartesian FIM `exLensCartFisherMatrix`.
  * Proved Loewner and trace Cramér–Rao inequalities under first-order local unbiasedness at `θ₀` (`𝔼_{θ₀}[est] = target(θ₀)` and `D(θ ↦ 𝔼_θ[est])(θ₀) = D target(θ₀)`, since exact neighborhood unbiasedness around `θ₀` cannot hold on the multiplicative complex-gain channel for `L ≥ 1` by real-analytic continuation to `g₀ = 0`): `positionErrorBound_sq_le_integral_sum_sq`, `positionErrorBound_le_sqrt_integral_sum_sq`, `distanceCRLB_sq_le_integral_sum_sq`, and `angleCRLB_sq_le_integral_sum_sq`, backed by the 5-antenna `PosDef` witness `exists_exLens_fisherMatrix_posDef`, explicit locally unbiased linear score estimators `exLensScoreParamEst` and `exLensScorePosEst` attaining exact CRLB equality (`integral_sq_sub_exLensScoreParamEst_eq`, `integral_norm_sq_sub_exLensScorePosEst_eq`), and joint non-vacuity/sharpness witness `exists_exLens_locallyUnbiased_crlb_witness`.

---

### 4. Section IV-B3: Factor of `2` in NOMP Score Gradient and Hessian

* **Compiled source**: `paper.tex:829–841` (Section IV-B3, eqs. (33) and (34)).
* **Note**: Differentiating $S(d,\phi,g) = 2\mathcal{R}\{\mathbf{r}_r^{\mathrm{H}} g \mathbf{a}(d,\phi)\} - \|g\mathbf{a}(d,\phi)\|^2$ (eq. (29), `paper.tex:780`) gives
  $$\frac{\partial S}{\partial x} = 2\,\mathcal{R}\!\left\{(\mathbf{r}_r - g\mathbf{a})^{\mathrm{H}} g\,\frac{\partial \mathbf{a}}{\partial x}\right\}, \qquad \frac{\partial^2 S}{\partial x \partial y} = 2\,\mathcal{R}\!\left\{(\mathbf{r}_r - g\mathbf{a})^{\mathrm{H}} g\,\frac{\partial^2 \mathbf{a}}{\partial x \partial y} - |g|^2 \frac{\partial \mathbf{a}^{\mathrm{H}}}{\partial x}\frac{\partial \mathbf{a}}{\partial y}\right\},$$
  whereas eqs. (33) and (34) omit the leading factor of `2` on both formulas.
* **Lean counterexamples** (`Papers/arxiv_2012_11161/LocationEstimation.lean`):
  * `Papers.arxiv_2012_11161.paperNewtonGradFormula_ne_deriv` and `Papers.arxiv_2012_11161.exists_exLens_paperNewtonGradFormula_ne_deriv`
  * `Papers.arxiv_2012_11161.paperNewtonHessFormula_ne_second_deriv` and `Papers.arxiv_2012_11161.exists_exLens_paperNewtonHessFormula_ne_second_deriv`
* **Proved repairs** (`Papers/arxiv_2012_11161/LocationEstimation.lean`):
  * Exact first and second partial derivatives `trueNewtonGradFormula`, `trueNewtonHessFormula`, `hasDerivAt_dompScore_arrayResponseVec_d`, `hasDerivAt_dompScore_arrayResponseVec_phi`, `hasDerivAt_deriv_dompScore_arrayResponseVec_dd`, `hasDerivAt_deriv_dompScore_arrayResponseVec_dphi`, `hasDerivAt_deriv_dompScore_arrayResponseVec_phid`, `hasDerivAt_deriv_dompScore_arrayResponseVec_phiphi`.
  * Cancellation in the Newton update (eq. (32)): `newtonRefineStep_two_smul` and `newtonRefineStep_true_eq_paper` prove `H⁻¹ grad` is identical with or without the factor of `2`.

---

### 5. Section V-A: Unit-Sphere Constrained MSE vs. Unconstrained MSE and Unit-Sphere SINR/Rate

* **Compiled source**: `paper.tex:966–976` (Section V-A, eqs. (45)–(46)).
* **Note**: Equation (45) states that the combiner in eq. (46), $\mathbf{u}_k^* = \mathbf{R}_{rr}^{-1}\mathbf{R}_{rs} / \|\mathbf{R}_{rr}^{-1}\mathbf{R}_{rs}\|$, solves $\arg\min_{\|\mathbf{u}_k\|=1} \mathbb{E}\{|\mathbf{u}_k^{\mathrm{H}} \tilde{\mathbf{r}}_s - s_k|^2\}$. In fact, the unnormalized combiner $\mathbf{R}_{rr}^{-1}\mathbf{R}_{rs}$ minimizes unconstrained MSE $\mathbb{E}\{|\mathbf{w}^{\mathrm{H}} \tilde{\mathbf{r}}_s - s_k|^2\}$, and its unit-norm normalization $\mathbf{u}_k^*$ maximizes per-user SINR and achievable rate on $\|\mathbf{u}_k\|=1$, whereas $\mathbf{u}_k^*$ does not in general minimize MSE over the unit sphere $\|\mathbf{u}_k\|=1$.
* **Lean counterexamples** (`Papers/arxiv_2012_11161/MultiUser.lean`):
  * `Papers.arxiv_2012_11161.not_mmseCombiner_minimizes_unitSphere_mse` (explicit 2-user channel)
  * `Papers.arxiv_2012_11161.exists_exLens_not_mmseCombiner_minimizes_unitSphere_mse` (physical 5-antenna Design 2 ExLens with 2 selected RF chains, `F₀ = 15, F = 5, D_y = 9/4, λ = 1, σ² = 1`)
* **Proved repairs** (`Papers/arxiv_2012_11161/MultiUser.lean`):
  * Unconstrained MSE optimality of `mmseUnnormalizedCombiner`: `unconstrained_mmse_optimal`, `unconstrained_mmse_strict_optimal`
  * Unit-sphere SINR and rate optimality of normalized `mmseCombiner`: `sinr_le_mmseCombiner`, `achievableRate_le_mmseCombiner`, `sumRate_le_mmseCombiner`

---

### 6. Appendix D: Omitted Minus Sign in `∂am_n / ∂d_l`

* **Compiled source**: `paper.tex:1474–1477` (Appendix D).
* **Note**: Since $am_n = \frac{\sqrt{\pi}}{2\sqrt{\alpha}}$ and $\frac{\partial \alpha}{\partial d_l} = \frac{\pi \cos^2\phi_l}{\lambda d_l^2}$, differentiating gives
  $$\frac{\partial am_n}{\partial d_l} = -\frac{\pi\sqrt{\pi}\cos^2\phi_l}{4\lambda d_l^2 \alpha\sqrt{\alpha}},$$
  whereas the Appendix D formula omits the leading minus sign.
* **Lean counterexample** (`Papers/arxiv_2012_11161/ResponseDerivatives.lean`, `design = .design1, λ = 0.01, F = 5, v = 1, d = 10, φ = 0`):
  * `Papers.arxiv_2012_11161.paperDamdFormula_ne_deriv`
* **Proved repair** (`Papers/arxiv_2012_11161/ResponseDerivatives.lean`):
  * `dAmplitudeFactor_dd_val` (with leading `-`) and `hasDerivAt_amplitudeFactor_d`, together with all remaining Appendix D derivatives (`hasDerivAt_amplitudeFactor_phi`, `hasDerivAt_phaseFactor_d`, `hasDerivAt_phaseFactor_phi`, `hasDerivAt_windowTerm_d`, `hasDerivAt_windowTerm_phi`, `hasDerivAt_arrayResponseVec_d`, `hasDerivAt_arrayResponseVec_phi`).

## Source & Attribution

- **Title**: *Communication and Localization with Extremely Large Lens Antenna Array*
- **Author(s)**: Jie Yang, Yong Zeng, Shi Jin, Chao-Kai Wen, Pingping Xu
- **Copyright**: Copyright © 2020 Jie Yang, Yong Zeng, Shi Jin, Chao-Kai Wen, Pingping Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.11161 (`arXiv:2012.11161v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

* **Axiom status**: Every definition, theorem, lemma, and counterexample in `Papers.arxiv_2012_11161.*` and `PaperLib.InformationTheory.FisherInformation.GaussianModel` compiles **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only.
* **Mathematical content formalized**: Sections I–V, the localization/communication metrics and single-user MRC–MMSE equivalence of Section VI, and Appendices A–D of `paper.tex` (`arXiv:2012.11161v1`), built on canonical carriers from `Mathlib`, `TauCeti.Probability.Distributions.Gaussian.ProperComplex`, `PaperLib.Analysis.SpecialFunctions`, `PaperLib.InformationTheory.FisherInformation`, and the new reusable module `PaperLib.InformationTheory.FisherInformation.GaussianModel`. (In Design 2, `leftFocalPoint F₀` is placed at `[-F₀, 0]` matching `paper.tex:571` and Figure 2(b), and `norm_posLeftFocalPoint_sub_lensPoint` confirms identical lens distance `√(F₀² + y²)` for `[F₀, 0]` as printed at `paper.tex:329`.)
* **Non-theorem empirical/simulation boundaries**: Monte Carlo simulation curves and parameter draws in Section VI (Figs. 3–10, random uniform UE generation over 1000 realizations), heuristic power-threshold antenna selection rules, and the approximate Gram–Schmidt hybrid precoding ULA simulation configuration in Section V-B / VI-B are numerical evaluation protocols rather than proved theorems and are outside theorem scope, while all underlying analytical definitions (`distanceCRLB`, `angleCRLB`, `positionErrorBound`, `sampleRMSE`, `channelNMSE`, `sinr`, `achievableRate`, `sumRate`, `ulaArrayResponseVec`) and theorems are formalized.
* **Amended statement discrepancies**: Six compiled formulas/claims in `paper.tex` (`arXiv:2012.11161v1`) have verified discrepancies under the stated hypotheses. Rather than weakening or leaving downstream theorems conditional on false identities, each discrepancy is paired with a compiling standard-Lean-axioms counterexample on genuine ExLens carriers AND a sharp amended formulation/proof carrying all downstream derivations ([Formalization Notes](#formalization-notes)):
  1. **Lemma 1 (eq. (12), `paper.tex:435–448`; Appendix B `paper.tex:1338–1373`)**: fixed-`F` non-convergence for `θ ≠ 0` (`Papers.arxiv_2012_11161.jaClosed_fixed_F_ne_farField_witness`, `Papers.arxiv_2012_11161.not_tendsto_arrayResponseClosed_eq_farField_design1`, `Papers.arxiv_2012_11161.not_tendsto_arrayResponseClosed_eq_farField_design2`); repaired via `α → 0` / `d, F → ∞` / `θ = 0` limits.
  2. **Lemma 2 (eqs. (15)–(16), `paper.tex:476–492`; Appendix C `paper.tex:1414–1448`)**: exact equality vs. `F → ∞` asymptotics (`Papers.arxiv_2012_11161.windowWidth_design1_ne_approx`, `Papers.arxiv_2012_11161.windowWidth_design2_ne_approx`, `Papers.arxiv_2012_11161.windowCenter_design2_ne_sin`); repaired via exact finite-`F` formulas and `F → ∞` convergence.
  3. **Section IV-A (eqs. (19)–(22), `paper.tex:627–667`; Section VI-A `paper.tex:1015–1016`)**: `3L × 3L` complex-gain Fisher matrix underestimating MVUE gain MSE and distance CRLB (`Papers.arxiv_2012_11161.paperComplexFIM3_gain_inv_lt_mvue_mse`, `Papers.arxiv_2012_11161.paperComplexFIM3_dist_inv_lt_exLensFisherMatrix_inv`); repaired via `4L × 4L` real parameterization `(Re g_l, Im g_l, d_l, φ_l)` with first-order locally unbiased CRLBs and constructive score-estimator equality witnesses (`exists_exLens_locallyUnbiased_crlb_witness`).
  4. **Section IV-B3 (eqs. (33)–(34), `paper.tex:829–841`)**: omitted factor of `2` in NOMP gradient and Hessian (`Papers.arxiv_2012_11161.paperNewtonGradFormula_ne_deriv`, `Papers.arxiv_2012_11161.exists_exLens_paperNewtonGradFormula_ne_deriv`, `Papers.arxiv_2012_11161.paperNewtonHessFormula_ne_second_deriv`, `Papers.arxiv_2012_11161.exists_exLens_paperNewtonHessFormula_ne_second_deriv`); proved to cancel in the Newton step (`newtonRefineStep_true_eq_paper`).
  5. **Section V-A (eqs. (45)–(46), `paper.tex:966–976`)**: normalized MMSE failing to minimize unit-sphere constrained MSE (`Papers.arxiv_2012_11161.not_mmseCombiner_minimizes_unitSphere_mse`, `Papers.arxiv_2012_11161.exists_exLens_not_mmseCombiner_minimizes_unitSphere_mse`); repaired via unconstrained MSE optimality (`unconstrained_mmse_optimal`) and unit-sphere SINR/sum-rate optimality (`sinr_le_mmseCombiner`, `sumRate_le_mmseCombiner`).
  6. **Appendix D (`paper.tex:1474–1477`)**: omitted leading minus sign in `∂am_n / ∂d_l` (`Papers.arxiv_2012_11161.paperDamdFormula_ne_deriv`); repaired in `hasDerivAt_amplitudeFactor_d` and used in the FIM derivative bridge.

## Module Map

| File | Mathematical Scope |
|:--- |:--- |
| `Papers/arxiv_2012_11161.lean` | Umbrella export of all paper modules under `Papers.arxiv_2012_11161` |
| `Papers/arxiv_2012_11161/Geometry.lean` | 2D geometry (`sourcePoint`, `lensPoint`, `focalPoint`, `leftFocalPoint`, `arcPoint`), `LensDesign`, exact integral response (`receivedSignal`, `arrayResponseExactNormalized`), closed-form Fresnel identity (`jaIntegral_eq_jaClosed_all`), discrete focal-arc sampling (`arrayResponseVec`), `farFieldArrayResponse`, `singleUEChannel` |
| `Papers/arxiv_2012_11161/ResponseAnalysis.lean` | Fresnel approximation error bounds & asymptotics (Theorem 1 / Appendix A), continuity of `jaClosed`, far-field `sinc` limits & main-lobe width `2 / electricalLength` (Section III / Lemma 1 / Appendix B), fixed-`F` counterexamples, focusing window edges/zeros/asymptotics & `|φ|`-monotonicity (Lemma 2 / Section III-C / Appendix C) |
| `Papers/arxiv_2012_11161/ResponseDerivatives.lean` | Closed-form (`α ≠ 0`) and universal (`lam ≠ 0`, `d ≠ 0`) first/second partial derivatives and Fréchet derivatives of `jaIntegral`, `arrayResponseEntry`, and `arrayResponseVec`, plus Appendix D sign counterexample |
| `Papers/arxiv_2012_11161/PositionSensing.lean` | `4L × 4L` real-parameterized Slepian–Bangs FIM `exLensFisherMatrix`, polar-to-Cartesian Jacobian `polarToCartJacobian` & `exLensCartFisherMatrix`, `positionErrorBound`, `distanceCRLB`, `angleCRLB`, locally unbiased CRLBs, `sampleRMSE`, `channelNMSE`, 5-antenna positive-definiteness witness, and `3L × 3L` complex-FIM counterexamples |
| `Papers/arxiv_2012_11161/PositionSensingEstimator.lean` | Locally unbiased first-order linear score estimators `exLensScoreParamEst` and `exLensScorePosEst`, regularity/mean-derivative/CRLB-equality theorems, and 5-antenna non-vacuity and sharpness witness `exists_exLens_locallyUnbiased_crlb_witness` |
| `Papers/arxiv_2012_11161/MultiUser.lean` | Multi-user channel & `W_RF` antenna selection, Gaussian noise covariance invariance, SINR & sum-rate, MRC and MMSE unit-sphere optimality, unconstrained MMSE optimality, single-user MRC=MMSE equality, unit-sphere MSE counterexamples, spherical-wave ULA response & far-field limit |
| `Papers/arxiv_2012_11161/LocationEstimation.lean` | ML residual equivalence with proper complex Gaussian likelihood, Stage 1 window-edge LSQ & exact recovery, Stage 2 DOMP score/GLRT/grid minimization, Stage 3 NOMP Newton step, exact 1st/2nd derivatives of `dompScore`, factor-of-2 cancellation, and monotone residual acceptance |
| `PaperLib/InformationTheory/FisherInformation/GaussianModel.lean` | Reusable paper-independent theory of `properComplexGaussianLocationModel`, `L²` score operators, Hellinger quadratic-mean differentiability, Slepian–Bangs Fisher matrix, multivariate Loewner/trace Cramér–Rao bounds, and `Fin 2 → ℝ` domain witnesses |

## Section-by-Section Coverage (`paper.tex`, `arXiv:2012.11161v1`)

* **Section I & III-B (`R = 2D² / λ`)**: `rayleighDistance` (`Geometry.lean`).
* **Section II (eqs. (1)–(7), Table I, eq. (10))**: `sourcePoint`, `lensPoint`, `focalPoint`, `leftFocalPoint`, `arcPoint`, `LensDesign`, `incidentSignal`, `lensPhaseShift`, `totalPhaseShift`, `receivedSignal`, `arrayResponseExact`, `arrayResponseExactNormalized`, `discreteNumAntennas`, `discreteSinTheta`, `arrayResponseEntry`, `arrayResponseVec`.
* **Theorem 1 (eq. (8), Appendix A)**: `jaIntegral_eq_jaClosed_all` (`Geometry.lean`), `norm_arrayResponseExactNormalized_sub_closed_le`, `tendsto_arrayResponseExactNormalized_sub_closed_design1`, `tendsto_arrayResponseExactNormalized_sub_closed_design2`, `tendsto_arrayResponseClosed_design2_to_design1` (`ResponseAnalysis.lean`).
* **Section III (Lemma 1, Lemma 2, Appendices B–C)**: `farFieldArrayResponse`, `farFieldMainLobe_nulls_and_width`, `tendsto_arrayResponseClosed_design1_atTop`, `tendsto_arrayResponseClosed_design2_atTop`, `tendsto_arrayResponseClosed_design1_theta_zero`, `tendsto_arrayResponseClosed_design2_theta_zero`, `erf_windowArg1_eq_zero_iff`, `erf_windowArg2_eq_zero_iff`, `existsUnique_erf_windowArg1_mem_Ioo`, `existsUnique_erf_windowArg2_mem_Ioo`, `windowCenter_eq_w6`, `windowWidth_eq_w7`, `tendsto_windowCenter_atTop`, `tendsto_windowWidth_atTop`, `windowWidthApprox_design1_antitoneOn_Icc`, `windowWidthApprox_design2_monotoneOn_Icc` (`ResponseAnalysis.lean`).
* **Section IV-A & Appendix D (eqs. (17)–(22))**: `hasDerivAt_arrayResponseVec_d_all`, `hasDerivAt_arrayResponseVec_phi_all`, `hasFDerivAt_arrayResponseVec`, `arrayResponseSecondDerivVecDPhi_eq_PhiD` (`ResponseDerivatives.lean`); `receiveSNR`, `exLensFisherMatrix`, `exLensCartFisherMatrix`, `positionErrorBound_le_sqrt_integral_sum_sq`, `exists_exLens_fisherMatrix_posDef` (`PositionSensing.lean`); `exLensScoreParamEst`, `exLensScorePosEst`, `exists_exLens_locallyUnbiased_crlb_witness` (`PositionSensingEstimator.lean`).
* **Section IV-B (eqs. (23)–(35))**: `properComplexGaussianPDF_le_iff_mlResidualNormSq_ge`, `windowLSQEstimator`, `windowCoarseAngle_exact`, `windowCoarseDistance_exact`, `windowUnionGrid`, `dompOptimalGain`, `dompScore_le_dompOptimalGain`, `exists_dompGridMinResidual`, `hasDerivAt_dompScore_arrayResponseVec_d`, `hasDerivAt_deriv_dompScore_arrayResponseVec_dd`, `newtonRefineStep_true_eq_paper`, `nompRefineOrKeep_residual_le`, `mlResidualNormSq_update_nompRefineOrKeep_le` (`LocationEstimation.lean`).
* **Section V & Section VI (eqs. (36)–(47))**: `userChannel`, `antennaSelectionMatrixC`, `map_antennaSelection_noise_properComplexGaussianMeasure`, `sinr`, `achievableRate`, `sumRate`, `mrcCombiner`, `norm_inner_sq_le_mrcCombiner`, `rxAutocorr_posDef`, `unconstrained_mmse_optimal`, `sinr_le_mmseCombiner`, `achievableRate_le_mmseCombiner`, `sumRate_le_mmseCombiner`, `mmseCombiner_finOne_eq_mrcCombiner`, `ulaArrayResponseVec`, `tendsto_ulaArrayResponseVec` (`MultiUser.lean`); `distanceCRLB`, `angleCRLB`, `sampleRMSE`, `channelNMSE` (`PositionSensing.lean`).
