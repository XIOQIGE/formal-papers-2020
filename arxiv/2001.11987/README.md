# Formalization of *How $Not$ to Compute a Fourier Transform* (`arXiv:2001.11987v1`)

Lean 4 formalization of J. A. Grzesik, *How $Not$ to Compute a Fourier Transform* (`arXiv:2001.11987v1`, `math.GM`), placed entirely inside `namespace Papers.arxiv_2001_11987` and built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Complex.hankelH2`, `Complex.hankelH1`, `Complex.besselJ`, `Complex.besselY`, `Complex.besselK`, `Real.besselK`, `Real.eulerMascheroniConstant`, and `TemperedDistribution`).

All compiled definitions, constructions, lemmas, equations, analytic continuations, boundary limits, and theorems in `arXiv:2001.11987v1` are formalized and proved without `sorry` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Zero external `megatheorem` axioms or conjecture axioms are used. Footnote 6's remark that Equations (16)–(17) were cross-checked in Mathematica and the prose remark in Section 5 regarding numerical quadrature inaccuracies for Equation (30) describe external computer-algebra / numerical checks rather than mathematical theorems; the analytical formulas Equations (16)–(17), the `(C, D)` linear system (31)–(32), and its exact node-pair self-consistency (`solveCD_unconditional_selfConsistent`) are all formally proved.

## Source & Attribution

- **Title**: *How $Not$ to Compute a Fourier Transform*
- **Author(s)**: J. A. Grzesik
- **Copyright**: Copyright © 2020 J. A. Grzesik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.11987 (`arXiv:2001.11987v1`); arXiv math.GM (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2001_11987/Defs.lean` | Standing domains (`WaveNumberDomain`, `StripDomain`, `SlitDomain`), square-root branch `branchSqrtSubSq`, Hankel bounds & logarithmic close-in asymptotics, integrability, and integral definitions |
| `Papers/arxiv_2001_11987/DifferentialEquation.lean` | Section 2 derivation from Bessel's ODE (Eq. (3)) to PDE (Eq. (4)), scaling ODEs (Eqs. (5)–(6)), and general solution `scaledGeneralSolution` (Eq. (7)) |
| `Papers/arxiv_2001_11987/LaplaceAuxiliary.lean` | Section 3 Laplace integrals (Eqs. (10)–(18)) and convergence of the Abel-damped Dirichlet integral to `π / 2` |
| `Papers/arxiv_2001_11987/AsymptoticCloseIn.lean` | Section 3 Abel-damped close-in Hankel expansion and uniform `w → +∞` limit `w * L(k, w) → i` (Eqs. (9), (19)) |
| `Papers/arxiv_2001_11987/AsymptoticConstants.lean` | Section 3 large-`w` general-solution asymptotic (Eq. (8)) and determination `(A, B) = (i, 0)` |
| `Papers/arxiv_2001_11987/Remarks.lean` | Section 5 conjugation (`H_0^{(1)}`), formal divergence/non-integrability remarks (Eqs. (25)–(27)), vanishing logarithmic remainder (Eqs. (28)–(29)), and `(C, D)` linear system (Eqs. (30)–(32)) |
| `Papers/arxiv_2001_11987/MainResult.lean` | Equation (1), slit-plane analytic continuation (Footnote 3), non-dissipative boundary limits `Im k ↑ 0` (Footnote 1), Section 5 `H_0^{(1)}` conjugate theorem/continuation/limits, and unconditional `(C, D)` self-consistency |
| `Papers/arxiv_2001_11987/GreensFunction.lean` | Section 4 2D Helmholtz fundamental solution PDE `(∇² + k²) G = δ` in `TemperedDistribution` (Eq. (20)) |
| `Papers/arxiv_2001_11987/GreensFunctionFourier.lean` | Section 4 1D Fourier transform `G̃(w, y)` and reduced tempered ODE `(∂_y^2 + k^2 - w^2) G̃(w, ·) = δ` (Eqs. (21)–(22)) |
| `Papers/arxiv_2001_11987/GreensFunctionSolution.lean` | Section 4 distributional ODE uniqueness, explicit solution `G̃(w, y)` (Eq. (23)), evaluation at `y = 0`, and Green's-function proof of Eq. (1) (Eq. (24)) |

## Correspondence to Source (`arXiv:2001.11987v1`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2001_11987` |
| :--- | :--- |
| Section 1, Footnote 1 (`Re k > 0`, `Im k ≤ 0`, dissipation & `Im k ↑ 0` limits) | `WaveNumberDomain`, `tendsto_hankelCosTransform_subcritical`, `tendsto_hankelCosTransform_supercritical` |
| Section 1, Eq. (1) & Footnote 2 (`L(k, w) = 1 / √(k² - w²)`, `√(k² - 0²) = k`) | `hankelCosTransform`, `branchSqrtSubSq`, `branchSqrtSubSq_zero`, `hankelCosTransform_eq`, `hankelCosTransform_eq_of_waveNumberDomain`, `hankelCosTransform_ofReal_pos` |
| Section 1, Footnote 3 (slit `w`-plane analytic continuation from `|Im w| < |Im k|`) | `StripDomain`, `SlitDomain`, `isPathConnected_slitDomain`, `hankelCosTransformExt`, `analyticOnNhd_hankelCosTransformExt`, `hankelCosTransformExt_eq_on_strip`, `unique_analyticContinuation_slitDomain` |
| Section 1, Eq. (2) (`L(k, w) = F(k/w) / w`) | `scaledTransform`, `hankelCosTransform_eq_div_mul_scaledTransform`, `scaledTransform_eq_hankelCosTransform_one` |
| Section 2, Eq. (3) (`(k ∂_k^2 + ∂_k + x^2 k) H_0^{(2)}(kx) = 0`) | `besselODE_hankelH2_zero_mul` |
| Section 2, Eq. (4) (`(k ∂_k^2 + ∂_k - k ∂_w^2) L(k, w) = 0`) | `pde_hankelCosTransform` |
| Section 2, Eqs. (5)–(6) & Footnote 4 (scaling ODEs for `F(ζ)`) | `ode_scaledTransform`, `ode_scaledTransform_condensed`, `scaledTransform_firstIntegral` |
| Section 2, Eq. (7) (general solution `F(ζ)`) | `scaledGeneralSolution`, `ode_scaledGeneralSolution`, `exists_scaledTransform_eq_generalSolution`, `exists_scaledTransform_eq_scaledGeneralSolution` |
| Section 3, Eq. (8) (large-`w` asymptotic of general solution) | `tendsto_generalSolution_asymptotic` |
| Section 3, Eq. (9) & Footnote 5 (Abel-damped close-in Hankel expansion) | `tendsto_hankelH2_zero_sub_log`, `tendsto_abel_scaledTransform`, `tendsto_abel_hankelCosTransform`, `tendsto_abel_closeInApprox`, `closeInRemainder`, `tendsto_mul_hankelCosTransform_atTop_closeIn` |
| Section 3, Eq. (10) (`∫₀^∞ e^{-βx} cos(x) dx = β / (1 + β²)`) | `integral_exp_neg_mul_cos`, `tendsto_integral_exp_neg_mul_cos` |
| Section 3, Eq. (11) (IBP for `∫₀^∞ e^{-βx} cos(x) log(x) dx` & Dirichlet limit `π / 2`) | `integral_exp_neg_mul_cos_mul_log`, `integral_exp_neg_mul_sin_div_eq`, `tendsto_integral_exp_neg_mul_sin_div` |
| Section 3, Eqs. (12)–(13) (`M(β, ξ)` and `N(η) = M(η, 1)`) | `laplaceSinLog`, `laplaceSinLogSlice` |
| Section 3, Eq. (14) (`M_{ββ} + M_{ξξ} = 0`) | `harmonic_laplaceSinLog` |
| Section 3, Eq. (15) (scaling identity for `M(β, ξ)`) | `laplaceSinLog_scaling` |
| Section 3, Eq. (16) & Footnote 6 (reduced ODE for `((1 + η²) N(η))''`) | `deriv_deriv_mul_laplaceSinLogSlice` |
| Section 3, Eq. (17) & Footnotes 6–7 (`N(η)` with constants `C, D`) | `exists_constants_laplaceSinLogSlice_eq` |
| Section 3, Eq. (18) (`β M(β, 1) = β N(β) → 0` as `β ↓ 0+`) | `tendsto_mul_laplaceSinLogSlice` |
| Section 3, Eq. (19) (`A = i`, `B = 0`, `w L(k, w) → i`) | `constants_eq_zero_and_I`, `tendsto_mul_hankelCosTransform_atTop_of_generalSolution`, `scaledTransform_eq_I_div_sqrt`, `tendsto_mul_hankelCosTransform_atTop` |
| Section 4, Eq. (20) & Footnote 8 (`(∇² + k²) G = δ(x) δ(y)` for `G = i H_0^{(2)}(kρ) / 4`) | `helmholtzGreen2D`, `helmholtzGreen2DTempered`, `helmholtzGreen2DTempered_pde` |
| Section 4, Eqs. (21)–(22) (`G̃(w, y)` and `(∂_y^2 + k^2 - w^2) G̃(w, ·) = δ`) | `helmholtzGreen1DFourier`, `integrable_helmholtzGreen1DFourier_integrand`, `continuous_helmholtzGreen1DFourier`, `helmholtzGreen1DFourierTempered`, `helmholtzGreen1DFourierTempered_pde` |
| Section 4, Eq. (23) (uniqueness and explicit formula for `G̃(w, y)`) | `helmholtzGreen1DExplicit`, `helmholtzGreen1DExplicitTempered`, `eq_zero_of_laplacian_add_sq_eq_zero`, `helmholtzGreen1DFourierTempered_eq_explicit`, `helmholtzGreen1DFourier_eq` |
| Section 4, Eq. (24) (`L(k, w) = -2i G̃(w, 0) = 1 / √(k² - w²)`) | `helmholtzGreen1DFourier_zero_eq`, `hankelCosTransform_eq_of_greensFunction` |
| Section 5, conjugate `H_0^{(1)}` theorem (`Im k > 0`, strip `|Im w| < Im k`, slit continuation, `Im k ↓ 0+`) | `star_hankelH2_zero`, `hankelH1_zero_eq_star_hankelH2`, `integral_hankelH1_zero_mul_cos_eq_star`, `hankelH1CosTransform_eq`, `isPathConnected_slitDomain_of_im_pos`, `unique_hankelH1_analyticContinuation_slitDomain`, `tendsto_hankelH1CosTransform_subcritical`, `tendsto_hankelH1CosTransform_supercritical` |
| Section 5, Eq. (25) (`∫₀^∞ e^{-βx} sin(x) dx = 1 / (1 + β²)`) | `integral_exp_neg_mul_sin`, `tendsto_integral_exp_neg_mul_sin` |
| Section 5, Eqs. (26)–(27) (non-existence of un-damped `sin x`, `cos x`, `sin x log x`, `cos x log x` integrals) | `not_tendsto_intervalIntegral_sin`, `not_tendsto_intervalIntegral_cos`, `not_integrableOn_sin_Ioi`, `not_integrableOn_cos_Ioi`, `not_tendsto_intervalIntegral_sin_mul_log`, `not_tendsto_intervalIntegral_cos_mul_log`, `not_integrableOn_sin_mul_log_Ioi`, `not_integrableOn_cos_mul_log_Ioi` |
| Section 5, Eqs. (28)–(29) (higher-order `x^{2r}` logarithmic remainder `Δ = 0`) | `tendsto_integral_exp_neg_mul_pow_two_mul_cos`, `hasSum_odd_pow_eq_div_one_add_sq`, `deltaLogRemainder`, `deltaLogRemainder_eq_zero` |
| Section 5, Eqs. (30)–(32) (`(C, D)` linear system, inverse matrix, and node-pair self-consistency) | `cdMatrix`, `cdInvMatrix`, `cdRhs`, `solveCD`, `cdMatrix_inv`, `cdMatrix_mulVec_solveCD`, `eq_solveCD_of_cdMatrix_mulVec`, `solveCD_eq_of_formula`, `solveCD_selfConsistent`, `solveCD_unconditional_selfConsistent` |

## Formalization Notes

None.

## Verification

Verified on Lean v4.36.0 with zero `sorry`s and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `lake build --no-ansi -q Papers_arxiv_2001_11987`
