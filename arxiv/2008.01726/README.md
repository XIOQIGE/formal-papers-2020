# General Solution For Generalised Newell–Whitehead–Segel Equations

Lean 4 formalization of Luisiana X. Cundin, *"General Solution For Generalised Newell-Whitehead-Segel Equations"* ([`arXiv:2008.01726v1`](https://arxiv.org/abs/2008.01726), `math-ph` / `math.MP`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following statement discrepancies occur in the compiled LaTeX source (`2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex`, `arXiv:2008.01726v1`) under the paper's standing assumptions ($D > 0$, $t > 0$, $p \in \mathbb{Z}_{>1}$). Each item is accompanied by a compiling genuine-carrier counterexample in `Papers/arxiv_2008_01726/ErrataCounterexamples.lean` (or `ConvolutionalComplications.lean`) and, where applicable, a proved amended formulation.

---

### 1. Subcritical Singularity-Time Formula

- **Source location**: Section 2.1, eq.  and surrounding discussion (`2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex:448–459`, `arXiv:2008.01726v1`).
- **Source statement**:
  $$t_0 = \frac{\log \left|\frac{\epsilon}{\epsilon - b}\right|}{b p - b},$$
  with the surrounding prose asserting that $t_0 \le 0$ for $0 \le |\epsilon| \le 1$ and that roots on $[0, \infty)$ occur specifically for $\epsilon > C(s) = 1$.
- **Note**: Because of the absolute value inside the logarithm, for subcritical positive couplings $0 < \epsilon < b$ (already at $b = 1$, e.g. $\epsilon = 2/3$), $|\epsilon / (\epsilon - b)| > 1$, so $t_0 > 0$ even though $h_{\mathrm{specific}}(s, t) = 1 - \frac{\epsilon}{b + D(2\pi s)^2} + \epsilon \frac{e^{-(p-1)(D(2\pi s)^2 t + b t)}}{b + D(2\pi s)^2}$ stays strictly positive for all $t \ge 0$ and never vanishes. Moreover, for general $b > 0$, the exact threshold for a positive root of $h_{\mathrm{specific}}(0, \cdot)$ is $\epsilon > b$ rather than $\epsilon > 1$.
- **Counterexample and formalization**:
  - `counterexample_singularityTime_subcritical` (`ErrataCounterexamples.lean`) proves at $D = 1$, $b = 1$, $\epsilon = 2/3$, $p = 2$ that `singularityTime 1 (2 / 3) 2 = Real.log 2 > 0`, while `convolutionalSpecificH 1 1 (2 / 3) 2 0 t > 0` for every $t \ge 0$.
  - `convolutionalSpecificH_pos_of_nonneg_le` and `singularityTime_is_root` (`ConvolutionalAnalysis.lean`) prove strict positivity for $0 \le \epsilon \le b$ and the unique positive root at `singularityTime b ε p` for $0 < b < \epsilon$.

---

### 2. Forced Nonlinear Convolutional Formula

- **Source location**: Section 2.2 (`2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex:486–496`, `arXiv:2008.01726v1`).
- **Source statement**:
  $$u(s, t) = e^{-D(2\pi s)^2 t} e^{-b t} h(s, t)^{-1/(p-1)} \int k(s, t) e^{D(2\pi s)^2 t} e^{b t} h(s, -t)^{-1/(p-1)}\, dt + B(s) e^{-D(2\pi s)^2 t} e^{-b t} h(s, t)^{-1/(p-1)}.$$
- **Note**: First, the prefactor contains an extra factor $e^{-b t}$ alongside $h(s, t)^{-1/(p-1)}$ (unlike the unforced Bernoulli solution $g(s, t) h(s, t)^{-1/(p-1)}$ in ), so even with zero forcing $k = 0$ the homogeneous term fails the Fourier PDE when $b \neq 0$. Second, even when $b = 0$ (so $e^{-bt} = 1$), the inhomogeneous equation $\partial_t \hat{u} + (D(2\pi s)^2 + b)\hat{u} - \epsilon \hat{u}^p = k(s, t)$ is nonlinear and is not solved by linear-type superposition via $h(s, t)^{-1/(p-1)} \int k\, g^{-1} h(s, -t)^{-1/(p-1)}\, dt$.
- **Counterexample**:
  - `counterexample_forced_nonlinear_homog` (`ErrataCounterexamples.lean`) verifies at $D = 1, b = 1, \epsilon = 1, p = 2, C = 1, B = 1, k = 0, s = 0, t = 1$ that `convolutionalKernelH 1 1 1 2 (fun _ ↦ 1) 0 t = 1`, `uTrue = 1` solves `fourierConvolutionalNWS 1 1 1 2`, while the claimed formula $e^{-t}$ leaves nonzero residual $-(e^{-1})^2 \neq 0$.
  - `counterexample_forced_nonlinear_inhomog` (`ErrataCounterexamples.lean`) verifies at $D = 1, b = 0, \epsilon = 1, p = 2, C = 1, B = 0, k = 1, s = 0$ that `convolutionalKernelH 1 0 1 2 (fun _ ↦ 1) 0 t = 1 - t`, so the claimed formula $(1 - \tau)^{-1} \log(1 + \tau)$ fails $u' - u^2 = 1$ at $\tau = 1/2$.
  - (In Section 2, line 374 also prints a stray factor $e^{b(p-1)t}$ inside an intermediate display for $h'$; line 375 and the theorem statement itself use the exact derivative proved in `hasDerivAt_convolutionalKernelH`.)

---

### 3. Spatial First-Order Convolutional Fisher Expansion (`2D` vs `2t`)

- **Source location**: Section 2.3 (`2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex:571, 577–583`, `arXiv:2008.01726v1`).
- **Source statement**: After expanding the frequency-space solution at first order in $\epsilon$ as
  $$u(s, t) \approx e^{-D(2\pi s)^2 t} e^{-bt} + \epsilon \frac{e^{-D(2\pi s)^2 t} e^{-bt}}{b + D(2\pi s)^2} - \epsilon \frac{e^{-2 D(2\pi s)^2 t} e^{-2bt}}{b + D(2\pi s)^2},$$
  lines 580–582 invert the third term by doubling the diffusivity $D \mapsto 2D$ in the `erfc` resolvent kernel (`\sqrt{b / 2D}`, `\sqrt{2Db}`, `2\sqrt{2Dt}`).
- **Note**: The frequency expression $e^{-2 D (2\pi s)^2 t} / (b + D(2\pi s)^2)$ has denominator $b + D(2\pi s)^2$ (with $D$, not $2D$) and Gaussian exponent $-D(2\pi s)^2 (2t)$, so its exact inverse Fourier transform substitutes $t \mapsto 2t$ into `erfcResolventKernel D b x`, whereas substituting $D \mapsto 2D$ shifts the Fourier denominator to $b + 2 D(2\pi s)^2$.
- **Counterexample and formalization**:
  - `fourier_erfcResolventKernel_two_mul_D_ne` (`ConvolutionalComplications.lean`) proves at $D = 1, b = 1, t = 1, s = 1$ that the `2D` substitution yields denominator $1 + 2(2\pi)^2 \neq 1 + (2\pi)^2$.
  - `fisherFirstOrderSpatial` and `fourier_fisherFirstOrderSpatial` (`ConvolutionalComplications.lean`) formalize the repaired spatial `erfc` formula with $t \mapsto 2t$ and prove its Fourier transform equals `fisherFirstOrderFourier` identically.

---

### 4. Root Index `n = p + 1` vs `n = p` in the Rooted Multiplicative Ansatz

- **Source location**: Section 3, lines 617, 650, 724, and Example  (`2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex:615–653, 724–793`, `arXiv:2008.01726v1`).
- **Source statement**: After noting $(g' *_{(n-1)}) = g$ (an $n$-fold self-convolution of the $n$-th root Gaussian $g'$), line 650 sets $p = n - 1$ (equivalently $n = p + 1$) to evaluate $(g' *_p)$ as $g$.
- **Note**: Setting $n = p + 1$ produces a $p$-fold convolution $(g' *_p)$ of $p$ copies of the $(p + 1)$-th root Gaussian, which does not equal $g$ (`heatKernelFourier`); matching the $p$-fold convolution requires $n = p$ (`iteratedConv (p - 1) g' = g`).
- **Counterexample and formalization**:
  - `counterexample_solnmulti_conv_count` (`ErrataCounterexamples.lean`) proves at $p = 2, n = 3, D = 1, t = (4\pi)^{-1}, s = 0$ that `iteratedConv 1 (rootedHeatKernelFourier 1 3 · (4 * π)⁻¹) 0 = √(3/2) ≠ 1 = heatKernelFourier 1 0 (4 * π)⁻¹`, while `counterexample_solnmulti_conv_count_repaired` and `iteratedConv_rootedHeatKernelFourier` (`MultiplicativeNWS.lean`) prove equality for $n = p$.

---

### 5. Coefficient Rescaling `\sqrt{p + 1}` vs `p` in Example 

- **Source location**: Section 3, Example  (`2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex:629, 669, 750–753`, `arXiv:2008.01726v1`).
- **Source statement**: States the rescaled equation $\partial_t u - D' \partial_x^2 u + b' u - \epsilon' u^p = 0$ "where all primed coefficients are multiplied by $\sqrt{p + 1}$."
- **Note**: In the derivation at line 629 ($\frac{1}{n}\partial_t u - D \partial_x^2 u + b u - \epsilon u^p = 0$), clearing $1/n$ multiplies $D, b, \epsilon$ by $n$ (so $n = p$ yields $p D, p b, p \epsilon$), not by $\sqrt{p + 1}$.
- **Counterexample and formalization**:
  - `counterexample_solnmulti_primed_coeffs` (`ErrataCounterexamples.lean`) proves at $p = 2, D = 1, b = 1, \epsilon = 0, C = 1, t_0 = 1, t = 1, s = 0$ that the $n = p$ ansatz satisfies `fourierMultiplicativeNWS 2 2 0 2` and fails `fourierMultiplicativeNWS (√3) (√3) 0 2`.
  - `general_solution_multiplicative_nws_repaired` (`MultiplicativeNWS.lean`) formalizes the repaired $p$-rescaled equations.

---

### 6. Non-Factorization of Frequency-Dependent `C(s)` Under Convolution

- **Source location**: Section 3, Example  (`2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex:624–640, 769`, `arXiv:2008.01726v1`).
- **Source statement**: Includes a frequency-dependent integration constant $C(s)$ inside $h(s, t)$ (and thus $f(s, t) = h(s, t)^{1/(1-p)}$) while replacing $(f g' *_p)$ by $f^p (g' *_p)$.
- **Note**: Factoring $f^p$ outside the $p$-fold convolution requires $f$ to be independent of $s$ (constant $C$). When $f(s, t)$ depends non-trivially on $s$, $(f g')^{*p} \neq f^p (g'^{*p})$. Moreover, even for constant $C$ and $n = p$, the spatial product $u(x, t) = f(t) G(x, t)^{1/p}$ has $(G^{1/p})^p = G$ rather than $G^{1/p}$, so the PDE residual vanishes at the $s = 0$ Fourier mode (equivalently in spatial integral) rather than pointwise in $x$ unless $\epsilon f(t)^p = 0$.
- **Counterexample and formalization**:
  - `counterexample_solnmulti_nonlocal_product` (`ErrataCounterexamples.lean`) proves for $f(s) = e^{-\pi s^2}$ at $p = 2, n = 2, D = 1, t = (4\pi)^{-1}, s = 0$ that the $2$-fold convolution of $f \cdot g'$ equals $\sqrt{2/3} \neq 1 = f(0)^2 ((g')^{*2})(0)$.
  - `general_solution_multiplicative_nws_repaired` (`MultiplicativeNWS.lean`) restricts $C$ to a constant and proves the exact Bernoulli ODE, `fourierMultiplicativeNWS` at $s = 0$, vanishing spatial integral of the PDE residual, and the pointwise residual equivalence.

---

### 7. Incomplete Gamma Shape Parameter and Divergence for `p \ge 3`

- **Source location**: Section 3 (`2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex:730–744, 767–768`, `arXiv:2008.01726v1`).
- **Source statement**: Writes the integrand time-power as $t^{-p^2 / (2(p+1))}$ (line 730) and evaluates the integral from $0$ to $t$ in terms of $\Gamma(1 - p/3, \cdot)$ (lines 740, 768).
- **Note**: First, for exponent $t^{-q}$ with $q = \frac{p^2}{2(p+1)}$, the incomplete gamma shape parameter is $1 - q = 1 - \frac{p^2}{2(p+1)}$, which disagrees with $1 - p/3$ (e.g. at $p = 3$, $1 - 9/8 = -1/8 \neq 0 = 1 - 3/3$). Second, for all integers $p \ge 3$, both $-p^2/(2(p+1)) \le -9/8 \le -1$ (under $n = p + 1$) and $-(p-1)/2 \le -1$ (under $n = p$) fail integrability at $t = 0$, whereas for $p = 2$ the integral from $0$ to $t$ converges and evaluates via `TauCeti.lowerIncompleteGamma` and `TauCeti.Real.erf`.
- **Counterexample and formalization**:
  - `counterexample_gamma_exponent` and `counterexample_gamma_integrand_not_intervalIntegrable` (`ErrataCounterexamples.lean`) witness the mismatch at $p = 3$ and non-integrability on $[0, 1]$ (`-9/8 <= -1`).
  - `rooted_bernoulli_not_intervalIntegrable_of_three_le` (`MultiplicativeNWS.lean`) and `not_intervalIntegrable_rootedMultiplicativeKernelH_of_three_le` (`MultiplicativeAnalysis.lean`) prove non-integrability on $[0, t]$ for all $p \ge 3$, while `rooted_bernoulli_integral_eq_lowerIncompleteGamma` and `rootedMultiplicativeKernelH_two_tendsto_lowerIncompleteGamma` / `rootedMultiplicativeKernelH_two_tendsto_erf` give the exact convergent $p = 2$ evaluations (using basepoint $t_0 > 0$ in `rootedMultiplicativeKernelH` for general $p \ge 2$).

---

### 8. Unrooted Iterated Gaussian Convolution Normalization and Corollary 

- **Source location**: Section 3, eq. line 801 and Corollary  / eq.  (`2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex:799–834`, `arXiv:2008.01726v1`).
- **Source statement**: Line 801 writes $(g *_i) = \frac{\sqrt{4\pi D t}\, e^{-(2\pi s)^2 D t / (i+1)}}{(4\pi D t)^{i+1} \sqrt{i+1}}$, and eq.  (line 825) writes the integrand for $p$-fold convolution as $\frac{\sqrt{4\pi D t}\, e^{-(2\pi s)^2 D t / (p-1)}}{(4\pi D t)^{p-1} \sqrt{p-1}} e^{-bt}$.
- **Note**: The exact $p$-fold spatial convolution of $g(s, t) = e^{-D(2\pi s)^2 t}$ (corresponding to $i = p - 1$ convolutions) is
  $$(g *_{(p-1)})(s, t) = \frac{e^{-D (2\pi s)^2 t / p}}{\sqrt{p}\, (4\pi D t)^{(p - 1)/2}}.$$
  Thus line 801 evaluates at $i = p - 1$ to $\frac{e^{-D(2\pi s)^2 t / p}}{\sqrt{p}\,(4\pi D t)^{p - 1/2}}$ with excess denominator factor $(4\pi D t)^{p/2}$, while line 825 evaluates to $\frac{e^{-D(2\pi s)^2 t / (p-1)}}{\sqrt{p-1}\,(4\pi D t)^{p - 3/2}}$, using $p - 1$ in place of $p$ in the exponent/radical as well as excess denominator factor $(4\pi D t)^{(p-2)/2}$ (zero excess $(4\pi D t)$ power at $p = 2$). Eq.  (`:823–825`) also prints integrating-factor exponentials $e^{bt}$ and $e^{-bt}$ rather than $e^{(p-1)bt}$ and $e^{-(p-1)bt}$, and $(4\pi D \tau)^{-(p-1)/2}$ is non-integrable at $\tau = 0$ for all $p \ge 3$.
- **Counterexample and formalization**:
  - `counterexample_corrol_conv_norm` and `counterexample_alter_integrand_conv_norm` (`ErrataCounterexamples.lean`) prove at $p = 2, D = 1, t = 1, s = 0$ that `iteratedConv 1 (heatKernelFourier 1 · 1) 0 = (√(8π))⁻¹` disagrees with both paper expressions.
  - `iteratedConv_heatKernelFourier`, `general_solution_multiplicative_nws_cor_repaired` (`MultiplicativeNWS.lean`), and `intervalIntegrable_unrootedMultiplicativeKernelH_two` / `not_intervalIntegrable_unrootedMultiplicativeKernelH_of_three_le` (`MultiplicativeAnalysis.lean`) formalize the exact convolution factor, the $p = 2$ vs $p \ge 3$ integrability dichotomy, and the repaired $s = 0$ / spatially integrated solution.

---

### 9. Spatially Varying and Quadratic Fisher Equations (Section 3.1)

- **Source location**: Section 3.1 (`2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex:864–893`, `arXiv:2008.01726v1`).
- **Source statement**:
  1. For $\partial_t u = D \partial_x^2 u + \epsilon u p q r \cdots$ with space- and time-dependent weights, line 869 states $u(x, t) = G(x, t) * \mathscr{F}^{-1}\{\exp(\epsilon \int p(s, t) * q(s, t) * \cdots\, dt)\}$.
  2. For the quadratic PDE $\partial_t u = D \partial_x^2 u + \epsilon u^2 p q r \cdots$, lines 888–890 state $u(x, t) = G(x, t) * \mathscr{F}^{-1}\{h(s, t)^{-1}\}$ with $h(s, t) = \exp(\epsilon \int (g * \hat{p} * \hat{q} * \cdots)\, dt)$.
- **Note**:
  1. When the growth rate $w(x)$ depends nontrivially on space $x$, pointwise spatial multiplication $w(x) u(x, t)$ transforms to convolution in frequency space rather than pointwise multiplication by $\exp(\int w(s)\, d\tau)$ in frequency space. (By contrast, when the allele weights are constant or depend solely on time $t$, the formula holds.)
  2. For the quadratic Fisher PDE ($p = 2$), replacing the quadratic convolution nonlinearity $(u * u)$ in frequency space by a linear-exponential integrating factor $h^{-1} = \exp(-\epsilon \int \dots dt)$ causes the Fourier PDE residual to fail both under the distributional reading $g * \delta = g$ and under the constant-frequency reading $(g * 1)(s, \tau) = (4\pi \tau)^{-1/2}$.
- **Counterexamples & Valid Special Cases**:
  - `counterexample_fisher_spatial_weight` (`ErrataCounterexamples.lean`) proves at $D = 1, \epsilon = 1, t = 1$ with $w(x) = e^{-\pi x^2}$ that the Section 3.1 ansatz fails $\partial_t u - \partial_x^2 u - w(x) u = 0$ at $x = 0$.
  - `counterexample_fisher_quadratic` (`ErrataCounterexamples.lean`) proves at $D = 1, \epsilon = 1, t = 1, s = 0$ (unit weight) that both readings leave a strictly negative real part on the LHS and strictly positive real part for the quadratic convolution.
  - `fisher_multiplicative_constant_solution` and `fisher_multiplicative_time_dependent_solution` (`MultiplicativeNWS.lean`) prove the exact PDE solution for constant and purely time-dependent weights $w(t)$.

## Source & Attribution

- **Title**: *General Solution For Generalised Newell-Whitehead-Segel Equations*
- **Author(s)**: Luisiana X. Cundin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2008.01726 (`arXiv:2008.01726v1`); arXiv math-ph (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Primary TeX source**: `2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex`

## Scope and Main Results

All mathematical results in Sections 1–3 and the Appendix of `arXiv:2008.01726v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib`'s Fourier integral and Lebesgue convolution APIs and `TauCeti`'s heat kernel, `erf`/`erfc`, and incomplete gamma libraries. Sections containing purely philosophical prose or artwork (the Preface in the included PDF preamble and the Epilogue) contain no mathematical theorems.

Results proved directly under sharp hypotheses and results requiring statement repairs are cleanly distinguished below (with compiling genuine-carrier counterexamples for every statement discrepancy in `Papers/arxiv_2008_01726/ErrataCounterexamples.lean` and detailed notes in `## Formalization Notes`):

- **Appendix Calculus and Resolvent Fourier Pairs (`AppendixConvolution.lean`)**:
  - `heatKernel_solves_heat_eq`, `heatKernelFourier_ode`, `fourier_heatKernel`: exact 1D heat equation, frequency ODE, and Bracewell-convention Fourier transform of Green's heat kernel $G(x, t)$.
  - `deriv_convolution_param`, `deriv_convolution_left`, `deriv_convolution_right`, `deriv_deriv_convolution_left`: dominated-convergence product and spatial differentiation rules for Lebesgue convolutions.
  - `fourier_convolution`, `fourier_iteratedConv`: binary and $p$-fold convolution theorem.
  - `fourier_yukawaKernel`, `erfcResolventKernel_solves_heat_eq`, `erfcResolventKernel_eq_convolution`, `fourier_erfcResolventKernel`, `erfcResolventKernel_tendsto_yukawa`: exact Yukawa and complementary-error (`TauCeti.Real.erfc`) heat-resolvent Fourier pairs and $t \to 0^+$ limit.
- **Convolutional NWS Reduction and General Solution (`ConvolutionalReduction.lean`, `ConvolutionalNWS.lean`)**:
  - `convolutional_ansatz_cancels_heat_terms`, `convolutionalNWS_reduces_to_bernoulli_fourier`: spatial convolution ansatz $u = G * f$ cancels the linear heat operator and reduces eq.  to the Fourier Bernoulli ODE eq. .
  - `hasDerivAt_convolutionalKernelH`, `convolutional_bernoulli_solution_fourier_complex`, `convolutional_bernoulli_solution_fourier`: exact Bernoulli integrating-factor solutions.
  - `general_solution_convolutional_nws`, `general_solution_convolutional_nws_gaussian_example`: classical PDE solution via Fourier inversion and a concrete non-vacuous Gaussian instantiation.
- **Convolutional Analysis (`ConvolutionalAnalysis.lean`)**:
  - `integral_heatKernel_eq_one`, `heatKernel_tendsto_zero_of_ne_zero`, `convolution_heatKernel_tendsto`: Dirac-delta convergence as $t \to 0^+$.
  - `convolutionalKernelH_eq_specificH`, `convolutionalSpecificH_zero_time`, `convolutional_solution_linear_limit`, `convolutionalSpecificH_pos_of_eps_nonpos`, `convolutionalSpecificH_pos_of_nonneg_le`, `convolutional_specific_solves_fourierNWS`: closed-form specific kernel, linear $\epsilon = 0$ limit, and dissipative/subcritical positivity regimes.
  - `singularityTime_neg_of_eps_neg`, `singularityTime_is_root`, `tendsto_singularityTime_atTop`, `tendsto_convolutionalSpecificH_atTop`, `tendsto_convolutional_specific_fourier_atTop`, `tendsto_convolutionalKernel_p_atTop`: sharp blow-up time $t_0$ for $0 < b < \epsilon$, $\epsilon \to b^+$ divergence, steady-state limits, and $p \to \infty$ convergence to $1$. (Subcritical $0 < \epsilon < b$ gives a spurious positive `singularityTime` because of the absolute value in ; see `## Formalization Notes`.)
- **Forced Heat, Multi-Kernel Extensions, and Convolutional Fisher (`ConvolutionalComplications.lean`, `ConvolutionalExtensions.lean`)**:
  - `forcedLinearHeatFourier_solves_ode`, `forcedLinearHeatFourier_after_cutoff`: forced linear heat Fourier solution and post-cutoff homogeneous decay. (The forced nonlinear formula in lines 486–496 does not satisfy the ODE; see `## Formalization Notes`.)
  - `multiKernel_weighted_pde_solves_fourier`, `multiKernel_substitution_solves_fourierNWS`, `fourier_finConv`, `multiKernel_finConv_weighted_solves_fourier`, `fourier_mul_of_integrable`: multi-kernel $K^{(1)}$ and $K^{(2)}$ Bernoulli ODE solutions and $n$-fold Fourier product/convolution bridges.
  - `exactFisherFourier_solves_fourierNWS`, `hasSum_fisherConvFactor_series`, `exactFisherFourier_sub_firstOrder_bound`, `exactFisherFourier_sub_firstOrder_le`: exact convolutional Fisher ($p = 2$) solution, geometric-series expansion, and uniform $O(\epsilon^2)$ remainder bound.
  - `fisherFirstOrderSpatial`, `fourier_fisherFirstOrderSpatial`, `fisherFirstOrderSpatial_nonlinear_tendsto_zero`, `tendsto_fisherFirstOrderSpatial_time_atTop`, `tendsto_fisherFirstOrderSpatial_space_atTop`, `tendsto_fisherFirstOrderSpatial_space_atBot`: repaired spatial `erfc` first-order expansion (using $t \mapsto 2t$ instead of $D \mapsto 2D$; see `## Formalization Notes`), $t \to 0^+$ cancellation, and temporal/spatial boundary decay.
- **Multiplicative NWS and Fisher's Equation (`MultiplicativeNWS.lean`, `MultiplicativeAnalysis.lean`)**:
  - `fourier_rootedHeatKernel`, `iteratedConv_rootedHeatKernelFourier`, `iteratedConv_heatKernelFourier`: Fourier transform of the $n$-th root heat kernel $G' = G^{1/n}$ and exact iterated Gaussian convolution formulas.
  - `hasDerivAt_rooted_bernoulli_lowerIncompleteGamma`, `rooted_bernoulli_integral_eq_lowerIncompleteGamma`, `rooted_bernoulli_not_intervalIntegrable_of_three_le`, plus `MultiplicativeAnalysis` `p = 2` vs `p ≥ 3` dichotomy lemmas: exact $p = 2$ `TauCeti.lowerIncompleteGamma` / `TauCeti.Real.erf` convergence vs divergence at $t = 0$ for $p \ge 3$.
  - `general_solution_multiplicative_nws_repaired`, `general_solution_multiplicative_nws_cor_repaired`, and `MultiplicativeAnalysis` decay limits: repaired Section 3 rooted ($n = p$, rescaled by $p$) and unrooted solutions verifying the Bernoulli ODE, $s = 0$ Fourier equation, zero spatial integral of the PDE residual, pointwise PDE equivalence, and $\{p, t\} \to \infty$ decay to $0$ (counterexamples to the printed formulas are in `## Formalization Notes`).
  - `fisher_multiplicative_constant_solution`, `fisher_multiplicative_time_dependent_solution`, `fisher_positive_selection_unbounded`, `fisher_positive_selection_unbounded_at`: constant and time-dependent linear Fisher PDE solutions and positive-selection maximum-principle failure; counterexamples to the spatially varying and quadratic Fisher ansätze are in `ErrataCounterexamples.lean` and `## Formalization Notes`.

## Module Map

| Source section (`2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sections 1–3 core objects (lines 229–232, 301–450, 595–618) | `Papers/arxiv_2008_01726/Defs.lean` | `heatKernel`, `heatKernelFourier`, `iteratedConv`, `convolutionalNWS`, `fourierConvolutionalNWS`, `convolutionalKernelH`, `convolutionalSpecificH`, `singularityTime`, `rootedHeatKernel`, `rootedHeatKernelFourier`, `multiplicativeNWS` |
| Section 1 & Appendix (lines 229–232, 1027–1095) | `Papers/arxiv_2008_01726/AppendixConvolution.lean` | `heatKernel_solves_heat_eq`, `fourier_heatKernel`, `deriv_convolution_param`, `deriv_convolution_left`, `deriv_convolution_right`, `deriv_deriv_convolution_left`, `fourier_convolution`, `fourier_iteratedConv`, `yukawaKernel`, `fourier_yukawaKernel`, `erfcResolventKernel`, `fourier_erfcResolventKernel` |
| Section 2 reduction (lines 298–338) | `Papers/arxiv_2008_01726/ConvolutionalReduction.lean` | `convolutional_ansatz_cancels_heat_terms`, `convolutionalNWS_reduces_to_bernoulli_fourier` |
| Section 2 solution (lines 345–417) | `Papers/arxiv_2008_01726/ConvolutionalNWS.lean` | `hasDerivAt_convolutionalKernelH`, `convolutional_bernoulli_solution_fourier`, `general_solution_convolutional_nws`, `general_solution_convolutional_nws_gaussian_example` |
| Section 1 Dirac limit & Section 2.1 (lines 234, 422–470) | `Papers/arxiv_2008_01726/ConvolutionalAnalysis.lean` | `integral_heatKernel_eq_one`, `convolution_heatKernel_tendsto`, `convolutionalKernelH_eq_specificH`, `convolutional_solution_linear_limit`, `singularityTime_is_root`, `tendsto_singularityTime_atTop`, `tendsto_convolutionalKernel_p_atTop` |
| Sections 2.2 & 2.3 (lines 472–590) | `Papers/arxiv_2008_01726/ConvolutionalComplications.lean` | `forcedLinearHeatFourier_solves_ode`, `forcedLinearHeatFourier_after_cutoff`, `multiKernel_weighted_pde_solves_fourier`, `multiKernel_substitution_solves_fourierNWS`, `exactFisherFourier_solves_fourierNWS`, `exactFisherFourier_sub_firstOrder_le`, `fourier_fisherFirstOrderSpatial` |
| Sections 2.2 & 2.3 extensions (lines 513–535, 587) | `Papers/arxiv_2008_01726/ConvolutionalExtensions.lean` | `finConv`, `fourier_finConv`, `multiKernel_finConv_weighted_solves_fourier`, `fourier_mul_of_integrable`, `erfc_le_exp_neg_sq`, `tendsto_fisherFirstOrderSpatial_time_atTop`, `tendsto_fisherFirstOrderSpatial_space_atTop`, `tendsto_fisherFirstOrderSpatial_space_atBot` |
| Sections 3 & 3.1 (lines 592–896) | `Papers/arxiv_2008_01726/MultiplicativeNWS.lean` | `fourier_rootedHeatKernel`, `iteratedConv_rootedHeatKernelFourier`, `iteratedConv_heatKernelFourier`, `rooted_bernoulli_integral_eq_lowerIncompleteGamma`, `general_solution_multiplicative_nws_repaired`, `general_solution_multiplicative_nws_cor_repaired`, `fisher_multiplicative_constant_solution`, `fisher_multiplicative_time_dependent_solution` |
| Sections 3 & 3.1 analysis (lines 725–744, 821–880) | `Papers/arxiv_2008_01726/MultiplicativeAnalysis.lean` | `rootedMultiplicativeKernelH_two_tendsto_lowerIncompleteGamma`, `not_intervalIntegrable_rootedMultiplicativeKernelH_of_three_le`, `unrootedMultiplicativeKernelH_two_tendsto_erf`, `not_intervalIntegrable_unrootedMultiplicativeKernelH_of_three_le`, `tendsto_unrootedMultiplicativeKernelH_rpow_prod_atTop`, `fisher_positive_selection_unbounded_at` |
| Sections 2 & 3 discrepancies | `Papers/arxiv_2008_01726/ErrataCounterexamples.lean` | `counterexample_solnmulti_conv_count`, `counterexample_solnmulti_nonlocal_product`, `counterexample_gamma_exponent`, `counterexample_corrol_conv_norm`, `counterexample_singularityTime_subcritical`, `counterexample_forced_nonlinear_homog`, `counterexample_forced_nonlinear_inhomog`, `counterexample_solnmulti_primed_coeffs`, `counterexample_fisher_spatial_weight`, `counterexample_fisher_quadratic` |
| Umbrella export | `Papers/arxiv_2008_01726.lean` | Re-exports all ten modules |
