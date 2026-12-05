# Analysis and Simulation of a Novel Run-and-Tumble Model with Autochemotaxis

Lean 4 formalization of the mathematical definitions, PDE reductions, Fourier linear stability and
instability analysis, asymptotic expansions, steady-state constructions, and total-chemical
dynamics of **Nicholas J. Russell and Louis F. Rossi**, *"Analysis and Simulation of a Novel
Run-and-Tumble Model with Autochemotaxis"* (`arXiv:2009.03221v2`).

## Formalization Notes

Source: Nicholas J. Russell and Louis F. Rossi, *"Analysis and Simulation of a Novel Run-and-Tumble
Model with Autochemotaxis"*, `arXiv:2009.03221v2` (`ARXIV_MS.tex`, dated February 3, 2021).

### 1. Second Derivative $R''(0)$ for $d_3 > 0$ and Positive Maximizer Threshold (Appendix B.2)

- **Compiled location**: `ARXIV_MS.tex` (`arXiv:2009.03221v2`), Appendix B.2 (Eqs. (48)–(50),
  lines 703–716), in connection with Eq. (18) (Section 4.1, line 312) and Eq. (19) (Proposition 2,
  line 340).
- **Description**: Differentiating the implicit relation Eq. (46) a second time with respect to $k$
  at $k = 0$ (where $\partial \lambda / \partial k \rvert_{k = 0} = 0$) differentiates the factor
  $2k\bigl(d_1 \lambda^2 + (d_1 + 1)\lambda + 2 d_1 k^2 - (d_3 + \overline{c} d_2 / \delta)\bigr)$
  in Eq. (47) to yield
  $$\frac{\partial^2 \lambda}{\partial k^2}\Big\vert_{k = 0}
    = \frac{2\left(d_3 + \frac{\overline{c} d_2}{\delta} - d_1 \lambda^2 - (d_1 + 1)\lambda\right)}
           {3\lambda^2 + 2\lambda(1 - d_3) - d_3}.$$
  Eq. (48) both writes an extraneous overall minus sign (subsequently dropped by the authors in
  Eqs. (49) and (51)) and omits the linear term $-(d_1 + 1)\lambda$ in the numerator.
  - When $d_3 < 0$, the leading root at $k = 0$ is $\lambda = 0$, where $(d_1 + 1)\lambda = 0$, so
    Eq. (51) ($R''(0) = 2(d_3 + \overline{c} d_2 / \delta)/(-d_3)$) and the lower threshold
    $d_3 > -\overline{c} d_2 / \delta$ hold verbatim
    (`Papers.arxiv_2009_03221.contDiffAt_and_second_deriv_maxRealRoot1D_of_neg`).
  - When $d_3 > 0$, the leading root at $k = 0$ is $\lambda = d_3$, where
    $d_3 - (d_1 + 1)d_3 = -d_1 d_3$, so
    $$R''(0) = \frac{2\left(\frac{\overline{c} d_2}{\delta} - d_1 d_3^2 - d_1 d_3\right)}
                    {d_3^2 + d_3}$$
    rather than the expression $2(d_3 + \overline{c} d_2 / \delta - d_1 d_3^2)/(d_3^2 + d_3)$ in
    Eq. (49). Consequently, for $d_3 > 0$ (with $d_1, \delta > 0$), positive curvature $R''(0) > 0$
    holds if and only if
    $$d_3 < \frac{-1 + \sqrt{1 + \frac{4 \overline{c} d_2}{d_1 \delta}}}{2},$$
    rather than the upper bound $(1 + \sqrt{1 + 4 \overline{c} d_1 d_2 / \delta}) / (2 d_1)$ from
    Eqs. (50) and (19).
- **Effect on Proposition 2 vs. Eq. (18)**: The instability conclusion of Proposition 2 itself holds
  across the entire window Eq. (19) — and in fact whenever $d_3 > -\overline{c} d_2 / \delta$ with
  no upper bound required — because the constant term of the characteristic cubic Eq. (17) is
  $k^2(d_1 k^2 - d_3 - \overline{c} d_2 / \delta)$, which is strictly negative for
  $0 < d_1 k^2 < d_3 + \overline{c} d_2 / \delta$ and therefore forces a positive real eigenvalue
  (`Papers.arxiv_2009_03221.prop2_exists_domain_fourier_unstable` and
  `Papers.arxiv_2009_03221.prop2_exists_domain_linearized_pde_unstable`). However, inside the gap
  between the repaired and unamended upper bounds, $k = 0$ is a strict local (and possibly global)
  maximum of $R$, so $R''(0) < 0$ and the positive most-unstable wavenumber
  $k_u = \arg\max_{k > 0} R(k)$ of Eq. (18) need not exist.
- **Counterexample and repairs in Lean**:
  - Counterexample: `Papers.arxiv_2009_03221.prop2_second_deriv_and_maximizer_counterexample`
    (`Papers/arxiv_2009_03221/Instability1D.lean`) instantiates the smooth deposition function
    $f(c) = c^2$ with $d_1 = d_2 = \overline{c} = \delta = 1$ and $\overline{\psi} = 1/2$, giving a
    constant steady state with $d_3 = 1 \in (-1, (1 + \sqrt{5})/2)$ satisfying Eq. (19), yet
    $R''(0) = -1 < 0$, $R(k) < R(0) = 1$ for every $k > 0$, and $\arg\max_{k > 0} R(k)$ does not
    exist on $(0, \infty)$.
  - Repairs: `Papers.arxiv_2009_03221.contDiffAt_and_second_deriv_maxRealRoot1D_of_pos` proves the
    corrected $R''(0)$ formula for $d_3 > 0$, and
    `Papers.arxiv_2009_03221.prop2_repaired_most_unstable_wavenumber` proves existence of a strictly
    positive global maximizer $k_u > 0$ with $R(k_u) > R(0) \ge 0$ under the repaired window
    $-\overline{c} d_2 / \delta < d_3 < (-1 + \sqrt{1 + 4 \overline{c} d_2 / (d_1 \delta)}) / 2$.

### 2. Total Chemical Convergence Hypotheses and ODE Sign Conventions (Section 5.2, Proposition 3, Appendix B.3)

- **Compiled location**: `ARXIV_MS.tex` (`arXiv:2009.03221v2`), Section 3.1 (Eq. (4), line 118),
  Section 4.1 (Eqs. (14c)–(16), lines 290–308), Section 5.2 (Eqs. (33)–(38) and Proposition 3,
  lines 536–572), and Appendix B.3 (Eqs. (52a)–(53), lines 726–756).
- **Clarified Proposition 3 hypotheses**:
  - **Strict chemical decay positivity ($d_2 > 0$)**: Section 3.1 introduces the dimensional decay
    rate as $\beta \ge 0$, which allows $d_2 = 0$. When $d_2 = 0$ and $\gamma = 0$, any constant
    chemical profile $c(\vec{x}, t) = c_0$ solves the periodic system with $C(t) = c_0 \ell^2 \neq
    \overline{c}\ell^2$ for $c_0 \neq \overline{c}$. The exact integrating-factor formula
    (`Papers.arxiv_2009_03221.totalChemicalODE_eq`,
    `Papers.arxiv_2009_03221.prop3_particle_totalChemical2D_eq`,
    `Papers.arxiv_2009_03221.prop3_continuum_totalChemical2D_eq`) accordingly requires $d_2 \neq 0$,
    and the long-time convergence $\lim_{t \to \infty} C(t) = \overline{c}\ell^2$
    (`Papers.arxiv_2009_03221.prop3_particle_tendsto_totalChemical2D`,
    `Papers.arxiv_2009_03221.prop3_continuum_tendsto_totalChemical2D`, and the 1D analogue
    `Papers.arxiv_2009_03221.tendsto_totalChemical1D`) requires $d_2 > 0$. Both theorems hold for
    arbitrary initial total chemical $C(0) \in \mathbb{R}$, generalizing $C_0 \ge 0$.
  - **Particle count and regularized deposition kernels**: Appendix B.3 integrates the particle
    system with formal Dirac delta point sources and density coefficient $\overline{\rho}\ell^2 /
    N_p$ (Eqs. (52c) and (57)), which implicitly requires $N_p > 0$. In Lean,
    `Papers.arxiv_2009_03221.IsParticleChemSol2D` represents each particle's spatial deposition
    profile by a continuous unit-mass kernel $w_i$ satisfying $\iint_D w_i(\vec{x}, t)\,d\vec{x} = 1$
    (matching the Gaussian regularization noted in Section 5.2, line 532), and
    `prop3_particle_totalChemical2D_eq` / `prop3_particle_tendsto_totalChemical2D` assume $N_p > 0$.
  - **Continuum initial plankton mass normalization**: For the Eulerian continuum PDE (`IsSol2D`),
    periodic boundary conditions on $D = [0, \ell]^2$ preserve total plankton mass
    (`Papers.arxiv_2009_03221.totalPlankton2D_eq`), so convergence of $C(t)$ to $\overline{c}\ell^2$
    at steady-state balance $d_2 \overline{c} = \gamma \overline{\rho}$ ($\overline{\rho} = 2\pi
    \overline{\psi}$) requires the initial total plankton mass to match the steady-state mass,
    $\iint_D \rho(\vec{x}, 0)\,d\vec{x} = \overline{\rho}\ell^2$
    (`totalPlankton2D ℓ ψ 0 = (2 * Real.pi * ψBar) * ℓ ^ 2`; analogously
    `spatialIntegral1D ℓ (totalDensity1D ψPos ψNeg) 0 = (2 * ψBar) * ℓ` in 1D).
- **Typographical sign conventions in intermediate displays**:
  - In Appendix B.3, Eqs. (52b)–(52e) (lines 732–741) print $+d_2 C$ and $C' - d_2 C$ while
    integrating $-d_2 c$ from Eq. (52a) (line 729); Eqs. (52f)–(53) (lines 744–756) return to the
    intended decaying ODE $C' + d_2 C = \overline{\rho}\gamma\ell^2$ with solution $C(t) =
    \overline{c}\ell^2 + (C_0 - \overline{c}\ell^2) e^{-d_2 t}$.
  - In Section 4.1, Eq. (15c) (line 299) prints $i k A^+$ in the advection term of $(A^-)'$,
    whereas the linearized PDE Eq. (14c) and the third row of the stability matrix Eq. (16) carry
    the consistent term $i k A^-$; `Papers.arxiv_2009_03221.IsFourierModeSol1D` uses $i k A^-$.

## Source & Attribution

- **Title**: *Analysis and Simulation of a Novel Run-and-Tumble Model with Autochemotaxis*
- **Author(s)**: Nicholas J. Russell, Louis F. Rossi
- **Copyright**: Copyright © 2020 Nicholas J. Russell, Louis F. Rossi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.03221 (`arXiv:2009.03221v2`, revised February 2021); arXiv math.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations reside in `namespace Papers.arxiv_2009_03221` and depend solely on **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and
zero open-conjecture hypotheses:

- **Formalized analytical content**:
  - Dimensional and non-dimensional 1D hyperbolic-parabolic and 2D kinetic Fokker–Planck /
    reaction-diffusion models with regularized chemotactic tumbling probability
    $(\lambda_0 / 2)(1 - s / \sqrt{s^2 + \delta^2})$, their exact scaling equivalences
    (`isSol1DDim_iff_isSol1D`, `isSol2DDim_iff_isSol2D`), the $\delta \to 0^+$ recovery of classic
    sign-based tumbling (`tendsto_tumbleResponse_zero_right`), and calculus/limits of constant,
    switch, and linear-switch chemical deposition functions ($f_1, f_2, f_3$).
  - Reduction of the 1D two-velocity system to the coupled damped wave / Kac–Goldstein telegrapher
    PDE (`isCoupledSol1D_totalDensity1D`), periodic plankton mass conservation in 1D and 2D
    (`spatialIntegral1D_totalDensity1D_eq`, `totalPlankton2D_eq`), and exact properties of the
    $\delta = 0$ centered stitched-exponential steady state (`stitchedSteadyState1D`).
  - Constant steady states, first-order perturbation linearizations, the $3 \times 3$ 1D Fourier
    stability matrix and cubic characteristic polynomial (`charpoly_stabilityMatrix1D`), continuity
    of the spectral abscissa $R(k)$, dominant-balance root asymptotics, and Proposition 1
    ($\lim_{k \to \infty} R(k) = -1/2$, `prop1_tendsto_maxRealRoot1D`).
  - Proposition 2 in both Fourier-eigenvalue and classical $\ell$-periodic linearized PDE forms
    (`prop2_exists_domain_fourier_unstable`, `prop2_exists_domain_linearized_pde_unstable`),
    accompanied by the sharp Routh–Hurwitz stability converse (`maxRealRoot1D_neg_of_le_threshold`),
    implicit-function second-derivative formulas for $R''(0)$ at $k = 0$, and the repaired
    existence theorem for a positive most-unstable wavenumber $k_u > 0$
    (`prop2_repaired_most_unstable_wavenumber`; see `## Formalization Notes`).
  - Two-dimensional perturbation linearization, angular Fourier mode ODE hierarchy, the truncated
    $(2N + 2) \times (2N + 2)$ matrix $\vec{A}_N(\vec{k})$, rotational invariance
    $R_N(\vec{k}) = R_N(\|\vec{k}\|)$ (`maxRealRoot2D_of_norm_eq`), $\vec{k} = \vec{0}$ spectrum
    (`charpoly_fourierMatrix2D_zero`), and $c_0 \to \infty$ recovery of constant-deposition rates.
  - Proposition 3 (`prop3_particle_tendsto_totalChemical2D`,
    `prop3_continuum_tendsto_totalChemical2D`) and its 1D analogue (`tendsto_totalChemical1D`),
    proving exact exponential relaxation $C(t) = \overline{c}\ell^2 + (C(0) - \overline{c}\ell^2)
    e^{-d_2 t}$ and convergence $\lim_{t \to \infty} C(t) = \overline{c}\ell^2$ for constant
    deposition $f_1(c) = \gamma$, together with joint non-vacuity witnesses on the Table 3 and
    Table 4 parameter regimes.
- **Empirical and numerical simulation context**: Laboratory photography of *Heterosigma akashiwo*
  dishes (Section 2, Appendix A) and pseudospectral Crank–Nicolson / leap-frog / particle-mesh
  simulation time-series plots (Sections 4.2 & 5.2, Appendices C & D) are experimental and
  numerical illustrations rather than mathematical theorem statements; the conjecture on nonlinear
  asymptotic stability of the $\delta = 0$ stitched profile (Section 4.2, line 392) is explicitly
  noted by the authors as open.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2009_03221/Defs.lean` | Chemotactic tumbling response, deposition functions ($f_1, f_2, f_3$), 1D/2D PDE solution and periodicity predicates, spatial integrals, and Lagrangian particle step definitions |
| `Papers/arxiv_2009_03221/Model1D.lean` | Tumbling and deposition calculus, 1D non-dimensionalization equivalence, telegrapher PDE reduction, 1D mass conservation, perturbation linearization, and $\delta = 0$ stitched steady state |
| `Papers/arxiv_2009_03221/Stability1D.lean` | 1D Fourier ODE system, $3 \times 3$ stability matrix, cubic characteristic polynomial, Routh–Hurwitz characterizations, continuity of $R(k)$, and Proposition 1 ($\lim_{k \to \infty} R(k) = -1/2$) |
| `Papers/arxiv_2009_03221/Instability1D.lean` | Proposition 2 (Fourier and periodic linearized PDE instability), Routh–Hurwitz converse, implicit-function $R''(0)$ formulas, repaired $k_u > 0$ maximizer theorem, and counterexample |
| `Papers/arxiv_2009_03221/Model2D.lean` | 2D dimensional/nondimensional Fokker–Planck equivalence, periodic 2D Laplacian vanishing, differentiation under 2D spatial integrals, and 2D continuum plankton mass conservation |
| `Papers/arxiv_2009_03221/Analysis2D.lean` | 2D steady states, first-order linearization, angular Fourier mode ODE hierarchy, $(2N + 2) \times (2N + 2)$ matrix $\vec{A}_N(\vec{k})$, rotational invariance, and $\vec{k} = \vec{0}$ spectrum |
| `Papers/arxiv_2009_03221/TotalChemical2D.lean` | Global balance ODE, Proposition 3 (2D particle and continuum total-chemical ODE and convergence), 1D analogue, $c_0 \to \infty$ switch recovery, and Table 3 / Table 4 joint witnesses |
