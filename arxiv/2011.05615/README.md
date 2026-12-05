# Hybrid Metric-Palatini Cosmology from Dynamical Symmetries (`arXiv:2011.05615v1`)

## Source & Attribution

- **Title**: *New cosmological solutions in hybrid metric-Palatini gravity from dynamical symmetries*
- **Author(s)**: Andronikos Paliathanasis
- **Copyright**: Copyright © 2020 Andronikos Paliathanasis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.05615 (`arXiv:2011.05615v1`); DOI: https://doi.org/10.1142/S0217732321501005; arXiv gr-qc (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX source of `arXiv:2011.05615v1` (*"New cosmological solutions in hybrid metric-Palatini gravity from dynamical symmetries"* by Andronikos Paliathanasis). Each item states the printed expression in `arXiv:2011.05615v1`, the amended formula formalized in Lean 4, and the compiling counterexample under the paper's standing assumptions. Three items (Notes 6, 7, and 8) expose unrepairable discrepancies in the source's Section 4 singularity/asymptotic claims and replace them with the formally proved real-domain results.

---

### 1. Conformal Ricci Tensor `Eq. (3)` and Inline Ricci Scalar Expression (Sec. 2)

- **Printed in `arXiv:2011.05615v1`**: For the conformally related metric $h_{\mu\nu} = f'(\mathcal{R}) g_{\mu\nu}$, `Eq. (3)` writes $f(\mathcal{R})$ in place of $\phi = f'(\mathcal{R})$ in every conformal-factor derivative and Hessian term; likewise the inline scalar display between `Eq. (5)` and `Eq. (6)` writes $\mathcal{R} = R + \frac{3}{2}\left(\left(\frac{f'(\mathcal{R})}{f(\mathcal{R})}\right)^2 - 2 f(\mathcal{R})_{;\kappa\lambda} g^{\kappa\lambda}\right)$, omitting the metric contraction on $(\partial\phi)^2$, mixing $f$ and $f'$, and carrying coefficient $-2$ instead of $-3/\phi$.
- **Amended form**: With $\phi = f'(\mathcal{R}) > 0$,
  $$\mathcal{R}_{\mu\nu} = R_{\mu\nu} + \frac{3}{2\phi^2}\phi_{,\mu}\phi_{,\nu} - \frac{1}{\phi}\phi_{;\mu\nu} - \frac{1}{2\phi}g_{\mu\nu}\Box_g\phi, \qquad g^{\mu\nu}\mathcal{R}_{\mu\nu} = R + \frac{3}{2\phi^2}g^{\mu\nu}\phi_{,\mu}\phi_{,\nu} - \frac{3}{\phi}\Box_g\phi.$$
- **Counterexample & Lean theorems**: `erratum_s03_flrw_counterexample` in `WitnessesAndErrata.lean` evaluates flat FLRW (`N = 1, a = 1`, `f(R) = R^2 / 4`, `φ(t) = 1 + t` at `t = 0`), where the printed `Eq. (3)` RHS with `F = f(R)` gives `3` against the true `(0, 0)` Ricci entry `3/2`, and the printed inline scalar expression gives `15/2` against `-(3/2)`. Proved conformal identities: `palatiniFLRWRicci_eq_conformal`, `palatiniMetric_ricci_gTrace_eq`, and `palatiniFLRWScalar_eq` (`HybridGravity.lean`).

---

### 2. Factor of `2` in Quadratic Killing–Potential Compatibility `Eq. (20)` (Sec. 3)

- **Printed in `arXiv:2011.05615v1`**: For $L = \frac{1}{2}\gamma_{ab}\dot{q}^a\dot{q}^b - V(q)$ (`Eq. (17)`) and $\Phi = K_{ab}\dot{q}^a\dot{q}^b - f(q)$ (`Eq. (21)`), `Eq. (20)` reads $K_{ab} V^{,b} + f_{,a} = 0$.
- **Amended form**: Differentiating $\Phi$ along Euler–Lagrange trajectories ($\ddot{q}^a_{\mathrm{cov}} = -V^{,a}$) yields $\dot{\Phi} = -(2 K_{ab} V^{,b} + f_{,a})\dot{q}^a$, requiring $2 K_{ab} V^{,b} + f_{,a} = 0$ (or equivalently $\Phi = \frac{1}{2} K_{ab}\dot{q}^a\dot{q}^b - f$).
- **Counterexample & Lean theorems**: `erratum_LB09_factor_two_counterexample` (`WitnessesAndErrata.lean`), specializing `Variational.harmonic_oscillator_factor_two_sharpness` (`PaperLib.Analysis.Variational.DynamicalNoether`) on the 1D harmonic oscillator `L = (1/2) q̇^2 - q^2/2` with `K = 1`, `f = -V`, where `K V' + f' = 0` holds without the factor `2` yet `Φ` varies between `t = 0` and `t = π / 2`. Repaired theory: `Variational.IsKillingPotentialPairOn` and `Variational.quadraticCharge_eq_of_killing`.

---

### 3. Inline Clairaut Dual `f_C(R)` for `V₁ = 0` (Sec. 3.1)

- **Printed in `arXiv:2011.05615v1`**: For $V_C(\phi) = V_0\sqrt{\phi}(1+\phi)$ ($V_1 = 0$), the inline text following `Eq. (25)` in Section 3.1 prints
  $$f_C(\mathcal{R}) = -\frac{1}{3}\mathcal{R} + \frac{2}{27 V_0^2}\mathcal{R}^3 + (\mathcal{R}^2 - 3 V_0^2)^{\frac{2}{2}},$$
  omitting the factor $\frac{2}{27 V_0^2}$ on the radical term and printing exponent $\frac{2}{2}$ ($=1$) instead of $\frac{3}{2}$.
- **Amended form**: $f_C(\mathcal{R}) = -\frac{1}{3}\mathcal{R} + \frac{2}{27 V_0^2}\mathcal{R}^3 + \frac{2}{27 V_0^2}(\mathcal{R}^2 - 3 V_0^2)^{3/2}$ for $\mathcal{R} > \sqrt{3} V_0 > 0$.
- **Counterexample & Lean theorems**: `erratum_fC_clairaut_counterexample` (`WitnessesAndErrata.lean`) verifies failure of the Clairaut ODE at `V₀ = 1, R = 2`, while `hasDerivAt_clairautFC_V1Zero` (`PotentialsAndSymmetries.lean`) proves `clairautFC_V1Zero` solves it.

---

### 4. Omitted `a^5` Factor in Conservation Law `Φ_D` (`Eq. (29)`, Sec. 3.1)

- **Printed in `arXiv:2011.05615v1`**: `Eq. (29)` writes
  $$\Phi_D = \frac{a^2}{\sqrt{\phi}}\dot{a}\dot{\phi} - \left(\frac{2}{3} V_0 \sqrt{\phi}(1 + 2\phi) + \frac{V_1}{6} a^5 \frac{1 + 8\phi(1+\phi)}{\sqrt{1+\phi}}\right),$$
  omitting $a^5$ on the $V_0$ potential term.
- **Amended form**: Both potential terms carry $a^5$:
  $$\Phi_D = \frac{a^2}{\sqrt{\phi}}\dot{a}\dot{\phi} - a^5\left(\frac{2}{3} V_0 \sqrt{\phi}(1 + 2\phi) + \frac{V_1}{6}\frac{1 + 8\phi(1+\phi)}{\sqrt{1+\phi}}\right).$$
- **Counterexample & Lean theorems**: `erratum_phiD_missing_a5_counterexample` (`WitnessesAndErrata.lean`) shows the source expression `sourcePhiD_phase` has nonzero Poisson bracket (`5/6 ≠ 0`) with `hybridHamiltonian (potentialD 1 0)` at `z = (![1, 1], proj 0 + proj 1)` and `sourcePhiD` fails conservation along the `(uSolD 5 (-3) 0, vSolD 5 (-3) 0)` trajectory between `t = 1` and `t = 2`, while `conservedPhiD` and `phasePhiD` satisfy `conservedPhiD_eq_of_eulerLagrange` and `poissonBracket_hybridHamiltonian_phasePhiD` (`PotentialsAndSymmetries.lean`).

---

### 5. Leading-Order Balance Relation for `r_A(t)` (`Eqs. (35)` and `(38)`, Sec. 4.1)

- **Printed in `arXiv:2011.05615v1`**: `Eqs. (35)` and `(38)` write $V_0 = \frac{6}{r_0^6}$ for the $p = -1$ leading-order solution $r_A(t) = r_0(t - t_0)^{-1}$ of `Eq. (33)` ($\dot{r}^2 + \frac{\Phi_A}{4r^2} - \frac{V_0}{6}r^4 = 0$).
- **Amended form**: Substituting $r = r_0 \tau^{-1}$ gives $\dot{r}^2 - \frac{V_0}{6}r^4 = (r_0^2 - \frac{V_0}{6}r_0^4)\tau^{-4}$, so $V_0 = \frac{6}{r_0^2}$.
- **Counterexample & Lean theorems**: `erratum_rA_V0_power_counterexample` (`WitnessesAndErrata.lean`) refutes `HasLeadingOrderBalance` for `V₀ = 6 / r₀^6` at `r₀ = 2`, while `hasLeadingOrderBalance_reducedOdeA_neg_one`, `isARSConsistentUpTo_rA_laurent4`, and `exists_analytic_inv_sol_reducedOdeA` (`SolutionsA.lean`) establish the exact `V₀ = 6 / r₀^2` balance, resonance, `O(τ^{14})` expansion, and convergent analytic solution.

---

### 6. Real-Domain Obstruction for `V_A` (`Eqs. (36)`–`(37)` and Sec. 4.1 Text)

- **Printed in `arXiv:2011.05615v1`**: For the `p = 1/2` leading-order solution $r_B(t) = r_0 (t - t_0)^{1/2}$ with $\Phi_A = -r_0^4$ (`Eq. (36)`), `Eq. (37)` and the following text display $\theta_A(t) \simeq (t - t_0)^3$, $\theta_B(t) \simeq \ln(t - t_0) + \theta_1$, and infer $a_B(t) \simeq r_B(t)$ as $t \to t_0$.
- **Amended form and real-domain obstruction**: Integrating $\ddot{\theta} + 2\frac{\dot{r}}{r}\dot{\theta} = 0$ yields $\theta_B(t) = c\ln(t - t_0) + \theta_1$, whose conserved charge is $\Phi_A = 4 r_B^4 \dot{\theta}_B^2 = 4 c^2 r_0^4 \ge 0$. Over $\mathbb{R}$, $4 c^2 r_0^4 = -r_0^4 < 0$ has no real solution for any $r_0 \ne 0$ and $c \in \mathbb{R}$ (realizing $\Phi_A = -r_0^4$ would require $c = \pm i/2$, making $\phi = \tan^2\theta_B$ non-real). Moreover, for any real $c \ne 0$, $\cos(c\ln(t - t_0) + \theta_1)$ oscillates between $-1$ and $1$ without limit as $t \to t_0^+$, so $a_B(t) / r_B(t) = \cos(\theta_B(t)) \to 1$ also fails. For the $p = -1$ branch, the general leading angle $\theta_A(t) = c(t - t_0)^3 + \theta_1$ gives $\Phi_A = 36 c^2 r_0^4$ and $a_A(t) / r_A(t) \to \cos\theta_1$ ($1$ when $\theta_1 \in 2\pi\mathbb{Z}$).
- **Counterexample & Lean theorems**: `erratum_VA_thetaB_real_obstruction` (`WitnessesAndErrata.lean`) proves `4 c^2 r₀^4 ≠ -r₀^4` for all `r₀ ≠ 0, c : ℝ` (instantiated at `r₀ = 1, c = 1, t = 1` giving `4 ≠ -1`) and non-convergence of `cos(c ln(s - t₀) + θ₁) → 1` for every `c ≠ 0`; `thetaA_leading_sol`, `thetaB_leading_sol`, and `thetaB_real_obstruction` (`SolutionsA.lean`) record the exact real angular formulas and obstruction.

---

### 7. Power-Law, Linear, Constant, and Laurent Expansions for `V_B` (`Eqs. (44)`–`(46)` and Sec. 4.2)

- **Printed in `arXiv:2011.05615v1`**:
  1. Inline text after `Eq. (43)`: For $h_1 = 0$, prints $a(t) = \frac{24}{V_0}(t - t_0)^{-2}$ and $\psi(t) = \frac{24}{V_1}(t - t_0)^{-2}$.
  2. `Eqs. (44)`–`(45)`: Print Laurent expansions with leading term $\frac{24}{V_0}(t - t_0)^{-2} + a_6(t - t_0)^4 + \dots$, $a_6 = -\frac{V_0 h_1}{4032}$, and repeat $V_0$ instead of $V_1$ in `Eq. (45)` for $\psi$.
  3. Inline text after `Eq. (45)`: For $V_0 = 0$, prints $a(t) = h_1(t - t_0)$ (which collapses to $0$ when $h_1 = 0$).
  4. `Eq. (46)`: Prints conformal line-element prefactor $(t - t_0)^4$ for $h_1 = 0$ (interpreted as a dust-fluid universe).
- **Amended form**: For $6\dot{a}^2 - V_0 a^4 = h_1$ ($\ddot{a} - \frac{V_0}{3}a^3 = 0$, `Eqs. (42)`–`(43)`):
  1. When $h_1 = 0$ and $V_0 > 0$, exact solutions are $a(t) = \pm\sqrt{6/V_0}\,(t - t_0)^{-1}$ (and $\psi(t) = \pm\sqrt{6/V_1}\,(t - t_0)^{-1}$), giving conformal metric prefactor $(6/V_0)(t - t_0)^{-2}$.
  2. The ARS leading-order pole has $p = -1$, $V_0 = 6/a_0^2$, resonance $s = -1$, and step-4 Laurent series $a(\tau) = a_0 \tau^{-1} - \frac{h_1}{60 a_0}\tau^3 + \dots$.
  3. When $V_0 = 0$ and $h_1 \ge 0$, the general solution is $a(t) = a_0 \pm \sqrt{h_1 / 6}\,(t - t_0)$; in particular, for $V_0 = 0, h_1 = 0$, the exact solution is constant $a(t) = a_0$ (which may be strictly positive), rather than $0$.
- **Counterexample & Lean theorems**: `erratum_VB_power_law_and_laurent_counterexample` (`WitnessesAndErrata.lean`) refutes all four printed forms (including the `V₀ = 0, h₁ = 0` nonzero constant `a₀ = 1` vs `0`), while `h1_zero_exact_sol`, `v0_zero_exact_sol`, `h1_zero_conformal_metric`, `hasLeadingOrderBalance_separatedOdeB`, `isARSConsistentUpTo_aB_laurent2`, and `exists_analytic_inv_sol_separatedOdeB` (`SolutionsB.lean`) prove the repaired solutions.

---

### 8. Lagrangian Normalization, Separated Coefficient, and Laurent Era for `V_C` (`Eqs. (47)`–`(48)`, Sec. 4.3)

- **Printed in `arXiv:2011.05615v1`**:
  1. Unnumbered display between `Eq. (47)` and `Eq. (48)`: Prints $L(u, \dot{u}, v, \dot{v}) = 6(\dot{u}^2 + \dot{v}^2) + \bar{V}_0 u^4 + \bar{V}_1 v^4$, omitting an overall factor of $2$ relative to the pullback of `Eq. (11)` at $N = a$ under `Eq. (47)`.
  2. `Eq. (48)`: With $\bar{V}_0 = V_0 + 4V_1$ and $\bar{V}_1 = 4V_1 - V_0$, prints $6\dot{v}^2 - V_1 v^4 = -h_1$, using $V_1$ instead of $\bar{V}_1$.
  3. Text following `Eq. (48)`: Asserts that *"in terms of Laurent expansion the analytic solution is expressed as in `Eq. (45)`, in which the leading-order behaviour describes the matter dominated era"* ($p = -2$ leading pole and $ds^2 \propto \tau^4(-d\tau^2 + d\mathbf{x}^2)$).
- **Amended form**:
  1. Pulling back `hybridGaugeLagrangian` along `uvToHybridC` gives `2 * lagrangianC` (preserving the Euler–Lagrange equations identically).
  2. The separated first-order equations are $6\dot{u}^2 - (V_0 + 4V_1) u^4 = h_1$ and $6\dot{v}^2 - (4V_1 - V_0) v^4 = -h_1$.
  3. Neither separated equation admits a leading-order balance at $p = -2$ when its quartic coefficient is nonzero. Instead, both have leading-order pole $p = -1$ ($V_0 + 4V_1 = 6/u_0^2$, $4V_1 - V_0 = 6/v_0^2$), resonance $s = -1$, step-4 Laurent series $u(\tau) = u_0 \tau^{-1} - \frac{h_1}{60 u_0}\tau^3 + \dots$, $v(\tau) = v_0 \tau^{-1} + \frac{h_1}{60 v_0}\tau^3 + \dots$, and leading-order scale factor $a(t) = u(t) + v(t) \simeq (u_0 + v_0)(t - t_0)^{-1}$, describing a **de Sitter** era $ds^2 \simeq (u_0 + v_0)^2 \tau^{-2}(-d\tau^2 + d\mathbf{x}^2)$ rather than a matter-dominated era.
- **Counterexample & Lean theorems**: `erratum_VC_separated_coeff_counterexample` (`V₀ = 2, V₁ = 1`) and `erratum_VC_factor_two_and_laurent_counterexample` (`WitnessesAndErrata.lean`) establish the `2 * lagrangianC` factor, refute `V₁` vs `4 V₁ - V₀`, refute the `Eq. (45)` `p = -2` balance, and verify the repaired `p = -1` ARS / de Sitter `τ⁻²` scaling (`hybridGaugeLagrangian_uvToHybridC`, `separatedOdeC`, `not_hasLeadingOrderBalance_separatedOdeB_neg_two`, `hasLeadingOrderBalance_separatedOdeC_u`/`_v`, `isARSResonance_separatedOdeC_u`/`_v`, `isARSConsistentUpTo_separatedOdeC`, and `exists_analytic_inv_sol_separatedOdeC` in `SolutionsC.lean`).

---

### 9. Hamiltonian Denominator, Sign, and Factor of `24` for `V_D` (`Eqs. (51)`–`(56)` and Sec. 4.4)

- **Printed in `arXiv:2011.05615v1`**:
  1. `Eqs. (51)`–`(56)`: Write $\frac{1}{6(\dot{u}^2 + \dot{v}^2)}$ in place of $\frac{1}{24(u^2 + v^2)}$ in the constraint Hamiltonian (`Eq. (51)`) and Hamilton–Jacobi equation (`Eq. (52)`), reverse the sign of $v^{10}$ in `Eq. (51)`, and use $6(V_0 \pm V_1)$ instead of $24(V_0 \pm V_1)$ throughout `Eqs. (51)`–`(56)` (while `Eqs. (54)`–`(55)` correctly carry $p_u = 12(u^2+v^2)\dot{u}$ on the LHS).
  2. Minor typographical omissions around `Eq. (57)`: the sentence introducing `Eq. (57)` writes "for which $h_1$" without "$= 0$", and the subsequent text writes $c_0$ followed by $(2 c (t - t_0))^{-1/2}$.
- **Amended form**: $H_D = \frac{1}{24(u^2+v^2)}(p_u^2 + p_v^2 - 24(V_0+V_1)u^{10} - 24(V_0-V_1)v^{10})$ and separated equations $12(u^2+v^2)\dot{u} = -\sqrt{h_1 + 24(V_0+V_1)u^{10}}$, $12(u^2+v^2)\dot{v} = -\sqrt{-h_1 + 24(V_0-V_1)v^{10}}$.
- **Counterexample & Lean theorems**: `erratum_VD_factor_six_counterexample` (`WitnessesAndErrata.lean`) at `V₀ = 5, V₁ = -3`. Repaired derivations: `hamiltonianD`, `hamiltonianD_eq_legendre`, `separatedOdeD`, `parametricOdeD_of_separatedOdeD`, and `uSolD_vSolD_solves_all` (`SolutionsD.lean`).

## Scope

This formalization covers the mathematical definitions, 4D flat-FLRW vacuum (`S_m = 0`) metric/action-density identities, minisuperspace reductions, quadratic Killing tensor conservation laws, Liouville integrability proofs, ARS singularity analyses, and closed-form/analytic cosmological solutions in Sections 2–4 of `arXiv:2011.05615v1`, proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Scope notes**:
  - `Eqs. (1)`–`(6)` (conformal Palatini metric `h = φ g`, Ricci tensor/scalar identities, and action-density equivalence) are formalized on 4D spatially flat FLRW spacetimes in vacuum (`S_m = 0`), rather than for arbitrary curved 4D Lorentzian manifolds with matter stress-energy `T_{μν}`.
  - Section 3 formalizes `Eqs. (12)`–`(13)`, `(15)`–`(16)`, and `(17)`–`(21)` in `PaperLib.Analysis.Variational.DynamicalNoether`; the Lie-bracket symmetry equation `Eq. (14)` (`[X^{[1]}, Γ] = λ Γ`) and a separate algebraic derivation reducing `IsNoetherSymmetryAlong` to `Eqs. (18)`–`(21)` are omitted because `Eqs. (17)`–`(21)` are established directly.
  - Section 3.1 verifies the four listed integrable potentials `V_A–V_D` (`Eqs. (22)`–`(25)`), their Clairaut duals `f_A–f_D` (in the stated specializations `V₁ = 0` or `V₀ = 0`), and their quadratic Killing conservation laws and Liouville integrability; no exhaustiveness proof that `V_A–V_D` are the sole integrable potentials is proved (none is given in `arXiv:2011.05615v1`).
  - Sections 1 and 5 are narrative introduction/discussion without theorem statements, and physical terminology ("stiff fluid", "dust fluid") is captured mathematically via the corresponding FLRW metric line elements and solution branches. Statement, sign, exponent, factor, and real-domain discrepancies in `arXiv:2011.05615v1` are amended in the formalized theorems and verified with compiling counterexamples in `## Formalization Notes`.
- **Shared library foundation**: Reuses `TauCeti` (Euler–Lagrange and Legendre duality, geodesic kinetic Lagrangians, Levi-Civita Christoffel symbols, cotangent symplectic forms, Liouville integrable systems, Jacobi elliptic functions) and `PaperLib` (`PaperLib.Analysis.ODE.AnalyticSystem` for Cauchy-majorant real-analytic autonomous ODE existence and `PaperLib.Analysis.Variational.DynamicalNoether` for dynamical/contact Noether symmetries and quadratic Killing conservation laws).

## Module Map

- [`HybridGravity.lean`](Papers/arxiv_2011_05615/HybridGravity.lean): Section 2 (`Eqs. (1)`–`(11)`) — 4D spatially flat FLRW metric `flrwMetric`, inverse, determinant `-N^2 a^6`, `christoffelSecondKind`, Ricci tensor `flrwRicci` & scalar `flrwRicciScalar`, conformal Palatini metric `palatiniMetric` (`h = φ g`), scalar-tensor vacuum action density `hybridActionDensity`, point-like Lagrangian `hybridLagrangian`, equivalence with `friedmannEq`, `raychaudhuriEq`, and `kleinGordonEq` at `N = 1`, conformal-time (`N = a`) minisuperspace metric `hybridMinisuperspaceMetric` on `hybridDomain`, flat isometry `hybridToCartesian` / `cartesianToHybrid`, and cotangent Hamiltonian `hybridHamiltonian`.
- [`PotentialsAndSymmetries.lean`](Papers/arxiv_2011_05615/PotentialsAndSymmetries.lean): Section 3.1 (`Eqs. (22)`–`(29)`) — potentials `potentialA`–`potentialD`, Clairaut duals `clairautFA`, `clairautFB`, `clairautFC_V1Zero`, `clairautFC_V0Zero`, `clairautFD_V1Zero`, quadratic Killing tensors `killingTensorA`–`D` and potentials `killingPotentialA`–`D`, conservation laws `conservedPhiA`–`D`, vanishing Poisson brackets, and `TauCeti.SmoothTwoForm.IsIntegrableSystem` (`isIntegrableSystem_potentialA`–`D`) on `hybridPhaseDomain`.
- [`SolutionsA.lean`](Papers/arxiv_2011_05615/SolutionsA.lean): Sections 3.2 and 4.1 (`Eqs. (30)`–`(40)`) — ARS leading-order balance, resonance, and consistency predicates; Cauchy-majorant inverse ODE existence `exists_analytic_inv_ode_sol`; polar reduction `polarToHybrid`, quadrature `quadratureA_integral`, `p = -1` Laurent (`rA_laurent4`, `O(τ^{14})`) and Cauchy-majorant analyticity (`exists_analytic_inv_sol_reducedOdeA`), `p = 1/2` Puiseux (`rB_puiseux3`, `O(τ^8)`), leading angular solutions `thetaA_leading_sol`/`thetaB_leading_sol`, real-domain obstruction `thetaB_real_obstruction`, and conformal FLRW scaling.
- [`SolutionsB.lean`](Papers/arxiv_2011_05615/SolutionsB.lean): Section 4.2 (`Eqs. (41)`–`(46)`) — Cartesian separation (`cartesianToHybrid`, `lagrangianB`, `separatedOdeB`), Jacobi elliptic (`jacobiCn`, `1/jacobiCn`, `jacobiSn/(1+jacobiCn)`) solutions, repaired `h₁ = 0` (`h1_zero_exact_sol`, `h1_zero_conformal_metric`) and `V₀ = 0` (`v0_zero_exact_sol`) branches, and step-4 ARS Laurent convergence (`aB_laurent2`, `exists_analytic_inv_sol_separatedOdeB`) for `V_B`.
- [`SolutionsC.lean`](Papers/arxiv_2011_05615/SolutionsC.lean): Section 4.3 (`Eqs. (47)`–`(48)`) — hyperbolic coordinate reduction `uvToHybridC` (`2 * lagrangianC`), separated ODEs `separatedOdeC`, Jacobi elliptic (`negPosPos` and `posPosPos` with `eulerLagrangeC` and `hybridDomain` witnesses), `h₁ = 0` exact solutions, and `p = -1` ARS / de Sitter `τ⁻¹` convergent analytic solutions (`exists_analytic_inv_sol_separatedOdeC`) for `V_C`.
- [`SolutionsD.lean`](Papers/arxiv_2011_05615/SolutionsD.lean): Section 4.4 (`Eqs. (49)`–`(57)`) — parabolic coordinates `uvToHybridD`, `lagrangianD`, repaired `hamiltonianD`, separated Hamilton–Jacobi actions `actionU_D`/`actionV_D`, `separatedOdeD`, parametric ODE, `h₁ = 0` invariant locus `ratioD`, and de Sitter `1 / t` solution `uvToHybridD_uSolD_vSolD_deSitter` for `V_D`.
- [`WitnessesAndErrata.lean`](Papers/arxiv_2011_05615/WitnessesAndErrata.lean): Non-degenerate intended-domain joint-satisfiability witnesses (`witness_hybridFLRW_cosmic_and_conformal`, `witness_hybridPhaseRegular_all_potentials`, `witness_deSitter_potentialD`, `witness_jacobi_potentialB`) and compiling counterexamples for all verified discrepancies in `arXiv:2011.05615v1`.
- `PaperLib.Analysis.Variational.DynamicalNoether`: Paper-independent, universe-polymorphic theory of dynamical/contact Noether symmetries (`Eqs. (13)`, `(15)`–`(16)`), quadratic Killing conservation (`Eqs. (17)`–`(21)`), Poisson-bracket involution, Clairaut Legendre duality, energy base case, and factor-of-2 sharpness counterexample.
