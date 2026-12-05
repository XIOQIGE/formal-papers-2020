# Formalization of `arXiv:2009.06628`

## Source & Attribution

- **Title**: *A fully-coupled framework for solving Cahn-Hilliard Navier-Stokes equations: Second-order, energy-stable numerical methods on adaptive octree based meshes*
- **Author(s)**: Makrand A Khanwale, Kumar Saurabh, Milinda Fernando, Victor M. Calo, James A. Rossmanith, Hari Sundar, Baskar Ganapathysubramanian
- **Copyright**: Copyright © 2020 Makrand A Khanwale, Kumar Saurabh, Milinda Fernando, Victor M. Calo, James A. Rossmanith, Hari Sundar, Baskar Ganapathysubramanian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.06628 (`arXiv:2009.06628`); DOI: https://doi.org/10.1016/j.cpc.2022.108501; Computer Physics Communications, (2022) 108501
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: The staged arXiv source archive does not carry a `vN` version suffix; it corresponds to the single arXiv posting `arXiv:2009.06628` dated 2020-09-13, matching the published CPC 2022 paper.)*

## Overview & Scope

This formalization covers **all** compiled mathematical definitions, propositions, lemmas, theorems, corollaries, and remarks in `arXiv:2009.06628` (`equations.tex`, `numerical_method.tex`, and `appendix.tex`), stated on canonical `Mathlib` / `TauCeti` / `PaperLib` Sobolev spaces (`TauCeti.W1p volume Ω 2`, `TauCeti.W1p0 volume Ω 2`, `TauCeti.PDE.SobolevH10Vec Ω`) over bounded open domains $\Omega \subset \mathbb{R}^d$ ($d > 1$).

- **Axioms**: Every theorem and counterexample is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.
- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2009_06628` and are exported by `Papers/arxiv-2009.06628.lean`.
- **Non-theorem empirical sections**: Sections 4–7 (`octree.tex`, `numerical_examples_withpdfFigures.tex`, `Scaling.tex`, `StrongScaling.tex`, `WeakScaling.tex`, `Components.tex`, and Appendix B) consist of parallel octree implementation details, PETSc solver options, empirical benchmark simulations, and strong/weak scaling plots with no mathematical theorem statements; they lie outside the formal theorem scope. Likewise, Subsection 3.2 (`subsec:semidiscrete_var_prob`) summarizes a previously published solvability strategy from Khanwale et al. (2020) without stating a theorem in this paper.
- **Source discrepancies & repairs**: Six minor typographical/formula discrepancies in the compiled source are documented with compiling counterexamples anchored to the open unit square $(0,1)^2 \subset \mathbb{R}^2$ (genuine Sobolev / $C^\infty$ carrier counterexamples for Errata 1–3 and 5–6, and algebraic time-step / denominator-sign counterexamples anchored to `(volume unitSquare).toReal` and `alpha` for Erratum 4) and sharp repaired theorems; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Role |
|---|---|
| `Papers/arxiv-2009.06628/Defs.lean` | Constitutive laws (`density`, `viscosity`, `freeEnergy`, `thermoCoeff`, `pullbackPhi`), `L²` inner product, norms, dissipation and total energy functionals, and Definition 1 (`IsSemiDiscreteCHNSSolution`). |
| `Papers/arxiv-2009.06628/SobolevCalculus.lean` | `H¹₀ × H¹` integration by parts (`w1p0_ibp`), weak solenoidality, product/polynomial chain rules in `W1p volume Ω 2`, skew-symmetry of divergence-form advection (`trilinearAdvection_skew`, `trilinearAdvection_self_eq_zero`, Remark `rem:skew-symmetry`), and repaired Appendix Proposition 2 (`forcing_aside_sobolev`, `forcing_aside_contDiff`). |
| `Papers/arxiv-2009.06628/Estimates.lean` | Lemma 2 (`midpoint_taylor_cubic_pointwise`, `free_energy_taylor_quartic`, `free_energy_taylor_general`), Lemma 3 (`correction_estimate`, `freeEnergy_pmax_bound`, `correction_estimate_quartic`), Lemma 4 (`evolution_term_pointwise`, `evolution_term_estimate`), and Lemma 5 (`temporal_correction_estimate_abs`, `temporal_correction_estimate`). |
| `Papers/arxiv-2009.06628/Conservation.lean` | Remark `rmk:phi_pullback` realizability bounds (`density_pullbackPhi_pos`, `viscosity_pullbackPhi_pos`), Proposition 1 (`mass_conservation`), weak continuity (`weak_continuity`, `continuity_eq_var_semi_disc`), and Remark `rem:consv_add` (`continuity_tested_velSqNorm`, `continuity_divergence_form`). |
| `Papers/arxiv-2009.06628/Forcing.lean` | Lemma 1 (`weak_forcing_equivalence`) and repaired Appendix Corollary 1 (`strong_forcing_equivalence_mod_grad`). |
| `Papers/arxiv-2009.06628/EnergyStability.lean` | Repaired Lemma 6 (`advection_estimate`) and repaired Theorem 1 (`energy_law_quartic`, `energy_stability_poly`, `energy_stability_sqrt`, `energy_stability_quartic_sqrt`). |
| `Papers/arxiv-2009.06628/RBVMS.lean` | Definition 2 RBVMS stabilization parameters (`rbvmsTauM`, `rbvmsTauC`, `rbvmsTauPhi` and positivity), strong residuals (`rbvmsResidualM`, `rbvmsResidualC`, `rbvmsResidualPhi`), wired discrete variational form (`IsRBVMSDiscreteSolution`), and variational consistency (`rbvms_consistency_of_zero_residuals`). |
| `Papers/arxiv-2009.06628/Counterexamples.lean` | Intended-domain joint non-vacuity (`nonvacuous_semiDiscreteCHNSSolution`, `nonvacuous_rbvmsDiscreteSolution`) and compiling counterexamples anchored to the open unit square $(0,1)^2$ for all six documented source discrepancies (Sobolev / $C^\infty$ carriers for Errata 1–3, 5–6; algebraic time-step / denominator-sign counterexamples anchored to `(volume unitSquare).toReal` and `alpha` for Erratum 4). |
| `Papers/arxiv-2009.06628.lean` | Root umbrella module re-exporting all eight submodules. |

## Paper-to-Lean Result Index

| Paper Item (`arXiv:2009.06628`) | Source Location | Lean Declaration (`Papers.arxiv_2009_06628.*`) | Notes |
|---|---|---|---|
| Energy functional `eqn:energy_functional` | `equations.tex:107` | `totalEnergy`, `totalEnergyLiteral` | Repaired gravity grouping; counterexample `counterexample_energy_functional_grouping` |
| Definition 1 (`defn:variational_form_sem_disc`) | `numerical_method.tex:59–92` | `IsSemiDiscreteCHNSSolution` | Joint non-vacuity proved in `nonvacuous_semiDiscreteCHNSSolution` |
| Remark `rmk:phi_pullback` (`eqn:phi_for_density`) | `numerical_method.tex:99–112` | `pullbackPhi`, `density_pullbackPhi_pos`, `viscosity_pullbackPhi_pos` | Exact bounds proved in `density_pullbackPhi_bounds`, `viscosity_pullbackPhi_bounds` |
| Proposition 1 (`prop:mass_conservation`) | `numerical_method.tex:117–127` | `mass_conservation` | Proved directly via constant test function `1 ∈ H¹(Ω)` |
| Lemma 1 (`lem:forcing_equivalent`) | `numerical_method.tex:129–137` | `weak_forcing_equivalence` | Proved on `H¹₀(Ω)^d × H¹(Ω)` with `H²` regularity on `φ̃` |
| Lemma 2 (`lem:free_en_taylor`) | `numerical_method.tex:208–221` | `free_energy_taylor_quartic`, `free_energy_taylor_general` | Includes exact quartic identity and general `C³` midpoint Taylor theorem |
| Lemma 3 (`lem:correction_estimate`) | `numerical_method.tex:224–255` | `correction_estimate`, `freeEnergy_pmax_bound`, `correction_estimate_quartic` | General and quartic double-well specializations |
| Remark `rem:consv_add` (`eqn:consv_added`) | `numerical_method.tex:268–278` | `weak_continuity`, `continuity_tested_velSqNorm`, `continuity_eq_var_semi_disc`, `continuity_divergence_form` | Derived from Cahn–Hilliard + solenoidality |
| Lemma 4 (`lem:evolution_term_estimate`) | `numerical_method.tex:282–306` | `evolution_term_pointwise`, `evolution_term_estimate` | Exact algebraic + integral identity |
| Lemma 5 (`lem:temporal_correction_estimate`) | `numerical_method.tex:417–437` | `temporal_correction_estimate_abs`, `temporal_correction_estimate` | General `|α|` form + paper `α ≥ 0` form |
| Lemma 6 (`lem:advection_estimate`) | `numerical_method.tex:438–462` | `advection_estimate` | Repaired `η̃` vs `√η̃` norm typo; counterexample `counterexample_viscous_dissipation_sqrt` |
| Theorem 1 (`thrm:energy_stability`) | `numerical_method.tex:712–736` | `energy_law_quartic`, `energy_stability_poly`, `energy_stability_sqrt`, `energy_stability_quartic_sqrt` | Repaired `∇ṽ`, `L_{v,max}²`, `|α|`, and `totalEnergy`; counterexamples in `Counterexamples.lean` |
| Definition 2 (`eqn:weak_VMS_disc`) | `numerical_method.tex:997–1068` | `rbvmsTauM`, `rbvmsTauC`, `rbvmsTauPhi`, `rbvmsResidualM`, `rbvmsResidualC`, `rbvmsResidualPhi`, `IsRBVMSDiscreteSolution`, `rbvms_consistency_of_zero_residuals` | Wired parameters & strong residuals, positivity, zero-residual consistency, and joint non-vacuity (`nonvacuous_rbvmsDiscreteSolution`) |
| Appendix Proposition 2 (`prop:forcing_aside`) | `appendix.tex:6–13` | `forcing_aside_sobolev`, `forcing_aside_contDiff` | Repaired index order; counterexample `counterexample_forcing_aside_literal` |
| Appendix Remark `rem:skew-symmetry` | `appendix.tex:27–60` | `trilinearAdvection`, `trilinearAdvection_skew`, `trilinearAdvection_self_eq_zero` | Skew-symmetry and vanishing on diagonal |
| Appendix Corollary 1 (`Strong equivalence of forcing`) | `appendix.tex:62–73` | `strong_forcing_equivalence_mod_grad` | Repaired modulo explicit gradient; counterexample `counterexample_strong_forcing_literal` |

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source of `arXiv:2009.06628` (Makrand A Khanwale, Kumar Saurabh, Milinda Fernando, Victor M. Calo, James A. Rossmanith, Hari Sundar, and Baskar Ganapathysubramanian, *A fully-coupled framework for solving Cahn-Hilliard Navier-Stokes equations: Second-order, energy-stable numerical methods on adaptive octree based meshes*, staged posting dated 2020-09-13). Each entry cites the exact compiled source location, provides a compiling counterexample anchored to the open unit square $(0, 1)^2 \subset \mathbb{R}^2$ in `Papers/arxiv-2009.06628/Counterexamples.lean` (genuine Sobolev / $C^\infty$ carrier counterexamples for Errata 1–3 and 5–6, and algebraic time-step / denominator-sign counterexamples anchored to `(volume unitSquare).toReal = 1` and `alpha` for Erratum 4), and states the sharp repair proved under standard Lean axioms.

---

### 1. Gravity potential grouping in total energy (`equations.tex:107`, `eqn:energy_functional`)

- **Compiled statement**: Equation `(eqn:energy_functional)` writes
  $$E_{\text{tot}}(\vec{v},\phi, t) = \frac{1}{2}\int_{\Omega}\rho(\phi)\|\vec{v}\|^2\,\mathrm{d}\vec{x} + \frac{1}{Cn\,We}\int_{\Omega}\left(\psi(\phi) + \frac{Cn^2}{2}\|\nabla\phi\|^2 + \frac{1}{Fr}\rho(\phi)y\right)\mathrm{d}\vec{x},$$
  placing $\frac{1}{Fr}\rho(\phi)y$ inside the $\frac{1}{Cn\,We}$ prefactor.
- **Discrepancy**: In the proof of Theorem 1 (`numerical_method.tex:799`), the gravitational energy change enters with coefficient $\frac{1}{Fr}$ (not $\frac{1}{Cn\,We\,Fr}$). Whenever $Cn\,We \neq 1$ and $\int_\Omega \rho(\phi) y\,\mathrm{d}\vec{x} \neq 0$, the literal formula disagrees with the energy functional satisfied by the discrete energy law.
- **Counterexample**: `Papers.arxiv_2009_06628.counterexample_energy_functional_grouping` on `unitSquare` with $\rho_+ = 1$, $\rho_- = 2$, $Cn = 1$, $We = 2$, $Fr = 1$, $\vec{v} = 0$, $\phi \equiv 1$ gives `totalEnergy = 1/2` whereas `totalEnergyLiteral = 1/4`.
- **Repair**: Move $+\frac{1}{Fr}\int_\Omega \rho(\phi) y\,\mathrm{d}\vec{x}$ outside $\frac{1}{Cn\,We}$ (`Papers.arxiv_2009_06628.totalEnergy`), under which Theorem 1 (`Papers.arxiv_2009_06628.energy_law_quartic`) holds identically.

---

### 2. Square root on viscosity in Lemma 6 dissipation definition (`numerical_method.tex:457–458`)

- **Compiled statement**: The display defining $\|\sqrt{\tilde{\eta}^k}\,\nabla\tilde{\vec{v}}^k\|_{L^2}^2$ in Lemma 6 writes
  $$\|\sqrt{\tilde{\eta}^k}\,\nabla\tilde{\vec{v}}^k\|_{L^2}^2 := \int_{\Omega} \sqrt{\tilde{\eta}^k}\,\|\nabla\vec{v}\|_F^2\,\mathrm{d}\vec{x},$$
  leaving a single $\sqrt{\tilde{\eta}^k}$ inside the integrand instead of $\tilde{\eta}^k = (\sqrt{\tilde{\eta}^k})^2$.
- **Discrepancy**: In the proof of Lemma 6 (`numerical_method.tex:531`), the viscous inner product is $(\sqrt{\tilde{\eta}^k}\partial_j \tilde{v}_i^k, \sqrt{\tilde{\eta}^k}\partial_j \tilde{v}_i^k) = \int_\Omega \tilde{\eta}^k \|\nabla\tilde{\vec{v}}^k\|_F^2\,\mathrm{d}\vec{x}$. Whenever $\tilde{\eta}^k \notin \{0, 1\}$ and $\nabla\tilde{\vec{v}}^k \neq 0$, the literal display differs from the actual viscous dissipation.
- **Counterexample**: `Papers.arxiv_2009_06628.counterexample_viscous_dissipation_sqrt` on `unitSquare` with $\eta_+ = 1$, $\eta_- = 4$, $\tilde{\phi} \equiv -1$ (so $\tilde{\eta} = 4 \neq 2 = \sqrt{4}$), and a smooth compactly supported velocity bump in $H^1_0(\Omega)^2$ proves `viscousDissipationLiteralSqrt ≠ viscousDissipation`.
- **Repair**: Define `Papers.arxiv_2009_06628.viscousDissipation` with integrand $\tilde{\eta}^k \|\nabla\tilde{\vec{v}}^k\|_F^2$, under which Lemma 6 (`Papers.arxiv_2009_06628.advection_estimate`) holds.

---

### 3. Omitted gradient in Theorem 1 energy law (`numerical_method.tex:716`, `energy_law`)

- **Compiled statement**: Equation `(energy_law)` in Theorem 1 writes the viscous dissipation term as $-\frac{\delta t}{Re}\|\sqrt{\tilde{\eta}^k}\,\tilde{\vec{v}}^k\|_{L^2}^2$, omitting the gradient operator $\nabla$ on $\tilde{\vec{v}}^k$ (whereas the proof at `numerical_method.tex:790, 823` and the time-step condition at `numerical_method.tex:730` include $\nabla\tilde{\vec{v}}^k$).
- **Discrepancy**: For any non-zero $\tilde{\vec{v}}^k \in H^1_0(\Omega)^d$ supported in a sufficiently small ball inside $\Omega$, the Poincaré inequality forces $\int_\Omega \tilde{\eta}^k \|\tilde{\vec{v}}^k\|^2 < \int_\Omega \tilde{\eta}^k \|\nabla\tilde{\vec{v}}^k\|_F^2$.
- **Counterexample**: `Papers.arxiv_2009_06628.counterexample_viscous_dissipation_no_grad` on `unitSquare` with $\eta_+ = \eta_- = 1$ and a compactly supported velocity bump in $H^1_0(\Omega)^2$ proves `viscousDissipationNoGrad ≠ viscousDissipation`.
- **Repair**: Restore $\nabla\tilde{\vec{v}}^k$ via `viscousDissipation` in `Papers.arxiv_2009_06628.energy_law_quartic` (which specializes Theorem 1 to the quartic double-well free energy `eqn:free_energy`).

---

### 4. Missing exponent and absolute value in Lemma 5 and Theorem 1 time-step restriction (`numerical_method.tex:422, 733, 836–838`, `eqn:temp_estimate_corr_cl`, `eqn:timestep_condition_thr`)

- **Compiled statement**: Equation `(eqn:timestep_condition_thr)` (and the preceding proof step `numerical_method.tex:836–838`) writes the second denominator term as $\frac{C_m\,\alpha\,L_{\phi,\text{max}}\,L_{\vec{v},\text{max}}}{8}$, dropping the square on $L_{\vec{v},\text{max}}$ from Lemma 5 (`numerical_method.tex:422`, `eqn:temp_estimate_corr_cl`, which has $L_{\vec{v},\text{max}}^2$) and omitting $|\cdot|$ around $\alpha = (\rho_+ - \rho_-)/(2\rho_+)$. Lemma 5 (`eqn:temp_estimate_corr_cl`) likewise omits $|\cdot|$ around $\alpha$.
- **Discrepancy**:
  1. When $L_{\vec{v},\text{max}} > 1$, the missing square makes the literal upper bound on $\delta t$ strictly larger than what guarantees inequality `(eqn:stab_condition)` (`numerical_method.tex:836–838`).
  2. When $\rho_- > \rho_+$, we have $\alpha < 0$, which makes the literal RHS of Lemma 5 negative and can render the literal denominator of `(eqn:timestep_condition_thr)` negative (leaving the square root undefined or vacuous).
- **Counterexamples** (disproving the algebraic time-step implication `numerical_method.tex:733, 836–838` and denominator positivity on `unitSquare`, with $C_m = (\text{volume}\ \mathrm{unitSquare}).\mathrm{toReal} = 1$ and the constitutive parameter `alpha ρPos ρNeg`):
  - `Papers.arxiv_2009_06628.counterexample_timestep_condition_literal` takes $C_m = (\text{volume}\ \mathrm{unitSquare}).\mathrm{toReal} = 1$, $\rho_+ = 2$, $\rho_- = 1$ ($\alpha = \text{alpha } 2\ 1 = 1/4 > 0$), $L_\phi = 1$, $L_v = 8$, $P_{\max} = 0$, $We = Cn = 1$, dissipation $= 1$, $\delta t = 1$: these satisfy the literal condition $\delta t = 1 \le \sqrt{4} = 2$ while violating `(eqn:stab_condition)` (`2 > 1`).
  - `Papers.arxiv_2009_06628.counterexample_timestep_alpha_sign` takes $C_m = (\text{volume}\ \mathrm{unitSquare}).\mathrm{toReal} = 1$ and $\rho_+ = 1 < 2 = \rho_-$ ($\alpha = \text{alpha } 1\ 2 = -1/2 < 0$), showing that the literal denominator is strictly negative for all $We, Cn > 0$.
- **Repair**: For Lemma 5, replace $\alpha$ with $|\alpha|$ in `Papers.arxiv_2009_06628.temporal_correction_estimate_abs` (and guard the signed bound in `Papers.arxiv_2009_06628.temporal_correction_estimate` with `0 ≤ alpha ρPos ρNeg`). For Theorem 1, replace $\alpha\,L_{\vec{v},\text{max}}$ with $|\alpha|\,L_{\vec{v},\text{max}}^2$, proved in `Papers.arxiv_2009_06628.energy_stability_poly`, `energy_stability_sqrt`, and `energy_stability_quartic_sqrt`.

---

### 5. Swapped indices in Appendix Proposition 2 (`appendix.tex:9`, `prop:forcing_aside`)

- **Compiled statement**: Proposition 2 writes
  $$\frac{\partial \tilde{\phi}^k}{\partial x_j}\left(\frac{\partial}{\partial x_j}\left(\frac{\partial \tilde{\phi}^k}{\partial x_i}\right)\right) = \frac{1}{2}\frac{\partial}{\partial x_j}\left(\frac{\partial \tilde{\phi}^k}{\partial x_i}\frac{\partial \tilde{\phi}^k}{\partial x_i}\right),$$
  swapping the free index $i$ and dummy summation index $j$ on the right-hand side relative to the intended gradient-squared identity $\frac{1}{2}\frac{\partial}{\partial x_i}\left(\frac{\partial \tilde{\phi}^k}{\partial x_j}\frac{\partial \tilde{\phi}^k}{\partial x_j}\right)$ (used in the proof of Lemma 1).
- **Discrepancy**: For a smooth function on $(0, 1)^2$ with mixed partial derivatives, both the un-summed and Einstein-summed readings of the literal right-hand side disagree with the left-hand side.
- **Counterexample**: `Papers.arxiv_2009_06628.counterexample_forcing_aside_literal` evaluates $\phi(x_0, x_1) = x_0 x_1$ at $(1/4, 3/4) \in (0, 1)^2$ for $i = 0$: the left-hand side equals $1/4$, while both the $j = 1$ term and the sum over $j \in \{0, 1\}$ of the literal right-hand side equal $3/4 \neq 1/4$.
- **Repair**: Swap $i$ and $j$ on the right-hand side to $\frac{1}{2}\partial_i\sum_j (\partial_j \phi)^2$, proved in both weak Sobolev (`Papers.arxiv_2009_06628.forcing_aside_sobolev`) and classical $C^2$ (`Papers.arxiv_2009_06628.forcing_aside_contDiff`) forms.

---

### 6. Missing gradient term in Appendix Corollary 1 (`appendix.tex:62–73`, *Strong equivalence of forcing*)

- **Compiled statement**: Appendix Corollary 1 asserts that for $\tilde{\phi}^k, \tilde{\mu}^k \in H^1(\Omega) \cap C_c^\infty(\Omega)$, the weak equivalence of forcing against all weakly divergence-free $\tilde{\vec{v}}^k \in \vec{H}_0^1(\Omega)$ implies the pointwise strong identity
  $$\frac{Cn}{We}\frac{\partial}{\partial x_j}\left(\frac{\partial \tilde{\phi}^k}{\partial x_i}\frac{\partial \tilde{\phi}^k}{\partial x_j}\right) = \frac{1}{We\,Cn}\tilde{\phi}^k\frac{\partial \tilde{\mu}^k}{\partial x_i}.$$
- **Discrepancy**: Testing only against divergence-free vector fields determines a vector field only up to an additive gradient $\nabla P$ (Helmholtz–de Rham orthogonality). From the chemical potential equation $\mu = \psi'(\phi) - Cn^2 \Delta\phi$, the two sides actually differ pointwise by the explicit gradient
  $$-\frac{Cn}{We}\frac{\partial}{\partial x_i}\left(\frac{\mu\phi - \psi(\phi)}{Cn^2} - \frac{1}{2}\|\nabla\phi\|^2\right),$$
  which does not vanish identically for non-trivial $\phi \in C_c^\infty(\Omega)$. (This corollary is unused by the energy-stability proof in Section 3, which relies only on Lemma 1's weak equivalence.)
- **Counterexample**: `Papers.arxiv_2009_06628.counterexample_strong_forcing_literal` constructs an explicit smooth compactly supported bump $\phi \in C_c^\infty((0, 1)^2)$ and $\mu := \psi'(\phi) - \Delta\phi \in C_c^\infty((0, 1)^2)$ (with $Cn = We = 1$) and proves via the Mean Value Theorem that there exists $x \in (0, 1)^2$ where the literal strong equality fails.
- **Repair**: State the exact pointwise identity modulo the explicit gradient potential above, proved in `Papers.arxiv_2009_06628.strong_forcing_equivalence_mod_grad`.
