# Formalization of *Positivity of temperature for some non-isothermal fluid models*

Lean 4 formalization of `arXiv:2011.07192` (*Positivity of temperature for some non-isothermal fluid models*) covering the energetic-variational thermodynamic derivation of all three non-isothermal fluid models, the parabolic maximum/minimum principle machinery on the flat torus $\mathbb{T}^n$, the weighted auxiliary-variable estimates for the ideal gas system, and the ODE asymptotic analysis and high/low-density estimates for the non-isothermal porous media system. All proofs in this formalization rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with four quantitative statement discrepancies repaired alongside explicit counterexample proofs (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Positivity of temperature for some non-isothermal fluid models*
- **Author(s)**: Ning-An Lai, Chun Liu, Andrei Tarfulea
- **Copyright**: Copyright © 2022 Ning-An Lai, Chun Liu, Andrei Tarfulea (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.07192 (`arXiv:2011.07192`); DOI: https://doi.org/10.1016/j.jde.2022.08.025; Journal of Differential Equations (Rank #69)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Domain and carriers**: Spatial domains use `EuclideanSpace ℝ (Fin n)` with $\mathbb{Z}^n$-lattice periodicity (`Dynamics.IsLatticePeriodic`) descending to `UnitAddTorus (Fin n)` ($\mathbb{T}^n$), Mathlib's `InnerProductSpace.gradient` and `InnerProductSpace.laplacian`, `TauCeti.PDE.pointwiseDiv`, and `ContDiffOn ℝ ∞`.
- **Errata and repairs**: Four quantitative statement issues in `main.tex` are disproved via explicit counterexamples and proved in repaired form; see [Formalization Notes](#formalization-notes) for exact `.tex` line citations and declaration names.
- **Joint non-vacuity**: Joint satisfiability of all standing and regime hypotheses is proved in `Papers.arxiv_2011_07192.idealGas_hypotheses_nonvacuous`, `Papers.arxiv_2011_07192.porousMedia_highDensity_nonvacuous`, and `Papers.arxiv_2011_07192.porousMedia_lowDensity_nonvacuous`.

## Module Structure

- [`Papers/arxiv_2011_07192.lean`](Papers/arxiv_2011_07192/): umbrella module re-exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_2011_07192/Defs.lean): Eulerian differential operators (`timeDeriv`, `spaceGrad`, `spaceLaplacian`, `spaceDiv`), smooth periodic fields (`IsSmoothPeriodicField`), free energies (`idealGasFreeEnergy`, `porousMediaFreeEnergy`, `genPorousMediaFreeEnergy`), and PDE predicates (`IsIdealGasPDE`, `IsPorousMediaPDE`, `IsGenPorousMediaPDE`).
- [`ThermodynamicModels.lean`](Papers/arxiv_2011_07192/ThermodynamicModels.lean): Sections 2–3 of `main.tex` — thermodynamic Legendre relations (`internalEnergy_eq_sub_theta_deriv`, `deriv_legendre_entropy`, `deriv_legendre_density`, `deriv_thermoPressure_theta`, `gradient_thermoPressure_legendre`), least-action and maximum-dissipation variational derivation of Darcy's law (`darcy_variational`), equivalence of energy and entropy laws (`firstLaw_iff_entropyLaw`, `entropy_to_temp_eq`), and model derivations (`isIdealGasPDE_of_thermoLaws`, `isPorousMediaPDE_of_thermoLaws`, `isGenPorousMediaPDE_of_thermoLaws`).
- [`ParabolicMaxPrinciple.lean`](Papers/arxiv_2011_07192/ParabolicMaxPrinciple.lean): spatial extrema (`torusMin`, `torusMax`), parabolic comparison principles on `[0, t₁]` (`parabolic_min_principle_on_Icc`, `parabolic_max_principle_on_Icc`), positivity bootstrap on `[0, T)` (`bootstrap_pos_on_Ico`, `pos_at_endpoint_of_deriv_ge_neg_mul`), and calculus identities for weighted quantities `F(ρ) ρ θ`.
- [`PorousMediaODE.lean`](Papers/arxiv_2011_07192/PorousMediaODE.lean): ODE branches `pmPsiPos` and `pmPsiNeg`, smooth weights `pmWeightPos` and `pmWeightNeg`, small- and large-density bounds, dissipation factor `pmGTildeRatio` and its asymptotic signs (`exists_pmGTildeRatio_pos_large`, `exists_pmGTildeRatio_pos_small_neg`), and unscaled multiplier counterexample (`not_exists_unscaled_pmWeightNeg_bound`).
- [`IdealGasMaxMin.lean`](Papers/arxiv_2011_07192/IdealGasMaxMin.lean): Section 4 of `main.tex` — ideal gas discriminant bounds (`idealGasGenDiscrim_ge`, `not_idealGasGenDiscrim_ge_paper_bound`), weighted PDE identity (`idealGas_weighted_pde_of_ode`), `G̃_±` signs, global positivity (`idealGas_positivity_of_initial_pos`), repaired main max/min theorem (`idealGas_maxMin`), and constant-solution counterexample to literal `\eqref{drate}` (`not_idealGas_literal_drate`).
- [`PorousMediaMaxMin.lean`](Papers/arxiv_2011_07192/PorousMediaMaxMin.lean): Section 5 of `main.tex` — density rescaling equivalence (`isPorousMediaPDE_rescale`, `isPorousMediaPDE_rescale_conductivity`), unscaled rescaling counterexample (`not_isPorousMediaPDE_unscaled_rescale`), weighted PDE identities (`porousMedia_weighted_pde_pos`, `porousMedia_weighted_pde_neg`), high-density lower bounds (`porousMedia_maxMin_highDensity`), repaired low-density estimates (`porousMedia_maxMin_lowDensity`), literal `\eqref{lbdrho}` corollary for `1 ≤ κ₁` (`porousMedia_maxMin_lowDensity_of_one_le`), vanishing-density limits, and self-maintaining low-density regime (`porousMedia_lowDensity_selfMaintaining`).

## Formalization Notes

Formalization notes for Ning-An Lai, Chun Liu, and Andrei Tarfulea, *Positivity of temperature for some non-isothermal fluid models* (`arXiv:2011.07192`, `main.tex`). All counterexamples and repaired theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Statement Discrepancies and Repairs

### 1. Missing initial-data constant in `\eqref{drate}` (`main.tex:541-546`, )

- **Source statement**: Part III asserts that for any smooth periodic solution $(\rho, \theta)$ with positive initial data, there exist constants $c_1 > 0$ and $c_2 < 0$ depending only on $\kappa_1, \kappa_2, \widetilde{D}$ such that
  $$\rho(t, x) \le \min\{\theta(t, x)^{-c_1}, \theta(t, x)^{-c_2}\}.$$
- **Discrepancy**: Every positive constant pair $(\rho, \theta) \equiv (2, 1)$ is an exact smooth periodic solution to `\eqref{idmodel}` satisfying all standing hypotheses, yet $\rho(0, 0) = 2 > 1 = \min\{1^{-c_1}, 1^{-c_2}\}$ regardless of $c_1, c_2$.
- **Counterexample & repair**: Disproved in `Papers.arxiv_2011_07192.not_idealGas_literal_drate`. With an initial-data-dependent multiplicative constant $C > 0$, the repaired inequality $\rho(t, x) \le C \min\{\theta(t, x)^{-c_1}, \theta(t, x)^{-c_2}\}$ (together with quantitative vanishing of $\rho$ as $\theta \to \infty$ or $\theta \to 0^+$) is proved in `Papers.arxiv_2011_07192.idealGas_maxMin`.

### 2. Ideal gas ODE discriminant lower bound (`main.tex:642`)

- **Source statement**: Claims the generalized quadratic discriminant $\Delta(\rho) = \beta^2 \kappa_1^2 \rho^2 + 2(\beta - 2)\kappa_1 \rho D + D^2$ is bounded below by $(\beta^2 - 1)\kappa_2^2 \rho^2$.
- **Discrepancy**: Taking $\kappa_1 = 1$, $\kappa_2 = 10$, $\beta = 1.1$, $\rho = 1$, and $D = 0.9$ gives $\Delta = 0.4 > 0$, whereas $(\beta^2 - 1)\kappa_2^2 \rho^2 = 21$.
- **Counterexample & repair**: Disproved in `Papers.arxiv_2011_07192.not_idealGasGenDiscrim_ge_paper_bound`. Completing the square yields the sharp lower bound $\Delta \ge 4(\beta - 1)\kappa_1^2 \rho^2 > 0$, proved in `Papers.arxiv_2011_07192.idealGasGenDiscrim_ge`.

### 3. Conductivity rescaling in `\eqref{eq:pm2}` (`main.tex:782-795`)

- **Source statement**: Introduces $\tilde{\rho} := \kappa_1^{1/a} \rho$ and rewrites `\eqref{nonisopm}` as `\eqref{eq:pm2}` with $\kappa_1$ replaced by $1$ and the original conductivity $\kappa_3 = a D \theta$ left unrescaled.
- **Discrepancy**: Substituting $\tilde{\rho} = \kappa_1^{1/a} \rho$ multiplies every left-hand-side term of both the mass equation and the energy equation (`pmEnergyLHS`) by $\kappa_1^{1/a}$. Thus `\eqref{eq:pm2}` holds if and only if $\kappa_3$ is simultaneously rescaled to $\kappa_1^{1/a} \kappa_3$ (equivalently $\widetilde{D} = \kappa_1^{1/a} D$). For $(\kappa_1, \kappa_2, a, D) = (2, 1, 1, 1)$, $\rho \equiv 1$, and $\theta(t, x) = 2 + \cos(2\pi x_0)$ at $(t, x) = (0, 0)$, the unscaled residual fails to agree with the scaled energy equation.
- **Counterexample & repair**: Disproved in `Papers.arxiv_2011_07192.not_isPorousMediaPDE_unscaled_rescale`. The exact equivalence with rescaled conductivity is proved in `Papers.arxiv_2011_07192.isPorousMediaPDE_rescale` and `Papers.arxiv_2011_07192.isPorousMediaPDE_rescale_conductivity`.

### 4. Low-density exponential rate in `\eqref{lbdrho}` (`main.tex:760-768`, `1011-1015`,  Part II)

- **Source statement**: Part II states that for $\rho(t, x) < \underline{\rho}$, there exist $c_1, c_2 > 0$ such that $\rho \theta \exp(D \rho^{-a-1} / (\kappa_2(a+1))) \ge c_2$ and $\rho \exp(D \rho^{-a-1} / (\kappa_2(a+1))) \ge c_2 / c_1$.
- **Discrepancy**: Under the corrected rescaling $\tilde{\rho} = \kappa_1^{1/a} \rho$ and $\widetilde{D} = \kappa_1^{1/a} D$, the small-$\tilde{\rho}$ exponential growth rate $\widetilde{D} \tilde{\rho}^{-a-1} / (\kappa_2(a+1))$ becomes $D \rho^{-a-1} / (\kappa_1 \kappa_2 (a+1))$ in the original density $\rho$. Whenever $0 < \kappa_1 < 1$, the unscaled profile $\exp(D \rho^{-a-1} / (\kappa_2(a+1)))$ underestimates the true small-density multiplier `pmWeightNeg` at $r \to 0^+$. (By contrast, in Part I at high density, the rescaled large-$\tilde{\rho}$ factor $\tilde{\rho}^a = \kappa_1 \rho^a$ matches the stated factor in  Part I, whereas the proof line `main.tex:1005` omits $\kappa_1$.)
- **Counterexample & repair**: The failure of the unscaled small-density bound for $0 < \kappa_1 < 1$ is proved in `Papers.arxiv_2011_07192.not_exists_unscaled_pmWeightNeg_bound`. The repaired bound with rate $D / (\kappa_1 \kappa_2 (a+1))$ is proved for all $\kappa_1 > 0$ in `Papers.arxiv_2011_07192.porousMedia_maxMin_lowDensity` (and self-maintaining variant `Papers.arxiv_2011_07192.porousMedia_lowDensity_selfMaintaining`), coincides with `\eqref{lbdrho}` at $\kappa_1 = 1$, and implies literal `\eqref{lbdrho}` whenever $1 \le \kappa_1$ (`Papers.arxiv_2011_07192.porousMedia_maxMin_lowDensity_of_one_le`).

### Minor Typographical Notes

- `main.tex:172`: prints $e = \Psi - \partial_\theta \Psi$, omitting the factor $\theta$ in $\Psi - \theta \partial_\theta \Psi$ (`internalEnergy_eq_sub_theta_deriv`).
- `main.tex:430` (`\eqref{pmpre3}`): prints $\theta \rho^{\alpha - 1} \nabla \cdot u$ instead of $\rho^\alpha \nabla \cdot u$ matching `\eqref{pmp}` (`isPorousMediaPDE_of_thermoLaws`).
- `main.tex:537`: prints $\widetilde{D} > $ with the right-hand zero omitted.
- `main.tex:709`: prints $+ 4\tilde{D}$ instead of $+ 4\tilde{D}^2$ in the squared inequality (the conclusion $\widetilde{G}_+ < 0$ holds as proved in `idealGasGTildePosFactor_neg`).
- `main.tex:714`: prints $\kappa_2$ instead of $\kappa_1$ in the prefactor of $\widetilde{G}_-$ (`idealGasGTildeNegFactor_pos`).
- `main.tex:919, 922` (`\eqref{eq:fn-asymp}`): the large-density logarithmic derivative of $f_-$ has coefficient $-a / \kappa_2$ (decay profile $\exp(-(1/\kappa_2)\rho^a)$ in $\tilde{\rho}$), rather than $-a^2 / (\kappa_2 (a + 1))$ (`exists_pmWeightNeg_upper_large`); in the proof lines `main.tex:1005, 1008`, the factor $\kappa_1$ from $\tilde{\rho}^a = \kappa_1 \rho^a$ is omitted while present in the theorem statement `main.tex:756, 758` (`porousMedia_maxMin_highDensity`).
- `main.tex:953-966`: intermediate asymptotic expansion formulas for $\widetilde{G}_+$ contain minor coefficient and exponent misprints, while the leading-order signs ($\widetilde{G}_+ > 0$ as $r \to \infty$, $\widetilde{G}_+ < 0$ as $r \to 0^+$) hold (`exists_pmGTildeRatio_pos_large`, `exists_pmGTildeRatio_pos_small_neg`).
