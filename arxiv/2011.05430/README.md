# Entropy Admissibility of the Limit Solution for a Nonlocal Model of Traffic Flow

Lean 4 formalization of Alberto Bressan and Wen Shen, *"Entropy Admissibility of the Limit Solution
for a Nonlocal Model of Traffic Flow"* (`arXiv:2011.05430v1`, November 2020).

## Formalization Notes

Reference: Alberto Bressan and Wen Shen, *"Entropy Admissibility of the Limit Solution for a
Nonlocal Model of Traffic Flow"*, `arXiv:2011.05430v1` (https://arxiv.org/abs/2011.05430).

### 1. Typographical Integration Variable in Eq. (1.2)

- **Source location**: `main.tex`, Section 1, Eq. (1.2) (line 122).
- **Source text**:
  $$q(x) = \int_x^{+\infty} \varepsilon^{-1} e^{(x-y)/\varepsilon}\,\rho(y)\,ds.$$
- **Note**: The dummy variable of integration is printed as `ds` instead of `dy`. Elsewhere in the
  paper (including the differential identity Eq. (2.2)), the integral is over `y`. (In Section 2,
  Eq. (2.5) at `main.tex:223` has an analogous `ds` typo in the integrand of $J_1$.)
- **Formalization**: `nonlocalTrafficAvg` in [Defs.lean](Papers/arxiv_2011_05430/Defs.lean) integrates with respect to `y`
  over `Set.Ioi x`, preserving the intended identity
  $\rho = q_\varepsilon - \varepsilon \partial_x q_\varepsilon$ (`ae_nonlocalTrafficAvg_sub_mul_deriv_eq`
  in [NonlocalKernel.lean](Papers/arxiv_2011_05430/NonlocalKernel.lean)).

### 2. Secondary Citation Scope for Single-Entropy Uniqueness (`[DLOW, Panov94]`)

- **Source location**: `main.tex`, Section 2, Steps 1 and 3 (lines 195–197 and 270–271).
- **Source text**: Cites De Lellis–Otto–Westdickenberg (2004) and Panov (1994) to state that
  dissipating the single strictly convex quadratic entropy pair $(\eta, \psi)$ with
  $\eta(\rho) = \rho^2/2$ suffices to conclude uniqueness of the entropy weak solution to the Cauchy
  problem Eqs. (1.4)–(1.5).
- **Note**: Those cited results require genuine nonlinearity / convexity or concavity of the local
  flux $f(\rho) = \rho \, v(\rho)$ (more precisely, absence of linear/inflection degeneracies in the
  relevant range). Assumption **(A1)** (Eq. (1.3), `IsAdmissibleTrafficVelocity`) only assumes
  $v \in C^2([0, \rho_{\mathrm{jam}}])$, $v(\rho_{\mathrm{jam}}) = 0$, and $v'(\rho) \le -\delta_* < 0$,
  which allows $f(\rho) = \rho \, v(\rho)$ to change convexity at an interior inflection point. Under
  **(A1)** alone, a weak Cauchy solution can strictly dissipate $(\eta, \psi)$ while violating
  Kružkov's entropy inequality and failing uniqueness.
- **Constructive counterexample (`Counterexamples.lean`)**:
  - `inflectionTrafficVelocity` defines $v(\rho) = (3 - \rho)(4 - \rho)$ on $[0, 3]$, which is
    proved to satisfy `IsAdmissibleTrafficVelocity 3 1` (`isAdmissibleTrafficVelocity_inflectionTrafficVelocity`)
    while $f(\rho) = \rho(3 - \rho)(4 - \rho)$ has an inflection point at $\rho = 7/3$
    (`deriv_deriv_trafficFlux_inflectionTrafficVelocity_one = -8`,
    `deriv_deriv_trafficFlux_inflectionTrafficVelocity_three = 4`,
    `not_convexOn_trafficFlux_inflectionTrafficVelocity`,
    `not_concaveOn_trafficFlux_inflectionTrafficVelocity`).
  - `inflectionShockSol` defines the traveling Rankine–Hugoniot shock connecting left state $8/5$ to
    right state $29/10$ at speed $\sigma = -389/100$. It takes uniformly positive values in
    $[8/5, 29/10] \subseteq [0, 3]$ (`inflectionShockSol_mem_Icc`), has uniform spatial total
    variation $13/10$ (`eVariationOn_inflectionShockSol`), belongs to
    $C([0, +\infty); L^1_{\mathrm{loc}}(\mathbb{R}))$ (`tendsto_l1_inflectionShockSol`), satisfies
    the weak Cauchy conservation law (`isWeakCauchySolution1D_inflectionShockSol`), and strictly
    dissipates the quadratic traffic entropy pair $(\eta, \psi)$
    (`quadraticTrafficEntropy_dissipation_nonneg_inflectionShockSol`,
    `exists_quadraticTrafficEntropy_dissipation_pos_inflectionShockSol`), yet violates Kružkov's
    entropy inequality at $k = 27/10$ (`not_satisfiesKruzkovEntropy1DOn_inflectionShockSol`,
    `not_isEntropyAdmissibleWeakSolution1D_inflectionShockSol`,
    `not_isKruzkovEntropySolution1D_inflectionShockSol`).
- **Resolution of the Main Theorem**: The paper's Main Theorem itself holds unconditionally under
  **(A1)**. The renormalization and commutator dissipation argument of Section 2 extends directly to
  every $C^2$ convex entropy $\eta$ via the Legendre defect $\rho \eta'(\rho) - \eta(\rho)$
  ([EntropyBalance.lean](Papers/arxiv_2011_05430/EntropyBalance.lean), `nonlocalTraffic_convex_entropy_ineq`). Passing
  $\varepsilon_n \to 0^+$ for all $C^2$ convex entropies (`nonlocalTraffic_limit_convex_entropy_ineq`
  in [LimitPassage.lean](Papers/arxiv_2011_05430/LimitPassage.lean)) and approximating $|u - k|$ by
  $\eta_\delta(u) = \sqrt{(u - k)^2 + \delta^2}$ in [MainTheorem.lean](Papers/arxiv_2011_05430/MainTheorem.lean)
  establishes full Kružkov entropy admissibility and global uniqueness
  (`nonlocalTraffic_limit_entropy_admissible_and_unique`).

## Source & Attribution

- **Title**: *Entropy Admissibility of the Limit Solution for a Nonlocal Model of Traffic Flow*
- **Author(s)**: Alberto Bressan, Wen Shen
- **Copyright**: Copyright © 2020 Alberto Bressan, Wen Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.05430 (`arXiv:2011.05430`, version `arXiv:2011.05430v1`); arXiv math.AP (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization is proved **completely under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external/literature axioms.

Every compiled definition and theorem of `main.tex`
(`arXiv:2011.05430v1`) is formalized in full mathematical generality inside
`namespace Papers.arxiv_2011_05430`:

- The main theorem `nonlocalTraffic_limit_entropy_admissible_and_unique` (and its `eLpNorm`
  companion `nonlocalTraffic_limit_entropy_admissible_and_unique_of_eLpNorm`) proves that for any
  admissible velocity profile $v$ satisfying **(A1)** (`IsAdmissibleTrafficVelocity`), any
  sequence of weak nonlocal Cauchy solutions $\rho_{\varepsilon_n}$ (`IsNonlocalTrafficSolution`)
  taking values in $[0, \rho_{\mathrm{jam}}]$ with uniform spatial total variation bounds **(TV)**
  and converging in $L^1_{\mathrm{loc}}((0, +\infty) \times \mathbb{R})$ to $\rho$ as
  $\varepsilon_n \to 0^+$, the limit $\rho$:
  1. takes values in $[0, \rho_{\mathrm{jam}}]$ almost everywhere on $(0, +\infty) \times \mathbb{R}$,
  2. is a boundary-inclusive Kružkov entropy-admissible weak solution
     (`IsEntropyAdmissibleWeakSolution1D`) of $\partial_t \rho + \partial_x(\rho v(\rho)) = 0$,
  3. is a distributional weak Cauchy solution (`IsWeakCauchySolution1D`),
  4. agrees almost everywhere on $(0, +\infty) \times \mathbb{R}$ with every other
     $[0, \rho_{\mathrm{jam}}]$-valued entropy-admissible weak solution, and
  5. agrees almost everywhere with the unique global 1D Kružkov entropy solution constructed on the
     global $C^1$ extension `extTrafficVelocity ρJam v`.
- As explained in `## Formalization Notes`, the paper's secondary invocation of
  De Lellis–Otto–Westdickenberg (2004) and Panov (1994) for single-entropy uniqueness does not
  apply verbatim when $f(\rho) = \rho v(\rho)$ has inflection points (`Counterexamples.lean`). The
  formalized proof repairs this gap without altering the main theorem's hypotheses by running the
  renormalized commutator argument across all $C^2$ convex entropies and passing to the limit of
  the smooth Kružkov approximations $\eta_\delta(u) = \sqrt{(u - k)^2 + \delta^2}$.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2011_05430/Defs.lean) | Admissible velocities `(A1)`, $C^1$ Lipschitz extension `extTrafficVelocity`, exponential look-ahead average `nonlocalTrafficAvg`, weak/entropy solution predicates, convex & quadratic entropy pairs, and algebraic flux decompositions. |
| [Counterexamples.lean](Papers/arxiv_2011_05430/Counterexamples.lean) | Stationary non-affine BV red-light queue witness (`redLightQueueDensity`, `quadTrafficVelocity`) and the inflection-flux counterexample (`inflectionTrafficVelocity`, `inflectionShockSol`). |
| [NonlocalKernel.lean](Papers/arxiv_2011_05430/NonlocalKernel.lean) | Differential relation $\rho = q_\varepsilon - \varepsilon \partial_x q_\varepsilon$, uniform-BV $L^1_{\mathrm{loc}}$ convergence $q_{\varepsilon_n} \to \rho$, and classical spatial commutator identities $J$–$J_5$. |
| [TransportCommutator.lean](Papers/arxiv_2011_05430/TransportCommutator.lean) | 1D Lipschitz calculus, scaled spatial mollification `convMoll`, and uniform $L^1$ estimates for the Friedrichs commutator `friedrichsComm`. |
| [MollifiedBalance.lean](Papers/arxiv_2011_05430/MollifiedBalance.lean) | Fixed-$\delta$ spatially mollified entropy balance and flux-commutator decomposition. |
| [Renormalization.lean](Papers/arxiv_2011_05430/Renormalization.lean) | $\delta \to 0^+$ distributional renormalization `nonlocalTraffic_renormalized_transport_eq` for weak BV solutions and arbitrary $C^1$ entropies. |
| [EntropyBalance.lean](Papers/arxiv_2011_05430/EntropyBalance.lean) | Finite-$\varepsilon$ convex and quadratic distributional entropy balance and dissipation inequalities (`nonlocalTraffic_convex_entropy_ineq`, `nonlocalTraffic_quadratic_entropy_ineq`). |
| [CauchyBridge.lean](Papers/arxiv_2011_05430/CauchyBridge.lean) | Equivalence between boundary-inclusive Kružkov admissibility, weak Cauchy conservation, global 1D Kružkov solutions, and $[0, \rho_{\mathrm{jam}}]$-restricted flux agreement. |
| [InitialTrace.lean](Papers/arxiv_2011_05430/InitialTrace.lean) | Essential time-averaged $L^1_{\mathrm{loc}}$ initial trace at $t \to 0^+$ (`tendsto_average_l1_initial_trace`). |
| [UniquenessBridge.lean](Papers/arxiv_2011_05430/UniquenessBridge.lean) | Kružkov variable-doubling cone contraction, global 2D a.e. uniqueness `isEntropyAdmissibleWeakSolution1D_unique_ae`, and traffic existence/uniqueness `exists_unique_traffic_entropy_solution`. |
| [LimitPassage.lean](Papers/arxiv_2011_05430/LimitPassage.lean) | Velocity-extension solution equivalence, $[0, \rho_{\mathrm{jam}}]$ range preservation, and $\varepsilon_n \to 0^+$ limit passage for Step 3 quadratic and general $C^2$ convex entropies (`nonlocalTraffic_limit_convex_entropy_ineq`). |
| [MainTheorem.lean](Papers/arxiv_2011_05430/MainTheorem.lean) | Smooth Kružkov approximation $\eta_\delta(u) = \sqrt{(u - k)^2 + \delta^2}$, Main Theorem `nonlocalTraffic_limit_entropy_admissible_and_unique`, and joint non-vacuity witness `nonlocalTraffic_limit_witness_quadRedLightQueue`. |
| [../arxiv-2011.05430.lean](Papers/arxiv_2011_05430/) | Top-level umbrella importing all modules of the formalization. |
