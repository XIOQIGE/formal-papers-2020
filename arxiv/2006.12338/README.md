# Formalization of `arXiv:2006.12338v1`

Formalization in Lean 4 of Vladimir Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck, Jalal
Kazempour, and Pierre Pinson, *"Differentially Private Convex Optimization with Feasibility
Guarantees"*, [`arXiv:2006.12338v1`](https://arxiv.org/abs/2006.12338).

## Source & Attribution

- **Title**: *Differentially Private Convex Optimization with Feasibility Guarantees*
- **Author(s)**: Vladimir Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson
- **Copyright**: Copyright © 2020 Vladimir Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.12338 (`arXiv:2006.12338v1`); arXiv cs.CR (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Paper Modules (`Papers/arxiv_2006_12338/`)

- [`Defs.lean`](Papers/arxiv_2006_12338/Defs.lean): Parametric convex optimization program `(1)` (`BaseProblem`), metric
  $\alpha$-indistinguishability (`AlphaIndistinguishable`, `HasL1Sensitivity`, `HasL2Sensitivity`,
  `IsAlphaDPOn`, `IsPureAlphaDPOn`), affine recourse `(2)`, identity and disjoint sum query
  recourse sets (`IdentityRecourseSet`, `SumRecourseSet`, `IsImplementableQuery`),
  chance-constrained program `(3a)`–`(3c)` and balance equations `(4)`, PIQ/PSQ/Gaussian/iterative
  mechanisms, analytic SOCP and variance objectives, and the DC-OPF `EnergyNetwork` model
  `(10a)`–`(10d)`.
- [`Privacy.lean`](Papers/arxiv_2006_12338/Privacy.lean): Section 2 sensitivity bounds and Theorem 1 (Laplace mechanism),
  Section 3 query characterizations and expectation identities, rank-nullity implementability bound
  with the $K_3$ flow-conservation counterexample, Theorems 2–3 (PIQ and PSQ mechanisms, including
  Equation `(5)`), and post-processing immunity.
- [`PrivacyComposition.lean`](Papers/arxiv_2006_12338/PrivacyComposition.lean): Theorems 4–5 (Gaussian mechanisms and
  iterative composition, Algorithms 3–4) and compact-box strictly-convex unreleased-coordinate
  sharpness counterexamples.
- [`Reformulations.lean`](Papers/arxiv_2006_12338/Reformulations.lean): Section 4 expected quadratic and affine cost
  reformulations, rectangular hypercube vertex equivalence `(6)` and Theorem 6
  (Margellos–Goulart–Lygeros sample confidence bound) with necessity counterexample, analytic SOCP
  reformulation `(7)` for symmetric unimodal (Gauss inequality) and Gaussian (exact quantile iff)
  perturbations with Bonferroni joint guarantees and sharpness counterexample, and Section 5
  variance-aware objectives `(8)`–`(9)`, convexity, and Frobenius repair.
- [`EnergyAllocation.lean`](Papers/arxiv_2006_12338/EnergyAllocation.lean): Section 6 DC-OPF conservation laws, potential
  gauge invariance, feasible-set convexity, exact standard-form embedding `EnergyNetwork.toBaseProblem`
  into `BaseProblem`, and unconditional Proposition 1 aggregate supply sensitivity.
- [`EnergySensitivity.lean`](Papers/arxiv_2006_12338/EnergySensitivity.lean): Connected three-bus congested DC-OPF
  counterexample to literal nodal $\ell_1$-sensitivity in Proposition 1, and sharp coordinatewise
  monotone and uncongested strictly convex DC-OPF $\ell_1$-sensitivity repairs.
- [`JointWitness.lean`](Papers/arxiv_2006_12338/JointWitness.lean): End-to-end joint witness on a connected three-bus
  uncongested DC-OPF network over $[8, 9]^3$ verifying deterministic sensitivity, query
  implementability, balance equations, pure Laplace and $(\varepsilon, \delta)$-Gaussian privacy,
  $T = 2$ iterative composition, analytic SOCP and `2^9`-vertex box feasibility,
  Margellos–Goulart–Lygeros sample confidence, and Section 4 ("Objective function reformulation") /
  Section 5 (Equations `(8)`–`(9)`) variance identities jointly on one domain object.

### Reusable Domain Modules (`PaperLib/`)

- [`PaperLib/Probability/Unimodal/WintnerConvolution.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/Unimodal/WintnerConvolution.lean):
  Wintner's symmetric unimodal convolution theorem (1938), linear-functional closure on `Measure.pi`,
  centered symmetric unimodal Gauss tail bounds, and the $(2 / (9 \eta))^{1/2}$ halfspace SOCP
  safety factor.
- [`PaperLib/Optimization/ChanceConstrained/RectangularScenario.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/ChanceConstrained/RectangularScenario.lean):
  Hyperrectangle vertex convex-hull representation, sample bounding-box measurability, and the
  Margellos–Goulart–Lygeros (2014) sample complexity confidence theorem via Alamo–Tempo–Luque
  Chernoff binomial-tail bounds and sequential peeling.

## Formalization Notes

Formal verification of `arXiv:2006.12338v1` identified the following minor mathematical
discrepancies in the compiled manuscript; each entry records the exact source location, a
machine-checked counterexample under the stated assumptions, and the sharp repaired statement
verified in `Papers.arxiv_2006_12338`:

1. **Binary equality-matrix $\ell_1$-sensitivity without monotonicity or column bounds**
   (`arxiv.tex:352–354`, Section 2, `arXiv:2006.12338v1`): For binary matrices
   $G \in \{0, 1\}^{\ell \times n}$ representing $G z = d$ with $d \in [0, 1]^\ell$, equality
   constraints alone do not imply $\Delta_\alpha \le \alpha$ when binding inequality constraints
   induce non-monotone redispatch. `Papers.arxiv_2006_12338.not_hasL1Sensitivity_binary_eqMat_nonmonotone`
   ([`Privacy.lean`](Papers/arxiv_2006_12338/Privacy.lean)) constructs a strictly convex compact nonempty `BaseProblem` with
   $G = [1\;\;1]$ and $D = [0, 1]^1$ whose unique optimal map has
   $\|M([1/2]) - M([4/5])\|_1 = 3/5 > 3/10 = \alpha$. Repaired under nonzero column sums and
   coordinatewise monotonicity in `hasL1Sensitivity_of_colSum_ge_one_monotone` and
   `hasL1Sensitivity_of_binary_eqMat_monotone`.

2. **Identity-query implementability under rank $n - 1$ flow conservation**
   (`arxiv.tex:449–451`, Section 3 Example, `arXiv:2006.12338v1`): Every admissible recourse
   $Z \in \mathcal{Q}(I)$ with $G Z = 0$ satisfies the rank-nullity bound
   $\mathrm{Tr}(I) \le n - \mathrm{rank}(G)$, so $\mathrm{rank}(G) = n - 1$ permits only
   $\mathrm{Tr}(I) \le 1$, not $\mathrm{Tr}(I) < n$ for $n \ge 3$.
   `Papers.arxiv_2006_12338.not_isImplementableQuery_triangle_incidence`
   ([`Privacy.lean`](Papers/arxiv_2006_12338/Privacy.lean)) exhibits the oriented $K_3$ incidence matrix ($n = 3$,
   $\mathrm{rank}(G) = 2$) with $I = \mathrm{diag}(1, 1, 0)$ ($\mathrm{Tr}(I) = 2 < 3$). Sharp
   characterizations are proved in `trace_le_sub_rank_of_isImplementableQuery` and
   `isImplementableQuery_onesRow_iff_trace_lt`.

3. **Post-processing feasibility testing of unreleased coordinates (Section 3, Theorem 5, and Algorithms 3–4)**
   (`arxiv.tex:532`, Section 3; Theorem 5, `arxiv.tex:541–544`; Algorithms 3–4, `arxiv.tex:1078, 1099`,
   `arXiv:2006.12338v1`): Testing or branching on $A \hat{z} \le b$ inspects unreleased coordinates
   of $\hat{z} = \tilde{z}(d) + Z(d)\xi$ whenever $A$ is nonzero outside the released subspace,
   breaking $\varepsilon$-DP in both single-shot feasibility checking and the iterative composition
   claim of Theorem 5 (Algorithms 3–4, line 6).
   `Papers.arxiv_2006_12338.not_isPureAlphaDPOn_joint_unreleased_feasibility_bit` and
   `Papers.arxiv_2006_12338.not_isPureAlphaDPOn_iterative_unreleased_test`
   ([`PrivacyComposition.lean`](Papers/arxiv_2006_12338/PrivacyComposition.lean)) construct strictly convex, compact
   nonnegative box `BaseProblem` instances with unique optimal maps violating `IsPureAlphaDPOn`;
   the repaired mechanisms `isAlphaDPOn_with_public_feasibility_bit` ([`Privacy.lean`](Papers/arxiv_2006_12338/Privacy.lean)),
   `iterative_piq_pureAlphaDP_and_feasibility`, and `iterative_psq_pureAlphaDP_and_feasibility`
   ([`PrivacyComposition.lean`](Papers/arxiv_2006_12338/PrivacyComposition.lean)) test only the released output $I\hat{z}$
   or $S\hat{z}$.

4. **Theorem 3 parenthesization, Algorithm 4 noise scale, and Appendix D geometric sum**
   (`arxiv.tex:478, 1028, 1091, 1127`, `arXiv:2006.12338v1`): Theorem 3 (Equation `(5)`) and
   Appendix B write $S(\tilde{z}(d) + Z(d))\xi$ in place of $S(\tilde{z}(d) + Z(d)\xi)$; Algorithm 4
   line 2 (`arxiv.tex:1091`) writes $\mathrm{Lap}(T \Delta_\alpha \varepsilon)$ instead of
   $\mathrm{Lap}(T \Delta_\alpha / \varepsilon)$; and Appendix D starts the geometric sum at
   $i = 1$ rather than $i = 0$
   ($1 - (1 - \eta)\sum_{i=1}^{T-1}\eta^i = 1 - \eta + \eta^T \neq \eta^T$). Repaired in
   [`Defs.lean`](Papers/arxiv_2006_12338/Defs.lean) and `pow_iterStepBound_le`
   ([`PrivacyComposition.lean`](Papers/arxiv_2006_12338/PrivacyComposition.lean)).

5. **Laplace covariance diagonal formula in Section 4 ("Objective function reformulation")**
   (`arxiv.tex:549`, Section 4, "Objective function reformulation", `arXiv:2006.12338v1`): Centered
   Laplace noise $\mathrm{Lap}(0, b)$ has variance $2 b^2$, not $b$.
   `Papers.arxiv_2006_12338.not_variance_laplaceMeasure_eq_scale`
   ([`Reformulations.lean`](Papers/arxiv_2006_12338/Reformulations.lean)) proves $\int x^2\,\mathrm{d}\mathrm{Lap}(0, 1) \ne 1$
   and $\int x^2\,\mathrm{d}\mathrm{Lap}(0, b) = b \iff b = 1/2$ for $b > 0$;
   `expectedCost_quadraticCost_piqLaplaceNoise` proves the exact expected quadratic cost with
   covariance $(2 b^2) I_p$.

6. **One-way sufficiency of rectangular vertex constraints in Equation `(6)`**
   (`arxiv.tex:558–563`, Section 4, "Sample approximation", `arXiv:2006.12338v1`): The $2^p$ vertex
   constraints are equivalent to robust satisfaction over the sample box `Set.Icc lower upper`
   (`forall_mem_Icc_affineRecourse_le_iff_boxVertex`) and give a conservative sufficient condition
   for joint chance-constraint feasibility (`isMeasureJCCFeasible_of_boxVertex_affine`, Theorem 6
   `margellos_sample_chanceConstrainedFeasible_confidence`), rather than a bidirectional equivalence.
   `Papers.arxiv_2006_12338.not_boxVertex_necessary_for_jcc` ([`Reformulations.lean`](Papers/arxiv_2006_12338/Reformulations.lean))
   gives a 1D standard Gaussian counterexample to necessity.

7. **Bonferroni scaling and domain guard in Equation `(7)`**
   (`arxiv.tex:580–586`, Section 4, "Analytic reformulation"; `arxiv.tex:656`, Section 6,
   `arXiv:2006.12338v1`): In Equation `(7)`, uniform $\bar{\eta}_i = \eta$ without the Bonferroni
   budget $\sum_i \bar{\eta}_i \le \eta$ fails joint $(1-\eta)$-feasibility for $m \ge 2$
   (`Papers.arxiv_2006_12338.not_jcc_of_uniform_individual_eta`). Additionally, `arxiv.tex:584`
   writes $0 \le \bar{\eta}_i \le 1/6$ for Gauss's safety factor $(2 / (9 \bar{\eta}_i))^{1/2}$,
   a benign boundary division-by-zero typo for $0 < \bar{\eta}_i$ since $(2 / (9 \cdot 0))^{1/2}$
   is undefined in standard mathematics; our formalization guards this domain via `0 < ηBar i`
   rather than asserting a counterexample relying on Lean's totalized `div_zero`. The sharp
   guarantees under $0 < \bar{\eta}_i$ and $\sum_i \bar{\eta}_i \le \eta$ are proved in
   `individual_cc_of_satisfiesAnalyticSOCP_gauss`, `isMeasureJCCFeasible_of_individual_sum_le`, and
   `isChanceConstrainedFeasible_of_satisfiesAnalyticSOCP_gauss` ([`Reformulations.lean`](Papers/arxiv_2006_12338/Reformulations.lean)).

8. **Section 5 variance trace formulas and Equation `(9)` solution-variance norm**
   (`arxiv.tex:596, 603, 605`, Section 5, `arXiv:2006.12338v1`): Replacing $c_1 c_1^\top$ by
   $\mathrm{diag}(c_1)\mathrm{diag}(c_1)$ omits covariance cross-terms
   (`Papers.arxiv_2006_12338.not_variance_linear_eq_trace_diagonal_sq`), whereas
   `variance_linear_affineRecourse_eq_trace` and `trace_linear_variance_eq_l2VecNorm_sq` confirm
   that Equation `(8)` itself is exact. For rectangular $Z \in \mathbb{R}^{n \times p}$, total
   solution variance is $\mathrm{Tr}[Z \Sigma Z^\top] = \|Z \Sigma^{1/2}\|_F^2$, whereas
   $\|Z \Sigma^{1/2}\mathbf{1}\|_2$ in Equation `(9)` can vanish by cancellation
   (`Papers.arxiv_2006_12338.not_l2VecNorm_mulVec_ones_eq_sqrt_totalSolutionVariance`). The
   Frobenius repair `variableVarianceTradeoffObj` satisfies `variableVarianceTradeoffObj_eq_mean_std`
   and `convexOn_variableVarianceTradeoffObj` ([`Reformulations.lean`](Papers/arxiv_2006_12338/Reformulations.lean)).

9. **Congested DC-OPF counterexample to nodal $\ell_1$-sensitivity in Proposition 1**
   (`arxiv.tex:638–653`, Section 6, Proposition 1, `arXiv:2006.12338v1`): Power balance implies
   $|\sum_{i \in N} p^\star_i - \sum_{i \in N} p^{\star\prime}_i| \le \alpha$
   (`EnergyNetwork.abs_sum_supply_sub_le_of_alphaIndistinguishable` in
   [`EnergyAllocation.lean`](Papers/arxiv_2006_12338/EnergyAllocation.lean)), but under binding line-flow limits
   out-of-merit redispatch can violate $\|p^\star - p^{\star\prime}\|_1 \le \alpha$.
   `Papers.arxiv_2006_12338.congestedTriangle_optimal_l1Sensitivity_counterexample` and
   `Papers.arxiv_2006_12338.not_hasL1Sensitivity_congestedTriangle`
   ([`EnergySensitivity.lean`](Papers/arxiv_2006_12338/EnergySensitivity.lean)) exhibit a connected three-bus network with
   $\alpha = 3/10$ and $\|p^\star - p^{\star\prime}\|_1 = 9/10 > 3/10$. Sharp vector
   $\ell_1$-sensitivity repairs under monotone dispatch and uncongested strictly convex costs are
   proved in `l1VecNorm_sub_le_of_monotone_allocation`,
   `l1VecNorm_optimal_sub_le_of_uncongested_strictConvex`, and
   `l1VecNorm_optimal_sub_le_of_uncongested_quadraticCost`.

## Empirical Simulation Notes

Section 6 of `arXiv:2006.12338v1` (lines 655–823, Tables 1–2, Figure 1,
and `data_plots/*.dat`) reports Julia (`PowerModels.jl`) simulation experiments on IEEE/MATPOWER
test cases; those empirical benchmark tables and plots are numerical experiments rather than
mathematical claims. All mathematical definitions, equations, and Proposition 1 from Section 6 are
formally verified.
