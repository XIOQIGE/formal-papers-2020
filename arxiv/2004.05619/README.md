# Formalization of `arXiv:2004.05619v1`

Lean 4 formalization of Mingwang Zhao, *"Relations among Open-loop Control Ability, Control Strategy Space and Closed-loop Performance for Linear Discrte-time Systems"* (`arXiv:2004.05619v1`, compiled source `paper03v3.tex`).

All declarations reside in `namespace Papers.arxiv_2004_05619` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical control-theory and convex-geometry carriers from `PaperLib` (`Matrix.controlTrajectory`, `Matrix.controllabilityGramian`, `Matrix.IsControllable`, `Matrix.controllabilityRank`, `Convex.zonotope`) and `Mathlib`.

## Scope and Verified Formalization Notes

Every compiled mathematical definition, normalization construction, property, theorem, and explicit matrix calculation in `paper03v3.tex` is formalized. Four literal claims in `arXiv:2004.05619v1` fail under all standing hypotheses (Property 1 for non-generic directions, Property 2 Eq. `eq:a0223` for $N_2 = N_1 + 1$ and singular $A$, Definitions 1–2 equivalence and horizon-$1$ obstruction for single-input systems, and Theorem 1 Conclusion 2 Eqs. `eq:a0237a`–`eq:a0237f` and `eq:a0241` at shared boundary points); for each, we commit both a formal counterexample/disproof and a sharp amended theorem. See `## Formalization Notes` for details.

In addition, the narrow controllability (stabilizing) region $R^c_*(N)$ (`eq:a0218`, `narrowControllabilityRegion`) is defined via negative powers $A^{-k-1}$ (`sys.A⁻¹` in Lean). Wherever $R^c_*(N)$ is interpreted as the set of initial states stabilizable to the origin (`mem_narrowControllabilityRegion_iff_trajectory_eq_zero`, `property3_minStabilizingSteps_eq`, `theorem1_part1_minStabilizingSteps_le`, `repaired_theorem1_part2_stabilizing_of_interior_inclusion`, and `refuted_theorem1_eq_a0241_stabilizing_solutionSpaceDim`), nonsingularity (`IsUnit sys.A.det`) is required; on singular matrices ($\det A = 0$), Lean's totalized `Matrix.inv` evaluates to $0$ and collapses `narrowControllabilityRegion` to $\{0\}$ rather than $\{x_0 : \exists u,\, x_N = 0\}$. Likewise, the $\ell_p$ input constraint sets (`inputAmplitudeLpConstraint`, `horizonAmplitudeLpConstraint`, `totalInputLpConstraint`) explicitly enforce $0 < p$ matching `eq:a0212`–`eq:a0214`.

In Section 6, the numerical simulation values in Table 1 (`tab:t0301`) and Figures 2–3 (`fig:0302`, `fig:0303`) report volumes and shape factors whose definitions reside in external cited works (`[zhaomw202001]`, `[zhaomw202004]`) and are not stated in this paper; the paper's explicit companion-form motor models, rated/expecting normalizations, nonsingularity, controllability, and four-decimal displayed matrices are formally verified in `NumericalExamples.lean`.

## Module Map

| Module | Sections | Content |
| --- | --- | --- |
| `Papers/arxiv_2004_05619.lean` | Umbrella | Public re-export of all four modules |
| `Papers/arxiv_2004_05619/Defs.lean` | §2–§3 | LDT systems, controllability matrix/Gramian, variable/model normalization, $\ell_p$/$\ell_\infty$/$\ell_1$/$\ell_2$ input constraints, controllability regions $R^c_*, R^d_*, R_*$, duality, convexity, symmetry |
| `Papers/arxiv_2004_05619/ZonotopeProperties.lean` | §4 | Canonical zonotope bridge, compactness/polytopality, Property 1 (vertices), Property 2 (dimension, uncontrollable expansion, literal disproof, $N_1 + n \le N_2$ repair), Definitions 1–2 |
| `Papers/arxiv_2004_05619/ClosedLoopPerformance.lean` | §5 | Property 3 (minimum control time), Theorem 1 Part 1 (time-optimal control steps), Theorem 1 Part 2 (solution spaces $U_N(x_0), U^c_N(x_0)$, counterexamples to `eq:a0237` and `eq:a0241`, adjusted formulations) |
| `Papers/arxiv_2004_05619/NumericalExamples.lean` | §4.1, §6 | Figure 1 2D system; Example 1 DC and AC motor models under rated-interval and expecting-interval normalizations and entrywise rounding verification |

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration(s) | Status |
| --- | --- | --- | --- |
| LDT system, $P_N$, $G_N$, Kalman criterion (`eq:a0201`–`eq:a0203`) | `paper03v3.tex:182–196` | `LDTSystem`, `LDTSystem.trajectory`, `LDTSystem.controllabilityMatrixAt`, `LDTSystem.controllabilityGramianAt`, `LDTSystem.isControllable_iff_rank_and_posDef_gramian` | Formalized |
| Variable & model normalization (`eq;a0304`, `eq;a0305`, `eq:a0206`–`eq:a0211`) | `paper03v3.tex:208–253` | `normalizeInputVec`, `LDTSystem.normalizeInputModel`, `normalizeStateVec`, `LDTSystem.normalizeModel`, `LDTSystem.trajectory_normalizeModel`, `LDTSystem.isControllable_normalizeModel` | Formalized |
| Input constraints $U_{a,p}, U_{t,p}, U_{a,\infty}, U_{t,1}, U_{t,2}$ (`eq:a0212`–`eq:a0217`) | `paper03v3.tex:263–276` | `inputAmplitudeLpConstraint`, `horizonAmplitudeLpConstraint`, `totalInputLpConstraint`, `inputAmplitudeLpConstraint_singleInput_eq`, `unitInputConstraint`, `unitFuelConstraint`, `unitEnergyConstraint` | Formalized |
| Controllability regions $R^c_*, R^d_*, R_*$, duality (`eq:a0218`–`eq:a0221`) | `paper03v3.tex:281–301` | `narrowControllabilityRegion`, `reachabilityRegion`, `controllabilityRegion`, `narrowControllabilityRegion_eq_image_inv_controllabilityRegion`, `reachabilityRegion_unitInputConstraint`, `convex_unitControllabilityRegion`, `mem_narrowControllabilityRegion_iff_trajectory_eq_zero` | Formalized |
| Zonotope structure & compactness | `paper03v3.tex:300, 307` | `unitControllabilityRegion_eq_translate_zonotope`, `isPolytope_unitControllabilityRegion`, `isCompact_unitControllabilityRegion`, `isCompact_narrowControllabilityRegion_unit` | Formalized |
| Property 1 (`pr:p0301`, `eq:a0222`) | `paper03v3.tex:313–319` | `zonotopeSignVertex`, `IsGenericDirection`, `extremePoints_unitControllabilityRegion_eq`, `not_mem_extremePoints_nonGeneric_counterexample` | Repaired (see `## Formalization Notes`) |
| Property 2 (`pr:p0302`, `eq:a0223`–`eq:a0224`) | `paper03v3.tex:323–335` | `finrank_direction_affineSpan_unitControllabilityRegion`, `uncontrollable_monotonic_expansion`, `singleInput_frontier_inter_succ_nonempty`, `not_controllable_disjoint_frontier_literal`, `exists_controllable_singular_eq_region`, `controllable_strict_expansion_of_card_add_le` | Repaired (see `## Formalization Notes`) |
| Figure 1 2D example (`fig:aa03`) | `paper03v3.tex:337–356` | `fig1System`, `det_fig1System`, `isUnit_det_fig1System`, `isControllable_fig1System` | Formalized |
| Definitions 1 & 2 (`de:d0301`, `de:d0302`, `eq:a0225`–`eq:a0226`) | `paper03v3.tex:366–385` | `StrongerControlAbilityAt`, `StrongerControlAbilityDef1`, `StrongerControlAbility`, `NotWeakerControlAbility`, `StrongerControlAbilityFrom`, `StrongerControlAbility.to_def1`, `StrongerControlAbility.trans`, `not_strongerControlAbility_singleInput`, `exists_def1_and_not_strongerControlAbility`, `exists_strongerControlAbilityFrom_fin_two` | Repaired (see `## Formalization Notes`) |
| Property 3 (`pr:p0303`, `eq:a0227`) | `paper03v3.tex:393–400` | `minControlSteps`, `property3_minControlSteps_eq`, `property3_minReachabilitySteps_eq`, `property3_minStabilizingSteps_eq`, `property3_stabilizing_hypotheses_nonvacuous` | Formalized (stabilizing case requires `IsUnit sys.A.det`) |
| Theorem 1, Conclusion 1 (`th:t0301`, `eq:a0228`–`eq:a0231`) | `paper03v3.tex:405–436` | `theorem1_part1_layer_decomposition`, `theorem1_part1_minControlSteps_le`, `theorem1_part1_minReachabilitySteps_le`, `theorem1_part1_minStabilizingSteps_le`, `theorem1_stabilizing_hypotheses_nonvacuous` | Formalized (stabilizing case requires `IsUnit sys.A.det`) |
| Theorem 1, Conclusion 2 (`th:t0301`, `eq:a0232a`–`eq:a0241`) | `paper03v3.tex:416–418, 438–488` | `reachabilitySolutionSpace`, `stabilizingSolutionSpace`, `solutionSpaceDim`, `solutionSpaceDim_reachability_le_finrank_ker`, `refuted_theorem1_eq_a0237_dim_formula`, `refuted_theorem1_eq_a0241_boundary_solutionSpaceDim`, `refuted_theorem1_eq_a0241_stabilizing_solutionSpaceDim`, `theorem1_hypotheses_nonvacuous`, `repaired_theorem1_part2_of_interior_inclusion`, `repaired_theorem1_part2_stabilizing_of_interior_inclusion`, `repaired_theorem1_part2_postOptimalSlack_le` | Repaired (see `## Formalization Notes`) |
| Example 1: DC & AC motors (rated & expecting intervals) | `paper03v3.tex:502–635` | `companion3System`, `isControllable_companion3`, `dcMotorSystem`, `acMotorSystem`, `dcMotorRated`, `acMotorRated`, `dcMotorRated_approx_displayed`, `acMotorRated_approx_displayed`, `dcMotorExpected`, `acMotorExpected`, `dcMotorExpected_approx_displayed`, `acMotorExpected_approx_displayed` | Formalized |

## Formalization Notes

This document records compiled mathematical claims in Mingwang Zhao, *"Relations among Open-loop Control Ability, Control Strategy Space and Closed-loop Performance for Linear Discrte-time Systems"* (`arXiv:2004.05619v1`, source file `paper03v3.tex`) that fail as literally stated under all standing assumptions, together with formal counterexamples and sharp amended statements proved under standard Lean axioms in `Papers.arxiv_2004_05619`.

### 1. Property 1 (`pr:p0301`, Eq. `eq:a0222`, `paper03v3.tex:313–319`)

- **Compiled claim**: The vertex set of the unit-input controllability zonotope $R(N)$ is given by
  $$\mathrm{Ver}(R(N)) = \left\{ \sum_{i=0}^{N-1} \mathrm{sgn}(d^T A^i B) A^i B : d \in \mathbb{R}^n \right\}.$$
- **Note**: For non-generic directions $d \in \mathbb{R}^n$ orthogonal to one or more nonzero generators $A^i B e_j$, the sign expression can land in the relative interior of a face rather than at an extreme point (vertex), regardless of what tie-breaking convention is chosen for $\mathrm{sgn}(0)$.
- **Formal counterexample**: `Papers.arxiv_2004_05619.not_mem_extremePoints_nonGeneric_counterexample` constructs a controllable, nonsingular 2D single-input system $A = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, $B = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$ at horizon $N = 3 \ge 2$ and nonzero direction $d = (0, 1)^T$, showing that for every choice of $s_0 \in \mathbb{R}$ assigned to $\mathrm{sgn}(0)$, the resulting vector is $(0, 1)^T$, which is the midpoint of $(-2, 1)^T$ and $(2, 1)^T$ in $R(3)$ and therefore not an extreme point.
- **Formalization**: Restricting $d$ to generic directions (`IsGenericDirection sys N d`, meaning $d^T A^k B e_j \neq 0$ for every nonzero generator $A^k B e_j$ with $k < N$) yields the exact characterization of `Set.extremePoints ℝ (unitControllabilityRegion sys N)` in `Papers.arxiv_2004_05619.extremePoints_unitControllabilityRegion_eq`.

### 2. Property 2 (`pr:p0302`, Eq. `eq:a0223`, `paper03v3.tex:323–328`)

- **Compiled claim**: For a controllable LDT system and $N \ge n$, every pair $N_1 < N_2$ satisfies $R(N_1) \subset R(N_2)$ and $\partial R(N_1) \cap \partial R(N_2) = \emptyset$.
- **Note**:
  1. For any single-input system in dimension $n \ge 2$ and any horizon $N$, the new generator $A^N B$ has a nontrivial orthogonal complement, so there exists a nonzero direction $d \perp A^N B$ whose maximizing point on $R(N)$ also maximizes $d^T x$ on $R(N + 1)$ and therefore lies in $\partial R(N) \cap \partial R(N + 1)$ (`Papers.arxiv_2004_05619.singleInput_frontier_inter_succ_nonempty`). Thus $\partial R(N_1) \cap \partial R(N_2) = \emptyset$ fails for $N_2 = N_1 + 1$ even when $(A, B)$ is controllable and $A$ is nonsingular.
  2. When $A$ is singular (e.g., nilpotent), even strict set inclusion $R(N_1) \subset R(N_2)$ fails (`Papers.arxiv_2004_05619.exists_controllable_singular_eq_region`).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2004_05619.not_controllable_disjoint_frontier_literal` disproves literal Eq. (`eq:a0223`) under all standing hypotheses (controllable, nonsingular $A$, $n \le N_1 < N_2$) using $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $B = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, $N_1 = 2$, $N_2 = 3$.
- **Formalization**: Assuming controllability, nonsingularity of $A$, and horizon gap $N_1 + n \le N_2$, we prove $R(N_1) \subseteq \mathrm{int}(R(N_2))$ (`Papers.arxiv_2004_05619.unitControllabilityRegion_subset_interior_of_card_add_le`), hence $R(N_1) \subset R(N_2)$ and $\partial R(N_1) \cap \partial R(N_2) = \emptyset$ (`Papers.arxiv_2004_05619.controllable_strict_expansion_of_card_add_le`).

### 3. Definitions 1 and 2 (`de:d0301`, `de:d0302`, Eq. `eq:a0225`, `paper03v3.tex:366–385`)

- **Compiled claims**:
  1. Definition 2 (`eq:a0225`) requires $R^{(1)}(N) \supset R^{(2)}(N)$ and $\partial R^{(1)}(N) \cap \partial R^{(2)}(N) = \emptyset$ for all $N > 0$.
  2. The preceding paragraph (`paper03v3.tex:366`) states that Definitions 1 and 2 are equivalent.
- **Note**:
  1. For any two single-input systems in dimension $n \ge 2$, the 1-step controllability regions $R^{(1)}(1)$ and $R^{(2)}(1)$ are line segments with empty interior, so $0 \in \partial R^{(1)}(1) \cap \partial R^{(2)}(1)$ (`Papers.arxiv_2004_05619.zero_mem_frontier_inter_one_singleInput`), making literal Eq. (`eq:a0225`) impossible for all single-input systems in dimension $n \ge 2$ (`Papers.arxiv_2004_05619.not_strongerControlAbility_singleInput`).
  2. Literal Definition 1 only quantifies over points in $\partial R^{(1)}(N) \cap \partial R^{(2)}(N)$; whenever the boundaries are disjoint for all $N > 0$, Definition 1 holds vacuously even in the reverse direction where $\Sigma_2$ is strictly stronger than $\Sigma_1$ under Definition 2 (`Papers.arxiv_2004_05619.exists_def1_and_not_strongerControlAbility`, on controllable nonsingular 1D systems $\Sigma_1 = (1, 1)$ and $\Sigma_2 = (1, 2)$).
- **Formalization**: Requiring Eq. (`eq:a0225`) for full-dimensional horizons $N \ge n$ (`Papers.arxiv_2004_05619.StrongerControlAbilityFrom (Fintype.card n)`) is transitive (`Papers.arxiv_2004_05619.StrongerControlAbilityFrom.trans`) and non-vacuous on controllable 2D single-input systems (`Papers.arxiv_2004_05619.exists_strongerControlAbilityFrom_fin_two`).

### 4. Theorem 1, Conclusion 2 and Proof Dimension Formulas (`th:t0301`, Eqs. `eq:a0237a`–`eq:a0237f` and `eq:a0241`, `paper03v3.tex:416–418, 456–485`)

- **Compiled claims**:
  1. In the proof of Theorem 1 Conclusion 2 (single-input $r = 1$), the dimension of the control strategy solution space $U^{(i)}_N(x_0)$ is claimed to equal $N - k$ or $N - k + 1$ in Eqs. (`eq:a0237a`–`eq:a0237f`).
  2. Under the weak region inclusion $R^{(1)}(i) \subseteq R^{(2)}(i)$ for all $i \le N$ (`eq:a0228`), Eq. (`eq:a0241`) claims $\dim U^{(1)}_N(x_0) \le \dim U^{(2)}_N(x_0)$ for every $x_0 \in R^{(1)}(N) \cap R^{(2)}(N)$.
- **Note**:
  1. The solution space $U^{(i)}_N(x_0)$ is a slice of the unit hypercube $[-1, 1]^{N \times r}$ by a fiber of the horizon controllability linear map $P_N : \mathbb{R}^{N \times r} \to \mathbb{R}^n$, so its affine dimension is bounded above by $\dim \ker P_N = N r - n$ (for controllable systems with $N \ge n$), rather than $N - k$ or $N - k + 1$. At $n = 2, r = 1, N = 2, k = 1$, $P_2$ is injective and $\dim U_2(x_0) = 0 \notin \{N - k, N - k + 1\}$ (`Papers.arxiv_2004_05619.refuted_theorem1_eq_a0237_dim_formula`).
  2. Under weak inclusion `eq:a0228`, a shared boundary point $x_0 \in \partial R^{(1)}(N) \cap \partial R^{(2)}(N)$ can lie in the relative interior of a face of $R^{(1)}(N)$ (giving $\dim U^{(1)}_N(x_0) \ge 1$) while being uniquely generated in $R^{(2)}(N)$ (giving $\dim U^{(2)}_N(x_0) = 0$).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2004_05619.refuted_theorem1_eq_a0241_boundary_solutionSpaceDim` (reachability problem) and `Papers.arxiv_2004_05619.refuted_theorem1_eq_a0241_stabilizing_solutionSpaceDim` (stabilizing problem `eq:a0236`, via the duality involution $\Sigma \mapsto (A^{-1}, A^{-1} B)$) construct controllable, nonsingular 2D single-input systems $\Sigma_1$ and $\Sigma_2$ at horizon $N = 4 \ge 2$ satisfying $R^{(1)}(i) \subseteq R^{(2)}(i)$ for all $i \le 4$ and state $x_0 = (0, 2)^T \in R^{(1)}(4) \cap R^{(2)}(4)$ with $\dim U^{(1)}_4(x_0) \ge 1 > 0 = \dim U^{(2)}_4(x_0)$.
  - Joint non-vacuity of all standing and theorem hypotheses at nonzero initial states is proved in `Papers.arxiv_2004_05619.theorem1_hypotheses_nonvacuous` ($x_0 = (0, 2)^T \neq 0$), `Papers.arxiv_2004_05619.theorem1_stabilizing_hypotheses_nonvacuous`, and `Papers.arxiv_2004_05619.property3_stabilizing_hypotheses_nonvacuous`.
- **Adjusted formulations**:
  1. Under strict boundary-disjoint inclusion $R^{(1)}(N) \subseteq R^{(2)}(N)$ and $\partial R^{(1)}(N) \cap \partial R^{(2)}(N) = \emptyset$ (matching `eq:a0228b` and Definition 2), every $x_0 \in R^{(1)}(N)$ lies in $\mathrm{int}(R^{(2)}(N))$ and admits a strictly box-interior control for $\Sigma_2$, yielding both $\dim U^{(1)}_N(x_0) \le \dim U^{(2)}_N(x_0)$ and $\dim U^{(2)}_N(x_0) = N r - n$ for the reachability problem (`Papers.arxiv_2004_05619.repaired_theorem1_part2_of_interior_inclusion`) and the stabilizing problem (`Papers.arxiv_2004_05619.repaired_theorem1_part2_stabilizing_of_interior_inclusion`).
  2. Under weak inclusion `eq:a0228`, the post-optimal horizon slack $N - T^*_i(x_0)$ satisfies $N - T^*_1(x_0) \le N - T^*_2(x_0)$ (`Papers.arxiv_2004_05619.repaired_theorem1_part2_postOptimalSlack_le`).

## Source & Attribution

- **Title**: *Relations among Open-loop Control Ability, Control Strategy Space and Closed-loop Performance for Linear Discrte-time Systems*
- **Author(s)**: Mingwang Zhao
- **Copyright**: Copyright © 2020 Mingwang Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.05619 (`arXiv:2004.05619v1`); arXiv eess.SY (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
