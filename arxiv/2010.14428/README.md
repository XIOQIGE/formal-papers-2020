# Optimal Model-Based Trajectory Planning with Static Polygonal Constraints (`arXiv:2010.14428v1`)

Lean 4 formalization of *Optimal model-based trajectory planning with static polygonal constraints* by Andreas B. Martinsen, Anastasios M. Lekkas, and Sébastien Gros (`arXiv:2010.14428v1`; published in *IEEE Transactions on Control Systems Technology*, 2021, DOI `10.1109/TCST.2021.3094617`), proved unconditionally under standard Lean axioms.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Andreas B. Martinsen, Anastasios M. Lekkas, and Sébastien Gros, *Optimal model-based trajectory planning with static polygonal constraints* (`arXiv:2010.14428v1`), together with their formal counterexamples and adjusted formulations.

---

### 1. Free-Endpoint Terminal State in the Heuristic Lower Bound (Lemma 3, Theorem 1, Theorem 2 at `content/method.tex:187-283`)

#### Source Claim
Equations `(7)` and `(8)` (`content/method.tex:187-193`, `204-210`) define the lower-bound function for an incomplete triangle sequence $[\mathcal{T}_0, \dots, \mathcal{T}_{M-1}]$ by
$$\underline{Q}(\boldsymbol{x}_0, [\mathcal{T}_0, \dots, \mathcal{T}_{M-1}], \boldsymbol{x}_f) = V(\boldsymbol{x}_0, [\mathcal{T}_0, \dots, \mathcal{T}_{M-1}]) + h(\boldsymbol{x}_M, \boldsymbol{x}_f),$$
where $\boldsymbol{x}_M = \boldsymbol{x}(t_M)$ is the terminal state of the free-endpoint optimal trajectory attaining $V(\boldsymbol{x}_0, [\mathcal{T}_0, \dots, \mathcal{T}_{M-1}])$. Lemma 3 asserts $\underline{Q}(\boldsymbol{x}_0, [\mathcal{T}_0, \dots, \mathcal{T}_{M-1}], \boldsymbol{x}_f) \leq Q(\boldsymbol{x}_0, [\mathcal{T}_0, \dots, \mathcal{T}_N], \boldsymbol{x}_f)$ for every extension $[\mathcal{T}_0, \dots, \mathcal{T}_N]$, and Theorems 1 and 2 rely on this inequality to prune incomplete sequences and certify global optimality of Algorithm 1.

#### Why It Fails
In the proof of Lemma 3 (`content/method.tex:215-217`), $Q(\boldsymbol{x}_0, [\mathcal{T}_0, \dots, \mathcal{T}_N], \boldsymbol{x}_f)$ is split as $Q(\boldsymbol{x}_0, [\mathcal{T}_0, \dots, \mathcal{T}_{M-1}], \boldsymbol{x}_M) + Q(\boldsymbol{x}_M, [\mathcal{T}_M, \dots, \mathcal{T}_N], \boldsymbol{x}_f)$ at a single fixed state $\boldsymbol{x}_M$. A trajectory optimal for the fixed terminal state $\boldsymbol{x}_f$ need not pass through the free-endpoint minimizer $\boldsymbol{x}_M^{\mathrm{free}}$ of $V(\boldsymbol{x}_0, [\mathcal{T}_0, \dots, \mathcal{T}_{M-1}])$: choosing a different junction state $\boldsymbol{x}_M^{\mathrm{joint}} \in \mathcal{T}_{M-1} \cap \mathcal{T}_M$ can increase the prefix cost slightly above $V$ while reducing the suffix cost $Q(\boldsymbol{x}_M, [\mathcal{T}_M, \dots, \mathcal{T}_N], \boldsymbol{x}_f)$ by a strictly larger amount.

#### Counterexample (`Papers/arxiv_2010_14428/ErrataCounterexamples.lean`)
Consider the 2D single integrator $\dot{\boldsymbol{x}} = \boldsymbol{u}$, $\|\boldsymbol{u}\|_2 \leq 1$, minimum-time cost $J \equiv 1$ (Assumption 1), and admissible Euclidean heuristic $h(\boldsymbol{x}, \boldsymbol{y}) = \|\boldsymbol{x} - \boldsymbol{y}\|_2$ (Assumption 2), starting at $\boldsymbol{x}_0 = (0, 0)$ with goal $\boldsymbol{x}_f = (2, 10)$ in a 5-triangle planar triangulation:
- $\mathcal{T}_0 = \mathrm{conv}\{(-1, -10), (1, 0), (1, 10)\}$, $\mathcal{T}_1 = \mathrm{conv}\{(1, 0), (2, 0), (1, 10)\}$, $\mathcal{T}_2 = \mathrm{conv}\{(2, 0), (2, 10), (1, 10)\}$;
- $\mathcal{T}_3 = \mathrm{conv}\{(-1, -10), (1, 10), (-1, 20)\}$, $\mathcal{T}_4 = \mathrm{conv}\{(-1, 20), (1, 10), (2, 10)\}$.

Then:
1. Every state in $\mathcal{T}_1$ has $x \geq 1$, so $V(\boldsymbol{x}_0, [\mathcal{T}_0, \mathcal{T}_1]) = 1$ with unique optimal free-endpoint terminal state $\boldsymbol{x}_M^{\mathrm{free}} = (1, 0)$, yielding $\underline{Q}^{\mathrm{paper}}(\boldsymbol{x}_0, [\mathcal{T}_0, \mathcal{T}_1], \boldsymbol{x}_f) = 1 + \sqrt{101} \approx 11.0499$.
2. Along the straight line from $(0, 0)$ to $(2, 10)$ through $[\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_2]$, $Q(\boldsymbol{x}_0, [\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_2], \boldsymbol{x}_f) = \sqrt{104} \approx 10.1980 < 1 + \sqrt{101}$, giving a counterexample to Lemma 3 (`erratum1_refutes_lemma3`).
3. Meanwhile $[\mathcal{T}_0, \mathcal{T}_3, \mathcal{T}_4]$ has exact fixed-endpoint cost $Q(\boldsymbol{x}_0, [\mathcal{T}_0, \mathcal{T}_3, \mathcal{T}_4], \boldsymbol{x}_f) = 1 + \sqrt{101}$, so Algorithm 1 expands $[\mathcal{T}_0, \mathcal{T}_3]$ first, records $\mathcal{S}^* = [\mathcal{T}_0, \mathcal{T}_3, \mathcal{T}_4]$, and terminates immediately upon popping $[\mathcal{T}_0, \mathcal{T}_1]$ without discovering the strictly better path $[\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_2]$, giving a counterexample to Theorems 1 and 2 (`erratum1_refutes_theorem1`, `erratum1_refutes_alg1`).

#### Repair (`Papers/arxiv_2010_14428/ValueFunction.lean`, `GraphSearch.lean`)
- Evaluate $\underline{Q}$ at the trajectory's actual junction state $\boldsymbol{x}(t_M)$ (`ControlProblem.fixedValue_ge_junction_lowerBound`), take the joint interface infimum $\inf_{\boldsymbol{x}_M} (Q(\boldsymbol{x}_0, \mathcal{S}', \boldsymbol{x}_M) + h(\boldsymbol{x}_M, \boldsymbol{x}_f))$ (`ControlProblem.fixedValue_ge_jointInfLowerBound`), take $V(\boldsymbol{x}_0, \mathcal{S}') + \inf_{\boldsymbol{x}_M \in \mathcal{T}_{M-1}} h(\boldsymbol{x}_M, \boldsymbol{x}_f)$ (`ControlProblem.fixedValue_ge_infHeuristicLowerBound`), or use $h \equiv 0$ (`ControlProblem.fixedValue_ge_freeValue_of_zero_heuristic`).

---

### 2. Literal Frontier Prefix Invariant (Lemma 4 and Algorithm 1 at `content/method.tex:261-310`)

#### Source Claim
Lemma 4 states that in Algorithm 1, the frontier list `open_list` will always contain a sub-sequence (prefix) $\mathcal{S}'$ of any possible complete path $\mathcal{S}$.

#### Why It Fails
1. Algorithm 1 initializes `open_list = {[T₀]}` without checking whether $\boldsymbol{x}_f \in \mathcal{T}_0$, and in its inner loop (`content/method.tex:300-306`) it never pushes any complete sequence $\mathcal{S}_n$ ($\boldsymbol{x}_f \in \mathcal{T}_n$) onto `open_list` (instead updating $\mathcal{S}^*$ directly).
2. Consequently, once $[\mathcal{T}_0]$ is popped, neither a length-1 complete sequence $[\mathcal{T}_0]$ (when $\boldsymbol{x}_f \in \mathcal{T}_0$) nor any complete sequence $\mathcal{S}_n$ already evaluated into $\mathcal{S}^*$ (nor any complete walk passing through an intermediate goal triangle) retains a prefix in `open_list`.

#### Counterexample (`Papers/arxiv_2010_14428/ErrataCounterexamples.lean`)
- On a 2-triangle chain $0 \sim 1$ with $\boldsymbol{x}_f \in \mathcal{T}_0 \setminus \mathcal{T}_1$, one iteration of `alg1Step` replaces `open_list = [[0]]` with `[[0, 1]]`, leaving no prefix of the complete sequence `[0]` in `open_list` and keeping `S* = none` (`erratum2_length1_goal_not_in_openList`).
- On a 3-triangle chain $0 \sim 1 \sim 2$ with $\boldsymbol{x}_f \in \mathcal{T}_1 \setminus (\mathcal{T}_0 \cup \mathcal{T}_2)$, one iteration of `alg1Step` sets `S* = some [0, 1]` and `open_list = []`, leaving no prefix of `[0, 1]` or `[0, 1, 2]` in `open_list` (`erratum2_expanded_goal_not_in_openList`).

#### Repair (`Papers/arxiv_2010_14428/GraphSearch.lean`)
- Check $\boldsymbol{x}_f \in \mathcal{T}_0$ at initialization (`PlannerState.initWithGoalCheck`) and state the invariant (`AlgInvariant`, `algInvariant_step`) disjunctively over minimal goal walks $\mathcal{W}$ (walks reaching a goal triangle for the first time at their endpoint): at every step, either some prefix of $\mathcal{W}$ lies in `open_list`, or the incumbent cost satisfies $\mathrm{bestCost} \leq Q(\boldsymbol{x}_0, \mathcal{W}, \boldsymbol{x}_f)$.

---

### 3. Reversed Diagonal Inequality in Local Triangle Coordinates (Equation `(14)` at `content/method.tex:372-377`)

#### Source Claim
With $\boldsymbol{C}_i = [\boldsymbol{v}_{i,2} - \boldsymbol{v}_{i,1}, \, \boldsymbol{v}_{i,3} - \boldsymbol{v}_{i,2}]$, $\boldsymbol{d}_i = \boldsymbol{v}_{i,1}$, and $\boldsymbol{p} = \boldsymbol{C}_i \boldsymbol{p}' + \boldsymbol{d}_i$ (Eqs. `(12)–(13)`), Equation `(14)` states that $\boldsymbol{p} \in \mathcal{T}_i$ is given by
$$0 \leq \boldsymbol{p}' \leq 1, \qquad p'_1 - p'_2 \leq 0.$$

#### Why It Fails
Expanding $\boldsymbol{p} = \boldsymbol{v}_{i,1} + p'_1(\boldsymbol{v}_{i,2} - \boldsymbol{v}_{i,1}) + p'_2(\boldsymbol{v}_{i,3} - \boldsymbol{v}_{i,2}) = (1 - p'_1)\boldsymbol{v}_{i,1} + (p'_1 - p'_2)\boldsymbol{v}_{i,2} + p'_2\boldsymbol{v}_{i,3}$ shows that the barycentric coordinates of $\boldsymbol{p}$ are $(1 - p'_1, \, p'_1 - p'_2, \, p'_2)$. Non-negativity of all three barycentric weights is equivalent to $0 \leq p'_2 \leq p'_1 \leq 1$, i.e., $p'_2 - p'_1 \leq 0$, opposite in sign to $p'_1 - p'_2 \leq 0$.

#### Counterexample (`Papers/arxiv_2010_14428/ErrataCounterexamples.lean`)
For every non-degenerate planar triangle $\mathcal{T}_i$ (including Figure 3 with $\boldsymbol{v}_{i,1} = (1, 1)$, $\boldsymbol{v}_{i,2} = (5, 1)$, $\boldsymbol{v}_{i,3} = (3, 4)$):
- $\boldsymbol{p}' = (0, 1)^\top$ satisfies $0 \leq \boldsymbol{p}' \leq 1$ and $p'_1 - p'_2 = -1 \leq 0$, yet $\boldsymbol{C}_i \boldsymbol{p}' + \boldsymbol{d}_i = \boldsymbol{v}_{i,1} + \boldsymbol{v}_{i,3} - \boldsymbol{v}_{i,2} = (-1, 4)^\top \notin \mathcal{T}_i$ (`erratum3_paper_ineq_admits_exterior_point`, `erratum3_fig3_exterior_witness`).
- Vertex $\boldsymbol{v}_{i,2} = (5, 1)^\top \in \mathcal{T}_i$ has unique local coordinates $\boldsymbol{p}' = (1, 0)^\top$, which violates $p'_1 - p'_2 \leq 0$ (`erratum3_paper_ineq_excludes_vertex2`, `erratum3_fig3_excludes_vertex2`).

#### Repair (`Papers/arxiv_2010_14428/TriangleGeometry.lean`)
- Replace $p'_1 - p'_2 \leq 0$ by $0 \leq p'_2 \leq p'_1 \leq 1$ (equivalently $p'_2 - p'_1 \leq 0$ together with $0 \leq \boldsymbol{p}' \leq 1$), proved necessary and sufficient for $\boldsymbol{C}_i \boldsymbol{p}' + \boldsymbol{d}_i \in \mathcal{T}_i$ in `localToGlobal_mem_closedInterior_iff` and `localToGlobal_mem_closedInterior_iff_box`.

## Source & Attribution

- **Title**: *Optimal model-based trajectory planning with static polygonal constraints*
- **Author(s)**: Andreas B. Martinsen, Anastasios M. Lekkas, Sébastien Gros
- **Copyright**: Copyright © 2020 Andreas B. Martinsen, Anastasios M. Lekkas, Sébastien Gros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.14428 (`arXiv:2010.14428v1`); DOI: https://doi.org/10.1109/TCST.2021.3094617; *IEEE Transactions on Control Systems Technology*, 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2010_14428`:

- [`Papers/arxiv_2010_14428/ValueFunction.lean`](Papers/arxiv_2010_14428/ValueFunction.lean) — Continuous-time dynamical trajectory optimization over triangulated planar workspaces (`ControlProblem`, `FeasibleTraj`, `trajCost`), free-endpoint and fixed-endpoint value functions `freeValue` ($V$, Eq. `(3)`) and `fixedValue` ($Q$, Eq. `(4)`), fixed-vs-free endpoint comparison (Lemma 1, Eqs. `(5)–(6)`), non-negative running cost monotonicity (Assumption 1, Lemma 2), triangle sequence completeness (Definition 1), trajectory restriction and splicing, repaired lower bounds under admissible heuristics (Assumption 2, Eq. `(7)`, Lemma 3 Eq. `(8)`), and exact/approximate path pruning (Assumptions 3–4).
- [`Papers/arxiv_2010_14428/GraphSearch.lean`](Papers/arxiv_2010_14428/GraphSearch.lean) — Best-first graph search (Algorithm 1, `alg1Step`, `alg1Run`), repaired termination optimality (Theorem 1, Eq. `(9)`), repaired frontier prefix-or-incumbent invariant (Lemma 4), finite termination under duplicate-free triangle sequences (Assumption 3), and global optimality instantiated on `ControlProblem` (Theorem 2).
- [`Papers/arxiv_2010_14428/TriangleGeometry.lean`](Papers/arxiv_2010_14428/TriangleGeometry.lean) — Half-space inequality characterizations of planar triangles (Eqs. `(10)–(11)`) for counter-clockwise and clockwise vertex orientations, invertibility and repaired simplex inequalities for local triangle-centered coordinates (Eqs. `(12)–(14)`), and the concrete Figure 3 verification witness.
- [`Papers/arxiv_2010_14428/VehicleModels.lean`](Papers/arxiv_2010_14428/VehicleModels.lean) — Simple kinematic car model, unit-speed arc-length cost, and Euclidean heuristic admissibility (Section 3.1, Eqs. `(15)–(16)`); 3-DOF autonomous surface vessel kinematics and dynamics (`milliAmpere` inertia, skew-symmetric Coriolis matrix, nonlinear damping, and azimuth thruster, Eqs. `(17)–(22)`, Figure 6), unit-circle heading invariance, minimum-time / minimum-distance / minimum-energy objectives, smooth surrogates, and admissible heuristics (Section 3.2, Eqs. `(23)–(36)`); and planar trajectory curvature (Eq. `(37)`) connected to Mathlib's `Orientation.areaForm` and `Orientation.rotation`.
- [`Papers/arxiv_2010_14428/ErrataCounterexamples.lean`](Papers/arxiv_2010_14428/ErrataCounterexamples.lean) — Counterexamples on genuine planar triangles and dynamical control problems for the three source discrepancies documented in `## Formalization Notes`, together with a joint end-to-end non-vacuity witness for the repaired planner.

## Scope & Verification

Every mathematical definition, assumption, lemma, theorem, and algorithm in `arXiv:2010.14428v1` is formalized and proved with zero `sorry`s under standard Lean axioms (verifiable via `#print axioms` or `lake exe axioms`) without custom axioms. Where three claims in Section 2 of the preprint require sharper hypotheses or corrected inequalities (specifically Lemma 3 / Theorems 1–2, Lemma 4 / Algorithm 1, and Eq. `(14)`), both the sharp amended theorems and compiling counterexamples to the unamended statements are included; see `## Formalization Notes` for details. Numerical simulation plots and multi-worker CPU timing benchmarks in Section 3 (Tables 1–2, Figures 4–5, 7–12) are empirical experiments rather than mathematical theorems and are outside the formal scope.
