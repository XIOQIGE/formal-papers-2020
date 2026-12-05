# Shareability Network Based Decomposition Approach for Solving Large-scale Single School Routing Problems

Lean 4 formalization of the mathematical models, theorems, algorithms, and structural properties
from Xiaotong Guo and Samitha Samaranayake (`arXiv:2009.13468v2`).

## Source & Attribution

- **Title**: *Shareability Network Based Decomposition Approach for Solving Large-scale Single School Routing Problems*
- **Author(s)**: Xiaotong Guo, Samitha Samaranayake
- **Copyright**: Copyright © 2020 Xiaotong Guo, Samitha Samaranayake (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.13468 (`arXiv:2009.13468v2`); DOI: https://doi.org/10.1016/j.trc.2022.103691 (*Transportation Research Part C: Emerging Technologies*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers.arxiv_2009_13468` (together with the reusable weighted set-cover
uncrossing library `PaperLib.Optimization.Combinatorial.WeightedSetCover`) are proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and
no `sorry`s. In the `arXiv:2009.13468v2` manuscript, the single-school specialization of the
school bus routing problem is termed the Single School Routing Problem (SSRP); Lean identifiers
retain the concise `Sbrp*` prefix (`SbrpInstance`, `IsSbrpIlpFeasible`, etc.).

- **Formalized mathematical content**:
  - **Section 3 (`main.tex`, eqs. (1)–(13), lines 334–449)**: directed road networks with
    shortest-path distances and travel times, open-route path-TSP cost and monotonicity,
    multi-modal SSRP instance with nonnegative stop pickup delays (`stopDelay`, $t^{\mathrm{delay}}_i$),
    binary ILP formulation (including $t^{\mathrm{delay}}_i$ in eq. (5) and $N \setminus \{v_0, v_d\}$
    outer summations in eqs. (5)–(6)), nonempty-subset subtour-elimination repair, and a
    five-vertex non-vacuity witness with positive stop pickup delay.
  - **Section 4.1 (`main.tex`, Lemma 1 and Algorithm 1, lines 457–549)**: multi-modal trip
    configurations, open-route riding time with stop pickup delays (`busTripTime`), shareability
    graph, bipartite student-trip graph, clique necessity and non-sufficiency counterexample, and
    level-wise bus trip generation (`BusTripGeneration`) with completeness and graph/predicate
    monotonicity.
  - **Section 4.2 (`main.tex`, Definition 1, Claim 1, Claim 2, Corollary 1, eqs. (14)–(20), lines 578–678)**:
    weighted set covering (WSCP) and weighted set partitioning (WSPP) equivalence via downward-closed
    monotone uncrossing, fleet-preserving multi-modal uncrossing, binary ILP (18)–(20) indicator
    bijections and optimal-vector refinement, and a two-way constructive equivalence bridge to the
    Section 3 ILP (general depot-leg upper bound under proportional speed `roadTime = α * roadDist`
    for arbitrary nonnegative `stopDelay`, converse lower bound under door-to-door service
    `stops = ∅` and depot/school boundary arc constraints, and exact equivalence when
    depot-to-pickup distance vanishes, matching Section 5.1's free-start setting at
    `main.tex:854`).
  - **Section 4.3.1 (`main.tex`, stop-selection ILP eqs. (21)–(23) and door-to-door detour bounds, lines 687–757)**:
    equivalence between the bus-stop selection ILP (21)–(23) and `Finset.coveringNum`,
    student-to-stop assignment and aggregated stop occupancy `assignedStudentCount` ($n(m)$),
    positive and negative witnesses, and round-trip door-to-door detour upper bounds.
  - **Section 4.3.2 & Section 5.3 (`main.tex`, Algorithm 2 and $(\beta, \gamma)$ sensitivity, lines 758–828 and 1059–1062)**:
    detour factor and adjusted travel time, ordered $\beta$-nearby edge pruning with
    closest-neighbor optimality and stop-aggregated occupancy bounds, Algorithm 2
    $\gamma$-quasi-clique relaxation, pipeline integration, and monotonicity of generated trip sets
    and restricted WSCP optimal cost in $(\beta, \gamma)$.
  - **Appendix A (`appendix.tex`, Algorithm 3, lines 1–53)**: greedy linear-scan heuristic
    insertion path-TSP feasibility check, exact incremental cost-delta identity, soundness, and a
    strict suboptimality witness.
- **Empirical experiments outside formalization scope**: numerical simulations on the Boston
  Public Schools synthetic dataset, Gurobi/BiRD/metaheuristic benchmark timings and comparison
  tables (Sections 5.1–5.2), and route map visualizations and extended sensitivity plots
  (Appendices B–E, `appendix.tex:54-293`) are empirical software benchmarks rather than
  mathematical theorems.

## Module Structure

All paper declarations reside in `namespace Papers.arxiv_2009_13468` across the 13 Lean modules
under `Papers/arxiv_2009_13468/`.

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `RoadNetwork.lean` | Sec. 3, App. A | `RoadNetwork`, guarded `roadDist`/`roadTime`, `openRouteCost`, `openRouteCost_add_left`, `minOpenRouteCost_mono` |
| `SampleNetwork.lean` | Sec. 3–4 | Asymmetric strongly connected `Fin 5` witness road network with nontrivial shortest paths |
| `ProblemILP.lean` | Sec. 3 | `SbrpInstance` (with `stopDelay`), `SbrpIlpDecision`, ILP (1)–(13), empty-subset counterexample & repair |
| `Shareability.lean` | Sec. 4.1 | `SbrpTrip`, `busTripDelay`, `busTripTime`, `IsBusTripFeasible`, `shareabilityGraph`, `studentTripGraph`, Lemma 1 + counterexample |
| `TripGeneration.lean` | Sec. 4.1 | Algorithm 1 (`busTripGenerationRepaired`, `busTripGenerationWith`), completeness, literal-vs-repaired witnesses |
| `SetCoverReduction.lean` | Sec. 4.2 | Claim 1, Claim 2, Corollary 1 (unconstrained & fleet-capped), binary ILP (18)–(20) bijections, witnesses |
| `PathArcIndicators.lean` | Sec. 3 & 4.2 | Corollary 1 ILP refinement, simple-path arc indicators `pathArcInd`, degree/subtour/cost lemmas |
| `DecompositionForward.lean` | Sec. 3 & 4.2 | Forward lifting of partitions to Section 3 ILP (`exists_sbrpIlpDecision_of_partition_routes`/`_proportional`) |
| `PathExtraction.lean` | Sec. 3 & 4.2 | Subtour-elimination single-bus simple-path extraction (`extract_bus_simple_path`) |
| `DecompositionBridge.lean` | Sec. 3 & 4.2 | Converse extraction (`exists_fleetCappedPartition_le_sbrpIlpObj`), exact free-depot equivalence, `Fin 5` & Note 5 witnesses |
| `NodeCompression.lean` | Sec. 4.3.1 | Stop-selection ILP (21)–(23), `Finset.coveringNum` bridge, stop occupancy `n(m)`, door-to-door detour bounds |
| `EdgeCompression.lean` | Sec. 4.3.2, 5.3 | `detourFactor`, `adjustedTravelTime`, `β`-nearby pruning, stop-weighted `β`-bound, Algorithm 2, `(β, γ)` monotonicity |
| `HeuristicInsertion.lean` | Appendix A | Algorithm 3 `insertAt`, `insertionDelta`, `heuristicFeasibilityCheck_sound`, strict suboptimality witness |

Shared combinatorial set-cover/partitioning uncrossing theory is formalized separately in
`PaperLib.Optimization.Combinatorial.WeightedSetCover`.

## Formalization Notes

Five minor repairable modeling and statement clarifications in `main.tex` (`arXiv:2009.13468v2`)—each
accompanied by a compiling witness and proved sharp treatment in `Papers.arxiv_2009_13468`—are
recorded below:

1. **Empty-Subset Quantification in Subtour Elimination (`main.tex:423`, eq. (4), `arXiv:2009.13468v2`)**
   - **Compiled statement**: Constraint (4) quantifies $\sum_{i, j \in Q} x_{ijk} \le |Q| - 1$ over
     all $Q \subseteq N$ without excluding $Q = \emptyset$. Instantiating $Q = \emptyset$ yields
     $0 \le -1$, rendering every instance with a nonempty bus fleet literally infeasible.
   - **Witnesses & repair**: `Papers.arxiv_2009_13468.not_isSbrpIlpFeasibleLiteral` and
     `Papers.arxiv_2009_13468.not_isSbrpIlpFeasibleLiteral_sampleSbrpDecision` (`ProblemILP.lean`)
     refute `IsSbrpIlpFeasibleLiteral`. Restricting constraint (4) to `Q.Nonempty` in
     `IsSbrpIlpFeasible` preserves loop and subtour elimination and restores feasibility
     (`isSbrpIlpFeasible_sampleSbrpDecision`).

2. **Algorithm 1 Capacity Off-by-One and Unguarded Singletons (`main.tex:507-510`, `main.tex:517-519`, `main.tex:542`, `arXiv:2009.13468v2`)**
   - **Compiled statement**: Lines 507–510 unconditionally insert every singleton $\{s\}$ into $T_b^1$
     without checking travel time or capacity, while line 517 forms $\tau' \gets \tau \cup \{s\}$
     before line 519 invokes `FeasibilityCheck`, whose body (line 542) checks
     $t^* \le t^{\max} \land |S(\tau')| + 1 \le C$ (enforcing $|S(\tau')| \le C - 1$).
   - **Witnesses & repair**: `busTripGenerationLiteral_card_lt_cap`,
     `busTripGenerationLiteral_no_multi_of_cap_le_two`, `singleton_mem_busTripGenerationLiteral`,
     `sampleSbrpInstanceCapTwo_separates_repaired_from_literal`, and
     `sampleSbrpInstanceTightTime_separates_literal_from_repaired` (`TripGeneration.lean`).
     `busTripGenerationRepaired` guards singletons and checks `P.card ≤ cap`, matching
     `feasibleBusTrips` (`mem_busTripGenerationRepaired_iff`).

3. **Claim 2 Proof Strictness, Corollary 1 Fleet-Size Cap, and Bridge Scope (`main.tex:634-652`, `main.tex:656-667`, `main.tex:854`, `arXiv:2009.13468v2`)**
   - **Claim 2 (`main.tex:634-652`)**: Under weak cost monotonicity $c(S') \le c(S)$, trimming an
     overlap yields non-increasing cost rather than a strict decrease, so an optimal WSCP cover
     need not be pairwise disjoint (`Optimization.exists_isOptimalSetCover_not_isWeightedSetPartition_of_monotone`
     and `exists_optimal_sbrpCover_not_partition_of_weakMono` on `yJunctionSbrpInstance` in
     `SetCoverReduction.lean`). Uncrossing nonetheless yields exact optimal-value equality
     (`wspp_optVal_eq_wscp_optVal`, `optMultiModalPartitionCost_eq_optMultiModalCoverCost`,
     `sbrpWscpIlp_solves_sbrpWsppIlp`), and strict monotonicity implies automatic disjointness
     (`wscp_optimal_binaryIlp_isPartition_of_strictMono`).
   - **Corollary 1 (`main.tex:656-667`, eqs. (18)–(20))**: Omitting the fleet limit
     $\sum_{\tau_b \in T_b} y_{\tau_b} \le |B|$ from ILP (18)–(20) permits a strictly smaller
     infeasible optimum when $|B| < |S|$ (`exists_corollary1_violates_fleet_cap` on
     `sampleSbrpFleetCapInstance`, `29 < 316`, `SetCoverReduction.lean`). Adding the linear fleet
     cap preserves WSCP–WSPP equivalence via fleet-preserving uncrossing
     (`exists_isMultiModalPartition_le_of_cover`, `optFleetCappedPartitionCost_eq_optFleetCappedCoverCost`,
     `fleetCappedSbrpWscpIlp_solves_fleetCappedSbrpWsppIlp`); when $|S| \le |B|$ the cap is
     redundant (`optFleetCappedCoverCost_eq_optMultiModalCoverCost_of_card_le`).
   - **Section 3↔4.2 bridge scope**: Section 3 eq. (1) includes depot-to-first-stop distances
     whereas Sections 4.1–4.2 omit depot legs (matching Section 5.1's free-start model,
     `main.tex:854`). `DecompositionForward.lean` and `DecompositionBridge.lean` formalize the
     general depot-leg upper bound and establish exact optimal-value equivalence
     (`optFleetCappedCoverCost_eq_sbrpIlp_min_of_freeDepot`) in the door-to-door (`stops = ∅`),
     proportional-speed (`roadTime = α * roadDist`, `α > 0`), zero-depot-distance regime for
     arbitrary nonnegative `stopDelay`.

4. **Complementary Parameter Convention in Algorithm 2 (`main.tex:794` vs. `main.tex:804-815`, `arXiv:2009.13468v2`)**
   - **Compiled statement**: Prose at `main.tex:794` requires connection with at least a $\gamma$
     proportion of nodes in $\tau$ (`isQuasiCliqueStepProse`), whereas Algorithm 2 counts missing
     edges $x = |\{s' \in S(\tau) : e(s, s') \notin E\}|$ and accepts iff $x \le \gamma \cdot |\tau|$
     (`quasiCliqueProcess`), which corresponds to at least a $1 - \gamma$ proportion
     (`quasiCliqueProcess_eq_isQuasiCliqueStepProse_one_sub`) and matches Section 5.3 monotonicity
     (`main.tex:1061-1062`).
   - **Witness & repair**: `exists_quasiCliqueProcess_ne_isQuasiCliqueStepProse`
     (`EdgeCompression.lean`) separates the two on the three-vertex path `1—0—2` at $\gamma = 0$
     and $\gamma = 1 / 4$. Formalizing Algorithm 2 literally (`quasiCliqueProcess`) recovers exact
     clique checking at $\gamma = 0$ (`quasiCliqueProcess_zero_iff`) and yields monotone growth in
     $\gamma$ (`quasiCliqueBusTrips_mono_gamma`, `optRestrictedCoverCost_quasiClique_anti_gamma`).

5. **Depot and School Boundary Arc Constraints in Section 3 ILP (`main.tex:421-432`, eqs. (2)–(13), `arXiv:2009.13468v2`)**
   - **Compiled statement**: Constraints (2)–(13) enforce flow conservation at intermediate nodes
     $i \in N \setminus \{v_0, v_d\}$ and match depot departures with school arrivals (eq. (3)),
     without explicitly adding boundary arc prohibitions $x_{i, v_0, k} = 0$, $x_{v_d, j, k} = 0$,
     and $x_{v_0, v_d, k} = 0$. Without these boundary conditions, a reverse path running from the
     school through student residences to the depot ($v_d \to \cdots \to v_0$) satisfies every
     constraint in eqs. (2)–(13) with $K = 0$ active buses (evading the fixed bus cost
     $\alpha_{C_1}^b$).
   - **Witness & formalization treatment**: `sampleReverseDecision` and
     `exists_reversePath_sbrpIlpFeasible_lt_optFleetCappedCoverCost` (`DecompositionBridge.lean`)
     construct such a reverse path `4 → 1 → 2 → 0` on `sampleDoorToDoorInstance` satisfying
     `IsSbrpIlpFeasible` with `kBuses = 0` and objective `38 < 112 = optFleetCappedCoverCost`.
     Accordingly, `IsSbrpIlpFeasible` keeps eqs. (2)–(13) verbatim (modulo Note 1), while
     `extract_bus_simple_path` (`PathExtraction.lean`) and the converse/equivalence bridge
     theorems (`DecompositionBridge.lean`) explicitly assume the three boundary arc conditions
     (`hno_in0`, `hno_outd`, `hno_dir`), which are satisfied constructively by the forward lifting
     theorems in `DecompositionForward.lean`.
