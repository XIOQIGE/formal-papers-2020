# Formalization of `arXiv:2012.08152`

## Formalization Notes

All line references below refer to `main.tex` (`arXiv:2012.08152v1`, submitted `2020-12-15`).

### 1. Last-Part Weight Lower Bound Off-by-One (`main.tex` line 293)

- **Source statement**: In Section 3 (`main.tex`, lines 292–294), the objective weights for the final job-part $k = p$ are written as:
  > *"and for part $p$ by $w_{jpt} = w_j t$ for all $j$ and $r_j + p \leq t$, $\infty$ otherwise."*
- **Note**: Four lines earlier (`main.tex`, line 288), the valid window for parts $k \in \{1, \dots, p-1\}$ is given as $r_j + k - 1 \le t \le T - p + k$, whose $k = p$ specialization is $r_j + p - 1 \le t \le T$ (a job released at integer time $r_j$ and processed without interruption for $p$ unit intervals completes at time $r_j + p - 1$). In Table 1 (`main.tex`, line 322), for $n = 2, p = 3, r_1 = 1, w_1 = 1$, cell $(1.3, 3)$ has weight $w_{1,3,3} = 3$ (not $\infty$), confirming the intended lower bound $r_j + p - 1 \le t$.
- **Formalization**: `IsValidPartSlot` and `blpWeight` in [`Papers/arxiv-2012.08152/BLP.lean`](Papers/arxiv_2012_08152/BLP.lean) enforce $r_j + k - 1 \le t \le np - p + k$ for all $k \in \{1, \dots, p\}$, and `table1_line293_counterexample` in [`Papers/arxiv-2012.08152/Examples.lean`](Papers/arxiv_2012_08152/Examples.lean) exhibits the Table 1 entry $w_{1,3,3} = 3$ where $r_1 + p - 1 \le 3$ holds while $r_1 + p \le 3$ fails.

### 2. Latest Execution Window Upper Bound (`main.tex` line 332)

- **Source statement**: In Section 3 (`main.tex`, line 332), the prose states:
  > *"any job $j$'s $k$-th job-part $j.k$ can not be processed before the time interval $r_j + k - 1$ and after the time interval $np - k + 1$."*
- **Note**: For $1$-indexed job-parts $k \in \{1, \dots, p\}$ and horizon $T = np$, the $p - k$ subsequent parts $j.(k+1), \dots, j.p$ require at least $p - k$ distinct later time slots, so part $j.k$ cannot be processed after slot $np - (p - k) = np - p + k$ (not $np - k + 1$, which would allow part $k = 1$ to execute at $t = np$ and part $k = p$ to execute only up to $np - p + 1$). Two lines later (`main.tex`, line 334), the paper's own Table 1 explanation uses the intended bound $np - p + k$: for $n = 2, p = 3, T = 6$ and $k = 2$, it notes that part $2.2$ cannot be processed after slot $5 = 6 - 3 + 2$.
- **Formalization**: `IsValidPartSlot` in [`Papers/arxiv-2012.08152/BLP.lean`](Papers/arxiv_2012_08152/BLP.lean) enforces the exact 1-indexed window $r_j + k - 1 \le t \le np - p + k$, and `errata1_np_sub_k_plus_1_counterexample` in [`Papers/arxiv-2012.08152/Examples.lean`](Papers/arxiv_2012_08152/Examples.lean) witnesses both directions on `table1Instance`.

### 3. Algorithm 2 Trace Sequence Typo (`main.tex` line 411)

- **Source statement**: In Section 4.2 (`main.tex`, line 411), after scheduling job 1 on intervals `1, 2`, job 3 on intervals `3, 4`, job 2 on intervals `5, 6`, and the remaining job 4 on intervals `7, 8`, the prose writes:
  > *"The resulting schedule is $(11334422)$ and its objective function is $4 \cdot 2 + 9 \cdot 8 + 12 \cdot 4 + 9 \cdot 6 = 182$."*
- **Note**: The job order described in the preceding sentences (`1` on `1,2`; `3` on `3,4`; `2` on `5,6`; `4` on `7,8`) and the completion-time terms in the objective calculation ($w_1 C_1 + w_4 C_4 + w_3 C_3 + w_2 C_2 = 4 \cdot 2 + 9 \cdot 8 + 12 \cdot 4 + 9 \cdot 6 = 182$) correspond to the schedule `(11332244)`, not `(11334422)`.
- **Formalization**: `example42_heuristics_comparison` in [`Papers/arxiv-2012.08152/Examples.lean`](Papers/arxiv_2012_08152/Examples.lean) proves that `algorithm2Schedule example42Instance example42LPStar` equals `mkSched8 ![0, 0, 2, 2, 1, 1, 3, 3]` (1-indexed `(11332244)`) with objective `182`.

## Source & Attribution

- **Title**: *An efficient model for the preemptive single machine scheduling of equal-length jobs*
- **Authors**: Artem Fomin, Boris Goldengorin
- **Archive Identifier**: `arXiv:2012.08152v1` (submitted `2020-12-15`; <https://arxiv.org/abs/2012.08152v1>)
- **Copyright & License**: Original paper copyright (c) 2020 the author(s), distributed under the Creative Commons Attribution 4.0 International License (CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided as-is without warranties (see CC BY 4.0 Section 5).
- **Adaptation & Non-Endorsement Notice**: This directory contains an adapted, AI-generated Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries, algorithms, and worked examples of `arXiv:2012.08152`. No endorsement by the original authors is implied.

## Scope

All results in `Papers/arxiv-2012.08152/` and its reusable prerequisites in `PaperLib/Optimization/Scheduling/Preemptive/` are completely proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### Modeling Notes

- **Idle-Time Decomposition & `NoForcedIdle` (`main.tex` lines 124–128, 471)**: Instances requiring unavoidable idle time (such as `forcedIdleExample` with $n = 2, p = 2, r = (1, 10)$, witnessed by `errata2_noForcedIdle_counterexample`) decompose cleanly into independent subproblems on $A$ and $J \setminus A$ (`IdleDecomposition.lean`, `IdleOptimality.lean`). Under the Hall-type prefix capacity condition `NoForcedIdle` (`HasPrefixSlackCapacity`), idle-free schedules on $[1, np]$ exist and match the continuous-time optimum (`ContinuousExactness.lean`).
- **Heuristic BLP-Structure Normalization (`main.tex` lines 347, 354–371)**: When `integralJobs inst x` is nonempty, earliest-slot placement around fixed integral slots in `algorithm1Schedule` / `algorithm2Schedule` can leave non-`p`-multiple gaps between consecutive slots of a fractional job (witnessed by `ceInst_alg_normalization_example` in `Examples.lean`). Applying Corollary 2.2 normalization (`normalizeStructuredSchedule`) restores `IsStructuredEqualLengthSchedule` without increasing TWCT, whereas `wsrptSchedule` preserves Corollary 2.2 gap divisibility unconditionally under `NoForcedIdle` (`wsrpt_structured`).
- **Maintenance & Unavailability Column Omission (`main.tex` lines 507–508)**: Omitting unavailable wall-clock slots maps each available wall-clock slot $t_{\mathrm{avail}}(u)$ to a compressed index $u \in \{1, \dots, T\}$ (`compressedInstance`, `compressedRelease`), evaluates completion-time costs at wall-clock time (`wallClockTWCT`), and gives an exact correspondence with `IsWallClockAvailableSchedule` (`ModelFlexibility.lean`, instantiated on `maint_compressed_example`).

## Module Map

### Paper Modules (`namespace Papers.arxiv_2012_08152`)

- [`Papers/arxiv-2012.08152.lean`](Papers/arxiv_2012_08152/): top-level public export of all paper modules.
- [`Papers/arxiv-2012.08152/BLP.lean`](Papers/arxiv_2012_08152/BLP.lean):
  - **Equal-length instances & completion times**: `EqualLengthInstance`, `noIdleCompletionSlot`, `noIdleTWCT`, and `completionTime_ofNoIdleMap`.
  - **Valid windows & Big-$M$ equivalence (Section 3)**: `IsValidPartSlot`, `blpWeight`, `bigMWeight`, and `bigM_equivalence` (showing any $M$ exceeding the finite weight bound separates valid schedules from invalid slot assignments).
  - **BLP & LP relaxation (Section 3)**: `tSubset`, `LPFeasible`, `BLPFeasible`, `lpObjective`, `blpObjective`, and `lp_relaxation_lower_bound`.
  - **Schedule-BLP bijection (Section 3)**: `IsStructuredEqualLengthSchedule`, `scheduleToBLP`, `blpToSchedule`, `scheduleToBLP_feasible`, `blpToSchedule_structured`, `scheduleToBLP_objective`, `blpToSchedule_objective`, `blpToSchedule_scheduleToBLP`, and `scheduleToBLP_blpToSchedule`.
- [`Papers/arxiv-2012.08152/ModelFlexibility.lean`](Papers/arxiv_2012_08152/ModelFlexibility.lean):
  - **Model flexibility (Section 6)**: `separableScheduleCost`, `generalBLPObjective`, `totalWeightedTardiness`, `weightedTardyJobs`, `totalWeightedEarliness`, `totalWeightedEarliness_not_monotone`, `maxLateness`, `maxLateness_not_separable`, `RespectsDeadlines`, `IsDeadlineValidPartSlot`, `compressedRelease`, `compressedInstance`, `IsWallClockAvailableSchedule`, `isWallClockAvailableSchedule_iff_structured_compressed`, `wallClockTWCT`, and `wallClock_blp_exact_correspondence`.
- [`Papers/arxiv-2012.08152/Heuristics.lean`](Papers/arxiv_2012_08152/Heuristics.lean):
  - **Integral-LP optimality (Section 4.1)**: `integralJobs`, `fractionalJobs`, `roundIntegralLP`, and `integral_lp_optimal`.
  - **LP-rounding heuristics (Section 4.1)**: `scheduleIntegralJobs`, `scheduleEarliestSlots`, `algorithm1Schedule`, and `algorithm2Schedule`.
- [`Papers/arxiv-2012.08152/WSRPT.lean`](Papers/arxiv_2012_08152/WSRPT.lean):
  - **WSRPT priority heuristic (Section 4.1)**: `wsrptSchedule`, `wsrpt_feasible`, `wsrpt_structured`, and `wsrpt_blpFeasible`.
  - **Hall-type feasibility & structure**: `NoForcedIdle`, `noForcedIdle_of_lpFeasible`, `HasPrefixSlackCapacity`, `noForcedIdle_total_of_scheduleEarliestSlots`, `algorithm1_feasible`, `algorithm2_feasible`, `algorithm1_structured_of_no_integral`, and `algorithm2_structured_of_no_integral`.
- [`Papers/arxiv-2012.08152/ModifiedEDF.lean`](Papers/arxiv_2012_08152/ModifiedEDF.lean):
  - **Predetermined completion times (Section 4.3)**: `IsValidTargetCompletions`, `modifiedEDFBlocked`, `modifiedEDFSucceeds`, `modifiedEDFSchedule`, and `modifiedEDF_correctness` (necessary and sufficient condition via Horn's EDF algorithm).
- [`Papers/arxiv-2012.08152/IdleDecomposition.lean`](Papers/arxiv_2012_08152/IdleDecomposition.lean):
  - **Section 2 idle-time separation & forced-idle existence**: `idleGapSplit_decomposition`, `idleGapSplit_of_strictMono_optimal`, and `exists_idleSplit_of_not_noForcedIdle`.
- [`Papers/arxiv-2012.08152/IdleOptimality.lean`](Papers/arxiv_2012_08152/IdleOptimality.lean):
  - **Section 2 bounded EDF compression & optimality equivalence**: `idleGapSplit_optimality_decomposition`, `hornEdfSucceeds_of_interval_capacity`, `exists_bounded_le_of_feasible_nat`, `idleGapSplit_optimality_equivalence`, and `equalLength_idleSplit_optimality_of_not_noForcedIdle`.
- [`Papers/arxiv-2012.08152/ContinuousExactness.lean`](Papers/arxiv_2012_08152/ContinuousExactness.lean):
  - **Section 2 continuous-to-BLP exactness & normalization**: `exists_structuredSchedule_le_of_continuous`, `normalizeStructuredSchedule`, `normalizeStructuredSchedule_spec`, `exists_noIdle_optimal_of_noForcedIdle`, and `continuous_to_blp_exactness`.
  - **Section 3 counts & ILP = BLP**: `card_blp_variables`, `card_blp_constraints`, `ILPFeasible`, and `ilpFeasible_iff_blpFeasible`.
- [`Papers/arxiv-2012.08152/BranchAndBound.lean`](Papers/arxiv_2012_08152/BranchAndBound.lean):
  - **Section 4.4 Branch-and-Bound exactness**: `BLPVar`, `BnBConstraint`, `LPFeasibleWith`, `BLPFeasibleWith`, `solveNodeLP`, `selectBranchVar`, `selectTieBranchVar`, `runNodeHeuristics`, `preemptionCount`, `schedulePreemptionCount`, `bnbLe`, `bnbBetter`, `bnbCanPrune`, `wsrpt_root_optimal`, `root_heuristics_optimal`, `branchOnVariable_partition`, `bnbPruning_sound`, `bnbPruning_sound_le`, `bnbTreeSearch`, `bnbTreeSearch_sound_and_complete`, `bnbSolve`, and `bnbSolve_exact` (minimal `blpObjective` and minimal `schedulePreemptionCount` among optimal ties).
- [`Papers/arxiv-2012.08152/Examples.lean`](Papers/arxiv_2012_08152/Examples.lean):
  - **Table 1 worked instance (`main.tex` lines 318–336)**: `table1Instance`, `table1OptSchedule`, and `table1_weights_and_optimal`.
  - **Section 4.2 worked counterexample (Tables 2 & 3)**: `example42Instance`, `example42LPStar`, `example42_lp_feasible_and_value` ($l_b = 182$), and `example42_heuristics_comparison` (Algorithm 1 achieves $188 > 182$, while Algorithm 2 and WSRPT achieve $182$).
  - **Formalization notes, Section 6.3, and BnB/normalization regression witnesses**: `table1_line293_counterexample`, `errata1_np_sub_k_plus_1_counterexample`, `forcedIdleExample`, `errata2_noForcedIdle_counterexample`, `maintExampleInst`, `maint_compressed_example`, `tieInst`, `tieInst_bnb_tiebreak_example`, `ceInst`, `ceXStar`, and `ceInst_alg_normalization_example`.

### Reusable Library Modules (`namespace PreemptiveScheduling`)

- `PaperLib/Optimization/Scheduling/Preemptive/Basic.lean`: continuous-time preemptive schedules, feasibility, intersecting job pairs, unit-slot schedules, and Theorem 2 (`not_areIntersecting_of_isOptimalPreemptiveSchedule`).
- `PaperLib/Optimization/Scheduling/Preemptive/IntervalSplit.lean`: interval splitting, overlap accounting, and idle-gap search primitives.
- `PaperLib/Optimization/Scheduling/Preemptive/EarliestDeadlineFirst.lean`: Horn's Earliest Deadline First algorithm (`hornEdfSchedule`, `horn_edf_iff`).
- `PaperLib/Optimization/Scheduling/Preemptive/IntegerPreemptions.lean`: integrality of preemption times for optimal schedules (`onlyIntegerPreemptions_of_isOptimalPreemptiveSchedule`).
- `PaperLib/Optimization/Scheduling/Preemptive/MonotonePreemptions.lean`: existence of optimal schedules with integer preemption times for arbitrary nondecreasing objectives (`exists_isOptimalPreemptiveSchedule_onlyIntegerPreemptions`).
- `PaperLib/Optimization/Scheduling/Preemptive/DiscreteReduction.lean`: unit-slot reduction without intersecting jobs or internal idle time (`exists_unitList_no_areIntersecting_le`) and Corollary 2.2 consecutive-execution divisibility (`dvd_sub_of_no_areIntersecting_equal_proc`).
