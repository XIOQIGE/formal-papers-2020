# Scheduling with a Processing Time Oracle (`arXiv:2005.03394`)

Lean 4 (`v4.36.0`) formalization of *Scheduling with a processing time oracle* by Fanny Dufossé, Christoph Dürr, Noël Nadal, Denis Trystram, and Óscar C. Vásquez (`arXiv:2005.03394`).

All proofs are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Open Conjecture 1 (`main.tex:332-335`) is represented explicitly as a `Prop` hypothesis (`TwoPhaseConjecture`, decomposed into `TwoPhaseConjectureNonAdaptive` and `TwoPhaseConjectureAdaptive`); two-phase results are proved unconditionally, and full-model corollaries take the conjecture explicitly as a hypothesis. Time-complexity bounds (`O(1)`, `O(n²)`, `O(n³)`) in the unit-cost real-RAM model are formalized using `Cslib.Algorithms.Lean.TimeM`.

## Source & Attribution

- **Title**: *Scheduling with a processing time oracle*
- **Author(s)**: Fanny Dufossé, Christoph Dürr, Noël Nadal, Denis Trystram, Óscar C. Vásquez
- **Copyright**: Copyright © 2020 Fanny Dufossé, Christoph Dürr, Noël Nadal, Denis Trystram, Óscar C. Vásquez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.03394 (`arXiv:2005.03394`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2005_03394.TwoPhaseConjecture` (and its per-model components `Papers.arxiv_2005_03394.TwoPhaseConjectureNonAdaptive` and `Papers.arxiv_2005_03394.TwoPhaseConjectureAdaptive`, defined in `Papers/arxiv_2005_03394/Defs.lean`) formalizes Conjecture 1 (`main.tex:332-335`) as a `Prop` hypothesis. Every result in the two-phase model (as well as Lemma 1, Lemma 2 in the adaptive model, Lemma 3, Section 5 Lemma, Lemma 5, and the two-phase versions of Theorems 1–3) is proved unconditionally; the full-model conclusions of Lemma 2 (non-adaptive) and Theorems 1–3 take the corresponding conjecture predicate explicitly as a hypothesis.

## Module Overview

- `Papers/arxiv_2005_03394.lean`: package umbrella re-exporting all submodules below.
- `Papers/arxiv_2005_03394/Defs.lean`: problem definitions (`AlgAction`, `JobType`, `ScheduleAction`, `NonAdaptiveCmd`, `NonAdaptiveStrategy`), rank formulation (`totalCompletionTime_eq_sum_rank`), optimality of SPT (`optCostOfLong_le_totalCompletionTime`), Algorithm 1 (`algo1Loop`, `algCost`, `algCost_eq_totalCompletionTime`), non-adaptive and adaptive game models (`ratio`, `ratio'`, `ratio''`, `ratioPhase2`, `ratioTwoPhase'`, `ReachableNode`), Conjecture 1 (`TwoPhaseConjecture`), and worked examples (`example_ABCD_costs`, `table1_entries_n2_p1_x4`).
- `Papers/arxiv_2005_03394/Dominance.lean`: dominance properties — Lemma 1 (`lem_restricted`, `lem_restricted_of_sum_eq`), Lemma 2 (`lem_postponing_adaptive`, `lem_postponing_adaptive_root`, `lem_postponing_nonAdaptive`), and Lemma 3 (`lem_suffix_Ep_adaptive`, `lem_suffix_Ep_nonAdaptive`).
- `Papers/arxiv_2005_03394/NonAdaptive.lean`: Section 5 adversary structure (`lem_nonAdaptive_adversary_form`), exact closed-form cost (`nonAdaptiveBlockAlg`, `algCost_twoPhase_canonicalAdv`), constant-time maximizer (`optTestedLong`, `nonAdaptiveBlockAlg_le_optTestedLong`), Theorem 1 (`optimalNonAdaptiveAlg`, `thm_nonAdaptive_polytime`, `thm_nonAdaptive_time_isBigO`, `thm_nonAdaptive_optimal_of_conjecture`), and Section 5 formalization-note witnesses (`paper_nonAdaptive_alg_formula_discrepancy`, `paper_algo2_min_over_f_discrepancy`).
- `Papers/arxiv_2005_03394/Asymptotic.lean`: Theorem 2 (`deltaPrime`, `asymptoticNonAdaptiveRatio`, `asymptotic_saddle_point`, `nonAdaptiveTwoPhaseOptRatio_close`, `thm_asymptotic_nonAdaptive_ratio`, `thm_asymptotic_nonAdaptive_ratio_of_conjecture`).
- `Papers/arxiv_2005_03394/AdaptiveStopRatio.lean`: Section 6 stop ratio `R(c, d, e)` (`stopRatio`, `ratioPhase2_eq_stopRatio`, `stopRatio_eq_sup_lt`), Lemma 5 (`stopDiffPoly`, `optStopB`, `computeStopRatioM`, `lem_stopRatio_constTime`), and minimax equivalence with grid paths (`pathMinStopRatio`, `ratioTwoPhase'_eq_sup_pathMinStopRatio`).
- `Papers/arxiv_2005_03394/Adaptive.lean`: upper-right combinatorial tableau (`GridTableau`), right-hugging boundary walk (`boundaryWalk`), corrected `O(n³)` algorithm (`optimalAdaptiveAlg`), Theorem 3 (`optimalAdaptiveAlg_time_le`, `thm_adaptive_time_isBigO`, `thm_adaptive_twoPhase_polytime`, `thm_adaptive_polytime_of_conjecture`), and the Algorithm 3 orientation witness (`paper_algo3_orientation_counterexample`).

## Formalization Mapping

All public declarations live in `namespace Papers.arxiv_2005_03394`.

| Source item (`main.tex`) | Lean declaration(s) | Scope / Status |
| :--- | :--- | :--- |
| Worked example `ABCD` (`main.tex:234-261`) | `example_ABCD_costs` | Exact cost verification (`7.7, 17.1, 14.7`) |
| Conjecture 1 (, `main.tex:332-335`) | `TwoPhaseConjecture`, `TwoPhaseConjectureNonAdaptive`, `TwoPhaseConjectureAdaptive` | Explicit `Prop` hypothesis |
| Algorithm 1 (, `main.tex:397-431`) | `algo1Loop`, `algCost`, `optCost`, `competitiveRatio`, `algCost_eq_totalCompletionTime` | Exact equivalence with schedule completion time |
| Rank identity & `OPT` (`main.tex:475-489`) | `totalCompletionTime_eq_sum_rank`, `totalCompletionTime_sptSchedule`, `optCostOfLong_le_totalCompletionTime` | Exact rank identity and SPT optimality |
| Table 1 (`n = 2, p = 1, x = 4`, `main.tex:525-544`) | `table1_entries_n2_p1_x4` | Exact verification of key Table 1 equilibrium entries (`11/7` and `5/3`) |
| Lemma 1 (, `main.tex:573-584`) | `lem_restricted`, `lem_restricted_of_sum_eq` | Proved unconditionally on reachable game-tree nodes |
| Lemma 2 (, `main.tex:588-649`) | `lem_postponing_adaptive`, `lem_postponing_adaptive_root`, `lem_postponing_nonAdaptive` | Adaptive proved unconditionally; non-adaptive under `TwoPhaseConjectureNonAdaptive` |
| Lemma 3 (, `main.tex:653-667`) | `lem_suffix_Ep_adaptive`, `lem_suffix_Ep_nonAdaptive` | Proved unconditionally (with `0 < e` guard for strictness) |
| Section 5 Lemma (`main.tex:681-694`) | `canonicalAdv`, `evalCmdsExtra_swap_Tp_Tx`, `evalCmdsExtra_swap_Ep_Ex`, `lem_nonAdaptive_adversary_form` | Proved unconditionally |
| Theorem 1 & Algorithm 2 (`main.tex:703-768`) | `nonAdaptiveBlockAlg`, `optTestedLong`, `optimalNonAdaptiveAlg`, `thm_nonAdaptive_polytime`, `thm_nonAdaptive_time_isBigO`, `thm_nonAdaptive_optimal_of_conjecture` | `O(n²)` `TimeM ℕ` algorithm; see Formalization Notes |
| Theorem 2 (`main.tex:788-1026`) | `deltaPrime`, `asymptoticNonAdaptiveRatio`, `asymptotic_saddle_point`, `thm_asymptotic_nonAdaptive_ratio`, `thm_asymptotic_nonAdaptive_ratio_of_conjecture` | Proved with explicit `O(1/n)` convergence rate |
| Lemma 5 (, `main.tex:1089-1131`) | `stopRatio`, `stopDiffPoly`, `optStopB`, `computeStopRatioM`, `lem_stopRatio_constTime` | Exact `20`-tick `O(1)` `TimeM ℕ` algorithm |
| Theorem 3 & Algorithm 3 (`main.tex:1224-1334`) | `GridTableau`, `optimalAdaptiveAlg`, `thm_adaptive_twoPhase_polytime`, `thm_adaptive_time_isBigO`, `thm_adaptive_polytime_of_conjecture` | `O(n³)` `TimeM ℕ` algorithm; see Formalization Notes |

## Formalization Notes

All headline theorems (Lemmas 1–3, Section 5 Lemma, Theorem 1, Theorem 2, Lemma 5, and Theorem 3) in `arXiv:2005.03394` hold as stated (with Conjecture 1 explicit where invoked). During formalization, we observed and addressed the following proof and pseudocode discrepancies in the compiled preprint (`arXiv:2005.03394`):

1. **Expanded `ALG(d)` formula in the proof of Theorem 1 (`main.tex:720-729`):**
   The proof expands `ALG(d)` by adding both `d(d+1)/2` ("cost of part 1", `main.tex:721`) and `dn` ("delay of part 1 on all parts", `main.tex:722`). In Algorithm 1, testing `d` long jobs at the start (`Tx^d`) leaves all `n` jobs unexecuted throughout those `d` unit-time tests, so part 1 contributes `d · n` in total rather than `d · n + d(d+1)/2`. The corrected closed-form cost `nonAdaptiveBlockAlg` matches `algCost` identically (`algCost_twoPhase_canonicalAdv`), remains strictly concave in `d` (`nonAdaptiveBlockAlg_succ_sub`), and admits the `O(1)` exact integer maximizer `optTestedLong` clamped to `[f - (n - a), min(a, f)]` (`nonAdaptiveBlockAlg_le_optTestedLong`, also incorporating the feasibility lower bound `f - (n - a) ≤ d`). The witness `Papers.arxiv_2005_03394.paper_nonAdaptive_alg_formula_discrepancy` verifies that the printed formula exceeds `algCost` by `1` at `n = 4, a = 1, d = 1, f = 1, p = 3/10, x = 47/10`.

2. **Minimization over `(a, f)` in Algorithm 2 (`main.tex:752-761`):**
   Algorithm 2 loops jointly over `0 ≤ a, f ≤ n` and takes the minimum over both `a` and `f`, whereas the non-adaptive minimax value is `min_a max_f ALG(d*)/OPT(f)`. Taking the joint minimum over `(a, f)` returns ratio `1` at `(a, f) = (0, 0)`, whereas the true non-adaptive equilibrium ratio for the Table 1 instance `n = 2, p = 1, x = 4` is `11 / 7` (`Papers.arxiv_2005_03394.paper_algo2_min_over_f_discrepancy`). Our `O(n²)` algorithm `optimalNonAdaptiveAlg` maximizes over `f` inside the loop over `a` and is proved exact in `thm_nonAdaptive_polytime`.

3. **Grid-walk orientation and test-cost update in Algorithm 3 (`main.tex:1257-1262`, `main.tex:1295-1305`):**
   In the testing phase, each test increases the accumulated test cost by `n - c` (`main.tex:1055`), which decreases as `c` increases. Consequently, among all paths avoiding a marked region, taking right steps (`d → d + 1`, keeping `c` small) before down steps (`c → c + 1`) maximizes `e` and therefore dominates all other paths (`boundaryWalk_dominates`), with marking closed under the upper-right ideal `c' ≤ c, d' ≥ d` (`GridTableau.mark`). The pseudocode in `main.tex:1295-1305` instead privileges down steps, updates `e ← e + c`, marks `c' ≥ c, d' ≤ d`, and initializes `R* = 1` without checking `(0, 0)`. The witness `Papers.arxiv_2005_03394.paper_algo3_orientation_counterexample` proves that at `n = 3, p = 5, x = 47/10`, every path beginning with a down step has minimum stop ratio at most `7 / 6 < 407 / 347`, whereas the right-first path `![.long, .short, .short]` achieves at least `407 / 347`. Our corrected `O(n³)` algorithm `optimalAdaptiveAlg` uses the right-hugging boundary walk and upper-right tableau, and is proved exact in `thm_adaptive_twoPhase_polytime` and `thm_adaptive_polytime_of_conjecture`.

4. **Additional minor precision notes:**
   - **Lemma 1 (`main.tex:573-584`):** The strict inequality `ratio'(c, d, e, f) > ratio''(c, d, e, f) = ratio'(c, d + 1, e, f - 1)` (`ratio''_eq_ratio'_succ`, `lem_restricted`) holds on every valid reachable game-tree node (`ReachableNode x n c d e f`, which automatically reduces to `e > 0` at full-sum nodes `c + d + f = n`, `lem_restricted_of_sum_eq`).
   - **Lemma 2 (`main.tex:588-649`):** In the adaptive model, `ratio = ratio'` (`lem_postponing_adaptive`, `lem_postponing_adaptive_root`) is proved unconditionally by direct induction without needing Conjecture 1 (the printed proof also swaps `B ≤ C` for `B ≥ C` at `main.tex:628`).
   - **Lemma 3 (`main.tex:653-667`):** When `f = 1`, executing the final untested job always strictly beats testing it, and making the final job short is always an optimal adversarial response (`≥`), becoming strict (`>`) precisely when `e > 0` (`lem_suffix_Ep_adaptive`).
   - **Lemma 5 (`main.tex:1110`):** The intermediate prose writes `-2x(n - c + d - 1)` where the exact algebra (used in `main.tex:1117-1122` and `stopDiffPoly_quad`) has `-2x(n - c + d + 1)`.
