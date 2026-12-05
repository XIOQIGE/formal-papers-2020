# Surprise Maximization: A Dynamic Programming Approach (`arXiv:2012.14933`)

Lean 4 formalization of Ali Eshragh, *Surprise Maximization: A Dynamic Programming Approach*, proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following statement discrepancies were identified in `arXiv:2012.14933` (`MaxSur_3.tex`; note that no separate version metadata file is present in the source archive):

1. **Optimization sense (`\max` vs `\min`) in models `SM1`, `SM2`, and the Bellman optimality equation (`MaxSur_3.tex` lines 32–48 and 58–73, )**:
   - **Compiled statement**: Models `SM1` and `SM2` state $\max S_m(p_1,\ldots,p_m)$ and $\max \widetilde{S_m}(p_1,\ldots,p_m)$, and `\eqref{EquBOE}` writes
     $$V_j(r) = \max_{0 \le x \le r} \{x \log x - x \log r + V_{j+1}(r - x)\}$$
     with the argument on line 69 that because $h(x) := x \log x - x \log r$ is convex on $[0, r]$, its extremum $x^* = r e^{-1}$ gives the maximum $V_{m-1}(r) = -r e^{-1}$.
   - **Note**: The function $h(x) = x \log x - x \log r$ is strictly convex on $[0, r]$ (consistent with Borwein, Borwein, and Maréchal 2000, where the surprise functional is convex and minimized, or equivalently its negation is maximized), so its stationary point $x^* = r e^{-1}$ is its unique **minimum**, not its maximum. At $m = 2$ and $r = 1$, the endpoint $x = 1$ gives $h(1) = 0 > -e^{-1} = h(e^{-1})$, and the boundary simplex point $(1, 0)$ gives $\widetilde{S_2}(1, 0) = 0 > -e^{-1} = \widetilde{S_2}(e^{-1}, 1 - e^{-1})$.
   - **Lean counterexample**: `Papers.arxiv_2012_14933.erratum_max_bellman_counterexample` in `Papers/arxiv_2012_14933/DynamicProgramming.lean` constructs `wEnd = (1, 0) ∈ Convexity.StdSimplex ℝ (Fin 2)` and proves `bellmanStageCost 1 (optStagePolicy 2 ⟨0, _⟩ 1) 0 < bellmanStageCost 1 1 0` and `surpriseObjSM2 2 (optAllocationSimplex 2 _).weights < surpriseObjSM2 2 wEnd.weights`.
   - **Formalized statement**: Define $V_j(r)$ via infimum (`sInf` over $[0, r]$) in `bellmanValue` (`Papers/arxiv_2012_14933/Defs.lean`), and state optimality of $p^*$ as minimizing $S_m$ and $\widetilde{S_m}$ (equivalently maximizing $-S_m$ and $-\widetilde{S_m}$) over `Convexity.StdSimplex ℝ (Fin m)` (`bellmanValue_eq_closedForm`, `optStagePolicy_attains_bellman`, `optAllocationSimplex_minimizes_SM2`, `optAllocationSimplex_minimizes_SM1`, `optAllocationSimplex_maximizes_neg_SM1` in `Papers/arxiv_2012_14933/DynamicProgramming.lean`).

2. **Recurrence index range in `\eqref{EquGam}` (`MaxSur_3.tex` line 84, )**:
   - **Compiled statement**: Equation `\eqref{EquGam}` specifies
     $$\begin{cases} \gamma_{j-1} = \gamma_j + e^{-\gamma_j} & \text{for } j = 1, \ldots, m - 1, \\ \gamma_m = 0. \end{cases}$$
   - **Note**: Starting from the boundary condition $\gamma_m = 0$ on 1-based stage indices $1, \ldots, m$, determining $\gamma_{m-1}, \ldots, \gamma_1$ requires indexing the backward recurrence over $j = 2, \ldots, m$ (evaluating $\gamma_{m-1} = \gamma_m + e^{-\gamma_m} = 1$ at $j = m$ and stopping at $j = 2$ to compute $\gamma_1$ without referencing an out-of-range $\gamma_0$). When $m = 2$, the literal range $j = 1, \ldots, m - 1$ reduces to $j = 1$ (relating $\gamma_0$ to $\gamma_1$) and leaves $\gamma_1$ unconstrained by $\gamma_2 = 0$, permitting $\gamma_1 = 0 \ne 1$.
   - **Lean counterexample**: `Papers.arxiv_2012_14933.erratum_gamma_index_range_counterexample` in `Papers/arxiv_2012_14933/DynamicProgramming.lean` exhibits $(\gamma_0, \gamma_1, \gamma_2) = (1, 0, 0)$ for $m = 2$ satisfying $\gamma_2 = 0$ and the recurrence $\gamma_{j-1} = \gamma_j + e^{-\gamma_j}$ for all $1 \le j \le m - 1$ while $\gamma_1 = 0 \ne 1$.
   - **Formalized statement**: Index the recurrence over $j = 2, \ldots, m$ (in 0-based `Fin m` coordinates, `gammaSeq m ⟨m - 1, _⟩ = 0` and `gammaSeq m ⟨j, _⟩ = gammaSeq m ⟨j + 1, _⟩ + Real.exp (-gammaSeq m ⟨j + 1, _⟩)` for `j + 1 < m`, formalized in `gammaSeq_last` and `gammaSeq_step` in `Papers/arxiv_2012_14933/Defs.lean`).

## Source & Attribution

- **Title**: *Surprise Maximization: A Dynamic Programming Approach*
- **Author(s)**: Ali Eshragh
- **Copyright**: Copyright © 2020 Ali Eshragh (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2012.14933](https://arxiv.org/abs/2012.14933) (`arXiv:2012.14933`; arXiv math.OC (2020); note that no separate version metadata file is present in the source archive)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every mathematical definition, algebraic simplification, dynamic programming theorem, global simplex optimality and uniqueness result, and formalization notes counterexample in `arXiv:2012.14933` (`MaxSur_3.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with two compiled-source statement discrepancies documented and repaired in `## Formalization Notes`:

- Models `SM1` (`surpriseObjSM1`) and `SM2` (`surpriseObjSM2`) on the canonical standard probability simplex `Convexity.StdSimplex ℝ (Fin m)`, together with the exact simplex shift identity `S_m(p) = \widetilde{S_m}(p) + \log m - 1` (`surpriseObjSM1_eq_surpriseObjSM2_add`) and equivalence of minimizers (`isMinOn_surpriseObjSM1_iff`, `isMaxOn_neg_surpriseObjSM1_iff`).
- The Bellman optimality equation `V_j(r)` (`bellmanValue`), the backward recurrence `\gamma_j` (`gammaSeq`) with `\gamma_m = 0` and `\gamma_{j-1} = \gamma_j + e^{-\gamma_j}`, and the telescoping identity `\sum_{i=k}^{m-1} e^{-\gamma_i} = \gamma_{k-1} - 1` (`sum_exp_neg_gammaSeq`).
- The univariate convex stage minimization bound (`stageObjective_ge_opt`), the penultimate-stage base case `j = m - 1` (`bellmanValue_penultimate`), and the main dynamic programming theorem proving `V_j(r) = -\sum_{i=j}^{m-1} p_i^*(r)` and unique attainment at `p_j^*(r) = r e^{-\gamma_j}` (`bellmanValue_eq_closedForm`, `optStagePolicy_attains_bellman`).
- The recursive optimal allocation `p^*` bundled as `optAllocationSimplex : Convexity.StdSimplex ℝ (Fin m)`, strict positivity of every coordinate (`optAllocationSimplex_pos`), global optimality for `SM2`, `SM1`, and `-S_m` (`optAllocationSimplex_minimizes_SM2`, `optAllocationSimplex_minimizes_SM1`, `optAllocationSimplex_maximizes_neg_SM1`), and uniqueness of `p^*` over the simplex (`optAllocationSimplex_unique_minimizer_SM2`).
- Constructive Lean counterexamples (`erratum_max_bellman_counterexample` and `erratum_gamma_index_range_counterexample`) documenting the two compiled-source discrepancies in `## Formalization Notes`.

## Section-to-Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1 Introduction (`SM1`, `SM2`, constant-shift equivalence) | `Papers/arxiv_2012_14933/Defs.lean` | `tailSum`, `surpriseObjSM1`, `surpriseObjSM2`, `surpriseObjSM1_eq_surpriseObjSM2_add`, `isMinOn_surpriseObjSM1_iff`, `isMaxOn_neg_surpriseObjSM1_iff` |
| §2 Bellman optimality equation, `\gamma_j`, policy & recursive allocation | `Papers/arxiv_2012_14933/Defs.lean` | `gammaSeq`, `sum_exp_neg_gammaSeq`, `bellmanStageCost`, `bellmanValue`, `optStagePolicy`, `closedFormValue`, `optAllocation`, `optAllocationSimplex`, `sum_optAllocation_eq_one` |
| §2 Base step, Main Theorem, Corollary & uniqueness | `Papers/arxiv_2012_14933/DynamicProgramming.lean` | `stageObjective_ge_opt`, `optStagePolicy_last`, `bellmanValue_penultimate`, `bellmanValue_eq_closedForm`, `optStagePolicy_attains_bellman`, `optAllocationSimplex_pos`, `surpriseObjSM2_optAllocationSimplex`, `bellmanValue_le_surpriseObjSM2`, `optAllocationSimplex_minimizes_SM2`, `optAllocationSimplex_minimizes_SM1`, `optAllocationSimplex_maximizes_neg_SM1`, `optAllocationSimplex_unique_minimizer_SM2` |
| Formalization notes counterexamples | `Papers/arxiv_2012_14933/DynamicProgramming.lean` | `erratum_max_bellman_counterexample`, `erratum_gamma_index_range_counterexample` |
| Umbrella export | `Papers/arxiv_2012_14933.lean` | Re-exports `Defs` and `DynamicProgramming` |
