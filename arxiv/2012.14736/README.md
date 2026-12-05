# Present-Biased Optimization (`arXiv:2012.14736v1`)

Formalization in Lean 4 of Fedor V. Fomin, Pierre Fraigniaud, and Petr A. Golovach, *"Present-Biased Optimization"* (`arXiv:2012.14736v1`, December 2020), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Present-Biased Optimization*
- **Author(s)**: Fedor V. Fomin, Pierre Fraigniaud, Petr A. Golovach
- **Copyright**: Copyright © 2020 Fedor V. Fomin, Pierre Fraigniaud, Petr A. Golovach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.14736v1 (`arXiv:2012.14736v1`); arXiv math.OC (December 2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, lemma, corollary, and construction in `Procrastination-arxiv.tex` is formalized in `namespace Papers.arxiv_2012_14736` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The Erdős–Rado sunflower lemma (Lemma 2) used in Section 4 is proved directly under standard Lean axioms in `CoveringAndHitting.lean`, and acyclic digraph topological ordering used in Section 3 is imported from `PaperLib/Combinatorics/Digraph/Acyclic.lean`.
- See [Formalization Notes](#formalization-notes) for formalized source discrepancies, conventions, and resolutions: (1) the intermediate biased-cost inequalities in Theorem 6 on $G_k$ and the Section 3 knapsack remark fail for $k \ge 2, \beta \ge 2$ (`paperGk_counterexample`, `knapsackRemark_counterexample`), and combinatorial `MaxCompletionPlanTrace` satisfies $\mathrm{opt} \le \beta \cdot c$ (`maxPlan_overestimation_opt_le_mul_bias`, `paperKnapsack_cost_gt_of_four_le`), while Theorem 6 holds in the Kleinberg–Oren weighted-DAG model (`lowerBoundDAG`, `exists_dag_overestimation_lower_bound`); (2) the Section 2.2 minor feasibility condition must be one-way (`IsMinor.feasible_union`, `→`) rather than literal `↔` (`minorStaircase_iff_counterexample`); and (3) the non-superfluous planning restriction in Theorems 7 and 8, the standing positive-integer weight convention, and Corollary 1's $\mathrm{opt} > 1$ domain guard.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv-2012.14736.lean`](Papers/arxiv_2012_14736/) | Root module importing all formalization components. |
| [`Defs.lean`](Papers/arxiv_2012_14736/Defs.lean) | Combinatorial optimization instances (`OptInstance`), upward-closed minimization (`MinimizationProblem`), downward-closed maximization (`MaximizationProblem`), present-biased costs (`biasedCost`, `maxBiasedCost`), and planning traces (`MinPlanTrace`, `MaxCompletionPlanTrace`). |
| [`MinimizationBounds.lean`](Papers/arxiv_2012_14736/MinimizationBounds.lean) | Lemma 1 (`biased_step_weight_le`, `biased_step_cost_le`, `biased_step_weight_le_of_minimal`, `biased_step_cost_le_of_minimal`), Theorem 1 (`minPlan_cost_le_mul_steps`, `minPlan_cost_ratio_le_mul_steps`), and Theorem 3 (`consistent_minPlan_cost_le`, `consistent_minPlan_cost_ratio_le`). |
| [`StaircaseSetCover.lean`](Papers/arxiv_2012_14736/StaircaseSetCover.lean) | Staircase set-cover instance $I_{SC}^{(n)}$ (`staircaseSetCover`), procrastination lower bound (`staircaseSetCover_procrastination`), and consistent-trace witness (`staircaseSetCover_consistent_trace_nonempty`). |
| [`StaircaseMinor.lean`](Papers/arxiv_2012_14736/StaircaseMinor.lean) | Minor containment (`IsMinor`), canonical staircase family $J^{(n)}$ (`IsStaircaseFamily`), Theorem 2 (`exists_staircase_minor_of_cost_ratio`, `exists_staircase_minor_trace_witness`), and the `↔` minor counterexample (`minorStaircase_iff_counterexample`). |
| [`OverestimationAndMax.lean`](Papers/arxiv_2012_14736/OverestimationAndMax.lean) | Weighted DAG navigation (`WeightedDAG`), policy existence (`exists_dagBiasedMinPolicy`, `exists_dagBiasedMaxPolicy`), Claim 3.1 (`dagBiasedMinCost_le_mul`), Theorem 4 (`dag_min_overestimation_ratio_le`, `minPlan_overestimation_cost_le`, `minPlan_overestimation_ratio_le`, `dag_min_overestimation_witness`, `minPlan_overestimation_trace_witness`), Claim 3.2 (`dagBiasedMaxCost_ge_mul`, `dagMaxCost_le_mul_pow`), and Theorem 5 on DAGs (`dag_max_underestimation_ratio_le`, `dag_max_overestimation_ratio_le`, `dag_max_underestimation_witness`). |
| [`MaximizationBounds.lean`](Papers/arxiv_2012_14736/MaximizationBounds.lean) | Residual contraction (`MaximizationProblem.contractSingleton`), trace existence (`exists_maxCompletionPlanTrace`), Theorem 5 (`maxPlan_underestimation_cost_ge`, `maxPlan_underestimation_ratio_le`, `maxPlan_underestimation_witness`, `maxPlan_overestimation_opt_le`, `maxPlan_overestimation_opt_le_mul_bias`, `maxPlan_overestimation_ratio_le_mul_bias`), and Corollary 1 (`dag_max_overestimation_ratio_le_log`, `maxPlan_overestimation_ratio_le_log`). |
| [`OverestimationLowerBound.lean`](Papers/arxiv_2012_14736/OverestimationLowerBound.lean) | Counterexamples to $G_k$ and the knapsack remark (`paperGk_counterexample`, `knapsackRemark_counterexample`, `paperKnapsack_cost_gt_of_four_le`, `paperKnapsack_trace_nonempty_of_four_le`, `paperKnapsack_trace_nonempty_four_two`) and Theorem 6 (`lowerBoundDAG`, `lowerBoundPolicy`, `exists_dag_overestimation_lower_bound`, `exists_maxProblem_overestimation_lower_bound_two`). |
| [`CoveringAndHitting.lean`](Papers/arxiv_2012_14736/CoveringAndHitting.lean) | Theorem 7 for $d$-set cover (`dSetCover_biased_cost_ratio_le`, `dSetCover_biased_cost_ratio_le_div`, `dSetCover_trace_nonempty_example`), Claim 4.1 (`dHittingSet_steps_le_sunflower_bound`), and Theorem 8 for $d$-hitting set (`dHittingSet_biased_cost_ratio_le`, `dHittingSet_biased_cost_ratio_le_div`, `dHittingSet_trace_nonempty_example`). |

## Main Results

| Source Result | Lean Declarations |
| :--- | :--- |
| Section 2.1, Eq. (1) | `OptInstance`, `MinimizationProblem`, `biasedCost`, `optMin`, `MinPlanTrace` |
| Section 2.2, Set-cover instance $I_{SC}^{(n)}$ | `staircaseSetCover`, `staircaseSetCover_procrastination`, `staircaseSetCover_consistent_trace_nonempty` |
| Section 2.2, Lemma 1 | `biased_step_weight_le`, `biased_step_cost_le`, `biased_step_weight_le_of_minimal`, `biased_step_cost_le_of_minimal` |
| Section 2.2, Theorem 1 | `minPlan_cost_le_mul_steps`, `minPlan_cost_ratio_le_mul_steps` |
| Section 2.2, Minor definition & Theorem 2 | `IsMinor`, `IsStaircaseFamily`, `minorStaircaseInstance`, `exists_staircase_minor_of_cost_ratio`, `exists_staircase_minor_trace_witness`, `minorStaircase_iff_counterexample` |
| Section 2.3, Theorem 3 | `consistent_minPlan_cost_le`, `consistent_minPlan_cost_ratio_le` |
| Section 3, Claim 3.1 | `dagBiasedMinCost_le_mul`, `exists_dagBiasedMinPolicy` |
| Section 3, Theorem 4 | `dag_min_overestimation_ratio_le`, `dag_min_overestimation_witness`, `minPlan_overestimation_cost_le`, `minPlan_overestimation_ratio_le`, `minPlan_overestimation_trace_witness` |
| Section 3, Claim 3.2 | `dagBiasedMaxCost_ge_mul`, `dagMaxCost_le_mul_pow`, `exists_dagBiasedMaxPolicy` |
| Section 3, Theorem 5 | `dag_max_underestimation_ratio_le`, `dag_max_underestimation_witness`, `dag_max_overestimation_ratio_le`, `exists_maxCompletionPlanTrace`, `maxPlan_underestimation_cost_ge`, `maxPlan_underestimation_ratio_le`, `maxPlan_underestimation_witness`, `maxPlan_overestimation_opt_le`, `maxPlan_overestimation_opt_le_mul_bias`, `maxPlan_overestimation_ratio_le_mul_bias` |
| Section 3, Corollary 1 | `dag_max_overestimation_ratio_le_log`, `maxPlan_overestimation_ratio_le_log` |
| Section 3, Theorem 6 & Knapsack remark | `paperGk_counterexample`, `knapsackRemark_counterexample`, `paperKnapsack_cost_gt_of_four_le`, `paperKnapsack_trace_nonempty_of_four_le`, `paperKnapsack_trace_nonempty_four_two`, `lowerBoundDAG`, `lowerBoundPolicy`, `exists_dag_overestimation_lower_bound`, `exists_maxProblem_overestimation_lower_bound_two` |
| Section 4, Theorem 7 | `SetCoverInstance`, `dSetCover_opt_ge_card_div`, `dSetCover_steps_le_card`, `dSetCover_biased_cost_ratio_le`, `dSetCover_biased_cost_ratio_le_div`, `dSetCover_trace_nonempty_example` |
| Section 4, Lemma 2 (Erdős–Rado) | `exists_sunflower_of_card_gt` (in `CoveringAndHitting.lean`) |
| Section 4, Claim 4.1 & Theorem 8 | `HittingSetInstance`, `exists_private_set_of_isMinimalFeasible`, `dHittingSet_steps_le_sunflower_bound`, `dHittingSet_biased_cost_ratio_le`, `dHittingSet_biased_cost_ratio_le_div`, `dHittingSet_trace_nonempty_example` |

## Formalization Notes

This note records mathematical discrepancies, implicit conventions, and clarifications identified during the formalization of Fedor V. Fomin, Pierre Fraigniaud, and Petr A. Golovach, *"Present-Biased Optimization"* (`arXiv:2012.14736v1`, December 2020, `Procrastination-arxiv.tex`).

### 1. Biased-Cost Inequalities on $G_k$ and the Knapsack Remark in Theorem 6

- **Source location**: `Procrastination-arxiv.tex`, Section 3, Theorem 6 (lines 599–628) and the knapsack remark (lines 630–638).
- **Discrepancies**:
  1. In the proof of Theorem 6 (lines 599–626), the graph $G_k$ ($k \ge 1$, $\beta \ge 2$) has clique vertices $x_0, \ldots, x_k$ with weights $w(x_i) = \beta^i$ and independent vertices $y_1, \ldots, y_k$ with weights $w(y_i) = 1$, where each $y_i$ is adjacent to $x_i, \ldots, x_k$. For the maximal independent set $S_{k-1} = \{x_{k-1}, y_k\}$, the text writes
     $$c_\beta(S_{k-1}) = w(y_k) + \beta \cdot w(x_{k-1}) = 1 + \beta^k > \beta^k = c_\beta(\{x_k\}).$$
     However, in the maximization model (line 157), $c_\beta(S) = w(x^*) + \beta \, c(S \setminus \{x^*\})$ where $x^* \in \arg\max_{z \in S} w(z)$. Whenever $k \ge 2$ and $\beta \ge 2$, we have $w(x_{k-1}) = \beta^{k-1} \ge 2 > 1 = w(y_k)$, so $x_{k-1}$ rather than $y_k$ attains the maximum weight in $S_{k-1}$:
     $$c_\beta(S_{k-1}) = w(x_{k-1}) + \beta \cdot w(y_k) = \beta^{k-1} + \beta \le \beta^k = c_\beta(\{x_k\}),$$
     with strict inequality $c_\beta(S_{k-1}) < \beta^k$ whenever $k \ge 3$ or $\beta > 2$. Thus at step $1$, an agent on $G_k$ prefers $\{x_k\}$ over $S_{k-1}$ whenever $k \ge 3$ (or $k = 2, \beta > 2$).
  2. The subsequent knapsack remark (lines 630–638) specifies knapsack capacity $2k + 1$, items $0, \ldots, k$ of size $2k + 1 - i$ and value $\beta^{k - i}$, and $k$ items of size $1$ and value $1$, claiming the agent selects a solution of total value $k + 1$. For $k \ge 2$ and $\beta \ge 2$, the pair $S_{k-1} = \{1, 2k\}$ exhibits the same $\arg\max$ inversion $c_\beta(S_{k-1}) = \beta^{k-1} + \beta \le \beta^k = c_\beta(\{0\})$. Moreover, for every downward-closed maximization problem `I` and $\beta \ge 1$, any combinatorial `MaxCompletionPlanTrace` satisfies the linear upper bound $\mathrm{opt}(I) \le \beta \cdot c(S)$, which rules out exponential overestimation in the downward-closed completion model and forces $c(S) \ge \beta^{k-1} > k + 1$ for every trace on the knapsack instance when $k \ge 4$ and $\beta \ge 2$.
- **Formal counterexamples**: [`Papers.arxiv_2012_14736.paperGk_counterexample`](Papers/arxiv_2012_14736/OverestimationLowerBound.lean), [`Papers.arxiv_2012_14736.knapsackRemark_counterexample`](Papers/arxiv_2012_14736/OverestimationLowerBound.lean), [`Papers.arxiv_2012_14736.maxPlan_overestimation_opt_le_mul_bias`](Papers/arxiv_2012_14736/MaximizationBounds.lean), and [`Papers.arxiv_2012_14736.paperKnapsack_cost_gt_of_four_le`](Papers/arxiv_2012_14736/OverestimationLowerBound.lean).
- **Resolution**: Theorem 6 holds in the sequential Kleinberg–Oren weighted-DAG model of Section 3 (`WeightedDAG`, `DAGBiasedMaxPolicy`). [`Papers.arxiv_2012_14736.exists_dag_overestimation_lower_bound`](Papers/arxiv_2012_14736/OverestimationLowerBound.lean) constructs `lowerBoundDAG` and `lowerBoundPolicy`: from each state $v_j$ ($0 \le j < c$), a direct edge $v_j \to t$ has weight $b^{c-1-j}$ while the step edge $v_j \to v_{j+1}$ ($j + 1 < c$) has weight $1$. Since $1 + b \cdot b^{c-2-j} = 1 + b^{c-1-j} > b^{c-1-j}$, the agent traverses $v_0 \to v_1 \to \cdots \to v_{c-1} \to t$ with cost $c$ and $\mathrm{opt} = b^{c-1}$, achieving cost ratio $\frac{1}{c} b^{c-1}$ for every integer $b \ge 2, c \ge 2$. At $c = 2$, [`Papers.arxiv_2012_14736.exists_maxProblem_overestimation_lower_bound_two`](Papers/arxiv_2012_14736/OverestimationLowerBound.lean) also verifies the bound on the independent-set instance `paperGkInstance 1 b`.

### 2. Minor Feasibility Condition (`↔` vs. `→`) in Section 2.2

- **Source location**: `Procrastination-arxiv.tex`, Section 2.2, lines 361–368 and Theorem 2 (lines 384–425).
- **Discrepancy**: In lines 361–368, a minor $J$ of a minimization instance $I$ on element subsets $\mathcal{U}(J) \subseteq 2^{\mathcal{U}(I)}$ is defined with the biconditional
  $$\bar{S} \in \mathcal{F}(J) \iff \bigcup_{X \in \bar{S}} X \in \mathcal{F}(I)$$
  for all $\bar{S} \subseteq \mathcal{U}(J)$. However, on the three-step set-cover instance $I_{SC}^{(3)}$ with suffix weight $c = 2$ (using positive natural-number weights $1, 2$ as required by Section 2.1(iii)) and bias $\beta = 1/4$, any canonical staircase family $J^{(3)}$ constructed in the proof of Theorem 2 (`minorStaircaseInstance`) satisfies $\bigcup_{X \in \mathcal{U}(J^{(3)})} X \in \mathcal{F}(I_{SC}^{(3)})$ (because $\bar{y}_0 \in \mathcal{F}(I_{SC}^{(3)})$ and $I_{SC}^{(3)}$ is upward closed), whereas $\bar{S} = \mathcal{U}(J^{(3)})$ has cardinality at least $4$ and contains $\bar{y}_0$ of weight $2$, so it cannot equal any member of $\mathcal{F}(J^{(3)}) = \{\{\bar{y}_0\}, \{\bar{x}_0, \bar{y}_1\}, \{\bar{x}_0, \bar{x}_1, \bar{y}_2\}, \{\bar{x}_0, \bar{x}_1, \bar{x}_2\}\}$.
- **Formal counterexample**: [`Papers.arxiv_2012_14736.minorStaircase_iff_counterexample`](Papers/arxiv_2012_14736/StaircaseMinor.lean) proves all weights of `staircaseSetCover 3 2 _` are positive integers, constructs the $3$-step trace on `staircaseSetCover 3 2 _` with $\beta = 1/4$, and proves that for every choice of optimal residual completions `ybar`, the subset `Sbar = J.ground ⊆ J.ground` satisfies `Sbar.biUnion id ∈ I.feasible` while `Sbar ∉ J.feasible`.
- **Resolution**: Formalizing minor containment with the one-way expansion property `IsMinor.feasible_union` (`Sbar ∈ J.feasible → Sbar.biUnion id ∈ I.feasible`) makes Theorem 2 (`Papers.arxiv_2012_14736.exists_staircase_minor_of_cost_ratio`) hold faithfully without altering any other requirement in Section 2.2.

### 3. Non-Superfluous Planning Restriction in Theorems 7 and 8, Positive-Integer Weights, and Corollary 1

- **Non-superfluous planning in Theorems 7 and 8**: The printed statements of Theorem 7 (`Procrastination-arxiv.tex`, line 651) and Theorem 8 (line 697) do not explicitly mention the non-superfluous (minimal-feasible) planning restriction, whereas their proofs (lines 657 and 662 for Theorem 7; lines 702 and 706 for Theorem 8) explicitly assume that the present-biased agent avoids superfluous solutions (`avoidSuperfluous = true`). Without this restriction, an agent could select superfluous sets at intermediate steps and exceed the stated step and cost-ratio bounds. Accordingly, `dSetCover_biased_cost_ratio_le`, `dSetCover_biased_cost_ratio_le_div`, `dHittingSet_steps_le_sunflower_bound`, `dHittingSet_biased_cost_ratio_le`, and `dHittingSet_biased_cost_ratio_le_div` formalize these results under `avoidSuperfluous = true`.
- **Positive-integer weight convention**: Section 2.1(iii) specifies integer weights $\omega : \mathcal{S}_I \to \mathbb{N}$. Where the inductive arguments in Section 3 (Claim 3.2(ii), Theorem 5(ii), Corollary 1) and Section 4 (Theorem 7, Claim 4.1, Theorem 8) require step weights to be at least $1$, the formalization makes explicit the paper's standing positive-integer weight convention ($\omega(x) \in \mathbb{Z}_{>0}$, i.e., $1 \le \omega(x)$).
- **Corollary 1 domain guard**: Corollary 1 (`dag_max_overestimation_ratio_le_log`, `maxPlan_overestimation_ratio_le_log`) includes the routine domain guard $1 < \mathrm{opt}$ so that $\log \mathrm{opt} > 0$ in the denominator of $(1 + \log \beta)\frac{\mathrm{opt}}{\log \mathrm{opt}}$.
