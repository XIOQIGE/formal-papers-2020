# Uncertainty Preferences in Robust Mixed-Integer Linear Optimization with Endogenous Uncertainty

Lean 4 (`v4.36.0`) formalization of Immanuel Bomze and Markus Gabl, *Uncertainty Preferences
in Robust Mixed-Integer Linear Optimization with Endogenous Uncertainty* (`arXiv:2011.14875`;
published in *SIAM Journal on Optimization*, 2022, DOI `10.1137/20m1355422`).

## Formalization Notes

The notes below record mathematical statement discrepancies observed in Immanuel Bomze and Markus Gabl,
*Uncertainty Preferences in Robust Mixed-Integer Linear Optimization with Endogenous Uncertainty*
(`arXiv:2011.14875`, compiled source `SIOPT-final-arXiv.tex`, published in *SIAM Journal on
Optimization*, 2022, DOI `10.1137/20m1355422`). Every substantive entry below cites the exact
compiled source location, provides a compiling Lean counterexample on canonical carriers satisfying
all standing hypotheses, and states the corresponding amended theorem proved in the formalization.

---

### 1. Dual Multiplier Sign in the Dual-Best Formulation, Theorem 1, and Corollary 1

- **Source location**: `SIOPT-final-arXiv.tex` (`arXiv:2011.14875`), Section 2.2, the dual-best
  formulation (lines 688–694), Theorem 1 (line 696), and Corollary 1 (lines 700–709).
- **Note**: Because `(RC-s)` has upper-bounded
  inequality constraints $a_i(u_i)^\top x \le b_i(u_i)$ over $x \in \mathbb{R}^n_+$, the
  corresponding dual-best problem in variables $y_i = -\lambda_i$ requires $-y \in \mathbb{R}^m_+$
  (i.e., $y \le 0$), matching the column-wise dual formulation (line 830). Instead,
  the dual-best formulation and Corollary 1 write $y \in \mathbb{R}^m_+$ ($y \ge 0$).
  With $y \ge 0$, weak duality fails even on the deterministic $1 \times 1$ linear program
  $\inf_{x \ge 0} \{x : 0 \cdot x \le 1\} = 0$ with singleton uncertainty sets $\{0\}$: the literal
  dual-best objective $\sup_{y \ge 0} \{1 \cdot y : 0 \cdot y \le 1\} = +\infty \neq 0$, and the
  non-optimal point $x = 1/2$ paired with $y = 1 \ge 0$ satisfies all three conditions of
  Corollary 1 while $x = 1/2 \notin \mathcal{R}_{\mathrm{opt}}$.
- **Lean counterexamples**: `Papers.arxiv_2011_14875.counterexample_dualBest_nonneg_y_unbounded`
  and `Papers.arxiv_2011_14875.counterexample_cor_characterizingRxB_nonneg_y` in
  `Papers/arxiv-2011.14875/Model.lean`.
- **Amended theorems**: Replacing $y \in \mathbb{R}^m_+$ with $-y \in \mathbb{R}^m_+$ ($y \le 0$),
  `thm_primalWorstEqualsDualBest`, `cor_characterizingRxB_pair`, and `cor_characterizingRxB` hold
  and are proved in `Papers/arxiv-2011.14875/Model.lean`.

---

### 2. Boundary Variable Condition in Assumption 1(d1) for Theorem 5

- **Source location**: `SIOPT-final-arXiv.tex` (`arXiv:2011.14875`), Section 3.1.1,
  Assumption 1 item `d1)` (line 795), Theorem 5 (lines 835–845), and
  its proof (lines 857, 860–861).
- **Note**:
  1. Assumption 1 (`d1`) only requires $x \in \mathbb{R}^n_+$ (allowing $x_i = 0$)
     with $u_i \in \mathrm{int}(\mathcal{U}_i^s)$, and the proof (line 860) states that every
     such feasible point yields a Slater point $(w_i^0, w_i) = (x_i, x_i u_i)$ for the homogenized
     conic problem. When $x_i = 0$, $(x_i, x_i u_i) = (0, 0) \notin \mathrm{int}(\mathcal{K}_i^s)$,
     and strong conic duality can fail even under Assumption 1 (`a, b, c, d1`): for $n = 2$,
     $m = 3$, $\mathcal{K}_1 = \mathcal{K}_2 = \mathrm{SOC}(\mathbb{R}^2)$,
     $\mathcal{K}_3 = \mathrm{SOC}(\mathbb{R}^1)$, $c_0 = (0, -1)$, $b_0 = 0$, $B = 0$,
     $a_1(p_1, q_1) = (1 - p_1, -q_1, 0)$, and $a_2(p_2, q_2) = (0, 1 + p_2, 1 - p_2)$, all of
     Assumption 1 (`a, b, c, d1`) hold at $x = (0, 0)$, $u_1 = u_2 = 0$, $x = (0, 0)$ is
     uniquely robustly optimal, and the optimistic counterpart has finite optimal value $0$, yet the
     conic dual problem of Theorem 5 is infeasible (`regretDualVal = ⊥ ≠ 0`).
  2. In lines 840 and 861, the dual sign constraint is printed as $-z \in \mathbb{R}^n_+$ rather than
     $-z \in \mathbb{R}^m_+$ (matching the $m$ constraints and the column-wise dual formulation).
  3. In line 857, the intermediate homogenized conic constraint displays $(w_i^0, w_i^\top)^\top \in
     (\mathcal{K}_i^s)^*$ instead of $\mathcal{K}_i^s$.
- **Lean counterexample**: `Papers.arxiv_2011_14875.counterexample_thm_wbdCwiseRef_boundary_x`
  in `Papers/arxiv-2011.14875/UncertaintyPreferences.lean`.
- **Amended theorems**: Requiring strictly positive $x > 0$ (which is also implied by the
  strict-inequality condition `d')` of Lemma 4, proved in
  `lem_sufficientCondforAss1_strict`) together with mixed Slater–polyhedral duality repairs both
  strong duality and dual attainment (`thm_wbdCwiseRef_primalSlater`, `thm_regUpp_eq_of_primalSlater`);
  alternatively, dual Slater (`d2`) also closes the duality gap (`thm_wbdCwiseRef_dualSlater`,
  `thm_regUpp_eq_of_dualSlater`).

---

### 3. Right-Hand-Side Bound and Dual Multiplier Sign in Theorem 8

- **Source location**: `SIOPT-final-arXiv.tex` (`arXiv:2011.14875`), Appendix A, Theorem 8
  (lines 1318–1327) and its proof (lines 1328–1345).
- **Note**:
  1. Both the theorem display (line 1325) and intermediate proof step (lines 1332–1334) use the
     lower right-hand-side bound $\underline{b}$ instead of the upper bound $\bar{b}$, whereas
     maximizing regret loosens the constraint $E y \le b(v)$ to $E y \le \bar{b}$ (since
     $\underline{b} \le \bar{b}$). On the $1 \times 1$ totally unimodular instance $E = 1$,
     $b(v) \in [0, 1]$, $c_{\mathrm{low}} = c_{\mathrm{high}} = -1$, $x = 0$, the exact max-regret
     is $1$, whereas the $\underline{b} = 0$ formula evaluates to $0$.
  2. The dual variable $z \in \mathbb{R}^{q + |A|}$ in line 1325 omits the sign constraint $z \le 0$
     arising from dualizing the inequality constraints $E y \le \bar{b}$ and $y \le e$ with $y \ge 0$.
     On the $1 \times 1$ totally unimodular instance $E = -1$, $b(v) \equiv 1$,
     $c_{\mathrm{low}} = c_{\mathrm{high}} = 0$, $x = 0$, true max-regret is $0$, whereas
     without $z \le 0$ the dual minimization is unbounded below (`-∞`).
  3. Lines 1341–1342 of the proof print $+ c_x^\top y$ instead of $- c_x^\top y$ (line 1331 prints
     the intended minus sign).
- **Lean counterexamples**: `Papers.arxiv_2011_14875.counterexample_thm_maxRegretRef_bLow`
  and `Papers.arxiv_2011_14875.counterexample_thm_maxRegretRef_unconstrained_z` in
  `Papers/arxiv-2011.14875/NetworkFlow.lean`.
- **Formalized statement**: `Papers.arxiv_2011_14875.intervalBinaryMaxRegret_eq_sInf_dual`
  in `Papers/arxiv-2011.14875/NetworkFlow.lean` (proved using $\bar{b}$ and $z_1 \le 0, z_2 \le 0$).

---

### 4. Max-Regret Value for $E_3$ under $\mathcal{U}_2$ in Example 1

- **Source location**: `SIOPT-final-arXiv.tex` (`arXiv:2011.14875`), Section 1.2, Example 1,
  table entry at line 547.
- **Note**: Under uncertainty regime $\mathcal{U}_2$, the arc intervals are $E_1 \in [2, 5]$,
  $E_2 \in [2, 5]$, and $E_3 \in [1, 4]$. The summary table lists max-regret `3` for choosing
  $E_3$, whereas
  $\max_{c \in \mathcal{U}_2} \bigl(c_3 - \min(c_1, c_2, c_3)\bigr) = 4 - 2 = 2$
  (attained at $c_3 = 4$, $c_1 = c_2 = 2$; whenever $c_3 = 1$, $E_3$ is optimal ex post so regret
  is $0$).
- **Lean verification**: `Papers.arxiv_2011_14875.exmp1_U2_E3_metrics` in
  `Papers/arxiv-2011.14875/NetworkFlow.lean` proves max-regret `= 2` (together with worst-case `4`,
  best-case `1`, and predictability `3`, and all exact table values for $E_1, E_2$ under
  $\mathcal{U}_1$).

---

### 5. Maximization Big-$M$ Sign in Appendix B

- **Source location**: `SIOPT-final-arXiv.tex` (`arXiv:2011.14875`), Appendix B, line 1370
  (maximization Big-$M$ constraint).
- **Note**: For the maximization Big-$M$ constraint
  $c^\top x \ge \varphi_j + (1 - r_j^s) M_j$ (line 1370), the text states that $M_j$ should
  upper-bound $\varphi_{\min} - \varphi_j \le 0$ and then sets $M_j = \varphi_j$. With the plus
  sign and $M_j = +\varphi_j > 0$, inactive constraints become $c^\top x \ge 2 \varphi_j$ rather
  than redundant ($c^\top x \ge 0$). Redundancy via $c^\top x \ge 0$ holds either in the subtracted
  form $c^\top x \ge \varphi_j - (1 - r_j^s) M_j$ with $M_j = \varphi_j$ or with the plus sign and
  $M_j = -\varphi_j$ (requiring $M_j$ to lower-bound $\varphi_{\min} - \varphi_j$).
- **Lean counterexample**: `Papers.arxiv_2011_14875.knapsack_max_bigM_plus_sign_counterexample` in
  `Papers/arxiv-2011.14875/Knapsack.lean`.
- **Amended theorems**: `Papers.arxiv_2011_14875.knapsack_max_bigM_iff` and
  `Papers.arxiv_2011_14875.knapsack_max_bigM_nonneg_iff` in `Papers/arxiv-2011.14875/Knapsack.lean`.

## Source & Attribution

- **Title**: Uncertainty Preferences in Robust Mixed-Integer Linear Optimization with Endogenous
  Uncertainty
- **Authors**: Immanuel Bomze, Markus Gabl
- **Source**: [https://arxiv.org/abs/2011.14875](https://arxiv.org/abs/2011.14875) (`arXiv:2011.14875`,
  compiled from `SIOPT-final-arXiv.tex`), published in *SIAM Journal on Optimization* (2022), DOI
  [https://doi.org/10.1137/20m1355422](https://doi.org/10.1137/20m1355422)
- **Copyright**: Copyright © 2022 the authors (retained under the source license; no separate
  copyright notice is printed in the LaTeX source).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is and without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2011.14875.lean`,
  `Papers/arxiv-2011.14875/*.lean`, `Papers/arxiv-2011.14875/README.md`, and
  `## Formalization Notes`) is an AI-generated adapted work translating the definitions,
  theorems, proofs, and worked optimization examples of `arXiv:2011.14875` into machine-checked
  Lean 4, including explicit repairs and counterexamples for minor sign/boundary discrepancies noted
  in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Formalization Scope

- **Coverage**: Formalizes all mathematical models, reformulations, duality theorems, and worked
  examples from the compiled paper (`SIOPT-final-arXiv.tex`):
  - **Example 1**: three-arc shortest path comparison across
    $\mathcal{U}_0, \mathcal{U}_1, \mathcal{U}_2$.
  - **Sections 1.4 & 2** (Theorem 1, Corollary 1, Theorem 2, Theorem 3): conic unit-slice
    uncertainty sets, `(RC-s)`,
    the $\varepsilon$-constraint model, bilevel `(UPP)`, robust LP duality via Sion's minimax
    theorem in `EReal`, and finite mixed-integer reformulations.
  - **Section 3 & Appendix C** (Lemma 4, Theorem 5, Section 3.1.2, Theorem 6, Theorem 7):
    column-wise regret conic duality via mixed Slater–polyhedral strong duality, RLT–McCormick
    relaxations, predictability conic reformulation, and best-case perspective lifting.
  - **Section 4 & Appendix A** (Section 4, Example 4, Theorem 8): directed-incidence total
    unimodularity, exact shortest-path LP relaxations, correlated vs. uncorrelated box uncertainty,
    diamond-graph regret separation, and repaired interval max-regret LP duality for totally
    unimodular binary programs.
  - **Appendix B** (Theorem 9, Theorem 10): equality-budget
    $\Gamma$-uncertainty LP duality, McCormick max-regret upper bound, regime–multiplier
    linearization, and the tight dual-price bound $\mu^* \le \max_j (c_j / a_j)$.
  - Section 5 (empirical Gurobi benchmarks) and Appendix D (open research directions) contain no
    formal theorem statements and are outside the scope of proof formalization.

## Module Structure

| Module | Source Coverage | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-2011.14875.lean`](Papers/arxiv_2011_14875/) | Paper umbrella | Re-exports all five paper modules |
| [`Model.lean`](Papers/arxiv_2011_14875/Model.lean) | Sections 1.4 & 2 | Conic unit-slice uncertainty, `(RC-s)`, $\varepsilon$-constraint, `(UPP)`, robust LP duality (`thm_primalWorstEqualsDualBest`, `cor_characterizingRxB`), `thm_binrayRef1`, `thm_binrayRef2` |
| [`UncertaintyPreferences.lean`](Papers/arxiv_2011_14875/UncertaintyPreferences.lean) | Section 3.1 | `lem_sufficientCondforAss1` (+ strict strengthening), conic homogenization & repaired `thm_wbdCwiseRef_{primal,dual}Slater`, boundary-$x$ counterexample, RLT–McCormick bounds |
| [`PredictabilityBestCase.lean`](Papers/arxiv_2011_14875/PredictabilityBestCase.lean) | Sections 3.2–3.3 & Appendix C | `thm_predictability_constraints_iff`, `thm_predictability`, `thm_bcReformulation_feasible_iff`, `thm_bcReformulation` |
| [`NetworkFlow.lean`](Papers/arxiv_2011_14875/NetworkFlow.lean) | Section 1.2, Section 4 & Appendix A | Directed-incidence total unimodularity, exact SPP LP relaxations, repaired Theorem 8 (`intervalBinaryMaxRegret_eq_sInf_dual`), Karasan–Pinar–Yaman SPP dual, correlated box uncertainty, Examples 1 & 4 |
| [`Knapsack.lean`](Papers/arxiv_2011_14875/Knapsack.lean) | Appendix B | Equality-budget $\Gamma$-uncertainty LP duality, `thm_maxRegretforKnapsack`, `mccormick_regime_mul_iff`, `thm_boundforMu_le`, `thm_boundforMu_tight`, sharpness counterexamples |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2011_14875'
```
