# Balanced flows for transshipment problems (`arXiv:2011.05481v1`)

Lean 4 formalization of Vladimir Gurvich, *Balanced flows for transshipment problems*,
`arXiv:2011.05481v1` (submitted 2020-11-10, https://arxiv.org/abs/2011.05481v1).

## Scope

All definitions, constructions, propositions, theorems, and corollaries of `arXiv:2011.05481v1`
are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, and
`Quot.sound`), with zero custom axioms or unproved external hypotheses:

- **Section 1 (Lexmin Linear Programming)**: Ratio vectors, level-set sizes $L(z, \mathbf{x})$,
  the strict lexmin relation $\mathbf{x} \prec \mathbf{y}$, Proposition 1 (permutation equivalence
  of incomparable vectors and strict midpoint dominance), and Corollary 1 (uniqueness of the
  lexmin-minimal vector on any convex subset of $\mathbb{R}_{\ge 0}^m$, together with existence
  and uniqueness on any nonempty closed convex subset of $\mathbb{R}_{\ge 0}^m$).
- **Section 2 (Lexmin Transshipment Problems)**: Directed multigraph transshipment problems
  $(G, d, \lambda)$ built on `TauCeti.Assignment`, vertex-edge incidence matrix formulation
  $A_G x = d$, weakly feasible, feasible (`TauCeti.ExcessFlow`), and balanced flows
  (`IsBalancedFlow`), proper cuts, cut deficiencies $d_C$, capacities $\lambda_C$, ratios
  $r_C = d_C / \lambda_C$, and fatal and deficient cuts.
- **Section 3 (Gale–Hoffman Criterion)**: Two-pole network reduction $(G, d, \lambda; s, t)$ via
  `TauCeti.AuxTerminalHom`, exact cut-capacity identity $\lambda'_{C'} = D + (\lambda_C - d_C)$,
  Proposition 2 (weak solvability iff no fatal cut), and Theorem 1 (Gale–Hoffman solvability iff no
  deficient cut, plus maximum-deficiency cut extraction when unsolvable).
- **Section 4 (Parametric Scaling, Critical Cuts, and Constructive Balanced Flow)**: Invariance of
  fatal cuts under capacity scaling (`IsFatalCut.const_mul`), fatal-cut detection at scale
  $M = D / \min_{e \in E} \lambda_e$, minmax ratio $r^0$ (`minmaxRatio`), minmax flows, critical
  cuts, Corollary 2 (solvability of $(G, d, z \lambda)$ iff $z \ge r^0$), Corollary 3
  ($r_{C^0} = \max_C r_C = r^0$), Proposition 3 (uniform loading $x_e = r^0 \lambda_e$ on critical
  cuts), Proposition 4 (ratio monotonicity $r^1 \le r^0$, with equality when another critical cut
  has an uneliminated arc), the iterative critical-cut elimination construction `balancedFlow`,
  Corollary 4 (constructive existence and uniqueness of the balanced / lexmin-minimal weakly
  feasible flow for every weakly solvable problem), and iteration invariance across critical-cut
  reductions.
- **Section 5 (Related Works)**: Symmetric digraphs (`IsSymmetricDigraph`) and cut-capacity
  symmetry $\lambda_{\overline{C}} = \lambda_C$. The closing bibliographic subsection on networks
  with monomial conductance (`main.tex`, lines 910–930) surveys prior papers without stating new
  mathematical claims.

Three minor hypothesis and proof-step discrepancies in `arXiv:2011.05481v1` (closedness and
nonemptiness in Section 1 Corollary 1, reverse cut flow in the proof of Section 4 Proposition 3,
and perturbation size for two-pole critical-cut selection) are documented with concrete
counterexamples and adjusted formulations in `## Formalization Notes` and
[`Sharpness.lean`](Papers/arxiv_2011_05481/Sharpness.lean).

## Module Map

### General Multiobjective Optimization Library (`PaperLib`)

- `PaperLib/Optimization/Multiobjective/LexminOrder.lean`:
  Weighted ratio vectors `Optimization.ratioVec`, level-set counting function
  `Optimization.levelSetSize`, strict lexmin order `Optimization.LexminLt`, strict partial order
  instance, permutation characterization of indifference, strict midpoint dominance on convex
  domains, and coordinate-fixing subtype invariance.
- `PaperLib/Optimization/Multiobjective/LexminAttainment.lean`:
  Sorted order-statistic representation `PaperLib.Optimization.kthLargestRatio`, lexicographic
  equivalence of `Optimization.LexminLt`, `PaperLib.Optimization.IsLexminMin`, uniqueness on convex
  sets, and existence and uniqueness on nonempty closed convex subsets of the nonnegative orthant.

### Paper Formalization (`Papers/arxiv_2011_05481`)

All paper modules live in `namespace Papers.arxiv_2011_05481`:

- [`Defs.lean`](Papers/arxiv_2011_05481/Defs.lean): Section 2 definitions (`TransshipmentProblem`,
  `incMatrix`, `IsWeaklyFeasible`, `IsFeasible`, `ProperCut`, `cutDeficiency`, `cutCapacity`,
  `cutFlow`, `cutRatio`, `IsFatalCut`, `IsDeficientCut`) and flow-cut conservation identities.
- [`LexminFlow.lean`](Papers/arxiv_2011_05481/LexminFlow.lean): Section 1 Proposition 1
  (`proposition_1_perm_and_midpoint`), minimality equivalence on convex sets
  (`isLexminMin_iff_forall_not_lexminLt`), Corollary 1 (`corollary_1_unique_lexmin`,
  `existsUnique_isLexminMin_weaklyFeasibleSet`), and specialization to `weaklyFeasibleSet`.
- [`GaleHoffman.lean`](Papers/arxiv_2011_05481/GaleHoffman.lean): Section 3 two-pole network
  reduction (`TwoPoleHom`, `twoPoleCap`, `twoPoleCutCap`, `twoPoleMinCutCap`) and Theorem 1
  (`gale_hoffman_criterion`, `TransshipmentProblem.isFeasible_iff_no_deficient_cut`).
- [`WeakSolvability.lean`](Papers/arxiv_2011_05481/WeakSolvability.lean): Section 3 Proposition 2
  (`weakly_solvable_iff_no_fatal_cut`), Section 4 fatal-cut scaling invariance and test at $z = M$
  (`IsFatalCut.const_mul`, `exists_isFatalCut_iff_twoPoleMinCutCap_lt`), and Section 5 symmetric
  digraphs (`IsSymmetricDigraph`, `cutCapacity_flip_of_isSymmetricDigraph`).
- [`MinmaxFlow.lean`](Papers/arxiv_2011_05481/MinmaxFlow.lean): Section 4 minmax ratio
  (`minmaxRatio`, `maxFlowRatio`, `isMinmaxFlow`), critical cuts (`IsCriticalCut`, `maxCutRatio`),
  Corollary 2 (`corollary_4_1_solvable_scaled_iff_minmaxRatio_le`), and Corollary 3
  (`corollary_4_2_criticalCut_eq_minmaxRatio`).
- [`CutReduction.lean`](Papers/arxiv_2011_05481/CutReduction.lean): Section 4 Proposition 3
  (uniform critical-cut loading: `proposition_4_3_uniform_load_critical_cut`,
  `proposition_4_3_uniform_load_minmaxRatio`), critical-cut arc deletion and demand adjustment
  (`CutDeletedHom`, `reducedProblem`), and Proposition 4 (ratio monotonicity:
  `proposition_4_4_critical_ratio_monotone`).
- [`BalancedFlow.lean`](Papers/arxiv_2011_05481/BalancedFlow.lean): Section 2 balanced-flow
  predicate (`IsBalancedFlow`, `isBalancedFlow_iff_isLexminMin`), Section 4 constructive iterative
  algorithm (`balancedFlow`), Corollary 4 (`corollary_4_3_existsUnique_isBalancedFlow`,
  `corollary_4_3_unique_balanced_flow`), and reduction invariance
  (`cutRestrictFlow_balancedFlow_eq_balancedFlow_reducedProblem`).
- [`Sharpness.lean`](Papers/arxiv_2011_05481/Sharpness.lean): Intended-domain 3-vertex
  transshipment benchmark (`benchmarkProblem_joint_nonvacuity`), compiling counterexamples for the
  items in `## Formalization Notes`, symmetric digraph witness, and sharp $\epsilon$-perturbation
  critical-cut selection theorems (`twoPoleMinCut_isCriticalCut_of_sub_eps`,
  `exists_eps_twoPoleMinCut_isCriticalCut`, `twoPoleMinCut_isCriticalCut_of_int`).

## Formalization Notes

The notes below record three mathematical discrepancies identified in the compiled LaTeX source
`main.tex` of Vladimir Gurvich, *Balanced flows for transshipment
problems* (`arXiv:2011.05481v1`), together with their concrete counterexamples and repairs in
`Papers/arxiv_2011_05481/`.

---

### 1. Closedness and Nonemptiness in Section 1, Corollary 1 (`main.tex`, lines 302–305)

- **Source statement**: After introducing $K \subseteq \mathbb{R}_{\ge 0}^m$ in the opening
  discussion as a convex polyhedral region (`main.tex`, line 263), Section 1, Corollary 1
  (`main.tex`, lines 302–305) states: *"For every convex set $K \subseteq \mathbb{R}_{\ge}^m$ and
  positive threshold vector $\lambda \in \mathbb{R}_{> 0}^m$ there exists a unique vector
  $\mathbf{x}^* \in K$ such that $\mathbf{x}^* \prec \mathbf{y}$ for all $\mathbf{y} \in K$,
  $\mathbf{y} \neq \mathbf{x}^*$."*
- **Observation**: Uniqueness holds for arbitrary convex sets $K$ without nonemptiness or
  closedness by Proposition 1 (`PaperLib.Optimization.IsLexminMin.unique` and
  `Papers.arxiv_2011_05481.isLexminMin_iff_forall_not_lexminLt`), whereas existence requires $K$
  to be nonempty and closed:
  - For $K = \emptyset \subseteq \mathbb{R}_{\ge 0}^2$ and $\lambda = (1, 2)$, $K$ is closed,
    convex, and contained in $\mathbb{R}_{\ge 0}^2$, yet no $\mathbf{x}^* \in K$ exists
    (`Papers.arxiv_2011_05481.corollary_1_counterexample_empty_fin2` in `Sharpness.lean`).
  - For the nonempty open box $K = (1, 2) \times (1, 2) \subseteq \mathbb{R}_{\ge 0}^2$ and
    $\lambda = (1, 2)$, $K$ is nonempty, convex, and contained in $\mathbb{R}_{\ge 0}^2$, yet for
    every $\mathbf{x} \in K$ the point $\mathbf{y} = (\frac{1 + x_0}{2}, \frac{1 + x_1}{2}) \in K$
    satisfies $y_i / \lambda_i < x_i / \lambda_i$ for each $i$, ruling out $\mathbf{x} \prec \mathbf{y}$
    (`Papers.arxiv_2011_05481.corollary_1_counterexample_nonclosed_fin2` in `Sharpness.lean`).
- **Formalization**: Existence and uniqueness hold whenever $K \subseteq \mathbb{R}_{\ge 0}^m$ is
  nonempty, closed, and convex (`Papers.arxiv_2011_05481.corollary_1_unique_lexmin` in
  `LexminFlow.lean` and `PaperLib.Optimization.existsUnique_isLexminMin` in
  `PaperLib/Optimization/Multiobjective/LexminAttainment.lean`, specialized to weakly feasible
  transshipment flows in `Papers.arxiv_2011_05481.existsUnique_isLexminMin_weaklyFeasibleSet` in
  `LexminFlow.lean`, where `weaklyFeasibleSet` is closed and convex unconditionally and nonempty iff
  the transshipment problem is weakly solvable).

---

### 2. Reverse Cut Flow in the Proof of Proposition 3 (`main.tex`, lines 738–739)

- **Source step**: In the proof of Section 4, Proposition 3 (`main.tex`, lines 724–745), lines
  738–739 assert: *"Equality $x_C = d_C$ must hold for any weakly feasible flow and cut $C$, in
  particular, for a critical cut $C^0$."*
- **Observation**: Summing the flow-balance equations over $V'$ for a proper cut $C = (V', V'')$
  and a weakly feasible flow $x \ge 0$ yields $x_C - x_{\overline{C}} = d_C$, where
  $x_{\overline{C}}$ is the total flow on arcs from $V''$ back to $V'$
  (`Papers.arxiv_2011_05481.cutFlow_sub_flip_eq_cutDeficiency` in `Defs.lean`). When a weakly
  feasible flow sends positive circulation across $C$ in both directions, $x_C > d_C$: on the
  3-vertex transshipment problem `benchmarkProblem` ($d = (10, -3, -7)$) with proper cut
  $C = (\{0\}, \{1, 2\})$, the weakly feasible flow `benchmarkCirculatingFlow` satisfies
  $x_C = 11 \neq 10 = d_C$ (`Papers.arxiv_2011_05481.counterexample_cutFlow_ne_cutDeficiency` in
  `Sharpness.lean`).
- **Formalization**: No additional hypothesis is needed in Proposition 3 itself. For any weakly
  feasible minmax flow $x$ and any critical cut $C^0$, the inequality $d_{C^0} \le x_{C^0}$
  (`cutDeficiency_le_cutFlow`) combined with the edgewise bound $x_e \le r^0 \lambda_e$ across
  $e \in E_{C^0}$ and $r^0 \lambda_{C^0} = d_{C^0}$ sandwiches $d_{C^0} \le x_{C^0} \le d_{C^0}$,
  which forces $x_{C^0} = d_{C^0}$
  (`Papers.arxiv_2011_05481.cutFlow_eq_cutDeficiency_of_isMinmaxFlow_of_isCriticalCut`),
  $x_{\overline{C^0}} = 0$
  (`Papers.arxiv_2011_05481.cutFlow_flip_eq_zero_of_isMinmaxFlow_of_isCriticalCut`), and uniform
  loading $x_e = r^0 \lambda_e$ on every $e \in E_{C^0}$
  (`Papers.arxiv_2011_05481.proposition_4_3_uniform_load_critical_cut` and
  `Papers.arxiv_2011_05481.proposition_4_3_uniform_load_minmaxRatio` in `CutReduction.lean`).

---

### 3. Perturbation Step Size $z = r^0 - 1/M$ for Critical-Cut Selection (`main.tex`, lines 760–764 and 828)

- **Source statement**: With $M = D / \min_{e \in E} \lambda_e$ (`main.tex`, line 649), lines
  760–764 state: *"Consider problem $(G, d, z \lambda)$ with $z = r^0 - 1/M$ and apply a max-flow
  algorithm to the corresponding two-pole problem. We obtain a cut $C^0$ that is critical for
  $(G, d, z \lambda)$ and for $(G, d, \lambda)$, too."* Line 828 repeats the same parameter choice
  $z = r^0 - 1/M$ after eliminating $E_{C^0}$.
- **Observation**: In the two-pole network for $(G, d, z \lambda)$, a minimum $s$-$t$ cut minimizes
  $D + (z \lambda_C - d_C)$ and therefore maximizes the linear deficiency $d_C - z \lambda_C =
  \lambda_C (r_C - z)$ rather than the ratio $r_C = d_C / \lambda_C$ (compare the remark in
  Section 3, lines 627–628). When $\epsilon = 1/M$ exceeds the ratio gap $r^0 - r_C$ to a
  suboptimal cut $C$ of sufficiently larger capacity, $C$ achieves strictly larger deficiency
  $d_C - z \lambda_C$ than the critical cut:
  - On `benchmarkProblem` ($V = \{0, 1, 2\}$, integer demands $d = (10, -3, -7)$, integer
    capacities $\lambda_{01} = 27$, $\lambda_{02} = 60$, $\lambda_{10} = \lambda_{20} = 1$), we
    have $D = 10$, $\min_e \lambda_e = 1$, $M = 10$, and $r^0 = 7/60$ attained uniquely at
    $C^* = (\{0, 1\}, \{2\})$ ($d_{C^*} = 7, \lambda_{C^*} = 60$). At $z = r^0 - 1/M = 1/60 > 0$,
    the unique minimum $s$-$t$ cut of the two-pole network has capacity $29/20 < 4$ and projects to
    $C = (\{0\}, \{1, 2\})$ with ratio $r_C = 10/87 < 7/60 = r^0$, which is critical neither for
    $(G, d, \lambda)$ nor for $(G, d, z \lambda)$
    (`Papers.arxiv_2011_05481.counterexample_perturbation_one_div_M` in `Sharpness.lean`).
- **Formalization**: As noted qualitatively in `main.tex`, lines 756–758, replacing $1/M$ by a
  sufficiently small positive $\epsilon$ restores critical-cut selection:
  - Whenever $0 < \epsilon$ does not exceed any positive cut-ratio gap $r^0 - r_C$ on
    positive-capacity cuts (so $d_C - (r^0 - \epsilon) \lambda_C \le 0$ on every non-critical cut,
    in particular for all $0 < \epsilon < \delta$ for a positive threshold $\delta$), every minimum
    $s$-$t$ cut of $(G, d, (r^0 - \epsilon) \lambda; s, t)$ projects to a critical cut of
    $(G, d, \lambda)$ (`Papers.arxiv_2011_05481.twoPoleMinCut_isCriticalCut_of_sub_eps`
    and `Papers.arxiv_2011_05481.exists_eps_twoPoleMinCut_isCriticalCut` in `Sharpness.lean`).
  - For integer demands $d : V \to \mathbb{Z}$ (not identically zero) and positive integer
    capacities $\lambda : E \to \mathbb{N}_{\ge 1}$, any two distinct cut ratios differ by at least
    $1 / (\lambda_C \lambda_{C'}) \ge 1 / (\sum_{e \in E} \lambda_e)^2$; taking the explicit
    polynomial-bit perturbation $\epsilon = 1 / (\sum_{e \in E} \lambda_e)^2$ guarantees
    $z = r^0 - \epsilon \ge 0$ and ensures that every two-pole minimum cut at $(G, d, z \lambda)$
    projects to a critical cut of $(G, d, \lambda)$
    (`Papers.arxiv_2011_05481.twoPoleMinCut_isCriticalCut_of_int` in `Sharpness.lean`).

## Source & Attribution

- **Title**: *Balanced flows for transshipment problems*
- **Author(s)**: Vladimir Gurvich
- **Copyright**: Copyright © 2020 Vladimir Gurvich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.05481v1 (`arXiv:2011.05481v1`); arXiv `math.CO` (submitted 2020-11-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by or affiliation with the original author or copyright holders is implied.
