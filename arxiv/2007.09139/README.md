# Implicit Fractional Differential Equations in Banach Spaces via Picard and Weakly Picard Operator Theory

Formalization in Lean 4 (`v4.36.0`) of Sutar and Kucche's paper on nonlinear implicit Caputo fractional differential equations in Banach spaces via Picard and Weakly Picard operator theory (`arXiv:2007.09139v1`).

## Formalization Notes

The following mathematical discrepancies appear in the compiled LaTeX source `main.tex` (`arXiv:2007.09139v1`, Sutar and Kucche). Each item is accompanied by an amended theorem in `Papers/arxiv_2007_09139/` and, where applicable, a compiling Lean 4 counterexample on genuine carriers in `Papers/arxiv_2007_09139/ExampleAndErrata.lean`.

### 1. Lipschitz invariance of the Picard operator in Theorem 3.2 (`main.tex:213, 281–283`)

- **Compiled statement & proof step**: Theorem 3.2 (`main.tex:213`) asserts that the unique fixed point $z^*$ of $T$ belongs to the Lipschitz ball $C_L(J, B_R)$ for the constant $L$ defined in `(3.6)`. In Step 3 of the proof (`main.tex:281–283`), the authors bound $(t_2 - t_1)^\alpha \le |t_2 - t_1|$ on $J = [0, T]$, which does not hold for $0 < \alpha < 1$ and $0 < t_2 - t_1 < 1$.
- **Counterexample (`Papers.arxiv_2007_09139.erratum_1_not_lipschitz_counterexample`)**: Take $X = \mathbb{R}$, $\alpha = 1/2$, $T = 1/4$, $x_0 = 0$, and $f(t, x, y) = \frac{1}{2}x + \frac{1}{2}$. Then $f$ satisfies hypothesis `(A1)` with $M_1 = 1$, $M_2 = 1/2$, $M_3 = 1/4$ and smallness condition `(3.4)` ($\frac{M_2}{\Gamma(\alpha+1)}T^\alpha + M_3 < 1$), yet the unique fixed point $z^*$ satisfies $z^*(t) - z^*(0) \ge \frac{1}{2\sqrt{\pi}} t^{1/2}$ on $[0, 1/4]$ and therefore lies outside $C_L([0, 1/4], B_R)$ for every $L, R \in \mathbb{R}$.
- **Formalization (`Papers/arxiv_2007_09139/ExistenceAndDependence.lean`)**: Global existence, uniqueness, and successive-approximation convergence on $C(J, X)$ hold unconditionally without requiring $M_1$-Lipschitz continuity in $t$, the smallness condition `(3.4)`, or restriction to a ball $B_R$ (`Papers.arxiv_2007_09139.existsUnique_functionalIntegralSol`, `Papers.arxiv_2007_09139.existsUnique_implicitFDESol`, `Papers.arxiv_2007_09139.tendsto_picardOperator_iterate`). Moreover, $T$ preserves the continuous closed ball $C(J, B_R)$ without $M_1$ (`Papers.arxiv_2007_09139.picardOperatorFun_mapsTo_closedBallSet`), and for all $M_1 \ge 0$ (including $M_1 > 0$) under full $(t, x, y)$-Lipschitz continuity and `(3.4)`, $T$ preserves the $\alpha$-Hölder ball $C_L^\alpha(J, B_R)$ (`Papers.arxiv_2007_09139.picardOperatorFun_mapsTo_holderBallSet`) and admits a unique fixed point with convergent iterates in $C_L^\alpha(J, B_R)$ (`Papers.arxiv_2007_09139.theorem_3_2_existence_uniqueness`).

### 2. Omitted initial-condition discrepancy in the intermediate operator bound of Theorem 3.3 (`main.tex:341–344`)

- **Compiled proof step**: The conclusion `(3.11)` of Theorem 3.3 (`main.tex:321–323`) is valid, and is proved in `Papers.arxiv_2007_09139.theorem_3_3_data_dependence`. However, the intermediate step `main.tex:341–344` in its proof states that $\|(Tz)(t) - (Sz)(t)\| \le \eta(t) \le K_\eta$ for general $x_0, y_0 \in X$, omitting the contribution $M_2 \|x_0 - y_0\|$ arising from the different initial values inside the first state argument of $f$ and $g$.
- **Counterexample (`Papers.arxiv_2007_09139.erratum_2_operator_diff_counterexample`)**: Take $X = \mathbb{R}$, $\alpha = 1/2$, $T = 1$, $f(t, x, y) = g(t, x, y) = x$ (so $\eta = 0$), $x_0 = 1$, $y_0 = 0$, and $z = 0$. Then $\|(Tz)(0) - (Sz)(0)\| = |1 - 0| = 1 > 0 = \eta(0)$.
- **Formalization (`Papers/arxiv_2007_09139/ExistenceAndDependence.lean`)**: Including the initial-value discrepancy in the state-argument difference yields `(3.11)` directly via coupled Bielecki-norm attainment (`Papers.arxiv_2007_09139.theorem_3_3_data_dependence`), while in the equal-initial-value case $x_0 = y_0$ Lemma 2.2 (`Metric.dist_fixedPoint_le_of_contractingWith`) applies directly to the Picard operators (`Papers.arxiv_2007_09139.theorem_3_3_rhs_dependence_via_picard`).

### 3. Omitted smallness condition and Lipschitz-ball restriction in Theorem 3.4 (`main.tex:385–402`)

- **Compiled statement & proof step**: Theorem 3.4 (`main.tex:385–386`) assumes only hypothesis `(A1)` and $f(0, x, x) = x$ for all $x \in X$ (omitting the smallness condition `(3.4)`), and asserts that the free operator $T_*$ maps $C_L(J, B_R)$ into itself for some $L, R > 0$ and that the solution set $\mathcal{S} \subset C_L(J, B_R)$ satisfies $\mathrm{card}\,\mathcal{S} = \mathrm{card}\,B_R$. Without `(3.4)`, $T_*$ need not preserve $C_L(J, B_R)$ or $C(J, B_R)$; moreover, even when `(3.4)` holds, nontrivial solutions behave like $a E_\alpha(t^\alpha)$ (which is not Lipschitz at $t = 0$), so $\mathcal{S} \cap C_L(J, B_R) = \{0\}$.
- **Counterexample (`Papers.arxiv_2007_09139.erratum_3_weakly_picard_ball_counterexample`)**: Take $X = \mathbb{R}$, $\alpha = 1/2$, $T = 4$, and $f(t, x, y) = \frac{1}{2}x + \frac{1}{2}y$ (so $f(0, x, x) = x$ and $M_1 = 1$, $M_2 = M_3 = 1/2$). For every $L \ge 0$ and $R > 0$, $T_*(C_L([0, 4], B_R)) \not\subseteq C_L([0, 4], B_R)$ and $\mathcal{S} \cap C_L([0, 4], B_R) = \{0\}$, which has cardinality $1 \ne \mathrm{card}\,B_R$.
- **Formalization (`Papers/arxiv_2007_09139/WeaklyPicardDependence.lean`)**: On the global Bielecki space $C([0, T], X)$ (without any Lipschitz or smallness restriction), $T_*$ is a weakly Picard operator and $\mathrm{card}\,\mathcal{S} = \mathrm{card}\,X$ (`Papers.arxiv_2007_09139.theorem_4_1_card_eq_space`); moreover, without requiring `(3.4)` or a Lipschitz bound, for every sufficiently large radius $R \ge R_0$ the closed-ball intersection $\mathcal{S} \cap C([0, T], B_R)$ is nonempty and satisfies $\mathrm{card}(\mathcal{S} \cap C([0, T], B_R)) = \mathrm{card}\,B_R$ (`Papers.arxiv_2007_09139.theorem_4_1_card_inter_closedBallSet`).

### 4. Global Bielecki-space domain and notation typos in Theorem 3.5 (`main.tex:411, 414–484`)

- **Compiled statement & equations**: Theorem 3.5 (`main.tex:414–484`) states the Pompeiu–Hausdorff bound `(3.19)` on the Lipschitz-ball intersection $C_{L^*}(J, B_{R^*})$, which is neither invariant nor valid for fractional solutions in general (as documented in Note 3 above). In addition, `(3.18)` (`main.tex:411`) writes $\tilde{z}(0)$ instead of $z(0)$ (whereas `(3.15)`, `(3.17)`, and the proof at `main.tex:466–468` all use $z(0)$), and `main.tex:420` cites `(3.15)` and `(3.17)` for the two solution sets rather than pairing `(3.14)–(3.15)` with `(3.17)–(3.18)`.
- **Formalization (`Papers/arxiv_2007_09139/WeaklyPicardDependence.lean`)**: `Papers.arxiv_2007_09139.theorem_4_2_hausdorffEDist_le` and `Papers.arxiv_2007_09139.theorem_4_2_hausdorffDist_le` remove the Lipschitz-ball restriction $C_{L^*}(J, B_{R^*})$, formulate the bound on the global Bielecki-space solution sets `freeSolutionSetBielecki` (using $z(0)$ consistently in both problems and allowing $K \ge 0$), and establish the exact Pompeiu–Hausdorff estimate `(3.19)` in both extended (`hausdorffEDist`) and real (`hausdorffDist`) metrics.

### 5. Solution-set equality phrasing in Remark 3.6 (`main.tex:485–486`)

- **Compiled remark**: Remark 3.6 (`main.tex:485–486`) states that when $K = 0$, "$f = g$, and we obtain uniqueness of the solution." Because the free-initial-value problem `(3.14)–(3.15)` admits one solution per initial value $z(0) \in X$ ($\mathrm{card}\,\mathcal{S} = \mathrm{card}\,X$), its solution is not unique in general; rather, the two solution sets coincide.
- **Formalization (`Papers/arxiv_2007_09139/WeaklyPicardDependence.lean`)**: `Papers.arxiv_2007_09139.theorem_4_2_remark_zero` formalizes the $K = 0$ case as $f = g$, equality of the full solution sets `freeSolutionSet hα0 hT f = freeSolutionSet hα0 hT g`, and zero Pompeiu–Hausdorff extended distance between `freeSolutionSetBielecki hα0 hθ hT f` and `freeSolutionSetBielecki hα0 hθ hT g`.

### 6. Section 4 worked-example inequalities and second-example right-hand side (`main.tex:497–498, 510–519`)

- **Compiled steps**:
  1. In `main.tex:497–498`, the verification that $f(t, x, y) = \frac{\sqrt{\pi}}{4} - \frac{1}{2}t^{1/2} + \frac{1}{2}(x + |y|)$ satisfies `(A1)` with $M_1 = 1/2$ uses the inequality $\frac{1}{2}|t_1^{1/2} - t_2^{1/2}| \le \frac{1}{2}|t_1 - t_2|$ on $[0, 0.5]$, which fails near $t_1 = 0$ because $t \mapsto t^{1/2}$ is $1/2$-Hölder rather than globally Lipschitz on $[0, 0.5]$. Because Theorems 3.2 and 3.3 only require joint continuity in $(t, x, y)$ and Lipschitz continuity in $(x, y)$, the example's well-posedness and data-dependence conclusions remain valid (`example_4_1_exact_solution` and `example_4_data_dependence_bound`).
  2. In `main.tex:510–519`, the second problem specifies $g(t, x, y) = \frac{1}{2}t^{1/2} + \frac{1}{2}(x + |y|)$ with $x(0) = 1 - \sqrt{\pi}/2$ and states that $y^*(t) = t^{1/2} + E_{1/2}(t^{1/2}) - \sqrt{\pi}/2$ is its exact solution. Since ${}^C D_{0^+}^{1/2} y^*(t) = z^*(t) = \sqrt{\pi}/2 + E_{1/2}(t^{1/2})$, one has $g(t, y^*(t), z^*(t)) = t^{1/2} + E_{1/2}(t^{1/2}) \ne z^*(t)$ (for example at $t = 1/4$ or $t = 1/2$).
- **Counterexamples & repair (`Papers/arxiv_2007_09139/ExampleAndErrata.lean`)**:
  - `Papers.arxiv_2007_09139.erratum_4a_sqrt_not_lipschitz` proves $\frac{1}{2}|0^{1/2} - (1/4)^{1/2}| = 1/4 > 1/8 = \frac{1}{2}|0 - 1/4|$ on $[0, 1/2]$.
  - `Papers.arxiv_2007_09139.erratum_4b_example_g_mismatch` proves that $y^*$ is not a solution for $g$.
  - `Papers.arxiv_2007_09139.example_4_2_corrected_exact_solution` proves that replacing the leading term $\frac{1}{2}t^{1/2}$ in $g$ by $\frac{\sqrt{\pi}}{2} - \frac{1}{2}t^{1/2}$ makes $y^*$ the unique exact solution with $\|x^* - y^*\|_B = \sqrt{\pi}/2$.

## Source & Attribution

- **Title**: *Implicit Fractional Differential Equations in Banach Spaces via Picard and Weakly Picard Operator Theory*
- **Author(s)**: Sagar T. Sutar, Kishor D. Kucche
- **Copyright**: Copyright © 2020 Sagar T. Sutar, Kishor D. Kucche (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.09139 (`arXiv:2007.09139v1`); arXiv math.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Target source**: `main.tex` (`arXiv:2007.09139v1`, submitted 2020-07-17).
- **Axioms**: Every theorem, lemma, proposition, worked example, and counterexample in `Papers.arxiv_2007_09139` and `PaperLib.Topology.FixedPoint.PicardOperator` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.
- **Canonical carriers**: Fractional integrals and Caputo derivatives are built on `MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.riemannLiouvilleDeriv`, `Real.mittagLeffler`, and `Real.mittagLefflerOne` (`PaperLib`), continuous function spaces `C(Set.Icc (0 : ℝ) T, E)` (`Mathlib`), contraction mappings `ContractingWith` (`Mathlib`), and Pompeiu–Hausdorff distances `Metric.hausdorffEDist` / `Metric.hausdorffDist` (`Mathlib`).

## Module Map

- **`PaperLib/Topology/FixedPoint/PicardOperator.lean`** (reusable fixed-point library):
  - `Metric.IsPicardOperator`, `Metric.IsWeaklyPicardOperator`, `Metric.weaklyPicardLimit`, `Metric.IsOrbitallyContinuous` (Definitions 2.1–2.4).
  - `Metric.isPicardOperator_of_contractingWith` (Banach contraction principle on nonempty complete metric spaces).
  - `Metric.isWeaklyPicardOperator_iff_exists_partition` (Lemma 2.1: invariant-partition characterization of weakly Picard operators).
  - `Metric.dist_fixedPoint_le_of_contractingWith_complete` (Lemma 2.2: data dependence for Picard operators).
  - `Metric.isWeaklyPicardOperator_of_dist_iterate_two_le`, `Metric.hausdorffEDist_fixedPoints_le_of_dist_iterate_two_le`, `Metric.hausdorffDist_fixedPoints_le_of_dist_iterate_two_le` (Lemma 2.3: Rus's theorem on weakly Picard operators and Pompeiu–Hausdorff fixed-point distance).
- **`Papers/arxiv_2007_09139/BieleckiSpace.lean`**:
  - Mittag-Leffler weight $w_{\alpha,\theta}(t) = E_\alpha(\theta t^\alpha)$ (`mittagLefflerWeight`) and its fractional integral identity $I_{0^+}^\alpha E_\alpha(\theta t^\alpha) = \theta^{-1}(E_\alpha(\theta t^\alpha) - 1)$ (`riemannLiouvilleIntegral_mittagLefflerWeight`).
  - Bielecki norm `bieleckiNorm` and Banach space `BieleckiSpace α θ T hα hθ E` isomorphic to `C([0, T], E)`.
  - Riemann–Liouville integral operator `rlIntegralMap` on `C([0, T], E)` and Bielecki-norm estimates (`norm_rlIntegralMap_le_bieleckiNorm`, `norm_rlIntegralMap_le_bieleckiNorm_mul_rpow`).
  - Closed subsets `closedBallSet` ($C(J, B_R)$), `lipschitzSet` ($C_L(J, E)$), `lipschitzBallSet` ($C_L(J, B_R)$), and `holderBallSet` ($C_L^\alpha(J, B_R)$).
- **`Papers/arxiv_2007_09139/ExistenceAndDependence.lean`**:
  - `regCaputoDeriv`, `IsFunctionalIntegralSol`, `integralReconstruction`, and `IsImplicitFDESol`.
  - `ivp_iff_integralEq` and `integralEq_of_caputoDeriv_sol` (Lemma 3.1: equivalence between the implicit Caputo IVP and the functional integral equation).
  - `picardOperatorFun`, `picardOperator`, `picardOperator_contractingWith`, `existsUnique_functionalIntegralSol`, `existsUnique_implicitFDESol`, and `theorem_3_2_existence_uniqueness` (Theorem 3.2: existence, uniqueness, and successive approximation on $C(J, E)$, $C(J, B_R)$, and $C_L^\alpha(J, B_R)$).
  - `theorem_3_3_data_dependence`, `theorem_3_3_picard_dependence`, `theorem_3_3_rhs_dependence_via_picard`, `theorem_3_3_initial_dependence`, `theorem_3_3_rhs_dependence`, and `theorem_3_3_uniqueness` (Theorem 3.3 and Remark (1)–(4)).
  - `theorem_3_2_and_3_3_nonvacuity_witness`.
- **`Papers/arxiv_2007_09139/WeaklyPicardDependence.lean`**:
  - `freeOperatorFun`, `freeOperator`, `freeReconstruction`, `freeFixedPoints`, `freeSolutionSet`, `freeSolutionSetBielecki`, and `fiberBielecki`.
  - `freeOperator_isWeaklyPicardOperator`, `freeSolutionEquiv`, `theorem_4_1_card_eq_space`, and `theorem_4_1_card_inter_closedBallSet` (Theorem 3.4: weakly Picard property of $T_*$ and cardinality of the solution set $\mathcal{S}$).
  - `theorem_4_2_hausdorffEDist_le`, `theorem_4_2_hausdorffDist_le`, and `theorem_4_2_remark_zero` (Theorem 3.5 and Remark 3.6: global Bielecki-space Pompeiu–Hausdorff data dependence and $K = 0$ solution-set equality).
  - `theorem_4_1_and_4_2_nonvacuity_witness`.
- **`Papers/arxiv_2007_09139/ExampleAndErrata.lean`**:
  - `example_4_1_exact_solution`, `example_4_2_corrected_exact_solution`, and `example_4_data_dependence_bound` (Section 4 worked examples on $[0, 1/2]$).
  - `erratum_1_not_lipschitz_counterexample`, `erratum_2_operator_diff_counterexample`, `erratum_3_weakly_picard_ball_counterexample`, `erratum_4a_sqrt_not_lipschitz`, and `erratum_4b_example_g_mismatch` (compiling counterexamples on genuine carriers for the source discrepancies documented in `## Formalization Notes`).
