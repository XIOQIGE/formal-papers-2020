# A Note on the Finite Convergence of Alternating Projections (`arXiv:2008.06314v1`)

Lean 4 formalization of Hoa T. Bui, Ryan Loxton, and Asghar Moeini, *A Note on the Finite Convergence of Alternating Projections* (`arXiv:2008.06314v1`, `APM_Hv9.tex`).

## Formalization Notes

The following notes record statement discrepancies observed when formalizing `APM_Hv9.tex` (`arXiv:2008.06314v1`).

### 1. Open Ball vs. Closed Ball in Theorem 2 (Eq. (1)) and Condition 2

- **Source location**: `APM_Hv9.tex`, Theorem 2 and eq. (1) (lines 220–227) and Condition 2 (lines 714–722), in `arXiv:2008.06314v1`.
- **Note**:
  1. In Theorem 2 (eq. (1), `APM_Hv9.tex:220-227`), the hypothesis is stated as
     $$\inf\left\{d\left(\frac{b-x}{\|b-x\|}, N_A(x)\right) : x \in B_\rho(b) \cap B_\delta(a) \cap A\right\} \ge \alpha,$$
     using the open ball $B_\rho(b)$ with $\rho = \|a - b\|$, whereas the cited source (Drusvyatskiy, Ioffe, and Lewis 2015, Theorem 5.2) takes the intersection with the closed ball $\overline{B}_\rho(b)$. When $a \in P_A(b)$ (so $d(b, A) = \|a - b\| = \rho$), no point of $A$ lies strictly closer than $\rho$ to $b$, so $B_\rho(b) \cap A = \emptyset$. Consequently, $B_\rho(b) \cap B_\delta(a) \cap A = \emptyset$, making the infimum vacuous ($\inf \emptyset = +\infty$, or `0` in Lean's `sInf` convention), while $d(b, A) = \rho > \rho - \alpha \delta$ for all $\alpha, \delta > 0$.
  2. Similarly, Condition 2 (`APM_Hv9.tex:714-722`) takes the infimum over $z \in A \cap B_\rho(y) \cap B_\delta(x)$ with $\rho = \|x - y\|$ (the open ball around $y$ rather than the closed ball $\overline{B}_\rho(y)$), which leaves the index set empty whenever $x \in P_A(y)$ and allows oscillating alternating-projection sequences to satisfy the open-ball condition vacuously.
- **Formal counterexample and amended statements**:
  - **Counterexample (`DecreaseAndConvex.lean`)**: `Papers.arxiv_2008_06314.distance_decrease_open_ball_counterexample` constructs $A = (-\infty, 0] \subseteq \mathbb{R}$, $a = 0 \in A$, $b = 1 \notin A$, $\rho = \|a - b\| = 1$, $\alpha = 1/2$, and $\delta = 1$, proving `Metric.ball b ρ ∩ Metric.ball a δ ∩ A = ∅` and `Metric.infDist b A > ‖a - b‖ - α * δ`.
  - **Amended statements (`DecreaseAndConvex.lean`)**: `Papers.arxiv_2008_06314.distance_decrease` replaces `Metric.ball b ρ` by `Metric.closedBall b ρ` (so $a \in \overline{B}_\rho(b) \cap B_\delta(a) \cap A$ is always inhabited and the contradiction in the proof closes at $x_1 \in \overline{B}_\rho(b)$), and `Papers.arxiv_2008_06314.SatisfiesCondition2` correspondingly uses `Metric.closedBall y ‖x - y‖`.

### 2. Single-Generator Formula in Eq. (19) vs. Active-Cone Infimum in Section 4 (Proposition 17, Corollary 18, Remark 19(ii), and LP One-Step Optimality)

- **Source location**: `APM_Hv9.tex`, Section 4, Proposition 17 and eq. (19) (lines 820–878), Corollary 18 (lines 880–902), Remark 19(ii) (lines 907–913), and the linear programming one-step optimality result (lines 915–923), in `arXiv:2008.06314v1`.
- **Note**:
  1. In Proposition 17 (`APM_Hv9.tex:826-831`), eq. (19) defines the polyhedral transversality parameter via individual generators $a_i$ of $B = \{x \in \mathbb{R}^n : \mathbb{A}x \le b\}$:
     $$\alpha_{(19)} := \frac{1}{2} \min\left\{1,\ \min_{\substack{i=1,\ldots,m;\\ \langle a_i, c \rangle > -\|a_i\|\|c\|}} d\left(\frac{a_i}{\|a_i\|}, \mathbb{R}_+(-c)\right)\right\},$$
     and the proof (`APM_Hv9.tex:853-856`) identifies the infimum of $d(v/\|v\|, \mathbb{R}_+(-c))$ over nonzero vectors $v \in S := \mathrm{cone}\{a_i : \langle a_i, c \rangle > -\|a_i\|\|c\|\}$ with the minimum over the single generators $a_i$.
  2. In dimension $n \ge 3$, a nonnegative linear combination of generators $a_i$ satisfying $\langle a_i, c \rangle > -\|a_i\|\|c\|$ can align arbitrarily closely with (or coincide with) the ray $\mathbb{R}_+(-c)$ even while every individual generator $a_i$ remains bounded away from $\mathbb{R}_+(-c)$. Consequently, eq. (19) does not suffice in general for Proposition 17 (Condition 2 with $\beta = 0$) or Corollary 18's convergence bounds.
  3. Specifically, in $\mathbb{R}^3$ with $c = (0, 0, 1)$, $M = 0$, $a_1 = (1, 1/100, -1)$, $a_2 = (-1, 1/100, -1)$, $a_3 = (0, 0, -1)$, and $b = (-1, -1, -1)$, we have $A \cap B = \emptyset$ and $d(A, B) = 1$. Since $a_3 = -c$ is excluded from eq. (19) while $a_1, a_2$ each satisfy $d(a_i/\|a_i\|, \mathbb{R}_+(-c)) > 1/\sqrt{2}$, eq. (19) gives $\alpha_{(19)} > 1/(2\sqrt{2})$. Yet $a_1 + a_2 = (0, 1/50, -2) \in N_B(y)$ for $x_0 = (0, 10 + 11/1000, 0) \in A \setminus B$ and $y = (0, 10, 11/10) \in P_B(x_0)$, where $d(y, A) = 11/10 > 1 = d(A, B)$, $z = (0, 10, 0) \in A \cap \overline{B}_{\|x_0 - y\|}(y) \cap B_{\alpha_{(19)}\|x_0 - y\|}(x_0)$ has $d((y - z)/\|y - z\|, N_A(z)) = 0 < \alpha_{(19)}$ (refuting Proposition 17 for $\alpha_{(19)}$), and $d(x_0, B) < d(A, B)/(1 - \alpha_{(19)}^2)$ despite $d(y, A) \ne d(A, B)$ (refuting Corollary 18's one-step bound for $\alpha_{(19)}$).
- **Formal counterexample and amended statements**:
  - **Counterexample (`PolyhedralLP.lean`)**: `Papers.arxiv_2008_06314.polyhedral_eq19_counterexample` formally verifies this $\mathbb{R}^3$ instance, proving that $A \cap B = \emptyset$, $d(A, B) = 1$, $\alpha_{(19)} \in (0, 1)$ with $\alpha_{(19)} \ge 1/(2\sqrt{2})$, `¬ SatisfiesCondition2 A B α_eq19 0`, and `Metric.infDist x₀ B < setDist A B / (1 - α_eq19 ^ 2) ∧ Metric.infDist y A ≠ setDist A B`.
  - **Amended definitions and theorems (`PolyhedralLP.lean`)**: `Papers.arxiv_2008_06314.polyhedralAlpha` replaces eq. (19) with the active-cone infimum over all nonzero vectors $v \in \mathrm{cone}\{a_i : i \in I\}$ for subsets $I \subseteq \{1, \ldots, m\}$ whose cone does not contain $-c$. This constant lies strictly in $(0, 1)$ (`polyhedralAlpha_mem_Ioo`) and can be strictly smaller than eq. (19) for $n \ge 3$ (yielding correspondingly larger iteration bounds in Corollary 18 and larger shift thresholds $\mu$ in Remark 19(ii) and the Section 4 LP solver). With `polyhedralAlpha`, Proposition 17 (`polyhedral_halfspace_satisfiesCondition2`), Corollary 18 (`polyhedral_halfspace_finite_convergence`), Remark 19(ii) (`polyhedral_shift_one_step_convergence`), and the Section 4 LP one-step optimality result (`lp_one_step_projection_optimal`) hold in every dimension $n$.

## Source & Attribution

- **Title**: *A Note on the Finite Convergence of Alternating Projections*
- **Author(s)**: Hoa T. Bui, Ryan Loxton, Asghar Moeini
- **Copyright**: Copyright © 2020 Hoa T. Bui, Ryan Loxton, Asghar Moeini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2008.06314 (`arXiv:2008.06314v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes all mathematical results across Sections 1–4 of `APM_Hv9.tex` (`arXiv:2008.06314v1`), including the proximal fuzzy sum rule (Lemma 1), the distance decrease theorem (Theorem 2), the proximal-normal characterization of minimum distance between convex sets (Proposition 3), intrinsic transversality and its inconsistent generalizations (Definition 4, Conditions 1, 1', 1'', and 2, Remarks 6, 14, and 16), global/local finite and linear convergence theorems (Theorems 5, 8, 13, and 15, Lemma 7), the two-dimensional geometric examples (Examples 9–12), and the polyhedron-halfspace and shifted-projection linear programming results (Proposition 17, Corollary 18, Remark 19, and Section 4 LP optimality).
- **Formalization notes**: See `## Formalization Notes` for (1) the open-ball vs. closed-ball formulation in Theorem 2 (eq. (1)) and Condition 2, and (2) the active-cone infimum `polyhedralAlpha` replacing eq. (19) across Section 4 (Proposition 17, Corollary 18, Remark 19(ii), and LP one-step optimality), together with the formal counterexamples and amended statements.

## Module Structure & Source Correspondence

| Module | Source Section / Items (`APM_Hv9.tex`, `arXiv:2008.06314v1`) | Main Lean Declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2008_06314/Preliminaries.lean) | Sections 1–2: rays, set distance, alternating projections, unit-ray distance identity, proximal normal cone & subdifferential | `rayCone`, `setDist`, `IsAlternatingProjSeq`, `infDist_unit_rayCone_sq`, `infDist_unit_rayCone_symm`, `proximalNormalCone`, `proximalSubdiff`, `indicatorEReal`, `proximalSubdiff_indicatorEReal_eq_proximalNormalCone`, `proximalNormalCone_eq_convexNormalCone_of_convex` |
| [`FuzzySumRule.lean`](Papers/arxiv_2008_06314/FuzzySumRule.lean) | Section 2, Lemma 1: proximal fuzzy sum rule | `proximalSubdiff_fuzzy_sum_rule` |
| [`DecreaseAndConvex.lean`](Papers/arxiv_2008_06314/DecreaseAndConvex.lean) | Sections 2–3: Theorem 2 (eq. (1)), Proposition 3 (eq. (4)), Definition 4 (eq. (5)), Conditions 1, 1', 1'', Remark 6, Condition 2 | `distance_decrease_open_ball_counterexample`, `distance_decrease`, `norm_sub_eq_setDist_iff_mem_proximalNormalCone`, `IsIntrinsicallyTransversalAt`, `SatisfiesCondition1`, `SatisfiesCondition1'`, `SatisfiesCondition1''`, `SatisfiesCondition2`, `satisfiesCondition1_iff_satisfiesCondition1''_of_inter_nonempty`, `isIntrinsicallyTransversalAt_iff_satisfiesCondition1'_self`, `isIntrinsicallyTransversalAt_of_satisfiesCondition1''` |
| [`Convergence.lean`](Papers/arxiv_2008_06314/Convergence.lean) | Sections 2–3: Lemma 7 (eqs. (6)–(7)), Theorem 8 (eqs. (9)–(10)), Theorem 13 (eq. (13)), Remark 14, Theorem 5, Theorem 15 (eqs. (14), (17)–(18)), Remark 16 | `infDist_le_one_sub_sq_mul_norm`, `finite_convergence_of_satisfiesCondition1`, `linear_convergence_of_satisfiesCondition1`, `one_step_convergence_of_satisfiesCondition1'`, `linear_convergence_of_satisfiesCondition1'`, `linear_convergence_of_isIntrinsicallyTransversalAt`, `finite_convergence_of_satisfiesCondition2`, `linear_convergence_of_satisfiesCondition2`, `condition2_radius_lower_bound`, `satisfiesCondition2_zero_of_satisfiesCondition1''` |
| [`Examples.lean`](Papers/arxiv_2008_06314/Examples.lean) | Section 3: Examples 9 (eq. (12)), 10, 11, and 12 on $\mathbb{R}^2$ | `example9_satisfiesCondition1`, `example10_satisfiesCondition1`, `example10_one_step_convergence`, `example11_angle_bound`, `example11_not_isIntrinsicallyTransversalAt_zero`, `example11_not_satisfiesCondition1`, `example12_coord_zero_ne_zero`, `example12_no_finite_convergence` |
| [`PolyhedralLP.lean`](Papers/arxiv_2008_06314/PolyhedralLP.lean) | Section 4: Proposition 17 (repaired eq. (19), eq. (20)), Corollary 18, Remark 19, and LP shifted-projection optimality | `polyhedral_eq19_counterexample`, `polyhedralAlpha`, `polyhedralAlpha_mem_Ioo`, `polyhedral_halfspace_satisfiesCondition2`, `polyhedral_halfspace_finite_convergence`, `shift_setDist_eq_add_norm`, `polyhedral_shift_one_step_convergence`, `lp_one_step_projection_optimal` |
