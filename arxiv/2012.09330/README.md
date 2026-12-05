# Two Optimal Value Functions in Parametric Conic Linear Programming (`arXiv:2012.09330v1`)

Lean 4 formalization of Nguyen Ngoc Luan, Do Sang Kim, and Nguyen Dong Yen,
*Two Optimal Value Functions in Parametric Conic Linear Programming* (`arXiv:2012.09330v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Nguyen Ngoc Luan, Do Sang Kim, and Nguyen Dong Yen,
*Two Optimal Value Functions in Parametric Conic Linear Programming*, `arXiv:2012.09330v1`
(`LuanKimYen_201215.tex`).

### 1. Transposed Dual Feasible and Dual Solution Sets in Example 5.2

- **Source location**: `LuanKimYen_201215.tex`, Section 5,
  Example 5.2 (second `example` environment in Section 5), line 456 (`arXiv:2012.09330v1`).
- **Source statement**: For the 3D second-order cone
  $K = \{(y_1, y_2, y_3)^\top \in \mathbb{R}^3 : y_3 \ge \sqrt{y_1^2 + y_2^2}\}$,
  $A = \begin{bmatrix} 1 \\ 0 \\ 0 \end{bmatrix}$, $b = (0, 0, -1)^\top$, $c = 1$, and
  $d = (0, 1, -1)^\top$, with $\varphi(b) = -1$,
  $\mathcal{F}(\mathrm{D}) = \{(1, y_2, y_3)^\top \in \mathbb{R}^3 : y_3 \ge \sqrt{1 + y_2^2}\}$,
  and $\mathcal{S}(\mathrm{D}) = \{(1, 0, 1)^\top\}$, line 456 states:
  $$\varphi(b) + t \sup \{d^\top y : y \in \mathcal{F}(\mathrm{D})\} = -1 - t
  \quad\text{and}\quad
  \varphi(b) + t \sup \{d^\top y : y \in \mathcal{S}(\mathrm{D})\} = -1.$$
- **Note**: The sets $\mathcal{F}(\mathrm{D})$ and $\mathcal{S}(\mathrm{D})$ in the
  two displayed increment formulas are transposed:
  1. On $\mathcal{F}(\mathrm{D})$, $d^\top y = y_2 - y_3 \le y_2 - \sqrt{1 + y_2^2} < 0$, and along
     $y(u) = (1, u, \sqrt{1 + u^2})^\top \in \mathcal{F}(\mathrm{D})$ as $u \to +\infty$,
     $d^\top y(u) = \frac{-1}{u + \sqrt{1 + u^2}} \to 0$, so
     $\sup \{d^\top y : y \in \mathcal{F}(\mathrm{D})\} = 0$ and therefore
     $\varphi(b) + t \sup \{d^\top y : y \in \mathcal{F}(\mathrm{D})\} = -1$ (the upper bound of
     Theorem 5.1), which differs from $-1 - t$ for every $t \ne 0$.
  2. On $\mathcal{S}(\mathrm{D}) = \{(1, 0, 1)^\top\}$, $d^\top (1, 0, 1)^\top = -1$, so
     $\sup \{d^\top y : y \in \mathcal{S}(\mathrm{D})\} = -1$ and therefore
     $\varphi(b) + t \sup \{d^\top y : y \in \mathcal{S}(\mathrm{D})\} = -1 - t$ (the lower bound of
     Theorem 5.1), which differs from $-1$ for every $t \ne 0$.
- **Counterexample & repaired formalization**: Formalized on the genuine 3D Lorentz cone
  `Papers.arxiv_2012_09330.ConicLinearProgram.iceCreamCone3` in
  `Papers/arxiv_2012_09330/IceCreamExamples.lean`:
  - Standing and local assumptions of Theorem 5.1 hold on this instance:
    `Papers.arxiv_2012_09330.ConicLinearProgram.isConicPrimalStrictlyFeasible_exam5` and
    `Papers.arxiv_2012_09330.ConicLinearProgram.rhsValueFun_exam5` ($\varphi(b) = -1 > -\infty$).
  - Disproof of both transposed equalities for all $t \ne 0$ and concretely at
    $t = 1/2 \in (0, 1)$:
    `Papers.arxiv_2012_09330.ConicLinearProgram.exam5_transposed_bounds_false` and
    `Papers.arxiv_2012_09330.ConicLinearProgram.exam5_transposed_bounds_false_half`.
  - Sharp repaired evaluations and strict two-sided comparison
    $-1 - t < -\sqrt{2t + 1} < -1$ for all $t > 0$:
    `Papers.arxiv_2012_09330.ConicLinearProgram.sSup_conicDualFeasible_exam5`,
    `Papers.arxiv_2012_09330.ConicLinearProgram.exam5_upper_increment_eq`,
    `Papers.arxiv_2012_09330.ConicLinearProgram.sSup_conicDualSolutions_exam5`,
    `Papers.arxiv_2012_09330.ConicLinearProgram.exam5_lower_increment_eq`, and
    `Papers.arxiv_2012_09330.ConicLinearProgram.exam5_strict_increment_bounds`.

### 2. Extended-Real Guard in Proposition 6.1 (`objValueFun K A b c ≠ ⊥`)

- **Source location**: `LuanKimYen_201215.tex`, Section 6, Proposition 6.1, line 567 (`arXiv:2012.09330v1`).
- **Note**: For the upper increment bound $\psi(c + th) \le \psi(c) + t \inf_{x \in \mathcal{S}(\mathrm{P})} h^\top x$
  (`objValueFun_add_smul_le` and `objValueFun_increment_bounds` in `Papers/arxiv_2012_09330/ObjStability.lean`),
  when $\psi(c) = -\infty$ and $\mathcal{S}(\mathrm{P}) = \emptyset$, the right-hand side would otherwise
  form the indeterminate extended-real sum $-\infty + (+\infty)$. To avoid this degenerate case in `EReal`,
  the formalization includes the explicit guard `objValueFun K A b c ≠ ⊥` (or equivalently
  `(conicPrimalSolutions K A b c).Nonempty` in `objValueFun_add_smul_le_of_nonempty`), which holds
  whenever $\psi(c)$ is finite.

### 3. Dimension Typos in Theorems 5.1–5.2 and Proposition 6.1

- **Source locations**: `LuanKimYen_201215.tex`, Section 5, Theorem 5.1 (lines 329, 333) and Theorem 5.2
  (line 386); Section 6, Proposition 6.1 (lines 567, 575) (`arXiv:2012.09330v1`).
- **Note**: In Theorems 5.1 and 5.2, the perturbation direction $d$ for the right-hand-side vector
  $b \in \mathbb{R}^m$ is written as $d \in \mathbb{R}^n$ instead of $d \in \mathbb{R}^m$ (the proof
  of Theorem 5.2 on line 402 uses $d \in \mathbb{R}^m$). Symmetrically, in Proposition 6.1, the
  perturbation direction $h$ for the objective vector $c \in \mathbb{R}^n$ is written as $h \in \mathbb{R}^m$
  instead of $h \in \mathbb{R}^n$. The Lean formalization uses the type-consistent spaces
  `EuclideanSpace ℝ (Fin m)` for $d$ and `EuclideanSpace ℝ (Fin n)` for $h$.

## Source & Attribution

- **Title**: *Two Optimal Value Functions in Parametric Conic Linear Programming*
- **Author(s)**: Nguyen Ngoc Luan, Do Sang Kim, Nguyen Dong Yen
- **Copyright**: Copyright © 2020 Nguyen Ngoc Luan, Do Sang Kim, Nguyen Dong Yen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.09330 (`arXiv:2012.09330v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

All definitions, intermediate lemmas, propositions, theorems, and worked three-dimensional
second-order cone examples in `LuanKimYen_201215.tex`
(`arXiv:2012.09330v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2012_09330.ConicLinearProgram`:

- **Conic linear programming framework**: Primal problems `(P)` and dual problems `(D)` are modeled
  on `ProperCone ℝ (EuclideanSpace ℝ (Fin m))` with Euclidean inner products (`⟪·, ·⟫_ℝ`),
  extended-real optimal values in `EReal`, and positive dual cones `ProperCone.innerDual`.
- **Statement discrepancy in Section 5, Example 5.2**: In line 456 of `LuanKimYen_201215.tex`, the dual feasible
  set $\mathcal{F}(\mathrm{D})$ and dual solution set $\mathcal{S}(\mathrm{D})$ are transposed in
  the two displayed increment expressions (`-1 - t` vs. `-1`). Both the disproof of the transposed
  equalities and the exact corrected bounds `-1 - t < -√(2t + 1) < -1` are formalized in
  `Papers/arxiv_2012_09330/IceCreamExamples.lean` and documented in
  `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2012_09330.lean` | Umbrella module importing all five submodules |
| `Papers/arxiv_2012_09330/Preliminaries.lean` | Section 2 extended-real directional derivatives, subdifferentials, `(P)`/`(D)`, weak & strong duality, conic Farkas lemmas, `φ` & `ψ`, polyhedral cones |
| `Papers/arxiv_2012_09330/RhsStability.lean` | Section 2 normal cones & coderivatives; Section 3 local Lipschitz continuity of `φ` (`Theorem 3.1`); Section 4 dual solution compactness (`Proposition 4.1`), unbounded primal example (`Example 4.1`), directional derivative (`Theorem 4.1`), and subdifferential (`Proposition 4.2`) |
| `Papers/arxiv_2012_09330/RhsIncrements.lean` | Section 5 global lower & local upper bounds for `φ(b + t d)` (`Theorem 5.1`), Gauvin LP specialization (`Remark 5.1`), and exact polyhedral increment formula (`Theorem 5.2`) |
| `Papers/arxiv_2012_09330/IceCreamExamples.lean` | 3D ice cream cone `iceCreamCone3`, Section 5 `Example 5.1` & `Example 5.2` (with formalization note counterexample), Section 6 `Example 6.1`, and joint non-vacuity checks |
| `Papers/arxiv_2012_09330/ObjStability.lean` | Section 6 directional derivative `ψ'(c; h)` (`Theorem 6.1`), global lower & upper bounds for `ψ(c + t h)` (`Proposition 6.1`), and exact polyhedral increment formula (`Theorem 6.2`) |

## Result-by-Result Correspondence

All declarations below are qualified by `Papers.arxiv_2012_09330.ConicLinearProgram`:

| Source Item (`LuanKimYen_201215.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2, Definition 2.1 | `IsConicPrimalStrictlyFeasible`, `IsConicDualStrictlyFeasible` |
| Section 2, Lemma 2.1 | `exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible`, `exists_primalSolution_and_optVal_eq_of_dualStrictlyFeasible` |
| Section 2, Lemma 2.2 | `conic_farkas_primal`, `conic_farkas_dual` |
| Section 3, Theorem 3.1 | `exists_closedBall_finite_and_lipschitzOnWith_rhsValueFun` |
| Section 4, Proposition 4.1 | `nonempty_and_isCompact_conicDualSolutions`, `exists_ball_nonempty_and_isCompact_conicDualSolutions` |
| Section 4, Example 4.1 | `unboundedPrimalExampleMatrix`, `not_isCompact_conicPrimalSolutions_unboundedPrimalExample` |
| Section 4, Theorem 4.1 | `isGreatest_image_conicDualSolutions_erealDirDeriv_rhsValueFun`, `exists_mem_conicDualSolutions_hasERealDirDerivAt_rhsValueFun`, `erealDirDeriv_rhsValueFun_eq_sSup` |
| Section 4, Proposition 4.2 | `subdifferential_rhsValueFun_eq_conicDualSolutions` |
| Section 5, Theorem 5.1 | `le_rhsValueFun_add_smul`, `le_rhsValueFun_add_smul_conicDualSolutions`, `exists_pos_forall_Ioc_rhsValueFun_add_smul_le`, `rhsValueFun_increment_bounds` |
| Section 5, Theorem 5.2 & Remark 5.1 | `exists_pos_forall_Ioc_rhsValueFun_nonnegOrthant_add_smul_eq`, `exists_pos_forall_Ioc_rhsValueFun_add_smul_eq_of_isPolyhedralProperCone`, `exists_pos_forall_Ioc_rhsValueFun_add_smul_eq_conicDualSolutions_of_isPolyhedralProperCone` |
| Section 5, Example 5.1 | `iceCreamCone3`, `rhsValueFun_exam4_add_smul_of_pos`, `exam4_lower_increment_eq`, `exam4_upper_increment_eq` |
| Section 5, Example 5.2 (line 456) | `rhsValueFun_exam5_add_smul`, `exam5_lower_increment_eq`, `exam5_upper_increment_eq`, `exam5_strict_increment_bounds`, `exam5_transposed_bounds_false` |
| Section 6, Theorem 6.1 | `hasERealDirDerivAt_objValueFun_of_mem_range`, `erealDirDeriv_objValueFun_eq_sInf_of_mem_range`, `hasERealDirDerivAt_objValueFun_of_not_mem_range`, `erealDirDeriv_objValueFun_eq_bot_of_not_mem_range`, `erealDirDeriv_objValueFun_eq` |
| Section 6, Proposition 6.1 | `le_objValueFun_add_smul`, `objValueFun_add_smul_le`, `objValueFun_add_smul_le_of_nonempty`, `objValueFun_increment_bounds` |
| Section 6, Example 6.1 | `objValueFun_exam4_add_smul_exam6Dir`, `exam6_lower_increment_eq`, `exam6_upper_increment_eq`, `exam6_strict_increment_bounds` |
| Section 6, Theorem 6.2 | `exists_pos_forall_Ioc_objValueFun_add_smul_eq_of_isPolyhedralProperCone` |
