# Another Proof of the Analytic Hahn-Banach Theorem (`arXiv:2003.08114v1`)

## Formalization Notes

None; see `## Formalization Notes`.

## Source & Attribution

- **Title**: *Another proof of the analytic Hahn-Banach Theorem*
- **Author(s)**: Sokol Bush Kaliaj
- **Copyright**: Copyright © 2020 Sokol Bush Kaliaj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.08114 (`arXiv:2003.08114v1`, version `arXiv:2003.08114v1`); arXiv math.FA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a complete, unconditional Lean 4 formalization of Sokol Bush Kaliaj, *Another proof of the analytic Hahn-Banach Theorem* (`arXiv:2003.08114v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no external axiom extensions or conditional hypotheses.

The paper establishes the analytic Hahn-Banach dominated extension theorem via convex functionals and geometric hyperplane separation:

1. **Continuity of convex functionals on real topological vector spaces**: Any convex functional $\varphi : L \to \mathbb{R}$ on a real topological vector space is continuous if and only if it is upper semicontinuous, deduced from circled $0$-neighborhoods and the midpoint inequality $2\varphi(x_0) \le \varphi(x_0 + u) + \varphi(x_0 - u)$.
2. **Symmetrized sublevel vector space topology and real convex-dominated extension**: Given a positively homogeneous convex functional $\varphi : L \to \mathbb{R}$ on a real vector space $L$, the symmetrized sublevel sets $V_{n+1} = \{x \in L : \varphi(x) < \frac{1}{n+1}\} \cap (-\{x \in L : \varphi(x) < \frac{1}{n+1}\})$ form a radial, circled filter base for a vector space topology on $L$ under which $\varphi$ is upper semicontinuous and hence continuous. Separating the affine manifold $\{(x, t) \in M \times \mathbb{R} : g(x) - t = 1\}$ from the open nonempty convex set $\{(x, t) \in L \times \mathbb{R} : \varphi(x) - t < 1\}$ in $L \times \mathbb{R}$ by a closed hyperplane yields a linear extension $f : L \to \mathbb{R}$ of $g$ satisfying $f(x) \le \varphi(x)$ for all $x \in L$.
3. **Complex seminorm-dominated extension**: Restricting scalars from $\mathbb{C}$ to $\mathbb{R}$, extending $\mathrm{Re} \circ g$ under the convex functional $p$, setting $f(x) = f_0(x) - i f_0(i x)$, and rescaling by unit complex phases proves $|f(x)| \le p(x)$ on $L$.

## Module Organization & Source Mapping

All paper declarations reside under `namespace Papers.arxiv_2003_08114` and are exported by [`Papers/arxiv_2003_08114.lean`](Papers/arxiv_2003_08114/).

| Source Section & Item (`main.tex`) | Lean Module | Key Lean Declarations |
|:--- |:--- |:--- |
| §1 Hyperplanes & linear manifolds (Schaefer, Ch. I, §1.4 & §4.1) | `Preliminaries.lean` | `IsHyperplane`, `isHyperplane_iff_direction_isCoatom`, `isHyperplane_iff_exists_linearMap`, `IsHyperplane.exists_linearMap_eq_one`, `isClosed_and_isHyperplane_iff_exists_strongDual` |
| §1 Convex functionals & seminorm convexity (lines 149–166) | `Preliminaries.lean` | `IsConvexFunctional`, `isConvexFunctional_iff_convexOn_univ`, `IsConvexFunctional.two_mul_le_add_sub`, `IsConvexFunctional.map_add_le_of_nonneg_homog`, `seminorm_isConvexFunctional` |
| §1 Theorem 1.1 (, lines 100–105) | `Preliminaries.lean` | `exists_closed_hyperplane_separating_open_convex`, `exists_closed_hyperplane_separating_evalZero_ball` |
| §1 Theorem 1.2 (, lines 107–128) | `Preliminaries.lean` | `exists_extension_dominated_by_seminorm` |
| §2 Lemma 2.1 (, lines 198–237) | `MainResult.lean` | `continuous_iff_upperSemicontinuous_of_isConvexFunctional` |
| §2 Symmetrized sublevel filter base (lines 269–305) | `MainResult.lean` | `sublevelSet`, `symmSublevelSet`, `symmSublevelSet_add_subset`, `balanced_symmSublevelSet`, `absorbent_symmSublevelSet`, `symmSublevelFilterBasis`, `upperSemicontinuous_of_symmSublevelFilterBasis`, `continuous_of_symmSublevelFilterBasis` |
| §2 Lemma 2.2 (, lines 242–398) | `MainResult.lean` | `exists_extension_le_of_isConvexFunctional`, `supFunctional`, `exists_positive_extension_le_supFunctional` |
| §2 Theorem 2.3 (, lines 405–461) | `MainResult.lean` | `exists_complex_extension_dominated_by_seminorm`, `periodicIccSubmodule`, `exists_complex_extension_from_periodicIccSubmodule` |
