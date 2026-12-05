# On Lagrange Multiplier Theorems for Non-Smooth Optimization in Banach Spaces

Lean 4 formalization of **Fabio Silva Botelho**, *On Lagrange multiplier theorems for non-smooth optimization for a large class of variational models in Banach spaces* (`arXiv:2007.02772v3`, revised 2023-01-19).

## Source & Attribution

- **Title**: *On Lagrange multiplier theorems for non-smooth optimization for a large class of variational models in Banach spaces*
- **Author(s)**: Fabio Silva Botelho
- **Copyright**: Copyright © 2020 Fabio Silva Botelho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.02772 (`arXiv:2007.02772v3`, submitted 2020-06-29, revised 2023-01-19); arXiv math.FA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every proved result in `arXiv:2007.02772v3` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported external axioms or conditional hypotheses. All declarations live in namespace `Papers.arxiv_2007_02772`. The unproved textbook preliminaries in Section 1—Theorem 1.1 (analytic Hahn–Banach extension) and Theorem 1.3 (geometric Hahn–Banach hyperplane separation)—are imported directly from Mathlib (`exists_extension_of_le_sublinear` and `geometric_hahn_banach_of_nonempty_interior_point`), while Definition 1.2 (topological dual spaces) is represented via Mathlib's `StrongDual ℝ _`.

- **Section 1 — Introduction (`Papers/arxiv_2007_02772/GeneralizedSubgradient.lean`)**:
  - Open-ball pointwise local Lipschitz characterization (`isLocallyLipschitzAt_iff_exists_ball`, Definition 1.4) bridging `VariationalAnalysis.IsLocallyLipschitzAt` to ball radii $r > 0$ and Lipschitz constants $K > 0$.
  - Sequential Clarke generalized directional derivative $H_u(\varphi)$ (`seqClarkeDirDeriv`, Definition 1.5) defined as the supremum over admissible sequences $u_n \to u$ and $t_n \to 0^+$ (`IsAdmissibleClarkeSeq`) of the upper limit `seqDiffQuotientLimsup`, with explicit local Lipschitz boundedness/coboundedness guards, attainment (`isGreatest_setOf_seqDiffQuotientLimsup`), exact equality with `(VariationalAnalysis.clarkeDirDeriv F u φ).toReal` (`seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv`), and identification of the generalized local subgradient set $\partial^0 F(u)$ with `VariationalAnalysis.clarkeSubdiff F u` (`mem_clarkeSubdiff_iff_forall_le_seqClarkeDirDeriv`, `setOf_forall_le_seqClarkeDirDeriv_eq_clarkeSubdiff`).
  - Subadditivity (`seqClarkeDirDeriv_add_le`) and positive scalar homogeneity (`seqClarkeDirDeriv_smul_of_pos`, Proposition 1.6), convexity, Lipschitz continuity, and closed-form nonsmooth norm evaluations.
- **Section 2 — Equality-Constrained Nonsmooth Lagrange Multipliers (`Papers/arxiv_2007_02772/EqualityConstraints.lean`)**:
  - Quantitative linear approximation, quadratic Taylor remainder bounds, strict Fréchet differentiability, and uniform/single-direction quadratic-remainder Lyusternik tangent curves (`exists_uniform_lyusternik_quad_curve`, `exists_lyusternik_quad_curve`) solving $G(u_0 + t \varphi + t^2 \psi_0(t)) = 0$ on real Banach spaces when $G'(u_0)$ is surjective and radially Lipschitz at $u_0$.
  - Equality-constrained nonsmooth Lagrange multiplier theorem (`exists_lagrangeMultiplier_eq_constraints` and `zero_mem_clarkeSubdiff_add_adjoint_of_eq_constraints`, Theorem 2.1), proved via kernel directional nonnegativity, Hahn–Banach sublinear extension, and Banach closed-range adjoint characterization.
  - Surjectivity-sharpness counterexample (`not_exists_lagrangeMultiplier_of_not_surjective`) and a concrete infinite-dimensional nonlinear/nonsmooth witness on $\ell^2(\mathbb{N}, \mathbb{R})$ (`exists_lagrangeMultiplier_l2QuadShiftMap_witness`).
- **Section 3 — Equality-and-Inequality Nonsmooth Lagrange Multipliers (`Papers/arxiv_2007_02772/InequalityConstraints.lean`)**:
  - Convex-cone interior and dual-cone strict negativity properties (`neg_cone_add_interior_mem_interior`, `apply_neg_of_mem_interior_neg_cone`) proved unconditionally for arbitrary `ConvexCone ℝ Z₂` on any real normed space `Z₂`.
  - Linearized cone directional stationarity (`seqClarkeDirDeriv_nonneg_of_linearized_cone`) and the equality-and-inequality nonsmooth Lagrange multiplier theorem (`exists_lagrangeMultiplier_eq_ineq_constraints`, `zero_mem_clarkeSubdiff_add_adjoints_of_eq_ineq_constraints`, and `exists_seqSubgradient_lagrangeMultiplier_eq_ineq_constraints`, Theorem 3.1), proved via geometric Hahn–Banach separation on $\mathbb{R} \times Z_1 \times Z_2$ under Slater's interior qualification.
  - Slater-sharpness counterexample (`not_exists_lagrangeMultiplier_without_slater`) and a joint three-space infinite-dimensional witness on $(\ell^2(\mathbb{N}, \mathbb{R}), \ell^2(\mathbb{N}, \mathbb{R}), \ell^\infty(\mathbb{N}, \mathbb{R}))$ (`exists_lagrangeMultiplier_l2_linfty_witness`).

## Module Structure

| Paper Section | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section 1 | `Papers/arxiv_2007_02772/GeneralizedSubgradient.lean` | `isLocallyLipschitzAt_iff_exists_ball`, `seqClarkeDirDeriv`, `seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv`, `mem_clarkeSubdiff_iff_forall_le_seqClarkeDirDeriv`, `seqClarkeDirDeriv_add_le`, `seqClarkeDirDeriv_smul_of_pos` |
| Section 2 | `Papers/arxiv_2007_02772/EqualityConstraints.lean` | `exists_uniform_lyusternik_quad_curve`, `exists_lyusternik_quad_curve`, `exists_lagrangeMultiplier_eq_constraints`, `exists_lagrangeMultiplier_l2QuadShiftMap_witness` |
| Section 3 | `Papers/arxiv_2007_02772/InequalityConstraints.lean` | `neg_cone_add_interior_mem_interior`, `apply_neg_of_mem_interior_neg_cone`, `seqClarkeDirDeriv_nonneg_of_linearized_cone`, `exists_lagrangeMultiplier_eq_ineq_constraints`, `exists_lagrangeMultiplier_l2_linfty_witness` |

## Formalization Notes

- **Textbook Preliminaries (Section 1)**: Theorem 1.1 (analytic Hahn–Banach theorem) and Theorem 1.3 (geometric Hahn–Banach separation theorem) are stated without proof in the source preprint with literature citations; this formalization imports and applies Mathlib's `exists_extension_of_le_sublinear` and `geometric_hahn_banach_of_nonempty_interior_point` directly.
- **Cone Order Assumptions (Theorem 3.1)**: Representing the ordering cone in $Z_2$ as `C : ConvexCone ℝ Z₂` lets both cone-order lemmas (`neg_cone_add_interior_mem_interior` and `apply_neg_of_mem_interior_neg_cone`) hold directly on any real normed space `Z₂` without needing completeness of `Z₂` or extra pointedness hypotheses.
- **TauCeti `lp` API Compatibility (Section 2)**: Under Lean `v4.36.0` and `TauCeti` `v4.36.0`, `lp.norm_le_of_forall_eq_indicator_comp` infers `p ≠ 0` from the `Fact (1 ≤ p)` instance, so `l2LeftShift` and `l2LeftShift_def` pass only the injectivity hypothesis `s.InjOn g`.
