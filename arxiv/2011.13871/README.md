# From Uniform Boundedness to the Boundary Between Convergence and Divergence (`arXiv:2011.13871v1`)

## Source & Attribution

- **Title**: *From Uniform Boundedness to the Boundary Between Convergence and Divergence*
- **Author(s)**: Ehssan Khanmohammadi, Omid Khanmohamadi
- **Copyright**: Copyright © 2020 Ehssan Khanmohammadi, Omid Khanmohamadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.13871 (`arXiv:2011.13871v1`); arXiv math.FA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled sections, propositions, theorems, questions, examples, and
closing Fourier regularity remarks in `main.tex` (`arXiv:2011.13871v1`), placed in
`namespace Papers.arxiv_2011_13871`. Every theorem is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) using Mathlib and TauCeti's canonical Banach space,
strong dual, bidual isometry, `lp`, `Lp`, and Fourier-analytic types.

## Formalization Notes

Notes on scope and minor notation conventions in `arXiv:2011.13871v1`:
- Following Section 2's standing convention ("we shall assume that all vector spaces are over the
  field $\mathbb{R}$"), Sections 2–4 are formalized over the scalar field `ℝ` (the parenthetical
  complex-scalar remark is not duplicated separately).
- Theorem 1 (`thm:uniform-boundedness-principle`) states `\|T_n x\|_{\text{op}} \to \infty` and
  its proof line writes `\|4^{-k} T_n x_n\|_Y`; the formalization uses the intended norm `‖Tₙ x‖`
  on `Y` and coefficient `4 ^ (-n)` (shifted to `4 ^ (-(n + 1))` for `0`-based indexing).
- Sequences indexed from `n = 1` in Section 5 (Example 1: `xₙ = √n`, `n_k = k⁴`) are indexed over
  `n : ℕ` with `(n + 1)` where positivity or nonzero denominators require `1`-based terms.

## Module Structure

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| §2 Prop 1, op norm, bounded = continuous | `Papers/arxiv_2011_13871/UniformBoundedness.lean` | `unbounded_linear_functional_of_not_isBounded`, `opNorm_eq_sSup_closedUnitBall`, `continuous_linearMap_iff_isBounded_image_closedUnitBall` |
| §3 Thm 1, §3.1, Remark | `Papers/arxiv_2011_13871/UniformBoundedness.lean` | `exists_point_seq_tendsto_atTop_of_not_bddAbove`, `uniform_boundedness_principle`, `dual_norm_eq_sSup_closedUnitBall`, `norm_eq_sSup_dual_closedUnitBall_and_attained`, `uniform_boundedness_of_scalar_functional_ubp` |
| §4 Thm 2 (Dual UBP) | `Papers/arxiv_2011_13871/UniformBoundedness.lean` | `dual_uniform_boundedness_principle`, `exists_dual_seq_tendsto_atTop_of_not_isBounded` |
| §4 Q1 & §5 Q2 (Abel–Dini–du Bois-Reymond) | `Papers/arxiv_2011_13871/ConvergenceBoundary.lean` | `abel_duBoisReymond_convergent`, `abel_duBoisReymond_divergent`, `no_slowest_divergent_sequence`, `not_forall_unbounded_strictMono_dual_tendsto` |
| §5 Q3 & Example 1 (`ℓ²`, `∑ yₙ < ∞`, `ℓ^p` refutations & `ℓ²` subsequence) | `Papers/arxiv_2011_13871/ConvergenceBoundary.lean` | `inv_sqrt_one_add_mem_l2`, `inv_sqrt_one_sub_not_mem_l2`, `l2_subsequence_of_dual_ubp`, `sqrt_subsequence_witness`, `not_mem_l2_of_sqrt_mul_tendsto_atTop`, `not_forall_tendsto_atTop_l2_mul`, `not_forall_tendsto_atTop_summable_mul`, `not_forall_tendsto_atTop_lp_mul` |
| §5 Closing Fourier regularity (`L²`/`C^k(𝕋)` & converse refutation) | `Papers/arxiv_2011_13871/ConvergenceBoundary.lean` | `fourierCoeff_mem_l2_of_mem_L2`, `fourierCoeff_isLittleO_of_contDiff`, `int_pow_mul_fourierCoeff_mem_l2_of_contDiff`, `exists_Lp_int_pow_mul_fourierCoeff_mem_l2_and_not_contDiff` |
