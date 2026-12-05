# Query Complexity of Unitary Operation Discrimination (`arXiv:2012.02944`)

Lean 4 formalization of Xiaowei Huang and Lvzhou Li, *Query complexity of unitary operation
discrimination* (`arXiv:2012.02944`), establishing unified query complexity lower bounds for
bounded-error (minimum-error) and one-sided error (unambiguous) discrimination between two
finite-dimensional unitary operations under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Query complexity of unitary operation discrimination*
- **Author(s)**: Xiaowei Huang, Lvzhou Li
- **Copyright**: Copyright © 2020 Xiaowei Huang, Lvzhou Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.02944 (`arXiv:2012.02944`); DOI: https://doi.org/10.1016/j.physa.2022.127863
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2012_02944`, built on canonical upstream
representations from Mathlib (`Matrix.unitaryGroup`, `EuclideanSpace`, `spectrum`, `convexHull`,
`Metric.infDist`, `CFC.sqrt`), TauCeti (`Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal`),
and CslibFrontier (`Cslib.Quantum.POVM`, `Cslib.Quantum.pureState`, `Matrix.traceNorm`,
`Cslib.Quantum.traceDistance`, `Cslib.Quantum.helstrom_success_le`).

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2012_02944/Defs.lean) | `unitaryFidelity`, `unitaryFidelityAncilla`, `unitCircleArc`, `eigenArcLength`, `pureStateTraceDist`, `QueryProcedure`, `DiscriminatedBoundedError`, `DiscriminatedOneSidedError` |
| [UnitaryFidelity.lean](Papers/arxiv_2012_02944/UnitaryFidelity.lean) | Section 2 (Eqs. (1)–(7), Footnote 1) and Section 1 single-query distinguishability criterion |
| [LowerBound.lean](Papers/arxiv_2012_02944/LowerBound.lean) | Section 3 (Lemmas 1–3, Eqs. (19)–(23), Theorem 1, Remark 1), bounded-error sharpness counterexample, and phase-gate non-vacuity witness |
| [arxiv_2012_02944.lean](Papers/arxiv_2012_02944/) | Root umbrella module re-exporting all paper modules |

Non-vacuity on an intended non-degenerate quantum system is witnessed unconditionally by
`Papers.arxiv_2012_02944.nonvacuity_witness_phaseGate` (`U₁ = I₂`, phase gate
`U₂ = diag(1, i)`, `Θ(U₁† U₂) = π/2 ∈ (0, π)`, `F(U₁, U₂) = cos(π/4) > 0`, `T = 2`, `ε = 0`),
which satisfies both bounded-error and one-sided error discrimination and attains the integer
lower bound `⌈2 / (π/2)⌉ = 2` with equality.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2012_02944.*`) |
| :--- | :--- |
| Section 1 (`main.tex:118-122`), single-query criterion | `exists_orthogonal_unitary_apply_iff` |
| Eq. (1) & Footnote 1 (`main.tex:155-156`) | `unitaryFidelity`, `unitaryFidelityAncilla`, `unitaryFidelityAncilla_eq_unitaryFidelity`, `unitaryFidelity_le_norm_inner_kronecker_one` |
| Eqs. (2)–(5) (`main.tex:157-184`), numerical range & convex hull | `numericalRange_eq_convexHull_spectrum`, `unitaryFidelity_eq_infDist_convexHull_spectrum`, `unitaryFidelity_eq_zero_iff_zero_mem_convexHull` |
| Eq. (6) (`main.tex:192-201`), arc length formula | `eigenArcLength`, `unitaryFidelity_eq_cos_half_eigenArcLength`, `unitaryFidelity_eq_zero_of_pi_le_eigenArcLength`, `unitaryFidelity_eq_piecewise` |
| Eq. (7) (`main.tex:204-208`), pure-state trace norm | `pureStateTraceDist`, `pureStateTraceDist_eq_two_mul_sqrt_one_sub_norm_inner_sq` |
| Fig. 2 & Definition 1 (`main.tex:212-236`) | `QueryProcedure`, `QueryProcedure.DiscriminatesBoundedError`, `QueryProcedure.DiscriminatesOneSidedError`, `DiscriminatedBoundedError`, `DiscriminatedOneSidedError` |
| Lemma 1 (`main.tex:241-272`) | `norm_inner_finalState_le_of_boundedError`, `norm_inner_finalState_le_of_oneSidedError` |
| Lemma 2 (`main.tex:284-299`) | `traceDistStep_zero`, `traceDistStep_succ_le`, `traceDistStep_le_mul`, `traceDistStep_final_le` |
| Lemma 3 (`main.tex:300-310`) | `two_mul_sqrt_le_traceDistStep_final_of_boundedError`, `two_mul_sqrt_le_traceDistStep_final_of_oneSidedError` |
| Eqs. (19)–(22) (`main.tex:332-339`) | `sqrt_div_le_queries_of_boundedError`, `sqrt_div_le_queries_of_oneSidedError`, `sqrt_one_sub_unitaryFidelity_sq_eq_sin`, `sqrt_one_sub_unitaryFidelity_sq_le_half_eigenArcLength` |
| Theorem 1 & Eq. (23) (`main.tex:313-343`) | `query_lower_bound_boundedError`, `query_lower_bound_boundedError_of_lt_half`, `discriminatedBoundedError_query_lower_bound`, `discriminatedBoundedError_query_lower_bound_of_lt_half`, `query_lower_bound_oneSidedError`, `query_lower_bound_oneSidedError_of_lt_one`, `discriminatedOneSidedError_query_lower_bound`, `discriminatedOneSidedError_query_lower_bound_of_lt_one` |
| Remark 1 (`main.tex:345-347`), $\epsilon = 0$ | `query_lower_bound_perfect_boundedError`, `query_lower_bound_perfect_oneSidedError` |

## Formalization Notes

1. **Bounded-error parameter range $\epsilon \le 1/2$ (`main.tex:231-243,300-319,349`, `arXiv:2012.02944`)**:
   In the source preprint, Definition 1(i), Lemma 1(i), Lemma 3(i), and Theorem 1(i) are stated
   without an explicit upper bound on the bounded-error parameter $\epsilon$ (and the concluding
   discussion at `main.tex:349` refers to "an arbitrary $\epsilon$"). In the proof of Lemma 1(i)
   (`main.tex:262`), squaring the inequality $1 - 2\epsilon \le \sqrt{1 - |\langle\Phi_1|\Phi_2\rangle|^2}$
   to deduce $|\langle\Phi_1|\Phi_2\rangle| \le 2\sqrt{\epsilon(1-\epsilon)}$ requires
   $1 - 2\epsilon \ge 0$, i.e., $\epsilon \le 1/2$. For every $\epsilon \in (1/2, 1]$, the
   0-query uniform coin-flip POVM $\{\tfrac{1}{2}I, \tfrac{1}{2}I\}$ satisfies Definition 1(i)
   for $U_1 = I_2$ and $U_2 = \mathrm{diag}(1, -1)$ (which have $\Theta(U_1^\dagger U_2) = \pi > 0$),
   yet all three bounds fail: $|\langle\Phi_1|\Phi_2\rangle| = 1 > 2\sqrt{\epsilon(1-\epsilon)}$,
   $D_0 = 0 < 2\sqrt{1 - 4\epsilon(1-\epsilon)}$, and
   $T = 0 < \lceil 2\sqrt{1 - 4\epsilon(1-\epsilon)} / \pi \rceil$. This counterexample is proved
   under standard Lean axioms in `Papers.arxiv_2012_02944.counterexample_boundedError_gt_half`,
   and the sharp repaired statements add the hypothesis `ε ≤ 1 / 2` (nonnegativity `0 ≤ ε` is
   derived automatically from Definition 1).

2. **Explicit domain hypotheses in Lemma 3(ii) and Theorem 1**:
   In the one-sided error statements Lemma 3(ii)
   (`two_mul_sqrt_le_traceDistStep_final_of_oneSidedError`) and Theorem 1(ii)
   (`query_lower_bound_oneSidedError`, `discriminatedOneSidedError_query_lower_bound`), the
   real-domain probability upper bound `ε ≤ 1` is included explicitly so that `1 - ε² ≥ 0` holds
   over `ℝ` (nonnegativity `0 ≤ ε` is derived from Definition 1(ii)). While the general forms of
   Theorem 1 assume `0 < eigenArcLength (U₁ᴴ * U₂)`, the nontrivial-error variants
   (`*_of_lt_half` for `ε < 1 / 2` and `*_of_lt_one` for `ε < 1`) deduce
   `Θ(U₁† U₂) > 0` automatically.
