module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Longfei Gao, Omar Ghattas, and David Keyes, "Nonuniform 3D finite difference elastic wave
simulation on staggered grids", arXiv:2012.13863 (v1), https://arxiv.org/abs/2012.13863v1.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.SummationByParts.StaggeredGrid
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# 1D Staggered Summation-by-Parts Operators, Polynomial Exactness, and Periodic Stencils

Formalization of the explicit one-dimensional staggered-grid summation-by-parts (SBP) finite
difference operators, mesh-scaled norm and derivative matrices, boundary projection vectors,
semi-discrete 1D free-surface wave energy conservation, polynomial differentiation and boundary
extrapolation exactness, boundary order sharpness, and the wrapped fourth-order periodic Levander
staggered operator from Longfei Gao, Omar Ghattas, and David Keyes, *"Nonuniform 3D finite
difference elastic wave simulation on staggered grids"*, `arXiv:2012.13863v1`.

## Main declarations

* **Appendix C unit-spacing and $\Delta x$-scaled 1D staggered SBP operators**:
  `gaoUnitAN`, `gaoUnitAM`, `gaoUnitDN`, `gaoUnitDM`, `gaoEL`, `gaoER`, `gaoPL`, `gaoPR`,
  `gaoAN`, `gaoAM`, `gaoDN`, `gaoDM`, `gaoUnitAN_pos`, `gaoUnitAM_pos`, `gaoAN_pos`, `gaoAM_pos`,
  `gaoAN_interior`, `gaoAM_interior`, `gaoEL_dotProduct`, `gaoER_dotProduct`, and grid-reversal
  symmetry lemmas `gaoUnitAN_rev`, `gaoUnitAM_rev`, `gaoUnitDN_rev`, `gaoUnitDM_rev`, `gaoEL_rev`,
  `gaoER_rev`, `gaoPL_rev`, `gaoPR_rev` (in `Papers.arxiv_2012_13863`).
* **Staggered SBP verification, erratum repair, and 1D free-surface wave energy conservation**:
  `isStaggeredSBPOperator_gaoUnit`, `isStaggeredSBPOperator_gao`, `gaoUnitQ_zero_zero`,
  `gaoUnitQ_eq_neg_vecMulVec_add`, `erratum_appendixC_unnegated_Q_ne`,
  `erratum_appendixC_unnegated_Q_ne_eight`, `gao_discrete_ibp`,
  `hasDerivAt_staggeredEnergy1D_gao_boundary`, `hasDerivAt_staggeredEnergy1D_gao_freeSurface_sat`,
  `staggeredEnergy1D_eq_of_gao_freeSurface_sat`.
* **Polynomial exactness, interior fourth-order accuracy, and boundary order sharpness**:
  `staggeredNodeN`, `staggeredNodeM`, `gaoDN_mulVec_poly_eq_derivative`,
  `gaoDM_mulVec_poly_eq_derivative`, `gaoPL_dotProduct_poly_eq_eval`,
  `gaoPR_dotProduct_poly_eq_eval`, `gaoDN_mulVec_poly_interior_eq_derivative`,
  `gaoDM_mulVec_poly_interior_eq_derivative`, `gaoDM_eight_one_mulVec_X_pow_three_zero`,
  `gaoDM_eight_one_not_exact_X_pow_three`.
* **Periodic wrapped fourth-order Levander staggered SBP operator**:
  `periodicLevanderAN`, `periodicLevanderAM`, `periodicLevanderDN`, `periodicLevanderDM`,
  `periodicLevanderDN_sub_one`, `periodicLevanderDN_diag`, `periodicLevanderDN_add_one`,
  `periodicLevanderDN_add_two`, `periodicLevanderDM_eq_neg_transpose`,
  `isPeriodicStaggeredSBP_periodicLevander`, `hasDerivAt_staggeredEnergy1D_periodicLevander`,
  `staggeredEnergy1D_eq_of_periodicLevander`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.13863v1`):

* Appendix C: `\eqref{SBP_matrices_1D_DN}` (`gaoUnitDN`,
  `gaoDN`), `\eqref{SBP_matrices_1D_DM}` (`gaoUnitDM`, `gaoDM`), `\eqref{SBP_matrices_1D_AN}`
  (`gaoUnitAN`, `gaoAN`), `\eqref{SBP_matrices_1D_AM}` (`gaoUnitAM`, `gaoAM`),
  `\eqref{Q_matrix_1D}` (`isStaggeredSBPOperator_gaoUnit`, `gaoUnitQ_zero_zero`,
  `gaoUnitQ_eq_neg_vecMulVec_add`), and `\eqref{Vectors_E_and_P}` (`gaoEL`, `gaoER`, `gaoPL`,
  `gaoPR`).
* Section 2.3: `\eqref{1D_Q_definition}` and `\eqref{1D_Q_property}`
  (`isStaggeredSBPOperator_gao`), `\eqref{1D_discrete_energy_time_derivative_boundary}`
  (`gao_discrete_ibp`, `hasDerivAt_staggeredEnergy1D_gao_boundary`),
  `\eqref{1D_semi_discretized_system_modified}` (`hasDerivAt_staggeredEnergy1D_gao_freeSurface_sat`,
  `staggeredEnergy1D_eq_of_gao_freeSurface_sat`), interior stencil and quadrature properties
  (`gaoAN_interior`, `gaoAM_interior`, `gaoDN_mulVec_poly_interior_eq_derivative`,
  `gaoDM_mulVec_poly_interior_eq_derivative`), global quadratic boundary accuracy
  (`gaoDN_mulVec_poly_eq_derivative`, `gaoDM_mulVec_poly_eq_derivative`,
  `gaoPL_dotProduct_poly_eq_eval`, `gaoPR_dotProduct_poly_eq_eval`), and boundary formal-order
  sharpness (`gaoDM_eight_one_not_exact_X_pow_three`).
* Section 3 (, periodic stencil wrapping): `periodicLevanderAN`,
  `periodicLevanderAM`, `periodicLevanderDN`, `periodicLevanderDM`,
  `periodicLevanderDM_eq_neg_transpose`, `isPeriodicStaggeredSBP_periodicLevander`,
  `hasDerivAt_staggeredEnergy1D_periodicLevander`, `staggeredEnergy1D_eq_of_periodicLevander`.

## Formalization Notes

* **Statement discrepancy in Appendix C inline factorization of $Q$ (`main.tex` line 2588)**:
  Immediately following the explicit matrix `\eqref{Q_matrix_1D}` whose top-left row is
  $[-15/8, 5/4, -3/8, 0, \dots]$, the prose writes $\mathcal{E}^L (\mathcal{P}^L)^T +
  \mathcal{E}^R (\mathcal{P}^R)^T$ with $\mathcal{P}^L = [15/8, -5/4, 3/8, 0, \dots]^T$ in
  `\eqref{Vectors_E_and_P}`, omitting the leading minus sign present in `\eqref{1D_Q_property}`
  ($Q = -\mathcal{E}^L (\mathcal{P}^L)^T + \mathcal{E}^R (\mathcal{P}^R)^T$). We prove that entry
  $(0, 0)$ of $Q$ equals $-15/8$ (`gaoUnitQ_zero_zero`), refute the unnegated outer-product sum for
  all $n \ge 8$ and concretely at $n = 8$ (`erratum_appendixC_unnegated_Q_ne`,
  `erratum_appendixC_unnegated_Q_ne_eight`), and establish the sign-corrected identity
  $Q = -\mathcal{E}^L (\mathcal{P}^L)^T + \mathcal{E}^R (\mathcal{P}^R)^T$
  (`gaoUnitQ_eq_neg_vecMulVec_add`, `isStaggeredSBPOperator_gaoUnit`).
-/

@[expose] public section

namespace Papers.arxiv_2012_13863

open scoped Matrix Polynomial
open NumericalAnalysis.SummationByParts

/-! ### 1. Explicit Unit-Spacing and Mesh-Scaled 1D Staggered SBP Operators -/

/-- Unit-spacing 1D diagonal quadrature weights $\mathcal{A}^N$ on the $n$-point primal $N$-grid,
with boundary weights $[7/18, 9/8, 1, 71/72]$ and interior weights $1$. -/
noncomputable def gaoUnitAN (n : ℕ) (i : Fin n) : ℝ :=
  if i.1 = 0 then 7 / 18 else if i.1 = 1 then 9 / 8 else if i.1 = 2 then 1
  else if i.1 = 3 then 71 / 72 else if i.1 + 4 = n then 71 / 72 else if i.1 + 3 = n then 1
  else if i.1 + 2 = n then 9 / 8 else if i.1 + 1 = n then 7 / 18 else 1
theorem gaoUnitAN_def (n : ℕ) (i : Fin n) :
    gaoUnitAN n i =
      if i.1 = 0 then 7 / 18 else if i.1 = 1 then 9 / 8 else if i.1 = 2 then 1
      else if i.1 = 3 then 71 / 72 else if i.1 + 4 = n then 71 / 72 else if i.1 + 3 = n then 1
      else if i.1 + 2 = n then 9 / 8 else if i.1 + 1 = n then 7 / 18 else 1 := rfl

/-- Unit-spacing 1D diagonal quadrature weights $\mathcal{A}^M$ on the $(n - 1)$-point staggered
$M$-grid, with boundary weights $[13/12, 7/8, 25/24]$ and interior weights $1$. -/
noncomputable def gaoUnitAM (n : ℕ) (j : Fin (n - 1)) : ℝ :=
  if j.1 = 0 then 13 / 12 else if j.1 = 1 then 7 / 8 else if j.1 = 2 then 25 / 24
  else if j.1 + 3 = n - 1 then 25 / 24 else if j.1 + 2 = n - 1 then 7 / 8
  else if j.1 + 1 = n - 1 then 13 / 12 else 1
theorem gaoUnitAM_def (n : ℕ) (j : Fin (n - 1)) :
    gaoUnitAM n j =
      if j.1 = 0 then 13 / 12 else if j.1 = 1 then 7 / 8 else if j.1 = 2 then 25 / 24
      else if j.1 + 3 = n - 1 then 25 / 24 else if j.1 + 2 = n - 1 then 7 / 8
      else if j.1 + 1 = n - 1 then 13 / 12 else 1 := rfl

/-- Unit-spacing 1D staggered finite difference matrix
$\mathcal{D}^N \in \mathbb{R}^{(n-1)\times n}$ mapping $N$-grid values to $M$-grid derivative
approximations, combining three boundary closure rows at each end with the interior fourth-order
stencil $[1/24, -9/8, 9/8, -1/24]$. -/
noncomputable def gaoUnitDN (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun j i ↦
    if j.1 = 0 then if i.1 = 0 then -79 / 78 else if i.1 = 1 then 27 / 26
      else if i.1 = 2 then -1 / 26 else if i.1 = 3 then 1 / 78 else 0
    else if j.1 = 1 then if i.1 = 0 then 2 / 21 else if i.1 = 1 then -9 / 7
      else if i.1 = 2 then 9 / 7 else if i.1 = 3 then -2 / 21 else 0
    else if j.1 = 2 then if i.1 = 0 then 1 / 75 else if i.1 = 2 then -27 / 25
      else if i.1 = 3 then 83 / 75 else if i.1 = 4 then -1 / 25 else 0
    else if j.1 + 3 = n - 1 then if i.1 + 5 = n then 1 / 25 else if i.1 + 4 = n then -83 / 75
      else if i.1 + 3 = n then 27 / 25 else if i.1 + 1 = n then -1 / 75 else 0
    else if j.1 + 2 = n - 1 then if i.1 + 4 = n then 2 / 21 else if i.1 + 3 = n then -9 / 7
      else if i.1 + 2 = n then 9 / 7 else if i.1 + 1 = n then -2 / 21 else 0
    else if j.1 + 1 = n - 1 then if i.1 + 4 = n then -1 / 78 else if i.1 + 3 = n then 1 / 26
      else if i.1 + 2 = n then -27 / 26 else if i.1 + 1 = n then 79 / 78 else 0
    else if i.1 + 1 = j.1 then 1 / 24 else if i.1 = j.1 then -9 / 8
      else if i.1 = j.1 + 1 then 9 / 8 else if i.1 = j.1 + 2 then -1 / 24 else 0
theorem gaoUnitDN_def (n : ℕ) :
    gaoUnitDN n = Matrix.of fun j i ↦
      if j.1 = 0 then if i.1 = 0 then -79 / 78 else if i.1 = 1 then 27 / 26
        else if i.1 = 2 then -1 / 26 else if i.1 = 3 then 1 / 78 else 0
      else if j.1 = 1 then if i.1 = 0 then 2 / 21 else if i.1 = 1 then -9 / 7
        else if i.1 = 2 then 9 / 7 else if i.1 = 3 then -2 / 21 else 0
      else if j.1 = 2 then if i.1 = 0 then 1 / 75 else if i.1 = 2 then -27 / 25
        else if i.1 = 3 then 83 / 75 else if i.1 = 4 then -1 / 25 else 0
      else if j.1 + 3 = n - 1 then if i.1 + 5 = n then 1 / 25 else if i.1 + 4 = n then -83 / 75
        else if i.1 + 3 = n then 27 / 25 else if i.1 + 1 = n then -1 / 75 else 0
      else if j.1 + 2 = n - 1 then if i.1 + 4 = n then 2 / 21 else if i.1 + 3 = n then -9 / 7
        else if i.1 + 2 = n then 9 / 7 else if i.1 + 1 = n then -2 / 21 else 0
      else if j.1 + 1 = n - 1 then if i.1 + 4 = n then -1 / 78 else if i.1 + 3 = n then 1 / 26
        else if i.1 + 2 = n then -27 / 26 else if i.1 + 1 = n then 79 / 78 else 0
      else if i.1 + 1 = j.1 then 1 / 24 else if i.1 = j.1 then -9 / 8
        else if i.1 = j.1 + 1 then 9 / 8 else if i.1 = j.1 + 2 then -1 / 24 else 0 := rfl
@[simp, grind =] theorem gaoUnitDN_apply (n : ℕ) (j : Fin (n - 1)) (i : Fin n) :
    gaoUnitDN n j i =
      if j.1 = 0 then if i.1 = 0 then -79 / 78 else if i.1 = 1 then 27 / 26
        else if i.1 = 2 then -1 / 26 else if i.1 = 3 then 1 / 78 else 0
      else if j.1 = 1 then if i.1 = 0 then 2 / 21 else if i.1 = 1 then -9 / 7
        else if i.1 = 2 then 9 / 7 else if i.1 = 3 then -2 / 21 else 0
      else if j.1 = 2 then if i.1 = 0 then 1 / 75 else if i.1 = 2 then -27 / 25
        else if i.1 = 3 then 83 / 75 else if i.1 = 4 then -1 / 25 else 0
      else if j.1 + 3 = n - 1 then if i.1 + 5 = n then 1 / 25 else if i.1 + 4 = n then -83 / 75
        else if i.1 + 3 = n then 27 / 25 else if i.1 + 1 = n then -1 / 75 else 0
      else if j.1 + 2 = n - 1 then if i.1 + 4 = n then 2 / 21 else if i.1 + 3 = n then -9 / 7
        else if i.1 + 2 = n then 9 / 7 else if i.1 + 1 = n then -2 / 21 else 0
      else if j.1 + 1 = n - 1 then if i.1 + 4 = n then -1 / 78 else if i.1 + 3 = n then 1 / 26
        else if i.1 + 2 = n then -27 / 26 else if i.1 + 1 = n then 79 / 78 else 0
      else if i.1 + 1 = j.1 then 1 / 24 else if i.1 = j.1 then -9 / 8
        else if i.1 = j.1 + 1 then 9 / 8 else if i.1 = j.1 + 2 then -1 / 24 else 0 := rfl

/-- Unit-spacing 1D staggered finite difference matrix
$\mathcal{D}^M \in \mathbb{R}^{n\times (n-1)}$ mapping $M$-grid values to $N$-grid derivative
approximations, combining four boundary closure rows at each end with the interior fourth-order
stencil $[1/24, -9/8, 9/8, -1/24]$. -/
noncomputable def gaoUnitDM (n : ℕ) : Matrix (Fin n) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then if j.1 = 0 then -2 else if j.1 = 1 then 3 else if j.1 = 2 then -1 else 0
    else if i.1 = 1 then if j.1 = 0 then -1 else if j.1 = 1 then 1 else 0
    else if i.1 = 2 then if j.1 = 0 then 1 / 24 else if j.1 = 1 then -9 / 8
      else if j.1 = 2 then 9 / 8 else if j.1 = 3 then -1 / 24 else 0
    else if i.1 = 3 then if j.1 = 0 then -1 / 71 else if j.1 = 1 then 6 / 71
      else if j.1 = 2 then -83 / 71 else if j.1 = 3 then 81 / 71
      else if j.1 = 4 then -3 / 71 else 0
    else if i.1 + 4 = n then if j.1 + 5 = n - 1 then 3 / 71
      else if j.1 + 4 = n - 1 then -81 / 71 else if j.1 + 3 = n - 1 then 83 / 71
      else if j.1 + 2 = n - 1 then -6 / 71 else if j.1 + 1 = n - 1 then 1 / 71 else 0
    else if i.1 + 3 = n then if j.1 + 4 = n - 1 then 1 / 24
      else if j.1 + 3 = n - 1 then -9 / 8 else if j.1 + 2 = n - 1 then 9 / 8
      else if j.1 + 1 = n - 1 then -1 / 24 else 0
    else if i.1 + 2 = n then if j.1 + 2 = n - 1 then -1
      else if j.1 + 1 = n - 1 then 1 else 0
    else if i.1 + 1 = n then if j.1 + 3 = n - 1 then 1
      else if j.1 + 2 = n - 1 then -3 else if j.1 + 1 = n - 1 then 2 else 0
    else if j.1 + 2 = i.1 then 1 / 24 else if j.1 + 1 = i.1 then -9 / 8
      else if j.1 = i.1 then 9 / 8 else if j.1 = i.1 + 1 then -1 / 24 else 0
theorem gaoUnitDM_def (n : ℕ) :
    gaoUnitDM n = Matrix.of fun i j ↦
      if i.1 = 0 then if j.1 = 0 then -2 else if j.1 = 1 then 3 else if j.1 = 2 then -1 else 0
      else if i.1 = 1 then if j.1 = 0 then -1 else if j.1 = 1 then 1 else 0
      else if i.1 = 2 then if j.1 = 0 then 1 / 24 else if j.1 = 1 then -9 / 8
        else if j.1 = 2 then 9 / 8 else if j.1 = 3 then -1 / 24 else 0
      else if i.1 = 3 then if j.1 = 0 then -1 / 71 else if j.1 = 1 then 6 / 71
        else if j.1 = 2 then -83 / 71 else if j.1 = 3 then 81 / 71
        else if j.1 = 4 then -3 / 71 else 0
      else if i.1 + 4 = n then if j.1 + 5 = n - 1 then 3 / 71
        else if j.1 + 4 = n - 1 then -81 / 71 else if j.1 + 3 = n - 1 then 83 / 71
        else if j.1 + 2 = n - 1 then -6 / 71 else if j.1 + 1 = n - 1 then 1 / 71 else 0
      else if i.1 + 3 = n then if j.1 + 4 = n - 1 then 1 / 24
        else if j.1 + 3 = n - 1 then -9 / 8 else if j.1 + 2 = n - 1 then 9 / 8
        else if j.1 + 1 = n - 1 then -1 / 24 else 0
      else if i.1 + 2 = n then if j.1 + 2 = n - 1 then -1
        else if j.1 + 1 = n - 1 then 1 else 0
      else if i.1 + 1 = n then if j.1 + 3 = n - 1 then 1
        else if j.1 + 2 = n - 1 then -3 else if j.1 + 1 = n - 1 then 2 else 0
      else if j.1 + 2 = i.1 then 1 / 24 else if j.1 + 1 = i.1 then -9 / 8
        else if j.1 = i.1 then 9 / 8 else if j.1 = i.1 + 1 then -1 / 24 else 0 := rfl
@[simp, grind =] theorem gaoUnitDM_apply (n : ℕ) (i : Fin n) (j : Fin (n - 1)) :
    gaoUnitDM n i j =
      if i.1 = 0 then if j.1 = 0 then -2 else if j.1 = 1 then 3 else if j.1 = 2 then -1 else 0
      else if i.1 = 1 then if j.1 = 0 then -1 else if j.1 = 1 then 1 else 0
      else if i.1 = 2 then if j.1 = 0 then 1 / 24 else if j.1 = 1 then -9 / 8
        else if j.1 = 2 then 9 / 8 else if j.1 = 3 then -1 / 24 else 0
      else if i.1 = 3 then if j.1 = 0 then -1 / 71 else if j.1 = 1 then 6 / 71
        else if j.1 = 2 then -83 / 71 else if j.1 = 3 then 81 / 71
        else if j.1 = 4 then -3 / 71 else 0
      else if i.1 + 4 = n then if j.1 + 5 = n - 1 then 3 / 71
        else if j.1 + 4 = n - 1 then -81 / 71 else if j.1 + 3 = n - 1 then 83 / 71
        else if j.1 + 2 = n - 1 then -6 / 71 else if j.1 + 1 = n - 1 then 1 / 71 else 0
      else if i.1 + 3 = n then if j.1 + 4 = n - 1 then 1 / 24
        else if j.1 + 3 = n - 1 then -9 / 8 else if j.1 + 2 = n - 1 then 9 / 8
        else if j.1 + 1 = n - 1 then -1 / 24 else 0
      else if i.1 + 2 = n then if j.1 + 2 = n - 1 then -1
        else if j.1 + 1 = n - 1 then 1 else 0
      else if i.1 + 1 = n then if j.1 + 3 = n - 1 then 1
        else if j.1 + 2 = n - 1 then -3 else if j.1 + 1 = n - 1 then 2 else 0
      else if j.1 + 2 = i.1 then 1 / 24 else if j.1 + 1 = i.1 then -9 / 8
        else if j.1 = i.1 then 9 / 8 else if j.1 = i.1 + 1 then -1 / 24 else 0 := rfl

/-- Canonical left-endpoint unit vector $\mathcal{E}^L \in \mathbb{R}^n$ on the primal $N$-grid. -/
def gaoEL (n : ℕ) (i : Fin n) : ℝ := if i.1 = 0 then 1 else 0
theorem gaoEL_def (n : ℕ) (i : Fin n) : gaoEL n i = if i.1 = 0 then 1 else 0 := rfl

/-- Canonical right-endpoint unit vector $\mathcal{E}^R \in \mathbb{R}^n$ on the primal $N$-grid. -/
def gaoER (n : ℕ) (i : Fin n) : ℝ := if i.1 + 1 = n then 1 else 0
theorem gaoER_def (n : ℕ) (i : Fin n) : gaoER n i = if i.1 + 1 = n then 1 else 0 := rfl

/-- Left-boundary extrapolation vector $\mathcal{P}^L \in \mathbb{R}^{n-1}$ on the staggered
$M$-grid with three-point stencil $[15/8, -5/4, 3/8, 0, \dots, 0]$. -/
noncomputable def gaoPL (n : ℕ) (j : Fin (n - 1)) : ℝ :=
  if j.1 = 0 then 15 / 8 else if j.1 = 1 then -5 / 4 else if j.1 = 2 then 3 / 8 else 0
theorem gaoPL_def (n : ℕ) (j : Fin (n - 1)) :
    gaoPL n j =
      if j.1 = 0 then 15 / 8 else if j.1 = 1 then -5 / 4 else if j.1 = 2 then 3 / 8 else 0 := rfl

/-- Right-boundary extrapolation vector $\mathcal{P}^R \in \mathbb{R}^{n-1}$ on the staggered
$M$-grid with three-point stencil $[0, \dots, 0, 3/8, -5/4, 15/8]$. -/
noncomputable def gaoPR (n : ℕ) (j : Fin (n - 1)) : ℝ :=
  if j.1 + 1 = n - 1 then 15 / 8 else if j.1 + 2 = n - 1 then -5 / 4
  else if j.1 + 3 = n - 1 then 3 / 8 else 0
theorem gaoPR_def (n : ℕ) (j : Fin (n - 1)) :
    gaoPR n j =
      if j.1 + 1 = n - 1 then 15 / 8 else if j.1 + 2 = n - 1 then -5 / 4
      else if j.1 + 3 = n - 1 then 3 / 8 else 0 := rfl

/-- Mesh-scaled 1D primal quadrature weights $\mathcal{A}^N = \Delta x \cdot \mathcal{A}^N_1$ for
grid spacing `dx`. -/
noncomputable def gaoAN (n : ℕ) (dx : ℝ) : Fin n → ℝ := dx • gaoUnitAN n
theorem gaoAN_def (n : ℕ) (dx : ℝ) : gaoAN n dx = dx • gaoUnitAN n := rfl
@[simp, grind =] theorem gaoAN_apply (n : ℕ) (dx : ℝ) (i : Fin n) :
    gaoAN n dx i = dx * gaoUnitAN n i := rfl

/-- Mesh-scaled 1D staggered quadrature weights $\mathcal{A}^M = \Delta x \cdot \mathcal{A}^M_1$
for grid spacing `dx`. -/
noncomputable def gaoAM (n : ℕ) (dx : ℝ) : Fin (n - 1) → ℝ := dx • gaoUnitAM n
theorem gaoAM_def (n : ℕ) (dx : ℝ) : gaoAM n dx = dx • gaoUnitAM n := rfl
@[simp, grind =] theorem gaoAM_apply (n : ℕ) (dx : ℝ) (j : Fin (n - 1)) :
    gaoAM n dx j = dx * gaoUnitAM n j := rfl

/-- Mesh-scaled 1D primal-to-staggered finite difference operator
$\mathcal{D}^N = (\Delta x)^{-1} \mathcal{D}^N_1$ for grid spacing `dx`. -/
noncomputable def gaoDN (n : ℕ) (dx : ℝ) : Matrix (Fin (n - 1)) (Fin n) ℝ := dx⁻¹ • gaoUnitDN n
theorem gaoDN_def (n : ℕ) (dx : ℝ) : gaoDN n dx = dx⁻¹ • gaoUnitDN n := rfl
@[simp, grind =] theorem gaoDN_apply (n : ℕ) (dx : ℝ) (j : Fin (n - 1)) (i : Fin n) :
    gaoDN n dx j i = dx⁻¹ * gaoUnitDN n j i := rfl

/-- Mesh-scaled 1D staggered-to-primal finite difference operator
$\mathcal{D}^M = (\Delta x)^{-1} \mathcal{D}^M_1$ for grid spacing `dx`. -/
noncomputable def gaoDM (n : ℕ) (dx : ℝ) : Matrix (Fin n) (Fin (n - 1)) ℝ := dx⁻¹ • gaoUnitDM n
theorem gaoDM_def (n : ℕ) (dx : ℝ) : gaoDM n dx = dx⁻¹ • gaoUnitDM n := rfl
@[simp, grind =] theorem gaoDM_apply (n : ℕ) (dx : ℝ) (i : Fin n) (j : Fin (n - 1)) :
    gaoDM n dx i j = dx⁻¹ * gaoUnitDM n i j := rfl

/-- Strict positivity of every unit-spacing primal quadrature weight `gaoUnitAN n i`. -/
theorem gaoUnitAN_pos (n : ℕ) (i : Fin n) : 0 < gaoUnitAN n i := by
  rw [gaoUnitAN_def]; split_ifs <;> norm_num

/-- Strict positivity of every unit-spacing staggered quadrature weight `gaoUnitAM n j`. -/
theorem gaoUnitAM_pos (n : ℕ) (j : Fin (n - 1)) : 0 < gaoUnitAM n j := by
  rw [gaoUnitAM_def]; split_ifs <;> norm_num

/-- Strict positivity of every mesh-scaled primal quadrature weight `gaoAN n dx i` for `0 < dx`. -/
theorem gaoAN_pos {n : ℕ} {dx : ℝ} (hdx : 0 < dx) (i : Fin n) : 0 < gaoAN n dx i :=
  mul_pos hdx (gaoUnitAN_pos n i)

/-- Strict positivity of every mesh-scaled staggered quadrature weight `gaoAM n dx j` for
`0 < dx`. -/
theorem gaoAM_pos {n : ℕ} {dx : ℝ} (hdx : 0 < dx) (j : Fin (n - 1)) : 0 < gaoAM n dx j :=
  mul_pos hdx (gaoUnitAM_pos n j)

/-- In the interior of the $N$-grid (`4 ≤ i.1` and `i.1 + 4 < n`), `gaoAN n dx` reduces to the
uniform grid spacing `dx`. -/
theorem gaoAN_interior {n : ℕ} {i : Fin n} (hi_lo : 4 ≤ i.1) (hi_hi : i.1 + 4 < n) (dx : ℝ) :
    gaoAN n dx i = dx := by
  rw [gaoAN_apply, gaoUnitAN_def]
  simp only [show ¬ i.1 = 0 by omega, show ¬ i.1 = 1 by omega, show ¬ i.1 = 2 by omega,
    show ¬ i.1 = 3 by omega, show ¬ i.1 + 4 = n by omega, show ¬ i.1 + 3 = n by omega,
    show ¬ i.1 + 2 = n by omega, show ¬ i.1 + 1 = n by omega, ↓reduceIte, mul_one]

/-- In the interior of the $M$-grid (`3 ≤ j.1` and `j.1 + 3 < n - 1`), `gaoAM n dx` reduces to the
uniform grid spacing `dx`. -/
theorem gaoAM_interior {n : ℕ} {j : Fin (n - 1)} (hj_lo : 3 ≤ j.1) (hj_hi : j.1 + 3 < n - 1)
    (dx : ℝ) : gaoAM n dx j = dx := by
  rw [gaoAM_apply, gaoUnitAM_def]
  simp only [show ¬ j.1 = 0 by omega, show ¬ j.1 = 1 by omega, show ¬ j.1 = 2 by omega,
    show ¬ j.1 + 3 = n - 1 by omega, show ¬ j.1 + 2 = n - 1 by omega,
    show ¬ j.1 + 1 = n - 1 by omega, ↓reduceIte, mul_one]

/-- Dot product with `gaoEL n` extracts the left-boundary component `σ ⟨0, hn⟩`. -/
theorem gaoEL_dotProduct {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ) :
    gaoEL n ⬝ᵥ σ = σ ⟨0, hn⟩ := by
  simp only [dotProduct, gaoEL_def, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb; exact ite_eq_right (c := b.1 = 0) fun h0 ↦ hb (Fin.ext h0)
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Dot product with `gaoER n` extracts the right-boundary component `σ ⟨n - 1, _⟩`. -/
theorem gaoER_dotProduct {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ) :
    gaoER n ⬝ᵥ σ = σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  simp only [dotProduct, gaoER_def, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
  · exact ite_eq_left (c := (n - 1 : ℕ) + 1 = n) (by omega)
  · intro b _ hb
    exact ite_eq_right (c := b.1 + 1 = n) fun hlast ↦ hb (Fin.ext (by simp only; omega))
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-! ### 2. Row Reductions, Reversal Symmetry, SBP Identity, and Erratum Repair -/
private lemma gaoUnitAN_val {n : ℕ} (i : Fin n) :
    (i.1 = 0 → gaoUnitAN n i = 7 / 18) ∧ (i.1 = 1 → gaoUnitAN n i = 9 / 8) ∧
    (i.1 = 2 → gaoUnitAN n i = 1) ∧ (i.1 = 3 → gaoUnitAN n i = 71 / 72) ∧
    (8 ≤ n → i.1 + 4 = n → gaoUnitAN n i = 71 / 72) ∧
    (8 ≤ n → i.1 + 3 = n → gaoUnitAN n i = 1) ∧
    (8 ≤ n → i.1 + 2 = n → gaoUnitAN n i = 9 / 8) ∧
    (8 ≤ n → i.1 + 1 = n → gaoUnitAN n i = 7 / 18) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp only [gaoUnitAN_def, h, ↓reduceIte]
  · intro h; simp only [gaoUnitAN_def, h, show ¬ (1 : ℕ) = 0 by omega, ↓reduceIte]
  · intro h; simp only [gaoUnitAN_def, h, show ¬ (2 : ℕ) = 0 by omega,
      show ¬ (2 : ℕ) = 1 by omega, ↓reduceIte]
  · intro h; simp only [gaoUnitAN_def, h, show ¬ (3 : ℕ) = 0 by omega,
      show ¬ (3 : ℕ) = 1 by omega, show ¬ (3 : ℕ) = 2 by omega, ↓reduceIte]
  · intro hn h; simp only [gaoUnitAN_def, h, show ¬ i.1 = 0 by omega, show ¬ i.1 = 1 by omega,
      show ¬ i.1 = 2 by omega, show ¬ i.1 = 3 by omega, ↓reduceIte]
  · intro hn h; simp only [gaoUnitAN_def, h, show ¬ i.1 = 0 by omega, show ¬ i.1 = 1 by omega,
      show ¬ i.1 = 2 by omega, show ¬ i.1 = 3 by omega, show ¬ i.1 + 4 = n by omega, ↓reduceIte]
  · intro hn h; simp only [gaoUnitAN_def, h, show ¬ i.1 = 0 by omega, show ¬ i.1 = 1 by omega,
      show ¬ i.1 = 2 by omega, show ¬ i.1 = 3 by omega, show ¬ i.1 + 4 = n by omega,
      show ¬ i.1 + 3 = n by omega, ↓reduceIte]
  · intro hn h; simp only [gaoUnitAN_def, h, show ¬ i.1 = 0 by omega, show ¬ i.1 = 1 by omega,
      show ¬ i.1 = 2 by omega, show ¬ i.1 = 3 by omega, show ¬ i.1 + 4 = n by omega,
      show ¬ i.1 + 3 = n by omega, show ¬ i.1 + 2 = n by omega, ↓reduceIte]
private lemma gaoUnitAM_val {n : ℕ} (j : Fin (n - 1)) :
    (j.1 = 0 → gaoUnitAM n j = 13 / 12) ∧ (j.1 = 1 → gaoUnitAM n j = 7 / 8) ∧
    (j.1 = 2 → gaoUnitAM n j = 25 / 24) ∧
    (8 ≤ n → j.1 + 3 = n - 1 → gaoUnitAM n j = 25 / 24) ∧
    (8 ≤ n → j.1 + 2 = n - 1 → gaoUnitAM n j = 7 / 8) ∧
    (8 ≤ n → j.1 + 1 = n - 1 → gaoUnitAM n j = 13 / 12) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp only [gaoUnitAM_def, h, ↓reduceIte]
  · intro h; simp only [gaoUnitAM_def, h, show ¬ (1 : ℕ) = 0 by omega, ↓reduceIte]
  · intro h; simp only [gaoUnitAM_def, h, show ¬ (2 : ℕ) = 0 by omega,
      show ¬ (2 : ℕ) = 1 by omega, ↓reduceIte]
  · intro hn h; simp only [gaoUnitAM_def, h, show ¬ j.1 = 0 by omega, show ¬ j.1 = 1 by omega,
      show ¬ j.1 = 2 by omega, ↓reduceIte]
  · intro hn h; simp only [gaoUnitAM_def, h, show ¬ j.1 = 0 by omega, show ¬ j.1 = 1 by omega,
      show ¬ j.1 = 2 by omega, show ¬ j.1 + 3 = n - 1 by omega, ↓reduceIte]
  · intro hn h; simp only [gaoUnitAM_def, h, show ¬ j.1 = 0 by omega, show ¬ j.1 = 1 by omega,
      show ¬ j.1 = 2 by omega, show ¬ j.1 + 3 = n - 1 by omega, show ¬ j.1 + 2 = n - 1 by omega,
      ↓reduceIte]
private lemma gaoUnitDN_ge3 {n : ℕ} {j : Fin (n - 1)} (hj3 : 3 ≤ j.1) (i : Fin n) :
    gaoUnitDN n j i =
      if j.1 + 3 = n - 1 then if i.1 + 5 = n then 1 / 25 else if i.1 + 4 = n then -83 / 75
        else if i.1 + 3 = n then 27 / 25 else if i.1 + 1 = n then -1 / 75 else 0
      else if j.1 + 2 = n - 1 then if i.1 + 4 = n then 2 / 21 else if i.1 + 3 = n then -9 / 7
        else if i.1 + 2 = n then 9 / 7 else if i.1 + 1 = n then -2 / 21 else 0
      else if j.1 + 1 = n - 1 then if i.1 + 4 = n then -1 / 78 else if i.1 + 3 = n then 1 / 26
        else if i.1 + 2 = n then -27 / 26 else if i.1 + 1 = n then 79 / 78 else 0
      else if i.1 + 1 = j.1 then 1 / 24 else if i.1 = j.1 then -9 / 8
        else if i.1 = j.1 + 1 then 9 / 8 else if i.1 = j.1 + 2 then -1 / 24 else 0 := by
  rw [gaoUnitDN_apply, ite_eq_right (c := j.1 = 0) (by omega),
    ite_eq_right (c := j.1 = 1) (by omega), ite_eq_right (c := j.1 = 2) (by omega)]
private lemma gaoUnitDN_row0 {n : ℕ} {j : Fin (n - 1)} (h : j.1 = 0) (i : Fin n) :
    gaoUnitDN n j i = if i.1 = 0 then -79 / 78 else if i.1 = 1 then 27 / 26
      else if i.1 = 2 then -1 / 26 else if i.1 = 3 then 1 / 78 else 0 := by
  rw [gaoUnitDN_apply, ite_eq_left (c := j.1 = 0) h]
private lemma gaoUnitDN_row1 {n : ℕ} {j : Fin (n - 1)} (h : j.1 = 1) (i : Fin n) :
    gaoUnitDN n j i = if i.1 = 0 then 2 / 21 else if i.1 = 1 then -9 / 7
      else if i.1 = 2 then 9 / 7 else if i.1 = 3 then -2 / 21 else 0 := by
  rw [gaoUnitDN_apply, ite_eq_right (c := j.1 = 0) (by omega), ite_eq_left (c := j.1 = 1) h]
private lemma gaoUnitDN_row2 {n : ℕ} {j : Fin (n - 1)} (h : j.1 = 2) (i : Fin n) :
    gaoUnitDN n j i = if i.1 = 0 then 1 / 75 else if i.1 = 2 then -27 / 25
      else if i.1 = 3 then 83 / 75 else if i.1 = 4 then -1 / 25 else 0 := by
  rw [gaoUnitDN_apply, ite_eq_right (c := j.1 = 0) (by omega),
    ite_eq_right (c := j.1 = 1) (by omega), ite_eq_left (c := j.1 = 2) h]
private lemma gaoUnitDN_bot3 {n : ℕ} (hn : 8 ≤ n) {j : Fin (n - 1)} (h : j.1 + 3 = n - 1)
    (i : Fin n) :
    gaoUnitDN n j i = if i.1 + 5 = n then 1 / 25 else if i.1 + 4 = n then -83 / 75
      else if i.1 + 3 = n then 27 / 25 else if i.1 + 1 = n then -1 / 75 else 0 := by
  rw [gaoUnitDN_ge3 (by omega), ite_eq_left (c := j.1 + 3 = n - 1) h]
private lemma gaoUnitDN_bot2 {n : ℕ} (hn : 8 ≤ n) {j : Fin (n - 1)} (h : j.1 + 2 = n - 1)
    (i : Fin n) :
    gaoUnitDN n j i = if i.1 + 4 = n then 2 / 21 else if i.1 + 3 = n then -9 / 7
      else if i.1 + 2 = n then 9 / 7 else if i.1 + 1 = n then -2 / 21 else 0 := by
  rw [gaoUnitDN_ge3 (by omega), ite_eq_right (c := j.1 + 3 = n - 1) (by omega),
    ite_eq_left (c := j.1 + 2 = n - 1) h]
private lemma gaoUnitDN_bot1 {n : ℕ} (hn : 8 ≤ n) {j : Fin (n - 1)} (h : j.1 + 1 = n - 1)
    (i : Fin n) :
    gaoUnitDN n j i = if i.1 + 4 = n then -1 / 78 else if i.1 + 3 = n then 1 / 26
      else if i.1 + 2 = n then -27 / 26 else if i.1 + 1 = n then 79 / 78 else 0 := by
  rw [gaoUnitDN_ge3 (by omega), ite_eq_right (c := j.1 + 3 = n - 1) (by omega),
    ite_eq_right (c := j.1 + 2 = n - 1) (by omega), ite_eq_left (c := j.1 + 1 = n - 1) h]
private lemma gaoUnitDN_int {n : ℕ} {j : Fin (n - 1)} (hlo : 3 ≤ j.1) (hhi : j.1 + 3 < n - 1)
    (i : Fin n) :
    gaoUnitDN n j i = if i.1 + 1 = j.1 then 1 / 24 else if i.1 = j.1 then -9 / 8
      else if i.1 = j.1 + 1 then 9 / 8 else if i.1 = j.1 + 2 then -1 / 24 else 0 := by
  rw [gaoUnitDN_ge3 hlo, ite_eq_right (c := j.1 + 3 = n - 1) (by omega),
    ite_eq_right (c := j.1 + 2 = n - 1) (by omega), ite_eq_right (c := j.1 + 1 = n - 1) (by omega)]
private lemma gaoUnitDM_ge4 {n : ℕ} {i : Fin n} (hi4 : 4 ≤ i.1) (j : Fin (n - 1)) :
    gaoUnitDM n i j =
      if i.1 + 4 = n then if j.1 + 5 = n - 1 then 3 / 71
        else if j.1 + 4 = n - 1 then -81 / 71 else if j.1 + 3 = n - 1 then 83 / 71
        else if j.1 + 2 = n - 1 then -6 / 71 else if j.1 + 1 = n - 1 then 1 / 71 else 0
      else if i.1 + 3 = n then if j.1 + 4 = n - 1 then 1 / 24
        else if j.1 + 3 = n - 1 then -9 / 8 else if j.1 + 2 = n - 1 then 9 / 8
        else if j.1 + 1 = n - 1 then -1 / 24 else 0
      else if i.1 + 2 = n then if j.1 + 2 = n - 1 then -1 else if j.1 + 1 = n - 1 then 1 else 0
      else if i.1 + 1 = n then if j.1 + 3 = n - 1 then 1 else if j.1 + 2 = n - 1 then -3
        else if j.1 + 1 = n - 1 then 2 else 0
      else if j.1 + 2 = i.1 then 1 / 24 else if j.1 + 1 = i.1 then -9 / 8
        else if j.1 = i.1 then 9 / 8 else if j.1 = i.1 + 1 then -1 / 24 else 0 := by
  rw [gaoUnitDM_apply, ite_eq_right (c := i.1 = 0) (by omega),
    ite_eq_right (c := i.1 = 1) (by omega), ite_eq_right (c := i.1 = 2) (by omega),
    ite_eq_right (c := i.1 = 3) (by omega)]
private lemma gaoUnitDM_row0 {n : ℕ} {i : Fin n} (h : i.1 = 0) (j : Fin (n - 1)) :
    gaoUnitDM n i j = if j.1 = 0 then -2 else if j.1 = 1 then 3 else if j.1 = 2 then -1 else 0 := by
  rw [gaoUnitDM_apply, ite_eq_left (c := i.1 = 0) h]
private lemma gaoUnitDM_row1 {n : ℕ} {i : Fin n} (h : i.1 = 1) (j : Fin (n - 1)) :
    gaoUnitDM n i j = if j.1 = 0 then -1 else if j.1 = 1 then 1 else 0 := by
  rw [gaoUnitDM_apply, ite_eq_right (c := i.1 = 0) (by omega), ite_eq_left (c := i.1 = 1) h]
private lemma gaoUnitDM_row2 {n : ℕ} {i : Fin n} (h : i.1 = 2) (j : Fin (n - 1)) :
    gaoUnitDM n i j = if j.1 = 0 then 1 / 24 else if j.1 = 1 then -9 / 8
      else if j.1 = 2 then 9 / 8 else if j.1 = 3 then -1 / 24 else 0 := by
  rw [gaoUnitDM_apply, ite_eq_right (c := i.1 = 0) (by omega),
    ite_eq_right (c := i.1 = 1) (by omega), ite_eq_left (c := i.1 = 2) h]
private lemma gaoUnitDM_row3 {n : ℕ} {i : Fin n} (h : i.1 = 3) (j : Fin (n - 1)) :
    gaoUnitDM n i j = if j.1 = 0 then -1 / 71 else if j.1 = 1 then 6 / 71
      else if j.1 = 2 then -83 / 71 else if j.1 = 3 then 81 / 71
      else if j.1 = 4 then -3 / 71 else 0 := by
  rw [gaoUnitDM_apply, ite_eq_right (c := i.1 = 0) (by omega),
    ite_eq_right (c := i.1 = 1) (by omega), ite_eq_right (c := i.1 = 2) (by omega),
    ite_eq_left (c := i.1 = 3) h]
private lemma gaoUnitDM_bot4 {n : ℕ} (hn : 8 ≤ n) {i : Fin n} (h : i.1 + 4 = n)
    (j : Fin (n - 1)) :
    gaoUnitDM n i j = if j.1 + 5 = n - 1 then 3 / 71 else if j.1 + 4 = n - 1 then -81 / 71
      else if j.1 + 3 = n - 1 then 83 / 71 else if j.1 + 2 = n - 1 then -6 / 71
      else if j.1 + 1 = n - 1 then 1 / 71 else 0 := by
  rw [gaoUnitDM_ge4 (by omega), ite_eq_left (c := i.1 + 4 = n) h]
private lemma gaoUnitDM_bot3 {n : ℕ} (hn : 8 ≤ n) {i : Fin n} (h : i.1 + 3 = n)
    (j : Fin (n - 1)) :
    gaoUnitDM n i j = if j.1 + 4 = n - 1 then 1 / 24 else if j.1 + 3 = n - 1 then -9 / 8
      else if j.1 + 2 = n - 1 then 9 / 8 else if j.1 + 1 = n - 1 then -1 / 24 else 0 := by
  rw [gaoUnitDM_ge4 (by omega), ite_eq_right (c := i.1 + 4 = n) (by omega),
    ite_eq_left (c := i.1 + 3 = n) h]
private lemma gaoUnitDM_bot2 {n : ℕ} (hn : 8 ≤ n) {i : Fin n} (h : i.1 + 2 = n)
    (j : Fin (n - 1)) :
    gaoUnitDM n i j = if j.1 + 2 = n - 1 then -1 else if j.1 + 1 = n - 1 then 1 else 0 := by
  rw [gaoUnitDM_ge4 (by omega), ite_eq_right (c := i.1 + 4 = n) (by omega),
    ite_eq_right (c := i.1 + 3 = n) (by omega), ite_eq_left (c := i.1 + 2 = n) h]
private lemma gaoUnitDM_bot1 {n : ℕ} (hn : 8 ≤ n) {i : Fin n} (h : i.1 + 1 = n)
    (j : Fin (n - 1)) :
    gaoUnitDM n i j = if j.1 + 3 = n - 1 then 1 else if j.1 + 2 = n - 1 then -3
      else if j.1 + 1 = n - 1 then 2 else 0 := by
  rw [gaoUnitDM_ge4 (by omega), ite_eq_right (c := i.1 + 4 = n) (by omega),
    ite_eq_right (c := i.1 + 3 = n) (by omega), ite_eq_right (c := i.1 + 2 = n) (by omega),
    ite_eq_left (c := i.1 + 1 = n) h]
private lemma gaoUnitDM_int {n : ℕ} {i : Fin n} (hlo : 4 ≤ i.1) (hhi : i.1 + 4 < n)
    (j : Fin (n - 1)) :
    gaoUnitDM n i j = if j.1 + 2 = i.1 then 1 / 24 else if j.1 + 1 = i.1 then -9 / 8
      else if j.1 = i.1 then 9 / 8 else if j.1 = i.1 + 1 then -1 / 24 else 0 := by
  rw [gaoUnitDM_ge4 hlo, ite_eq_right (c := i.1 + 4 = n) (by omega),
    ite_eq_right (c := i.1 + 3 = n) (by omega), ite_eq_right (c := i.1 + 2 = n) (by omega),
    ite_eq_right (c := i.1 + 1 = n) (by omega)]
private lemma ite2_neg_iff {p0 p1 q0 q1 : Prop}
    [Decidable p0] [Decidable p1] [Decidable q0] [Decidable q1]
    (h0 : p0 ↔ q1) (h1 : p1 ↔ q0) (hq01 : q0 → ¬ q1) {a0 a1 b0 b1 : ℝ}
    (ha0 : a0 = -b1) (ha1 : a1 = -b0) :
    (if p0 then a0 else if p1 then a1 else 0) = -(if q0 then b0 else if q1 then b1 else 0) := by
  by_cases hq0 : q0
  · rw [ite_eq_left (c := q0) hq0, ite_eq_right (c := p0) (mt h0.mp (hq01 hq0)),
      ite_eq_left (c := p1) (h1.mpr hq0), ha1]
  · by_cases hq1 : q1
    · rw [ite_eq_right (c := q0) hq0, ite_eq_left (c := q1) hq1, ite_eq_left (c := p0) (h0.mpr hq1),
        ha0]
    · rw [ite_eq_right (c := q0) hq0, ite_eq_right (c := q1) hq1,
        ite_eq_right (c := p0) (mt h0.mp hq1), ite_eq_right (c := p1) (mt h1.mp hq0), neg_zero]
private lemma ite3_neg_iff {p0 p1 p2 q0 q1 q2 : Prop}
    [Decidable p0] [Decidable p1] [Decidable p2] [Decidable q0] [Decidable q1] [Decidable q2]
    (h0 : p0 ↔ q2) (h1 : p1 ↔ q1) (h2 : p2 ↔ q0)
    (hq01 : q0 → ¬ q1) (hq02 : q0 → ¬ q2) (hq12 : q1 → ¬ q2) {a0 a1 a2 b0 b1 b2 : ℝ}
    (ha0 : a0 = -b2) (ha1 : a1 = -b1) (ha2 : a2 = -b0) :
    (if p0 then a0 else if p1 then a1 else if p2 then a2 else 0) =
      -(if q0 then b0 else if q1 then b1 else if q2 then b2 else 0) := by
  by_cases hq0 : q0
  · rw [ite_eq_left (c := q0) hq0, ite_eq_right (c := p0) (mt h0.mp (hq02 hq0)),
      ite_eq_right (c := p1) (mt h1.mp (hq01 hq0)), ite_eq_left (c := p2) (h2.mpr hq0), ha2]
  · rw [ite_eq_right (c := q0) hq0, ite_eq_right (c := p2) (mt h2.mp hq0)]
    exact ite2_neg_iff h0 h1 hq12 ha0 ha1
private lemma ite4_neg_iff {p0 p1 p2 p3 q0 q1 q2 q3 : Prop}
    [Decidable p0] [Decidable p1] [Decidable p2] [Decidable p3]
    [Decidable q0] [Decidable q1] [Decidable q2] [Decidable q3]
    (h0 : p0 ↔ q3) (h1 : p1 ↔ q2) (h2 : p2 ↔ q1) (h3 : p3 ↔ q0)
    (hq01 : q0 → ¬ q1) (hq02 : q0 → ¬ q2) (hq03 : q0 → ¬ q3)
    (hq12 : q1 → ¬ q2) (hq13 : q1 → ¬ q3) (hq23 : q2 → ¬ q3)
    {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ}
    (ha0 : a0 = -b3) (ha1 : a1 = -b2) (ha2 : a2 = -b1) (ha3 : a3 = -b0) :
    (if p0 then a0 else if p1 then a1 else if p2 then a2 else if p3 then a3 else 0) =
      -(if q0 then b0 else if q1 then b1 else if q2 then b2 else if q3 then b3 else 0) := by
  by_cases hq0 : q0
  · rw [ite_eq_left (c := q0) hq0, ite_eq_right (c := p0) (mt h0.mp (hq03 hq0)),
      ite_eq_right (c := p1) (mt h1.mp (hq02 hq0)),
      ite_eq_right (c := p2) (mt h2.mp (hq01 hq0)), ite_eq_left (c := p3) (h3.mpr hq0), ha3]
  · rw [ite_eq_right (c := q0) hq0, ite_eq_right (c := p3) (mt h3.mp hq0)]
    exact ite3_neg_iff h0 h1 h2 hq12 hq13 hq23 ha0 ha1 ha2
private lemma ite5_neg_iff {p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : Prop}
    [Decidable p0] [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4]
    [Decidable q0] [Decidable q1] [Decidable q2] [Decidable q3] [Decidable q4]
    (h0 : p0 ↔ q4) (h1 : p1 ↔ q3) (h2 : p2 ↔ q2) (h3 : p3 ↔ q1) (h4 : p4 ↔ q0)
    (hq01 : q0 → ¬ q1) (hq02 : q0 → ¬ q2) (hq03 : q0 → ¬ q3) (hq04 : q0 → ¬ q4)
    (hq12 : q1 → ¬ q2) (hq13 : q1 → ¬ q3) (hq14 : q1 → ¬ q4)
    (hq23 : q2 → ¬ q3) (hq24 : q2 → ¬ q4) (hq34 : q3 → ¬ q4)
    {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ}
    (ha0 : a0 = -b4) (ha1 : a1 = -b3) (ha2 : a2 = -b2) (ha3 : a3 = -b1) (ha4 : a4 = -b0) :
    (if p0 then a0 else if p1 then a1 else if p2 then a2 else if p3 then a3
      else if p4 then a4 else 0) =
      -(if q0 then b0 else if q1 then b1 else if q2 then b2 else if q3 then b3
        else if q4 then b4 else 0) := by
  by_cases hq0 : q0
  · rw [ite_eq_left (c := q0) hq0, ite_eq_right (c := p0) (mt h0.mp (hq04 hq0)),
      ite_eq_right (c := p1) (mt h1.mp (hq03 hq0)),
      ite_eq_right (c := p2) (mt h2.mp (hq02 hq0)),
      ite_eq_right (c := p3) (mt h3.mp (hq01 hq0)), ite_eq_left (c := p4) (h4.mpr hq0), ha4]
  · rw [ite_eq_right (c := q0) hq0, ite_eq_right (c := p4) (mt h4.mp hq0)]
    exact ite4_neg_iff h0 h1 h2 h3 hq12 hq13 hq14 hq23 hq24 hq34 ha0 ha1 ha2 ha3

/-- Centrosymmetry of `gaoUnitAN` under order reversal `Fin.rev` on `Fin n` for `8 ≤ n`. -/
theorem gaoUnitAN_rev {n : ℕ} (hn : 8 ≤ n) (i : Fin n) :
    gaoUnitAN n (Fin.rev i) = gaoUnitAN n i := by
  have hi : i.1 < n := i.2
  have hr : (Fin.rev i).1 = n - (i.1 + 1) := Fin.val_rev i
  rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ (4 ≤ i.1 ∧ i.1 + 4 < n) ∨
      i.1 + 4 = n ∨ i.1 + 3 = n ∨ i.1 + 2 = n ∨ i.1 + 1 = n) with
    h | h | h | h | ⟨hlo, hhi⟩ | h | h | h | h
  · rw [(gaoUnitAN_val (Fin.rev i)).2.2.2.2.2.2.2 hn (by omega), (gaoUnitAN_val i).1 h]
  · rw [(gaoUnitAN_val (Fin.rev i)).2.2.2.2.2.2.1 hn (by omega), (gaoUnitAN_val i).2.1 h]
  · rw [(gaoUnitAN_val (Fin.rev i)).2.2.2.2.2.1 hn (by omega), (gaoUnitAN_val i).2.2.1 h]
  · rw [(gaoUnitAN_val (Fin.rev i)).2.2.2.2.1 hn (by omega), (gaoUnitAN_val i).2.2.2.1 h]
  · have h1 := gaoAN_interior (by omega : 4 ≤ (Fin.rev i).1) (by omega : (Fin.rev i).1 + 4 < n) 1
    have h2 := gaoAN_interior hlo hhi 1
    simpa only [gaoAN_apply, one_mul] using h1.trans h2.symm
  · rw [(gaoUnitAN_val (Fin.rev i)).2.2.2.1 (by omega), (gaoUnitAN_val i).2.2.2.2.1 hn h]
  · rw [(gaoUnitAN_val (Fin.rev i)).2.2.1 (by omega), (gaoUnitAN_val i).2.2.2.2.2.1 hn h]
  · rw [(gaoUnitAN_val (Fin.rev i)).2.1 (by omega), (gaoUnitAN_val i).2.2.2.2.2.2.1 hn h]
  · rw [(gaoUnitAN_val (Fin.rev i)).1 (by omega), (gaoUnitAN_val i).2.2.2.2.2.2.2 hn h]

/-- Centrosymmetry of `gaoUnitAM` under order reversal `Fin.rev` on `Fin (n - 1)` for `8 ≤ n`. -/
theorem gaoUnitAM_rev {n : ℕ} (hn : 8 ≤ n) (j : Fin (n - 1)) :
    gaoUnitAM n (Fin.rev j) = gaoUnitAM n j := by
  have hj : j.1 < n - 1 := j.2
  have hr : (Fin.rev j).1 = n - 1 - (j.1 + 1) := Fin.val_rev j
  rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ (3 ≤ j.1 ∧ j.1 + 3 < n - 1) ∨
      j.1 + 3 = n - 1 ∨ j.1 + 2 = n - 1 ∨ j.1 + 1 = n - 1) with
    h | h | h | ⟨hlo, hhi⟩ | h | h | h
  · rw [(gaoUnitAM_val (Fin.rev j)).2.2.2.2.2 hn (by omega), (gaoUnitAM_val j).1 h]
  · rw [(gaoUnitAM_val (Fin.rev j)).2.2.2.2.1 hn (by omega), (gaoUnitAM_val j).2.1 h]
  · rw [(gaoUnitAM_val (Fin.rev j)).2.2.2.1 hn (by omega), (gaoUnitAM_val j).2.2.1 h]
  · have h1 := gaoAM_interior (by omega : 3 ≤ (Fin.rev j).1)
      (by omega : (Fin.rev j).1 + 3 < n - 1) 1
    have h2 := gaoAM_interior hlo hhi 1
    simpa only [gaoAM_apply, one_mul] using h1.trans h2.symm
  · rw [(gaoUnitAM_val (Fin.rev j)).2.2.1 (by omega), (gaoUnitAM_val j).2.2.2.1 hn h]
  · rw [(gaoUnitAM_val (Fin.rev j)).2.1 (by omega), (gaoUnitAM_val j).2.2.2.2.1 hn h]
  · rw [(gaoUnitAM_val (Fin.rev j)).1 (by omega), (gaoUnitAM_val j).2.2.2.2.2 hn h]

/-- Left-right reversal exchanges `gaoEL` with `gaoER`. -/
theorem gaoEL_rev (n : ℕ) (i : Fin n) : gaoEL n (Fin.rev i) = gaoER n i := by
  have hi : i.1 < n := i.2
  rw [gaoEL_def, gaoER_def, Fin.val_rev]
  by_cases h : i.1 + 1 = n
  · rw [ite_eq_left (c := n - (i.1 + 1) = 0) (by omega), ite_eq_left (c := i.1 + 1 = n) h]
  · rw [ite_eq_right (c := n - (i.1 + 1) = 0) (by omega), ite_eq_right (c := i.1 + 1 = n) h]

/-- Left-right reversal exchanges `gaoER` with `gaoEL`. -/
theorem gaoER_rev (n : ℕ) (i : Fin n) : gaoER n (Fin.rev i) = gaoEL n i := by
  rw [← gaoEL_rev, Fin.rev_rev]

/-- Left-right reversal exchanges `gaoPL` with `gaoPR` for `8 ≤ n`. -/
theorem gaoPL_rev {n : ℕ} (hn : 8 ≤ n) (j : Fin (n - 1)) :
    gaoPL n (Fin.rev j) = gaoPR n j := by
  have hj : j.1 < n - 1 := j.2
  rw [gaoPL_def, gaoPR_def, Fin.val_rev]
  rcases (by omega : j.1 + 1 = n - 1 ∨ j.1 + 2 = n - 1 ∨ j.1 + 3 = n - 1 ∨
      (j.1 + 1 ≠ n - 1 ∧ j.1 + 2 ≠ n - 1 ∧ j.1 + 3 ≠ n - 1)) with h | h | h | ⟨h1, h2, h3⟩
  · rw [ite_eq_left (c := n - 1 - (j.1 + 1) = 0) (by omega), ite_eq_left (c := j.1 + 1 = n - 1) h]
  · rw [ite_eq_right (c := n - 1 - (j.1 + 1) = 0) (by omega),
      ite_eq_left (c := n - 1 - (j.1 + 1) = 1) (by omega),
      ite_eq_right (c := j.1 + 1 = n - 1) (by omega), ite_eq_left (c := j.1 + 2 = n - 1) h]
  · rw [ite_eq_right (c := n - 1 - (j.1 + 1) = 0) (by omega),
      ite_eq_right (c := n - 1 - (j.1 + 1) = 1) (by omega),
      ite_eq_left (c := n - 1 - (j.1 + 1) = 2) (by omega),
      ite_eq_right (c := j.1 + 1 = n - 1) (by omega),
      ite_eq_right (c := j.1 + 2 = n - 1) (by omega), ite_eq_left (c := j.1 + 3 = n - 1) h]
  · rw [ite_eq_right (c := n - 1 - (j.1 + 1) = 0) (by omega),
      ite_eq_right (c := n - 1 - (j.1 + 1) = 1) (by omega),
      ite_eq_right (c := n - 1 - (j.1 + 1) = 2) (by omega),
      ite_eq_right (c := j.1 + 1 = n - 1) h1, ite_eq_right (c := j.1 + 2 = n - 1) h2,
      ite_eq_right (c := j.1 + 3 = n - 1) h3]

/-- Left-right reversal exchanges `gaoPR` with `gaoPL` for `8 ≤ n`. -/
theorem gaoPR_rev {n : ℕ} (hn : 8 ≤ n) (j : Fin (n - 1)) :
    gaoPR n (Fin.rev j) = gaoPL n j := by
  rw [← gaoPL_rev hn, Fin.rev_rev]
private lemma gaoUnitDN_rev_top {n : ℕ} (hn : 8 ≤ n) {j : Fin (n - 1)} (hj3 : j.1 < 3)
    (i : Fin n) :
    gaoUnitDN n (Fin.rev j) (Fin.rev i) = -gaoUnitDN n j i := by
  have hi : i.1 < n := i.2
  have hri : (Fin.rev i).1 = n - (i.1 + 1) := Fin.val_rev i
  have hrj : (Fin.rev j).1 = n - 1 - (j.1 + 1) := Fin.val_rev j
  rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with hjv | hjv | hjv
  · rw [gaoUnitDN_bot1 hn (by omega), gaoUnitDN_row0 hjv]
    refine ite4_neg_iff ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) <;> omega
  · rw [gaoUnitDN_bot2 hn (by omega), gaoUnitDN_row1 hjv]
    refine ite4_neg_iff ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) <;> omega
  · rw [gaoUnitDN_bot3 hn (by omega), gaoUnitDN_row2 hjv]
    refine ite4_neg_iff ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) <;> omega

/-- Centro-skew-symmetry of `gaoUnitDN` under simultaneous reversal of $M$- and $N$-grid indices
for `8 ≤ n`. -/
theorem gaoUnitDN_rev {n : ℕ} (hn : 8 ≤ n) (j : Fin (n - 1)) (i : Fin n) :
    gaoUnitDN n (Fin.rev j) (Fin.rev i) = -gaoUnitDN n j i := by
  have hj : j.1 < n - 1 := j.2
  have hi : i.1 < n := i.2
  have hri : (Fin.rev i).1 = n - (i.1 + 1) := Fin.val_rev i
  have hrj : (Fin.rev j).1 = n - 1 - (j.1 + 1) := Fin.val_rev j
  rcases Nat.lt_or_ge j.1 3 with hj3 | hj3
  · exact gaoUnitDN_rev_top hn hj3 i
  · rcases Nat.lt_or_ge (j.1 + 3) (n - 1) with hjint | hjbot
    · rw [gaoUnitDN_int (by omega) (by omega), gaoUnitDN_int hj3 hjint]
      refine ite4_neg_iff ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) <;> omega
    · have h := gaoUnitDN_rev_top hn (by omega : (Fin.rev j).1 < 3) (Fin.rev i)
      rw [Fin.rev_rev, Fin.rev_rev] at h; linarith
private lemma gaoUnitDM_rev_top {n : ℕ} (hn : 8 ≤ n) {i : Fin n} (hi4 : i.1 < 4)
    (j : Fin (n - 1)) :
    gaoUnitDM n (Fin.rev i) (Fin.rev j) = -gaoUnitDM n i j := by
  have hj : j.1 < n - 1 := j.2
  have hri : (Fin.rev i).1 = n - (i.1 + 1) := Fin.val_rev i
  have hrj : (Fin.rev j).1 = n - 1 - (j.1 + 1) := Fin.val_rev j
  rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with hiv | hiv | hiv | hiv
  · rw [gaoUnitDM_bot1 hn (by omega), gaoUnitDM_row0 hiv]
    refine ite3_neg_iff ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) <;> omega
  · rw [gaoUnitDM_bot2 hn (by omega), gaoUnitDM_row1 hiv]
    refine ite2_neg_iff ?_ ?_ ?_ (by norm_num) (by norm_num) <;> omega
  · rw [gaoUnitDM_bot3 hn (by omega), gaoUnitDM_row2 hiv]
    refine ite4_neg_iff ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) <;> omega
  · rw [gaoUnitDM_bot4 hn (by omega), gaoUnitDM_row3 hiv]
    refine ite5_neg_iff ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) <;> omega

/-- Centro-skew-symmetry of `gaoUnitDM` under simultaneous reversal of $N$- and $M$-grid indices
for `8 ≤ n`. -/
theorem gaoUnitDM_rev {n : ℕ} (hn : 8 ≤ n) (i : Fin n) (j : Fin (n - 1)) :
    gaoUnitDM n (Fin.rev i) (Fin.rev j) = -gaoUnitDM n i j := by
  have hi : i.1 < n := i.2
  have hj : j.1 < n - 1 := j.2
  have hri : (Fin.rev i).1 = n - (i.1 + 1) := Fin.val_rev i
  have hrj : (Fin.rev j).1 = n - 1 - (j.1 + 1) := Fin.val_rev j
  rcases Nat.lt_or_ge i.1 4 with hi4 | hi4
  · exact gaoUnitDM_rev_top hn hi4 j
  · rcases Nat.lt_or_ge (i.1 + 4) n with hiint | hibot
    · rw [gaoUnitDM_int (by omega) (by omega), gaoUnitDM_int hi4 hiint]
      refine ite4_neg_iff ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) <;> omega
    · have h := gaoUnitDM_rev_top hn (by omega : (Fin.rev i).1 < 4) (Fin.rev j)
      rw [Fin.rev_rev, Fin.rev_rev] at h; linarith
private lemma gaoUnit_stiffness_top_lt5 {n : ℕ} (hn : 8 ≤ n) {i : Fin n} (hi4 : i.1 < 4)
    {j : Fin (n - 1)} (hj5 : j.1 < 5) :
    staggeredStiffness (gaoUnitAN n) (gaoUnitAM n) (gaoUnitDN n) (gaoUnitDM n) i j =
      boundaryRankOne (gaoEL n) (gaoER n) (gaoPL n) (gaoPR n) i j := by
  have hj : j.1 < n - 1 := j.2
  have her : gaoER n i = 0 := by rw [gaoER_def, ite_eq_right (c := i.1 + 1 = n) (by omega)]
  have han : gaoUnitAN n i =
      if i.1 = 0 then 7 / 18 else if i.1 = 1 then 9 / 8 else if i.1 = 2 then 1 else 71 / 72 := by
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h | h | h | h
    · rw [(gaoUnitAN_val i).1 h]; norm_num [h]
    · rw [(gaoUnitAN_val i).2.1 h]; norm_num [h]
    · rw [(gaoUnitAN_val i).2.2.1 h]; norm_num [h]
    · rw [(gaoUnitAN_val i).2.2.2.1 h]; norm_num [h]
  have hdm : gaoUnitDM n i j =
      if i.1 = 0 then if j.1 = 0 then -2 else if j.1 = 1 then 3 else if j.1 = 2 then -1 else 0
      else if i.1 = 1 then if j.1 = 0 then -1 else if j.1 = 1 then 1 else 0
      else if i.1 = 2 then if j.1 = 0 then 1 / 24 else if j.1 = 1 then -9 / 8
        else if j.1 = 2 then 9 / 8 else if j.1 = 3 then -1 / 24 else 0
      else if j.1 = 0 then -1 / 71 else if j.1 = 1 then 6 / 71 else if j.1 = 2 then -83 / 71
        else if j.1 = 3 then 81 / 71 else if j.1 = 4 then -3 / 71 else 0 := by
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h | h | h | h
    · rw [gaoUnitDM_row0 h, ite_eq_left (c := i.1 = 0) h]
    · rw [gaoUnitDM_row1 h, ite_eq_right (c := i.1 = 0) (by omega), ite_eq_left (c := i.1 = 1) h]
    · rw [gaoUnitDM_row2 h, ite_eq_right (c := i.1 = 0) (by omega),
        ite_eq_right (c := i.1 = 1) (by omega), ite_eq_left (c := i.1 = 2) h]
    · rw [gaoUnitDM_row3 h, ite_eq_right (c := i.1 = 0) (by omega),
        ite_eq_right (c := i.1 = 1) (by omega), ite_eq_right (c := i.1 = 2) (by omega)]
  have ham_dn : gaoUnitAM n j * gaoUnitDN n j i =
      if j.1 = 0 then (if i.1 = 0 then -79 / 72 else if i.1 = 1 then 9 / 8
        else if i.1 = 2 then -1 / 24 else 1 / 72)
      else if j.1 = 1 then (if i.1 = 0 then 1 / 12 else if i.1 = 1 then -9 / 8
        else if i.1 = 2 then 9 / 8 else -1 / 12)
      else if j.1 = 2 then (if i.1 = 0 then 1 / 72 else if i.1 = 1 then 0
        else if i.1 = 2 then -9 / 8 else 83 / 72)
      else if j.1 = 3 then (if i.1 = 2 then 1 / 24 else if i.1 = 3 then -9 / 8 else 0)
      else (if i.1 = 3 then 1 / 24 else 0) := by
    rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4) with
      hjv | hjv | hjv | hjv | hjv
    · rw [(gaoUnitAM_val j).1 hjv, gaoUnitDN_row0 hjv]
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h | h | h | h <;>
        norm_num [h, hjv]
    · rw [(gaoUnitAM_val j).2.1 hjv, gaoUnitDN_row1 hjv]
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h | h | h | h <;>
        norm_num [h, hjv]
    · rw [(gaoUnitAM_val j).2.2.1 hjv, gaoUnitDN_row2 hjv]
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h | h | h | h <;>
        norm_num [h, hjv]
    · have ham : gaoUnitAM n j = 1 := by simpa using gaoAM_interior (by omega) (by omega) 1
      rw [ham, one_mul, gaoUnitDN_int (by omega) (by omega)]
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h | h | h | h <;>
        norm_num [h, hjv]
    · rcases (by omega : n = 8 ∨ 9 ≤ n) with rfl | hn9
      · rw [(gaoUnitAM_val j).2.2.2.1 (by omega) (by omega), gaoUnitDN_bot3 (by omega) (by omega)]
        rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h | h | h | h <;>
          norm_num [h, hjv]
      · have ham : gaoUnitAM n j = 1 := by simpa using gaoAM_interior (by omega) (by omega) 1
        rw [ham, one_mul, gaoUnitDN_int (by omega) (by omega)]
        rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h | h | h | h <;>
          norm_num [h, hjv]
  simp only [staggeredStiffness_apply, boundaryRankOne_apply, her, zero_mul, add_zero, han, hdm,
    ham_dn, gaoEL_def, gaoPL_def]
  rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with hiv | hiv | hiv | hiv <;>
    rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4) with
      hjv | hjv | hjv | hjv | hjv <;>
    norm_num [hiv, hjv]
private lemma gaoUnit_stiffness_top {n : ℕ} (hn : 8 ≤ n) {i : Fin n} (hi4 : i.1 < 4)
    (j : Fin (n - 1)) :
    staggeredStiffness (gaoUnitAN n) (gaoUnitAM n) (gaoUnitDN n) (gaoUnitDM n) i j =
      boundaryRankOne (gaoEL n) (gaoER n) (gaoPL n) (gaoPR n) i j := by
  have hj : j.1 < n - 1 := j.2
  rcases Nat.lt_or_ge j.1 5 with hj5 | hj5
  · exact gaoUnit_stiffness_top_lt5 hn hi4 hj5
  · have hdm : gaoUnitDM n i j = 0 := by
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with hiv | hiv | hiv | hiv
      · rw [gaoUnitDM_row0 hiv]; simp only [show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega,
          show j.1 ≠ 2 by omega, ↓reduceIte]
      · rw [gaoUnitDM_row1 hiv]; simp only [show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega,
          ↓reduceIte]
      · rw [gaoUnitDM_row2 hiv]; simp only [show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega,
          show j.1 ≠ 2 by omega, show j.1 ≠ 3 by omega, ↓reduceIte]
      · rw [gaoUnitDM_row3 hiv]; simp only [show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega,
          show j.1 ≠ 2 by omega, show j.1 ≠ 3 by omega, show j.1 ≠ 4 by omega, ↓reduceIte]
    have hdn : gaoUnitDN n j i = 0 := by
      rw [gaoUnitDN_ge3 (by omega)]; split_ifs <;> first | omega | rfl
    have hpl : gaoPL n j = 0 := by
      rw [gaoPL_def, ite_eq_right (c := j.1 = 0) (by omega),
        ite_eq_right (c := j.1 = 1) (by omega), ite_eq_right (c := j.1 = 2) (by omega)]
    have her : gaoER n i = 0 := by rw [gaoER_def, ite_eq_right (c := i.1 + 1 = n) (by omega)]
    simp only [staggeredStiffness_apply, boundaryRankOne_apply, hdm, hdn, hpl, her,
      mul_zero, zero_mul, add_zero, neg_zero]
private lemma gaoUnit_stiffness_interior {n : ℕ} (hn : 8 ≤ n) {i : Fin n}
    (hi_lo : 4 ≤ i.1) (hi_hi : i.1 + 4 < n) (j : Fin (n - 1)) :
    staggeredStiffness (gaoUnitAN n) (gaoUnitAM n) (gaoUnitDN n) (gaoUnitDM n) i j =
      boundaryRankOne (gaoEL n) (gaoER n) (gaoPL n) (gaoPR n) i j := by
  have hj : j.1 < n - 1 := j.2
  have han : gaoUnitAN n i = 1 := by simpa using gaoAN_interior hi_lo hi_hi 1
  have hel : gaoEL n i = 0 := by rw [gaoEL_def, ite_eq_right (c := i.1 = 0) (by omega)]
  have her : gaoER n i = 0 := by rw [gaoER_def, ite_eq_right (c := i.1 + 1 = n) (by omega)]
  simp only [staggeredStiffness_apply, boundaryRankOne_apply, han, one_mul, hel, her,
    zero_mul, neg_zero, add_zero]
  rw [gaoUnitDM_int hi_lo hi_hi]
  rcases (by omega : j.1 < 2 ∨ j.1 = 2 ∨ (3 ≤ j.1 ∧ j.1 + 3 < n - 1) ∨
      j.1 + 3 = n - 1 ∨ (j.1 + 2 = n - 1 ∨ j.1 + 1 = n - 1)) with
    hj2 | hjv | ⟨hlo, hhi⟩ | hje | hjbot
  · have hdn0 : gaoUnitDN n j i = 0 := by
      rcases (by omega : j.1 = 0 ∨ j.1 = 1) with h | h
      · rw [gaoUnitDN_row0 h]; split_ifs <;> first | omega | rfl
      · rw [gaoUnitDN_row1 h]; split_ifs <;> first | omega | rfl
    rw [hdn0, mul_zero, add_zero]; split_ifs <;> first | omega | rfl
  · rw [(gaoUnitAM_val j).2.2.1 hjv, gaoUnitDN_row2 hjv]
    rcases (by omega : i.1 = 4 ∨ 5 ≤ i.1) with hi4 | hi5
    · norm_num [hjv, hi4]
    · simp only [hjv, show ¬ (2 : ℕ) + 2 = i.1 by omega, show ¬ (2 : ℕ) + 1 = i.1 by omega,
        show ¬ (2 : ℕ) = i.1 by omega, show ¬ (2 : ℕ) = i.1 + 1 by omega,
        show ¬ i.1 = 0 by omega, show ¬ i.1 = 2 by omega, show ¬ i.1 = 3 by omega,
        show ¬ i.1 = 4 by omega, ↓reduceIte, mul_zero, add_zero]
  · have ham : gaoUnitAM n j = 1 := by simpa using gaoAM_interior hlo hhi 1
    rw [ham, one_mul, gaoUnitDN_int hlo hhi, add_eq_zero_iff_eq_neg]
    exact ite4_neg_iff (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [(gaoUnitAM_val j).2.2.2.1 hn hje, gaoUnitDN_bot3 hn hje]
    rcases (by omega : i.1 + 5 = n ∨ i.1 + 5 < n) with hi5 | hi5
    · rw [ite_eq_right (c := j.1 + 2 = i.1) (by omega),
        ite_eq_right (c := j.1 + 1 = i.1) (by omega), ite_eq_right (c := j.1 = i.1) (by omega),
        ite_eq_left (c := j.1 = i.1 + 1) (by omega), ite_eq_left (c := i.1 + 5 = n) hi5]
      norm_num
    · simp only [show j.1 + 2 ≠ i.1 by omega, show j.1 + 1 ≠ i.1 by omega,
        show j.1 ≠ i.1 by omega, show j.1 ≠ i.1 + 1 by omega, show ¬ i.1 + 5 = n by omega,
        show ¬ i.1 + 4 = n by omega, show ¬ i.1 + 3 = n by omega,
        show ¬ i.1 + 1 = n by omega, ↓reduceIte, mul_zero, add_zero]
  · have hdn0 : gaoUnitDN n j i = 0 := by
      rcases hjbot with h | h
      · rw [gaoUnitDN_bot2 hn h]; split_ifs <;> first | omega | rfl
      · rw [gaoUnitDN_bot1 hn h]; split_ifs <;> first | omega | rfl
    rw [hdn0, mul_zero, add_zero]; split_ifs <;> first | omega | rfl

/-- The unit-spacing operators `(gaoUnitAN n, gaoUnitAM n, gaoUnitDN n, gaoUnitDM n)` with boundary
vectors `(gaoEL n, gaoER n, gaoPL n, gaoPR n)` form a 1D diagonal-norm staggered-grid SBP operator
pair for every grid size `n ≥ 8`. -/
theorem isStaggeredSBPOperator_gaoUnit {n : ℕ} (hn : 8 ≤ n) :
    IsStaggeredSBPOperator (gaoUnitAN n) (gaoUnitAM n) (gaoUnitDN n) (gaoUnitDM n)
      (gaoEL n) (gaoER n) (gaoPL n) (gaoPR n) := by
  rw [isStaggeredSBPOperator_iff]
  refine ⟨gaoUnitAN_pos n, gaoUnitAM_pos n, ?_⟩
  ext i j
  have hi : i.1 < n := i.2
  rcases Nat.lt_or_ge i.1 4 with hi4 | hi4
  · exact gaoUnit_stiffness_top hn hi4 j
  · rcases Nat.lt_or_ge (i.1 + 4) n with hi_hi | hi_bot
    · exact gaoUnit_stiffness_interior hn hi4 hi_hi j
    · have hrev4 : (Fin.rev i).1 < 4 := by rw [Fin.val_rev]; omega
      have htop := gaoUnit_stiffness_top hn hrev4 (Fin.rev j)
      rw [staggeredStiffness_apply, boundaryRankOne_apply, gaoUnitAN_rev hn, gaoUnitDM_rev hn,
        gaoUnitAM_rev hn, gaoUnitDN_rev hn, gaoEL_rev, gaoPL_rev hn, gaoER_rev, gaoPR_rev hn]
        at htop
      rw [staggeredStiffness_apply, boundaryRankOne_apply]
      linarith

/-- The mesh-scaled operators `(gaoAN n dx, gaoAM n dx, gaoDN n dx, gaoDM n dx)` with boundary
vectors `(gaoEL n, gaoER n, gaoPL n, gaoPR n)` form a 1D diagonal-norm staggered-grid SBP operator
pair for every `n ≥ 8` and positive grid spacing `0 < dx`. -/
theorem isStaggeredSBPOperator_gao {n : ℕ} (hn : 8 ≤ n) {dx : ℝ} (hdx : 0 < dx) :
    IsStaggeredSBPOperator (gaoAN n dx) (gaoAM n dx) (gaoDN n dx) (gaoDM n dx)
      (gaoEL n) (gaoER n) (gaoPL n) (gaoPR n) :=
  (isStaggeredSBPOperator_gaoUnit hn).scale hdx

/-- Entry `(0, 0)` of the unit-spacing staggered stiffness matrix
$Q = \mathcal{A}^N \mathcal{D}^M + (\mathcal{A}^M \mathcal{D}^N)^T$ equals `-15 / 8` for `n ≥ 8`. -/
theorem gaoUnitQ_zero_zero {n : ℕ} (hn : 8 ≤ n) :
    staggeredStiffness (gaoUnitAN n) (gaoUnitAM n) (gaoUnitDN n) (gaoUnitDM n)
      ⟨0, by omega⟩ ⟨0, by omega⟩ = -15 / 8 := by
  rw [(isStaggeredSBPOperator_gaoUnit hn).stiffness_eq, boundaryRankOne_apply,
    gaoEL_def, gaoER_def, gaoPL_def, gaoPR_def]
  rw [ite_eq_left (c := (0 : ℕ) = 0) rfl, ite_eq_left (c := (0 : ℕ) = 0) rfl,
    ite_eq_right (c := (0 : ℕ) + 1 = n) (by omega)]
  norm_num

/-- Sign-corrected outer-product factorization
$Q = -\mathcal{E}^L (\mathcal{P}^L)^T + \mathcal{E}^R (\mathcal{P}^R)^T$ of the unit-spacing
staggered stiffness matrix for `n ≥ 8`. -/
theorem gaoUnitQ_eq_neg_vecMulVec_add {n : ℕ} (hn : 8 ≤ n) :
    staggeredStiffness (gaoUnitAN n) (gaoUnitAM n) (gaoUnitDN n) (gaoUnitDM n) =
      -Matrix.vecMulVec (gaoEL n) (gaoPL n) + Matrix.vecMulVec (gaoER n) (gaoPR n) := by
  rw [(isStaggeredSBPOperator_gaoUnit hn).stiffness_eq, boundaryRankOne_eq_vecMulVec]

/-- Disproof of the unnegated outer-product expression
$\mathcal{E}^L (\mathcal{P}^L)^T + \mathcal{E}^R (\mathcal{P}^R)^T$ for the unit-spacing staggered
stiffness matrix $Q$ for all `n ≥ 8`: its `(0, 0)` entry is `+15 / 8`, whereas $Q_{0, 0} = -15 / 8$.
-/
theorem erratum_appendixC_unnegated_Q_ne {n : ℕ} (hn : 8 ≤ n) :
    staggeredStiffness (gaoUnitAN n) (gaoUnitAM n) (gaoUnitDN n) (gaoUnitDM n) ≠
      Matrix.vecMulVec (gaoEL n) (gaoPL n) + Matrix.vecMulVec (gaoER n) (gaoPR n) := by
  intro heq
  have h00 := congr_fun (congr_fun heq ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [gaoUnitQ_zero_zero hn, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
    gaoEL_def, gaoER_def, gaoPL_def, gaoPR_def, ite_eq_left (c := (0 : ℕ) = 0) rfl,
    ite_eq_left (c := (0 : ℕ) = 0) rfl, ite_eq_right (c := (0 : ℕ) + 1 = n) (by omega)] at h00
  norm_num at h00

/-- Concrete `n = 8` witness refuting the unnegated outer-product expression for `gaoUnitDN 8` and
`gaoUnitDM 8`. -/
theorem erratum_appendixC_unnegated_Q_ne_eight :
    staggeredStiffness (gaoUnitAN 8) (gaoUnitAM 8) (gaoUnitDN 8) (gaoUnitDM 8) ≠
      Matrix.vecMulVec (gaoEL 8) (gaoPL 8) + Matrix.vecMulVec (gaoER 8) (gaoPR 8) :=
  erratum_appendixC_unnegated_Q_ne (by decide)

/-- Discrete staggered integration by parts for the mesh-scaled operators
`(gaoAN n dx, gaoAM n dx, gaoDN n dx, gaoDM n dx)` for `n ≥ 8` and `0 < dx`. -/
theorem gao_discrete_ibp {n : ℕ} (hn : 8 ≤ n) {dx : ℝ} (hdx : 0 < dx)
    (σ : Fin n → ℝ) (v : Fin (n - 1) → ℝ) :
    σ ⬝ᵥ (Matrix.diagonal (gaoAN n dx) *ᵥ (gaoDM n dx *ᵥ v)) +
        v ⬝ᵥ (Matrix.diagonal (gaoAM n dx) *ᵥ (gaoDN n dx *ᵥ σ)) =
      -(gaoEL n ⬝ᵥ σ) * (gaoPL n ⬝ᵥ v) + (gaoER n ⬝ᵥ σ) * (gaoPR n ⬝ᵥ v) :=
  (isStaggeredSBPOperator_gao hn hdx).discrete_ibp σ v

/-- Boundary power identity for the unpenalized 1D staggered wave system discretized by
`(gaoAN n dx, gaoAM n dx, gaoDN n dx, gaoDM n dx)` for `n ≥ 8` and `0 < dx`. -/
theorem hasDerivAt_staggeredEnergy1D_gao_boundary {n : ℕ} (hn : 8 ≤ n) {dx : ℝ} (hdx : 0 < dx)
    {βN : Fin n → ℝ} {ρM : Fin (n - 1) → ℝ}
    {V : ℝ → Fin (n - 1) → ℝ} {S : ℝ → Fin n → ℝ}
    {V' : Fin (n - 1) → ℝ} {S' : Fin n → ℝ} {t : ℝ}
    (hV : ∀ j, HasDerivAt (fun s ↦ V s j) (V' j) t)
    (hS : ∀ i, HasDerivAt (fun s ↦ S s i) (S' i) t)
    (hV_ode : Matrix.diagonal (gaoAM n dx * ρM) *ᵥ V' =
      Matrix.diagonal (gaoAM n dx) *ᵥ (gaoDN n dx *ᵥ S t))
    (hS_ode : Matrix.diagonal (gaoAN n dx * βN) *ᵥ S' =
      Matrix.diagonal (gaoAN n dx) *ᵥ (gaoDM n dx *ᵥ V t)) :
    HasDerivAt (fun s ↦ staggeredEnergy1D (gaoAN n dx) βN (gaoAM n dx) ρM (V s) (S s))
      (-(gaoEL n ⬝ᵥ S t) * (gaoPL n ⬝ᵥ V t) + (gaoER n ⬝ᵥ S t) * (gaoPR n ⬝ᵥ V t)) t :=
  hasDerivAt_staggeredEnergy1D_boundary (isStaggeredSBPOperator_gao hn hdx) hV hS hV_ode hS_ode

/-- Instantaneous discrete energy conservation ($\frac{dE}{dt} = 0$) for the 1D staggered wave
system with homogeneous free-surface SAT penalties discretized by `(gaoAN n dx, gaoAM n dx,
gaoDN n dx, gaoDM n dx)` for `n ≥ 8` and `0 < dx`. -/
theorem hasDerivAt_staggeredEnergy1D_gao_freeSurface_sat {n : ℕ} (hn : 8 ≤ n) {dx : ℝ}
    (hdx : 0 < dx) {βN : Fin n → ℝ} {ρM : Fin (n - 1) → ℝ}
    {V : ℝ → Fin (n - 1) → ℝ} {S : ℝ → Fin n → ℝ}
    {V' : Fin (n - 1) → ℝ} {S' : Fin n → ℝ} {t : ℝ}
    (hV : ∀ j, HasDerivAt (fun s ↦ V s j) (V' j) t)
    (hS : ∀ i, HasDerivAt (fun s ↦ S s i) (S' i) t)
    (hV_ode : Matrix.diagonal (gaoAM n dx * ρM) *ᵥ V' =
      Matrix.diagonal (gaoAM n dx) *ᵥ (gaoDN n dx *ᵥ S t) +
        (gaoEL n ⬝ᵥ S t) • gaoPL n - (gaoER n ⬝ᵥ S t) • gaoPR n)
    (hS_ode : Matrix.diagonal (gaoAN n dx * βN) *ᵥ S' =
      Matrix.diagonal (gaoAN n dx) *ᵥ (gaoDM n dx *ᵥ V t)) :
    HasDerivAt (fun s ↦ staggeredEnergy1D (gaoAN n dx) βN (gaoAM n dx) ρM (V s) (S s)) 0 t :=
  hasDerivAt_staggeredEnergy1D_freeSurface_sat (isStaggeredSBPOperator_gao hn hdx) hV hS
    hV_ode hS_ode

/-- Global-in-time discrete energy conservation $E(t) = E(s)$ for the 1D free-surface SAT staggered
wave system discretized by `(gaoAN n dx, gaoAM n dx, gaoDN n dx, gaoDM n dx)` for `n ≥ 8` and
`0 < dx`. -/
theorem staggeredEnergy1D_eq_of_gao_freeSurface_sat {n : ℕ} (hn : 8 ≤ n) {dx : ℝ} (hdx : 0 < dx)
    {βN : Fin n → ℝ} {ρM : Fin (n - 1) → ℝ}
    {V : ℝ → Fin (n - 1) → ℝ} {S : ℝ → Fin n → ℝ}
    {V' : ℝ → Fin (n - 1) → ℝ} {S' : ℝ → Fin n → ℝ}
    (hV : ∀ t j, HasDerivAt (fun s ↦ V s j) (V' t j) t)
    (hS : ∀ t i, HasDerivAt (fun s ↦ S s i) (S' t i) t)
    (hV_ode : ∀ t, Matrix.diagonal (gaoAM n dx * ρM) *ᵥ V' t =
      Matrix.diagonal (gaoAM n dx) *ᵥ (gaoDN n dx *ᵥ S t) +
        (gaoEL n ⬝ᵥ S t) • gaoPL n - (gaoER n ⬝ᵥ S t) • gaoPR n)
    (hS_ode : ∀ t, Matrix.diagonal (gaoAN n dx * βN) *ᵥ S' t =
      Matrix.diagonal (gaoAN n dx) *ᵥ (gaoDM n dx *ᵥ V t))
    (t s : ℝ) :
    staggeredEnergy1D (gaoAN n dx) βN (gaoAM n dx) ρM (V t) (S t) =
      staggeredEnergy1D (gaoAN n dx) βN (gaoAM n dx) ρM (V s) (S s) :=
  staggeredEnergy1D_eq_of_freeSurface_sat (isStaggeredSBPOperator_gao hn hdx) hV hS hV_ode hS_ode
    t s

/-! ### 3. Polynomial Exactness, Fourth-Order Interior Accuracy, and Boundary Sharpness -/

/-- Physical coordinate $x_0 + i \Delta x$ of node $i$ on the $n$-point primal $N$-grid. -/
def staggeredNodeN {n : ℕ} (x0 dx : ℝ) (i : Fin n) : ℝ := x0 + (i.1 : ℝ) * dx
theorem staggeredNodeN_def {n : ℕ} (x0 dx : ℝ) (i : Fin n) :
    staggeredNodeN x0 dx i = x0 + (i.1 : ℝ) * dx := rfl

/-- Physical coordinate $x_0 + (j + \tfrac{1}{2}) \Delta x$ of staggered node $j$ on the
$(n - 1)$-point $M$-grid. -/
noncomputable def staggeredNodeM {n : ℕ} (x0 dx : ℝ) (j : Fin (n - 1)) : ℝ :=
  x0 + ((j.1 : ℝ) + 1 / 2) * dx
theorem staggeredNodeM_def {n : ℕ} (x0 dx : ℝ) (j : Fin (n - 1)) :
    staggeredNodeM x0 dx j = x0 + ((j.1 : ℝ) + 1 / 2) * dx := rfl

private lemma sum_fin_subset {k : ℕ} (g : Fin k → ℝ) (s : Finset (Fin k))
    (hz : ∀ x : Fin k, x ∉ s → g x = 0) :
    ∑ x : Fin k, g x = ∑ x ∈ s, g x := by
  symm; exact Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ hz x hx

private lemma sum_first_five_fin {k : ℕ} (hk : 5 ≤ k) (g : Fin k → ℝ)
    (hz : ∀ x : Fin k, 5 ≤ x.1 → g x = 0) :
    ∑ x : Fin k, g x =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ + g ⟨3, by omega⟩ + g ⟨4, by omega⟩ := by
  rw [sum_fin_subset _ {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hx
      exact hz x (by omega)),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ring1

private lemma sum_ite4_fin {k : ℕ} (f w : Fin k → ℝ) (c0 c1 c2 c3 : ℝ) (a b c d : Fin k)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (hw : ∀ x : Fin k, w x = if x.1 = a.1 then c0 else if x.1 = b.1 then c1
      else if x.1 = c.1 then c2 else if x.1 = d.1 then c3 else 0) :
    ∑ x : Fin k, w x * f x = c0 * f a + c1 * f b + c2 * f c + c3 * f d := by
  rw [sum_fin_subset _ {a, b, c, d} (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hx
    rw [hw x, ite_eq_right (c := x.1 = a.1) hx.1, ite_eq_right (c := x.1 = b.1) hx.2.1,
      ite_eq_right (c := x.1 = c.1) hx.2.2.1, ite_eq_right (c := x.1 = d.1) hx.2.2.2, zero_mul]),
    Finset.sum_insert (by simp [Fin.ext_iff]; omega),
    Finset.sum_insert (by simp [Fin.ext_iff]; omega),
    Finset.sum_insert (by simp [Fin.ext_iff]; omega), Finset.sum_singleton,
    hw a, hw b, hw c, hw d, ite_eq_left (c := a.1 = a.1) rfl,
    ite_eq_right (c := b.1 = a.1) (by omega), ite_eq_left (c := b.1 = b.1) rfl,
    ite_eq_right (c := c.1 = a.1) (by omega), ite_eq_right (c := c.1 = b.1) (by omega),
    ite_eq_left (c := c.1 = c.1) rfl, ite_eq_right (c := d.1 = a.1) (by omega),
    ite_eq_right (c := d.1 = b.1) (by omega), ite_eq_right (c := d.1 = c.1) (by omega),
    ite_eq_left (c := d.1 = d.1) rfl]
  ring1

private lemma eval_of_natDegree_le_two {p : ℝ[X]} (hp : p.natDegree ≤ 2) (t : ℝ) :
    p.eval t = p.coeff 0 + p.coeff 1 * t + p.coeff 2 * t ^ 2 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) t]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one]; ring1

private lemma eval_derivative_of_natDegree_le_two {p : ℝ[X]} (hp : p.natDegree ≤ 2) (t : ℝ) :
    p.derivative.eval t = p.coeff 1 + 2 * p.coeff 2 * t := by
  have hdp : p.derivative.natDegree < 2 := by
    have hle := Polynomial.natDegree_derivative_le p; omega
  rw [Polynomial.eval_eq_sum_range' hdp t]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Polynomial.coeff_derivative, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one]; ring1

private lemma eval_of_natDegree_le_four {p : ℝ[X]} (hp : p.natDegree ≤ 4) (t : ℝ) :
    p.eval t = p.coeff 0 + p.coeff 1 * t + p.coeff 2 * t ^ 2 +
      p.coeff 3 * t ^ 3 + p.coeff 4 * t ^ 4 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) t]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one]; ring1

private lemma eval_derivative_of_natDegree_le_four {p : ℝ[X]} (hp : p.natDegree ≤ 4) (t : ℝ) :
    p.derivative.eval t = p.coeff 1 + 2 * p.coeff 2 * t +
      3 * p.coeff 3 * t ^ 2 + 4 * p.coeff 4 * t ^ 3 := by
  have hdp : p.derivative.natDegree < 4 := by
    have hle := Polynomial.natDegree_derivative_le p; omega
  rw [Polynomial.eval_eq_sum_range' hdp t]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Polynomial.coeff_derivative, pow_zero, pow_one]; norm_num; ring1

/-- Fourth-order interior polynomial exactness of `gaoDN n dx`: at every interior $M$-grid node
(`3 ≤ j.1` and `j.1 + 3 < n - 1`), `gaoDN n dx` differentiates every polynomial
$p \in \mathbb{R}[X]$ of degree at most $4$ exactly when `dx ≠ 0`. -/
theorem gaoDN_mulVec_poly_interior_eq_derivative {n : ℕ} {x0 dx : ℝ} (hdx : dx ≠ 0)
    {p : ℝ[X]} (hp : p.natDegree ≤ 4) {j : Fin (n - 1)}
    (hj_lo : 3 ≤ j.1) (hj_hi : j.1 + 3 < n - 1) :
    (gaoDN n dx *ᵥ fun i ↦ p.eval (staggeredNodeN x0 dx i)) j =
      p.derivative.eval (staggeredNodeM x0 dx j) := by
  have hj : j.1 < n - 1 := j.2
  suffices hunit : (gaoUnitDN n *ᵥ fun i ↦ p.eval (staggeredNodeN x0 dx i)) j =
      dx * p.derivative.eval (staggeredNodeM x0 dx j) by
    rw [gaoDN_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hunit,
      inv_mul_cancel_left₀ hdx]
  have hrow : ∀ x : Fin n, gaoUnitDN n j x =
      if x.1 = j.1 - 1 then 1 / 24 else if x.1 = j.1 then -9 / 8
      else if x.1 = j.1 + 1 then 9 / 8 else if x.1 = j.1 + 2 then -1 / 24 else 0 := by
    intro x; rw [gaoUnitDN_int hj_lo hj_hi]
    have e : x.1 + 1 = j.1 ↔ x.1 = j.1 - 1 := by omega
    simp only [e]
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_ite4_fin _ _ (1 / 24) (-9 / 8) (9 / 8) (-1 / 24)
    ⟨j.1 - 1, by omega⟩ ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩
    (by simp only; omega) (by simp) (by simp) hrow]
  simp only [eval_of_natDegree_le_four hp, eval_derivative_of_natDegree_le_four hp,
    staggeredNodeN_def, staggeredNodeM_def]
  have hc1 : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc3 : ((j.1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by push_cast; ring1
  have hc4 : ((j.1 + 2 : ℕ) : ℝ) = (j.1 : ℝ) + 2 := by push_cast; ring1
  rw [hc1, hc3, hc4]; ring1

/-- Fourth-order interior polynomial exactness of `gaoDM n dx`: at every interior $N$-grid node
(`4 ≤ i.1` and `i.1 + 4 < n`), `gaoDM n dx` differentiates every polynomial $p \in \mathbb{R}[X]$
of degree at most $4$ exactly when `dx ≠ 0`. -/
theorem gaoDM_mulVec_poly_interior_eq_derivative {n : ℕ} {x0 dx : ℝ} (hdx : dx ≠ 0)
    {p : ℝ[X]} (hp : p.natDegree ≤ 4) {i : Fin n}
    (hi_lo : 4 ≤ i.1) (hi_hi : i.1 + 4 < n) :
    (gaoDM n dx *ᵥ fun j ↦ p.eval (staggeredNodeM x0 dx j)) i =
      p.derivative.eval (staggeredNodeN x0 dx i) := by
  have hi : i.1 < n := i.2
  suffices hunit : (gaoUnitDM n *ᵥ fun j ↦ p.eval (staggeredNodeM x0 dx j)) i =
      dx * p.derivative.eval (staggeredNodeN x0 dx i) by
    rw [gaoDM_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hunit,
      inv_mul_cancel_left₀ hdx]
  have hrow : ∀ x : Fin (n - 1), gaoUnitDM n i x =
      if x.1 = i.1 - 2 then 1 / 24 else if x.1 = i.1 - 1 then -9 / 8
      else if x.1 = i.1 then 9 / 8 else if x.1 = i.1 + 1 then -1 / 24 else 0 := by
    intro x; rw [gaoUnitDM_int hi_lo hi_hi]
    have e1 : x.1 + 2 = i.1 ↔ x.1 = i.1 - 2 := by omega
    have e2 : x.1 + 1 = i.1 ↔ x.1 = i.1 - 1 := by omega
    simp only [e1, e2]
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_ite4_fin _ _ (1 / 24) (-9 / 8) (9 / 8) (-1 / 24)
    ⟨i.1 - 2, by omega⟩ ⟨i.1 - 1, by omega⟩ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
    (by simp only; omega) (by simp only; omega) (by simp) hrow]
  simp only [eval_of_natDegree_le_four hp, eval_derivative_of_natDegree_le_four hp,
    staggeredNodeN_def, staggeredNodeM_def]
  have hc1 : ((i.1 - 2 : ℕ) : ℝ) = (i.1 : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc2 : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc4 : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by push_cast; ring1
  rw [hc1, hc2, hc4]; ring1

private lemma gaoUnitDN_top_quad_exact {n : ℕ} (hn : 8 ≤ n) (x0 dx : ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) {j : Fin (n - 1)} (hj3 : j.1 < 3) :
    (gaoUnitDN n *ᵥ fun i ↦ p.eval (staggeredNodeN x0 dx i)) j =
      dx * p.derivative.eval (staggeredNodeM x0 dx j) := by
  simp only [Matrix.mulVec, dotProduct]
  rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with hjv | hjv | hjv
  · rw [sum_first_five_fin (by omega) _ (fun x hx ↦ by
      rw [gaoUnitDN_row0 hjv]; split_ifs <;> first | omega | ring1)]
    simp only [gaoUnitDN_row0 hjv, hjv, eval_of_natDegree_le_two hp,
      eval_derivative_of_natDegree_le_two hp, staggeredNodeN_def, staggeredNodeM_def]
    norm_num; ring1
  · rw [sum_first_five_fin (by omega) _ (fun x hx ↦ by
      rw [gaoUnitDN_row1 hjv]; split_ifs <;> first | omega | ring1)]
    simp only [gaoUnitDN_row1 hjv, hjv, eval_of_natDegree_le_two hp,
      eval_derivative_of_natDegree_le_two hp, staggeredNodeN_def, staggeredNodeM_def]
    norm_num; ring1
  · rw [sum_first_five_fin (by omega) _ (fun x hx ↦ by
      rw [gaoUnitDN_row2 hjv]; split_ifs <;> first | omega | ring1)]
    simp only [gaoUnitDN_row2 hjv, hjv, eval_of_natDegree_le_two hp,
      eval_derivative_of_natDegree_le_two hp, staggeredNodeN_def, staggeredNodeM_def]
    norm_num; ring1

private lemma sum_fin_rev {k : ℕ} (f : Fin k → ℝ) :
    (∑ x : Fin k, f (Fin.rev x)) = ∑ x : Fin k, f x :=
  Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ (fun _ ↦ rfl)

private lemma staggeredNodeN_rev (x0 dx : ℝ) {n : ℕ} (i : Fin n) :
    staggeredNodeN x0 dx (Fin.rev i) =
      staggeredNodeN (x0 + ((n - 1 : ℕ) : ℝ) * dx) (-dx) i := by
  have hi : i.1 < n := i.2
  rw [staggeredNodeN_def, staggeredNodeN_def, Fin.val_rev]
  have hcast : ((n - (i.1 + 1) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - (i.1 : ℝ) := by
    have heq : n - (i.1 + 1) + i.1 = n - 1 := by omega
    have hR : ((n - (i.1 + 1) + i.1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast heq
    push_cast at hR; linarith
  rw [hcast]; ring1

private lemma staggeredNodeM_rev (x0 dx : ℝ) {n : ℕ} (j : Fin (n - 1)) :
    staggeredNodeM x0 dx (Fin.rev j) =
      staggeredNodeM (x0 + ((n - 1 : ℕ) : ℝ) * dx) (-dx) j := by
  have hj : j.1 < n - 1 := j.2
  rw [staggeredNodeM_def, staggeredNodeM_def, Fin.val_rev]
  have hcast : ((n - 1 - (j.1 + 1) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - 1 - (j.1 : ℝ) := by
    have heq : n - 1 - (j.1 + 1) + 1 + j.1 = n - 1 := by omega
    have hR : ((n - 1 - (j.1 + 1) + 1 + j.1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast heq
    push_cast at hR; linarith
  rw [hcast]; ring1

/-- Global quadratic polynomial exactness of `gaoDN n dx`: for every `n ≥ 8`, `dx ≠ 0`, polynomial
$p \in \mathbb{R}[X]$ of degree at most $2$, and $M$-grid index `j : Fin (n - 1)` (including all
boundary closure rows), `gaoDN n dx` evaluates $p'$ exactly at `staggeredNodeM x0 dx j`. -/
theorem gaoDN_mulVec_poly_eq_derivative {n : ℕ} (hn : 8 ≤ n) {x0 dx : ℝ} (hdx : dx ≠ 0)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) (j : Fin (n - 1)) :
    (gaoDN n dx *ᵥ fun i ↦ p.eval (staggeredNodeN x0 dx i)) j =
      p.derivative.eval (staggeredNodeM x0 dx j) := by
  have hj : j.1 < n - 1 := j.2
  rcases Nat.lt_or_ge j.1 3 with hj3 | hj3
  · have hunit := gaoUnitDN_top_quad_exact hn x0 dx hp hj3
    rw [gaoDN_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hunit, inv_mul_cancel_left₀ hdx]
  · rcases Nat.lt_or_ge (j.1 + 3) (n - 1) with hjint | hjbot
    · exact gaoDN_mulVec_poly_interior_eq_derivative hdx (by omega) hj3 hjint
    · have hrev3 : (Fin.rev j).1 < 3 := by rw [Fin.val_rev]; omega
      let xR : ℝ := x0 + ((n - 1 : ℕ) : ℝ) * dx
      have htop := gaoUnitDN_top_quad_exact hn xR (-dx) hp hrev3
      have hsum : (gaoUnitDN n *ᵥ fun i ↦ p.eval (staggeredNodeN x0 dx i)) j =
          -(gaoUnitDN n *ᵥ fun i ↦ p.eval (staggeredNodeN xR (-dx) i)) (Fin.rev j) := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← sum_fin_rev (fun i ↦ gaoUnitDN n j i * p.eval (staggeredNodeN x0 dx i)),
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdn := gaoUnitDN_rev hn (Fin.rev j) i
        rw [Fin.rev_rev] at hdn
        rw [staggeredNodeN_rev x0 dx i, hdn]; ring1
      have hnode : staggeredNodeM xR (-dx) (Fin.rev j) = staggeredNodeM x0 dx j := by
        rw [← staggeredNodeM_rev x0 dx (Fin.rev j), Fin.rev_rev]
      rw [gaoDN_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hsum, htop, hnode]
      calc dx⁻¹ * -(-dx * p.derivative.eval (staggeredNodeM x0 dx j))
          = (dx⁻¹ * dx) * p.derivative.eval (staggeredNodeM x0 dx j) := by ring1
        _ = p.derivative.eval (staggeredNodeM x0 dx j) := by rw [inv_mul_cancel₀ hdx, one_mul]

private lemma gaoUnitDM_top_quad_exact {n : ℕ} (hn : 8 ≤ n) (x0 dx : ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) {i : Fin n} (hi4 : i.1 < 4) :
    (gaoUnitDM n *ᵥ fun j ↦ p.eval (staggeredNodeM x0 dx j)) i =
      dx * p.derivative.eval (staggeredNodeN x0 dx i) := by
  simp only [Matrix.mulVec, dotProduct]
  rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with hiv | hiv | hiv | hiv
  · rw [sum_first_five_fin (by omega) _ (fun x hx ↦ by
      rw [gaoUnitDM_row0 hiv]; split_ifs <;> first | omega | ring1)]
    simp only [gaoUnitDM_row0 hiv, hiv, eval_of_natDegree_le_two hp,
      eval_derivative_of_natDegree_le_two hp, staggeredNodeN_def, staggeredNodeM_def]
    norm_num; ring1
  · rw [sum_first_five_fin (by omega) _ (fun x hx ↦ by
      rw [gaoUnitDM_row1 hiv]; split_ifs <;> first | omega | ring1)]
    simp only [gaoUnitDM_row1 hiv, hiv, eval_of_natDegree_le_two hp,
      eval_derivative_of_natDegree_le_two hp, staggeredNodeN_def, staggeredNodeM_def]
    norm_num; ring1
  · rw [sum_first_five_fin (by omega) _ (fun x hx ↦ by
      rw [gaoUnitDM_row2 hiv]; split_ifs <;> first | omega | ring1)]
    simp only [gaoUnitDM_row2 hiv, hiv, eval_of_natDegree_le_two hp,
      eval_derivative_of_natDegree_le_two hp, staggeredNodeN_def, staggeredNodeM_def]
    norm_num; ring1
  · rw [sum_first_five_fin (by omega) _ (fun x hx ↦ by
      rw [gaoUnitDM_row3 hiv]; split_ifs <;> first | omega | ring1)]
    simp only [gaoUnitDM_row3 hiv, hiv, eval_of_natDegree_le_two hp,
      eval_derivative_of_natDegree_le_two hp, staggeredNodeN_def, staggeredNodeM_def]
    norm_num; ring1

/-- Global quadratic polynomial exactness of `gaoDM n dx`: for every `n ≥ 8`, `dx ≠ 0`, polynomial
$p \in \mathbb{R}[X]$ of degree at most $2$, and $N$-grid index `i : Fin n` (including all boundary
closure rows), `gaoDM n dx` evaluates $p'$ exactly at `staggeredNodeN x0 dx i`. -/
theorem gaoDM_mulVec_poly_eq_derivative {n : ℕ} (hn : 8 ≤ n) {x0 dx : ℝ} (hdx : dx ≠ 0)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) (i : Fin n) :
    (gaoDM n dx *ᵥ fun j ↦ p.eval (staggeredNodeM x0 dx j)) i =
      p.derivative.eval (staggeredNodeN x0 dx i) := by
  have hi : i.1 < n := i.2
  rcases Nat.lt_or_ge i.1 4 with hi4 | hi4
  · have hunit := gaoUnitDM_top_quad_exact hn x0 dx hp hi4
    rw [gaoDM_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hunit, inv_mul_cancel_left₀ hdx]
  · rcases Nat.lt_or_ge (i.1 + 4) n with hiint | hibot
    · exact gaoDM_mulVec_poly_interior_eq_derivative hdx (by omega) hi4 hiint
    · have hrev4 : (Fin.rev i).1 < 4 := by rw [Fin.val_rev]; omega
      let xR : ℝ := x0 + ((n - 1 : ℕ) : ℝ) * dx
      have htop := gaoUnitDM_top_quad_exact hn xR (-dx) hp hrev4
      have hsum : (gaoUnitDM n *ᵥ fun j ↦ p.eval (staggeredNodeM x0 dx j)) i =
          -(gaoUnitDM n *ᵥ fun j ↦ p.eval (staggeredNodeM xR (-dx) j)) (Fin.rev i) := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← sum_fin_rev (fun j ↦ gaoUnitDM n i j * p.eval (staggeredNodeM x0 dx j)),
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdm := gaoUnitDM_rev hn (Fin.rev i) j
        rw [Fin.rev_rev] at hdm
        rw [staggeredNodeM_rev x0 dx j, hdm]; ring1
      have hnode : staggeredNodeN xR (-dx) (Fin.rev i) = staggeredNodeN x0 dx i := by
        rw [← staggeredNodeN_rev x0 dx (Fin.rev i), Fin.rev_rev]
      rw [gaoDM_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hsum, htop, hnode]
      calc dx⁻¹ * -(-dx * p.derivative.eval (staggeredNodeN x0 dx i))
          = (dx⁻¹ * dx) * p.derivative.eval (staggeredNodeN x0 dx i) := by ring1
        _ = p.derivative.eval (staggeredNodeN x0 dx i) := by rw [inv_mul_cancel₀ hdx, one_mul]

/-- Exact quadratic left-boundary extrapolation by `gaoPL n`: for `n ≥ 8` and any polynomial
$p \in \mathbb{R}[X]$ of degree at most $2$, taking the dot product of `gaoPL n` with $M$-grid
evaluations of $p$ recovers $p(x_0)$. -/
theorem gaoPL_dotProduct_poly_eq_eval {n : ℕ} (hn : 8 ≤ n) (x0 dx : ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    gaoPL n ⬝ᵥ (fun j ↦ p.eval (staggeredNodeM x0 dx j)) = p.eval x0 := by
  simp only [dotProduct]
  rw [sum_first_five_fin (by omega) _ (fun x hx ↦ by
    rw [gaoPL_def]; split_ifs <;> first | omega | ring1)]
  simp only [gaoPL_def, eval_of_natDegree_le_two hp, staggeredNodeM_def]; norm_num; ring1

/-- Exact quadratic right-boundary extrapolation by `gaoPR n`: for `n ≥ 8` and any polynomial
$p \in \mathbb{R}[X]$ of degree at most $2$, taking the dot product of `gaoPR n` with $M$-grid
evaluations of $p$ recovers $p(x_0 + (n - 1) \Delta x)$. -/
theorem gaoPR_dotProduct_poly_eq_eval {n : ℕ} (hn : 8 ≤ n) (x0 dx : ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    gaoPR n ⬝ᵥ (fun j ↦ p.eval (staggeredNodeM x0 dx j)) =
      p.eval (x0 + ((n - 1 : ℕ) : ℝ) * dx) := by
  simp only [dotProduct]
  rw [← sum_fin_rev (fun j ↦ gaoPR n j * p.eval (staggeredNodeM x0 dx j))]
  have hconv : (∑ j : Fin (n - 1), gaoPR n (Fin.rev j) *
      p.eval (staggeredNodeM x0 dx (Fin.rev j))) =
      gaoPL n ⬝ᵥ (fun j ↦ p.eval (staggeredNodeM (x0 + ((n - 1 : ℕ) : ℝ) * dx) (-dx) j)) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gaoPR_rev hn, staggeredNodeM_rev x0 dx j]
  rw [hconv, gaoPL_dotProduct_poly_eq_eval hn _ _ hp]

/-- At the left boundary `i = 0` for `n = 8` and unit spacing `dx = 1`, `gaoDM 8 1` applied to
$M$-grid evaluations of the cubic monomial $X^3$ evaluates to `-23 / 4`. -/
theorem gaoDM_eight_one_mulVec_X_pow_three_zero :
    (gaoDM 8 1 *ᵥ fun j ↦ (Polynomial.X ^ 3 : ℝ[X]).eval (staggeredNodeM 0 1 j))
      ⟨0, by decide⟩ = -23 / 4 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_first_five_fin (by decide) _ (fun x hx ↦ by
    rw [gaoDM_apply, gaoUnitDM_row0 (i := ⟨0, Nat.zero_lt_succ 7⟩) rfl]
    split_ifs <;> first | omega | ring1)]
  simp only [gaoDM_apply, gaoUnitDM_row0 (i := ⟨0, Nat.zero_lt_succ 7⟩) rfl, Polynomial.eval_pow,
    Polynomial.eval_X, staggeredNodeM_def]; norm_num

/-- Boundary formal-order sharpness: at the left boundary `i = 0`, `gaoDM 8 1` is not exact on the
cubic monomial $X^3$ (producing $-23/4$ instead of $(X^3)'(0) = 0$), confirming that the diagonal
norm closure reduces boundary formal accuracy from fourth order to second order. -/
theorem gaoDM_eight_one_not_exact_X_pow_three :
    (gaoDM 8 1 *ᵥ fun j ↦ (Polynomial.X ^ 3 : ℝ[X]).eval (staggeredNodeM 0 1 j))
      ⟨0, by decide⟩ ≠
      (Polynomial.X ^ 3 : ℝ[X]).derivative.eval (staggeredNodeN (n := 8) 0 1 ⟨0, by decide⟩) := by
  rw [gaoDM_eight_one_mulVec_X_pow_three_zero]; simp [staggeredNodeN_def]

/-! ### 4. Periodic Wrapped Fourth-Order Levander Staggered SBP Operator -/

/-- Uniform periodic 1D quadrature weights $\mathcal{A}^N_{\mathrm{per}} = (\Delta x, \dots,
\Delta x)$ on `Fin n`. -/
def periodicLevanderAN (n : ℕ) (dx : ℝ) : Fin n → ℝ := fun _ ↦ dx
theorem periodicLevanderAN_def (n : ℕ) (dx : ℝ) :
    periodicLevanderAN n dx = fun _ ↦ dx := rfl
@[simp, grind =] theorem periodicLevanderAN_apply (n : ℕ) (dx : ℝ) (i : Fin n) :
    periodicLevanderAN n dx i = dx := rfl

/-- Uniform periodic 1D quadrature weights $\mathcal{A}^M_{\mathrm{per}} = (\Delta x, \dots,
\Delta x)$ on `Fin n`. -/
def periodicLevanderAM (n : ℕ) (dx : ℝ) : Fin n → ℝ := fun _ ↦ dx
theorem periodicLevanderAM_def (n : ℕ) (dx : ℝ) :
    periodicLevanderAM n dx = fun _ ↦ dx := rfl
@[simp, grind =] theorem periodicLevanderAM_apply (n : ℕ) (dx : ℝ) (j : Fin n) :
    periodicLevanderAM n dx j = dx := rfl

/-- Periodic $n \times n$ wrapped fourth-order Levander staggered finite difference matrix
$\mathcal{D}^N_{\mathrm{per}}$, placing stencil weights
$[(1/24)/\Delta x, (-9/8)/\Delta x, (9/8)/\Delta x, (-1/24)/\Delta x]$ at cyclic column indices
$(j - 1) \bmod n$, $j$, $(j + 1) \bmod n$, and $(j + 2) \bmod n$. -/
noncomputable def periodicLevanderDN (n : ℕ) (dx : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i ↦
    (if (i.1 + 1) % n = j.1 then (1 / 24 : ℝ) / dx else 0) +
    (if i.1 = j.1 then (-9 / 8 : ℝ) / dx else 0) +
    (if (j.1 + 1) % n = i.1 then (9 / 8 : ℝ) / dx else 0) +
    (if (j.1 + 2) % n = i.1 then (-1 / 24 : ℝ) / dx else 0)
theorem periodicLevanderDN_def (n : ℕ) (dx : ℝ) :
    periodicLevanderDN n dx = Matrix.of fun j i ↦
      (if (i.1 + 1) % n = j.1 then (1 / 24 : ℝ) / dx else 0) +
      (if i.1 = j.1 then (-9 / 8 : ℝ) / dx else 0) +
      (if (j.1 + 1) % n = i.1 then (9 / 8 : ℝ) / dx else 0) +
      (if (j.1 + 2) % n = i.1 then (-1 / 24 : ℝ) / dx else 0) := rfl
@[simp, grind =] theorem periodicLevanderDN_apply (n : ℕ) (dx : ℝ) (j i : Fin n) :
    periodicLevanderDN n dx j i =
      (if (i.1 + 1) % n = j.1 then (1 / 24 : ℝ) / dx else 0) +
      (if i.1 = j.1 then (-9 / 8 : ℝ) / dx else 0) +
      (if (j.1 + 1) % n = i.1 then (9 / 8 : ℝ) / dx else 0) +
      (if (j.1 + 2) % n = i.1 then (-1 / 24 : ℝ) / dx else 0) := rfl

/-- Periodic $n \times n$ wrapped fourth-order Levander staggered finite difference matrix
$\mathcal{D}^M_{\mathrm{per}}$, placing stencil weights
$[(1/24)/\Delta x, (-9/8)/\Delta x, (9/8)/\Delta x, (-1/24)/\Delta x]$ at cyclic column indices
$(i - 2) \bmod n$, $(i - 1) \bmod n$, $i$, and $(i + 1) \bmod n$. -/
noncomputable def periodicLevanderDM (n : ℕ) (dx : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (if (j.1 + 2) % n = i.1 then (1 / 24 : ℝ) / dx else 0) +
    (if (j.1 + 1) % n = i.1 then (-9 / 8 : ℝ) / dx else 0) +
    (if j.1 = i.1 then (9 / 8 : ℝ) / dx else 0) +
    (if (i.1 + 1) % n = j.1 then (-1 / 24 : ℝ) / dx else 0)
theorem periodicLevanderDM_def (n : ℕ) (dx : ℝ) :
    periodicLevanderDM n dx = Matrix.of fun i j ↦
      (if (j.1 + 2) % n = i.1 then (1 / 24 : ℝ) / dx else 0) +
      (if (j.1 + 1) % n = i.1 then (-9 / 8 : ℝ) / dx else 0) +
      (if j.1 = i.1 then (9 / 8 : ℝ) / dx else 0) +
      (if (i.1 + 1) % n = j.1 then (-1 / 24 : ℝ) / dx else 0) := rfl
@[simp, grind =] theorem periodicLevanderDM_apply (n : ℕ) (dx : ℝ) (i j : Fin n) :
    periodicLevanderDM n dx i j =
      (if (j.1 + 2) % n = i.1 then (1 / 24 : ℝ) / dx else 0) +
      (if (j.1 + 1) % n = i.1 then (-9 / 8 : ℝ) / dx else 0) +
      (if j.1 = i.1 then (9 / 8 : ℝ) / dx else 0) +
      (if (i.1 + 1) % n = j.1 then (-1 / 24 : ℝ) / dx else 0) := rfl

private lemma add_mod_eq_if {a k n : ℕ} (ha : a < n) (hk : k ≤ n) :
    (a + k) % n = if a + k < n then a + k else a + k - n := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)

/-- For `5 ≤ n`, the wrapped stencil offsets are pairwise distinct modulo `n`, so at
`(i + 1) % n = j` the entry `periodicLevanderDN n dx j i` equals `(1 / 24) / dx`. -/
theorem periodicLevanderDN_sub_one {n : ℕ} (hn : 5 ≤ n) (dx : ℝ) {j i : Fin n}
    (h : (i.1 + 1) % n = j.1) :
    periodicLevanderDN n dx j i = (1 / 24 : ℝ) / dx := by
  have hi : i.1 < n := i.2; have hj : j.1 < n := j.2
  rw [periodicLevanderDN_apply]
  rw [add_mod_eq_if hi (by omega)] at h ⊢
  rw [add_mod_eq_if hj (by omega), add_mod_eq_if hj (by omega)]
  split_ifs at h ⊢ <;> first | omega | ring1

/-- For `5 ≤ n`, the diagonal entry `periodicLevanderDN n dx j j` equals `(-9 / 8) / dx`. -/
theorem periodicLevanderDN_diag {n : ℕ} (hn : 5 ≤ n) (dx : ℝ) (j : Fin n) :
    periodicLevanderDN n dx j j = (-9 / 8 : ℝ) / dx := by
  have hj : j.1 < n := j.2
  rw [periodicLevanderDN_apply, add_mod_eq_if hj (by omega), add_mod_eq_if hj (by omega)]
  split_ifs <;> first | omega | ring1

/-- For `5 ≤ n`, at `(j + 1) % n = i` the entry `periodicLevanderDN n dx j i` equals
`(9 / 8) / dx`. -/
theorem periodicLevanderDN_add_one {n : ℕ} (hn : 5 ≤ n) (dx : ℝ) {j i : Fin n}
    (h : (j.1 + 1) % n = i.1) :
    periodicLevanderDN n dx j i = (9 / 8 : ℝ) / dx := by
  have hi : i.1 < n := i.2; have hj : j.1 < n := j.2
  rw [periodicLevanderDN_apply]
  rw [add_mod_eq_if hj (by omega)] at h ⊢
  rw [add_mod_eq_if hi (by omega), add_mod_eq_if hj (by omega)]
  split_ifs at h ⊢ <;> first | omega | ring1

/-- For `5 ≤ n`, at `(j + 2) % n = i` the entry `periodicLevanderDN n dx j i` equals
`(-1 / 24) / dx`. -/
theorem periodicLevanderDN_add_two {n : ℕ} (hn : 5 ≤ n) (dx : ℝ) {j i : Fin n}
    (h : (j.1 + 2) % n = i.1) :
    periodicLevanderDN n dx j i = (-1 / 24 : ℝ) / dx := by
  have hi : i.1 < n := i.2; have hj : j.1 < n := j.2
  rw [periodicLevanderDN_apply]
  rw [add_mod_eq_if hj (by omega)] at h ⊢
  rw [add_mod_eq_if hi (by omega), add_mod_eq_if hj (by omega)]
  split_ifs at h ⊢ <;> first | omega | ring1

/-- Skew-transpose duality $\mathcal{D}^M_{\mathrm{per}} = -(\mathcal{D}^N_{\mathrm{per}})^T$ of
the wrapped fourth-order Levander staggered operators for all `n : ℕ` and `dx : ℝ`. -/
theorem periodicLevanderDM_eq_neg_transpose (n : ℕ) (dx : ℝ) :
    periodicLevanderDM n dx = -(periodicLevanderDN n dx)ᵀ := by
  ext i j
  rw [periodicLevanderDM_apply, Matrix.neg_apply, Matrix.transpose_apply, periodicLevanderDN_apply]
  have heq : (j.1 = i.1) ↔ (i.1 = j.1) := eq_comm
  simp only [heq]; split_ifs <;> ring1

/-- For every `n : ℕ` and positive grid spacing `0 < dx`, the wrapped fourth-order Levander
operators `(periodicLevanderAN n dx, periodicLevanderAM n dx, periodicLevanderDN n dx,
periodicLevanderDM n dx)` form a periodic 1D diagonal-norm staggered SBP operator pair. -/
theorem isPeriodicStaggeredSBP_periodicLevander {n : ℕ} {dx : ℝ} (hdx : 0 < dx) :
    IsPeriodicStaggeredSBP (periodicLevanderAN n dx) (periodicLevanderAM n dx)
      (periodicLevanderDN n dx) (periodicLevanderDM n dx) := by
  rw [isPeriodicStaggeredSBP_iff]
  refine ⟨fun _ ↦ hdx, fun _ ↦ hdx, ?_⟩
  ext i j
  rw [staggeredStiffness_apply, periodicLevanderAN_apply, periodicLevanderAM_apply,
    periodicLevanderDM_eq_neg_transpose, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.zero_apply]
  ring1

/-- Instantaneous discrete energy conservation ($\frac{dE}{dt} = 0$) for 1D staggered waves
discretized by the wrapped fourth-order periodic Levander operators for `0 < dx`. -/
theorem hasDerivAt_staggeredEnergy1D_periodicLevander {n : ℕ} {dx : ℝ} (hdx : 0 < dx)
    {βN ρM : Fin n → ℝ} {V S : ℝ → Fin n → ℝ} {V' S' : Fin n → ℝ} {t : ℝ}
    (hV : ∀ j, HasDerivAt (fun s ↦ V s j) (V' j) t)
    (hS : ∀ i, HasDerivAt (fun s ↦ S s i) (S' i) t)
    (hV_ode : Matrix.diagonal (periodicLevanderAM n dx * ρM) *ᵥ V' =
      Matrix.diagonal (periodicLevanderAM n dx) *ᵥ (periodicLevanderDN n dx *ᵥ S t))
    (hS_ode : Matrix.diagonal (periodicLevanderAN n dx * βN) *ᵥ S' =
      Matrix.diagonal (periodicLevanderAN n dx) *ᵥ (periodicLevanderDM n dx *ᵥ V t)) :
    HasDerivAt
      (fun s ↦ staggeredEnergy1D (periodicLevanderAN n dx) βN (periodicLevanderAM n dx) ρM
        (V s) (S s)) 0 t :=
  hasDerivAt_staggeredEnergy1D_periodic (isPeriodicStaggeredSBP_periodicLevander hdx) hV hS
    hV_ode hS_ode

/-- Global-in-time discrete energy conservation $E(t) = E(s)$ for 1D staggered waves discretized
by the wrapped fourth-order periodic Levander operators for `0 < dx`. -/
theorem staggeredEnergy1D_eq_of_periodicLevander {n : ℕ} {dx : ℝ} (hdx : 0 < dx)
    {βN ρM : Fin n → ℝ} {V S V' S' : ℝ → Fin n → ℝ}
    (hV : ∀ t j, HasDerivAt (fun s ↦ V s j) (V' t j) t)
    (hS : ∀ t i, HasDerivAt (fun s ↦ S s i) (S' t i) t)
    (hV_ode : ∀ t, Matrix.diagonal (periodicLevanderAM n dx * ρM) *ᵥ V' t =
      Matrix.diagonal (periodicLevanderAM n dx) *ᵥ (periodicLevanderDN n dx *ᵥ S t))
    (hS_ode : ∀ t, Matrix.diagonal (periodicLevanderAN n dx * βN) *ᵥ S' t =
      Matrix.diagonal (periodicLevanderAN n dx) *ᵥ (periodicLevanderDM n dx *ᵥ V t))
    (t s : ℝ) :
    staggeredEnergy1D (periodicLevanderAN n dx) βN (periodicLevanderAM n dx) ρM (V t) (S t) =
      staggeredEnergy1D (periodicLevanderAN n dx) βN (periodicLevanderAM n dx) ρM (V s) (S s) :=
  staggeredEnergy1D_eq_of_periodic (isPeriodicStaggeredSBP_periodicLevander hdx) hV hS
    hV_ode hS_ode t s

end Papers.arxiv_2012_13863
