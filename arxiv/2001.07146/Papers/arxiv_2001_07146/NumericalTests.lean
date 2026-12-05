module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey P. Shary, Behnam Moradi, "Solving
   interval linear least squares problems by PPS-methods", arXiv:2001.07146,
   https://arxiv.org/abs/2001.07146. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2001_07146.CornerExtrema
public import Papers.arxiv_2001_07146.IntervalMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Numerical Test Examples for Interval Linear Least Squares (`Section 5`)

This module formalizes Section 5 (Examples 1–6) of Shary and Moradi (*Solving interval linear
least squares problems by PPS-methods*, `arXiv:2001.07146`) under standard Lean axioms:

1. **Example 1 (`\eqref{1DParSys}`–`\eqref{NormSystem}`)**:
   `3 × 2` system with single interval entry `[0, 10]`, full-rank proof via
   `hasFullRankReal_iff_mulVecLin_injective`, exact normal equations and parametric solution curve
   `x₁(t) = (250t - 20) / (13t² + 36t + 89)`, `x₂(t) = (-60t² + 50t - 220) / (13t² + 36t + 89)`,
   exact coordinate extrema attainment `-20 / 89` (`t = 0`), `-520 / 159` (`t = 10`), and verified
   outer box enclosure.
2. **Example 2 (`\eqref{ExampleGay}`)**:
   Gay's `6 × 2` uniform-intervalized regression system, full-rank verification, and point
   midpoint solution lying inside `[0.5056, 0.7118] × [0.3363, 1.6503]`.
3. **Example 3 (`\eqref{ExampleBentbib}` and Rohn's overdetermined system)**:
   `overdeterminedUnitedSolSet`, unconditional inclusion `overdeterminedUnitedSolSet ⊆ lsqSolSet`,
   full-rank verification of Bentbib's `3 × 2` interval matrix, and concrete solution witnesses.
4. **Example 4 (`\eqref{Examp4Sys}`)**:
   `3 × 2` interval system with two interval parameters, full-rank verification, and corner
   solution evaluations inside `[0.8461, 1.6858] × [0.1538, 0.9889]`.
5. **Example 5 (, eq. `\eqref{SampleILS}`)**:
   Exact Moore–Penrose pseudoinverse `sampleILSMatrix.midMatrix.pinv`, spectral radius bound
   `realSpectralRadius (matAbs (sampleILSMatrix.midMatrix.pinv) * sampleILSMatrix.radMatrix) < 1`
   yielding `HasFullRank` via Criterion 1, and singular-value reserve verification.
6. **Example 6 (, eqs. `\eqref{systoft}` and `\eqref{raito2}`)**:
   General parametric Toft-type overdetermined `m × n` extended matrix `toftExtendedMatrix`
   (`m ≥ n + 1`, `n ≥ 2`) with sufficient lower-block full-rank criteria
   (`toftExtendedMatrix_hasFullRank`) and concrete `15 × 12` specialization (`r = 1/10`,
   `s = 1/20`, `θ = 4`, `R = 1/5`) satisfying `lsqSolSet = extendedSolSet`.

## Main declarations

- `ex1Matrix`, `ex1Rhs`, `ex1ParamMatrix`, `ex1_hasFullRank`, `ex1_normalEq_iff`,
  `ex1_lsqSolSet_eq_range`, `ex1_exactMin_coords`, `ex1_lsqSolSet_bounds`.
- `ex2Matrix`, `ex2Rhs`, `ex2Matrix_midMatrix`, `ex2Rhs_midVec`, `ex2_hasFullRank`,
  `ex2_midSol_mem`.
- `overdeterminedUnitedSolSet`, `overdeterminedUnitedSolSet_subset_lsqSolSet`,
  `ex3Matrix`, `ex3RhsBentbib`, `ex3RhsRohn`, `ex3_hasFullRank`, `ex3_bentbib_witness`,
  `ex3_rohn_witness`.
- `ex4Matrix`, `ex4Rhs`, `ex4_hasFullRank`, `ex4_corner_sol_mem`.
- `sampleILS_midMatrix_pinv`, `sampleILS_abs_pinv_mul_rad`, `sampleILS_spectralRadius_lt_one`,
  `sampleILS_hasFullRank_of_criteria1`, `sampleILS_singularValue_bounds`.
- `toftExtendedMatrix`, `toftExtendedRhs`, `toftExtendedMatrix_hasFullRank`,
  `ex6Matrix`, `ex6Rhs`, `ex6_hasFullRank`, `ex6_lsqSolSet_eq_extendedSolSet`.

## Source correspondence

From `SharyMoradi-IntervalLSQ-PPS.tex`, Section 5 (lines 1812–2273):
- Example 1 (lines 1822–1908), `\eqref{1DParSys}`–`\eqref{NormSystem}`: `ex1Matrix`, `ex1Rhs`,
  `ex1_hasFullRank`, `ex1_normalEq_iff`, `ex1_lsqSolSet_eq_range`, `ex1_exactMin_coords`,
  `ex1_lsqSolSet_bounds`.
- Example 2 (lines 1910–1982), `\eqref{ExampleGay}`: `ex2Matrix`, `ex2Rhs`, `ex2_hasFullRank`,
  `ex2_midSol_mem`.
- Example 3 (lines 1984–2059), `\eqref{ExampleBentbib}` and Rohn's system:
  `overdeterminedUnitedSolSet`, `overdeterminedUnitedSolSet_subset_lsqSolSet`, `ex3Matrix`,
  `ex3RhsBentbib`, `ex3RhsRohn`, `ex3_hasFullRank`, `ex3_bentbib_witness`, `ex3_rohn_witness`.
- Example 4 (lines 2061–2110), `\eqref{Examp4Sys}`: `ex4Matrix`, `ex4Rhs`, `ex4_hasFullRank`,
  `ex4_corner_sol_mem`.
- Example 5 (lines 2115–2183), : `sampleILS_midMatrix_pinv`,
  `sampleILS_abs_pinv_mul_rad`, `sampleILS_spectralRadius_lt_one`,
  `sampleILS_hasFullRank_of_criteria1`, `sampleILS_singularValue_bounds`.
- Example 6 (lines 2188–2273), , `\eqref{systoft}`, `\eqref{raito2}`:
  `toftExtendedMatrix`, `toftExtendedRhs`, `toftExtendedMatrix_hasFullRank`,
  `ex6Matrix`, `ex6Rhs`, `ex6_hasFullRank`, `ex6_lsqSolSet_eq_extendedSolSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2001_07146

open Matrix NumericalAnalysis

/-! ### Example 1: Single-parameter 3 × 2 interval least-squares problem -/

section Example1

/-- `3 × 2` single-parameter interval test matrix with interval entry `[0, 10]` at `(0, 0)`. -/
noncomputable def ex1Matrix : IntervalMatrix (Fin 3) (Fin 2) :=
  Matrix.of ![
    ![⟨0, 10, by norm_num⟩, RealInterval.singleton 2],
    ![RealInterval.singleton (-1), RealInterval.singleton 3],
    ![RealInterval.singleton 3, RealInterval.singleton (-2)]
  ]

/-- `3`-vector point right-hand side `(10, -20, 0)ᵀ` paired with `ex1Matrix`. -/
noncomputable def ex1Rhs : IntervalVec (Fin 3) :=
  ![RealInterval.singleton 10, RealInterval.singleton (-20), RealInterval.singleton 0]

/-- Parametric point `3 × 2` matrix `M(t)` specializing `ex1Matrix` at `t : ℝ`. -/
def ex1ParamMatrix (t : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![ ![t, 2], ![-1, 3], ![3, -2] ]

/-- Point right-hand side vector `(10, -20, 0)ᵀ` for `ex1ParamMatrix`. -/
def ex1ParamVec : Fin 3 → ℝ := ![10, -20, 0]

/-- Coordinate curve `x(t)` solving the normal equations of `ex1ParamMatrix t *ᵥ x = ex1ParamVec`.
-/
noncomputable def ex1Curve (t : ℝ) : Fin 2 → ℝ :=
  ![(250 * t - 20) / (13 * t ^ 2 + 36 * t + 89),
    (-60 * t ^ 2 + 50 * t - 220) / (13 * t ^ 2 + 36 * t + 89)]

private lemma ex1_denom_pos (t : ℝ) (ht0 : 0 ≤ t) :
    0 < 13 * t ^ 2 + 36 * t + 89 := by positivity

/-- Exact entries of `ex1Matrix`. -/
@[simp, grind =] theorem ex1Matrix_apply (i : Fin 3) (j : Fin 2) :
    ex1Matrix i j =
      (Matrix.of ![
        ![⟨0, 10, by norm_num⟩, RealInterval.singleton 2],
        ![RealInterval.singleton (-1), RealInterval.singleton 3],
        ![RealInterval.singleton 3, RealInterval.singleton (-2)]
      ] : IntervalMatrix (Fin 3) (Fin 2)) i j := rfl

/-- Exact entries of `ex1Rhs`. -/
@[simp, grind =] theorem ex1Rhs_apply (i : Fin 3) :
    ex1Rhs i =
      (![RealInterval.singleton 10, RealInterval.singleton (-20),
        RealInterval.singleton 0] : IntervalVec (Fin 3)) i := rfl

/-- Characterization of matrices in `ex1Matrix` as `ex1ParamMatrix t` with `0 ≤ t ∧ t ≤ 10`. -/
theorem mem_ex1Matrix_iff (M : Matrix (Fin 3) (Fin 2) ℝ) :
    IntervalMatrix.mem ex1Matrix M ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 10 ∧ M = ex1ParamMatrix t := by
  constructor
  · intro hM
    have h00 : 0 ≤ M 0 0 ∧ M 0 0 ≤ 10 := by
      simpa [RealInterval.mem_def] using hM 0 0
    refine ⟨M 0 0, h00.1, h00.2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · simpa [ex1ParamMatrix] using hM 0 1
    · simpa [ex1ParamMatrix] using hM 1 0
    · simpa [ex1ParamMatrix] using hM 1 1
    · simpa [ex1ParamMatrix] using hM 2 0
    · simpa [ex1ParamMatrix] using hM 2 1
  · rintro ⟨t, ht0, ht10, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> simp [ex1ParamMatrix, RealInterval.mem_def, ht0, ht10]

/-- `ex1Matrix` has full column rank (`m = 3 ≥ 2`). -/
theorem ex1_hasFullRank : IntervalMatrix.HasFullRank ex1Matrix := by
  intro M hM
  rw [hasFullRankReal_iff_mulVecLin_injective
      (by decide : Fintype.card (Fin 2) ≤ Fintype.card (Fin 3)),
    injective_iff_map_eq_zero M.mulVecLin]
  intro x hx
  change M *ᵥ x = 0 at hx
  obtain ⟨t, -, -, rfl⟩ := (mem_ex1Matrix_iff M).mp hM
  have h1 : -x 0 + 3 * x 1 = 0 := by
    simpa [ex1ParamMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 1
  have h2 : 3 * x 0 + -(2 * x 1) = 0 := by
    simpa [ex1ParamMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 2
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  ext i; fin_cases i <;> assumption

/-- Explicit normal-equation equivalence for `ex1ParamMatrix t *ᵥ x = ex1ParamVec` (`t ≥ 0`). -/
theorem ex1_normalEq_iff (t : ℝ) (ht0 : 0 ≤ t) (x : Fin 2 → ℝ) :
    ((ex1ParamMatrix t)ᵀ * ex1ParamMatrix t) *ᵥ x = (ex1ParamMatrix t)ᵀ *ᵥ ex1ParamVec ↔
      x = ex1Curve t := by
  have hden : 0 < 13 * t ^ 2 + 36 * t + 89 := ex1_denom_pos t ht0
  have hAtA : (ex1ParamMatrix t)ᵀ * ex1ParamMatrix t =
      Matrix.of ![ ![t ^ 2 + 10, 2 * t - 9], ![2 * t - 9, 17] ] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex1ParamMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hAtb : (ex1ParamMatrix t)ᵀ *ᵥ ex1ParamVec = ![10 * t + 20, -40] := by
    ext i; fin_cases i <;>
      simp [ex1ParamMatrix, ex1ParamVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hsys :
      (((ex1ParamMatrix t)ᵀ * ex1ParamMatrix t) *ᵥ x = (ex1ParamMatrix t)ᵀ *ᵥ ex1ParamVec) ↔
        ((t ^ 2 + 10) * x 0 + (2 * t - 9) * x 1 = 10 * t + 20 ∧
          (2 * t - 9) * x 0 + 17 * x 1 = -40) := by
    rw [hAtA, hAtb]
    constructor
    · intro heq
      have c0 := congrFun heq 0
      have c1 := congrFun heq 1
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] at c0 c1
      exact ⟨c0, c1⟩
    · rintro ⟨e0, e1⟩
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0, e1]
  rw [hsys]
  constructor
  · rintro ⟨e0, e1⟩
    ext i; fin_cases i
    · have hid : (13 * t ^ 2 + 36 * t + 89) * x 0 = 250 * t - 20 := by
        linear_combination 17 * e0 - (2 * t - 9) * e1
      change x 0 = (250 * t - 20) / (13 * t ^ 2 + 36 * t + 89)
      exact (eq_div_iff hden.ne').mpr (by rw [mul_comm]; exact hid)
    · have hid : (13 * t ^ 2 + 36 * t + 89) * x 1 = -60 * t ^ 2 + 50 * t - 220 := by
        linear_combination -(2 * t - 9) * e0 + (t ^ 2 + 10) * e1
      change x 1 = (-60 * t ^ 2 + 50 * t - 220) / (13 * t ^ 2 + 36 * t + 89)
      exact (eq_div_iff hden.ne').mpr (by rw [mul_comm]; exact hid)
  · rintro rfl
    change ((t ^ 2 + 10) * ((250 * t - 20) / (13 * t ^ 2 + 36 * t + 89)) +
        (2 * t - 9) * ((-60 * t ^ 2 + 50 * t - 220) / (13 * t ^ 2 + 36 * t + 89)) =
        10 * t + 20) ∧
      ((2 * t - 9) * ((250 * t - 20) / (13 * t ^ 2 + 36 * t + 89)) +
        17 * ((-60 * t ^ 2 + 50 * t - 220) / (13 * t ^ 2 + 36 * t + 89)) = -40)
    constructor
    · field_simp [hden.ne']; ring
    · field_simp [hden.ne']; ring

/-- Exact parametric description of the least-squares solution set of `ex1Matrix x = ex1Rhs`:
`lsqSolSet ex1Matrix ex1Rhs = { ex1Curve t | 0 ≤ t ∧ t ≤ 10 }`. -/
theorem ex1_lsqSolSet_eq_range :
    lsqSolSet ex1Matrix ex1Rhs = { x : Fin 2 → ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 10 ∧ x = ex1Curve t } := by
  rw [lsqSolSet_eq_normalSolSet]
  ext x
  simp only [mem_normalSolSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨M, v, hM, hv, hnorm⟩
    obtain ⟨t, ht0, ht10, rfl⟩ := (mem_ex1Matrix_iff M).mp hM
    have hv_eq : v = ex1ParamVec := by
      ext i; fin_cases i
      · simpa [ex1ParamVec] using hv 0
      · simpa [ex1ParamVec] using hv 1
      · simpa [ex1ParamVec] using hv 2
    rw [hv_eq] at hnorm
    exact ⟨t, ht0, ht10, (ex1_normalEq_iff t ht0 x).mp hnorm⟩
  · rintro ⟨t, ht0, ht10, rfl⟩
    refine ⟨ex1ParamMatrix t, ex1ParamVec, (mem_ex1Matrix_iff _).mpr ⟨t, ht0, ht10, rfl⟩,
      fun i ↦ by fin_cases i <;> simp [ex1ParamVec], (ex1_normalEq_iff t ht0 _).mpr rfl⟩

/-- Exact coordinatewise minima for `ex1Matrix x = ex1Rhs`:
`min x₁ = -20 / 89` (attained at `t = 0`) and `min x₂ = -520 / 159` (attained at `t = 10`). -/
theorem ex1_exactMin_coords :
    IsLeast ((fun x : Fin 2 → ℝ ↦ x 0) '' lsqSolSet ex1Matrix ex1Rhs) (-20 / 89) ∧
    IsLeast ((fun x : Fin 2 → ℝ ↦ x 1) '' lsqSolSet ex1Matrix ex1Rhs) (-520 / 159) := by
  rw [ex1_lsqSolSet_eq_range]
  constructor
  · refine ⟨⟨ex1Curve 0, ⟨0, le_rfl, by norm_num, rfl⟩, by norm_num [ex1Curve]⟩, ?_⟩
    rintro y ⟨x, ⟨t, ht0, ht10, rfl⟩, rfl⟩
    change -20 / 89 ≤ (250 * t - 20) / (13 * t ^ 2 + 36 * t + 89)
    have hden : 0 < 13 * t ^ 2 + 36 * t + 89 := ex1_denom_pos t ht0
    rw [div_le_div_iff₀ (by norm_num) hden]
    nlinarith [ht0]
  · refine ⟨⟨ex1Curve 10, ⟨10, by norm_num, le_rfl, rfl⟩, by norm_num [ex1Curve]⟩, ?_⟩
    rintro y ⟨x, ⟨t, ht0, ht10, rfl⟩, rfl⟩
    change -520 / 159 ≤ (-60 * t ^ 2 + 50 * t - 220) / (13 * t ^ 2 + 36 * t + 89)
    have hden : 0 < 13 * t ^ 2 + 36 * t + 89 := ex1_denom_pos t ht0
    rw [div_le_div_iff₀ (by norm_num) hden]
    have hpoly : 159 * (-60 * t ^ 2 + 50 * t - 220) - (-520) * (13 * t ^ 2 + 36 * t + 89) =
        10 * (10 - t) * (278 * t + 113) := by ring
    have hnn : 0 ≤ 10 * (10 - t) * (278 * t + 113) := by nlinarith [ht0, ht10]
    linarith

/-- Verified outer box containment (`-20 / 89 ≤ x 0 ≤ 11657 / 5000` and
`-520 / 159 ≤ x 1 ≤ -16229 / 10000`) for every solution in `lsqSolSet ex1Matrix ex1Rhs`. -/
theorem ex1_lsqSolSet_bounds :
    ∀ x ∈ lsqSolSet ex1Matrix ex1Rhs,
      -20 / 89 ≤ x 0 ∧ x 0 ≤ 11657 / 5000 ∧
      -520 / 159 ≤ x 1 ∧ x 1 ≤ -16229 / 10000 := by
  rw [ex1_lsqSolSet_eq_range]
  rintro x ⟨t, ht0, ht10, rfl⟩
  have hden : 0 < 13 * t ^ 2 + 36 * t + 89 := ex1_denom_pos t ht0
  change -20 / 89 ≤ (250 * t - 20) / (13 * t ^ 2 + 36 * t + 89) ∧
    (250 * t - 20) / (13 * t ^ 2 + 36 * t + 89) ≤ 11657 / 5000 ∧
    -520 / 159 ≤ (-60 * t ^ 2 + 50 * t - 220) / (13 * t ^ 2 + 36 * t + 89) ∧
    (-60 * t ^ 2 + 50 * t - 220) / (13 * t ^ 2 + 36 * t + 89) ≤ -16229 / 10000
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hden]; nlinarith [ht0]
  · rw [div_le_div_iff₀ hden (by norm_num)]
    have hsq : 0 ≤ (303082 * t - 830348) ^ 2 + 17382468 := by positivity
    nlinarith [hsq]
  · rw [div_le_div_iff₀ (by norm_num) hden]
    have hpoly : 159 * (-60 * t ^ 2 + 50 * t - 220) - (-520) * (13 * t ^ 2 + 36 * t + 89) =
        10 * (10 - t) * (278 * t + 113) := by ring
    have hnn : 0 ≤ 10 * (10 - t) * (278 * t + 113) := by nlinarith [ht0, ht10]
    linarith
  · rw [div_le_div_iff₀ hden (by norm_num)]
    have hdisc : 0 ≤ (778046 * t - 1084244) ^ 2 + 227629412 := by positivity
    nlinarith [hdisc]

end Example1

/-! ### Example 2: Gay's 6 × 2 interval regression system -/

section Example2

/-- Uniform-intervalized `6 × 2` interval regression matrix around integer nodes `1, 2, 5, 6, 9, 10`
with radius `1 / 4` in the first column and singleton `1` in the second. -/
noncomputable def ex2Matrix : IntervalMatrix (Fin 6) (Fin 2) :=
  Matrix.of ![
    ![⟨3 / 4, 5 / 4, by norm_num⟩, RealInterval.singleton 1],
    ![⟨7 / 4, 9 / 4, by norm_num⟩, RealInterval.singleton 1],
    ![⟨19 / 4, 21 / 4, by norm_num⟩, RealInterval.singleton 1],
    ![⟨23 / 4, 25 / 4, by norm_num⟩, RealInterval.singleton 1],
    ![⟨35 / 4, 37 / 4, by norm_num⟩, RealInterval.singleton 1],
    ![⟨39 / 4, 41 / 4, by norm_num⟩, RealInterval.singleton 1]
  ]

/-- `6`-dimensional right-hand side interval vector of radius `1 / 4` paired with `ex2Matrix`. -/
noncomputable def ex2Rhs : IntervalVec (Fin 6) :=
  ![⟨9 / 4, 11 / 4, by norm_num⟩, ⟨5 / 4, 7 / 4, by norm_num⟩,
    ⟨13 / 4, 15 / 4, by norm_num⟩, ⟨17 / 4, 19 / 4, by norm_num⟩,
    ⟨29 / 4, 31 / 4, by norm_num⟩, ⟨25 / 4, 27 / 4, by norm_num⟩]

/-- Exact entries of `ex2Matrix`. -/
@[simp, grind =] theorem ex2Matrix_apply (i : Fin 6) (j : Fin 2) :
    ex2Matrix i j =
      (Matrix.of ![
        ![⟨3 / 4, 5 / 4, by norm_num⟩, RealInterval.singleton 1],
        ![⟨7 / 4, 9 / 4, by norm_num⟩, RealInterval.singleton 1],
        ![⟨19 / 4, 21 / 4, by norm_num⟩, RealInterval.singleton 1],
        ![⟨23 / 4, 25 / 4, by norm_num⟩, RealInterval.singleton 1],
        ![⟨35 / 4, 37 / 4, by norm_num⟩, RealInterval.singleton 1],
        ![⟨39 / 4, 41 / 4, by norm_num⟩, RealInterval.singleton 1]
      ] : IntervalMatrix (Fin 6) (Fin 2)) i j := rfl

/-- Exact entries of `ex2Rhs`. -/
@[simp, grind =] theorem ex2Rhs_apply (i : Fin 6) :
    ex2Rhs i =
      (![⟨9 / 4, 11 / 4, by norm_num⟩, ⟨5 / 4, 7 / 4, by norm_num⟩,
        ⟨13 / 4, 15 / 4, by norm_num⟩, ⟨17 / 4, 19 / 4, by norm_num⟩,
        ⟨29 / 4, 31 / 4, by norm_num⟩, ⟨25 / 4, 27 / 4, by norm_num⟩] : IntervalVec (Fin 6)) i :=
  rfl

/-- Midpoint `6 × 2` matrix of `ex2Matrix`. -/
theorem ex2Matrix_midMatrix :
    ex2Matrix.midMatrix =
      Matrix.of ![ ![1, 1], ![2, 1], ![5, 1], ![6, 1], ![9, 1], ![10, 1] ] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [RealInterval.mid_def]

/-- Midpoint `6`-vector right-hand side of `ex2Rhs`. -/
theorem ex2Rhs_midVec :
    ex2Rhs.midVec = ![5 / 2, 3 / 2, 7 / 2, 9 / 2, 15 / 2, 13 / 2] := by
  ext i; fin_cases i <;> norm_num [RealInterval.mid_def]

/-- `ex2Matrix` has full column rank (`m = 6 ≥ 2`): rows `0` and `5` are strictly separated in
column `0` while equal to `1` in column `1`. -/
theorem ex2_hasFullRank : IntervalMatrix.HasFullRank ex2Matrix := by
  intro M hM
  rw [hasFullRankReal_iff_mulVecLin_injective
      (by decide : Fintype.card (Fin 2) ≤ Fintype.card (Fin 6)),
    injective_iff_map_eq_zero M.mulVecLin]
  intro x hx
  change M *ᵥ x = 0 at hx
  have h00 : 3 / 4 ≤ M 0 0 ∧ M 0 0 ≤ 5 / 4 := by simpa [RealInterval.mem_def] using hM 0 0
  have h01 : M 0 1 = 1 := by simpa using hM 0 1
  have h50 : 39 / 4 ≤ M 5 0 ∧ M 5 0 ≤ 41 / 4 := by simpa [RealInterval.mem_def] using hM 5 0
  have h51 : M 5 1 = 1 := by simpa using hM 5 1
  have eq0 : M 0 0 * x 0 + x 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01] using congrFun hx 0
  have eq5 : M 5 0 * x 0 + x 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h51] using congrFun hx 5
  have hdiff : (M 5 0 - M 0 0) * x 0 = 0 := by linear_combination eq5 - eq0
  have hpos : 0 < M 5 0 - M 0 0 := by linarith
  have hx0 : x 0 = 0 := (mul_eq_zero.mp hdiff).resolve_left hpos.ne'
  have hx1 : x 1 = 0 := by rw [hx0, mul_zero, zero_add] at eq0; exact eq0
  ext i; fin_cases i <;> assumption

/-- Exact least-squares solution `(79 / 131, 799 / 786)` of the midpoint system `(ex2Matrix,
ex2Rhs)` belongs to `lsqSolSet ex2Matrix ex2Rhs` and lies strictly inside
`[0.5056, 0.7118] × [0.3363, 1.6503]`. -/
theorem ex2_midSol_mem :
    ∃ x ∈ lsqSolSet ex2Matrix ex2Rhs,
      x = ![79 / 131, 799 / 786] ∧
      (5056 / 10000 : ℝ) ≤ x 0 ∧ x 0 ≤ 7118 / 10000 ∧
      (3363 / 10000 : ℝ) ≤ x 1 ∧ x 1 ≤ 16503 / 10000 := by
  let x : Fin 2 → ℝ := ![79 / 131, 799 / 786]
  refine ⟨x, ?_, rfl, by norm_num [x], by norm_num [x], by norm_num [x], by norm_num [x]⟩
  rw [lsqSolSet_eq_normalSolSet, mem_normalSolSet_iff]
  refine ⟨ex2Matrix.midMatrix, ex2Rhs.midVec, ex2Matrix.mem_midMatrix, ex2Rhs.mem_midVec, ?_⟩
  rw [ex2Matrix_midMatrix, ex2Rhs_midVec]
  ext i; fin_cases i <;>
    simp [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_six] <;>
    norm_num

end Example2

/-! ### Example 3: Overdetermined united solution set, Bentbib's and Rohn's systems -/

section Example3

/-- The united solution set `{ x | ∃ M ∈ A, ∃ v ∈ b, M x = v }` of an arbitrary (possibly
rectangular) interval linear system `A x = b`. -/
def overdeterminedUnitedSolSet {m n : Type*} [Fintype n]
    (A : IntervalMatrix m n) (b : IntervalVec m) : Set (n → ℝ) :=
  {x : n → ℝ | ∃ (M : Matrix m n ℝ) (v : m → ℝ), A.mem M ∧ b.mem v ∧ M *ᵥ x = v}

/-- Definitional unfolding of `overdeterminedUnitedSolSet`. -/
theorem overdeterminedUnitedSolSet_def {m n : Type*} [Fintype n]
    (A : IntervalMatrix m n) (b : IntervalVec m) :
    overdeterminedUnitedSolSet A b =
      {x : n → ℝ | ∃ (M : Matrix m n ℝ) (v : m → ℝ), A.mem M ∧ b.mem v ∧ M *ᵥ x = v} := rfl

/-- Membership characterization for `overdeterminedUnitedSolSet`. -/
@[simp, grind =] theorem mem_overdeterminedUnitedSolSet_iff {m n : Type*} [Fintype n]
    {A : IntervalMatrix m n} {b : IntervalVec m} {x : n → ℝ} :
    x ∈ overdeterminedUnitedSolSet A b ↔
      ∃ (M : Matrix m n ℝ) (v : m → ℝ), A.mem M ∧ b.mem v ∧ M *ᵥ x = v := Iff.rfl

/-- The united solution set of any overdetermined interval linear system is contained in its
least-squares solution set. -/
theorem overdeterminedUnitedSolSet_subset_lsqSolSet {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : IntervalMatrix m n) (b : IntervalVec m) :
    overdeterminedUnitedSolSet A b ⊆ lsqSolSet A b := by
  intro x hx
  rcases hx with ⟨M, v, hM, hv, hMx⟩
  rw [lsqSolSet_eq_normalSolSet, mem_normalSolSet_iff]
  refine ⟨M, v, hM, hv, ?_⟩
  rw [← Matrix.mulVec_mulVec, hMx]

/-- `3 × 2` overdetermined interval test matrix with centered off-dominant entries. -/
noncomputable def ex3Matrix : IntervalMatrix (Fin 3) (Fin 2) :=
  Matrix.of ![
    ![⟨1 / 10, 3 / 10, by norm_num⟩, ⟨9 / 10, 11 / 10, by norm_num⟩],
    ![⟨89 / 10, 91 / 10, by norm_num⟩, ⟨4 / 10, 6 / 10, by norm_num⟩],
    ![⟨9 / 10, 11 / 10, by norm_num⟩, ⟨69 / 10, 71 / 10, by norm_num⟩]
  ]

/-- `3`-dimensional interval right-hand side `([0.8, 1.2], [-0.2, 0.2], [1.8, 2.2])ᵀ` paired with
`ex3Matrix`. -/
noncomputable def ex3RhsBentbib : IntervalVec (Fin 3) :=
  ![⟨8 / 10, 12 / 10, by norm_num⟩, ⟨-2 / 10, 2 / 10, by norm_num⟩, ⟨18 / 10, 22 / 10, by norm_num⟩]

/-- Modified `3`-dimensional interval right-hand side `([0.8, 1.2], [0.3, 0.7], [6.8, 7.2])ᵀ` paired
with `ex3Matrix`. -/
noncomputable def ex3RhsRohn : IntervalVec (Fin 3) :=
  ![⟨8 / 10, 12 / 10, by norm_num⟩, ⟨3 / 10, 7 / 10, by norm_num⟩, ⟨68 / 10, 72 / 10, by norm_num⟩]

/-- Exact entries of `ex3Matrix`. -/
@[simp, grind =] theorem ex3Matrix_apply (i : Fin 3) (j : Fin 2) :
    ex3Matrix i j =
      (Matrix.of ![
        ![⟨1 / 10, 3 / 10, by norm_num⟩, ⟨9 / 10, 11 / 10, by norm_num⟩],
        ![⟨89 / 10, 91 / 10, by norm_num⟩, ⟨4 / 10, 6 / 10, by norm_num⟩],
        ![⟨9 / 10, 11 / 10, by norm_num⟩, ⟨69 / 10, 71 / 10, by norm_num⟩]
      ] : IntervalMatrix (Fin 3) (Fin 2)) i j := rfl

/-- Exact entries of `ex3RhsBentbib`. -/
@[simp, grind =] theorem ex3RhsBentbib_apply (i : Fin 3) :
    ex3RhsBentbib i =
      (![⟨8 / 10, 12 / 10, by norm_num⟩, ⟨-2 / 10, 2 / 10, by norm_num⟩,
        ⟨18 / 10, 22 / 10, by norm_num⟩] : IntervalVec (Fin 3)) i := rfl

/-- Exact entries of `ex3RhsRohn`. -/
@[simp, grind =] theorem ex3RhsRohn_apply (i : Fin 3) :
    ex3RhsRohn i =
      (![⟨8 / 10, 12 / 10, by norm_num⟩, ⟨3 / 10, 7 / 10, by norm_num⟩,
        ⟨68 / 10, 72 / 10, by norm_num⟩] : IntervalVec (Fin 3)) i := rfl

/-- `ex3Matrix` has full column rank (`m = 3 ≥ 2`), witnessed by rows `1` and `2`. -/
theorem ex3_hasFullRank : IntervalMatrix.HasFullRank ex3Matrix := by
  intro M hM
  rw [hasFullRankReal_iff_mulVecLin_injective
      (by decide : Fintype.card (Fin 2) ≤ Fintype.card (Fin 3)),
    injective_iff_map_eq_zero M.mulVecLin]
  intro x hx
  change M *ᵥ x = 0 at hx
  have h10 : 89 / 10 ≤ M 1 0 ∧ M 1 0 ≤ 91 / 10 := by
    simpa [RealInterval.mem_def] using hM 1 0
  have h11 : 4 / 10 ≤ M 1 1 ∧ M 1 1 ≤ 6 / 10 := by
    simpa [RealInterval.mem_def] using hM 1 1
  have h20 : 9 / 10 ≤ M 2 0 ∧ M 2 0 ≤ 11 / 10 := by
    simpa [RealInterval.mem_def] using hM 2 0
  have h21 : 69 / 10 ≤ M 2 1 ∧ M 2 1 ≤ 71 / 10 := by
    simpa [RealInterval.mem_def] using hM 2 1
  have eq1 : M 1 0 * x 0 + M 1 1 * x 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 1
  have eq2 : M 2 0 * x 0 + M 2 1 * x 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 2
  have hcomb0 : (M 1 0 * M 2 1 - M 2 0 * M 1 1) * x 0 = 0 := by
    linear_combination M 2 1 * eq1 - M 1 1 * eq2
  have hcomb1 : (M 1 0 * M 2 1 - M 2 0 * M 1 1) * x 1 = 0 := by
    linear_combination M 1 0 * eq2 - M 2 0 * eq1
  have hdet_pos : 0 < M 1 0 * M 2 1 - M 2 0 * M 1 1 := by
    nlinarith [h10.1, h10.2, h11.1, h11.2, h20.1, h20.2, h21.1, h21.2]
  have hx0 : x 0 = 0 := (mul_eq_zero.mp hcomb0).resolve_left hdet_pos.ne'
  have hx1 : x 1 = 0 := (mul_eq_zero.mp hcomb1).resolve_left hdet_pos.ne'
  ext i; fin_cases i <;> assumption

/-- Concrete exact midpoint least-squares solution `(-2165 / 132854, 20081 / 66427)` belonging
to `lsqSolSet ex3Matrix ex3RhsBentbib` and lying strictly inside
`[-0.0465, 0.0126] × [0.2616, 0.3454]`. -/
theorem ex3_bentbib_witness :
    ∃ x ∈ lsqSolSet ex3Matrix ex3RhsBentbib,
      x = ![-2165 / 132854, 20081 / 66427] ∧
      (-465 / 10000 : ℝ) ≤ x 0 ∧ x 0 ≤ 126 / 10000 ∧
      (2616 / 10000 : ℝ) ≤ x 1 ∧ x 1 ≤ 3454 / 10000 := by
  let x : Fin 2 → ℝ := ![-2165 / 132854, 20081 / 66427]
  refine ⟨x, ?_, rfl, by norm_num [x], by norm_num [x], by norm_num [x], by norm_num [x]⟩
  rw [lsqSolSet_eq_normalSolSet, mem_normalSolSet_iff]
  refine ⟨Matrix.of ![ ![1 / 5, 1], ![9, 1 / 2], ![1, 7] ], ![1, 0, 2],
    fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [RealInterval.mem_def] <;> norm_num
  · fin_cases i <;> simp [RealInterval.mem_def] <;> norm_num
  · ext i; fin_cases i <;>
      simp [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_three] <;>
      norm_num

/-- Concrete exact solution witness `(0, 1)` belonging to both `overdeterminedUnitedSolSet` and
`lsqSolSet` for `(ex3Matrix, ex3RhsRohn)`, lying inside `[-0.0375, 0.0363] × [0.9467, 1.0543]`. -/
theorem ex3_rohn_witness :
    ![(0 : ℝ), 1] ∈ overdeterminedUnitedSolSet ex3Matrix ex3RhsRohn ∧
    ![(0 : ℝ), 1] ∈ lsqSolSet ex3Matrix ex3RhsRohn ∧
    (-375 / 10000 : ℝ) ≤ (![(0 : ℝ), 1] 0) ∧ (![(0 : ℝ), 1] 0) ≤ 363 / 10000 ∧
    (9467 / 10000 : ℝ) ≤ (![(0 : ℝ), 1] 1) ∧ (![(0 : ℝ), 1] 1) ≤ 10543 / 10000 := by
  have hmem_u : ![(0 : ℝ), 1] ∈ overdeterminedUnitedSolSet ex3Matrix ex3RhsRohn := by
    refine ⟨ex3Matrix.midMatrix, ![1, 1 / 2, 7], ex3Matrix.mem_midMatrix, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [RealInterval.mem_def] <;> norm_num
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, RealInterval.mid_def] <;> norm_num
  refine ⟨hmem_u, overdeterminedUnitedSolSet_subset_lsqSolSet _ _ hmem_u,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end Example3

/-! ### Example 4: Two-parameter 3 × 2 interval system -/

section Example4

/-- Two-parameter `3 × 2` interval test matrix with interval entries `[0, 2]` and `[3, 5]`. -/
noncomputable def ex4Matrix : IntervalMatrix (Fin 3) (Fin 2) :=
  Matrix.of ![
    ![⟨0, 2, by norm_num⟩, RealInterval.singleton 2],
    ![RealInterval.singleton (-1), ⟨3, 5, by norm_num⟩],
    ![RealInterval.singleton 5, RealInterval.singleton (-2)]
  ]

/-- `3`-dimensional point right-hand side `(-3, 5, 7)ᵀ` paired with `ex4Matrix`. -/
noncomputable def ex4Rhs : IntervalVec (Fin 3) :=
  ![RealInterval.singleton (-3), RealInterval.singleton 5, RealInterval.singleton 7]

/-- Exact entries of `ex4Matrix`. -/
@[simp, grind =] theorem ex4Matrix_apply (i : Fin 3) (j : Fin 2) :
    ex4Matrix i j =
      (Matrix.of ![
        ![⟨0, 2, by norm_num⟩, RealInterval.singleton 2],
        ![RealInterval.singleton (-1), ⟨3, 5, by norm_num⟩],
        ![RealInterval.singleton 5, RealInterval.singleton (-2)]
      ] : IntervalMatrix (Fin 3) (Fin 2)) i j := rfl

/-- Exact entries of `ex4Rhs`. -/
@[simp, grind =] theorem ex4Rhs_apply (i : Fin 3) :
    ex4Rhs i =
      (![RealInterval.singleton (-3), RealInterval.singleton 5,
        RealInterval.singleton 7] : IntervalVec (Fin 3)) i := rfl

/-- `ex4Matrix` has full column rank (`m = 3 ≥ 2`), witnessed by rows `1` and `2`. -/
theorem ex4_hasFullRank : IntervalMatrix.HasFullRank ex4Matrix := by
  intro M hM
  rw [hasFullRankReal_iff_mulVecLin_injective
      (by decide : Fintype.card (Fin 2) ≤ Fintype.card (Fin 3)),
    injective_iff_map_eq_zero M.mulVecLin]
  intro x hx
  change M *ᵥ x = 0 at hx
  have h10 : M 1 0 = -1 := by simpa using hM 1 0
  have h11 : 3 ≤ M 1 1 ∧ M 1 1 ≤ 5 := by simpa [RealInterval.mem_def] using hM 1 1
  have h20 : M 2 0 = 5 := by simpa using hM 2 0
  have h21 : M 2 1 = -2 := by simpa using hM 2 1
  have eq1 : -x 0 + M 1 1 * x 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10] using congrFun hx 1
  have eq2 : 5 * x 0 + -(2 * x 1) = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h20, h21] using congrFun hx 2
  have hcomb : (5 * M 1 1 - 2) * x 1 = 0 := by linear_combination 5 * eq1 + eq2
  have hpos : 0 < 5 * M 1 1 - 2 := by linarith
  have hx1 : x 1 = 0 := (mul_eq_zero.mp hcomb).resolve_left hpos.ne'
  have hx0 : x 0 = 0 := by linarith
  ext i; fin_cases i <;> assumption

/-- Explicit corner-matrix least-squares evaluations for `(ex4Matrix, ex4Rhs)`: corner `M(0, 5)`
yields `(355 / 211, 580 / 633)` and corner `M(2, 3)` yields `(11 / 13, 2 / 13)`, both belonging
to `lsqSolSet ex4Matrix ex4Rhs` and lying inside `[0.8461, 1.6858] × [0.1538, 0.9889]`. -/
theorem ex4_corner_sol_mem :
    let x05 : Fin 2 → ℝ := ![355 / 211, 580 / 633]
    let x23 : Fin 2 → ℝ := ![11 / 13, 2 / 13]
    x05 ∈ lsqSolSet ex4Matrix ex4Rhs ∧
    x23 ∈ lsqSolSet ex4Matrix ex4Rhs ∧
    (8461 / 10000 : ℝ) ≤ x05 0 ∧ x05 0 ≤ 16858 / 10000 ∧
    (1538 / 10000 : ℝ) ≤ x05 1 ∧ x05 1 ≤ 9889 / 10000 ∧
    (8461 / 10000 : ℝ) ≤ x23 0 ∧ x23 0 ≤ 16858 / 10000 ∧
    (1538 / 10000 : ℝ) ≤ x23 1 ∧ x23 1 ≤ 9889 / 10000 := by
  dsimp only
  have hx05 : ![(355 / 211 : ℝ), 580 / 633] ∈ lsqSolSet ex4Matrix ex4Rhs := by
    rw [lsqSolSet_eq_normalSolSet, mem_normalSolSet_iff]
    refine ⟨Matrix.of ![ ![0, 2], ![-1, 5], ![5, -2] ], ![-3, 5, 7], fun i j ↦ ?_,
      fun i ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [RealInterval.mem_def]; norm_num
    · fin_cases i <;> simp
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
        norm_num
  have hx23 : ![(11 / 13 : ℝ), 2 / 13] ∈ lsqSolSet ex4Matrix ex4Rhs := by
    rw [lsqSolSet_eq_normalSolSet, mem_normalSolSet_iff]
    refine ⟨Matrix.of ![ ![2, 2], ![-1, 3], ![5, -2] ], ![-3, 5, 7], fun i j ↦ ?_,
      fun i ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [RealInterval.mem_def]; norm_num
    · fin_cases i <;> simp
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
        norm_num
  refine ⟨hx05, hx23, ?_⟩
  norm_num

end Example4

/-! ### Example 5: Criterion 1 spectral radius & singular value ratio on `sampleILSMatrix` -/

section Example5

/-- Exact Moore–Penrose pseudoinverse of `sampleILSMatrix.midMatrix`. -/
theorem sampleILS_midMatrix_pinv :
    sampleILSMatrix.midMatrix.pinv =
      Matrix.of ![ ![-19 / 198, -1 / 22, -4 / 99], ![4 / 99, 1 / 22, 19 / 198] ] := by
  have hmid : sampleILSMatrix.midMatrix = Matrix.of ![ ![-12, -6], ![-2, 2], ![6, 12] ] :=
    sampleILSMatrix_midMatrix
  have hmul_mid :
      (Matrix.of ![ ![-12, -6], ![-2, 2], ![6, 12] ] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ *
        (Matrix.of ![ ![-12, -6], ![-2, 2], ![6, 12] ] : Matrix (Fin 3) (Fin 2) ℝ) =
        Matrix.of ![ ![184, 140], ![140, 184] ] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hunit : IsUnit (sampleILSMatrix.midMatrixᵀ * sampleILSMatrix.midMatrix) := by
    rw [hmid, Matrix.isUnit_iff_isUnit_det, hmul_mid, Matrix.det_fin_two_of]
    norm_num
  have hfull : HasFullRankReal sampleILSMatrix.midMatrix :=
    (hasFullRankReal_iff_isUnit_transpose_mul_self
      (by decide : Fintype.card (Fin 2) ≤ Fintype.card (Fin 3)) _).mpr hunit
  rw [pinv_eq_of_hasFullRankReal (by decide : Fintype.card (Fin 2) ≤ Fintype.card (Fin 3)) hfull]
  have hinv : (sampleILSMatrix.midMatrixᵀ * sampleILSMatrix.midMatrix)⁻¹ =
      Matrix.of ![ ![23 / 1782, -35 / 3564], ![-35 / 3564, 23 / 1782] ] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hmid, hmul_mid]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hinv, hmid]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Exact computation of `|(mid A)⁺| * rad A` on `sampleILSMatrix`: every entry equals `2 / 11`. -/
theorem sampleILS_abs_pinv_mul_rad :
    matAbs sampleILSMatrix.midMatrix.pinv * sampleILSMatrix.radMatrix =
      Matrix.of ![ ![2 / 11, 2 / 11], ![2 / 11, 2 / 11] ] := by
  rw [sampleILS_midMatrix_pinv, sampleILSMatrix_radMatrix]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, matAbs_apply] <;> norm_num

/-- Spectral-radius bound `ρ(|(mid A)⁺| * rad A) < 1` for `sampleILSMatrix`. -/
theorem sampleILS_spectralRadius_lt_one :
    realSpectralRadius (matAbs sampleILSMatrix.midMatrix.pinv * sampleILSMatrix.radMatrix) < 1 := by
  let B := matAbs sampleILSMatrix.midMatrix.pinv * sampleILSMatrix.radMatrix
  have hB : B = Matrix.of ![ ![2 / 11, 2 / 11], ![2 / 11, 2 / 11] ] :=
    sampleILS_abs_pinv_mul_rad
  open scoped Matrix.Norms.L2Operator in
  rw [realSpectralRadius_lt_one_iff]
  have hspec_le : spectralRadius ℂ (B.map Complex.ofReal) ≤ ‖B.map Complex.ofReal‖₊ :=
    spectralRadius_le_nnNorm _
  have hnorm_C : ‖B.map Complex.ofReal‖ < 1 := by
    have hB_C : B.map Complex.ofReal =
        Matrix.of ![ ![(2 / 11 : ℂ), 2 / 11], ![2 / 11, 2 / 11] ] := by
      rw [hB]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hB_C]
    have hc := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul
      (Matrix.of ![ ![(2 / 11 : ℂ), 2 / 11], ![2 / 11, 2 / 11] ] : Matrix (Fin 2) (Fin 2) ℂ)).1
    refine hc.trans_lt ?_
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hnr : ‖(2 / 11 : ℂ)‖ = 2 / 11 := by
      rw [show (2 / 11 : ℂ) = ((2 / 11 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    rw [hnr, Real.sqrt_lt' one_pos]
    norm_num
  have hnn : (‖B.map Complex.ofReal‖₊ : ENNReal) < 1 := by
    exact_mod_cast hnorm_C
  exact hspec_le.trans_lt hnn

/-- Full-rank verification for `sampleILSMatrix` via the spectral-radius criterion. -/
theorem sampleILS_hasFullRank_of_criteria1 :
    IntervalMatrix.HasFullRank sampleILSMatrix := by
  have hmid : HasFullRankReal sampleILSMatrix.midMatrix := by
    rw [hasFullRankReal_iff_isUnit_transpose_mul_self
      (by decide : Fintype.card (Fin 2) ≤ Fintype.card (Fin 3)),
      sampleILSMatrix_midMatrix, Matrix.isUnit_iff_isUnit_det]
    have hmul :
        (Matrix.of ![ ![-12, -6], ![-2, 2], ![6, 12] ] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ *
          (Matrix.of ![ ![-12, -6], ![-2, 2], ![6, 12] ] : Matrix (Fin 3) (Fin 2) ℝ) =
          Matrix.of ![ ![184, 140], ![140, 184] ] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    rw [hmul, Matrix.det_fin_two_of]; norm_num
  exact hasFullRank_of_spectralRadius_abs_pinv_midMatrix_mul_radMatrix_lt_one
    (by decide : Fintype.card (Fin 2) ≤ Fintype.card (Fin 3)) hmid
    sampleILS_spectralRadius_lt_one

/-- Singular value bounds for `sampleILSMatrix`: `√44 ≤ σ_min(mid A)` and
`σ_max(rad A) ≤ √6`. -/
theorem sampleILS_singularValue_bounds :
    Real.sqrt 44 ≤ sampleILSMatrix.midMatrix.minSingularValue ∧
    (Matrix.toEuclideanLin sampleILSMatrix.radMatrix).singularValues 0 ≤ Real.sqrt 6 := by
  constructor
  · let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
      ⟨Fintype.card (Fin 2) - 1, by simp [finrank_euclideanSpace]⟩
    let u : EuclideanSpace ℝ (Fin 2) :=
      sampleILSMatrix.midMatrix.toEuclideanLin.rightSingularBasis idx
    have hu_norm : ‖u‖ = 1 :=
      sampleILSMatrix.midMatrix.toEuclideanLin.rightSingularBasis.norm_eq_one idx
    have hu_val : ‖sampleILSMatrix.midMatrix.toEuclideanLin u‖ =
        sampleILSMatrix.midMatrix.minSingularValue := by
      simp [Matrix.minSingularValue_def, u, idx]
    have hquad : 44 ≤ ‖sampleILSMatrix.midMatrix.toEuclideanLin u‖ ^ 2 := by
      have hsum : ‖sampleILSMatrix.midMatrix.toEuclideanLin u‖ ^ 2 =
          184 * u 0 ^ 2 + 280 * u 0 * u 1 + 184 * u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sampleILSMatrix_midMatrix]
        simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        ring
      have hunit : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hu_norm
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [hsum]
      nlinarith [sq_nonneg (u 0 + u 1), hunit]
    rw [← hu_val]
    exact Real.sqrt_le_iff.mpr ⟨sampleILSMatrix.midMatrix.minSingularValue_nonneg.trans_eq
      hu_val.symm, hquad⟩
  · open scoped Matrix.Norms.L2Operator in
    rw [← Matrix.l2_opNorm_eq_singularValues_zero]
    have hnorm := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul
      sampleILSMatrix.radMatrix).1
    refine hnorm.trans_eq ?_
    rw [sampleILSMatrix_radMatrix, Fin.sum_univ_three]
    norm_num [Fin.sum_univ_two]

end Example5

/-! ### Example 6: Parametric m × n Toft-type overdetermined system -/

section Example6

/-- Parametric `m × n` overdetermined Toft-type interval matrix:
top `n × n` block is the Toft matrix (diagonal `[1-r, 1+r]`, last column `[i+1-r, i+1+r]`,
last row `[j+1-r, j+1+r]`, remaining entries `0`), and bottom `(m - n) × n` block has
`[θ - s, θ + s]` on its diagonal and `[0, s]` strictly below the diagonal. -/
noncomputable def toftExtendedMatrix (m n : ℕ) (r s θ : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    IntervalMatrix (Fin m) (Fin n) :=
  Matrix.of fun i j ↦
    if (i : ℕ) < n then
      if (i : ℕ) + 1 = n then
        RealInterval.ofMidRad ((j : ℕ) + 1 : ℝ) r hr
      else if (j : ℕ) + 1 = n then
        RealInterval.ofMidRad ((i : ℕ) + 1 : ℝ) r hr
      else if (i : ℕ) = (j : ℕ) then
        RealInterval.ofMidRad 1 r hr
      else
        RealInterval.singleton 0
    else
      let k := (i : ℕ) - n
      if k = (j : ℕ) then
        RealInterval.ofMidRad θ s hs
      else if (j : ℕ) < k then
        ⟨0, s, hs⟩
      else
        RealInterval.singleton 0

/-- Parametric `m`-dimensional interval right-hand side with all entries `[1 - R, 1 + R]`. -/
noncomputable def toftExtendedRhs (m : ℕ) (R : ℝ) (hR : 0 ≤ R) : IntervalVec (Fin m) :=
  fun _ ↦ RealInterval.ofMidRad 1 R hR

/-- Definitional entry formula for `toftExtendedMatrix`. -/
theorem toftExtendedMatrix_apply (m n : ℕ) (r s θ : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (i : Fin m) (j : Fin n) :
    toftExtendedMatrix m n r s θ hr hs i j =
      (if (i : ℕ) < n then
        if (i : ℕ) + 1 = n then RealInterval.ofMidRad ((j : ℕ) + 1 : ℝ) r hr
        else if (j : ℕ) + 1 = n then RealInterval.ofMidRad ((i : ℕ) + 1 : ℝ) r hr
        else if (i : ℕ) = (j : ℕ) then RealInterval.ofMidRad 1 r hr
        else RealInterval.singleton 0
      else if (i : ℕ) - n = (j : ℕ) then RealInterval.ofMidRad θ s hs
      else if (j : ℕ) < (i : ℕ) - n then ⟨0, s, hs⟩
      else RealInterval.singleton 0) := rfl

/-- Definitional entry formula for `toftExtendedRhs`. -/
@[simp, grind =] theorem toftExtendedRhs_apply (m : ℕ) (R : ℝ) (hR : 0 ≤ R) (i : Fin m) :
    toftExtendedRhs m R hR i = RealInterval.ofMidRad 1 R hR := rfl

/-- Full column rank criterion for `toftExtendedMatrix` using the lower block's pivot row `n`:
when `m ≥ n + 1`, `n ≥ 2`, `0 ≤ r < 1`, and `0 ≤ s < θ`, row `n` has a single nonzero positive
entry `M n 0 ≥ θ - s > 0`, forcing `x 0 = 0`, row `0` forces `x (n - 1) = 0`, and the remaining
rows `0 ≤ i < n - 1` force `x i = 0`. -/
theorem toftExtendedMatrix_hasFullRank {m n : ℕ} (hmn : n + 1 ≤ m) (hn : 2 ≤ n)
    {r s θ : ℝ} (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hr1 : r < 1) (hsθ : s < θ) :
    IntervalMatrix.HasFullRank (toftExtendedMatrix m n r s θ hr0 hs0) := by
  intro M hM
  rw [hasFullRankReal_iff_mulVecLin_injective (by simp; omega),
    injective_iff_map_eq_zero M.mulVecLin]
  intro x hx
  change M *ᵥ x = 0 at hx
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hθs : 0 < θ - s := sub_pos.mpr hsθ
  let last : Fin n := ⟨n - 1, by omega⟩
  have hrow_i : ∀ i : Fin n, (i : ℕ) < n - 1 →
      x i = -(M ⟨i.1, by omega⟩ last / M ⟨i.1, by omega⟩ i) * x last := by
    intro i hi
    let i_m : Fin m := ⟨i.1, by omega⟩
    have hdiag : 1 - r ≤ M i_m i := by
      have hm := hM i_m i
      rw [toftExtendedMatrix_apply] at hm
      have hjn : (i : ℕ) + 1 ≠ n := by omega
      simp only [i_m, show i.1 < n from i.2, ↓reduceIte, hjn, RealInterval.mem_ofMidRad_iff] at hm
      exact (abs_sub_le_iff.mp hm).2 |> fun h ↦ by linarith
    have hdiag_pos : 0 < M i_m i := h1r.trans_le hdiag
    have hzero_col : ∀ j : Fin n, j ≠ i → j ≠ last → M i_m j = 0 := by
      intro j hj1 hj2
      have hm := hM i_m j
      rw [toftExtendedMatrix_apply] at hm
      have hjn : (j : ℕ) + 1 ≠ n := fun h ↦ hj2 (Fin.ext (by simp [last]; omega))
      have hij : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj1 (Fin.ext h.symm)
      simp only [i_m, show i.1 < n from i.2, ↓reduceIte, show i.1 + 1 ≠ n by omega,
        hjn, hij, RealInterval.mem_singleton] at hm
      exact hm
    have heq := congrFun hx i_m
    rw [Matrix.mulVec, dotProduct] at heq
    have hsum : ∑ j : Fin n, M i_m j * x j = M i_m i * x i + M i_m last * x last := by
      have hilast : i ≠ last := by intro h; have hv := congrArg Fin.val h; dsimp [last] at hv; omega
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hilast.symm, Finset.mem_univ last⟩)]
      have hzero_rest : ∑ j ∈ (Finset.univ.erase i).erase last, M i_m j * x j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' := Finset.mem_erase.mp hj
        have hj'' := Finset.mem_erase.mp hj'.2
        rw [hzero_col j hj''.1 hj'.1, zero_mul]
      rw [hzero_rest, add_zero]
    rw [hsum] at heq
    have hx_eq : M i_m i * x i = -(M i_m last * x last) := by
      simpa using eq_neg_of_add_eq_zero_left heq
    calc x i = (M i_m i * x i) / M i_m i := (mul_div_cancel_left₀ _ hdiag_pos.ne').symm
      _ = -(M i_m last / M i_m i) * x last := by rw [hx_eq]; ring
  let row_n : Fin m := ⟨n, by omega⟩
  let col0 : Fin n := ⟨0, by omega⟩
  have hm_n0_pos : 0 < M row_n col0 := by
    have hm := hM row_n col0
    rw [toftExtendedMatrix_apply] at hm
    simp only [row_n, col0, lt_irrefl, ↓reduceIte, Nat.sub_self,
      RealInterval.mem_ofMidRad_iff] at hm
    linarith [(abs_sub_le_iff.mp hm).2]
  have h_n_zero : ∀ j : Fin n, j ≠ col0 → M row_n j = 0 := by
    intro j hj
    have hm := hM row_n j
    rw [toftExtendedMatrix_apply] at hm
    have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp only [row_n, lt_irrefl, ↓reduceIte, Nat.sub_self, hj0.symm, Nat.not_lt_zero,
      RealInterval.mem_singleton] at hm
    exact hm
  have heq_n := congrFun hx row_n
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single col0] at heq_n
  · have hx0 : x col0 = 0 := (mul_eq_zero.mp heq_n).resolve_left hm_n0_pos.ne'
    have h0eq := hrow_i col0 (by simp [col0]; omega)
    rw [hx0] at h0eq
    let row0 : Fin m := ⟨0, by omega⟩
    have hm0_last_pos : 0 < M row0 last := by
      have hm := hM row0 last
      rw [toftExtendedMatrix_apply] at hm
      simp only [row0, last, show (0 : ℕ) < n by omega, ↓reduceIte,
        show (0 : ℕ) + 1 ≠ n by omega, show n - 1 + 1 = n by omega,
        RealInterval.mem_ofMidRad_iff] at hm
      linarith [(abs_sub_le_iff.mp hm).2]
    have hm00_pos : 0 < M row0 col0 := by
      have hm := hM row0 col0
      rw [toftExtendedMatrix_apply] at hm
      simp only [row0, col0, show (0 : ℕ) < n by omega, ↓reduceIte,
        show (0 : ℕ) + 1 ≠ n by omega, RealInterval.mem_ofMidRad_iff] at hm
      linarith [(abs_sub_le_iff.mp hm).2]
    have hdiv_ne : M row0 last / M row0 col0 ≠ 0 :=
      div_ne_zero hm0_last_pos.ne' hm00_pos.ne'
    have hx_last : x last = 0 := by
      have hmul0 : (M row0 last / M row0 col0) * x last = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hdiv_ne
    ext i
    by_cases hi : (i : ℕ) = n - 1
    · exact (congrArg x (Fin.ext (by simpa [last] using hi))).trans hx_last
    · simp only [Pi.zero_apply]
      rw [hrow_i i (by omega), hx_last, mul_zero]
  · intro j _ hj; rw [h_n_zero j hj, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Concrete `15 × 12` overdetermined Toft-type interval matrix (`r = 1/10`, `s = 1/20`, `θ = 4`).
-/
noncomputable def ex6Matrix : IntervalMatrix (Fin 15) (Fin 12) :=
  toftExtendedMatrix 15 12 (1 / 10) (1 / 20) 4 (by norm_num) (by norm_num)

/-- Concrete `15`-dimensional interval right-hand side (`R = 1/5`) paired with `ex6Matrix`. -/
noncomputable def ex6Rhs : IntervalVec (Fin 15) :=
  toftExtendedRhs 15 (1 / 5) (by norm_num)

/-- Verification that the concrete `15 × 12` matrix `ex6Matrix` has full column rank
(`HasFullRank`), by specialization of `toftExtendedMatrix_hasFullRank`. -/
theorem ex6_hasFullRank : IntervalMatrix.HasFullRank ex6Matrix :=
  toftExtendedMatrix_hasFullRank (by decide : 12 + 1 ≤ 15) (by decide : 2 ≤ 12)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) ≤ 1 / 20)
    (by norm_num : (1 / 10 : ℝ) < 1) (by norm_num : (1 / 20 : ℝ) < 4)

/-- The least-squares solution set of `(ex6Matrix, ex6Rhs)` equals the projected
solution set of its `27 × 27` extended symmetric system and is nonempty. -/
theorem ex6_lsqSolSet_eq_extendedSolSet :
    lsqSolSet ex6Matrix ex6Rhs = extendedSolSet ex6Matrix ex6Rhs ∧
      (lsqSolSet ex6Matrix ex6Rhs).Nonempty :=
  ⟨lsqSolSet_eq_extendedSolSet _ _, lsqSolSet_nonempty _ _⟩

end Example6

end Papers.arxiv_2001_07146
