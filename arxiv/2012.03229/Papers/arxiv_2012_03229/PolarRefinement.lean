module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Speleers, Deepesh Toshniwal, "A
   general class of $C^1$ smooth rational splines: Application to construction of exact ellipses
   and ellipsoids", arXiv:2012.03229, https://arxiv.org/abs/2012.03229. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03229.PolarExtraction
public import Papers.arxiv_2012_03229.UnivariateRefinement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polar Spline Refinement, Right Inverses, and Optimal Index Choice

Formalizes Section 3.3 (`sec:refinement-surfaces`, `conics_3d.tex:355-437`) of `arXiv:2012.03229v1`
together with two verified source discrepancies:

1. **3×3 polar submatrix `polarMBar` and explicit inverse (`conics_3d.tex:358-399`)**:
   `polarTriMat`, `polarTriMatInv`, `polarAngleMat`, `polarLBar`, `polarMBarOfAngles`,
   `polarMBarInvOfAngles`, `polarMBar`, `polarMBarInv`, determinant formula
   `(polarMBarOfAngles θι θκ).det = (Real.sqrt 3 / 18) * Real.sin (θκ - θι)`, and two-sided
   inverses whenever `Real.sin (θκ - θι) ≠ 0`.
2. **Repaired reduced right inverse `polarDBar` (`conics_3d.tex:400-405`)**:
   `polarDBar` using row `2` (`\bar{M}^{-1}_{3j}`) at `nS + κ`, proving
   `polarBarE nS * polarDBar nS ι κ = 1`, together with `polarDBarBuggy` (literally reproducing the
   duplicate `2j` entry at `conics_3d.tex:404`) and a rank/non-invertibility disproof.
3. **Optimal index choice (`rmk:choice-D`, `conics_3d.tex:430-436`)**:
   `optimalPolarIndex`, proving `optimalPolarIndex nS κ ≠ κ`, `Real.sqrt 3 / 2 ≤ Real.sin (...)`,
   `0.86 < Real.sin (...)`, and `(polarMBar nS (optimalPolarIndex nS κ) κ).det ≥ 1 / 12 > 0`
   for `3 ≤ nS`.
4. **Global right inverses & polar refinement (`eq:polarC1Extraction-inv`, `eq:ref-system-polar`)**:
   `polarSingleD`, `polarDoubleD`, Kronecker product `tpKroneckerMat`, uniqueness, right-inverse
   independence (covering `polarSingleD`, `polarDoubleD`, and `moorePenroseRightInv`), and
   control-point/surface preservation (`polarSingle_refinement`, `polarDouble_refinement`,
   `exists_polarSingle_refinementMat_of_tRefine`).

## Main declarations

* `polarTriMat`, `polarTriMatInv`, `polarAngleMat`, `polarLBar`, `polarMBarOfAngles`,
  `polarMBarInvOfAngles`, `polarMBar`, `polarMBarInv`, `polarMBar_eq_polarBarE_cols`,
  `polarMBarOfAngles_det`, `polarMBarOfAngles_mul_inv`, `polarMBarInv_mul_ofAngles`
* `polarDBar`, `polarBarE_mul_polarDBar`, `polarDBarBuggy`, `erratum_polarDBar_buggy`,
  `erratum_polarDBar_buggy_example`
* `optimalPolarIndex`, `optimalPolarIndex_ne`, `sin_polarAngle_sub_optimal`,
  `sqrt_three_div_two_le_sin_optimal`, `sin_optimal_gt_point86`, `polarMBar_optimal_det`,
  `erratum_polarMBar_det_example`
* `polarSingleD`, `polarSingleE_mul_polarSingleD`, `polarDoubleD`, `polarDoubleE_mul_polarDoubleD`
* `tpKroneckerMat`, `tpBasis_eq_sum_tpKroneckerMat`, `polarSingle_refinement`,
  `polarDouble_refinement`, `exists_polarSingle_refinementMat_of_tRefine`

## Source correspondence (`arXiv:2012.03229v1`)

* Section 3.3 (`conics_3d.tex:355-399`): `polarTriMat`, `polarTriMatInv`, `polarAngleMat`,
  `polarLBar`, `polarMBarOfAngles`, `polarMBarInvOfAngles`, `polarMBar`, `polarMBarInv`,
  `polarMBarOfAngles_det`, `polarMBarOfAngles_mul_inv`, `polarMBarInv_mul_ofAngles`.
* Section 3.3 (`conics_3d.tex:400-429`): `polarDBar`, `polarBarE_mul_polarDBar`, `polarSingleD`,
  `polarSingleE_mul_polarSingleD`, `polarDoubleD`, `polarDoubleE_mul_polarDoubleD`,
  `tpKroneckerMat`, `polarSingle_refinement`, `polarDouble_refinement`,
  `exists_polarSingle_refinementMat_of_tRefine`.
* Section 3.3 (`conics_3d.tex:430-436`): `optimalPolarIndex`,
  `optimalPolarIndex_ne`, `sin_polarAngle_sub_optimal`, `sqrt_three_div_two_le_sin_optimal`,
  `sin_optimal_gt_point86`, `polarMBar_optimal_det`.

## Formalization Notes

* `conics_3d.tex:404`: defines `\bar{D}_{n^s + \kappa, j} := \bar{M}^{-1}_{2j}` (duplicate row 2)
  instead of `\bar{M}^{-1}_{3j}` (0-based row `2`), making `\bar{E} \bar{D} \ne I_3`; formalized
  in `polarDBarBuggy`, `erratum_polarDBar_buggy`, and `erratum_polarDBar_buggy_example`.
* `conics_3d.tex:435` (`rmk:choice-D`): writes `\det(\bar{M}) = \sin(\theta_\kappa - \theta_\iota)
  \ge 0.86`, omitting the factor `\sqrt{3} / 18` from `polarTriMat.det`; at `n^s = 4, \kappa = 0`
  the actual determinant is `\sqrt{3} / 18 < 1 / 10`; formalized in `erratum_polarMBar_det_example`.
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix

/-! ### 1. 3×3 Polar Submatrix `polarMBar` and Explicit Inverse -/

/-- Constant `3 × 3` barycentric gradient/value matrix for the equilateral reference triangle
(`conics_3d.tex:360-364`). -/
noncomputable def polarTriMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 3  | 0, 1 => 0                | 0, 2 => 1 / 3
    | 1, 0 => -1 / 6 | 1, 1 => Real.sqrt 3 / 6  | 1, 2 => 1 / 3
    | 2, 0 => -1 / 6 | 2, 1 => -Real.sqrt 3 / 6 | 2, 2 => 1 / 3

theorem polarTriMat_def :
    polarTriMat = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 / 3  | 0, 1 => 0                | 0, 2 => 1 / 3
      | 1, 0 => -1 / 6 | 1, 1 => Real.sqrt 3 / 6  | 1, 2 => 1 / 3
      | 2, 0 => -1 / 6 | 2, 1 => -Real.sqrt 3 / 6 | 2, 2 => 1 / 3 := by rfl

theorem polarTriMat_apply (i j : Fin 3) :
    polarTriMat i j = match i, j with
      | 0, 0 => 1 / 3  | 0, 1 => 0                | 0, 2 => 1 / 3
      | 1, 0 => -1 / 6 | 1, 1 => Real.sqrt 3 / 6  | 1, 2 => 1 / 3
      | 2, 0 => -1 / 6 | 2, 1 => -Real.sqrt 3 / 6 | 2, 2 => 1 / 3 := by rfl

/-- Explicit inverse of `polarTriMat` (`conics_3d.tex:386-390`). -/
noncomputable def polarTriMatInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => -1            | 0, 2 => -1
    | 1, 0 => 0 | 1, 1 => Real.sqrt 3     | 1, 2 => -Real.sqrt 3
    | 2, 0 => 1 | 2, 1 => 1             | 2, 2 => 1

theorem polarTriMatInv_def :
    polarTriMatInv = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2 | 0, 1 => -1            | 0, 2 => -1
      | 1, 0 => 0 | 1, 1 => Real.sqrt 3     | 1, 2 => -Real.sqrt 3
      | 2, 0 => 1 | 2, 1 => 1             | 2, 2 => 1 := by rfl

theorem polarTriMatInv_apply (i j : Fin 3) :
    polarTriMatInv i j = match i, j with
      | 0, 0 => 2 | 0, 1 => -1            | 0, 2 => -1
      | 1, 0 => 0 | 1, 1 => Real.sqrt 3     | 1, 2 => -Real.sqrt 3
      | 2, 0 => 1 | 2, 1 => 1             | 2, 2 => 1 := by rfl

theorem polarTriMat_mul_inv : polarTriMat * polarTriMatInv = 1 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [polarTriMat_apply, polarTriMatInv_apply] <;>
    nlinarith [hsq3]

theorem polarTriMatInv_mul : polarTriMatInv * polarTriMat = 1 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [polarTriMat_apply, polarTriMatInv_apply] <;>
    nlinarith [hsq3]

theorem polarTriMat_det : polarTriMat.det = Real.sqrt 3 / 18 := by
  rw [Matrix.det_fin_three]
  simp only [polarTriMat_apply]
  ring

/-- `3 × 3` angular factor `[[0, cos θ_ι, cos θ_κ], [0, sin θ_ι, sin θ_κ], [1, 1, 1]]`
(`conics_3d.tex:365-369`). -/
noncomputable def polarAngleMat (θι θκ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => Real.cos θι | 0, 2 => Real.cos θκ
    | 1, 0 => 0 | 1, 1 => Real.sin θι | 1, 2 => Real.sin θκ
    | 2, 0 => 1 | 2, 1 => 1           | 2, 2 => 1

theorem polarAngleMat_def (θι θκ : ℝ) :
    polarAngleMat θι θκ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => Real.cos θι | 0, 2 => Real.cos θκ
      | 1, 0 => 0 | 1, 1 => Real.sin θι | 1, 2 => Real.sin θκ
      | 2, 0 => 1 | 2, 1 => 1           | 2, 2 => 1 := by rfl

theorem polarAngleMat_apply (θι θκ : ℝ) (i j : Fin 3) :
    polarAngleMat θι θκ i j = match i, j with
      | 0, 0 => 0 | 0, 1 => Real.cos θι | 0, 2 => Real.cos θκ
      | 1, 0 => 0 | 1, 1 => Real.sin θι | 1, 2 => Real.sin θκ
      | 2, 0 => 1 | 2, 1 => 1           | 2, 2 => 1 := by rfl

theorem polarAngleMat_det (θι θκ : ℝ) :
    (polarAngleMat θι θκ).det = Real.sin (θκ - θι) := by
  rw [Matrix.det_fin_three]
  simp only [polarAngleMat_apply, Real.sin_sub]
  ring

/-- Cofactor-transpose factor `\bar{L}` of `polarAngleMat` (`conics_3d.tex:394-398`). -/
noncomputable def polarLBar (θι θκ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.sin θι - Real.sin θκ | 0, 1 => Real.cos θκ - Real.cos θι
      | 0, 2 => Real.sin (θκ - θι)
    | 1, 0 => Real.sin θκ               | 1, 1 => -Real.cos θκ | 1, 2 => 0
    | 2, 0 => -Real.sin θι              | 2, 1 => Real.cos θι  | 2, 2 => 0

theorem polarLBar_def (θι θκ : ℝ) :
    polarLBar θι θκ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.sin θι - Real.sin θκ | 0, 1 => Real.cos θκ - Real.cos θι
        | 0, 2 => Real.sin (θκ - θι)
      | 1, 0 => Real.sin θκ               | 1, 1 => -Real.cos θκ | 1, 2 => 0
      | 2, 0 => -Real.sin θι              | 2, 1 => Real.cos θι  | 2, 2 => 0 := by rfl

theorem polarLBar_apply (θι θκ : ℝ) (i j : Fin 3) :
    polarLBar θι θκ i j = match i, j with
      | 0, 0 => Real.sin θι - Real.sin θκ | 0, 1 => Real.cos θκ - Real.cos θι
        | 0, 2 => Real.sin (θκ - θι)
      | 1, 0 => Real.sin θκ               | 1, 1 => -Real.cos θκ | 1, 2 => 0
      | 2, 0 => -Real.sin θι              | 2, 1 => Real.cos θι  | 2, 2 => 0 := by rfl

theorem polarAngleMat_mul_polarLBar (θι θκ : ℝ) :
    polarAngleMat θι θκ * polarLBar θι θκ = Real.sin (θκ - θι) • 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [polarAngleMat_apply, polarLBar_apply, Real.sin_sub] <;> ring

theorem polarLBar_mul_polarAngleMat (θι θκ : ℝ) :
    polarLBar θι θκ * polarAngleMat θι θκ = Real.sin (θκ - θι) • 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [polarAngleMat_apply, polarLBar_apply, Real.sin_sub] <;> ring

/-- Angle-parametrized `3 × 3` polar submatrix `\bar{M}` (`conics_3d.tex:360-369`). -/
noncomputable def polarMBarOfAngles (θι θκ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  polarTriMat * polarAngleMat θι θκ

theorem polarMBarOfAngles_def (θι θκ : ℝ) :
    polarMBarOfAngles θι θκ = polarTriMat * polarAngleMat θι θκ := by rfl

theorem polarMBarOfAngles_apply (θι θκ : ℝ) (i j : Fin 3) :
    polarMBarOfAngles θι θκ i j = (polarTriMat * polarAngleMat θι θκ) i j := by rfl

/-- Angle-parametrized explicit inverse `\bar{M}^{-1}` (`conics_3d.tex:384-390`). -/
noncomputable def polarMBarInvOfAngles (θι θκ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / Real.sin (θκ - θι)) • (polarLBar θι θκ * polarTriMatInv)

theorem polarMBarInvOfAngles_def (θι θκ : ℝ) :
    polarMBarInvOfAngles θι θκ =
      (1 / Real.sin (θκ - θι)) • (polarLBar θι θκ * polarTriMatInv) := by rfl

theorem polarMBarInvOfAngles_apply (θι θκ : ℝ) (i j : Fin 3) :
    polarMBarInvOfAngles θι θκ i j =
      ((1 / Real.sin (θκ - θι)) • (polarLBar θι θκ * polarTriMatInv)) i j := by rfl

/-- `3 × 3` submatrix `\bar{M}` selected at columns `0, n^s + ι, n^s + κ` of `\bar{E}`
(`conics_3d.tex:360-371`). -/
noncomputable def polarMBar (nS : ℕ) (ι κ : Fin nS) : Matrix (Fin 3) (Fin 3) ℝ :=
  polarMBarOfAngles (polarAngle nS ι) (polarAngle nS κ)

theorem polarMBar_def (nS : ℕ) (ι κ : Fin nS) :
    polarMBar nS ι κ = polarMBarOfAngles (polarAngle nS ι) (polarAngle nS κ) := by rfl

theorem polarMBar_apply (nS : ℕ) (ι κ : Fin nS) (i j : Fin 3) :
    polarMBar nS ι κ i j = polarMBarOfAngles (polarAngle nS ι) (polarAngle nS κ) i j := by rfl

/-- Explicit inverse `\bar{M}^{-1}` for indices `ι, κ : Fin nS` (`conics_3d.tex:384-390`). -/
noncomputable def polarMBarInv (nS : ℕ) (ι κ : Fin nS) : Matrix (Fin 3) (Fin 3) ℝ :=
  polarMBarInvOfAngles (polarAngle nS ι) (polarAngle nS κ)

theorem polarMBarInv_def (nS : ℕ) (ι κ : Fin nS) :
    polarMBarInv nS ι κ = polarMBarInvOfAngles (polarAngle nS ι) (polarAngle nS κ) := by rfl

theorem polarMBarInv_apply (nS : ℕ) (ι κ : Fin nS) (i j : Fin 3) :
    polarMBarInv nS ι κ i j =
      polarMBarInvOfAngles (polarAngle nS ι) (polarAngle nS κ) i j := by rfl

theorem polarMBar_eq_polarBarE_cols {nS : ℕ} (hnS : 0 < nS) (ι κ : Fin nS) (l j : Fin 3) :
    polarMBar nS ι κ l j =
      polarBarE nS l (![⟨0, by omega⟩, ⟨nS + ι.1, by omega⟩, ⟨nS + κ.1, by omega⟩] j) := by
  rw [polarMBar_apply, polarMBarOfAngles_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j
  · change polarTriMat l 0 * polarAngleMat _ _ 0 0 + polarTriMat l 1 * polarAngleMat _ _ 1 0 +
      polarTriMat l 2 * polarAngleMat _ _ 2 0 = polarBarE nS l ⟨(⟨0, hnS⟩ : Fin nS).1, by omega⟩
    rw [polarBarE_ring0 l ⟨0, hnS⟩]
    fin_cases l <;> simp [polarTriMat_apply, polarAngleMat_apply]
  · change polarTriMat l 0 * polarAngleMat _ _ 0 1 + polarTriMat l 1 * polarAngleMat _ _ 1 1 +
      polarTriMat l 2 * polarAngleMat _ _ 2 1 = polarBarE nS l ⟨nS + ι.1, by omega⟩
    rw [polarBarE_ring1 l ι]
    fin_cases l <;> simp [polarTriMat_apply, polarAngleMat_apply, triGradU_zero, triGradU_one,
      triGradU_two, triGradV_zero, triGradV_one, triGradV_two] <;> ring
  · change polarTriMat l 0 * polarAngleMat _ _ 0 2 + polarTriMat l 1 * polarAngleMat _ _ 1 2 +
      polarTriMat l 2 * polarAngleMat _ _ 2 2 = polarBarE nS l ⟨nS + κ.1, by omega⟩
    rw [polarBarE_ring1 l κ]
    fin_cases l <;> simp [polarTriMat_apply, polarAngleMat_apply, triGradU_zero, triGradU_one,
      triGradU_two, triGradV_zero, triGradV_one, triGradV_two] <;> ring

theorem polarMBarOfAngles_det (θι θκ : ℝ) :
    (polarMBarOfAngles θι θκ).det = (Real.sqrt 3 / 18) * Real.sin (θκ - θι) := by
  rw [polarMBarOfAngles_def, Matrix.det_mul, polarTriMat_det, polarAngleMat_det]

theorem polarMBarOfAngles_mul_inv {θι θκ : ℝ} (hsin : Real.sin (θκ - θι) ≠ 0) :
    polarMBarOfAngles θι θκ * polarMBarInvOfAngles θι θκ = 1 := by
  calc
    polarMBarOfAngles θι θκ * polarMBarInvOfAngles θι θκ
        = (1 / Real.sin (θκ - θι)) •
            ((polarTriMat * (polarAngleMat θι θκ * polarLBar θι θκ)) * polarTriMatInv) := by
      rw [polarMBarOfAngles_def, polarMBarInvOfAngles_def, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    _ = (1 / Real.sin (θκ - θι)) • (Real.sin (θκ - θι) • (polarTriMat * polarTriMatInv)) := by
      rw [polarAngleMat_mul_polarLBar, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    _ = 1 := by rw [smul_smul, one_div_mul_cancel hsin, one_smul, polarTriMat_mul_inv]

theorem polarMBarInv_mul_ofAngles {θι θκ : ℝ} (hsin : Real.sin (θκ - θι) ≠ 0) :
    polarMBarInvOfAngles θι θκ * polarMBarOfAngles θι θκ = 1 := by
  calc
    polarMBarInvOfAngles θι θκ * polarMBarOfAngles θι θκ
        = (1 / Real.sin (θκ - θι)) •
            ((polarLBar θι θκ * (polarTriMatInv * polarTriMat)) * polarAngleMat θι θκ) := by
      rw [polarMBarOfAngles_def, polarMBarInvOfAngles_def, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    _ = (1 / Real.sin (θκ - θι)) • (Real.sin (θκ - θι) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
      rw [polarTriMatInv_mul, Matrix.mul_one, polarLBar_mul_polarAngleMat]
    _ = 1 := by rw [smul_smul, one_div_mul_cancel hsin, one_smul]

/-! ### 2. Repaired Reduced Right Inverse `polarDBar` and Erratum #1 -/

/-- Repaired sparse reduced right inverse `\bar{D}` of size `2 n^s × 3` (`conics_3d.tex:400-405`):
row `0` receives `\bar{M}^{-1}_{0, j}`, row `n^s + ι` receives `\bar{M}^{-1}_{1, j}`, and row
`n^s + κ` receives `\bar{M}^{-1}_{2, j}` (fixing the duplicate row index `2j` at line 404). -/
noncomputable def polarDBar (nS : ℕ) (ι κ : Fin nS) : Matrix (Fin (2 * nS)) (Fin 3) ℝ :=
  Matrix.of fun k j ↦
    if k.1 = 0 then polarMBarInv nS ι κ 0 j
    else if k.1 = nS + ι.1 then polarMBarInv nS ι κ 1 j
    else if k.1 = nS + κ.1 then polarMBarInv nS ι κ 2 j
    else 0

theorem polarDBar_def (nS : ℕ) (ι κ : Fin nS) :
    polarDBar nS ι κ = Matrix.of fun k j ↦
      if k.1 = 0 then polarMBarInv nS ι κ 0 j
      else if k.1 = nS + ι.1 then polarMBarInv nS ι κ 1 j
      else if k.1 = nS + κ.1 then polarMBarInv nS ι κ 2 j
      else 0 := by rfl

theorem polarDBar_apply (nS : ℕ) (ι κ : Fin nS) (k : Fin (2 * nS)) (j : Fin 3) :
    polarDBar nS ι κ k j =
      if k.1 = 0 then polarMBarInv nS ι κ 0 j
      else if k.1 = nS + ι.1 then polarMBarInv nS ι κ 1 j
      else if k.1 = nS + κ.1 then polarMBarInv nS ι κ 2 j
      else 0 := by rfl

theorem polarBarE_mul_polarDBar {nS : ℕ} (hnS : 0 < nS) {ι κ : Fin nS} (hικ : ι ≠ κ)
    (hsin : Real.sin (polarAngle nS κ - polarAngle nS ι) ≠ 0) :
    polarBarE nS * polarDBar nS ι κ = 1 := by
  let k₀ : Fin (2 * nS) := ⟨0, by omega⟩
  let k₁ : Fin (2 * nS) := ⟨nS + ι.1, by omega⟩
  let k₂ : Fin (2 * nS) := ⟨nS + κ.1, by omega⟩
  have hk10 : k₁ ≠ k₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
  have hk20 : k₂ ≠ k₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₀, k₂] at this; omega
  have hk21 : k₂ ≠ k₁ := fun h ↦ hικ (Fin.ext (by
    have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega))
  ext l j
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk10, Finset.mem_univ k₁⟩),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hk21, Finset.mem_erase.mpr ⟨hk20, Finset.mem_univ k₂⟩⟩)]
  have hrest : ∑ k ∈ ((Finset.univ.erase k₀).erase k₁).erase k₂,
      polarBarE nS l k * polarDBar nS ι κ k j = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne2 : k ≠ k₂ := (Finset.mem_erase.mp hk).1
    have hne1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hne0 : k ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
    rw [polarDBar_apply, ite_eq_right (fun h ↦ hne0 (Fin.ext h)),
      ite_eq_right (fun h ↦ hne1 (Fin.ext h)), ite_eq_right (fun h ↦ hne2 (Fin.ext h)), mul_zero]
  rw [hrest, add_zero]
  have hd0 : polarDBar nS ι κ k₀ j = polarMBarInv nS ι κ 0 j := by
    rw [polarDBar_apply, ite_eq_left rfl]
  have hd1 : polarDBar nS ι κ k₁ j = polarMBarInv nS ι κ 1 j := by
    rw [polarDBar_apply, ite_eq_right (by dsimp [k₁]; omega), ite_eq_left rfl]
  have hd2 : polarDBar nS ι κ k₂ j = polarMBarInv nS ι κ 2 j := by
    rw [polarDBar_apply, ite_eq_right (by dsimp [k₂]; omega),
      ite_eq_right (fun h ↦ hk21 (Fin.ext h)), ite_eq_left rfl]
  have he0 : polarBarE nS l k₀ = polarMBar nS ι κ l 0 :=
    (polarMBar_eq_polarBarE_cols hnS ι κ l 0).symm
  have he1 : polarBarE nS l k₁ = polarMBar nS ι κ l 1 :=
    (polarMBar_eq_polarBarE_cols hnS ι κ l 1).symm
  have he2 : polarBarE nS l k₂ = polarMBar nS ι κ l 2 :=
    (polarMBar_eq_polarBarE_cols hnS ι κ l 2).symm
  rw [hd0, hd1, hd2, he0, he1, he2]
  have hmul := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M l j)
    (polarMBarOfAngles_mul_inv hsin)
  rw [Matrix.mul_apply, Fin.sum_univ_three] at hmul
  rw [← hmul]
  change _ = polarMBar nS ι κ l 0 * polarMBarInv nS ι κ 0 j +
    polarMBar nS ι κ l 1 * polarMBarInv nS ι κ 1 j +
    polarMBar nS ι κ l 2 * polarMBarInv nS ι κ 2 j
  ring

/-- Literal transcription of the buggy reduced right inverse at `conics_3d.tex:402-405`, which
assigns `\bar{M}^{-1}_{1, j}` (1-based `2j`) at both `n^s + ι` and `n^s + κ`. -/
noncomputable def polarDBarBuggy (nS : ℕ) (ι κ : Fin nS) : Matrix (Fin (2 * nS)) (Fin 3) ℝ :=
  Matrix.of fun k j ↦
    if k.1 = 0 then polarMBarInv nS ι κ 0 j
    else if k.1 = nS + ι.1 then polarMBarInv nS ι κ 1 j
    else if k.1 = nS + κ.1 then polarMBarInv nS ι κ 1 j
    else 0

theorem polarDBarBuggy_def (nS : ℕ) (ι κ : Fin nS) :
    polarDBarBuggy nS ι κ = Matrix.of fun k j ↦
      if k.1 = 0 then polarMBarInv nS ι κ 0 j
      else if k.1 = nS + ι.1 then polarMBarInv nS ι κ 1 j
      else if k.1 = nS + κ.1 then polarMBarInv nS ι κ 1 j
      else 0 := by rfl

theorem polarDBarBuggy_apply (nS : ℕ) (ι κ : Fin nS) (k : Fin (2 * nS)) (j : Fin 3) :
    polarDBarBuggy nS ι κ k j =
      if k.1 = 0 then polarMBarInv nS ι κ 0 j
      else if k.1 = nS + ι.1 then polarMBarInv nS ι κ 1 j
      else if k.1 = nS + κ.1 then polarMBarInv nS ι κ 1 j
      else 0 := by rfl

/-- Erratum #1 (`conics_3d.tex:404`): `polarBarE nS * polarDBarBuggy nS ι κ` has rank at most `2`
and therefore can never equal `1` for any `nS` and `ι, κ : Fin nS`. -/
theorem erratum_polarDBar_buggy {nS : ℕ} (ι κ : Fin nS) :
    (polarBarE nS * polarDBarBuggy nS ι κ).rank ≤ 2 ∧
      polarBarE nS * polarDBarBuggy nS ι κ ≠ 1 := by
  let P : Matrix (Fin (2 * nS)) (Fin 2) ℝ := Matrix.of fun k a ↦
    if a.1 = 0 then (if k.1 = 0 then 1 else 0)
    else (if k.1 ≠ 0 ∧ (k.1 = nS + ι.1 ∨ k.1 = nS + κ.1) then 1 else 0)
  let U : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun a j ↦
    if a.1 = 0 then polarMBarInv nS ι κ 0 j else polarMBarInv nS ι κ 1 j
  have hfac : polarDBarBuggy nS ι κ = P * U := by
    ext k j
    rw [Matrix.mul_apply, Fin.sum_univ_two, polarDBarBuggy_apply]
    dsimp [P, U]
    by_cases hk0 : k.1 = 0
    · rw [ite_eq_left hk0, ite_eq_left hk0, ite_eq_right (by omega)]; ring
    · rw [ite_eq_right hk0, ite_eq_right hk0]
      by_cases hki : k.1 = nS + ι.1
      · rw [ite_eq_left hki, ite_eq_left ⟨hk0, Or.inl hki⟩]; ring
      · rw [ite_eq_right hki]
        by_cases hkk : k.1 = nS + κ.1
        · rw [ite_eq_left hkk, ite_eq_left ⟨hk0, Or.inr hkk⟩]; ring
        · rw [ite_eq_right hkk, ite_eq_right (by tauto)]; ring
  have hrank : (polarBarE nS * polarDBarBuggy nS ι κ).rank ≤ 2 := by
    rw [hfac, ← Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_right (polarBarE nS * P) U).trans (by
      simpa using Matrix.rank_le_card_height U)
  refine ⟨hrank, fun heq ↦ ?_⟩
  rw [heq] at hrank
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).rank = 3 := by simp
  omega

/-- Concrete `n^s = 4, ι = 1, κ = 0` check for Erratum #1: all standing hypotheses of
`polarBarE_mul_polarDBar` hold, `polarBarE 4 * polarDBar 4 1 0 = 1`, yet
`polarBarE 4 * polarDBarBuggy 4 1 0 ≠ 1`. -/
theorem erratum_polarDBar_buggy_example :
    let ι : Fin 4 := ⟨1, by omega⟩
    let κ : Fin 4 := ⟨0, by omega⟩
    ι ≠ κ ∧
      Real.sin (polarAngle 4 κ - polarAngle 4 ι) = 1 ∧
      polarBarE 4 * polarDBar 4 ι κ = 1 ∧
      polarBarE 4 * polarDBarBuggy 4 ι κ ≠ 1 := by
  intro ι κ
  have hικ : ι ≠ κ := by decide
  have hang : polarAngle 4 κ - polarAngle 4 ι = Real.pi / 2 := by
    rw [polarAngle_def, polarAngle_def]; dsimp [ι, κ]; ring
  have hsin : Real.sin (polarAngle 4 κ - polarAngle 4 ι) = 1 := by
    rw [hang, Real.sin_pi_div_two]
  exact ⟨hικ, hsin, polarBarE_mul_polarDBar (by omega) hικ (by rw [hsin]; norm_num),
    (erratum_polarDBar_buggy ι κ).2⟩

/-! ### 3. Optimal Index Choice `rmk:choice-D` and Erratum #2 -/

/-- Optimal index choice `ι = κ + ⌊n^s / 4 + 1/2⌋` mod `n^s` (`rmk:choice-D`,
`conics_3d.tex:431-435`), where `⌊n^s / 4 + 1/2⌋ = (n^s + 2) / 4`. -/
def optimalPolarIndex (nS : ℕ) (κ : Fin nS) : Fin nS :=
  ⟨(κ.1 + (nS + 2) / 4) % nS, Nat.mod_lt _ (Fin.pos κ)⟩

theorem optimalPolarIndex_def (nS : ℕ) (κ : Fin nS) :
    optimalPolarIndex nS κ = ⟨(κ.1 + (nS + 2) / 4) % nS, Nat.mod_lt _ (Fin.pos κ)⟩ := by rfl

@[simp, grind =]
theorem optimalPolarIndex_val (nS : ℕ) (κ : Fin nS) :
    (optimalPolarIndex nS κ).1 = (κ.1 + (nS + 2) / 4) % nS := by rfl

theorem optimalPolarIndex_ne {nS : ℕ} (hnS : 3 ≤ nS) (κ : Fin nS) :
    optimalPolarIndex nS κ ≠ κ := by
  intro h
  have hv := congrArg Fin.val h
  rw [optimalPolarIndex_val] at hv
  have h1 : 1 ≤ (nS + 2) / 4 := by omega
  have h2 : (nS + 2) / 4 < nS := by omega
  have hlt : κ.1 < nS := κ.2
  by_cases hsum : κ.1 + (nS + 2) / 4 < nS
  · rw [Nat.mod_eq_of_lt hsum] at hv; omega
  · have hmod : (κ.1 + (nS + 2) / 4) % nS = κ.1 + (nS + 2) / 4 - nS := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hv; omega

theorem sin_polarAngle_sub_optimal {nS : ℕ} (hnS : 3 ≤ nS) (κ : Fin nS) :
    Real.sin (polarAngle nS κ - polarAngle nS (optimalPolarIndex nS κ)) =
      Real.sin (2 * Real.pi * (((nS + 2) / 4 : ℕ) : ℝ) / (nS : ℝ)) := by
  have hne : (nS : ℝ) ≠ 0 := by positivity
  have h1 : 1 ≤ (nS + 2) / 4 := by omega
  have h2 : (nS + 2) / 4 < nS := by omega
  have hlt : κ.1 < nS := κ.2
  rw [polarAngle_def, polarAngle_def, optimalPolarIndex_val]
  by_cases hsum : κ.1 + (nS + 2) / 4 < nS
  · rw [Nat.mod_eq_of_lt hsum, Nat.cast_add]
    congr 1; field_simp [hne]; ring
  · have hmod : (κ.1 + (nS + 2) / 4) % nS = κ.1 + (nS + 2) / 4 - nS := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hcast : ((κ.1 + (nS + 2) / 4 - nS : ℕ) : ℝ) =
        (κ.1 : ℝ) + (((nS + 2) / 4 : ℕ) : ℝ) - (nS : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    rw [hmod, hcast]
    have hshift :
        2 * Real.pi + (1 - 2 * ((κ.1 : ℝ) + 1)) * Real.pi / (nS : ℝ) -
          (2 * Real.pi +
            (1 - 2 * ((κ.1 : ℝ) + (((nS + 2) / 4 : ℕ) : ℝ) - (nS : ℝ) + 1)) * Real.pi /
              (nS : ℝ)) =
          2 * Real.pi * (((nS + 2) / 4 : ℕ) : ℝ) / (nS : ℝ) - 2 * Real.pi := by
      field_simp [hne]; ring
    rw [hshift, Real.sin_sub_two_pi]

theorem sqrt_three_div_two_le_sin_optimal {nS : ℕ} (hnS : 3 ≤ nS) (κ : Fin nS) :
    Real.sqrt 3 / 2 ≤ Real.sin (polarAngle nS κ - polarAngle nS (optimalPolarIndex nS κ)) := by
  rw [sin_polarAngle_sub_optimal hnS κ]
  let k : ℕ := (nS + 2) / 4
  have hk_lo : nS ≤ 6 * k := by dsimp [k]; omega
  have hk_hi : 3 * k ≤ nS := by dsimp [k]; omega
  have hnS_pos : (0 : ℝ) < nS := by exact_mod_cast (by omega : 0 < nS)
  have hk_loR : (nS : ℝ) ≤ 6 * (k : ℝ) := by exact_mod_cast hk_lo
  have hk_hiR : 3 * (k : ℝ) ≤ (nS : ℝ) := by exact_mod_cast hk_hi
  let α : ℝ := 2 * Real.pi * (k : ℝ) / (nS : ℝ)
  have hpi := Real.pi_pos
  have hα_lo : Real.pi / 3 ≤ α := by
    dsimp [α]; rw [div_le_div_iff₀ (by norm_num) hnS_pos]; nlinarith
  have hα_hi : α ≤ 2 * Real.pi / 3 := by
    dsimp [α]; rw [div_le_div_iff₀ hnS_pos (by norm_num)]; nlinarith
  rw [← Real.sin_pi_div_three]
  by_cases hle : α ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle hα_lo
  · rw [← Real.sin_pi_sub α]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

theorem sin_optimal_gt_point86 {nS : ℕ} (hnS : 3 ≤ nS) (κ : Fin nS) :
    (0.86 : ℝ) < Real.sin (polarAngle nS κ - polarAngle nS (optimalPolarIndex nS κ)) := by
  refine lt_of_lt_of_le ?_ (sqrt_three_div_two_le_sin_optimal hnS κ)
  have hsq : (1.72 : ℝ) ^ 2 < 3 := by norm_num
  have hlt : (1.72 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.72)]
    exact Real.sqrt_lt_sqrt (by norm_num) hsq
  linarith

theorem polarMBar_optimal_det {nS : ℕ} (hnS : 3 ≤ nS) (κ : Fin nS) :
    (polarMBar nS (optimalPolarIndex nS κ) κ).det =
      (Real.sqrt 3 / 18) * Real.sin (polarAngle nS κ - polarAngle nS (optimalPolarIndex nS κ)) ∧
      (1 / 12 : ℝ) ≤ (polarMBar nS (optimalPolarIndex nS κ) κ).det ∧
      (0 : ℝ) < (polarMBar nS (optimalPolarIndex nS κ) κ).det := by
  have hdet : (polarMBar nS (optimalPolarIndex nS κ) κ).det =
      (Real.sqrt 3 / 18) * Real.sin (polarAngle nS κ - polarAngle nS (optimalPolarIndex nS κ)) :=
    polarMBarOfAngles_det _ _
  have hsin := sqrt_three_div_two_le_sin_optimal hnS κ
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos3 : 0 ≤ Real.sqrt 3 / 18 := by positivity
  have h12 : (1 / 12 : ℝ) ≤ (polarMBar nS (optimalPolarIndex nS κ) κ).det := by
    calc
      (1 / 12 : ℝ) = (Real.sqrt 3 / 18) * (Real.sqrt 3 / 2) := by nlinarith [hsq3]
      _ ≤ (Real.sqrt 3 / 18) *
          Real.sin (polarAngle nS κ - polarAngle nS (optimalPolarIndex nS κ)) :=
        mul_le_mul_of_nonneg_left hsin hpos3
      _ = (polarMBar nS (optimalPolarIndex nS κ) κ).det := hdet.symm
  exact ⟨hdet, h12, lt_of_lt_of_le (by norm_num) h12⟩

/-- Erratum #2 (`conics_3d.tex:435`): at `n^s = 4, κ = 0`, `optimalPolarIndex 4 0 = 1`,
`sin (θ_0 - θ_1) = 1 ≥ 0.86`, yet `det(\bar{M}) = √3 / 18 < 1 / 10 < 0.86`, refuting
`\det(\bar{M}) = \sin(\theta_\kappa - \theta_\iota) \ge 0.86`. -/
theorem erratum_polarMBar_det_example :
    let κ : Fin 4 := ⟨0, by omega⟩
    let ι := optimalPolarIndex 4 κ
    ι = ⟨1, by omega⟩ ∧
      Real.sin (polarAngle 4 κ - polarAngle 4 ι) = 1 ∧
      (0.86 : ℝ) ≤ Real.sin (polarAngle 4 κ - polarAngle 4 ι) ∧
      (polarMBar 4 ι κ).det = Real.sqrt 3 / 18 ∧
      (polarMBar 4 ι κ).det < 1 / 10 ∧
      (polarMBar 4 ι κ).det < (0.86 : ℝ) := by
  intro κ ι
  have hι : ι = ⟨1, by omega⟩ := by ext; simp [ι, κ, optimalPolarIndex_val]
  have hang : polarAngle 4 κ - polarAngle 4 ι = Real.pi / 2 := by
    rw [hι, polarAngle_def, polarAngle_def]; dsimp [κ]; ring
  have hsin : Real.sin (polarAngle 4 κ - polarAngle 4 ι) = 1 := by
    rw [hang, Real.sin_pi_div_two]
  have hdet : (polarMBar 4 ι κ).det = Real.sqrt 3 / 18 := by
    rw [polarMBar_def, polarMBarOfAngles_det, hsin, mul_one]
  have hsq3 : Real.sqrt 3 < 1.8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt10 : (polarMBar 4 ι κ).det < 1 / 10 := by rw [hdet]; linarith
  exact ⟨hι, hsin, by linarith, hdet, hlt10, lt_trans hlt10 (by norm_num)⟩

/-! ### 4. Global Right Inverses, Kronecker Products, and Polar Spline Refinement -/

private lemma sum_fin_range_eq {a b m : ℕ} (h : a + b ≤ m) (f : Fin m → ℝ)
    (hf : ∀ c : Fin m, c.1 < a ∨ a + b ≤ c.1 → f c = 0) :
    ∑ c : Fin m, f c = ∑ k : Fin b, f ⟨a + k.1, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun c : Fin m ↦ a ≤ c.1 ∧ c.1 < a + b), add_comm]
  rw [Finset.sum_eq_zero (fun c hc ↦ hf c (by
    have hmem := (Finset.mem_filter.mp hc).2; omega)), zero_add]
  symm
  refine Finset.sum_nbij (fun k : Fin b ↦ (⟨a + k.1, by omega⟩ : Fin m))
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
    (fun c hc ↦ by
      have hc' := (Finset.mem_filter.mp hc).2
      exact ⟨⟨c.1 - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun _ _ ↦ rfl)

/-- Single-pole global block-diagonal right inverse `D` (`conics_3d.tex:415`). -/
noncomputable def polarSingleD (nS nT : ℕ) (ι κ : Fin nS) :
    Matrix (Fin (nS * nT)) (Fin (polarSingleDim nS nT)) ℝ :=
  Matrix.of fun c r ↦
    if h : c.1 < 2 * nS ∧ r.1 < 3 then polarDBar nS ι κ ⟨c.1, h.1⟩ ⟨r.1, h.2⟩
    else if 2 * nS ≤ c.1 ∧ 3 ≤ r.1 ∧ c.1 - 2 * nS = r.1 - 3 then 1
    else 0

theorem polarSingleD_def (nS nT : ℕ) (ι κ : Fin nS) :
    polarSingleD nS nT ι κ = Matrix.of fun c r ↦
      if h : c.1 < 2 * nS ∧ r.1 < 3 then polarDBar nS ι κ ⟨c.1, h.1⟩ ⟨r.1, h.2⟩
      else if 2 * nS ≤ c.1 ∧ 3 ≤ r.1 ∧ c.1 - 2 * nS = r.1 - 3 then 1
      else 0 := by rfl

theorem polarSingleD_topLeft {nS nT : ℕ} (ι κ : Fin nS) (c : Fin (nS * nT))
    (r : Fin (polarSingleDim nS nT)) (hc : c.1 < 2 * nS) (hr : r.1 < 3) :
    polarSingleD nS nT ι κ c r = polarDBar nS ι κ ⟨c.1, hc⟩ ⟨r.1, hr⟩ := by
  rw [polarSingleD_def, Matrix.of_apply, dite_eq_left ⟨hc, hr⟩]

theorem polarSingleD_botRight {nS nT : ℕ} (ι κ : Fin nS) (c : Fin (nS * nT))
    (r : Fin (polarSingleDim nS nT)) (hc : 2 * nS ≤ c.1) (hr : 3 ≤ r.1) :
    polarSingleD nS nT ι κ c r = if c.1 - 2 * nS = r.1 - 3 then 1 else 0 := by
  rw [polarSingleD_def, Matrix.of_apply, dite_eq_right (by omega)]
  by_cases heq : c.1 - 2 * nS = r.1 - 3
  · rw [ite_eq_left ⟨hc, hr, heq⟩, ite_eq_left heq]
  · rw [ite_eq_right (fun h ↦ heq h.2.2), ite_eq_right heq]

theorem polarSingleD_offDiag {nS nT : ℕ} (ι κ : Fin nS) (c : Fin (nS * nT))
    (r : Fin (polarSingleDim nS nT))
    (h : (c.1 < 2 * nS ∧ 3 ≤ r.1) ∨ (2 * nS ≤ c.1 ∧ r.1 < 3)) :
    polarSingleD nS nT ι κ c r = 0 := by
  rw [polarSingleD_def, Matrix.of_apply, dite_eq_right (by omega), ite_eq_right (by omega)]

theorem polarSingleE_mul_polarSingleD {nS nT : ℕ} (hnS : 0 < nS) (hnT : 2 ≤ nT)
    {ι κ : Fin nS} (hικ : ι ≠ κ)
    (hsin : Real.sin (polarAngle nS κ - polarAngle nS ι) ≠ 0) :
    polarSingleE nS nT * polarSingleD nS nT ι κ = 1 := by
  have hdim : nS * (nT - 2) + 2 * nS = nS * nT := by
    calc
      nS * (nT - 2) + 2 * nS = nS * (nT - 2 + 2) := by rw [Nat.mul_add, Nat.mul_comm 2 nS]
      _ = nS * nT := by rw [Nat.sub_add_cancel hnT]
  ext r r'
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hr : r.1 < 3
  · by_cases hr' : r'.1 < 3
    · have hmul := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M ⟨r.1, hr⟩ ⟨r'.1, hr'⟩)
        (polarBarE_mul_polarDBar hnS hικ hsin)
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul
      have hsub := sum_fin_range_eq (a := 0) (b := 2 * nS) (by omega)
        (fun c ↦ polarSingleE nS nT r c * polarSingleD nS nT ι κ c r')
        fun c hc ↦ by
          rw [polarSingleE_offDiag r c (Or.inl ⟨hr, by omega⟩), zero_mul]
      simp only [Nat.zero_add] at hsub
      rw [hsub]
      have hsum : (∑ k : Fin (2 * nS),
            polarSingleE nS nT r ⟨k.1, by omega⟩ * polarSingleD nS nT ι κ ⟨k.1, by omega⟩ r') =
          ∑ k : Fin (2 * nS), polarBarE nS ⟨r.1, hr⟩ k * polarDBar nS ι κ k ⟨r'.1, hr'⟩ :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [polarSingleE_topLeft r _ hr k.2, polarSingleD_topLeft ι κ _ r' k.2 hr']
      rw [hsum, hmul]
      by_cases heq : r = r'
      · subst heq; simp
      · have hne : (⟨r.1, hr⟩ : Fin 3) ≠ ⟨r'.1, hr'⟩ := fun h ↦ heq (Fin.ext (by simpa using h))
        rw [ite_eq_right hne, ite_eq_right heq]
    · rw [ite_eq_right (fun h : r = r' ↦ hr' (h ▸ hr))]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : c.1 < 2 * nS
      · rw [polarSingleD_offDiag ι κ c r' (Or.inl ⟨hc, by omega⟩), mul_zero]
      · rw [polarSingleE_offDiag r c (Or.inl ⟨hr, by omega⟩), zero_mul]
  · by_cases hr' : r'.1 < 3
    · rw [ite_eq_right (fun h : r = r' ↦ hr (h.symm ▸ hr'))]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : c.1 < 2 * nS
      · rw [polarSingleE_offDiag r c (Or.inr ⟨by omega, hc⟩), zero_mul]
      · rw [polarSingleD_offDiag ι κ c r' (Or.inr ⟨by omega, hr'⟩), mul_zero]
    · have hrl : r.1 < nS * (nT - 2) + 3 := by rw [← polarSingleDim_def]; exact r.2
      let c0 : Fin (nS * nT) := ⟨r.1 - 3 + 2 * nS, by omega⟩
      rw [Finset.sum_eq_single c0]
      · rw [polarSingleE_botRight r c0 (by omega) (by dsimp [c0]; omega),
          ite_eq_left (by dsimp [c0]; omega), one_mul,
          polarSingleD_botRight ι κ c0 r' (by dsimp [c0]; omega) (by omega)]
        by_cases heq : r = r'
        · subst heq; rw [ite_eq_left (by dsimp [c0]; omega), ite_eq_left rfl]
        · rw [ite_eq_right (fun h ↦ heq (Fin.ext (by dsimp [c0] at h; omega))), ite_eq_right heq]
      · intro c _ hne
        by_cases hc : c.1 < 2 * nS
        · rw [polarSingleE_offDiag r c (Or.inr ⟨by omega, hc⟩), zero_mul]
        · rw [polarSingleE_botRight r c (by omega) (by omega),
            ite_eq_right (fun h ↦ hne (Fin.ext (by dsimp [c0]; omega))), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Double-pole global block-diagonal right inverse `D` (`eq:polarC1Extraction-inv`). -/
noncomputable def polarDoubleD (nS nT : ℕ) (ι κ : Fin nS) :
    Matrix (Fin (nS * nT)) (Fin (polarDoubleDim nS nT)) ℝ :=
  Matrix.of fun c r ↦
    if h₁ : c.1 < 2 * nS ∧ r.1 < 3 then polarDBar nS ι κ ⟨c.1, h₁.1⟩ ⟨r.1, h₁.2⟩
    else if (2 * nS ≤ c.1 ∧ c.1 < nS * (nT - 2)) ∧
        (3 ≤ r.1 ∧ r.1 < 3 + nS * (nT - 4)) ∧ c.1 - 2 * nS = r.1 - 3 then 1
    else if h₃ : nS * (nT - 2) ≤ c.1 ∧ 3 + nS * (nT - 4) ≤ r.1 then
      (exchangeMat (2 * nS) * polarDBar nS ι κ * exchangeMat 3)
        ⟨c.1 - nS * (nT - 2), polarDoubleE_col_sub_lt c h₃.1⟩
        ⟨r.1 - (3 + nS * (nT - 4)), polarDoubleE_row_sub_lt r h₃.2⟩
    else 0

theorem polarDoubleD_def (nS nT : ℕ) (ι κ : Fin nS) :
    polarDoubleD nS nT ι κ = Matrix.of fun c r ↦
      if h₁ : c.1 < 2 * nS ∧ r.1 < 3 then polarDBar nS ι κ ⟨c.1, h₁.1⟩ ⟨r.1, h₁.2⟩
      else if (2 * nS ≤ c.1 ∧ c.1 < nS * (nT - 2)) ∧
          (3 ≤ r.1 ∧ r.1 < 3 + nS * (nT - 4)) ∧ c.1 - 2 * nS = r.1 - 3 then 1
      else if h₃ : nS * (nT - 2) ≤ c.1 ∧ 3 + nS * (nT - 4) ≤ r.1 then
        (exchangeMat (2 * nS) * polarDBar nS ι κ * exchangeMat 3)
          ⟨c.1 - nS * (nT - 2), polarDoubleE_col_sub_lt c h₃.1⟩
          ⟨r.1 - (3 + nS * (nT - 4)), polarDoubleE_row_sub_lt r h₃.2⟩
      else 0 := by rfl

theorem polarDoubleD_botBlock {nS nT : ℕ} (ι κ : Fin nS) (c : Fin (nS * nT))
    (r : Fin (polarDoubleDim nS nT)) (hc : c.1 < 2 * nS) (hr : r.1 < 3) :
    polarDoubleD nS nT ι κ c r = polarDBar nS ι κ ⟨c.1, hc⟩ ⟨r.1, hr⟩ := by
  rw [polarDoubleD_def, Matrix.of_apply, dite_eq_left ⟨hc, hr⟩]

theorem polarDoubleD_midBlock {nS nT : ℕ} (ι κ : Fin nS) (c : Fin (nS * nT))
    (r : Fin (polarDoubleDim nS nT))
    (hc : 2 * nS ≤ c.1 ∧ c.1 < nS * (nT - 2))
    (hr : 3 ≤ r.1 ∧ r.1 < 3 + nS * (nT - 4)) :
    polarDoubleD nS nT ι κ c r = if c.1 - 2 * nS = r.1 - 3 then 1 else 0 := by
  rw [polarDoubleD_def, Matrix.of_apply, dite_eq_right (by omega)]
  by_cases heq : c.1 - 2 * nS = r.1 - 3
  · rw [ite_eq_left ⟨hc, hr, heq⟩, ite_eq_left heq]
  · rw [ite_eq_right (fun h ↦ heq h.2.2), dite_eq_right (by omega), ite_eq_right heq]

theorem polarDoubleD_topBlock {nS nT : ℕ} (hnT : 4 ≤ nT) (ι κ : Fin nS) (c : Fin (nS * nT))
    (r : Fin (polarDoubleDim nS nT)) (hc : nS * (nT - 2) ≤ c.1)
    (hr : 3 + nS * (nT - 4) ≤ r.1) :
    polarDoubleD nS nT ι κ c r =
      (exchangeMat (2 * nS) * polarDBar nS ι κ * exchangeMat 3)
        ⟨c.1 - nS * (nT - 2), polarDoubleE_col_sub_lt c hc⟩
        ⟨r.1 - (3 + nS * (nT - 4)), polarDoubleE_row_sub_lt r hr⟩ := by
  have hlt : 2 * nS ≤ nS * (nT - 2) := by
    rw [Nat.mul_comm 2 nS]; exact Nat.mul_le_mul_left nS (by omega)
  rw [polarDoubleD_def, Matrix.of_apply, dite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left ⟨hc, hr⟩]

theorem polarDoubleD_eq_zero_of_outside {nS nT : ℕ} (ι κ : Fin nS) (c : Fin (nS * nT))
    (r : Fin (polarDoubleDim nS nT))
    (h1 : ¬ (c.1 < 2 * nS ∧ r.1 < 3))
    (h2 : ¬ ((2 * nS ≤ c.1 ∧ c.1 < nS * (nT - 2)) ∧ (3 ≤ r.1 ∧ r.1 < 3 + nS * (nT - 4))))
    (h3 : ¬ (nS * (nT - 2) ≤ c.1 ∧ 3 + nS * (nT - 4) ≤ r.1)) :
    polarDoubleD nS nT ι κ c r = 0 := by
  rw [polarDoubleD_def, Matrix.of_apply, dite_eq_right h1, ite_eq_right (fun h ↦ h2 ⟨h.1, h.2.1⟩),
    dite_eq_right h3]

theorem polarDoubleE_mul_polarDoubleD {nS nT : ℕ} (hnS : 0 < nS) (hnT : 4 ≤ nT)
    {ι κ : Fin nS} (hικ : ι ≠ κ)
    (hsin : Real.sin (polarAngle nS κ - polarAngle nS ι) ≠ 0) :
    polarDoubleE nS nT * polarDoubleD nS nT ι κ = 1 := by
  have hmid : 2 * nS + nS * (nT - 4) = nS * (nT - 2) := by
    calc
      2 * nS + nS * (nT - 4) = nS * (2 + (nT - 4)) := by rw [Nat.mul_add, Nat.mul_comm 2 nS]
      _ = nS * (nT - 2) := by rw [show 2 + (nT - 4) = nT - 2 by omega]
  have htot : nS * (nT - 2) + 2 * nS = nS * nT := by
    calc
      nS * (nT - 2) + 2 * nS = nS * (nT - 2 + 2) := by rw [Nat.mul_add, Nat.mul_comm 2 nS]
      _ = nS * nT := by rw [Nat.sub_add_cancel (by omega)]
  have htop : polarTopBarE nS * (exchangeMat (2 * nS) * polarDBar nS ι κ * exchangeMat 3) = 1 := by
    rw [polarTopBarE_def]
    exact exchangeMat_mul_conjugate (polarBarE_mul_polarDBar hnS hικ hsin)
  ext r r'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrl : r.1 < nS * (nT - 4) + 6 := by rw [← polarDoubleDim_def]; exact r.2
  have hrl' : r'.1 < nS * (nT - 4) + 6 := by rw [← polarDoubleDim_def]; exact r'.2
  by_cases hr1 : r.1 < 3
  · by_cases hr'1 : r'.1 < 3
    · have hmul := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M ⟨r.1, hr1⟩ ⟨r'.1, hr'1⟩)
        (polarBarE_mul_polarDBar hnS hικ hsin)
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul
      have hsub := sum_fin_range_eq (a := 0) (b := 2 * nS) (by omega)
        (fun c ↦ polarDoubleE nS nT r c * polarDoubleD nS nT ι κ c r')
        fun c hc ↦ by
          rw [polarDoubleE_eq_zero_of_outside r c (by omega) (by omega) (by omega), zero_mul]
      simp only [Nat.zero_add] at hsub
      rw [hsub]
      have hsum : (∑ k : Fin (2 * nS),
            polarDoubleE nS nT r ⟨k.1, by omega⟩ * polarDoubleD nS nT ι κ ⟨k.1, by omega⟩ r') =
          ∑ k : Fin (2 * nS), polarBarE nS ⟨r.1, hr1⟩ k * polarDBar nS ι κ k ⟨r'.1, hr'1⟩ :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [polarDoubleE_botBlock r _ hr1 k.2, polarDoubleD_botBlock ι κ _ r' k.2 hr'1]
      rw [hsum, hmul]
      by_cases heq : r = r'
      · subst heq; simp
      · have hne : (⟨r.1, hr1⟩ : Fin 3) ≠ ⟨r'.1, hr'1⟩ := fun h ↦ heq (Fin.ext (by simpa using h))
        rw [ite_eq_right hne, ite_eq_right heq]
    · rw [ite_eq_right (fun h : r = r' ↦ hr'1 (h ▸ hr1))]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc1 : c.1 < 2 * nS
      · rw [polarDoubleD_eq_zero_of_outside ι κ c r' (by omega) (by omega) (by omega), mul_zero]
      · rw [polarDoubleE_eq_zero_of_outside r c (by omega) (by omega) (by omega), zero_mul]
  · by_cases hr2 : r.1 < 3 + nS * (nT - 4)
    · by_cases hr'2 : 3 ≤ r'.1 ∧ r'.1 < 3 + nS * (nT - 4)
      · let c0 : Fin (nS * nT) := ⟨r.1 - 3 + 2 * nS, by omega⟩
        rw [Finset.sum_eq_single c0]
        · rw [polarDoubleE_midBlock r c0 ⟨by omega, hr2⟩ (by dsimp [c0]; omega),
            ite_eq_left (by dsimp [c0]; omega), one_mul,
            polarDoubleD_midBlock ι κ c0 r' (by dsimp [c0]; omega) hr'2]
          by_cases heq : r = r'
          · subst heq; rw [ite_eq_left (by dsimp [c0]; omega), ite_eq_left rfl]
          · rw [ite_eq_right (fun h ↦ heq (Fin.ext (by dsimp [c0] at h; omega))), ite_eq_right heq]
        · intro c _ hne
          by_cases hc2 : 2 * nS ≤ c.1 ∧ c.1 < nS * (nT - 2)
          · rw [polarDoubleE_midBlock r c ⟨by omega, hr2⟩ hc2,
              ite_eq_right (fun h ↦ hne (Fin.ext (by dsimp [c0]; omega))), zero_mul]
          · rw [polarDoubleE_eq_zero_of_outside r c (by omega) (by omega) (by omega), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right (fun h : r = r' ↦ hr'2 (h ▸ ⟨by omega, hr2⟩))]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hc2 : 2 * nS ≤ c.1 ∧ c.1 < nS * (nT - 2)
        · rw [polarDoubleD_eq_zero_of_outside ι κ c r' (by omega) (by omega) (by omega), mul_zero]
        · rw [polarDoubleE_eq_zero_of_outside r c (by omega) (by omega) (by omega), zero_mul]
    · by_cases hr'3 : 3 + nS * (nT - 4) ≤ r'.1
      · have hmul := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
            M ⟨r.1 - (3 + nS * (nT - 4)), by omega⟩ ⟨r'.1 - (3 + nS * (nT - 4)), by omega⟩) htop
        rw [Matrix.mul_apply, Matrix.one_apply] at hmul
        have hsub := sum_fin_range_eq (a := nS * (nT - 2)) (b := 2 * nS) (by omega)
          (fun c ↦ polarDoubleE nS nT r c * polarDoubleD nS nT ι κ c r')
          fun c hc ↦ by
            rw [polarDoubleE_eq_zero_of_outside r c (by omega) (by omega) (by omega), zero_mul]
        rw [hsub]
        have hsum : (∑ k : Fin (2 * nS),
              polarDoubleE nS nT r ⟨nS * (nT - 2) + k.1, by omega⟩ *
                polarDoubleD nS nT ι κ ⟨nS * (nT - 2) + k.1, by omega⟩ r') =
            ∑ k : Fin (2 * nS),
              polarTopBarE nS ⟨r.1 - (3 + nS * (nT - 4)), by omega⟩ k *
                (exchangeMat (2 * nS) * polarDBar nS ι κ * exchangeMat 3) k
                  ⟨r'.1 - (3 + nS * (nT - 4)), by omega⟩ :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hk_eq : (⟨nS * (nT - 2) + k.1 - nS * (nT - 2),
                polarDoubleE_col_sub_lt ⟨nS * (nT - 2) + k.1, by omega⟩
                  (by dsimp; omega)⟩ : Fin (2 * nS)) = k := Fin.ext (by simp)
            rw [polarDoubleE_topBlock hnT r _ (by omega) (by dsimp; omega),
              polarDoubleD_topBlock hnT ι κ _ r' (by dsimp; omega) hr'3, hk_eq]
        rw [hsum, hmul]
        by_cases heq : r = r'
        · subst heq; simp
        · have hne : (⟨r.1 - (3 + nS * (nT - 4)), by omega⟩ : Fin 3) ≠
              ⟨r'.1 - (3 + nS * (nT - 4)), by omega⟩ :=
            fun h ↦ heq (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          rw [ite_eq_right hne, ite_eq_right heq]
      · rw [ite_eq_right (fun h : r = r' ↦ hr'3 (h ▸ (by omega : 3 + nS * (nT - 4) ≤ r.1)))]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hc3 : nS * (nT - 2) ≤ c.1
        · rw [polarDoubleD_eq_zero_of_outside ι κ c r' (by omega) (by omega) (by omega), mul_zero]
        · rw [polarDoubleE_eq_zero_of_outside r c (by omega) (by omega) (by omega), zero_mul]

/-- Kronecker product `S₁ ⊗ S₂` indexed via `tpPairToFin` (`conics_3d.tex:419`). -/
def tpKroneckerMat {m₁ n₁ m₂ n₂ : ℕ} (S₁ : Matrix (Fin m₁) (Fin n₁) ℝ)
    (S₂ : Matrix (Fin m₂) (Fin n₂) ℝ) : Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) ℝ :=
  Matrix.of fun k l ↦
    let p := (tpPairToFin m₁ m₂).symm k
    let q := (tpPairToFin n₁ n₂).symm l
    S₁ p.1 q.1 * S₂ p.2 q.2

theorem tpKroneckerMat_def {m₁ n₁ m₂ n₂ : ℕ} (S₁ : Matrix (Fin m₁) (Fin n₁) ℝ)
    (S₂ : Matrix (Fin m₂) (Fin n₂) ℝ) :
    tpKroneckerMat S₁ S₂ = Matrix.of fun k l ↦
      let p := (tpPairToFin m₁ m₂).symm k
      let q := (tpPairToFin n₁ n₂).symm l
      S₁ p.1 q.1 * S₂ p.2 q.2 := by rfl

theorem tpKroneckerMat_apply {m₁ n₁ m₂ n₂ : ℕ} (S₁ : Matrix (Fin m₁) (Fin n₁) ℝ)
    (S₂ : Matrix (Fin m₂) (Fin n₂) ℝ) (k : Fin (m₁ * m₂)) (l : Fin (n₁ * n₂)) :
    tpKroneckerMat S₁ S₂ k l =
      S₁ ((tpPairToFin m₁ m₂).symm k).1 ((tpPairToFin n₁ n₂).symm l).1 *
        S₂ ((tpPairToFin m₁ m₂).symm k).2 ((tpPairToFin n₁ n₂).symm l).2 := by rfl

@[simp]
theorem tpKroneckerMat_pair {m₁ n₁ m₂ n₂ : ℕ} (S₁ : Matrix (Fin m₁) (Fin n₁) ℝ)
    (S₂ : Matrix (Fin m₂) (Fin n₂) ℝ) (p : Fin m₁ × Fin m₂) (q : Fin n₁ × Fin n₂) :
    tpKroneckerMat S₁ S₂ (tpPairToFin m₁ m₂ p) (tpPairToFin n₁ n₂ q) =
      S₁ p.1 q.1 * S₂ p.2 q.2 := by
  simp [tpKroneckerMat_apply]

theorem tpBasis_eq_sum_tpKroneckerMat {ms mt ms' mt' : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (segS' : Fin ms' → NurbsSegment) (segT' : Fin mt' → NurbsSegment) (hms' : 0 < ms')
    (R_s : Matrix (Fin (etaTotal segS)) (Fin (etaTotal segS')) ℝ)
    (R_t : Matrix (Fin (mdbDim segT)) (Fin (mdbDim segT')) ℝ)
    {st : ℝ × ℝ}
    (hS : ∀ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i st.1 =
      ∑ i' : Fin (etaTotal segS'), R_s i i' * mdbPeriodicBasis segS' 0 hms' i' st.1)
    (hT : ∀ j : Fin (mdbDim segT), mdbSplineBasis segT 0 j st.2 =
      ∑ j' : Fin (mdbDim segT'), R_t j j' * mdbSplineBasis segT' 0 j' st.2)
    (p : Fin (etaTotal segS) × Fin (mdbDim segT)) :
    tpBasis segS segT hms p st =
      ∑ q : Fin (etaTotal segS') × Fin (mdbDim segT'),
        tpKroneckerMat R_s R_t (tpPairToFin (etaTotal segS) (mdbDim segT) p)
            (tpPairToFin (etaTotal segS') (mdbDim segT') q) *
          tpBasis segS' segT' hms' q st := by
  simp_rw [tpKroneckerMat_pair, tpBasis_apply, hS p.1, hT p.2, Finset.sum_mul, Finset.mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  ring

private lemma tpBasisExpansion_refinedCtrlPts_eq {d d' nS nT nS' nT' : ℕ}
    {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {E : Matrix (Fin d) (Fin (nS * nT)) ℝ} {Etilde : Matrix (Fin d') (Fin (nS' * nT')) ℝ}
    {S : Matrix (Fin (nS * nT)) (Fin (nS' * nT')) ℝ} {R : Matrix (Fin d) (Fin d') ℝ}
    (hR : R * Etilde = E * S)
    {b : Fin nS × Fin nT → ℝ × ℝ → ℝ} {bFine : Fin nS' × Fin nT' → ℝ × ℝ → ℝ}
    (f : Fin d → V) {st : ℝ × ℝ}
    (hb : ∀ p : Fin nS × Fin nT, b p st =
      ∑ q : Fin nS' × Fin nT', S (tpPairToFin nS nT p) (tpPairToFin nS' nT' q) * bFine q st) :
    ∑ k : Fin d', tpBasisExpansion Etilde bFine k st • refinedCtrlPts R f k =
      ∑ l : Fin d, tpBasisExpansion E b l st • f l := by
  let bC : Fin (nS * nT) → ℝ → ℝ := fun K _ ↦ b ((tpPairToFin nS nT).symm K) st
  let bF : Fin (nS' * nT') → ℝ → ℝ := fun L _ ↦ bFine ((tpPairToFin nS' nT').symm L) st
  have hcb : ∀ K : Fin (nS * nT), bC K 0 = ∑ L : Fin (nS' * nT'), S K L * bF L 0 := by
    intro K
    rw [← (tpPairToFin nS' nT').sum_comp]
    simpa [bC, bF] using hb ((tpPairToFin nS nT).symm K)
  have h1 := basisExpansion_refinedCtrlPts_eq hR f hcb
  have hL : ∀ k : Fin d', basisExpansion Etilde bF k 0 = tpBasisExpansion Etilde bFine k st := by
    intro k
    rw [basisExpansion_apply, tpBasisExpansion_apply, ← (tpPairToFin nS' nT').sum_comp]
    simp [bF]
  have hR' : ∀ l : Fin d, basisExpansion E bC l 0 = tpBasisExpansion E b l st := by
    intro l
    rw [basisExpansion_apply, tpBasisExpansion_apply, ← (tpPairToFin nS nT).sum_comp]
    simp [bC]
  simpa only [hL, hR'] using h1

/-- Single-pole polar spline refinement (`eq:ref-system-polar`, `rmk:choice-D`): existence and
uniqueness of `R` solving `R * Etilde = E * S`, equality with `refinementMat E S Dtilde` and
`refinementMat E S (moorePenroseRightInv Etilde)`, right-inverse independence, and surface
preservation. -/
theorem polarSingle_refinement {ms mt ms' mt' : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (segS' : Fin ms' → NurbsSegment) (segT' : Fin mt' → NurbsSegment)
    (hms' : 0 < ms') (hmt' : 0 < mt') (hsegT' : ∀ j, (segT' j).IsC1)
    (hnS' : 3 ≤ etaTotal segS')
    (S : Matrix (Fin (etaTotal segS * mdbDim segT)) (Fin (etaTotal segS' * mdbDim segT')) ℝ)
    (hb : ∀ p : Fin (etaTotal segS) × Fin (mdbDim segT), ∀ st ∈ tpDomain segS segT,
      tpBasis segS segT hms p st =
        ∑ q : Fin (etaTotal segS') × Fin (mdbDim segT'),
          S (tpPairToFin (etaTotal segS) (mdbDim segT) p)
              (tpPairToFin (etaTotal segS') (mdbDim segT') q) *
            tpBasis segS' segT' hms' q st)
    (hex : ∃ R' : Matrix (Fin (polarSingleDim (etaTotal segS) (mdbDim segT)))
        (Fin (polarSingleDim (etaTotal segS') (mdbDim segT'))) ℝ,
      R' * polarSingleE (etaTotal segS') (mdbDim segT') =
        polarSingleE (etaTotal segS) (mdbDim segT) * S)
    (f : Fin (polarSingleDim (etaTotal segS) (mdbDim segT)) → V) :
    let E := polarSingleE (etaTotal segS) (mdbDim segT)
    let Etilde := polarSingleE (etaTotal segS') (mdbDim segT')
    let κ : Fin (etaTotal segS') := ⟨0, by omega⟩
    let Dtilde := polarSingleD (etaTotal segS') (mdbDim segT')
      (optimalPolarIndex (etaTotal segS') κ) κ
    (∃! R : Matrix (Fin (polarSingleDim (etaTotal segS) (mdbDim segT)))
        (Fin (polarSingleDim (etaTotal segS') (mdbDim segT'))) ℝ, R * Etilde = E * S) ∧
    (∀ D₁ D₂ : Matrix (Fin (etaTotal segS' * mdbDim segT'))
        (Fin (polarSingleDim (etaTotal segS') (mdbDim segT'))) ℝ,
      Etilde * D₁ = 1 → Etilde * D₂ = 1 →
      refinementMat E S D₁ = refinementMat E S D₂) ∧
    (∀ D' : Matrix (Fin (etaTotal segS' * mdbDim segT'))
        (Fin (polarSingleDim (etaTotal segS') (mdbDim segT'))) ℝ,
      Etilde * D' = 1 →
      let R := refinementMat E S D'
      R * Etilde = E * S ∧
        R = refinementMat E S Dtilde ∧
        R = refinementMat E S (moorePenroseRightInv Etilde) ∧
        ∀ st ∈ tpDomain segS segT,
          ∑ k : Fin (polarSingleDim (etaTotal segS') (mdbDim segT')),
              polarSingleBasis segS' segT' hms' k st • refinedCtrlPts R f k =
            ∑ l : Fin (polarSingleDim (etaTotal segS) (mdbDim segT)),
              polarSingleBasis segS segT hms l st • f l) := by
  intro E Etilde κ Dtilde
  have hmT' : 2 ≤ mdbDim segT' := by
    have := etaTotal_pos segT' hmt' hsegT'; rw [mdbDim_def]; omega
  have hDtilde : Etilde * Dtilde = 1 :=
    polarSingleE_mul_polarSingleD (by omega) hmT' (optimalPolarIndex_ne hnS' κ)
      (ne_of_gt (lt_trans (by norm_num) (sin_optimal_gt_point86 hnS' κ)))
  have hMP : Etilde * moorePenroseRightInv Etilde = 1 :=
    mul_moorePenroseRightInv_of_rank_eq
      ((isDtaMatrix_iff _ _).mp (isDtaMatrix_polarSingleE hnS' hmT')).1
  refine ⟨existsUnique_refinementMat hDtilde hex,
    fun D₁ D₂ h₁ h₂ ↦ refinementMat_indep_rightInv h₁ h₂ hex, fun D' hD' ↦ ?_⟩
  have hR := refinementMat_mul_eq_of_exists hD' hex
  refine ⟨hR, refinementMat_indep_rightInv hD' hDtilde hex,
    refinementMat_indep_rightInv hD' hMP hex, fun st hst ↦ ?_⟩
  simpa only [polarSingleBasis_def] using
    tpBasisExpansion_refinedCtrlPts_eq hR f fun p ↦ hb p st hst

/-- Double-pole polar spline refinement (`eq:ref-system-polar`, `eq:polarC1Extraction-inv`,
`rmk:choice-D`): existence and uniqueness of `R` solving `R * Etilde = E * S`, equality with
`refinementMat E S Dtilde` and `refinementMat E S (moorePenroseRightInv Etilde)`, right-inverse
independence, and surface preservation. -/
theorem polarDouble_refinement {ms mt ms' mt' : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (segS' : Fin ms' → NurbsSegment) (segT' : Fin mt' → NurbsSegment) (hms' : 0 < ms')
    (hnS' : 3 ≤ etaTotal segS') (hnT' : 4 ≤ mdbDim segT')
    (S : Matrix (Fin (etaTotal segS * mdbDim segT)) (Fin (etaTotal segS' * mdbDim segT')) ℝ)
    (hb : ∀ p : Fin (etaTotal segS) × Fin (mdbDim segT), ∀ st ∈ tpDomain segS segT,
      tpBasis segS segT hms p st =
        ∑ q : Fin (etaTotal segS') × Fin (mdbDim segT'),
          S (tpPairToFin (etaTotal segS) (mdbDim segT) p)
              (tpPairToFin (etaTotal segS') (mdbDim segT') q) *
            tpBasis segS' segT' hms' q st)
    (hex : ∃ R' : Matrix (Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)))
        (Fin (polarDoubleDim (etaTotal segS') (mdbDim segT'))) ℝ,
      R' * polarDoubleE (etaTotal segS') (mdbDim segT') =
        polarDoubleE (etaTotal segS) (mdbDim segT) * S)
    (f : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)) → V) :
    let E := polarDoubleE (etaTotal segS) (mdbDim segT)
    let Etilde := polarDoubleE (etaTotal segS') (mdbDim segT')
    let κ : Fin (etaTotal segS') := ⟨0, by omega⟩
    let Dtilde := polarDoubleD (etaTotal segS') (mdbDim segT')
      (optimalPolarIndex (etaTotal segS') κ) κ
    (∃! R : Matrix (Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)))
        (Fin (polarDoubleDim (etaTotal segS') (mdbDim segT'))) ℝ, R * Etilde = E * S) ∧
    (∀ D₁ D₂ : Matrix (Fin (etaTotal segS' * mdbDim segT'))
        (Fin (polarDoubleDim (etaTotal segS') (mdbDim segT'))) ℝ,
      Etilde * D₁ = 1 → Etilde * D₂ = 1 →
      refinementMat E S D₁ = refinementMat E S D₂) ∧
    (∀ D' : Matrix (Fin (etaTotal segS' * mdbDim segT'))
        (Fin (polarDoubleDim (etaTotal segS') (mdbDim segT'))) ℝ,
      Etilde * D' = 1 →
      let R := refinementMat E S D'
      R * Etilde = E * S ∧
        R = refinementMat E S Dtilde ∧
        R = refinementMat E S (moorePenroseRightInv Etilde) ∧
        ∀ st ∈ tpDomain segS segT,
          ∑ k : Fin (polarDoubleDim (etaTotal segS') (mdbDim segT')),
              polarDoubleBasis segS' segT' hms' k st • refinedCtrlPts R f k =
            ∑ l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)),
              polarDoubleBasis segS segT hms l st • f l) := by
  intro E Etilde κ Dtilde
  have hDtilde : Etilde * Dtilde = 1 :=
    polarDoubleE_mul_polarDoubleD (by omega) hnT' (optimalPolarIndex_ne hnS' κ)
      (ne_of_gt (lt_trans (by norm_num) (sin_optimal_gt_point86 hnS' κ)))
  have hMP : Etilde * moorePenroseRightInv Etilde = 1 :=
    mul_moorePenroseRightInv_of_rank_eq
      ((isDtaMatrix_iff _ _).mp (isDtaMatrix_polarDoubleE hnS' hnT')).1
  refine ⟨existsUnique_refinementMat hDtilde hex,
    fun D₁ D₂ h₁ h₂ ↦ refinementMat_indep_rightInv h₁ h₂ hex, fun D' hD' ↦ ?_⟩
  have hR := refinementMat_mul_eq_of_exists hD' hex
  refine ⟨hR, refinementMat_indep_rightInv hD' hDtilde hex,
    refinementMat_indep_rightInv hD' hMP hex, fun st hst ↦ ?_⟩
  simpa only [polarDoubleBasis_def] using
    tpBasisExpansion_refinedCtrlPts_eq hR f fun p ↦ hb p st hst

private lemma mdbSplineBasis_refine_col0_col1 {mt mt' : ℕ} (segT : Fin mt → NurbsSegment)
    (segT' : Fin mt' → NurbsSegment) (hmt : 0 < mt) (hmt' : 0 < mt')
    (hsegT : ∀ j, (segT j).IsC1) (hsegT' : ∀ j, (segT' j).IsC1)
    (hdomT : composedDomain segT 0 = composedDomain segT' 0)
    (R_t : Matrix (Fin (mdbDim segT)) (Fin (mdbDim segT')) ℝ)
    (hb_t : ∀ j : Fin (mdbDim segT), ∀ t ∈ composedDomain segT 0,
      mdbSplineBasis segT 0 j t = ∑ j' : Fin (mdbDim segT'), R_t j j' * mdbSplineBasis segT' 0 j' t)
    (hmT' : 2 ≤ mdbDim segT') :
    let lam := (segT ⟨0, hmt⟩).leftDerivCoeff / (segT' ⟨0, hmt'⟩).leftDerivCoeff
    (∀ j : Fin (mdbDim segT), R_t j ⟨0, by omega⟩ = if j.1 = 0 then 1 else 0) ∧
      (∀ j : Fin (mdbDim segT), R_t j ⟨1, by omega⟩ =
        if j.1 = 0 then 1 - lam else if j.1 = 1 then lam else 0) := by
  intro lam
  have hc'_ne : (segT' ⟨0, hmt'⟩).leftDerivCoeff ≠ 0 :=
    ne_of_gt (hsegT' ⟨0, hmt'⟩).leftDerivCoeff_pos
  have h0_mem : (0 : ℝ) ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff segT 0 0).mpr ⟨le_rfl, (origin_lt_composedEnd segT 0 hmt hsegT).le⟩
  have h0_mem' : (0 : ℝ) ∈ composedDomain segT' 0 := hdomT ▸ h0_mem
  have hu : UniqueDiffWithinAt ℝ (composedDomain segT 0) 0 :=
    uniqueDiffWithinAt_composedDomain_zero segT hmt hsegT
  have hcol0 : ∀ j : Fin (mdbDim segT), R_t j ⟨0, by omega⟩ = if j.1 = 0 then 1 else 0 := by
    intro j
    have hev := hb_t j 0 h0_mem
    rw [(mdbSplineBasis_endpoint_derivWithin segT hmt hsegT j).1,
      Finset.sum_eq_single ⟨0, by omega⟩] at hev
    · have he0 := (mdbSplineBasis_endpoint_derivWithin segT' hmt' hsegT' ⟨0, by omega⟩).1
      rw [he0, ite_eq_left rfl, mul_one] at hev; exact hev.symm
    · intro j' _ hne
      rw [(mdbSplineBasis_endpoint_derivWithin segT' hmt' hsegT' j').1,
        ite_eq_right (fun h ↦ hne (Fin.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hcol0, fun j ↦ ?_⟩
  have hd_rhs_terms : ∀ j' : Fin (mdbDim segT'),
      HasDerivWithinAt (fun t ↦ R_t j j' * mdbSplineBasis segT' 0 j' t)
        (R_t j j' * derivWithin (mdbSplineBasis segT' 0 j') (composedDomain segT' 0) 0)
        (composedDomain segT 0) 0 := fun j' ↦
    ((((thm_univariate_dta_compatibility segT' 0 hmt' hsegT').2.1 j').differentiableOn
      one_ne_zero 0 h0_mem').hasDerivWithinAt.mono hdomT.subset).const_mul (R_t j j')
  have hd_rhs_sum : HasDerivWithinAt
      (fun t ↦ ∑ j' : Fin (mdbDim segT'), R_t j j' * mdbSplineBasis segT' 0 j' t)
      (∑ j' : Fin (mdbDim segT'),
        R_t j j' * derivWithin (mdbSplineBasis segT' 0 j') (composedDomain segT' 0) 0)
      (composedDomain segT 0) 0 := by
    have hsum := HasDerivWithinAt.sum fun j' (_ : j' ∈ Finset.univ) ↦ hd_rhs_terms j'
    have hfun : (∑ j' : Fin (mdbDim segT'), fun t ↦ R_t j j' * mdbSplineBasis segT' 0 j' t) =
        fun t ↦ ∑ j' : Fin (mdbDim segT'), R_t j j' * mdbSplineBasis segT' 0 j' t := by
      ext t; simp [Finset.sum_apply]
    exact hfun ▸ hsum
  have hd_rhs : HasDerivWithinAt (mdbSplineBasis segT 0 j)
      (∑ j' : Fin (mdbDim segT'),
        R_t j j' * derivWithin (mdbSplineBasis segT' 0 j') (composedDomain segT' 0) 0)
      (composedDomain segT 0) 0 :=
    hd_rhs_sum.congr (fun t ht ↦ hb_t j t ht) (hb_t j 0 h0_mem)
  have heq_d := hd_rhs.derivWithin hu
  rw [(mdbSplineBasis_endpoint_derivWithin segT hmt hsegT j).2.2.1] at heq_d
  let j0' : Fin (mdbDim segT') := ⟨0, by omega⟩
  let j1' : Fin (mdbDim segT') := ⟨1, by omega⟩
  have hj10 : j1' ≠ j0' := fun h ↦ by
    have := congrArg Fin.val h; dsimp [j0', j1'] at this; omega
  have hsum_d :
      (∑ j' : Fin (mdbDim segT'), R_t j j' *
          derivWithin (mdbSplineBasis segT' 0 j') (composedDomain segT' 0) 0) =
        (segT' ⟨0, hmt'⟩).leftDerivCoeff * (R_t j ⟨1, by omega⟩ - R_t j ⟨0, by omega⟩) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0'),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj10, Finset.mem_univ j1'⟩)]
    have hrest : ∑ j' ∈ (Finset.univ.erase j0').erase j1',
        R_t j j' * derivWithin (mdbSplineBasis segT' 0 j') (composedDomain segT' 0) 0 = 0 := by
      refine Finset.sum_eq_zero fun j' hj' ↦ ?_
      have hne1 : j' ≠ j1' := (Finset.mem_erase.mp hj').1
      have hne0 : j' ≠ j0' := (Finset.mem_erase.mp (Finset.mem_erase.mp hj').2).1
      rw [(mdbSplineBasis_endpoint_derivWithin segT' hmt' hsegT' j').2.2.1,
        ite_eq_right (fun h ↦ hne1 (Fin.ext h)), ite_eq_right (fun h ↦ hne0 (Fin.ext h)),
        sub_self, mul_zero, mul_zero]
    rw [hrest, add_zero, (mdbSplineBasis_endpoint_derivWithin segT' hmt' hsegT' j0').2.2.1,
      (mdbSplineBasis_endpoint_derivWithin segT' hmt' hsegT' j1').2.2.1]
    simp only [j0', j1', Nat.zero_ne_one, ↓reduceIte, Nat.one_ne_zero, zero_sub, sub_zero,
      mul_neg, mul_one]
    ring
  rw [hsum_d, hcol0 j] at heq_d
  by_cases hj0 : j.1 = 0
  · rw [ite_eq_left hj0] at ⊢
    rw [ite_eq_left hj0, ite_eq_right (by omega : j.1 ≠ 1)] at heq_d
    dsimp [lam]; field_simp [hc'_ne]; linarith
  · by_cases hj1 : j.1 = 1
    · rw [ite_eq_right hj0, ite_eq_left hj1] at heq_d ⊢
      dsimp [lam]; field_simp [hc'_ne]; linarith
    · rw [ite_eq_right hj0, ite_eq_right hj1] at heq_d ⊢
      simp only [sub_zero, mul_zero] at heq_d
      exact (mul_eq_zero.mp heq_d.symm).resolve_left hc'_ne

private noncomputable def polarSingleRefineMat (nS nT nT' : ℕ) (lam : ℝ)
    (R_t : Matrix (Fin nT) (Fin nT') ℝ) (hmT : 2 ≤ nT) (hmT' : 2 ≤ nT') :
    Matrix (Fin (polarSingleDim nS nT)) (Fin (polarSingleDim nS nT')) ℝ :=
  Matrix.of fun r k ↦
    if hr : r.1 < 3 then
      if hk : k.1 < 3 then
        if r.1 = k.1 then lam + (1 - lam) / 3 else (1 - lam) / 3
      else
        let q := (tpPairToFin nS (nT' - 2)).symm ⟨k.1 - 3, by
          have hk_lt : k.1 < nS * (nT' - 2) + 3 := by rw [← polarSingleDim_def]; exact k.2
          omega⟩
        let j' : Fin nT' := ⟨q.2.1 + 2, by omega⟩
        polarBarE nS ⟨r.1, hr⟩ ⟨q.1.1, by omega⟩ * R_t ⟨0, by omega⟩ j' +
          polarBarE nS ⟨r.1, hr⟩ ⟨nS + q.1.1, by omega⟩ * R_t ⟨1, by omega⟩ j'
    else
      if hk : k.1 < 3 then 0
      else
        let p := (tpPairToFin nS (nT - 2)).symm ⟨r.1 - 3, by
          have hr_lt : r.1 < nS * (nT - 2) + 3 := by rw [← polarSingleDim_def]; exact r.2
          omega⟩
        let q := (tpPairToFin nS (nT' - 2)).symm ⟨k.1 - 3, by
          have hk_lt : k.1 < nS * (nT' - 2) + 3 := by rw [← polarSingleDim_def]; exact k.2
          omega⟩
        if p.1 = q.1 then R_t ⟨p.2.1 + 2, by omega⟩ ⟨q.2.1 + 2, by omega⟩ else 0

private lemma polarSingleRefineMat_head_head {nS nT nT' : ℕ} (lam : ℝ)
    (R_t : Matrix (Fin nT) (Fin nT') ℝ) (hmT : 2 ≤ nT) (hmT' : 2 ≤ nT')
    {r : Fin (polarSingleDim nS nT)} {k : Fin (polarSingleDim nS nT')}
    (hr : r.1 < 3) (hk : k.1 < 3) :
    polarSingleRefineMat nS nT nT' lam R_t hmT hmT' r k =
      if r.1 = k.1 then lam + (1 - lam) / 3 else (1 - lam) / 3 := by
  rw [polarSingleRefineMat, Matrix.of_apply, dite_eq_left hr, dite_eq_left hk]

private lemma polarSingleRefineMat_tail_head {nS nT nT' : ℕ} (lam : ℝ)
    (R_t : Matrix (Fin nT) (Fin nT') ℝ) (hmT : 2 ≤ nT) (hmT' : 2 ≤ nT')
    {r : Fin (polarSingleDim nS nT)} {k : Fin (polarSingleDim nS nT')}
    (hr : ¬ r.1 < 3) (hk : k.1 < 3) :
    polarSingleRefineMat nS nT nT' lam R_t hmT hmT' r k = 0 := by
  rw [polarSingleRefineMat, Matrix.of_apply, dite_eq_right hr, dite_eq_left hk]

private lemma sum_polarSingleE_head {nS nT : ℕ}
    (f : Fin (polarSingleDim nS nT) → ℝ) {c : Fin (nS * nT)} (hc : c.1 < 2 * nS) :
    ∑ k : Fin (polarSingleDim nS nT), f k * polarSingleE nS nT k c =
      ∑ l : Fin 3,
        f ⟨l.1, by rw [polarSingleDim_def]; omega⟩ * polarBarE nS l ⟨c.1, hc⟩ := by
  have hd3 : 3 ≤ polarSingleDim nS nT := by rw [polarSingleDim_def]; omega
  rw [sum_fin_range_eq (a := 0) (b := 3) hd3
    (fun k ↦ f k * polarSingleE nS nT k c)
    (fun k hk ↦ by rw [polarSingleE_offDiag k c (Or.inr ⟨by omega, hc⟩), mul_zero])]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Nat.zero_add]
  rw [polarSingleE_topLeft _ c l.2 hc]

private lemma sum_tpSingle_pair_split {nS nT : ℕ} (hmT : 2 ≤ nT) (i : Fin nS)
    (f : Fin nS × Fin nT → ℝ)
    (hf : ∀ p : Fin nS × Fin nT, (p.1 = i → 2 ≤ p.2.1 → f p = 0) ∧ (p.1 ≠ i → f p = 0)) :
    ∑ p : Fin nS × Fin nT, f p = f (i, ⟨0, by omega⟩) + f (i, ⟨1, by omega⟩) := by
  let p0 : Fin nS × Fin nT := (i, ⟨0, by omega⟩)
  let p1 : Fin nS × Fin nT := (i, ⟨1, by omega⟩)
  have hp10 : p1 ≠ p0 := fun h ↦ by
    have := congrArg (fun x : Fin nS × Fin nT ↦ x.2.1) h; dsimp [p0, p1] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp10, Finset.mem_univ p1⟩)]
  have hrest : ∑ p ∈ (Finset.univ.erase p0).erase p1, f p = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hne1 : p ≠ p1 := (Finset.mem_erase.mp hp).1
    have hne0 : p ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    by_cases h1 : p.1 = i
    · have h20 : p.2.1 ≠ 0 := fun h ↦ hne0 (Prod.ext h1 (Fin.ext h))
      have h21 : p.2.1 ≠ 1 := fun h ↦ hne1 (Prod.ext h1 (Fin.ext h))
      exact (hf p).1 h1 (by omega)
    · exact (hf p).2 h1
  rw [hrest, add_zero]

private lemma polarSingleRefineMat_mul_polarSingleE {nS nT nT' : ℕ} (lam : ℝ)
    (R_t : Matrix (Fin nT) (Fin nT') ℝ) (hmT : 2 ≤ nT) (hmT' : 2 ≤ nT')
    (hcol0 : ∀ j : Fin nT, R_t j ⟨0, by omega⟩ = if j.1 = 0 then 1 else 0)
    (hcol1 : ∀ j : Fin nT, R_t j ⟨1, by omega⟩ =
      if j.1 = 0 then 1 - lam else if j.1 = 1 then lam else 0) :
    polarSingleRefineMat nS nT nT' lam R_t hmT hmT' * polarSingleE nS nT' =
      polarSingleE nS nT * tpKroneckerMat (1 : Matrix (Fin nS) (Fin nS) ℝ) R_t := by
  ext r c
  obtain ⟨⟨i, j'⟩, rfl⟩ := (tpPairToFin nS nT').surjective c
  have hnS : 0 < nS := Fin.pos i
  have hcol_val : (tpPairToFin nS nT' (i, j')).1 = i.1 + j'.1 * nS := tpPairToFin_apply nS nT' _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hj'2 : j'.1 < 2
  · have hc_lt : (tpPairToFin nS nT' (i, j')).1 < 2 * nS := by
      have hmul := Nat.mul_le_mul_right nS (show j'.1 ≤ 1 by omega)
      have hi := i.2
      rw [hcol_val]; omega
    rw [sum_polarSingleE_head _ hc_lt, ← (tpPairToFin nS nT).sum_comp]
    rw [sum_tpSingle_pair_split hmT i _ (fun p ↦ ⟨fun hp1 hp2 ↦ by
      rw [tpKroneckerMat_pair, Matrix.one_apply, ite_eq_left hp1, one_mul]
      rcases (show j'.1 = 0 ∨ j'.1 = 1 by omega) with h0 | h1
      · rw [show j' = ⟨0, by omega⟩ from Fin.ext h0, hcol0 p.2,
          ite_eq_right (by omega : p.2.1 ≠ 0), mul_zero]
      · rw [show j' = ⟨1, by omega⟩ from Fin.ext h1, hcol1 p.2,
          ite_eq_right (by omega : p.2.1 ≠ 0), ite_eq_right (by omega : p.2.1 ≠ 1), mul_zero],
      fun hp1 ↦ by
        rw [tpKroneckerMat_pair, Matrix.one_apply, ite_eq_right hp1, zero_mul, mul_zero]⟩)]
    rw [tpKroneckerMat_pair, tpKroneckerMat_pair, Matrix.one_apply_eq, one_mul, one_mul]
    rcases (show j'.1 = 0 ∨ j'.1 = 1 by omega) with hj'0 | hj'1
    · have hj'_eq : j' = ⟨0, by omega⟩ := Fin.ext hj'0
      have hc_eq : (⟨(tpPairToFin nS nT' (i, j')).1, hc_lt⟩ : Fin (2 * nS)) = ⟨i.1, by omega⟩ :=
        Fin.ext (by rw [hcol_val, hj'0]; simp)
      rw [hc_eq, hj'_eq, hcol0 ⟨0, by omega⟩, hcol0 ⟨1, by omega⟩]
      simp only [↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero, add_zero]
      simp_rw [polarBarE_ring0]
      by_cases hr : r.1 < 3
      · rw [polarSingleE_topLeft r _ hr (by simp [tpPairToFin_apply]; omega)]
        have hi0 : (⟨(tpPairToFin nS nT (i, ⟨0, by omega⟩)).1, by
            simp [tpPairToFin_apply]; omega⟩ : Fin (2 * nS)) = ⟨i.1, by omega⟩ :=
          Fin.ext (by simp [tpPairToFin_apply])
        rw [hi0, polarBarE_ring0, Fin.sum_univ_three,
          polarSingleRefineMat_head_head lam R_t hmT hmT' hr (0 : Fin 3).2,
          polarSingleRefineMat_head_head lam R_t hmT hmT' hr (1 : Fin 3).2,
          polarSingleRefineMat_head_head lam R_t hmT hmT' hr (2 : Fin 3).2]
        obtain ⟨r3, hr3⟩ : ∃ r3 : Fin 3, r.1 = r3.1 := ⟨⟨r.1, hr⟩, rfl⟩
        rw [hr3]; fin_cases r3 <;> simp <;> ring
      · rw [polarSingleE_offDiag r _ (Or.inr ⟨by omega, by simp [tpPairToFin_apply]; omega⟩)]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [polarSingleRefineMat_tail_head lam R_t hmT hmT' hr l.2, zero_mul]
    · have hj'_eq : j' = ⟨1, by omega⟩ := Fin.ext hj'1
      have hc_eq : (⟨(tpPairToFin nS nT' (i, j')).1, hc_lt⟩ : Fin (2 * nS)) =
          ⟨nS + i.1, by omega⟩ := Fin.ext (by rw [hcol_val, hj'1]; simp; omega)
      rw [hc_eq, hj'_eq, hcol1 ⟨0, by omega⟩, hcol1 ⟨1, by omega⟩]
      simp only [↓reduceIte, Nat.one_ne_zero]
      simp_rw [polarBarE_ring1]
      by_cases hr : r.1 < 3
      · rw [polarSingleE_topLeft r _ hr (by simp [tpPairToFin_apply]; omega),
          polarSingleE_topLeft r _ hr (by simp [tpPairToFin_apply]; omega)]
        have hi0 : (⟨(tpPairToFin nS nT (i, ⟨0, by omega⟩)).1, by
            simp [tpPairToFin_apply]; omega⟩ : Fin (2 * nS)) = ⟨i.1, by omega⟩ :=
          Fin.ext (by simp [tpPairToFin_apply])
        have hi1 : (⟨(tpPairToFin nS nT (i, ⟨1, by omega⟩)).1, by
            simp [tpPairToFin_apply]; omega⟩ : Fin (2 * nS)) = ⟨nS + i.1, by omega⟩ :=
          Fin.ext (by simp [tpPairToFin_apply]; omega)
        rw [hi0, hi1, polarBarE_ring0, polarBarE_ring1, Fin.sum_univ_three,
          polarSingleRefineMat_head_head lam R_t hmT hmT' hr (0 : Fin 3).2,
          polarSingleRefineMat_head_head lam R_t hmT hmT' hr (1 : Fin 3).2,
          polarSingleRefineMat_head_head lam R_t hmT hmT' hr (2 : Fin 3).2]
        obtain ⟨r3, hr3⟩ : ∃ r3 : Fin 3, r.1 = r3.1 := ⟨⟨r.1, hr⟩, rfl⟩
        have hr_fin : (⟨r.1, hr⟩ : Fin 3) = r3 := Fin.ext hr3
        rw [hr_fin, hr3]
        fin_cases r3 <;> simp [triGradU_zero, triGradU_one, triGradU_two, triGradV_zero,
          triGradV_one, triGradV_two] <;> ring
      · rw [polarSingleE_offDiag r _ (Or.inr ⟨by omega, by simp [tpPairToFin_apply]; omega⟩),
          polarSingleE_offDiag r _ (Or.inr ⟨by omega, by simp [tpPairToFin_apply]; omega⟩),
          zero_mul, zero_mul, add_zero]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [polarSingleRefineMat_tail_head lam R_t hmT hmT' hr l.2, zero_mul]
  · have hj'2' : 2 ≤ j'.1 := by omega
    have h2le : 2 * nS ≤ (tpPairToFin nS nT' (i, j')).1 := by
      have hmul := Nat.mul_le_mul_right nS hj'2'
      rw [hcol_val]; omega
    let j'₂ : Fin (nT' - 2) := ⟨j'.1 - 2, by omega⟩
    let k0 : Fin (polarSingleDim nS nT') :=
      ⟨(tpPairToFin nS (nT' - 2) (i, j'₂)).1 + 3, by rw [polarSingleDim_def]; omega⟩
    have hc_sub : (tpPairToFin nS nT' (i, j')).1 - 2 * nS =
        (tpPairToFin nS (nT' - 2) (i, j'₂)).1 := by
      rw [hcol_val, tpPairToFin_apply]; dsimp [j'₂]
      have hstep : j'.1 * nS = (j'.1 - 2) * nS + 2 * nS := by
        calc
          j'.1 * nS = (j'.1 - 2 + 2) * nS := by rw [Nat.sub_add_cancel hj'2']
          _ = (j'.1 - 2) * nS + 2 * nS := Nat.add_mul _ _ _
      omega
    have hLHS : ∑ k : Fin (polarSingleDim nS nT'),
          polarSingleRefineMat nS nT nT' lam R_t hmT hmT' r k *
            polarSingleE nS nT' k (tpPairToFin nS nT' (i, j')) =
        polarSingleRefineMat nS nT nT' lam R_t hmT hmT' r k0 := by
      rw [Finset.sum_eq_single k0]
      · rw [polarSingleE_botRight k0 _ (by dsimp [k0]; omega) h2le,
          ite_eq_left (by dsimp [k0]; omega), mul_one]
      · intro k _ hne
        by_cases hk : k.1 < 3
        · rw [polarSingleE_offDiag k _ (Or.inl ⟨hk, h2le⟩), mul_zero]
        · rw [polarSingleE_botRight k _ (by omega) h2le,
            ite_eq_right (fun h ↦ hne (Fin.ext (by dsimp [k0]; omega))), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hLHS]
    have hq_eq : (tpPairToFin nS (nT' - 2)).symm ⟨k0.1 - 3, by
        have hk_lt : k0.1 < nS * (nT' - 2) + 3 := by rw [← polarSingleDim_def]; exact k0.2
        omega⟩ = (i, j'₂) := by
      have harg : (⟨k0.1 - 3, by
          have hk_lt : k0.1 < nS * (nT' - 2) + 3 := by rw [← polarSingleDim_def]; exact k0.2
          omega⟩ : Fin (nS * (nT' - 2))) = tpPairToFin nS (nT' - 2) (i, j'₂) :=
        Fin.ext (by simp [k0])
      rw [harg, Equiv.symm_apply_apply]
    have hj'_rec : (⟨j'₂.1 + 2, by omega⟩ : Fin nT') = j' := Fin.ext (by dsimp [j'₂]; omega)
    by_cases hr : r.1 < 3
    · rw [polarSingleRefineMat, Matrix.of_apply, dite_eq_left hr,
        dite_eq_right (by dsimp [k0]; omega)]
      simp only [hq_eq, hj'_rec]
      rw [← (tpPairToFin nS nT).sum_comp]
      rw [sum_tpSingle_pair_split hmT i _ (fun p ↦ ⟨fun _ hp2 ↦ by
        have hmul := Nat.mul_le_mul_right nS hp2
        have h2le' : 2 * nS ≤ (tpPairToFin nS nT p).1 := by rw [tpPairToFin_apply]; omega
        rw [polarSingleE_offDiag r _ (Or.inl ⟨hr, h2le'⟩), zero_mul],
        fun hp1 ↦ by
          rw [tpKroneckerMat_pair, Matrix.one_apply, ite_eq_right hp1, zero_mul, mul_zero]⟩)]
      rw [tpKroneckerMat_pair, tpKroneckerMat_pair, Matrix.one_apply_eq, one_mul, one_mul]
      rw [polarSingleE_topLeft r _ hr (by simp [tpPairToFin_apply]; omega),
        polarSingleE_topLeft r _ hr (by simp [tpPairToFin_apply]; omega)]
      have hi0 : (⟨(tpPairToFin nS nT (i, ⟨0, by omega⟩)).1, by
          simp [tpPairToFin_apply]; omega⟩ : Fin (2 * nS)) = ⟨i.1, by omega⟩ :=
        Fin.ext (by simp [tpPairToFin_apply])
      have hi1 : (⟨(tpPairToFin nS nT (i, ⟨1, by omega⟩)).1, by
          simp [tpPairToFin_apply]; omega⟩ : Fin (2 * nS)) = ⟨nS + i.1, by omega⟩ :=
        Fin.ext (by simp [tpPairToFin_apply]; omega)
      rw [hi0, hi1]
    · have hr_lt : r.1 < nS * (nT - 2) + 3 := by rw [← polarSingleDim_def]; exact r.2
      let p := (tpPairToFin nS (nT - 2)).symm ⟨r.1 - 3, by omega⟩
      have hr_sub : r.1 - 3 = (tpPairToFin nS (nT - 2) p).1 := by
        have : tpPairToFin nS (nT - 2) p = ⟨r.1 - 3, by omega⟩ :=
          (tpPairToFin nS (nT - 2)).apply_symm_apply _
        exact (congrArg Fin.val this).symm
      let j0 : Fin nT := ⟨p.2.1 + 2, by omega⟩
      have h2le0 : 2 * nS ≤ (tpPairToFin nS nT (p.1, j0)).1 := by
        have hmul := Nat.mul_le_mul_right nS (show 2 ≤ j0.1 by dsimp [j0]; omega)
        rw [tpPairToFin_apply]; dsimp only; omega
      let x0 : Fin (nS * nT) := tpPairToFin nS nT (p.1, j0)
      have hx0_sub : x0.1 - 2 * nS = r.1 - 3 := by
        dsimp [x0]; rw [tpPairToFin_apply, hr_sub, tpPairToFin_apply]; dsimp [j0]
        have hstep : (p.2.1 + 2) * nS = p.2.1 * nS + 2 * nS := Nat.add_mul _ _ _
        omega
      rw [Finset.sum_eq_single x0]
      · rw [polarSingleE_botRight r x0 (by omega) h2le0, ite_eq_left hx0_sub.symm, one_mul,
          tpKroneckerMat_pair, Matrix.one_apply, polarSingleRefineMat, Matrix.of_apply,
          dite_eq_right hr, dite_eq_right (by dsimp [k0]; omega)]
        simp only [hq_eq, hj'_rec]
        by_cases hpi : p.1 = i
        · rw [ite_eq_left hpi, ite_eq_left hpi, one_mul]
        · rw [ite_eq_right hpi, ite_eq_right hpi, zero_mul]
      · intro x _ hne
        by_cases hx : x.1 < 2 * nS
        · rw [polarSingleE_offDiag r x (Or.inr ⟨by omega, hx⟩), zero_mul]
        · rw [polarSingleE_botRight r x (by omega) (by omega),
            ite_eq_right fun h ↦ hne (Fin.ext (by omega)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete solvability of the single-pole refinement system under radial (`t`-direction) space
refinement `mdbSplineSpace segT 0 ≤ mdbSplineSpace segT' 0` with fixed `segS`
(`conics_3d.tex:418-425`). -/
theorem exists_polarSingle_refinementMat_of_tRefine {ms mt mt' : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (segT' : Fin mt' → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt) (hmt' : 0 < mt')
    (hsegT : ∀ j, (segT j).IsC1) (hsegT' : ∀ j, (segT' j).IsC1)
    (hdomT : composedDomain segT 0 = composedDomain segT' 0)
    (hspace : mdbSplineSpace segT 0 ≤ mdbSplineSpace segT' 0) :
    ∃ R_t : Matrix (Fin (mdbDim segT)) (Fin (mdbDim segT')) ℝ,
      (∀ j : Fin (mdbDim segT), ∀ t ∈ composedDomain segT 0,
        mdbSplineBasis segT 0 j t =
          ∑ j' : Fin (mdbDim segT'), R_t j j' * mdbSplineBasis segT' 0 j' t) ∧
      (∀ p : Fin (etaTotal segS) × Fin (mdbDim segT), ∀ st ∈ tpDomain segS segT,
        tpBasis segS segT hms p st =
          ∑ q : Fin (etaTotal segS) × Fin (mdbDim segT'),
            tpKroneckerMat (1 : Matrix (Fin (etaTotal segS)) (Fin (etaTotal segS)) ℝ) R_t
              (tpPairToFin (etaTotal segS) (mdbDim segT) p)
              (tpPairToFin (etaTotal segS) (mdbDim segT') q) *
              tpBasis segS segT' hms q st) ∧
      ∃ R : Matrix (Fin (polarSingleDim (etaTotal segS) (mdbDim segT)))
          (Fin (polarSingleDim (etaTotal segS) (mdbDim segT'))) ℝ,
        R * polarSingleE (etaTotal segS) (mdbDim segT') =
          polarSingleE (etaTotal segS) (mdbDim segT) *
            tpKroneckerMat (1 : Matrix (Fin (etaTotal segS)) (Fin (etaTotal segS)) ℝ) R_t := by
  classical
  have hmT : 2 ≤ mdbDim segT := by
    have := etaTotal_pos segT hmt hsegT; rw [mdbDim_def]; omega
  have hmT' : 2 ≤ mdbDim segT' := by
    have := etaTotal_pos segT' hmt' hsegT'; rw [mdbDim_def]; omega
  have hspan : ∀ j : Fin (mdbDim segT), ∃ a : Fin (mdbDim segT') → ℝ,
      ∀ t ∈ composedDomain segT 0,
        mdbSplineBasis segT 0 j t = ∑ j' : Fin (mdbDim segT'), a j' * mdbSplineBasis segT' 0 j' t :=
    fun j ↦ by
      obtain ⟨a, ha⟩ := mdbSplineBasis_spans segT' 0 hmt' hsegT'
        (hspace (mdbSplineBasis_mem segT 0 hmt hsegT j))
      exact ⟨a, fun t ht ↦ ha t (hdomT ▸ ht)⟩
  choose a ha using hspan
  let R_t : Matrix (Fin (mdbDim segT)) (Fin (mdbDim segT')) ℝ := Matrix.of fun j j' ↦ a j j'
  have hb_t : ∀ j : Fin (mdbDim segT), ∀ t ∈ composedDomain segT 0,
      mdbSplineBasis segT 0 j t =
        ∑ j' : Fin (mdbDim segT'), R_t j j' * mdbSplineBasis segT' 0 j' t :=
    fun j t ht ↦ ha j t ht
  have hb_tp : ∀ p : Fin (etaTotal segS) × Fin (mdbDim segT), ∀ st ∈ tpDomain segS segT,
      tpBasis segS segT hms p st =
        ∑ q : Fin (etaTotal segS) × Fin (mdbDim segT'),
          tpKroneckerMat (1 : Matrix (Fin (etaTotal segS)) (Fin (etaTotal segS)) ℝ) R_t
            (tpPairToFin (etaTotal segS) (mdbDim segT) p)
            (tpPairToFin (etaTotal segS) (mdbDim segT') q) *
            tpBasis segS segT' hms q st := by
    intro p st hst
    refine tpBasis_eq_sum_tpKroneckerMat segS segT hms segS segT' hms 1 R_t ?_
      (fun j ↦ hb_t j st.2 ((mem_tpDomain_iff _ _ _).mp hst).2) p
    intro i; simp [Matrix.one_apply]
  obtain ⟨hcol0, hcol1⟩ := mdbSplineBasis_refine_col0_col1 segT segT' hmt hmt' hsegT hsegT'
    hdomT R_t hb_t hmT'
  let lam := (segT ⟨0, hmt⟩).leftDerivCoeff / (segT' ⟨0, hmt'⟩).leftDerivCoeff
  exact ⟨R_t, hb_t, hb_tp, polarSingleRefineMat (etaTotal segS) (mdbDim segT) (mdbDim segT')
    lam R_t hmT hmT',
    polarSingleRefineMat_mul_polarSingleE lam R_t hmT hmT' hcol0 hcol1⟩

end Papers.arxiv_2012_03229
