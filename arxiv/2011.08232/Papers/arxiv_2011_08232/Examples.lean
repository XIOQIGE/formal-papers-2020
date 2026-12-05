module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soroosh Tayebi Arasteh, Adam Kalisz,
   "Conversion Between Cubic Bezier Curves and Catmull-Rom Splines", arXiv:2011.08232 (v3),
   https://arxiv.org/abs/2011.08232, DOI: https://doi.org/10.1007/s42979-021-00770-x. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2011_08232.Conversion

/-!
# Numerical Examples, Graphical Fitting, and Discrepancy Counterexamples

This module formalizes Section 5 (Numerical Analysis and Graphical Fitting) and Section 7
(Conclusion, arbitrary-dimension validity) of:

* Soroosh Tayebi Arasteh and Adam Kalisz, *"Conversion Between Cubic Bezier Curves and
  Catmull–Rom Splines"*, `arXiv:2011.08232v3` (published in *SN Computer Science* 2, 398 (2021)).

It also provides explicit, compiling counterexamples for the source discrepancies identified in the
preprint (`arXiv:2011.08232v3`, using compiled equation numbers from `template.tex`):
1. Eq. (12) (`template.tex:496`): entry `(2, 2)` printed as `0` instead of `6`.
2. Eqs. (14)–(15) (`template.tex:538-539, 555-556`): `1 / (6 * τ)` in place of `τ / 6`.
3. Section 3 (`template.tex:307-310`): `τ = 1` does not produce straight-line segments (straight
   segments occur at `τ = 0`), and tangent length increases with `τ > 0`.
4. Section 5.1.2 (`template.tex:711-813`): miscalculated Bézier points `(2, 1, 2, 3)` and curve
   evaluations `2.5411` and `2.3527` instead of `(2, 7/3, 8/3, 3)` and `2.45`, `2.32`.
5. Section 5.2, Fig. 3(b) (`template.tex:847, 896`): `P' 0` `x`-coordinate printed as `130.010`
   instead of `132.010`.

## Main declarations

* `Papers.arxiv_2011_08232.cubicBezier_catmullRomToBezierPoints_euclidean`,
  `Papers.arxiv_2011_08232.catmullRom_bezierToCatmullRomPoints_euclidean`: arbitrary-dimensional
  conversion on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2011_08232.sec511_conversion`, `Papers.arxiv_2011_08232.sec511_eval_02`,
  `Papers.arxiv_2011_08232.sec511_eval_064`: Section 5.1.1 3D Bézier-to-Catmull–Rom checks.
* `Papers.arxiv_2011_08232.sec512_conversion`, `Papers.arxiv_2011_08232.sec512_eval_045`,
  `Papers.arxiv_2011_08232.sec512_eval_032`: repaired Section 5.1.2 3D checks.
* `Papers.arxiv_2011_08232.sec52_fig3_conversion`, `Papers.arxiv_2011_08232.sec52_fig3_grid`,
  `Papers.arxiv_2011_08232.sec52_fig4_conversion`, `Papers.arxiv_2011_08232.sec52_fig4_grid`:
  Section 5.2 2D graphical fitting checks on 1000-step grids and for all `t : ℝ`.
* `Papers.arxiv_2011_08232.erratum_eq8_matrix_ne`,
  `Papers.arxiv_2011_08232.erratum_eq11_curve_ne`,
  `Papers.arxiv_2011_08232.erratum_sec3_tau_one_not_collinear`,
  `Papers.arxiv_2011_08232.erratum_sec512_points_ne`,
  `Papers.arxiv_2011_08232.erratum_sec52_fig3_curve_ne`: discrepancy counterexamples documented
  in `README.md` (`## Formalization Notes`).

## Source correspondence

From `template.tex` (`arXiv:2011.08232v3`):
* Section 5.1 (line 586) & Section 7 (Conclusion, line 938):
  `cubicBezier_catmullRomToBezierPoints_euclidean`,
  `catmullRom_bezierToCatmullRomPoints_euclidean`.
* Section 5.1.1 (lines 592–699): `sec511_conversion`, `sec511_eval_02`, `sec511_eval_064`,
  `sec511_eq_all`.
* Section 5.1.2 (lines 702–813): `sec512_conversion`, `sec512_eval_045`, `sec512_eval_032`,
  `sec512_eq_all`.
* Section 5.2 & Figs. 3–4 (lines 818–918): `sec52_fig3_conversion`, `sec52_fig3_eq_all`,
  `sec52_fig3_grid`, `sec52_fig4_conversion`, `sec52_fig4_eq_all`, `sec52_fig4_grid`.
-/

public section

namespace Papers.arxiv_2011_08232

open scoped Matrix

/-! ### 1. Arbitrary-Dimension Euclidean Specialization (Sections 5.1 & 7) -/

section ArbitraryDimension

/-- Forward Catmull–Rom-to-Bézier conversion holds in `EuclideanSpace ℝ (Fin d)` for every
dimension `d` (Section 5.1, line 586; Section 7, line 938). -/
theorem cubicBezier_catmullRomToBezierPoints_euclidean (d : ℕ) (τ : ℝ)
    (P' : Fin 4 → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    cubicBezier (catmullRomToBezierPoints τ P') t = catmullRom τ P' t :=
  cubicBezier_catmullRomToBezierPoints τ P' t

/-- Inverse Bézier-to-Catmull–Rom conversion holds in `EuclideanSpace ℝ (Fin d)` for every
dimension `d` and nonzero tension `τ ≠ 0` (Section 5.1, line 586; Section 7, line 938). -/
theorem catmullRom_bezierToCatmullRomPoints_euclidean (d : ℕ) {τ : ℝ} (hτ : τ ≠ 0)
    (P : Fin 4 → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    catmullRom τ (bezierToCatmullRomPoints τ P) t = cubicBezier P t :=
  catmullRom_bezierToCatmullRomPoints hτ P t

end ArbitraryDimension

/-! ### 2. Section 5.1.1: 3D Bézier to Catmull–Rom Numerical Analysis -/

section Section511

/-- 3D Bézier control points from Section 5.1.1: `(1,1,1), (2,2,2), (3,3,3), (4,4,4)`. -/
@[expose] noncomputable def sec511BezierPts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 1, 1], !₂[2, 2, 2], !₂[3, 3, 3], !₂[4, 4, 4]]

/-- Converted 3D Catmull–Rom control points from Section 5.1.1:
`(-2,-2,-2), (1,1,1), (4,4,4), (7,7,7)`. -/
@[expose] noncomputable def sec511CatmullPts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[-2, -2, -2], !₂[1, 1, 1], !₂[4, 4, 4], !₂[7, 7, 7]]

/-- Eq. (16) converts `sec511BezierPts` to `sec511CatmullPts` at `τ = 1`. -/
theorem sec511_conversion :
    bezierToCatmullRomPoints (1 : ℝ) sec511BezierPts = sec511CatmullPts := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sec511BezierPts, sec511CatmullPts] <;> norm_num

/-- Exact equality of Section 5.1.1 Bézier and converted Catmull–Rom curves for all `t : ℝ`. -/
theorem sec511_eq_all (t : ℝ) :
    catmullRom (1 : ℝ) sec511CatmullPts t = cubicBezier sec511BezierPts t := by
  rw [← sec511_conversion]
  exact catmullRom_one_bezierToCatmullRomPoints sec511BezierPts t

/-- Numerical evaluation at `t = 0.2` in Section 5.1.1: both curves evaluate to `(1.6, 1.6, 1.6)`.
-/
theorem sec511_eval_02 :
    cubicBezier sec511BezierPts (0.2 : ℝ) = !₂[1.6, 1.6, 1.6] ∧
      catmullRom (1 : ℝ) sec511CatmullPts (0.2 : ℝ) = !₂[1.6, 1.6, 1.6] := by
  have hbez : cubicBezier sec511BezierPts (0.2 : ℝ) = !₂[1.6, 1.6, 1.6] := by
    rw [cubicBezier_eq_explicit]
    ext j
    fin_cases j <;> simp [sec511BezierPts] <;> norm_num
  exact ⟨hbez, by rw [sec511_eq_all, hbez]⟩

/-- Numerical evaluation at `t = 0.64` in Section 5.1.1: both curves evaluate to
`(2.92, 2.92, 2.92)`. -/
theorem sec511_eval_064 :
    cubicBezier sec511BezierPts (0.64 : ℝ) = !₂[2.92, 2.92, 2.92] ∧
      catmullRom (1 : ℝ) sec511CatmullPts (0.64 : ℝ) = !₂[2.92, 2.92, 2.92] := by
  have hbez : cubicBezier sec511BezierPts (0.64 : ℝ) = !₂[2.92, 2.92, 2.92] := by
    rw [cubicBezier_eq_explicit]
    ext j
    fin_cases j <;> simp [sec511BezierPts] <;> norm_num
  exact ⟨hbez, by rw [sec511_eq_all, hbez]⟩

end Section511

/-! ### 3. Section 5.1.2: 3D Catmull–Rom to Bézier Numerical Analysis -/

section Section512

/-- 3D Catmull–Rom control points from Section 5.1.2: `(1,1,1), (2,2,2), (3,3,3), (4,4,4)`. -/
@[expose] noncomputable def sec512CatmullPts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 1, 1], !₂[2, 2, 2], !₂[3, 3, 3], !₂[4, 4, 4]]

/-- Repaired 3D Bézier control points for Section 5.1.2 at `τ = 1`:
`(2,2,2), (7/3,7/3,7/3), (8/3,8/3,8/3), (3,3,3)`. -/
@[expose] noncomputable def sec512TrueBezierPts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[2, 2, 2], !₂[7 / 3, 7 / 3, 7 / 3], !₂[8 / 3, 8 / 3, 8 / 3], !₂[3, 3, 3]]

/-- Printed 3D Bézier control points in Section 5.1.2 (`template.tex:713-716`):
`(2,2,2), (1,1,1), (2,2,2), (3,3,3)`. -/
@[expose] noncomputable def sec512PaperBezierPts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[2, 2, 2], !₂[1, 1, 1], !₂[2, 2, 2], !₂[3, 3, 3]]

/-- Corrected conversion of `sec512CatmullPts` at `τ = 1` yields `sec512TrueBezierPts`. -/
theorem sec512_conversion :
    catmullRomToBezierPoints (1 : ℝ) sec512CatmullPts = sec512TrueBezierPts := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sec512CatmullPts, sec512TrueBezierPts] <;> norm_num

/-- Exact equality of the Section 5.1.2 Catmull–Rom spline and its converted Bézier curve for all
`t : ℝ`. -/
theorem sec512_eq_all (t : ℝ) :
    cubicBezier sec512TrueBezierPts t = catmullRom (1 : ℝ) sec512CatmullPts t := by
  rw [← sec512_conversion]
  exact cubicBezier_catmullRomToBezierPoints (1 : ℝ) sec512CatmullPts t

/-- Repaired evaluation at `t = 0.45` in Section 5.1.2: both curves equal `(2.45, 2.45, 2.45)`. -/
theorem sec512_eval_045 :
    catmullRom (1 : ℝ) sec512CatmullPts (0.45 : ℝ) = !₂[2.45, 2.45, 2.45] ∧
      cubicBezier sec512TrueBezierPts (0.45 : ℝ) = !₂[2.45, 2.45, 2.45] := by
  have hcat : catmullRom (1 : ℝ) sec512CatmullPts (0.45 : ℝ) = !₂[2.45, 2.45, 2.45] := by
    rw [catmullRom_eq_explicit]
    ext j
    fin_cases j <;> simp [sec512CatmullPts] <;> norm_num
  exact ⟨hcat, by rw [sec512_eq_all, hcat]⟩

/-- Repaired evaluation at `t = 0.32` in Section 5.1.2: both curves equal `(2.32, 2.32, 2.32)`. -/
theorem sec512_eval_032 :
    catmullRom (1 : ℝ) sec512CatmullPts (0.32 : ℝ) = !₂[2.32, 2.32, 2.32] ∧
      cubicBezier sec512TrueBezierPts (0.32 : ℝ) = !₂[2.32, 2.32, 2.32] := by
  have hcat : catmullRom (1 : ℝ) sec512CatmullPts (0.32 : ℝ) = !₂[2.32, 2.32, 2.32] := by
    rw [catmullRom_eq_explicit]
    ext j
    fin_cases j <;> simp [sec512CatmullPts] <;> norm_num
  exact ⟨hcat, by rw [sec512_eq_all, hcat]⟩

end Section512

/-! ### 4. Section 5.2: 2D Graphical Fitting Examples (Figs. 3 and 4) -/

section Section52

/-- 2D Bézier control points from Section 5.2, Fig. 3(a) (`template.tex:847, 889-892`). -/
@[expose] noncomputable def sec52Fig3BezierPts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[70.650, 40.045], !₂[65.354, 15.054], !₂[60.253, 100.754], !₂[100.234, 95.287]]

/-- Exact converted 2D Catmull–Rom control points for Fig. 3(b), with `P' 0 = (132.010, 245.233)`.
-/
@[expose] noncomputable def sec52Fig3TrueCatmullPts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[132.010, 245.233], !₂[70.650, 40.045], !₂[100.234, 95.287], !₂[310.536, 7.243]]

/-- Printed 2D Catmull–Rom control points in Fig. 3(b) (`template.tex:847, 896`), with
`P' 0 = (130.010, 245.233)`. -/
@[expose] noncomputable def sec52Fig3PaperCatmullPts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[130.010, 245.233], !₂[70.650, 40.045], !₂[100.234, 95.287], !₂[310.536, 7.243]]

/-- Exact Eq. (16) conversion of `sec52Fig3BezierPts` gives `sec52Fig3TrueCatmullPts`. -/
theorem sec52_fig3_conversion :
    bezierToCatmullRomPoints (1 : ℝ) sec52Fig3BezierPts = sec52Fig3TrueCatmullPts := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sec52Fig3BezierPts, sec52Fig3TrueCatmullPts] <;> norm_num

/-- Exact curve equality for Fig. 3 for all `t : ℝ`. -/
theorem sec52_fig3_eq_all (t : ℝ) :
    catmullRom (1 : ℝ) sec52Fig3TrueCatmullPts t = cubicBezier sec52Fig3BezierPts t := by
  rw [← sec52_fig3_conversion]
  exact catmullRom_one_bezierToCatmullRomPoints sec52Fig3BezierPts t

/-- Exact agreement on the 1000-step sampling grid `t = k / 1000` (`k = 0, ..., 1000`) of Fig. 3.
-/
theorem sec52_fig3_grid (k : Fin 1001) :
    catmullRom (1 : ℝ) sec52Fig3TrueCatmullPts ((k : ℝ) / 1000) =
      cubicBezier sec52Fig3BezierPts ((k : ℝ) / 1000) :=
  sec52_fig3_eq_all ((k : ℝ) / 1000)

/-- 2D Catmull–Rom control points from Section 5.2, Fig. 4(a) (`template.tex:879, 906-909`). -/
@[expose] noncomputable def sec52Fig4CatmullPts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[72.022, 219.863], !₂[0.257, 40.527], !₂[85.204, 1.025], !₂[307.331, 15.189]]

/-- Converted 2D Bézier control points from Section 5.2, Fig. 4(b) (`template.tex:879, 913-916`).
-/
@[expose] noncomputable def sec52Fig4BezierPts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0.257, 40.527], !₂[2.454, 4.054], !₂[34.025, 5.248], !₂[85.204, 1.025]]

/-- Exact Eq. (15) conversion at `τ = 1` of `sec52Fig4CatmullPts` gives `sec52Fig4BezierPts`. -/
theorem sec52_fig4_conversion :
    catmullRomToBezierPoints (1 : ℝ) sec52Fig4CatmullPts = sec52Fig4BezierPts := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sec52Fig4CatmullPts, sec52Fig4BezierPts] <;> norm_num

/-- Exact curve equality for Fig. 4 for all `t : ℝ`. -/
theorem sec52_fig4_eq_all (t : ℝ) :
    cubicBezier sec52Fig4BezierPts t = catmullRom (1 : ℝ) sec52Fig4CatmullPts t := by
  rw [← sec52_fig4_conversion]
  exact cubicBezier_catmullRomToBezierPoints (1 : ℝ) sec52Fig4CatmullPts t

/-- Exact agreement on the 1000-step sampling grid `t = k / 1000` (`k = 0, ..., 1000`) of Fig. 4.
-/
theorem sec52_fig4_grid (k : Fin 1001) :
    cubicBezier sec52Fig4BezierPts ((k : ℝ) / 1000) =
      catmullRom (1 : ℝ) sec52Fig4CatmullPts ((k : ℝ) / 1000) :=
  sec52_fig4_eq_all ((k : ℝ) / 1000)

end Section52

/-! ### 5. Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

/-- Literal matrix from Eq. (12) (`template.tex:496`), with entry `(2, 2)` written as `0`. -/
@[expose] def paperEq8WrongMatrix (K : Type*) [Field K] (τ : K) : Matrix (Fin 4) (Fin 4) K :=
  (6 : K)⁻¹ • Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 1 then 6 else 0)
    else if i.1 = 1 then (if j.1 = 0 then -τ else if j.1 = 1 then 6 else if j.1 = 2 then τ else 0)
    else if i.1 = 2 then (if j.1 = 1 then τ else if j.1 = 3 then -τ else 0)
    else (if j.1 = 2 then 6 else 0)

/-- Entrywise evaluation of `paperEq8WrongMatrix`. -/
@[simp]
lemma paperEq8WrongMatrix_apply (K : Type*) [Field K] (τ : K) (i j : Fin 4) :
    paperEq8WrongMatrix K τ i j = (6 : K)⁻¹ *
      if i.1 = 0 then (if j.1 = 1 then 6 else 0)
      else if i.1 = 1 then
        (if j.1 = 0 then -τ else if j.1 = 1 then 6 else if j.1 = 2 then τ else 0)
      else if i.1 = 2 then (if j.1 = 1 then τ else if j.1 = 3 then -τ else 0)
      else (if j.1 = 2 then 6 else 0) := rfl

/-- Literal Eq. (15) control-point formula (`template.tex:555-556`) with `1 / (6 * τ)` in place
of `τ / 6`. -/
@[expose] def paperEq11WrongPoints {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) : Fin 4 → V :=
  fun i ↦
    if i.1 = 0 then P' 1
    else if i.1 = 1 then P' 1 + (1 / (6 * τ)) • (P' 2 - P' 0)
    else if i.1 = 2 then P' 2 - (1 / (6 * τ)) • (P' 3 - P' 1)
    else P' 2

/-- Entrywise evaluation of `paperEq11WrongPoints`. -/
@[simp]
lemma paperEq11WrongPoints_apply {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (τ : K) (P' : Fin 4 → V) (i : Fin 4) :
    paperEq11WrongPoints τ P' i =
      if i.1 = 0 then P' 1
      else if i.1 = 1 then P' 1 + (1 / (6 * τ)) • (P' 2 - P' 0)
      else if i.1 = 2 then P' 2 - (1 / (6 * τ)) • (P' 3 - P' 1)
      else P' 2 := rfl

/-- Discrepancy 1 counterexample (Eq. (12), `template.tex:496`): with `(2, 2)` entry `0`, the
product `cubicBezierMatrix ℝ * paperEq8WrongMatrix ℝ 1` fails to equal `catmullRomMatrix ℝ 1`. -/
theorem erratum_eq8_matrix_ne :
    cubicBezierMatrix ℝ * paperEq8WrongMatrix ℝ 1 ≠ catmullRomMatrix ℝ 1 := by
  intro h
  have h22 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 2 2) h
  simp only [Matrix.mul_apply, Fin.sum_univ_four, cubicBezierMatrix_apply,
    paperEq8WrongMatrix_apply, catmullRomMatrix_apply, catmullRomDoubleMatrix_apply,
    Fin.isValue] at h22
  norm_num at h22

/-- Discrepancy 1 curve counterexample: the literal Eq. (12) matrix fails to reproduce `catmullRom`
on `![0, 0, 1, 0]` at `t = 0.5`. -/
theorem erratum_eq8_curve_ne :
    let P' : Fin 4 → ℝ := ![0, 0, 1, 0]
    cubicBezier (paperEq8WrongMatrix ℝ 1 *ᵥ P') (0.5 : ℝ) ≠ catmullRom (1 : ℝ) P' (0.5 : ℝ) := by
  intro P' h
  rw [cubicBezier_eq_explicit, catmullRom_eq_explicit] at h
  simp only [P', Matrix.mulVec, dotProduct, Fin.sum_univ_four, paperEq8WrongMatrix_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, smul_eq_mul] at h
  norm_num at h

/-- Discrepancy 2 counterexample (Eqs. (14)–(15), `template.tex:538-539, 555-556`): placing `τ` in
the denominator (`1 / (6 * τ)`) fails curve equality at `τ = 2` on `![0, 0, 1, 0]` at `t = 0.5`.
-/
theorem erratum_eq11_curve_ne :
    let P' : Fin 4 → ℝ := ![0, 0, 1, 0]
    cubicBezier (paperEq11WrongPoints (2 : ℝ) P') (0.5 : ℝ) ≠ catmullRom (2 : ℝ) P' (0.5 : ℝ) := by
  intro P' h
  rw [cubicBezier_eq_explicit, catmullRom_eq_explicit] at h
  simp only [P', paperEq11WrongPoints_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, smul_eq_mul] at h
  norm_num at h

/-- Discrepancy 3 counterexample (Section 3, `template.tex:310`): at unit tension `τ = 1`, the
Catmull–Rom spline on `![(0, 1), (0, 0), (1, 0), (1, 1)]` does not lie on the line through
`P' 1` and `P' 2`. -/
theorem erratum_sec3_tau_one_not_collinear :
    let P' : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[0, 1], !₂[0, 0], !₂[1, 0], !₂[1, 1]]
    catmullRom (1 : ℝ) P' (1 / 2 : ℝ) ∉ affineSpan ℝ {P' 1, P' 2} := by
  intro P' hmem
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hr
  rw [catmullRom_eq_explicit] at h1
  simp only [P', AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_fin_one] at h1
  norm_num at h1

/-- Discrepancy 3 tangent-length counterexample (Section 3, `template.tex:307`): in the Eq. (4)
parametrization on the non-collinear quadruple `![(0, 1), (0, 0), (1, 0), (1, 1)]`, larger tension
`τ = 2 > 1` yields strictly longer departure and arrival tangents than `τ = 1`. -/
theorem erratum_sec3_tangent_longer_at_larger_tau :
    let P' : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[0, 1], !₂[0, 0], !₂[1, 0], !₂[1, 1]]
    ‖deriv (catmullRom (1 : ℝ) P') (0 : ℝ)‖ < ‖deriv (catmullRom (2 : ℝ) P') (0 : ℝ)‖ ∧
      ‖deriv (catmullRom (1 : ℝ) P') (1 : ℝ)‖ < ‖deriv (catmullRom (2 : ℝ) P') (1 : ℝ)‖ := by
  intro P'
  refine ⟨norm_tangent_catmullRom_lt_of_lt zero_le_one (by norm_num) ?_,
    norm_tangent_catmullRom_one_lt_of_lt zero_le_one (by norm_num) ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [P'] at h0
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [P'] at h0

/-- Discrepancy 4 counterexample (Section 5.1.2, `template.tex:713-716`): the paper's reported
Bézier points `(2, 1, 2, 3)` do not equal `catmullRomToBezierPoints 1 sec512CatmullPts`. -/
theorem erratum_sec512_points_ne :
    sec512PaperBezierPts ≠ catmullRomToBezierPoints (1 : ℝ) sec512CatmullPts := by
  intro h
  have h10 := congrArg (fun Q : Fin 4 → EuclideanSpace ℝ (Fin 3) ↦ Q 1 0) h
  simp [sec512PaperBezierPts, sec512CatmullPts] at h10
  norm_num at h10

/-- Discrepancy 4 curve counterexamples (`template.tex:736, 785`): the paper's `(2, 1, 2, 3)`
Bézier points disagree with `sec512CatmullPts` at `t = 0.45`, and the reported values `2.5411` and
`2.3527` do not equal `catmullRom 1 sec512CatmullPts` at `t = 0.45` and `t = 0.32`. -/
theorem erratum_sec512_eval_ne :
    cubicBezier sec512PaperBezierPts (0.45 : ℝ) ≠ catmullRom (1 : ℝ) sec512CatmullPts (0.45 : ℝ) ∧
      catmullRom (1 : ℝ) sec512CatmullPts (0.45 : ℝ) ≠ !₂[2.5411, 2.5411, 2.5411] ∧
      catmullRom (1 : ℝ) sec512CatmullPts (0.32 : ℝ) ≠ !₂[2.3527, 2.3527, 2.3527] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    rw [cubicBezier_eq_explicit, sec512_eval_045.1] at h0
    simp [sec512PaperBezierPts] at h0
    norm_num at h0
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    rw [sec512_eval_045.1] at h0
    simp at h0
    norm_num at h0
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    rw [sec512_eval_032.1] at h0
    simp at h0
    norm_num at h0

/-- Discrepancy 5 counterexample (Section 5.2, Fig. 3(b), `template.tex:847, 896`): substituting
the printed `P' 0 = (130.010, 245.233)` in place of `(132.010, 245.233)` produces control points
unequal to `bezierToCatmullRomPoints 1 sec52Fig3BezierPts` and a curve mismatch at `t = 0.5`. -/
theorem erratum_sec52_fig3_curve_ne :
    sec52Fig3PaperCatmullPts ≠ bezierToCatmullRomPoints (1 : ℝ) sec52Fig3BezierPts ∧
      catmullRom (1 : ℝ) sec52Fig3PaperCatmullPts (0.5 : ℝ) ≠
        cubicBezier sec52Fig3BezierPts (0.5 : ℝ) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrArg (fun Q : Fin 4 → EuclideanSpace ℝ (Fin 2) ↦ Q 0 0) h
    rw [sec52_fig3_conversion] at h0
    simp [sec52Fig3PaperCatmullPts, sec52Fig3TrueCatmullPts] at h0
    norm_num at h0
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [catmullRom_eq_explicit, cubicBezier_eq_explicit] at h0
    simp [sec52Fig3PaperCatmullPts, sec52Fig3BezierPts] at h0
    norm_num at h0

end ErrataCounterexamples

end Papers.arxiv_2011_08232
