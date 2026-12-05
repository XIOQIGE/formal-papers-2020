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

public import Papers.arxiv_2011_08232.Defs

/-!
# Conversion Between Cubic Bézier Curves and Cubic Catmull–Rom Splines

This module formalizes Section 4 of:

* Soroosh Tayebi Arasteh and Adam Kalisz, *"Conversion Between Cubic Bezier Curves and
  Catmull–Rom Splines"*, `arXiv:2011.08232v3` (published in *SN Computer Science* 2, 398 (2021)).

All conversion matrices, control-point maps, linear equivalences, and theorems are recalled from
`PaperLib.NumericalAnalysis.Approximation.CatmullRomSpline.Basic` and
`PaperLib.NumericalAnalysis.Approximation.CatmullRomSpline.BezierConversion` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Specifically, it covers:
1. Monomial power-basis linear independence (`powerBasisVec_sum_eq_iff`) and the resulting
   equivalence between pointwise curve equality and the matrix equation
   `cubicBezierMatrix K * A = catmullRomMatrix K τ` (Eqs. 6 and 10).
2. The explicit inverse `cubicBezierInvMatrix` of `cubicBezierMatrix` (Eq. 11) and its
   determinant `9`.
3. The corrected Catmull–Rom-to-Bézier conversion matrix `catmullRomToBezierMatrix` (Eq. 12,
   repairing the `(2, 2)` entry from `0` to `6 / 6 = 1`) and control-point map
   `catmullRomToBezierPoints` (Eqs. 13–15, repairing `1 / (6 * τ)` to `τ / 6`), proving exact
   curve equality `cubicBezier (catmullRomToBezierPoints τ P') t = catmullRom τ P' t` and
   uniqueness of the converted control points.
4. The inverse Bézier-to-Catmull–Rom conversion matrix `bezierToCatmullRomMatrix` and
   control-point map `bezierToCatmullRomPoints` for all `τ ≠ 0` (specializing at `τ = 1` to
   Eq. 16), proving exact curve equality, uniqueness, mutual invertibility
   (`catmullRomToBezierEquiv`), `C¹`-continuity of converted concatenated spline segments and
   chains, and the zero-tension (`τ = 0`) degeneracy characterization.

## Main declarations

* `Papers.arxiv_2011_08232.powerBasisVec_sum_eq_iff`: uniqueness of cubic power-basis
  coefficients from pointwise evaluation.
* `Papers.arxiv_2011_08232.cubicBezier_eq_catmullRom_iff_matrix_eq`: equivalence of curve
  identity (Eq. 6) and matrix equation (Eq. 10).
* `Papers.arxiv_2011_08232.cubicBezierInvMatrix`: inverse of `cubicBezierMatrix` (Eq. 11).
* `Papers.arxiv_2011_08232.catmullRomToBezierMatrix`: conversion matrix `A(τ)` (repaired Eq. 12).
* `Papers.arxiv_2011_08232.catmullRomToBezierPoints`: Catmull–Rom-to-Bézier control-point map
  (repaired Eqs. 14–15).
* `Papers.arxiv_2011_08232.cubicBezier_catmullRomToBezierPoints`: exact curve identity under
  Catmull–Rom-to-Bézier conversion.
* `Papers.arxiv_2011_08232.bezierToCatmullRomMatrix`,
  `Papers.arxiv_2011_08232.bezierToCatmullRomPoints`: inverse conversion for `τ ≠ 0` (Eq. 16 at
  `τ = 1`).
* `Papers.arxiv_2011_08232.catmullRom_bezierToCatmullRomPoints`: exact curve identity under
  Bézier-to-Catmull–Rom conversion.
* `Papers.arxiv_2011_08232.catmullRomToBezierEquiv`: bundled `K`-linear equivalence on
  `Fin 4 → V` for `τ ≠ 0`.
* `Papers.arxiv_2011_08232.cubicBezier_concat_C1_of_catmullRom`,
  `Papers.arxiv_2011_08232.cubicBezier_chain_C1_of_catmullRom`: `C¹`-continuity across converted
  joins and chains.
* `Papers.arxiv_2011_08232.not_isUnit_catmullRomToBezierMatrix_zero`,
  `Papers.arxiv_2011_08232.exists_catmullRom_zero_eq_cubicBezier_iff`: zero-tension degeneracy.

## Source correspondence

From `template.tex` (`arXiv:2011.08232v3`, compiled equation numbers):
* Eqs. (6) and (10): `cubicBezier_eq_catmullRom_iff_matrix_eq`,
  `cubicBezierMatrix_mul_catmullRomToBezierMatrix`.
* Eq. (11): `cubicBezierInvMatrix`,
  `cubicBezierInvMatrix_mul_cubicBezierMatrix`, `cubicBezierInvMatrix_mul_catmullRomMatrix`.
* Eq. (12): `catmullRomToBezierMatrix` (with `(2, 2)` entry repaired).
* Eqs. (13)–(15): `catmullRomToBezierPoints`,
  `cubicBezier_catmullRomToBezierPoints` (with `τ / 6` repaired).
* Eq. (16): `bezierToCatmullRomPoints_one_eq`,
  `catmullRom_one_bezierToCatmullRomPoints`.

## Source discrepancies

* Eq. (12) (`template.tex:496`) prints entry `(2, 2)` (0-indexed) of `6 • A` as `0` instead of `6`.
* Eqs. (14)–(15) (`template.tex:538-539, 555-556`) write `1 / (6 * τ)` instead of `τ / 6`, and
  Eqs. (6) and (13)–(16) swap primed (`P'`) and unprimed (`P`) control-point labels.
-/

public section

namespace Papers.arxiv_2011_08232

open scoped Matrix

/-! ### 1. Monomial Power-Basis Uniqueness and Matrix Equation (Eqs. 6, 10) -/

section PowerBasisUniqueness

/-- If a cubic polynomial `∑ i : Fin 4, powerBasisVec t i • u i` vanishes at `t = 0, 1, 2, 3`
over a characteristic-zero field `K`, then all four vector coefficients `u i` are zero. -/
theorem powerBasisVec_sum_eq_zero_of_eval {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {u : Fin 4 → V}
    (h0 : ∑ i : Fin 4, powerBasisVec (0 : K) i • u i = 0)
    (h1 : ∑ i : Fin 4, powerBasisVec (1 : K) i • u i = 0)
    (h2 : ∑ i : Fin 4, powerBasisVec (2 : K) i • u i = 0)
    (h3 : ∑ i : Fin 4, powerBasisVec (3 : K) i • u i = 0) :
    u = 0 :=
  NumericalAnalysis.cubicPowerBasisVec_sum_eq_zero_of_eval h0 h1 h2 h3

/-- Two cubic power-basis expansions agree for all `t : K` if and only if their vector
coefficient tuples are equal. -/
theorem powerBasisVec_sum_eq_iff {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (u v : Fin 4 → V) :
    (∀ t : K, ∑ i : Fin 4, powerBasisVec t i • u i = ∑ i : Fin 4, powerBasisVec t i • v i) ↔
      u = v :=
  NumericalAnalysis.cubicPowerBasisVec_sum_eq_iff u v

/-- Equivalence between pointwise spline conversion `cubicBezier (A *ᵥ P') t = catmullRom τ P' t`
(Eq. 6) and the linear matrix equation `cubicBezierMatrix K * A = catmullRomMatrix K τ` (Eq. 10).
-/
theorem cubicBezier_eq_catmullRom_iff_matrix_eq {K : Type*} [Field K] [CharZero K] (τ : K)
    (A : Matrix (Fin 4) (Fin 4) K) :
    (∀ P' : Fin 4 → K, ∀ t : K, cubicBezier (A *ᵥ P') t = catmullRom τ P' t) ↔
      cubicBezierMatrix K * A = catmullRomMatrix K τ :=
  NumericalAnalysis.cubicBezier_eq_catmullRom_iff_matrix_eq τ A

end PowerBasisUniqueness

/-! ### 2. Inverse of the Cubic Bézier Matrix (Eq. 11) -/

section BezierInverse

/-- Explicit inverse of `cubicBezierMatrix` (Eq. 11). -/
abbrev cubicBezierInvMatrix (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  NumericalAnalysis.cubicBezierInvMatrix K

/-- Definitional unfolding of `cubicBezierInvMatrix`. -/
lemma cubicBezierInvMatrix_def (K : Type*) [Field K] :
    cubicBezierInvMatrix K = Matrix.of fun i j ↦
      if i.1 = 0 then (if j.1 = 0 then 1 else 0)
      else if i.1 = 1 then (if j.1 = 0 then 1 else if j.1 = 1 then (3 : K)⁻¹ else 0)
      else if i.1 = 2 then
        (if j.1 = 0 then 1
        else if j.1 = 1 then 2 * (3 : K)⁻¹
        else if j.1 = 2 then (3 : K)⁻¹
        else 0)
      else 1 :=
  NumericalAnalysis.cubicBezierInvMatrix_def K

/-- Entrywise evaluation of `cubicBezierInvMatrix`. -/
@[grind =]
lemma cubicBezierInvMatrix_apply (K : Type*) [Field K] (i j : Fin 4) :
    cubicBezierInvMatrix K i j =
      if i.1 = 0 then (if j.1 = 0 then 1 else 0)
      else if i.1 = 1 then (if j.1 = 0 then 1 else if j.1 = 1 then (3 : K)⁻¹ else 0)
      else if i.1 = 2 then
        (if j.1 = 0 then 1
        else if j.1 = 1 then 2 * (3 : K)⁻¹
        else if j.1 = 2 then (3 : K)⁻¹
        else 0)
      else 1 :=
  NumericalAnalysis.cubicBezierInvMatrix_apply K i j

/-- Left-inverse identity for `cubicBezierMatrix` (Eq. 11). -/
theorem cubicBezierInvMatrix_mul_cubicBezierMatrix (K : Type*) [Field K] [CharZero K] :
    cubicBezierInvMatrix K * cubicBezierMatrix K = 1 :=
  NumericalAnalysis.cubicBezierInvMatrix_mul_cubicBezierMatrix K

/-- Right-inverse identity for `cubicBezierMatrix`. -/
theorem cubicBezierMatrix_mul_cubicBezierInvMatrix (K : Type*) [Field K] [CharZero K] :
    cubicBezierMatrix K * cubicBezierInvMatrix K = 1 :=
  NumericalAnalysis.cubicBezierMatrix_mul_cubicBezierInvMatrix K

/-- Determinant of the lower-triangular cubic Bézier matrix `cubicBezierMatrix R` is `9`. -/
theorem det_cubicBezierMatrix (R : Type*) [CommRing R] :
    (cubicBezierMatrix R).det = 9 :=
  NumericalAnalysis.det_cubicBezierMatrix R

/-- Invertibility of `cubicBezierMatrix K` over a characteristic-zero field `K`. -/
theorem isUnit_cubicBezierMatrix (K : Type*) [Field K] [CharZero K] :
    IsUnit (cubicBezierMatrix K) :=
  NumericalAnalysis.isUnit_cubicBezierMatrix K

/-- Matrix inverse `(cubicBezierMatrix K)⁻¹` equals `cubicBezierInvMatrix K`. -/
theorem inv_cubicBezierMatrix (K : Type*) [Field K] [CharZero K] :
    (cubicBezierMatrix K)⁻¹ = cubicBezierInvMatrix K :=
  NumericalAnalysis.inv_cubicBezierMatrix K

end BezierInverse

/-! ### 3. Catmull–Rom to Bézier Conversion (Eqs. 12–15) -/

section CatmullRomToBezier

/-- Conversion matrix `A(τ)` from Catmull–Rom control points to cubic Bézier control points
(repaired Eq. 12, with `(2, 2)` entry `1 = 6 / 6` instead of `0`). -/
abbrev catmullRomToBezierMatrix (K : Type*) [Field K] (τ : K) : Matrix (Fin 4) (Fin 4) K :=
  NumericalAnalysis.catmullRomToBezierMatrix K τ

/-- Definitional unfolding of `catmullRomToBezierMatrix`. -/
lemma catmullRomToBezierMatrix_def (K : Type*) [Field K] (τ : K) :
    catmullRomToBezierMatrix K τ = (6 : K)⁻¹ • Matrix.of fun i j ↦
      if i.1 = 0 then (if j.1 = 1 then 6 else 0)
      else if i.1 = 1 then
        (if j.1 = 0 then -τ else if j.1 = 1 then 6 else if j.1 = 2 then τ else 0)
      else if i.1 = 2 then
        (if j.1 = 1 then τ else if j.1 = 2 then 6 else if j.1 = 3 then -τ else 0)
      else (if j.1 = 2 then 6 else 0) :=
  NumericalAnalysis.catmullRomToBezierMatrix_def K τ

/-- Entrywise evaluation of `catmullRomToBezierMatrix`. -/
@[grind =]
lemma catmullRomToBezierMatrix_apply (K : Type*) [Field K] (τ : K) (i j : Fin 4) :
    catmullRomToBezierMatrix K τ i j = (6 : K)⁻¹ *
      if i.1 = 0 then (if j.1 = 1 then 6 else 0)
      else if i.1 = 1 then
        (if j.1 = 0 then -τ else if j.1 = 1 then 6 else if j.1 = 2 then τ else 0)
      else if i.1 = 2 then
        (if j.1 = 1 then τ else if j.1 = 2 then 6 else if j.1 = 3 then -τ else 0)
      else (if j.1 = 2 then 6 else 0) :=
  NumericalAnalysis.catmullRomToBezierMatrix_apply K τ i j

/-- Explicit solution `M_Bez⁻¹ * M'(τ) = A(τ)` (Eq. 11 → repaired Eq. 12). -/
theorem cubicBezierInvMatrix_mul_catmullRomMatrix (K : Type*) [Field K] [CharZero K] (τ : K) :
    cubicBezierInvMatrix K * catmullRomMatrix K τ = catmullRomToBezierMatrix K τ :=
  NumericalAnalysis.cubicBezierInvMatrix_mul_catmullRomMatrix K τ

/-- Matrix equation `M_Bez * A(τ) = M'(τ)` (Eq. 10). -/
theorem cubicBezierMatrix_mul_catmullRomToBezierMatrix (K : Type*) [Field K] [CharZero K] (τ : K) :
    cubicBezierMatrix K * catmullRomToBezierMatrix K τ = catmullRomMatrix K τ :=
  NumericalAnalysis.cubicBezierMatrix_mul_catmullRomToBezierMatrix K τ

/-- Determinant of the conversion matrix `catmullRomToBezierMatrix K τ` is `τ ^ 2 / 36`. -/
theorem det_catmullRomToBezierMatrix (K : Type*) [Field K] [CharZero K] (τ : K) :
    (catmullRomToBezierMatrix K τ).det = τ ^ 2 / 36 :=
  NumericalAnalysis.det_catmullRomToBezierMatrix K τ

/-- Control-point conversion map from Catmull–Rom control points `P' : Fin 4 → V` with tension
`τ` to cubic Bézier control points (repaired Eqs. 14–15, with `τ / 6` in place of `1 / (6 * τ)`).
-/
abbrev catmullRomToBezierPoints {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) : Fin 4 → V :=
  NumericalAnalysis.catmullRomToBezierPoints τ P'

/-- Definitional unfolding of `catmullRomToBezierPoints`. -/
lemma catmullRomToBezierPoints_def {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) :
    catmullRomToBezierPoints τ P' = fun i ↦
      if i.1 = 0 then P' 1
      else if i.1 = 1 then P' 1 + (τ / 6) • (P' 2 - P' 0)
      else if i.1 = 2 then P' 2 - (τ / 6) • (P' 3 - P' 1)
      else P' 2 :=
  NumericalAnalysis.catmullRomToBezierPoints_def τ P'

/-- Entrywise evaluation of `catmullRomToBezierPoints`. -/
@[grind =]
lemma catmullRomToBezierPoints_apply {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) (i : Fin 4) :
    catmullRomToBezierPoints τ P' i =
      if i.1 = 0 then P' 1
      else if i.1 = 1 then P' 1 + (τ / 6) • (P' 2 - P' 0)
      else if i.1 = 2 then P' 2 - (τ / 6) • (P' 3 - P' 1)
      else P' 2 :=
  NumericalAnalysis.catmullRomToBezierPoints_apply τ P' i

/-- Component `0` of `catmullRomToBezierPoints`. -/
lemma catmullRomToBezierPoints_idx0 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) :
    catmullRomToBezierPoints τ P' 0 = P' 1 :=
  NumericalAnalysis.catmullRomToBezierPoints_idx0 τ P'

/-- Component `1` of `catmullRomToBezierPoints`. -/
lemma catmullRomToBezierPoints_idx1 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) :
    catmullRomToBezierPoints τ P' 1 = P' 1 + (τ / 6) • (P' 2 - P' 0) :=
  NumericalAnalysis.catmullRomToBezierPoints_idx1 τ P'

/-- Component `2` of `catmullRomToBezierPoints`. -/
lemma catmullRomToBezierPoints_idx2 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) :
    catmullRomToBezierPoints τ P' 2 = P' 2 - (τ / 6) • (P' 3 - P' 1) :=
  NumericalAnalysis.catmullRomToBezierPoints_idx2 τ P'

/-- Component `3` of `catmullRomToBezierPoints`. -/
lemma catmullRomToBezierPoints_idx3 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) :
    catmullRomToBezierPoints τ P' 3 = P' 2 :=
  NumericalAnalysis.catmullRomToBezierPoints_idx3 τ P'

/-- `catmullRomToBezierPoints` acts entrywise as `catmullRomToBezierMatrix K τ` on any `K`-module
`V`. -/
theorem catmullRomToBezierPoints_eq_matrix_smul {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (τ : K) (P' : Fin 4 → V) (i : Fin 4) :
    catmullRomToBezierPoints τ P' i = ∑ j : Fin 4, catmullRomToBezierMatrix K τ i j • P' j :=
  NumericalAnalysis.catmullRomToBezierPoints_eq_matrix_smul τ P' i

/-- Scalar matrix-vector form `catmullRomToBezierPoints τ P' = catmullRomToBezierMatrix K τ *ᵥ P'`.
-/
theorem catmullRomToBezierPoints_eq_mulVec {K : Type*} [Field K] [CharZero K] (τ : K)
    (P' : Fin 4 → K) :
    catmullRomToBezierPoints τ P' = catmullRomToBezierMatrix K τ *ᵥ P' :=
  NumericalAnalysis.catmullRomToBezierPoints_eq_mulVec τ P'

/-- Main Catmull–Rom-to-Bézier conversion theorem (repaired Eqs. 13–15): for every tension `τ : K`,
every control-point quadruple `P' : Fin 4 → V` in any `K`-module `V`, and every `t : K`, the
cubic Bézier curve on `catmullRomToBezierPoints τ P'` coincides identically with
`catmullRom τ P'`. -/
theorem cubicBezier_catmullRomToBezierPoints {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (τ : K) (P' : Fin 4 → V) (t : K) :
    cubicBezier (catmullRomToBezierPoints τ P') t = catmullRom τ P' t :=
  NumericalAnalysis.cubicBezier_catmullRomToBezierPoints τ P' t

/-- Uniqueness of the converted Bézier control points: if `cubicBezier P t = catmullRom τ P' t`
for all `t : K`, then `P` must equal `catmullRomToBezierPoints τ P'`. -/
theorem eq_catmullRomToBezierPoints_of_cubicBezier_eq_catmullRom {K : Type*} {V : Type*}
    [Field K] [CharZero K] [AddCommGroup V] [Module K V] (τ : K) (P P' : Fin 4 → V)
    (h : ∀ t : K, cubicBezier P t = catmullRom τ P' t) :
    P = catmullRomToBezierPoints τ P' :=
  NumericalAnalysis.eq_catmullRomToBezierPoints_of_cubicBezier_eq_catmullRom τ P P' h

/-- Specialization of `catmullRomToBezierPoints` at zero tension `τ = 0`. -/
theorem catmullRomToBezierPoints_zero_tension {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (P' : Fin 4 → V) :
    catmullRomToBezierPoints (0 : K) P' = ![P' 1, P' 1, P' 2, P' 2] :=
  NumericalAnalysis.catmullRomToBezierPoints_zero_tension P'

/-- Specialization of `catmullRomToBezierPoints` at unit tension `τ = 1`. -/
theorem catmullRomToBezierPoints_one_eq {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (P' : Fin 4 → V) :
    catmullRomToBezierPoints (1 : K) P' =
      ![P' 1, P' 1 + (1 / 6 : K) • (P' 2 - P' 0), P' 2 - (1 / 6 : K) • (P' 3 - P' 1),
        P' 2] :=
  NumericalAnalysis.catmullRomToBezierPoints_one_eq P'

end CatmullRomToBezier

/-! ### 4. Bézier to Catmull–Rom Conversion (Eq. 16 and General `τ ≠ 0`) -/

section BezierToCatmullRom

/-- Inverse conversion matrix `A(τ)⁻¹` from cubic Bézier control points to Catmull–Rom control
points for nonzero tension `τ`. -/
abbrev bezierToCatmullRomMatrix (K : Type*) [Field K] (τ : K) : Matrix (Fin 4) (Fin 4) K :=
  NumericalAnalysis.bezierToCatmullRomMatrix K τ

/-- Definitional unfolding of `bezierToCatmullRomMatrix`. -/
lemma bezierToCatmullRomMatrix_def (K : Type*) [Field K] (τ : K) :
    bezierToCatmullRomMatrix K τ = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 6 / τ | 0, 1 => -(6 / τ) | 0, 3 => 1
      | 1, 0 => (1 : K)
      | 2, 3 => 1
      | 3, 0 => 1     | 3, 2 => -(6 / τ) | 3, 3 => 6 / τ
      | _, _ => 0 :=
  NumericalAnalysis.bezierToCatmullRomMatrix_def K τ

/-- Entrywise evaluation of `bezierToCatmullRomMatrix`. -/
@[grind =]
lemma bezierToCatmullRomMatrix_apply (K : Type*) [Field K] (τ : K) (i j : Fin 4) :
    bezierToCatmullRomMatrix K τ i j = match i.1, j.1 with
      | 0, 0 => 6 / τ | 0, 1 => -(6 / τ) | 0, 3 => 1
      | 1, 0 => (1 : K)
      | 2, 3 => 1
      | 3, 0 => 1     | 3, 2 => -(6 / τ) | 3, 3 => 6 / τ
      | _, _ => 0 :=
  NumericalAnalysis.bezierToCatmullRomMatrix_apply K τ i j

/-- Left-inverse matrix identity `A(τ)⁻¹ * A(τ) = 1` for `τ ≠ 0`. -/
theorem bezierToCatmullRomMatrix_mul_catmullRomToBezierMatrix (K : Type*) [Field K] [CharZero K]
    {τ : K} (hτ : τ ≠ 0) :
    bezierToCatmullRomMatrix K τ * catmullRomToBezierMatrix K τ = 1 :=
  NumericalAnalysis.bezierToCatmullRomMatrix_mul_catmullRomToBezierMatrix K hτ

/-- Right-inverse matrix identity `A(τ) * A(τ)⁻¹ = 1` for `τ ≠ 0`. -/
theorem catmullRomToBezierMatrix_mul_bezierToCatmullRomMatrix (K : Type*) [Field K] [CharZero K]
    {τ : K} (hτ : τ ≠ 0) :
    catmullRomToBezierMatrix K τ * bezierToCatmullRomMatrix K τ = 1 :=
  NumericalAnalysis.catmullRomToBezierMatrix_mul_bezierToCatmullRomMatrix K hτ

/-- Matrix inverse `(catmullRomToBezierMatrix K τ)⁻¹ = bezierToCatmullRomMatrix K τ` for `τ ≠ 0`.
-/
theorem inv_catmullRomToBezierMatrix (K : Type*) [Field K] [CharZero K] {τ : K} (hτ : τ ≠ 0) :
    (catmullRomToBezierMatrix K τ)⁻¹ = bezierToCatmullRomMatrix K τ :=
  NumericalAnalysis.inv_catmullRomToBezierMatrix K hτ

/-- Control-point conversion map from cubic Bézier control points `P : Fin 4 → V` to tension-`τ`
Catmull–Rom control points (Eq. 16 at `τ = 1`, extended to arbitrary nonzero `τ`). -/
abbrev bezierToCatmullRomPoints {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) : Fin 4 → V :=
  NumericalAnalysis.bezierToCatmullRomPoints τ P

/-- Definitional unfolding of `bezierToCatmullRomPoints`. -/
lemma bezierToCatmullRomPoints_def {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) :
    bezierToCatmullRomPoints τ P = fun i ↦
      if i.1 = 0 then P 3 + (6 / τ) • (P 0 - P 1)
      else if i.1 = 1 then P 0
      else if i.1 = 2 then P 3
      else P 0 + (6 / τ) • (P 3 - P 2) :=
  NumericalAnalysis.bezierToCatmullRomPoints_def τ P

/-- Entrywise evaluation of `bezierToCatmullRomPoints`. -/
@[grind =]
lemma bezierToCatmullRomPoints_apply {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) (i : Fin 4) :
    bezierToCatmullRomPoints τ P i =
      if i.1 = 0 then P 3 + (6 / τ) • (P 0 - P 1)
      else if i.1 = 1 then P 0
      else if i.1 = 2 then P 3
      else P 0 + (6 / τ) • (P 3 - P 2) :=
  NumericalAnalysis.bezierToCatmullRomPoints_apply τ P i

/-- Component `0` of `bezierToCatmullRomPoints`. -/
lemma bezierToCatmullRomPoints_idx0 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) :
    bezierToCatmullRomPoints τ P 0 = P 3 + (6 / τ) • (P 0 - P 1) :=
  NumericalAnalysis.bezierToCatmullRomPoints_idx0 τ P

/-- Component `1` of `bezierToCatmullRomPoints`. -/
lemma bezierToCatmullRomPoints_idx1 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) :
    bezierToCatmullRomPoints τ P 1 = P 0 :=
  NumericalAnalysis.bezierToCatmullRomPoints_idx1 τ P

/-- Component `2` of `bezierToCatmullRomPoints`. -/
lemma bezierToCatmullRomPoints_idx2 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) :
    bezierToCatmullRomPoints τ P 2 = P 3 :=
  NumericalAnalysis.bezierToCatmullRomPoints_idx2 τ P

/-- Component `3` of `bezierToCatmullRomPoints`. -/
lemma bezierToCatmullRomPoints_idx3 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) :
    bezierToCatmullRomPoints τ P 3 = P 0 + (6 / τ) • (P 3 - P 2) :=
  NumericalAnalysis.bezierToCatmullRomPoints_idx3 τ P

/-- At unit tension `τ = 1`, `bezierToCatmullRomPoints 1 P` reproduces the explicit Eq. (16)
formula `[P 3 + 6 • (P 0 - P 1), P 0, P 3, P 0 + 6 • (P 3 - P 2)]`. -/
theorem bezierToCatmullRomPoints_one_eq {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (P : Fin 4 → V) :
    bezierToCatmullRomPoints (1 : K) P =
      ![P 3 + (6 : K) • (P 0 - P 1), P 0, P 3, P 0 + (6 : K) • (P 3 - P 2)] :=
  NumericalAnalysis.bezierToCatmullRomPoints_one_eq P

/-- Scalar matrix-vector form `bezierToCatmullRomPoints τ P = bezierToCatmullRomMatrix K τ *ᵥ P`.
-/
theorem bezierToCatmullRomPoints_eq_mulVec {K : Type*} [Field K] (τ : K) (P : Fin 4 → K) :
    bezierToCatmullRomPoints τ P = bezierToCatmullRomMatrix K τ *ᵥ P :=
  NumericalAnalysis.bezierToCatmullRomPoints_eq_mulVec τ P

/-- Left round-trip identity: converting Catmull–Rom control points to Bézier and back recovers
the original control points whenever `τ ≠ 0`. -/
theorem bezierToCatmullRomPoints_catmullRomToBezierPoints {K : Type*} {V : Type*} [Field K]
    [CharZero K] [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0) (P' : Fin 4 → V) :
    bezierToCatmullRomPoints τ (catmullRomToBezierPoints τ P') = P' :=
  NumericalAnalysis.bezierToCatmullRomPoints_catmullRomToBezierPoints hτ P'

/-- Right round-trip identity: converting Bézier control points to Catmull–Rom and back recovers
the original Bézier control points whenever `τ ≠ 0`. -/
theorem catmullRomToBezierPoints_bezierToCatmullRomPoints {K : Type*} {V : Type*} [Field K]
    [CharZero K] [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0) (P : Fin 4 → V) :
    catmullRomToBezierPoints τ (bezierToCatmullRomPoints τ P) = P :=
  NumericalAnalysis.catmullRomToBezierPoints_bezierToCatmullRomPoints hτ P

/-- Main Bézier-to-Catmull–Rom conversion theorem: for every `τ ≠ 0`, every control-point quadruple
`P : Fin 4 → V`, and every `t : K`, the Catmull–Rom spline on `bezierToCatmullRomPoints τ P`
coincides identically with `cubicBezier P`. -/
theorem catmullRom_bezierToCatmullRomPoints {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0) (P : Fin 4 → V) (t : K) :
    catmullRom τ (bezierToCatmullRomPoints τ P) t = cubicBezier P t :=
  NumericalAnalysis.catmullRom_bezierToCatmullRomPoints hτ P t

/-- Specialization of `catmullRom_bezierToCatmullRomPoints` at default unit tension `τ = 1`
(Eq. 16). -/
theorem catmullRom_one_bezierToCatmullRomPoints {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (P : Fin 4 → V) (t : K) :
    catmullRom (1 : K) (bezierToCatmullRomPoints (1 : K) P) t = cubicBezier P t :=
  NumericalAnalysis.catmullRom_one_bezierToCatmullRomPoints P t

/-- Uniqueness of the converted Catmull–Rom control points for `τ ≠ 0`. -/
theorem eq_bezierToCatmullRomPoints_of_catmullRom_eq_cubicBezier {K : Type*} {V : Type*}
    [Field K] [CharZero K] [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0)
    (P' P : Fin 4 → V) (h : ∀ t : K, catmullRom τ P' t = cubicBezier P t) :
    P' = bezierToCatmullRomPoints τ P :=
  NumericalAnalysis.eq_bezierToCatmullRomPoints_of_catmullRom_eq_cubicBezier hτ P' P h

/-- Bundled `K`-linear equivalence `catmullRomToBezierEquiv hτ : (Fin 4 → V) ≃ₗ[K] (Fin 4 → V)`
between Catmull–Rom control-point quadruples and cubic Bézier control-point quadruples for `τ ≠ 0`.
-/
abbrev catmullRomToBezierEquiv {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0) : (Fin 4 → V) ≃ₗ[K] (Fin 4 → V) :=
  NumericalAnalysis.catmullRomToBezierEquiv hτ

/-- Evaluation of `catmullRomToBezierEquiv`. -/
lemma catmullRomToBezierEquiv_apply {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0) (P' : Fin 4 → V) :
    catmullRomToBezierEquiv hτ P' = catmullRomToBezierPoints τ P' :=
  NumericalAnalysis.catmullRomToBezierEquiv_apply hτ P'

/-- Inverse evaluation of `catmullRomToBezierEquiv`. -/
lemma catmullRomToBezierEquiv_symm_apply {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0) (P : Fin 4 → V) :
    (catmullRomToBezierEquiv (V := V) hτ).symm P = bezierToCatmullRomPoints τ P :=
  NumericalAnalysis.catmullRomToBezierEquiv_symm_apply hτ P

end BezierToCatmullRom

/-! ### 5. Tangent Preservation, `C¹` Concatenation, Hermite Uniqueness, and Zero Tension -/

section SmoothnessAndUniqueness

/-- The initial tangent of a converted cubic Bézier curve matches the Catmull–Rom departure tangent
`(τ / 2) • (P' 2 - P' 0)`. -/
theorem hasDerivAt_cubicBezier_catmullRomToBezierPoints_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (τ : ℝ) (P' : Fin 4 → V) :
    HasDerivAt (cubicBezier (catmullRomToBezierPoints τ P')) ((τ / 2) • (P' 2 - P' 0)) (0 : ℝ) :=
  NumericalAnalysis.hasDerivAt_cubicBezier_catmullRomToBezierPoints_zero τ P'

/-- The terminal tangent of a converted cubic Bézier curve matches the Catmull–Rom arrival tangent
`(τ / 2) • (P' 3 - P' 1)`. -/
theorem hasDerivAt_cubicBezier_catmullRomToBezierPoints_one {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (τ : ℝ) (P' : Fin 4 → V) :
    HasDerivAt (cubicBezier (catmullRomToBezierPoints τ P')) ((τ / 2) • (P' 3 - P' 1)) (1 : ℝ) :=
  NumericalAnalysis.hasDerivAt_cubicBezier_catmullRomToBezierPoints_one τ P'

/-- Concatenated cubic Bézier segments converted from five consecutive Catmull–Rom control points
`Q : Fin 5 → V` join with `C¹` continuity at the interior point `Q 2` (Section 4). -/
theorem cubicBezier_concat_C1_of_catmullRom {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : ℝ) (Q : Fin 5 → V) :
    let bez₁ := cubicBezier (catmullRomToBezierPoints τ (fun i : Fin 4 ↦ Q i.castSucc))
    let bez₂ := cubicBezier (catmullRomToBezierPoints τ (fun i : Fin 4 ↦ Q i.succ))
    bez₁ (1 : ℝ) = bez₂ (0 : ℝ) ∧
      ∃ d : V, HasDerivAt bez₁ d (1 : ℝ) ∧ HasDerivAt bez₂ d (0 : ℝ) :=
  NumericalAnalysis.cubicBezier_concat_C1_of_catmullRom τ Q

/-- Global `C¹` continuity across a multi-segment chain of cubic Bézier curves converted from a
Catmull–Rom control chain `Q : Fin (m + 3) → V` (Section 4). -/
theorem cubicBezier_chain_C1_of_catmullRom {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℕ} (τ : ℝ) (Q : Fin (m + 3) → V) (k : ℕ) (hk : k + 1 < m) :
    let bez₁ := cubicBezier (catmullRomToBezierPoints τ
      (catmullRomWindow Q ⟨k, Nat.lt_of_succ_lt hk⟩))
    let bez₂ := cubicBezier (catmullRomToBezierPoints τ
      (catmullRomWindow Q ⟨k + 1, hk⟩))
    bez₁ (1 : ℝ) = Q ⟨k + 2, by omega⟩ ∧
      bez₂ (0 : ℝ) = Q ⟨k + 2, by omega⟩ ∧
      HasDerivAt bez₁ ((τ / 2) • (Q ⟨k + 3, by omega⟩ - Q ⟨k + 1, by omega⟩)) (1 : ℝ) ∧
      HasDerivAt bez₂ ((τ / 2) • (Q ⟨k + 3, by omega⟩ - Q ⟨k + 1, by omega⟩)) (0 : ℝ) :=
  NumericalAnalysis.cubicBezier_chain_C1_of_catmullRom τ Q k hk

/-- Cubic Hermite uniqueness: two cubic Bézier curves agreeing in value and derivative at `t = 0`
and `t = 1` have identical control points and hence agree everywhere (Section 4). -/
theorem eq_of_cubicBezier_endpoint_derivs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P Q : Fin 4 → V} (h0 : cubicBezier P (0 : ℝ) = cubicBezier Q (0 : ℝ))
    (h1 : cubicBezier P (1 : ℝ) = cubicBezier Q (1 : ℝ))
    (hd0 : deriv (cubicBezier P) (0 : ℝ) = deriv (cubicBezier Q) (0 : ℝ))
    (hd1 : deriv (cubicBezier P) (1 : ℝ) = deriv (cubicBezier Q) (1 : ℝ)) :
    P = Q :=
  NumericalAnalysis.eq_of_cubicBezier_endpoint_derivs h0 h1 hd0 hd1

/-- At zero tension `τ = 0`, the conversion matrix `catmullRomToBezierMatrix K 0` is singular. -/
theorem not_isUnit_catmullRomToBezierMatrix_zero (K : Type*) [Field K] :
    ¬ IsUnit (catmullRomToBezierMatrix K 0) :=
  NumericalAnalysis.not_isUnit_catmullRomToBezierMatrix_zero K

/-- Zero-tension representability criterion for `cubicBezier`: a cubic Bézier curve with control
points `P : Fin 4 → V` agrees everywhere with some zero-tension Catmull–Rom spline if and only if
`P 0 = P 1 ∧ P 2 = P 3`. -/
theorem exists_catmullRom_zero_eq_cubicBezier_iff {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (P : Fin 4 → V) :
    (∃ P' : Fin 4 → V, ∀ t : K, catmullRom (0 : K) P' t = cubicBezier P t) ↔
      P 0 = P 1 ∧ P 2 = P 3 :=
  NumericalAnalysis.exists_catmullRom_zero_eq_cubicBezier_iff P

end SmoothnessAndUniqueness

end Papers.arxiv_2011_08232
