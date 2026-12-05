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

public import PaperLib.NumericalAnalysis.Approximation.BezierBlossom.Univariate
public import PaperLib.NumericalAnalysis.Approximation.BezierCurve
public import PaperLib.NumericalAnalysis.Approximation.CatmullRomSpline.Basic
public import PaperLib.NumericalAnalysis.Approximation.CatmullRomSpline.BezierConversion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Ring

/-!
# Cubic Bézier Curves and Catmull–Rom Splines: Definitions and Matrix Forms

This module formalizes the foundational definitions and properties of Bézier curves (general degree
`n` via Bernstein polynomials and de Casteljau's algorithm, with cubic specialization) and
tension-parameterized cubic Catmull–Rom splines from Sections 2 and 3 of:

* Soroosh Tayebi Arasteh and Adam Kalisz, *"Conversion Between Cubic Bezier Curves and
  Catmull–Rom Splines"*, `arXiv:2011.08232v3` (published in *SN Computer Science* 2, 398 (2021)).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
General degree-`n` Bézier curves (`bezierCurve`) and recursive de Casteljau evaluation
(`deCasteljau`) are defined over arbitrary rings and modules, bridged over `ℝ` to
`NumericalAnalysis.bezierEval`, `Bezier.evalCurve`, and `Bezier.blossom`, and specialized to cubic
Bézier curves (`cubicBezier`). The cubic monomial power basis, characteristic matrices, Catmull–Rom
spline segments, and sliding multi-segment control windows are recalled from
`PaperLib.NumericalAnalysis.Approximation.CatmullRomSpline.Basic`, together with multi-segment
interpolation (`catmullRom_chain_interpolates`) and `C¹`-continuity (`catmullRom_chain_C1`).

## Source correspondence

From `template.tex` (`arXiv:2011.08232v3`):
* Eq. (1): `bernsteinPolynomial_eval_eq`, `bezierCurve`,
  `bezierCurve_eq_deCasteljau`, `bezierCurve_zero`, `bezierCurve_one`, `bezierCurve_mem_convexHull`
  (Fig. 1).
* Eq. (2): `cubicBezier`, `cubicBezier_eq_explicit`.
* Eq. (3): `cubicBezierMatrix`, `cubicBezier_eq_matrix`.
* Section 3, Eq. (4), and footnote 6 (Eq. (5)): `catmullRomMatrix`,
  `catmullRom`, `catmullRomMatrix_one`, `catmullRom_zero`, `catmullRom_one`,
  `hasDerivAt_catmullRom_zero`, `hasDerivAt_catmullRom_one`, `catmullRomWindow`,
  `catmullRom_chain_interpolates`, `catmullRom_chain_C1`.

## Source discrepancies

Section 3 (lines 307–310 of `template.tex`) states that higher tension gives shorter endpoint
tangents and that setting tension to `1` yields straight-line segments between control points.
In the parametrization of Eq. (4), straight-line segments between `P' 1` and `P' 2` occur at
`τ = 0` (`catmullRom_zero_tension`, `catmullRom_zero_tension_mem_segment`), whereas `τ = 1` gives
the curved standard Catmull–Rom spline with half-chord endpoint tangents
(`hasDerivAt_catmullRom_zero`, `hasDerivAt_catmullRom_one`), and tangent norms strictly increase
with `τ ≥ 0` (`norm_tangent_catmullRom_lt_of_lt`, `norm_tangent_catmullRom_one_lt_of_lt`).
-/

public section

namespace Papers.arxiv_2011_08232

open scoped Matrix unitInterval

/-! ### 1. Monomial Power Basis -/

section PowerBasis

/-- The cubic monomial power-basis vector `fun i : Fin 4 ↦ t ^ (i : ℕ)`, corresponding to
`[1, t, t^2, t^3]`. -/
abbrev powerBasisVec {R : Type*} [Semiring R] (t : R) : Fin 4 → R :=
  NumericalAnalysis.cubicPowerBasisVec t

/-- Definitional unfolding of `powerBasisVec`. -/
lemma powerBasisVec_def {R : Type*} [Semiring R] (t : R) :
    powerBasisVec t = fun i : Fin 4 ↦ t ^ (i : ℕ) :=
  NumericalAnalysis.cubicPowerBasisVec_def t

/-- Entrywise evaluation of `powerBasisVec`. -/
@[simp, grind =]
lemma powerBasisVec_apply {R : Type*} [Semiring R] (t : R) (i : Fin 4) :
    powerBasisVec t i = t ^ (i : ℕ) :=
  NumericalAnalysis.cubicPowerBasisVec_apply t i

/-- Explicit tuple form `![1, t, t^2, t^3]` of `powerBasisVec`. -/
lemma powerBasisVec_eq_vec {R : Type*} [Semiring R] (t : R) :
    powerBasisVec t = ![1, t, t ^ 2, t ^ 3] :=
  NumericalAnalysis.cubicPowerBasisVec_eq_vec t

end PowerBasis

/-! ### 2. Bézier Curves (Section 2) -/

section CubicBezier

/-- Explicit Bernstein basis polynomial evaluation formula (Eq. 1): for degree `n` and index `i`
(in particular `0 ≤ i ≤ n`),
`(bernsteinPolynomial R n i).eval t = (n.choose i : R) * t ^ i * (1 - t) ^ (n - i)`. -/
theorem bernsteinPolynomial_eval_eq {R : Type*} [CommRing R] (n i : ℕ) (t : R) :
    (bernsteinPolynomial R n i).eval t = (n.choose i : R) * t ^ i * (1 - t) ^ (n - i) := by
  simp [bernsteinPolynomial]

/-- General degree-`n` Bézier curve with `n + 1` control points `P : Fin (n + 1) → V` over a
commutative ring `R`, defined from Mathlib's Bernstein basis `bernsteinPolynomial R n i` (Eq. 1).
-/
@[expose] noncomputable def bezierCurve {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (n : ℕ) (P : Fin (n + 1) → V) (t : R) : V :=
  ∑ i : Fin (n + 1), (bernsteinPolynomial R n i).eval t • P i

/-- Definitional unfolding of `bezierCurve`. -/
lemma bezierCurve_def {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (n : ℕ) (P : Fin (n + 1) → V) :
    bezierCurve n P = fun t ↦ ∑ i : Fin (n + 1), (bernsteinPolynomial R n i).eval t • P i := rfl

/-- Pointwise evaluation of `bezierCurve`. -/
lemma bezierCurve_apply {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (n : ℕ) (P : Fin (n + 1) → V) (t : R) :
    bezierCurve n P t = ∑ i : Fin (n + 1), (bernsteinPolynomial R n i).eval t • P i := rfl

/-- Recursive de Casteljau evaluation of a degree-`n` Bézier curve at parameter `t`
(Section 2, Fig. 1; Section 6). -/
@[expose] def deCasteljau {R : Type*} {V : Type*} [Ring R] [AddCommGroup V] [Module R V] :
    (n : ℕ) → (Fin (n + 1) → V) → R → V
  | 0, P, _ => P 0
  | n + 1, P, t => deCasteljau n (fun i ↦ (1 - t) • P i.castSucc + t • P i.succ) t

/-- Zero-step unfolding of `deCasteljau`. -/
@[simp]
lemma deCasteljau_zero {R : Type*} {V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (P : Fin 1 → V) (t : R) : deCasteljau 0 P t = P 0 := rfl

/-- Inductive step unfolding of `deCasteljau`. -/
@[simp]
lemma deCasteljau_succ {R : Type*} {V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (n : ℕ) (P : Fin (n + 2) → V) (t : R) :
    deCasteljau (n + 1) P t =
      deCasteljau n (fun i ↦ (1 - t) • P i.castSucc + t • P i.succ) t := rfl

private lemma eval_bernstein_succ {R : Type*} [CommRing R] (n k : ℕ) (hk : k ≤ n) (t : R) :
    (bernsteinPolynomial R (n + 1) (k + 1)).eval t =
      t * (bernsteinPolynomial R n k).eval t +
        (1 - t) * (bernsteinPolynomial R n (k + 1)).eval t := by
  by_cases hkn : k = n
  · rw [hkn]
    have hgt : bernsteinPolynomial R n (n + 1) = 0 :=
      bernsteinPolynomial.eq_zero_of_lt R (Nat.lt_succ_self n)
    rw [hgt, Polynomial.eval_zero, mul_zero, add_zero]
    simp only [bernsteinPolynomial_eval_eq, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      pow_zero, mul_one]
    ring
  · have hlt : k + 1 ≤ n := Nat.lt_of_le_of_ne hk hkn
    simp only [bernsteinPolynomial_eval_eq]
    rw [Nat.choose_succ_succ n k]
    push_cast
    have hpow1 : (1 - t) ^ (n - k) = (1 - t) * (1 - t) ^ (n - (k + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have hpow2 : t ^ (k + 1) = t * t ^ k := by ring
    rw [hpow1, hpow2]
    ring

/-- Equivalence between the Bernstein polynomial definition `bezierCurve` and recursive
de Casteljau evaluation `deCasteljau` for every degree `n` (Section 2, Fig. 1). -/
theorem bezierCurve_eq_deCasteljau {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] :
    ∀ (n : ℕ) (P : Fin (n + 1) → V) (t : R), bezierCurve n P t = deCasteljau n P t
  | 0, P, t => by
    simp [bezierCurve_apply, bernsteinPolynomial_eval_eq]
  | n + 1, P, t => by
    rw [deCasteljau_succ, ← bezierCurve_eq_deCasteljau n _ t, bezierCurve_apply, bezierCurve_apply]
    simp_rw [smul_add, Finset.sum_add_distrib, smul_smul]
    have hleft :
        (∑ i : Fin (n + 1), ((bernsteinPolynomial R n i).eval t * (1 - t)) • P i.castSucc) =
          (bernsteinPolynomial R (n + 1) 0).eval t • P 0 +
            ∑ k : Fin n,
              ((1 - t) * (bernsteinPolynomial R n k.succ).eval t) • P k.succ.castSucc := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [Fin.val_zero, bernsteinPolynomial_eval_eq, Nat.choose_zero_right, Nat.cast_one,
          pow_zero, one_mul, Nat.sub_zero]
        congr 1
        ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring_nf
    have hright :
        (∑ i : Fin (n + 1), ((bernsteinPolynomial R n i).eval t * t) • P i.succ) =
          (∑ k : Fin n, (t * (bernsteinPolynomial R n k.castSucc).eval t) • P k.castSucc.succ) +
            (bernsteinPolynomial R (n + 1) (Fin.last (n + 1))).eval t • P (Fin.last (n + 1)) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring_nf
      · simp only [Fin.val_last, bernsteinPolynomial_eval_eq, Nat.choose_self, Nat.cast_one,
          one_mul, Nat.sub_self, pow_zero, mul_one]
        congr 1
        ring
    rw [hleft, hright]
    have htarget :
        (∑ i : Fin (n + 2), (bernsteinPolynomial R (n + 1) i).eval t • P i) =
          (bernsteinPolynomial R (n + 1) 0).eval t • P 0 +
            (∑ k : Fin n,
              (bernsteinPolynomial R (n + 1) k.succ.castSucc).eval t • P k.succ.castSucc) +
            (bernsteinPolynomial R (n + 1) (Fin.last (n + 1))).eval t • P (Fin.last (n + 1)) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, Fin.castSucc_succ, Fin.succ_last, Nat.succ_eq_add_one, add_assoc]
    rw [htarget]
    have hmid :
        (∑ k : Fin n,
          (bernsteinPolynomial R (n + 1) k.succ.castSucc).eval t • P k.succ.castSucc) =
          (∑ k : Fin n,
            ((1 - t) * (bernsteinPolynomial R n k.succ).eval t) • P k.succ.castSucc) +
            (∑ k : Fin n,
              (t * (bernsteinPolynomial R n k.castSucc).eval t) • P k.castSucc.succ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsucc : k.castSucc.succ = k.succ.castSucc := rfl
      rw [hsucc, ← add_smul]
      congr 1
      simpa [add_comm] using eval_bernstein_succ n k.1 (Nat.le_of_lt k.2) t
    rw [hmid]
    abel

/-- Over `ℝ`, `bezierCurve` agrees with `NumericalAnalysis.bezierEval`. -/
theorem bezierCurve_eq_bezierEval {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (P : Fin (n + 1) → V) (t : ℝ) :
    bezierCurve (R := ℝ) n P t = NumericalAnalysis.bezierEval n P t := by
  rw [bezierCurve_apply, NumericalAnalysis.bezierEval_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NumericalAnalysis.bezierBasis_apply, bernsteinPolynomial_eval_eq]

/-- Over `ℝ`, `bezierCurve` agrees with `Bezier.evalCurve`. -/
theorem bezierCurve_eq_evalCurve {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (P : Fin (n + 1) → V) (t : ℝ) :
    bezierCurve (R := ℝ) n P t = Bezier.evalCurve n P t := by
  rw [bezierCurve_apply, Bezier.evalCurve_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Bezier.bernsteinEval_eq_eval_bernsteinPolynomial]

/-- Over `ℝ`, `deCasteljau` agrees with the diagonal of `Bezier.blossom`. -/
theorem deCasteljau_eq_blossom {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (P : Fin (n + 1) → V) (t : ℝ) :
    deCasteljau (R := ℝ) n P t = Bezier.blossom n P (fun _ ↦ t) := by
  rw [← bezierCurve_eq_deCasteljau, bezierCurve_eq_evalCurve, Bezier.blossom_const_eq_evalCurve]

/-- Initial endpoint interpolation for a degree-`n` Bézier curve: `bezierCurve n P 0 = P 0`. -/
@[simp, grind =]
theorem bezierCurve_zero {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (n : ℕ) (P : Fin (n + 1) → V) :
    bezierCurve n P (0 : R) = P 0 := by
  rw [bezierCurve_apply, Fin.sum_univ_succ]
  have hzero : ∀ i : Fin n, (bernsteinPolynomial R n i.succ).eval (0 : R) = 0 := fun i ↦ by
    rw [bernsteinPolynomial_eval_eq]
    simp [pow_succ]
  rw [Finset.sum_eq_zero (fun i _ ↦ by rw [hzero i, zero_smul]), add_zero,
    bernsteinPolynomial_eval_eq]
  simp

/-- Terminal endpoint interpolation for a degree-`n` Bézier curve:
`bezierCurve n P 1 = P (Fin.last n)`. -/
@[simp, grind =]
theorem bezierCurve_one {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (n : ℕ) (P : Fin (n + 1) → V) :
    bezierCurve n P (1 : R) = P (Fin.last n) := by
  rw [bezierCurve_apply, Fin.sum_univ_castSucc]
  have hzero : ∀ i : Fin n, (bernsteinPolynomial R n i.castSucc).eval (1 : R) = 0 := fun i ↦ by
    rw [bernsteinPolynomial_eval_eq]
    simp [sub_self, zero_pow (Nat.sub_ne_zero_of_lt i.isLt)]
  rw [Finset.sum_eq_zero (fun i _ ↦ by rw [hzero i, zero_smul]), zero_add,
    bernsteinPolynomial_eval_eq]
  simp

/-- Convex-hull containment for a degree-`n` real Bézier curve on `[0, 1]`. -/
theorem bezierCurve_mem_convexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (P : Fin (n + 1) → V) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bezierCurve (R := ℝ) n P t ∈ convexHull ℝ (Set.range P) := by
  rw [bezierCurve_eq_evalCurve, Bezier.evalCurve_def]
  exact (convex_convexHull ℝ (Set.range P)).sum_mem
    (fun i _ ↦ Bezier.bernsteinEval_nonneg n i ht0 ht1)
    (Bezier.sum_bernsteinEval n t)
    (fun i _ ↦ subset_convexHull ℝ (Set.range P) ⟨i, rfl⟩)

/-- Explicit linear (two-point) Bézier curve formula (Fig. 1a). -/
theorem bezierCurve_one_eq {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (P : Fin 2 → V) (t : R) :
    bezierCurve 1 P t = (1 - t) • P 0 + t • P 1 := by
  rw [bezierCurve_apply, Fin.sum_univ_two]
  simp [bernsteinPolynomial_eval_eq]

/-- Explicit quadratic (three-point) Bézier curve formula (Fig. 1b). -/
theorem bezierCurve_two_eq {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (P : Fin 3 → V) (t : R) :
    bezierCurve 2 P t = (1 - t) ^ 2 • P 0 + (2 * t * (1 - t)) • P 1 + t ^ 2 • P 2 := by
  rw [bezierCurve_apply, Fin.sum_univ_three]
  simp only [bernsteinPolynomial_eval_eq]
  norm_num

/-- Cubic Bézier curve with control points `P : Fin 4 → V` over a commutative ring `R`, defined
from Mathlib's degree-`3` Bernstein polynomials `bernsteinPolynomial R 3 i`. -/
noncomputable abbrev cubicBezier {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (P : Fin 4 → V) (t : R) : V :=
  NumericalAnalysis.cubicBezier P t

/-- Definitional unfolding of `cubicBezier`. -/
lemma cubicBezier_def {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (P : Fin 4 → V) :
    cubicBezier P = fun t ↦ ∑ i : Fin 4, (bernsteinPolynomial R 3 i).eval t • P i :=
  NumericalAnalysis.cubicBezier_def P

/-- Pointwise evaluation of `cubicBezier`. -/
lemma cubicBezier_apply {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (P : Fin 4 → V) (t : R) :
    cubicBezier P t = ∑ i : Fin 4, (bernsteinPolynomial R 3 i).eval t • P i :=
  NumericalAnalysis.cubicBezier_apply P t

/-- `cubicBezier` is the degree-`3` case of `bezierCurve` (Fig. 1c). -/
theorem cubicBezier_eq_bezierCurve {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (P : Fin 4 → V) (t : R) :
    cubicBezier P t = bezierCurve 3 P t := rfl

/-- Explicit Bernstein-basis expansion of a cubic Bézier curve (Eq. 2). -/
theorem cubicBezier_eq_explicit {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (P : Fin 4 → V) (t : R) :
    cubicBezier P t =
      (1 - t) ^ 3 • P 0 + (3 * t * (1 - t) ^ 2) • P 1 +
        (3 * t ^ 2 * (1 - t)) • P 2 + t ^ 3 • P 3 :=
  NumericalAnalysis.cubicBezier_eq_explicit P t

/-- On the unit interval `I = [0, 1]` over `ℝ`, `cubicBezier` agrees with Mathlib's continuous
Bernstein basis `bernstein 3 i`. -/
theorem cubicBezier_eq_bernstein {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Fin 4 → V) (t : I) :
    cubicBezier P (t : ℝ) = ∑ i : Fin 4, bernstein 3 i t • P i := by
  rw [cubicBezier_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bernstein_apply, bernsteinPolynomial_eval_eq]

/-- Cubic Bézier power-basis matrix `M_Bez` (Eq. 3). -/
abbrev cubicBezierMatrix (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  NumericalAnalysis.cubicBezierMatrix R

/-- Definitional unfolding of `cubicBezierMatrix`. -/
lemma cubicBezierMatrix_def (R : Type*) [Ring R] :
    cubicBezierMatrix R = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 1
      | 1, 0 => -3 | 1, 1 => 3
      | 2, 0 => 3  | 2, 1 => -6 | 2, 2 => 3
      | 3, 0 => -1 | 3, 1 => 3  | 3, 2 => -3 | 3, 3 => 1
      | _, _ => 0 :=
  NumericalAnalysis.cubicBezierMatrix_def R

/-- Entrywise evaluation of `cubicBezierMatrix`. -/
@[grind =]
lemma cubicBezierMatrix_apply (R : Type*) [Ring R] (i j : Fin 4) :
    cubicBezierMatrix R i j = match i.1, j.1 with
      | 0, 0 => 1
      | 1, 0 => -3 | 1, 1 => 3
      | 2, 0 => 3  | 2, 1 => -6 | 2, 2 => 3
      | 3, 0 => -1 | 3, 1 => 3  | 3, 2 => -3 | 3, 3 => 1
      | _, _ => 0 :=
  NumericalAnalysis.cubicBezierMatrix_apply R i j

/-- Equivalence between the Bernstein form and the matrix power-basis form of a cubic Bézier curve
(Eq. 3) in an arbitrary `R`-module `V`. -/
theorem cubicBezier_eq_matrix {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (P : Fin 4 → V) (t : R) :
    cubicBezier P t =
      ∑ i : Fin 4, powerBasisVec t i • (∑ j : Fin 4, cubicBezierMatrix R i j • P j) :=
  NumericalAnalysis.cubicBezier_eq_matrix P t

/-- Scalar/coordinate-wise dot-product matrix form of a cubic Bézier curve (Eq. 3). -/
theorem cubicBezier_eq_dotProduct {R : Type*} [CommRing R] (P : Fin 4 → R) (t : R) :
    cubicBezier P t = dotProduct (powerBasisVec t) (cubicBezierMatrix R *ᵥ P) :=
  NumericalAnalysis.cubicBezier_eq_dotProduct P t

/-- Endpoint interpolation of `cubicBezier` at `t = 0`: the curve starts at `P 0`. -/
@[grind =]
theorem cubicBezier_zero {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (P : Fin 4 → V) : cubicBezier P (0 : R) = P 0 :=
  NumericalAnalysis.cubicBezier_zero P

/-- Endpoint interpolation of `cubicBezier` at `t = 1`: the curve ends at `P 3`. -/
@[grind =]
theorem cubicBezier_one {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (P : Fin 4 → V) : cubicBezier P (1 : R) = P 3 :=
  NumericalAnalysis.cubicBezier_one P

/-- A cubic Bézier curve with constant control points evaluates to that constant point. -/
theorem cubicBezier_const {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (v : V) (t : R) : cubicBezier (fun _ ↦ v) t = v :=
  NumericalAnalysis.cubicBezier_const v t

/-- Convex-hull containment: for `t ∈ [0, 1]`, `cubicBezier P t` lies in the convex hull of its
control points. -/
theorem cubicBezier_mem_convexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Fin 4 → V) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cubicBezier P t ∈ convexHull ℝ (Set.range P) :=
  NumericalAnalysis.cubicBezier_mem_convexHull P ht0 ht1

/-- Explicit derivative of a real-parameter cubic Bézier curve in any real normed space `V`. -/
theorem hasDerivAt_cubicBezier {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Fin 4 → V) (t : ℝ) :
    HasDerivAt (cubicBezier P)
      ((3 * (1 - t) ^ 2) • (P 1 - P 0) + (6 * t * (1 - t)) • (P 2 - P 1) +
        (3 * t ^ 2) • (P 3 - P 2)) t :=
  NumericalAnalysis.hasDerivAt_cubicBezier P t

/-- Initial tangent vector of a cubic Bézier curve at `t = 0`: `3 • (P 1 - P 0)`. -/
theorem hasDerivAt_cubicBezier_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Fin 4 → V) :
    HasDerivAt (cubicBezier P) ((3 : ℝ) • (P 1 - P 0)) (0 : ℝ) :=
  NumericalAnalysis.hasDerivAt_cubicBezier_zero P

/-- Terminal tangent vector of a cubic Bézier curve at `t = 1`: `3 • (P 3 - P 2)`. -/
theorem hasDerivAt_cubicBezier_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Fin 4 → V) :
    HasDerivAt (cubicBezier P) ((3 : ℝ) • (P 3 - P 2)) (1 : ℝ) :=
  NumericalAnalysis.hasDerivAt_cubicBezier_one P

end CubicBezier

/-! ### 3. Cubic Catmull–Rom Splines (Section 3) -/

section CatmullRom

/-- Twice the Catmull–Rom characteristic matrix with tension `τ` over an arbitrary ring `R`. -/
abbrev catmullRomDoubleMatrix (R : Type*) [Ring R] (τ : R) :
    Matrix (Fin 4) (Fin 4) R :=
  NumericalAnalysis.catmullRomDoubleMatrix R τ

/-- Definitional unfolding of `catmullRomDoubleMatrix`. -/
lemma catmullRomDoubleMatrix_def (R : Type*) [Ring R] (τ : R) :
    catmullRomDoubleMatrix R τ = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 1 => 2
      | 1, 0 => -τ    | 1, 2 => τ
      | 2, 0 => 2 * τ | 2, 1 => τ - 6 | 2, 2 => -2 * (τ - 3) | 2, 3 => -τ
      | 3, 0 => -τ    | 3, 1 => 4 - τ | 3, 2 => τ - 4        | 3, 3 => τ
      | _, _ => 0 :=
  NumericalAnalysis.catmullRomDoubleMatrix_def R τ

/-- Entrywise evaluation of `catmullRomDoubleMatrix`. -/
@[grind =]
lemma catmullRomDoubleMatrix_apply (R : Type*) [Ring R] (τ : R) (i j : Fin 4) :
    catmullRomDoubleMatrix R τ i j = match i.1, j.1 with
      | 0, 1 => 2
      | 1, 0 => -τ    | 1, 2 => τ
      | 2, 0 => 2 * τ | 2, 1 => τ - 6 | 2, 2 => -2 * (τ - 3) | 2, 3 => -τ
      | 3, 0 => -τ    | 3, 1 => 4 - τ | 3, 2 => τ - 4        | 3, 3 => τ
      | _, _ => 0 :=
  NumericalAnalysis.catmullRomDoubleMatrix_apply R τ i j

/-- Cubic Catmull–Rom spline matrix `M'(τ)` with tension factor `τ` (Eq. 4). -/
abbrev catmullRomMatrix (K : Type*) [Field K] (τ : K) :
    Matrix (Fin 4) (Fin 4) K :=
  NumericalAnalysis.catmullRomMatrix K τ

/-- Definitional unfolding of `catmullRomMatrix`. -/
lemma catmullRomMatrix_def (K : Type*) [Field K] (τ : K) :
    catmullRomMatrix K τ = (2 : K)⁻¹ • catmullRomDoubleMatrix K τ :=
  NumericalAnalysis.catmullRomMatrix_def K τ

/-- Entrywise evaluation of `catmullRomMatrix`. -/
@[grind =]
lemma catmullRomMatrix_apply (K : Type*) [Field K] (τ : K) (i j : Fin 4) :
    catmullRomMatrix K τ i j = (2 : K)⁻¹ * catmullRomDoubleMatrix K τ i j :=
  NumericalAnalysis.catmullRomMatrix_apply K τ i j

/-- Specialization of `catmullRomMatrix` at unit tension `τ = 1` (Section 3, footnote 6, Eq. 5). -/
theorem catmullRomMatrix_one (K : Type*) [Field K] :
    catmullRomMatrix K 1 = (2 : K)⁻¹ • Matrix.of (fun i j ↦ match i.1, j.1 with
      | 0, 1 => (2 : K)
      | 1, 0 => -1 | 1, 2 => 1
      | 2, 0 => 2  | 2, 1 => -5 | 2, 2 => 4  | 2, 3 => -1
      | 3, 0 => -1 | 3, 1 => 3  | 3, 2 => -3 | 3, 3 => 1
      | _, _ => 0) :=
  NumericalAnalysis.catmullRomMatrix_one K

/-- Cubic Catmull–Rom spline segment with tension `τ` and four control points `P' : Fin 4 → V`
(Eq. 4). -/
abbrev catmullRom {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) (t : K) : V :=
  NumericalAnalysis.catmullRom τ P' t

/-- Definitional unfolding of `catmullRom`. -/
lemma catmullRom_def {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (τ : K) (P' : Fin 4 → V) :
    catmullRom τ P' =
      fun t ↦ ∑ i : Fin 4, powerBasisVec t i • (∑ j : Fin 4, catmullRomMatrix K τ i j • P' j) :=
  NumericalAnalysis.catmullRom_def τ P'

/-- Pointwise evaluation of `catmullRom`. -/
lemma catmullRom_apply {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (τ : K) (P' : Fin 4 → V) (t : K) :
    catmullRom τ P' t =
      ∑ i : Fin 4, powerBasisVec t i • (∑ j : Fin 4, catmullRomMatrix K τ i j • P' j) :=
  NumericalAnalysis.catmullRom_apply τ P' t

/-- Scalar dot-product matrix form of `catmullRom` (Eq. 4). -/
theorem catmullRom_eq_dotProduct {K : Type*} [Field K] (τ : K) (P' : Fin 4 → K)
    (t : K) :
    catmullRom τ P' t = dotProduct (powerBasisVec t) (catmullRomMatrix K τ *ᵥ P') :=
  NumericalAnalysis.catmullRom_eq_dotProduct τ P' t

/-- Explicit cubic polynomial expansion of `catmullRom τ P' t`. -/
theorem catmullRom_eq_explicit {K : Type*} {V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) (t : K) :
    catmullRom τ P' t =
      P' 1 +
      ((t * τ / 2) • (P' 2 - P' 0)) +
      (t ^ 2 • (τ • P' 0 + ((τ - 6) / 2) • P' 1 + (3 - τ) • P' 2 - (τ / 2) • P' 3)) +
      (t ^ 3 • ((-(τ / 2)) • P' 0 + ((4 - τ) / 2) • P' 1 + ((τ - 4) / 2) • P' 2 +
        (τ / 2) • P' 3)) :=
  NumericalAnalysis.catmullRom_eq_explicit τ P' t

/-- Endpoint interpolation at `t = 0`: `catmullRom τ P' 0 = P' 1` (Section 3). -/
@[grind =]
theorem catmullRom_zero {K : Type*} {V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) : catmullRom τ P' 0 = P' 1 :=
  NumericalAnalysis.catmullRom_zero τ P'

/-- Endpoint interpolation at `t = 1`: `catmullRom τ P' 1 = P' 2` (Section 3). -/
@[grind =]
theorem catmullRom_one {K : Type*} {V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) : catmullRom τ P' 1 = P' 2 :=
  NumericalAnalysis.catmullRom_one τ P'

/-- At zero tension `τ = 0`, `catmullRom 0 P' t` lies on the straight line through `P' 1` and
`P' 2`, and equals `P' 1 + (3 * t ^ 2 - 2 * t ^ 3) • (P' 2 - P' 1)` (repaired claim for
Section 3, line 310). -/
theorem catmullRom_zero_tension {K : Type*} {V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (P' : Fin 4 → V) (t : K) :
    catmullRom 0 P' t = P' 1 + (3 * t ^ 2 - 2 * t ^ 3) • (P' 2 - P' 1) :=
  NumericalAnalysis.catmullRom_zero_tension P' t

/-- At zero tension `τ = 0`, for `t ∈ [0, 1]`, the real Catmull–Rom curve `catmullRom 0 P' t`
lies in the closed line segment `[P' 1, P' 2]` (repaired claim for Section 3, line 310). -/
theorem catmullRom_zero_tension_mem_segment {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P' : Fin 4 → V) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    catmullRom (0 : ℝ) P' t ∈ segment ℝ (P' 1) (P' 2) :=
  NumericalAnalysis.catmullRom_zero_tension_mem_segment P' ht0 ht1

/-- Constant control points produce a constant Catmull–Rom spline. -/
theorem catmullRom_const {K : Type*} {V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (τ : K) (v : V) (t : K) : catmullRom τ (fun _ ↦ v) t = v :=
  NumericalAnalysis.catmullRom_const τ v t

/-- Derivative of a real-parameter Catmull–Rom spline at arbitrary `t : ℝ`. -/
theorem hasDerivAt_catmullRom {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : ℝ) (P' : Fin 4 → V) (t : ℝ) :
    HasDerivAt (catmullRom τ P')
      ((τ / 2) • (P' 2 - P' 0) +
        (2 * t) • (τ • P' 0 + ((τ - 6) / 2) • P' 1 + (3 - τ) • P' 2 - (τ / 2) • P' 3) +
        (3 * t ^ 2) • ((-(τ / 2)) • P' 0 + ((4 - τ) / 2) • P' 1 + ((τ - 4) / 2) • P' 2 +
          (τ / 2) • P' 3)) t :=
  NumericalAnalysis.hasDerivAt_catmullRom τ P' t

/-- Departure tangent of `catmullRom τ P'` at `t = 0`: `(τ / 2) • (P' 2 - P' 0)`. -/
theorem hasDerivAt_catmullRom_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : ℝ) (P' : Fin 4 → V) :
    HasDerivAt (catmullRom τ P') ((τ / 2) • (P' 2 - P' 0)) (0 : ℝ) :=
  NumericalAnalysis.hasDerivAt_catmullRom_zero τ P'

/-- Arrival tangent of `catmullRom τ P'` at `t = 1`: `(τ / 2) • (P' 3 - P' 1)`. -/
theorem hasDerivAt_catmullRom_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : ℝ) (P' : Fin 4 → V) :
    HasDerivAt (catmullRom τ P') ((τ / 2) • (P' 3 - P' 1)) (1 : ℝ) :=
  NumericalAnalysis.hasDerivAt_catmullRom_one τ P'

/-- For unit tension `τ = 1`, the Catmull–Rom curve arrives and departs with tangents equal to
half the chord between the two adjacent points (Section 3, line 311). -/
theorem catmullRom_one_tangents {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P' : Fin 4 → V) :
    HasDerivAt (catmullRom (1 : ℝ) P') ((1 / 2 : ℝ) • (P' 2 - P' 0)) (0 : ℝ) ∧
    HasDerivAt (catmullRom (1 : ℝ) P') ((1 / 2 : ℝ) • (P' 3 - P' 1)) (1 : ℝ) :=
  NumericalAnalysis.catmullRom_one_tangents P'

/-- In the Eq. (4) parametrization, the departure tangent norm `‖deriv (catmullRom τ P') 0‖`
grows strictly with `τ ≥ 0` whenever `P' 2 ≠ P' 0` (clarifying Section 3, line 307). -/
theorem norm_tangent_catmullRom_lt_of_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ < τ₂) {P' : Fin 4 → V} (hP : P' 2 ≠ P' 0) :
    ‖deriv (catmullRom τ₁ P') (0 : ℝ)‖ < ‖deriv (catmullRom τ₂ P') (0 : ℝ)‖ :=
  NumericalAnalysis.norm_tangent_catmullRom_lt_of_lt hτ₁ hτ hP

/-- In the Eq. (4) parametrization, the arrival tangent norm `‖deriv (catmullRom τ P') 1‖` grows
strictly with `τ ≥ 0` whenever `P' 3 ≠ P' 1` (clarifying Section 3, line 307). -/
theorem norm_tangent_catmullRom_one_lt_of_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ < τ₂) {P' : Fin 4 → V} (hP : P' 3 ≠ P' 1) :
    ‖deriv (catmullRom τ₁ P') (1 : ℝ)‖ < ‖deriv (catmullRom τ₂ P') (1 : ℝ)‖ :=
  NumericalAnalysis.norm_tangent_catmullRom_one_lt_of_lt hτ₁ hτ hP

/-- `C¹`-continuity of concatenated Catmull–Rom segments: adjacent segments defined on five
consecutive control points `Q : Fin 5 → V` match in both position and tangent vector at the
shared interior point `Q 2`. -/
theorem catmullRom_concat_C1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : ℝ) (Q : Fin 5 → V) :
    let seg₁ := catmullRom τ (fun i : Fin 4 ↦ Q i.castSucc)
    let seg₂ := catmullRom τ (fun i : Fin 4 ↦ Q i.succ)
    seg₁ (1 : ℝ) = seg₂ (0 : ℝ) ∧
      ∃ d : V, HasDerivAt seg₁ d (1 : ℝ) ∧ HasDerivAt seg₂ d (0 : ℝ) :=
  NumericalAnalysis.catmullRom_concat_C1 τ Q

/-- Sliding four-point control window `i ↦ Q (k + i)` extracting the local stencil of segment `k`
from a chain `Q : Fin (m + 3) → V` of `m + 3` control points (Section 3). -/
abbrev catmullRomWindow {V : Type*} {m : ℕ} (Q : Fin (m + 3) → V) (k : Fin m) :
    Fin 4 → V :=
  NumericalAnalysis.catmullRomWindow Q k

/-- Definitional unfolding of `catmullRomWindow`. -/
lemma catmullRomWindow_def {V : Type*} {m : ℕ} (Q : Fin (m + 3) → V) (k : Fin m) :
    catmullRomWindow Q k = fun i : Fin 4 ↦ Q ⟨k.1 + i.1, by omega⟩ :=
  NumericalAnalysis.catmullRomWindow_def Q k

/-- Entrywise evaluation of `catmullRomWindow`. -/
@[simp, grind =]
lemma catmullRomWindow_apply {V : Type*} {m : ℕ} (Q : Fin (m + 3) → V) (k : Fin m)
    (i : Fin 4) :
    catmullRomWindow Q k i = Q ⟨k.1 + i.1, by omega⟩ :=
  NumericalAnalysis.catmullRomWindow_apply Q k i

/-- Multi-segment Catmull–Rom spline interpolation: segment `k` of a chain `Q : Fin (m + 3) → V`
interpolates `Q (k + 1)` at `t = 0` and `Q (k + 2)` at `t = 1` (Section 3). -/
theorem catmullRom_chain_interpolates {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {m : ℕ} (τ : K) (Q : Fin (m + 3) → V) (k : Fin m) :
    catmullRom τ (catmullRomWindow Q k) (0 : K) = Q ⟨k.1 + 1, by omega⟩ ∧
      catmullRom τ (catmullRomWindow Q k) (1 : K) = Q ⟨k.1 + 2, by omega⟩ := by
  simp

/-- Global `C¹`-smoothness across a multi-segment Catmull–Rom spline chain: for any `m : ℕ`,
`τ : ℝ`, `Q : Fin (m + 3) → V`, and `k : ℕ` with `k + 1 < m`, segment `k` at `t = 1` and segment
`k + 1` at `t = 0` match in position `Q (k + 2)` and derivative
`(τ / 2) • (Q (k + 3) - Q (k + 1))` (Section 3). -/
theorem catmullRom_chain_C1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℕ} (τ : ℝ) (Q : Fin (m + 3) → V) (k : ℕ) (hk : k + 1 < m) :
    let seg₁ := catmullRom τ (catmullRomWindow Q ⟨k, Nat.lt_of_succ_lt hk⟩)
    let seg₂ := catmullRom τ (catmullRomWindow Q ⟨k + 1, hk⟩)
    seg₁ (1 : ℝ) = Q ⟨k + 2, by omega⟩ ∧
      seg₂ (0 : ℝ) = Q ⟨k + 2, by omega⟩ ∧
      HasDerivAt seg₁ ((τ / 2) • (Q ⟨k + 3, by omega⟩ - Q ⟨k + 1, by omega⟩)) (1 : ℝ) ∧
      HasDerivAt seg₂ ((τ / 2) • (Q ⟨k + 3, by omega⟩ - Q ⟨k + 1, by omega⟩)) (0 : ℝ) :=
  NumericalAnalysis.catmullRom_chain_C1 τ Q k hk

end CatmullRom

end Papers.arxiv_2011_08232
