module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pedro Felzenszwalb, Caroline Klivans, and
Alice Paul, "Iterated Linear Optimization", arXiv:2012.02213 (v1),
https://arxiv.org/abs/2012.02213v1. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.Conic.Elliptope.Vertices
public import Papers.arxiv_2012_02213.IteratedOpt

import PaperLib.Optimization.Conic.SemidefiniteCone
import Papers.arxiv_2012_02213.ElliptopeFixedPoints

/-!
# Higher-Dimensional Fixed-Point Families and Finiteness of Regular Fixed Points in Elliptopes

This module formalizes the one-parameter curve of fixed points in the four-dimensional elliptope
(extending to infinitely many fixed points in all dimensions `n ≥ 4`) and the ternary-kernel
reconstruction and finiteness theorem for regular extreme fixed points of iterated linear
optimization on `Matrix.SymmFrobenius.elliptope n`:

1. **One-parameter fixed-point curve in `elliptope 4` and infinitude for `4 ≤ n`**:
   `l4FixedPtCurve` embeds `Set.Icc (-1 : ℝ) 1` (and `Set.Ioo (-1 : ℝ) 1`) injectively into fixed
   points of `elliptope 4` satisfying `X(c) = (1 / 2) • X(c) ^ 2`, implying infinitely many fixed
   points in `elliptope n` for every `n ≥ 4` via block-diagonal identity padding.
2. **Ternary-kernel characterization and finiteness of regular fixed points in `elliptope n`**:
   every corank-one fixed point of `elliptope n` equals `ternaryKernelMatrix w` for a ternary kernel
   generator `w : Fin n → ℝ` (`w i ∈ {0, 1, -1}`) with `p ≥ 2` nonzero coordinates, proving
   finiteness of corank-one fixed points and regular extreme fixed points in every dimension `n`.

## Main declarations

* `Papers.arxiv_2012_02213.l4FixedPtCurve`, `Papers.arxiv_2012_02213.l4FixedPtCurve_injective`,
  `Papers.arxiv_2012_02213.toMatrix_l4FixedPtCurve_sq`,
  `Papers.arxiv_2012_02213.toMatrix_l4FixedPtCurve_eq_half_sq`,
  `Papers.arxiv_2012_02213.l4FixedPtCurve_mem_elliptope`,
  `Papers.arxiv_2012_02213.l4FixedPtCurve_mem_elliptope_of_mem_Ioo`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_elliptope_l4FixedPtCurve`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_elliptope_l4FixedPtCurve_of_mem_Ioo`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_elliptope_l4FixedPtCurve_iff`,
  `Papers.arxiv_2012_02213.infinite_isLinOptFixedPt_elliptope_four`,
  `Papers.arxiv_2012_02213.infinite_isLinOptFixedPt_elliptope_of_four_le`.
* `Papers.arxiv_2012_02213.ternaryKernelMatrix`,
  `Papers.arxiv_2012_02213.ternaryKernelMatrix_mem_elliptope`,
  `Papers.arxiv_2012_02213.ker_ternaryKernelMatrix_eq_span`,
  `Papers.arxiv_2012_02213.finrank_ker_ternaryKernelMatrix`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_elliptope_ternaryKernelMatrix`,
  `Papers.arxiv_2012_02213.exists_ternary_ker_of_corank_one_isLinOptFixedPt`,
  `Papers.arxiv_2012_02213.corank_one_and_isLinOptFixedPt_elliptope_iff`,
  `Papers.arxiv_2012_02213.finite_corank_one_and_isLinOptFixedPt_elliptope`,
  `Papers.arxiv_2012_02213.finite_isRegularExtremePt_and_isLinOptFixedPt_elliptope`.

## Source correspondence

Corresponds to `iteration.tex` (`arXiv:2012.02213v1`),
Subsection 4.2:
*  and infinitude for `n ≥ 4` (lines 760–776):
  `l4FixedPtCurve`, `l4FixedPtCurve_injective`, `toMatrix_l4FixedPtCurve_sq`,
  `toMatrix_l4FixedPtCurve_eq_half_sq`, `l4FixedPtCurve_mem_elliptope`,
  `l4FixedPtCurve_mem_elliptope_of_mem_Ioo`, `isLinOptFixedPt_elliptope_l4FixedPtCurve`,
  `isLinOptFixedPt_elliptope_l4FixedPtCurve_of_mem_Ioo`,
  `isLinOptFixedPt_elliptope_l4FixedPtCurve_iff`,
  `infinite_isLinOptFixedPt_elliptope_four`, `infinite_isLinOptFixedPt_elliptope_of_four_le`.
* Regular fixed-point finiteness lemma (lines 778–811):
  `ternaryKernelMatrix`, `ternaryKernelMatrix_mem_elliptope`,
  `ker_ternaryKernelMatrix_eq_span`, `finrank_ker_ternaryKernelMatrix`,
  `isLinOptFixedPt_elliptope_ternaryKernelMatrix`,
  `exists_ternary_ker_of_corank_one_isLinOptFixedPt`,
  `corank_one_and_isLinOptFixedPt_elliptope_iff`,
  `finite_corank_one_and_isLinOptFixedPt_elliptope`,
  `finite_isRegularExtremePt_and_isLinOptFixedPt_elliptope`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2012_02213

open Optimization Matrix.SymmFrobenius
open scoped Matrix

/-! ### 1. Infinite family of fixed points in `elliptope 4` and infinitude for `4 ≤ n` -/

section ElliptopeFourAndHigher

/-- One-parameter symmetric `4 × 4` matrix curve `X(c)` with unit diagonal,
`-√(1 - c ^ 2)` at `(0, 1), (1, 0), (2, 3), (3, 2)`, `c` at `(0, 3), (3, 0)`, `-c` at
`(1, 2), (2, 1)`, and `0` elsewhere. -/
noncomputable def l4FixedPtCurve (c : ℝ) : Matrix.SymmFrobenius (Fin 4) :=
  ofIsSymm
    (Matrix.of fun i j : Fin 4 ↦
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
        -Real.sqrt (1 - c ^ 2)
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then c
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -c
      else 0)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)

/-- Definitional unfolding of `Papers.arxiv_2012_02213.l4FixedPtCurve`. -/
theorem l4FixedPtCurve_def (c : ℝ) :
    l4FixedPtCurve c =
      ofIsSymm
        (Matrix.of fun i j : Fin 4 ↦
          if i = j then 1
          else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
            -Real.sqrt (1 - c ^ 2)
          else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then c
          else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -c
          else 0)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp) :=
  rfl

@[simp, grind =]
theorem toMatrix_l4FixedPtCurve_apply (c : ℝ) (i j : Fin 4) :
    (l4FixedPtCurve c).toMatrix i j =
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
        -Real.sqrt (1 - c ^ 2)
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then c
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -c
      else 0 :=
  rfl

/-- `Papers.arxiv_2012_02213.l4FixedPtCurve` is injective on `ℝ` (witnessed by entry `(0, 3)`). -/
theorem l4FixedPtCurve_injective : Function.Injective l4FixedPtCurve :=
  fun _ _ h ↦ by simpa using congrFun₂ (congrArg toMatrix h) 0 3

/-- For every `c ∈ Set.Icc (-1 : ℝ) 1`, `(l4FixedPtCurve c).toMatrix ^ 2 =
(2 : ℝ) • (l4FixedPtCurve c).toMatrix`. -/
theorem toMatrix_l4FixedPtCurve_sq {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    (l4FixedPtCurve c).toMatrix ^ 2 = (2 : ℝ) • (l4FixedPtCurve c).toMatrix := by
  have h1 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hmul : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 := Real.mul_self_sqrt h1
  rw [sq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [hmul] <;> ring

/-- For every `c ∈ Set.Icc (-1 : ℝ) 1`, `(l4FixedPtCurve c).toMatrix =
(1 / 2 : ℝ) • (l4FixedPtCurve c).toMatrix ^ 2`. -/
theorem toMatrix_l4FixedPtCurve_eq_half_sq {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    (l4FixedPtCurve c).toMatrix = (1 / 2 : ℝ) • (l4FixedPtCurve c).toMatrix ^ 2 := by
  rw [toMatrix_l4FixedPtCurve_sq hc, smul_smul]
  norm_num

/-- For every `c ∈ Set.Icc (-1 : ℝ) 1`, `l4FixedPtCurve c` belongs to `elliptope 4`. -/
theorem l4FixedPtCurve_mem_elliptope {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    l4FixedPtCurve c ∈ elliptope 4 := by
  rw [mem_elliptope_iff_posSemidef_and_isStandardized]
  refine ⟨?_, fun _ ↦ by simp⟩
  have hprod : (l4FixedPtCurve c).toMatrix ^ 2 =
      (l4FixedPtCurve c).toMatrixᴴ * (l4FixedPtCurve c).toMatrix := by
    rw [sq, (l4FixedPtCurve c).conjTranspose_toMatrix]
  rw [toMatrix_l4FixedPtCurve_eq_half_sq hc, hprod]
  exact (Matrix.posSemidef_conjTranspose_mul_self (l4FixedPtCurve c).toMatrix).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- For every `c ∈ Set.Ioo (-1 : ℝ) 1`, `l4FixedPtCurve c` belongs to `elliptope 4`. -/
theorem l4FixedPtCurve_mem_elliptope_of_mem_Ioo {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    l4FixedPtCurve c ∈ elliptope 4 :=
  l4FixedPtCurve_mem_elliptope (Set.Ioo_subset_Icc_self hc)

/-- For every `c ∈ Set.Icc (-1 : ℝ) 1`, `l4FixedPtCurve c` is a fixed point of iterated linear
optimization on `elliptope 4`. -/
theorem isLinOptFixedPt_elliptope_l4FixedPtCurve {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    IsLinOptFixedPt (elliptope 4) (l4FixedPtCurve c) := by
  rw [isLinOptFixedPt_elliptope_iff_exists_sq_eq_diagonal_mul (l4FixedPtCurve_mem_elliptope hc)]
  refine ⟨fun _ ↦ 2, ?_⟩
  rw [toMatrix_l4FixedPtCurve_sq hc]
  ext i j; simp [Matrix.diagonal_mul]

/-- For every `c ∈ Set.Ioo (-1 : ℝ) 1`, `l4FixedPtCurve c` is a fixed point of iterated linear
optimization on `elliptope 4`. -/
theorem isLinOptFixedPt_elliptope_l4FixedPtCurve_of_mem_Ioo {c : ℝ}
    (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    IsLinOptFixedPt (elliptope 4) (l4FixedPtCurve c) :=
  isLinOptFixedPt_elliptope_l4FixedPtCurve (Set.Ioo_subset_Icc_self hc)

/-- Exact domain characterization for `l4FixedPtCurve`: `l4FixedPtCurve c` is a fixed point of
`elliptope 4` if and only if `c ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem isLinOptFixedPt_elliptope_l4FixedPtCurve_iff {c : ℝ} :
    IsLinOptFixedPt (elliptope 4) (l4FixedPtCurve c) ↔ c ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨fun hfp ↦ ?_, isLinOptFixedPt_elliptope_l4FixedPtCurve⟩
  simpa [abs_le] using abs_toMatrix_apply_le_one_of_mem_elliptope hfp.mem 0 3

/-- The set of fixed points of iterated linear optimization on `elliptope 4` is infinite. -/
theorem infinite_isLinOptFixedPt_elliptope_four :
    {X : Matrix.SymmFrobenius (Fin 4) | IsLinOptFixedPt (elliptope 4) X}.Infinite := by
  let f : ℕ → Matrix.SymmFrobenius (Fin 4) := fun k ↦ l4FixedPtCurve (1 / ((k : ℝ) + 2))
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
    have hinv := (div_eq_div_iff ha.ne' hb.ne').mp (l4FixedPtCurve_injective hab)
    exact Nat.cast_injective (by linarith : (a : ℝ) = b)
  refine Set.infinite_of_injective_forall_mem hf_inj fun k ↦
    isLinOptFixedPt_elliptope_l4FixedPtCurve_of_mem_Ioo ⟨?_, ?_⟩
  · have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  · rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private def padFour (m : ℕ) (X : Matrix.SymmFrobenius (Fin 4)) :
    Matrix.SymmFrobenius (Fin (4 + m)) :=
  ofIsSymm (Matrix.blockDiagOne m X.toMatrix)
    ((X.isSymm_toMatrix.fromBlocks Matrix.transpose_zero Matrix.isSymm_one).submatrix
      finSumFinEquiv.symm)

private lemma padFour_injective (m : ℕ) : Function.Injective (padFour m) := fun X Y h ↦ by
  apply toMatrix_injective
  rw [← Matrix.blockDiagOne_submatrix_castAdd (m := m) X.toMatrix,
    ← Matrix.blockDiagOne_submatrix_castAdd (m := m) Y.toMatrix]
  exact congrArg (fun M : Matrix (Fin (4 + m)) (Fin (4 + m)) ℝ ↦
    M.submatrix (Fin.castAdd m) (Fin.castAdd m)) (congrArg toMatrix h)

private lemma isLinOptFixedPt_padFour (m : ℕ) {X : Matrix.SymmFrobenius (Fin 4)}
    (hfp : IsLinOptFixedPt (elliptope 4) X) :
    IsLinOptFixedPt (elliptope (4 + m)) (padFour m X) := by
  have hmem : padFour m X ∈ elliptope (4 + m) := Matrix.blockDiagOne_mem_elliptope hfp.mem
  obtain ⟨d, hsq⟩ := (isLinOptFixedPt_elliptope_iff_exists_sq_eq_diagonal_mul hfp.mem).mp hfp
  rw [isLinOptFixedPt_elliptope_iff_exists_sq_eq_diagonal_mul hmem]
  let e := finSumFinEquiv (m := 4) (n := m)
  refine ⟨Sum.elim d (fun _ ↦ 1) ∘ e.symm, ?_⟩
  ext i j
  obtain ⟨u, rfl⟩ := e.surjective i
  obtain ⟨v, rfl⟩ := e.surjective j
  rw [sq, Matrix.mul_apply, Matrix.diagonal_mul, Function.comp_apply, e.symm_apply_apply,
    ← Equiv.sum_comp e, Fintype.sum_sum_type]
  change (∑ a : Fin 4, Matrix.blockDiagOne m X.toMatrix (e u) (Fin.castAdd m a) *
      Matrix.blockDiagOne m X.toMatrix (Fin.castAdd m a) (e v)) +
    (∑ b : Fin m, Matrix.blockDiagOne m X.toMatrix (e u) (Fin.natAdd 4 b) *
      Matrix.blockDiagOne m X.toMatrix (Fin.natAdd 4 b) (e v)) =
    Sum.elim d (fun _ ↦ 1) u * Matrix.blockDiagOne m X.toMatrix (e u) (e v)
  rcases u with a | a <;> rcases v with b | b
  · change (∑ c : Fin 4, Matrix.blockDiagOne m X.toMatrix (Fin.castAdd m a) (Fin.castAdd m c) *
        Matrix.blockDiagOne m X.toMatrix (Fin.castAdd m c) (Fin.castAdd m b)) +
      (∑ c : Fin m, Matrix.blockDiagOne m X.toMatrix (Fin.castAdd m a) (Fin.natAdd 4 c) *
        Matrix.blockDiagOne m X.toMatrix (Fin.natAdd 4 c) (Fin.castAdd m b)) =
      d a * Matrix.blockDiagOne m X.toMatrix (Fin.castAdd m a) (Fin.castAdd m b)
    simp only [Matrix.blockDiagOne_apply_castAdd_castAdd,
      Matrix.blockDiagOne_apply_castAdd_natAdd, zero_mul, Finset.sum_const_zero, add_zero]
    have hab := congrFun₂ hsq a b
    rwa [sq, Matrix.mul_apply, Matrix.diagonal_mul] at hab
  · change (∑ c : Fin 4, Matrix.blockDiagOne m X.toMatrix (Fin.castAdd m a) (Fin.castAdd m c) *
        Matrix.blockDiagOne m X.toMatrix (Fin.castAdd m c) (Fin.natAdd 4 b)) +
      (∑ c : Fin m, Matrix.blockDiagOne m X.toMatrix (Fin.castAdd m a) (Fin.natAdd 4 c) *
        Matrix.blockDiagOne m X.toMatrix (Fin.natAdd 4 c) (Fin.natAdd 4 b)) =
      d a * Matrix.blockDiagOne m X.toMatrix (Fin.castAdd m a) (Fin.natAdd 4 b)
    simp
  · change (∑ c : Fin 4, Matrix.blockDiagOne m X.toMatrix (Fin.natAdd 4 a) (Fin.castAdd m c) *
        Matrix.blockDiagOne m X.toMatrix (Fin.castAdd m c) (Fin.castAdd m b)) +
      (∑ c : Fin m, Matrix.blockDiagOne m X.toMatrix (Fin.natAdd 4 a) (Fin.natAdd 4 c) *
        Matrix.blockDiagOne m X.toMatrix (Fin.natAdd 4 c) (Fin.castAdd m b)) =
      1 * Matrix.blockDiagOne m X.toMatrix (Fin.natAdd 4 a) (Fin.castAdd m b)
    simp
  · change (∑ c : Fin 4, Matrix.blockDiagOne m X.toMatrix (Fin.natAdd 4 a) (Fin.castAdd m c) *
        Matrix.blockDiagOne m X.toMatrix (Fin.castAdd m c) (Fin.natAdd 4 b)) +
      (∑ c : Fin m, Matrix.blockDiagOne m X.toMatrix (Fin.natAdd 4 a) (Fin.natAdd 4 c) *
        Matrix.blockDiagOne m X.toMatrix (Fin.natAdd 4 c) (Fin.natAdd 4 b)) =
      1 * Matrix.blockDiagOne m X.toMatrix (Fin.natAdd 4 a) (Fin.natAdd 4 b)
    simp only [Matrix.blockDiagOne_apply_natAdd_castAdd, zero_mul, Finset.sum_const_zero, zero_add,
      Matrix.blockDiagOne_apply_natAdd_natAdd, one_mul, ← Matrix.mul_apply]

/-- For every dimension `n ≥ 4`, the set of fixed points of iterated linear optimization on
`elliptope n` is infinite. -/
theorem infinite_isLinOptFixedPt_elliptope_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    {X : Matrix.SymmFrobenius (Fin n) | IsLinOptFixedPt (elliptope n) X}.Infinite := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine (infinite_isLinOptFixedPt_elliptope_four.image (padFour_injective m).injOn).mono ?_
  rintro _ ⟨X, hX, rfl⟩
  exact isLinOptFixedPt_padFour m hX

end ElliptopeFourAndHigher

/-! ### 2. Ternary-kernel characterization and finiteness of regular fixed points in `elliptope n`
-/

section RegularFixedPointsFinite

/-- Symmetric `n × n` matrix reconstructed from a vector `w : Fin n → ℝ`, with `1` on the diagonal
and `-(((Finset.univ.filter fun k ↦ w k ≠ 0).card : ℝ) - 1)⁻¹ * (w i * w j)` off the diagonal. -/
noncomputable def ternaryKernelMatrix {n : ℕ} (w : Fin n → ℝ) : Matrix.SymmFrobenius (Fin n) :=
  ofIsSymm
    (Matrix.of fun i j : Fin n ↦
      if i = j then 1
      else -(((Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card : ℝ) - 1)⁻¹ * (w i * w j))
    (by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, mul_comm (w j) (w i)])

/-- Definitional unfolding of `Papers.arxiv_2012_02213.ternaryKernelMatrix`. -/
theorem ternaryKernelMatrix_def {n : ℕ} (w : Fin n → ℝ) :
    ternaryKernelMatrix w =
      ofIsSymm
        (Matrix.of fun i j : Fin n ↦
          if i = j then 1
          else -(((Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card : ℝ) - 1)⁻¹ * (w i * w j))
        (by
          ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij, mul_comm (w j) (w i)]) :=
  rfl

@[simp, grind =]
theorem toMatrix_ternaryKernelMatrix_apply {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) :
    (ternaryKernelMatrix w).toMatrix i j =
      if i = j then 1
      else -(((Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card : ℝ) - 1)⁻¹ * (w i * w j) :=
  rfl

private lemma ternary_sq_eq_one_of_ne_zero {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1) {i : Fin n} (hi : w i ≠ 0) :
    w i ^ 2 = 1 := by
  rcases hw i with h0 | h1 | hm1
  · exact False.elim (hi h0)
  · simp [h1]
  · simp [hm1]

private lemma sum_sq_of_ternary {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1) :
    ∑ i : Fin n, w i ^ 2 = ((Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ w k ≠ 0)]
  have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ w k ≠ 0), w k ^ 2 =
      ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ w k ≠ 0), (1 : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ ternary_sq_eq_one_of_ne_zero hw (Finset.mem_filter.mp hk).2
  have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ w k ≠ 0), w k ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [not_not.mp (Finset.mem_filter.mp hk).2]
  rw [h1, h0, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma toMatrix_ternaryKernelMatrix_eq_diagonal_sub {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1) :
    let β : ℝ := (((Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card : ℝ) - 1)⁻¹
    let g : Fin n → ℝ := fun i ↦ if w i = 0 then 1 else 1 + β
    (ternaryKernelMatrix w).toMatrix =
      Matrix.diagonal g - (β • outerSelf (WithLp.toLp 2 w)).toMatrix := by
  dsimp only
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hsq := ternary_sq_eq_one_of_ne_zero hw hwi
      simp only [toMatrix_ternaryKernelMatrix_apply, ↓reduceIte, Matrix.sub_apply,
        Matrix.diagonal_apply_eq, hwi, map_smul, Matrix.smul_apply, toMatrix_outerSelf_apply,
        smul_eq_mul, ← sq, hsq, mul_one]
      ring
  · simp [hij, neg_mul]

/-- For any ternary vector `w : Fin n → ℝ` (`∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1`) with at least `2`
nonzero entries, `ternaryKernelMatrix w` belongs to `elliptope n`. -/
theorem ternaryKernelMatrix_mem_elliptope {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1)
    (hp : 2 ≤ (Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card) :
    ternaryKernelMatrix w ∈ elliptope n := by
  set S := Finset.univ.filter fun k : Fin n ↦ w k ≠ 0
  set p : ℝ := (S.card : ℝ)
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
  have hp1_pos : 0 < p - 1 := by linarith
  set β : ℝ := (p - 1)⁻¹
  have hβ_pos : 0 < β := inv_pos.mpr hp1_pos
  let g : Fin n → ℝ := fun i ↦ if w i = 0 then 1 else 1 + β
  rw [mem_elliptope_iff_posSemidef_and_isStandardized]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ternaryKernelMatrix w).isHermitian_toMatrix
    fun z ↦ ?_, fun _ ↦ by simp⟩
  rw [toMatrix_ternaryKernelMatrix_eq_diagonal_sub hw]
  have hdiag : ∑ i : Fin n, z i * (Matrix.diagonal g *ᵥ z) i =
      (∑ i ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ w k ≠ 0), z i ^ 2) +
        (1 + β) * ∑ i ∈ S, z i ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ w k ≠ 0), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [Matrix.mulVec_diagonal, g, not_not.mp (Finset.mem_filter.mp hi).2, sq]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Matrix.mulVec_diagonal, g, (Finset.mem_filter.mp hi).2, ↓reduceIte]; ring
  have houter : z ⬝ᵥ ((β • outerSelf (WithLp.toLp 2 w)).toMatrix *ᵥ z) =
      β * (∑ i ∈ S, w i * z i) ^ 2 := by
    have h1 : z ⬝ᵥ ((β • outerSelf (WithLp.toLp 2 w)).toMatrix *ᵥ z) = β * (w ⬝ᵥ z) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, map_smul, Matrix.smul_apply, toMatrix_outerSelf_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul, sq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : w ⬝ᵥ z = ∑ i ∈ S, w i * z i := by
      simp only [dotProduct]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ w k ≠ 0)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ w k ≠ 0), w i * z i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
      rw [h0, add_zero]
    rw [h1, h2]
  have hquad : star z ⬝ᵥ ((Matrix.diagonal g - (β • outerSelf (WithLp.toLp 2 w)).toMatrix) *ᵥ z) =
      (∑ i ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ w k ≠ 0), z i ^ 2) +
        ((1 + β) * ∑ i ∈ S, z i ^ 2 - β * (∑ i ∈ S, w i * z i) ^ 2) := by
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, houter]
    change ∑ i : Fin n, z i * (Matrix.diagonal g *ᵥ z) i - _ = _
    rw [hdiag]; ring
  rw [hquad]
  have hcs : (∑ i ∈ S, w i * z i) ^ 2 ≤ p * ∑ i ∈ S, z i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S w z
    have hwS : ∑ i ∈ S, w i ^ 2 = p := by
      calc ∑ i ∈ S, w i ^ 2 = ∑ _i ∈ S, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦
              ternary_sq_eq_one_of_ne_zero hw (Finset.mem_filter.mp hi).2
        _ = p := by simp [p]
    rwa [hwS] at h
  have hcoeff : 1 + β - β * p = 0 := by dsimp only [β]; field_simp [hp1_pos.ne']; ring
  have hS_nn : 0 ≤ (1 + β) * ∑ i ∈ S, z i ^ 2 - β * (∑ i ∈ S, w i * z i) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcs hβ_pos.le
    nlinarith [hcoeff]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS_nn

/-- For any ternary vector `w : Fin n → ℝ` with at least `2` nonzero entries, the kernel of
`(ternaryKernelMatrix w).toMatrix.mulVecLin` is `Submodule.span ℝ {w}`. -/
theorem ker_ternaryKernelMatrix_eq_span {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1)
    (hp : 2 ≤ (Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card) :
    LinearMap.ker (ternaryKernelMatrix w).toMatrix.mulVecLin = Submodule.span ℝ {w} := by
  set p : ℝ := ((Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card : ℝ)
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
  have hp1_pos : 0 < p - 1 := by linarith
  set β : ℝ := (p - 1)⁻¹
  have h1β_pos : 0 < 1 + β := by positivity
  have hcoeff : 1 + β - β * p = 0 := by dsimp only [β]; field_simp [hp1_pos.ne']; ring
  let g : Fin n → ℝ := fun i ↦ if w i = 0 then 1 else 1 + β
  have hmv_eq : ∀ z : Fin n → ℝ, ∀ i : Fin n,
      ((ternaryKernelMatrix w).toMatrix *ᵥ z) i = g i * z i - β * (w ⬝ᵥ z) * w i := fun z i ↦ by
    rw [toMatrix_ternaryKernelMatrix_eq_diagonal_sub hw, Matrix.sub_mulVec, Pi.sub_apply,
      Matrix.mulVec_diagonal]
    congr 1
    simp only [Matrix.mulVec, dotProduct, map_smul, Matrix.smul_apply, toMatrix_outerSelf_apply,
      smul_eq_mul]
    change ∑ j : Fin n, β * (w i * w j) * z j = β * (∑ j : Fin n, w j * z j) * w i
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  ext z
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  refine ⟨fun hz ↦ ⟨(β * (w ⬝ᵥ z)) / (1 + β), ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · ext i
    have hi := (hmv_eq z i).symm.trans (congrFun hz i)
    by_cases hwi : w i = 0
    · simp only [g, hwi, ↓reduceIte, one_mul, mul_zero, sub_zero] at hi
      simp [hwi, hi]
    · simp only [g, hwi, ↓reduceIte, Pi.zero_apply] at hi
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_eq_iff h1β_pos.ne']
      linarith
  · subst hc
    ext i
    rw [hmv_eq, dotProduct_smul, smul_eq_mul]
    have hww : w ⬝ᵥ w = p := by simpa [dotProduct, sq, p] using sum_sq_of_ternary hw
    rw [hww]
    by_cases hwi : w i = 0
    · simp [g, hwi]
    · simp only [g, hwi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc (1 + β) * (c * w i) - β * (c * p) * w i
          = c * w i * (1 + β - β * p) := by ring
        _ = 0 := by rw [hcoeff, mul_zero]

/-- For any ternary vector `w : Fin n → ℝ` with at least `2` nonzero entries, the kernel of
`(ternaryKernelMatrix w).toMatrix.mulVecLin` has dimension `1`. -/
theorem finrank_ker_ternaryKernelMatrix {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1)
    (hp : 2 ≤ (Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card) :
    Module.finrank ℝ (LinearMap.ker (ternaryKernelMatrix w).toMatrix.mulVecLin) = 1 := by
  rw [ker_ternaryKernelMatrix_eq_span hw hp]
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k ↦ w k ≠ 0).card)
  exact finrank_span_singleton fun h0 ↦ (Finset.mem_filter.mp hk).2 (congrFun h0 k)

/-- For any ternary vector `w : Fin n → ℝ` with at least `2` nonzero entries,
`ternaryKernelMatrix w` is a fixed point of iterated linear optimization on `elliptope n`. -/
theorem isLinOptFixedPt_elliptope_ternaryKernelMatrix {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1)
    (hp : 2 ≤ (Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card) :
    IsLinOptFixedPt (elliptope n) (ternaryKernelMatrix w) := by
  set p : ℝ := ((Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card : ℝ)
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
  let β : ℝ := (p - 1)⁻¹
  have hβ_nn : 0 ≤ β := inv_nonneg.mpr (by linarith)
  let M : Matrix.SymmFrobenius (Fin n) := β • outerSelf (WithLp.toLp 2 w)
  have hM_psd : M.toMatrix.PosSemidef := by
    rw [map_smul]; exact (posSemidef_toMatrix_outerSelf _).smul hβ_nn
  have hw_ker : (ternaryKernelMatrix w).toMatrix *ᵥ w = 0 := by
    have hmem : w ∈ LinearMap.ker (ternaryKernelMatrix w).toMatrix.mulVecLin := by
      rw [ker_ternaryKernelMatrix_eq_span hw hp]
      exact Submodule.subset_span (Set.mem_singleton w)
    exact hmem
  have hXM : ⟪ternaryKernelMatrix w, M⟫_ℝ = 0 := by
    dsimp only [M]
    rw [inner_smul_right, inner_outerSelf_right, WithLp.ofLp_toLp, hw_ker, dotProduct_zero,
      mul_zero]
  rw [isLinOptFixedPt_iff_mem_convexNormalCone, mem_convexNormalCone_elliptope_iff]
  exact ⟨ternaryKernelMatrix_mem_elliptope hw hp, fun i ↦ if w i = 0 then 1 else 1 + β, M,
    hM_psd, hXM, toMatrix_ternaryKernelMatrix_eq_diagonal_sub hw⟩

/-- **Ternary-kernel reconstruction of corank-one fixed points**: every fixed point `X` of iterated
linear optimization on `elliptope n` whose kernel has dimension `1` admits a ternary vector
`w : Fin n → ℝ` (`∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1`) with at least `2` nonzero entries such that
`LinearMap.ker X.toMatrix.mulVecLin = Submodule.span ℝ {w}` and `X = ternaryKernelMatrix w`. -/
theorem exists_ternary_ker_of_corank_one_isLinOptFixedPt {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)}
    (hfp : IsLinOptFixedPt (elliptope n) X)
    (hker : Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) = 1) :
    ∃ w : Fin n → ℝ,
      (∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1) ∧
        2 ≤ (Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card ∧
        LinearMap.ker X.toMatrix.mulVecLin = Submodule.span ℝ {w} ∧
        X = ternaryKernelMatrix w := by
  have hX : X ∈ elliptope n := hfp.mem
  obtain ⟨v₀, hv₀_ne, hv₀_gen⟩ := finrank_eq_one_iff'.mp hker
  have hu_ne : (v₀ : Fin n → ℝ) ≠ 0 := fun h0 ↦ hv₀_ne (Subtype.ext h0)
  have hnorm_pos : 0 < ‖WithLp.toLp 2 (v₀ : Fin n → ℝ)‖ :=
    norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hu_ne)
  let u : Fin n → ℝ := ‖WithLp.toLp 2 (v₀ : Fin n → ℝ)‖⁻¹ • (v₀ : Fin n → ℝ)
  have hv₀_ker : X.toMatrix *ᵥ (v₀ : Fin n → ℝ) = 0 := v₀.2
  have hu_ker : X.toMatrix *ᵥ u = 0 := by rw [Matrix.mulVec_smul, hv₀_ker, smul_zero]
  have hu_ne' : u ≠ 0 := smul_ne_zero (inv_ne_zero hnorm_pos.ne') hu_ne
  have hu_unit : ∑ i : Fin n, u i ^ 2 = 1 := by
    have h1 : ‖WithLp.toLp 2 u‖ = 1 := by
      dsimp only [u]
      rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hspan_u : LinearMap.ker X.toMatrix.mulVecLin = Submodule.span ℝ {u} := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    refine ⟨fun hz ↦ ?_, fun ⟨c, hc⟩ ↦ by subst hc; rw [Matrix.mulVec_smul, hu_ker, smul_zero]⟩
    obtain ⟨c, hc⟩ := hv₀_gen ⟨z, hz⟩
    refine ⟨c * ‖WithLp.toLp 2 (v₀ : Fin n → ℝ)‖, ?_⟩
    dsimp only [u]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', mul_one]
    exact congrArg Subtype.val hc
  obtain ⟨_, g, M, hM_psd, hXM, hX_decomp⟩ := mem_convexNormalCone_elliptope_iff.mp
    (isLinOptFixedPt_iff_mem_convexNormalCone.mp hfp)
  obtain ⟨q, z, hz_ker, hM_sum⟩ :=
    (posSemidef_and_inner_eq_zero_iff_exists_outerSelf_ker hX.1).mp ⟨hM_psd, hXM⟩
  have hz_span : ∀ r : Fin q, ∃ c : ℝ, z r = c • WithLp.toLp 2 u := fun r ↦ by
    have hmem : (z r).ofLp ∈ LinearMap.ker X.toMatrix.mulVecLin := hz_ker r
    rw [hspan_u] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, WithLp.ofLp_injective 2 (by simpa using hc.symm)⟩
  choose c hc using hz_span
  let α : ℝ := ∑ r : Fin q, c r ^ 2
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun r _ ↦ sq_nonneg (c r)
  have hM_eq : M = α • outerSelf (WithLp.toLp 2 u) := by
    rw [hM_sum]
    calc ∑ r : Fin q, outerSelf (z r)
        = ∑ r : Fin q, (c r ^ 2) • outerSelf (WithLp.toLp 2 u) :=
            Finset.sum_congr rfl fun r _ ↦ by rw [hc r, outerSelf_smul]
      _ = α • outerSelf (WithLp.toLp 2 u) := Finset.sum_smul.symm
  have hα_ne : α ≠ 0 := fun hα0 ↦ by
    have hM0 : M.toMatrix = 0 := by rw [hM_eq, hα0, zero_smul, map_zero]
    have hX1 : X.toMatrix = 1 := by
      rw [hX_decomp, hM0, sub_zero]
      convert Matrix.diagonal_one (n := Fin n) (α := ℝ) with i
      simpa [hX.2 i, hM0] using (congrFun₂ hX_decomp i i).symm
    rw [hX1, Matrix.one_mulVec] at hu_ker
    exact hu_ne' hu_ker
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nn hα_ne.symm
  have hg_eq : ∀ i, u i ≠ 0 → g i = α := fun i hui ↦ by
    have hi := congrFun hu_ker i
    rw [hX_decomp, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.zero_apply,
      hM_eq, map_smul] at hi
    have hMu : ((α • (outerSelf (WithLp.toLp 2 u)).toMatrix) *ᵥ u) i = α * u i := by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      calc α * ∑ j : Fin n, (outerSelf (WithLp.toLp 2 u)).toMatrix i j * u j
          = α * (u i * ∑ j : Fin n, u j ^ 2) := by
              congr 1; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [toMatrix_outerSelf_apply]; ring
        _ = α * u i := by rw [hu_unit, mul_one]
    rw [hMu] at hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (g i - α) * u i = 0)).resolve_right hui)
  have hu_sq : ∀ i, u i ≠ 0 → u i ^ 2 = (α - 1) / α := fun i hui ↦ by
    have hi := congrFun₂ hX_decomp i i
    rw [hX.2 i, Matrix.sub_apply, Matrix.diagonal_apply_eq, hg_eq i hui, hM_eq, map_smul,
      Matrix.smul_apply, toMatrix_outerSelf_apply, smul_eq_mul, ← sq] at hi
    exact (eq_div_iff hα_pos.ne').mpr (by linarith)
  set S := Finset.univ.filter fun k : Fin n ↦ u k ≠ 0
  set p : ℕ := S.card
  have hp_rel : (p : ℝ) * ((α - 1) / α) = 1 := by
    calc (p : ℝ) * ((α - 1) / α) = ∑ _k ∈ S, ((α - 1) / α) := by simp [p]
      _ = ∑ k ∈ S, u k ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ (hu_sq k (Finset.mem_filter.mp hk).2).symm
      _ = ∑ k : Fin n, u k ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ u k ≠ 0)]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ u k ≠ 0), u k ^ 2 = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by simp [not_not.mp (Finset.mem_filter.mp hk).2]
          rw [h0, add_zero]
      _ = 1 := hu_unit
  have hp_mul : (p : ℝ) * (α - 1) = α := by
    have h := hp_rel
    rw [← mul_div_assoc, div_eq_iff hα_pos.ne', one_mul] at h
    exact h
  have hp_ge_two : 2 ≤ p := by
    by_contra hlt
    rcases (by omega : p = 0 ∨ p = 1) with hp0 | hp1
    · simp [hp0] at hp_mul; linarith
    · simp [hp1] at hp_mul
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp_ge_two
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  have hα_val : α = (p : ℝ) / ((p : ℝ) - 1) := (eq_div_iff hp1_pos.ne').mpr (by linarith)
  have hu_sq_p : ∀ i, u i ≠ 0 → u i ^ 2 = 1 / (p : ℝ) := fun i hui ↦
    (hu_sq i hui).trans <| by
      rw [eq_div_iff hp_pos.ne', div_mul_eq_mul_div, div_eq_iff hα_pos.ne']
      linarith
  let r : ℝ := Real.sqrt p
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hp_pos
  have hr_sq : r ^ 2 = p := Real.sq_sqrt hp_pos.le
  let w : Fin n → ℝ := r • u
  have hw_supp : (Finset.univ.filter fun k : Fin n ↦ w k ≠ 0) = S := by
    ext k; simp [w, hr_pos.ne', S]
  refine ⟨w, fun i ↦ ?_, by rw [hw_supp]; exact hp_ge_two, ?_, ?_⟩
  · by_cases hui : u i = 0
    · exact Or.inl (by simp [w, hui])
    · refine Or.inr (sq_eq_one_iff.mp ?_)
      dsimp only [w]
      rw [Pi.smul_apply, smul_eq_mul, mul_pow, hr_sq, hu_sq_p i hui, mul_one_div_cancel hp_pos.ne']
  · rw [hspan_u]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ rfl
      exact Submodule.mem_span_singleton.mpr ⟨r⁻¹, by dsimp [w]; rw [inv_smul_smul₀ hr_pos.ne']⟩
    · rintro _ rfl
      exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [hX.2 i]
    · rw [hX_decomp, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, zero_sub, hM_eq, map_smul,
        Matrix.smul_apply, toMatrix_outerSelf_apply, WithLp.ofLp_toLp, smul_eq_mul,
        toMatrix_ternaryKernelMatrix_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hij h),
        hw_supp]
      dsimp only [w, Pi.smul_apply, smul_eq_mul]
      have hprod : r * u i * (r * u j) = (p : ℝ) * (u i * u j) := by
        calc r * u i * (r * u j) = r ^ 2 * (u i * u j) := by ring
          _ = (p : ℝ) * (u i * u j) := by rw [hr_sq]
      rw [hprod, show S.card = p from rfl, hα_val]
      field_simp [hp1_pos.ne', hp_pos.ne']

/-- Exact equivalence characterizing corank-one fixed points of `elliptope n` as matrices of the
form `ternaryKernelMatrix w` for ternary vectors `w` with at least `2` nonzero coordinates. -/
theorem corank_one_and_isLinOptFixedPt_elliptope_iff {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)} :
    Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) = 1 ∧
        IsLinOptFixedPt (elliptope n) X ↔
      ∃ w : Fin n → ℝ,
        (∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1) ∧
          2 ≤ (Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card ∧
          X = ternaryKernelMatrix w := by
  refine ⟨fun ⟨hker, hfp⟩ ↦ ?_, ?_⟩
  · obtain ⟨w, hw, hp, _, hX⟩ := exists_ternary_ker_of_corank_one_isLinOptFixedPt hfp hker
    exact ⟨w, hw, hp, hX⟩
  · rintro ⟨w, hw, hp, rfl⟩
    exact ⟨finrank_ker_ternaryKernelMatrix hw hp,
      isLinOptFixedPt_elliptope_ternaryKernelMatrix hw hp⟩

/-- In every dimension `n : ℕ`, `elliptope n` has only finitely many corank-one fixed points of
iterated linear optimization. -/
theorem finite_corank_one_and_isLinOptFixedPt_elliptope (n : ℕ) :
    {X : Matrix.SymmFrobenius (Fin n) |
      Module.finrank ℝ (LinearMap.ker X.toMatrix.mulVecLin) = 1 ∧
        IsLinOptFixedPt (elliptope n) X}.Finite := by
  let T : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ ({0, 1, -1} : Set ℝ)
  have hT_fin : T.Finite := Set.Finite.pi fun _ ↦ by simp
  refine (hT_fin.image ternaryKernelMatrix).subset fun X hX ↦ ?_
  obtain ⟨w, hw, _, rfl⟩ := corank_one_and_isLinOptFixedPt_elliptope_iff.mp hX
  exact ⟨w, fun i _ ↦ hw i, rfl⟩

/-- In every dimension `n : ℕ`, `elliptope n` has only finitely many regular (smooth) extreme
points that are also fixed points of iterated linear optimization. -/
theorem finite_isRegularExtremePt_and_isLinOptFixedPt_elliptope (n : ℕ) :
    {X : Matrix.SymmFrobenius (Fin n) |
      Optimization.IsRegularExtremePt (elliptope n) X ∧
        IsLinOptFixedPt (elliptope n) X}.Finite :=
  (finite_corank_one_and_isLinOptFixedPt_elliptope n).subset fun _ ⟨hreg, hfp⟩ ↦
    ⟨(isRegularExtremePt_elliptope_iff.mp hreg).2, hfp⟩

end RegularFixedPointsFinite

end Papers.arxiv_2012_02213
