module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, "Extensions of some matrix
   inequalities related to trace and partial traces", arXiv:2003.04520,
   https://arxiv.org/abs/2003.04520v2, DOI: https://doi.org/10.1016/j.laa.2022.01.006. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogMajorization
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Trace Inequalities for Two-by-Two Positive Semidefinite Block Matrices

Formalization under standard Lean axioms of Section 5 (Theorems , ,
, and $e_t(X)$) of Yongtao Li, *Extensions of some matrix inequalities related to
trace and partial traces* (`arXiv:2003.04520`, `main.tex`,
lines 1123–1215).

## Main declarations

- `posSemidef_trace_mul_nonneg`, `trace_conjTranspose_mul_self_nonneg`,
  `im_trace_mul_eq_zero_of_posSemidef`, `trace_conjTranspose_mul_trace_nonneg`,
  `posSemidef_fromBlocks_norm_trace_mul_sub_le` (`_re`),
  `posSemidef_fromBlocks_trace_mul_add_le` (`_re`).
- `conjTranspose_kroneckerPower`, `trace_kroneckerPower_fintype`, `trace_kroneckerPower`,
  `posSemidef_kroneckerPower`, `fromBlocks_kroneckerPower_eq_submatrix`,
  `posSemidef_fromBlocks_kroneckerPower`,
  `posSemidef_fromBlocks_norm_trace_mul_pow_sub_le` (`_re`),
  `posSemidef_fromBlocks_trace_mul_pow_add_le` (`_re`).
- `eigenEsymm`, `eigenEsymm_def`, `eigenEsymm_zero`, `eigenEsymm_one_eq_trace`,
  `eigenEsymm_card_eq_det`, `eigenEsymm_of_card_lt`, `eigenEsymm_conjTranspose`,
  `eigenEsymm_mul_comm`, `eigenEsymm_reindex`, `exists_eigenvalue_enum_charpoly`,
  `eigenEsymm_eq_sum_powersetCard`, `eigenEsymm_nonneg_of_posSemidef_mul`,
  `trace_compoundMatrix_eq_eigenEsymm`, `fromBlocks_compoundMatrix_eq_submatrix`,
  `posSemidef_fromBlocks_compoundMatrix`,
  `posSemidef_fromBlocks_norm_eigenEsymm_mul_sub_le_fin`,
  `posSemidef_fromBlocks_eigenEsymm_mul_add_le_fin`,
  `posSemidef_fromBlocks_norm_eigenEsymm_mul_sub_le` (`_re`),
  `posSemidef_fromBlocks_eigenEsymm_mul_add_le` (`_re`).
- `exists_blockTrace_witness_fin_two`, `exists_blockTrace_kroneckerPower_witness_fin_two`,
  `exists_blockTrace_eigenEsymm_witness_fin_two`.

## Source correspondence

`main.tex` (`arXiv:2003.04520`, lines 1123–1215):
- : `posSemidef_fromBlocks_norm_trace_mul_sub_le`,
  `posSemidef_fromBlocks_trace_mul_add_le`.
- : `posSemidef_fromBlocks_norm_trace_mul_pow_sub_le`,
  `posSemidef_fromBlocks_trace_mul_pow_add_le`.
- $e_t(X)$ & : `eigenEsymm`, `trace_compoundMatrix_eq_eigenEsymm`,
  `posSemidef_fromBlocks_norm_eigenEsymm_mul_sub_le`, `posSemidef_fromBlocks_eigenEsymm_mul_add_le`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2003_04520

open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder

/-! ### Trace Positivity Helpers and Kittaneh–Lin Block Trace Inequalities -/

private lemma im_eq_zero_of_nonneg {z : ℂ} (hz : 0 ≤ z) : z.im = 0 := by
  rw [← RCLike.im_eq_complex_im]; exact (RCLike.nonneg_iff.mp hz).2
private lemma mul_re_of_im_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) :
    (a * b).re = a.re * b.re := by simp [Complex.mul_re, ha, hb]
private lemma mul_im_of_im_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) :
    (a * b).im = 0 := by simp [Complex.mul_im, ha, hb]

private lemma pow_re_of_im_eq_zero {z : ℂ} (hz : z.im = 0) (r : ℕ) : (z ^ r).re = z.re ^ r := by
  have hc : z = (z.re : ℂ) := Complex.ext rfl hz; conv_lhs => rw [hc]; norm_cast

private lemma complex_le_of_re_of_im_zero {x y : ℂ} (hre : x.re ≤ y.re) (hx : x.im = 0)
    (hy : y.im = 0) : x ≤ y := by rw [RCLike.le_iff_re_im]; exact ⟨hre, hx.trans hy.symm⟩

/-- For positive semidefinite matrices `A` and `C`, `(A * C).trace` is real and nonnegative. -/
theorem posSemidef_trace_mul_nonneg {k : Type*} [Fintype k] {A C : Matrix k k ℂ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) : 0 ≤ (A * C).trace := by
  classical
  let R : Matrix k k ℂ := CFC.sqrt A
  have hR_herm : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have htr : (A * C).trace = (R * C * Rᴴ).trace := by
    rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg, Matrix.mul_assoc, trace_mul_comm R (R * C)]
    nth_rw 2 [← hR_herm]
  exact htr ▸ (hC.mul_mul_conjTranspose_same R).trace_nonneg

/-- For any matrix `B : Matrix m n ℂ`, `(Bᴴ * B).trace` is real and nonnegative. -/
theorem trace_conjTranspose_mul_self_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) : 0 ≤ (Bᴴ * B).trace :=
  (posSemidef_conjTranspose_mul_self B).trace_nonneg

/-- For positive semidefinite matrices `A` and `C`, `(A * C).trace` has zero imaginary part. -/
theorem im_trace_mul_eq_zero_of_posSemidef {k : Type*} [Fintype k] {A C : Matrix k k ℂ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) : (A * C).trace.im = 0 :=
  im_eq_zero_of_nonneg (posSemidef_trace_mul_nonneg hA hC)

/-- For any square matrix `B : Matrix k k ℂ`, `Bᴴ.trace * B.trace` is real and nonnegative. -/
theorem trace_conjTranspose_mul_trace_nonneg {k : Type*} [Fintype k] (B : Matrix k k ℂ) :
    0 ≤ Bᴴ.trace * B.trace := by
  rw [trace_conjTranspose, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (sq_nonneg _)

private lemma fromBlocks_posSemidef_blocks {k : Type*} {A B C : Matrix k k ℂ}
    (h : (fromBlocks A B Bᴴ C).PosSemidef) : A.PosSemidef ∧ C.PosSemidef := by
  have h1 : (fromBlocks A B Bᴴ C).submatrix Sum.inl Sum.inl = A := by ext i j; rfl
  have h2 : (fromBlocks A B Bᴴ C).submatrix Sum.inr Sum.inr = C := by ext i j; rfl
  exact ⟨h1 ▸ h.submatrix Sum.inl, h2 ▸ h.submatrix Sum.inr⟩

private lemma fourfold_sum_split_mul {k α : Type*} [Fintype k] [Fintype α]
    (c : ℂ) (f g : k → α → ℂ) :
    (∑ i : k, ∑ j : k, ∑ p : α, ∑ q : α, c * (f i p * g j q)) =
      c * ((∑ i : k, ∑ p : α, f i p) * (∑ j : k, ∑ q : α, g j q)) := by
  simp_rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma fourfold_cross_split_mul {k α : Type*} [Fintype k] [Fintype α]
    (c : ℂ) (f g : k → k → α → ℂ) :
    (∑ i : k, ∑ j : k, ∑ p : α, ∑ q : α, c * (f i j p * g j i q)) =
      c * ∑ i : k, ∑ j : k, (∑ p : α, f i j p) * (∑ q : α, g j i q) := by
  simp_rw [← Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp_rw [Finset.sum_mul]

private lemma star_add_mul_add_real (a b d e a' b' d' e' : ℂ) (c : ℝ) :
    star (a * b + (c : ℂ) * (d * e)) * (a' * b' + (c : ℂ) * (d' * e')) =
      1 * ((star a * a') * (star b * b')) + (c : ℂ) ^ 2 * ((star d * d') * (star e * e')) +
        (c : ℂ) * ((star a * d') * (star b * e')) +
        (c : ℂ) * ((star d * a') * (star e * b')) := by
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]; ring

private lemma fourfold_normSq_trace_identity {k : Type*} [Fintype k]
    {A B C : Matrix k k ℂ} (hM : (fromBlocks A B Bᴴ C).PosSemidef)
    (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    ((A * C).trace + (σ : ℂ) * (Bᴴ * B).trace).re * (-τ) ≤
      (A.trace * C.trace + (σ : ℂ) * (Bᴴ.trace * B.trace)).re := by
  classical
  let M : Matrix (k ⊕ k) (k ⊕ k) ℂ := fromBlocks A B Bᴴ C
  let R : Matrix (k ⊕ k) (k ⊕ k) ℂ := CFC.sqrt M
  have hR_sq : Rᴴ * R = M := by
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self M hM.nonneg]
  let x : k → k ⊕ k → ℂ := fun i p ↦ R p (Sum.inl i)
  let y : k → k ⊕ k → ℂ := fun i p ↦ R p (Sum.inr i)
  have hA_ent : ∀ i j, A i j = ∑ p, star (x i p) * x j p := fun i j ↦ by
    simpa [M, Matrix.mul_apply, conjTranspose_apply, x] using
      (congrFun (congrFun hR_sq (Sum.inl i)) (Sum.inl j)).symm
  have hB_ent : ∀ i j, B i j = ∑ p, star (x i p) * y j p := fun i j ↦ by
    simpa [M, Matrix.mul_apply, conjTranspose_apply, x, y] using
      (congrFun (congrFun hR_sq (Sum.inl i)) (Sum.inr j)).symm
  have hBs_ent : ∀ i j, Bᴴ i j = ∑ p, star (y i p) * x j p := fun i j ↦ by
    simpa [M, Matrix.mul_apply, conjTranspose_apply, x, y] using
      (congrFun (congrFun hR_sq (Sum.inr i)) (Sum.inl j)).symm
  have hC_ent : ∀ i j, C i j = ∑ p, star (y i p) * y j p := fun i j ↦ by
    simpa [M, Matrix.mul_apply, conjTranspose_apply, y] using
      (congrFun (congrFun hR_sq (Sum.inr i)) (Sum.inr j)).symm
  let F : k → k → k ⊕ k → k ⊕ k → ℂ := fun i j p q ↦ x i p * y j q + (σ : ℂ) * (y i p * x j q)
  have hnonneg : 0 ≤ (∑ i, ∑ j, ∑ p, ∑ q, ‖F i j p q + (τ : ℂ) * F j i p q‖ ^ 2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hdiag_sum : (∑ i, ∑ j, ∑ p, ∑ q, star (F i j p q) * F i j p q) =
      2 * (A.trace * C.trace + (σ : ℂ) * (Bᴴ.trace * B.trace)) := by
    simp_rw [show ∀ i j p q, star (F i j p q) * F i j p q = _ from fun i j p q ↦
        star_add_mul_add_real (x i p) (y j q) (y i p) (x j q)
          (x i p) (y j q) (y i p) (x j q) σ, Finset.sum_add_distrib]
    rw [fourfold_sum_split_mul 1 (fun i p ↦ star (x i p) * x i p) (fun j q ↦ star (y j q) * y j q),
      fourfold_sum_split_mul _ (fun i p ↦ star (y i p) * y i p) (fun j q ↦ star (x j q) * x j q),
      fourfold_sum_split_mul _ (fun i p ↦ star (x i p) * y i p) (fun j q ↦ star (y j q) * x j q),
      fourfold_sum_split_mul _ (fun i p ↦ star (y i p) * x i p) (fun j q ↦ star (x j q) * y j q),
      show (∑ i, ∑ p, star (x i p) * x i p) = A.trace from by
        simp only [trace, diag_apply, ← hA_ent],
      show (∑ j, ∑ q, star (y j q) * y j q) = C.trace from by
        simp only [trace, diag_apply, ← hC_ent],
      show (∑ i, ∑ p, star (x i p) * y i p) = B.trace from by
        simp only [trace, diag_apply, ← hB_ent],
      show (∑ j, ∑ q, star (y j q) * x j q) = Bᴴ.trace from by
        simp only [trace, diag_apply, ← hBs_ent], hσc]
    ring
  have hcross_sum : (∑ i, ∑ j, ∑ p, ∑ q, star (F i j p q) * F j i p q) =
      2 * ((A * C).trace + (σ : ℂ) * (Bᴴ * B).trace) := by
    simp_rw [show ∀ i j p q, star (F i j p q) * F j i p q = _ from fun i j p q ↦
        star_add_mul_add_real (x i p) (y j q) (y i p) (x j q)
          (x j p) (y i q) (y j p) (x i q) σ, Finset.sum_add_distrib]
    rw [fourfold_cross_split_mul 1 (fun i j p ↦ star (x i p) * x j p)
        (fun j i q ↦ star (y j q) * y i q),
      fourfold_cross_split_mul _ (fun i j p ↦ star (y i p) * y j p)
        (fun j i q ↦ star (x j q) * x i q),
      fourfold_cross_split_mul _ (fun i j p ↦ star (x i p) * y j p)
        (fun j i q ↦ star (y j q) * x i q),
      fourfold_cross_split_mul _ (fun i j p ↦ star (y i p) * x j p)
        (fun j i q ↦ star (x j q) * y i q),
      show (∑ i, ∑ j, (∑ p, star (x i p) * x j p) * (∑ q, star (y j q) * y i q)) =
        (A * C).trace from by simp only [trace, diag_apply, Matrix.mul_apply, ← hA_ent, ← hC_ent],
      show (∑ i, ∑ j, (∑ p, star (y i p) * y j p) * (∑ q, star (x j q) * x i q)) =
        (C * A).trace from by simp only [trace, diag_apply, Matrix.mul_apply, ← hC_ent, ← hA_ent],
      show (∑ i, ∑ j, (∑ p, star (x i p) * y j p) * (∑ q, star (y j q) * x i q)) =
        (B * Bᴴ).trace from by simp only [trace, diag_apply, Matrix.mul_apply, ← hB_ent, ← hBs_ent],
      show (∑ i, ∑ j, (∑ p, star (y i p) * x j p) * (∑ q, star (x j q) * y i q)) =
        (Bᴴ * B).trace from by simp only [trace, diag_apply, Matrix.mul_apply, ← hBs_ent, ← hB_ent],
      trace_mul_comm C A, trace_mul_comm B Bᴴ, hσc]
    ring
  have htotal : ((∑ i, ∑ j, ∑ p, ∑ q, ‖F i j p q + (τ : ℂ) * F j i p q‖ ^ 2 : ℝ) : ℂ) =
      4 * ((A.trace * C.trace + (σ : ℂ) * (Bᴴ.trace * B.trace)) +
        (τ : ℂ) * ((A * C).trace + (σ : ℂ) * (Bᴴ * B).trace)) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z ↦ by
      rw [Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']
    simp only [Complex.ofReal_sum, hnorm]
    have hτc : (τ : ℂ) ^ 2 = 1 := by exact_mod_cast hτ
    have hexp : ∀ i j p q,
        star (F i j p q + (τ : ℂ) * F j i p q) * (F i j p q + (τ : ℂ) * F j i p q) =
          star (F i j p q) * F i j p q + (τ : ℂ) ^ 2 * (star (F j i p q) * F j i p q) +
          (τ : ℂ) * (star (F i j p q) * F j i p q) +
          (τ : ℂ) * (star (F j i p q) * F i j p q) := fun i j p q ↦ by
      simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdiag_sum, Finset.sum_comm.trans hdiag_sum, hcross_sum,
      Finset.sum_comm.trans hcross_sum, hτc]; ring
  have hre := congrArg Complex.re htotal
  rw [Complex.ofReal_re] at hre; rw [hre] at hnonneg
  have hmul : (4 * ((A.trace * C.trace + (σ : ℂ) * (Bᴴ.trace * B.trace)) +
      (τ : ℂ) * ((A * C).trace + (σ : ℂ) * (Bᴴ * B).trace))).re =
      4 * ((A.trace * C.trace + (σ : ℂ) * (Bᴴ.trace * B.trace)).re +
        τ * ((A * C).trace + (σ : ℂ) * (Bᴴ * B).trace).re) := by simp
  rw [hmul] at hnonneg; linarith

/-- **Kittaneh–Lin block trace norm-difference inequality** (`ComplexOrder` form). -/
theorem posSemidef_fromBlocks_norm_trace_mul_sub_le {k : Type*} [Fintype k]
    {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef) :
    ((‖(A * C).trace - (Bᴴ * B).trace‖ : ℝ) : ℂ) ≤ A.trace * C.trace - Bᴴ.trace * B.trace := by
  obtain ⟨hA, hC⟩ := fromBlocks_posSemidef_blocks h
  have h1 := fourfold_normSq_trace_identity h (-1) (-1) (by norm_num) (by norm_num)
  have h2 := fourfold_normSq_trace_identity h (-1) 1 (by norm_num) (by norm_num)
  have him_diff : ((A * C).trace - (Bᴴ * B).trace).im = 0 := by
    rw [Complex.sub_im, im_trace_mul_eq_zero_of_posSemidef hA hC,
      im_eq_zero_of_nonneg (trace_conjTranspose_mul_self_nonneg B), sub_zero]
  have him_rhs : (A.trace * C.trace - Bᴴ.trace * B.trace).im = 0 := by
    rw [Complex.sub_im, mul_im_of_im_zero (im_eq_zero_of_nonneg hA.trace_nonneg)
        (im_eq_zero_of_nonneg hC.trace_nonneg),
      im_eq_zero_of_nonneg (trace_conjTranspose_mul_trace_nonneg B), sub_zero]
  have hnorm_eq : ‖(A * C).trace - (Bᴴ * B).trace‖ = |((A * C).trace - (Bᴴ * B).trace).re| := by
    have hc : (A * C).trace - (Bᴴ * B).trace = (((A * C).trace - (Bᴴ * B).trace).re : ℂ) :=
      Complex.ext rfl him_diff
    conv_lhs => rw [hc]; rw [Complex.norm_real, Real.norm_eq_abs]
  refine complex_le_of_re_of_im_zero ?_ (Complex.ofReal_im _) him_rhs
  rw [Complex.ofReal_re, hnorm_eq, abs_le]
  exact ⟨by linarith [show -((A * C).trace - (Bᴴ * B).trace).re ≤
      (A.trace * C.trace - Bᴴ.trace * B.trace).re by simpa [sub_eq_add_neg] using h2],
    by simpa [sub_eq_add_neg] using h1⟩

/-- **Kittaneh–Lin block trace norm-difference inequality** (real part form). -/
theorem posSemidef_fromBlocks_norm_trace_mul_sub_le_re {k : Type*} [Fintype k]
    {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef) :
    ‖(A * C).trace - (Bᴴ * B).trace‖ ≤ A.trace.re * C.trace.re - (Bᴴ.trace * B.trace).re := by
  obtain ⟨hA, hC⟩ := fromBlocks_posSemidef_blocks h
  have hre := Complex.re_le_re (posSemidef_fromBlocks_norm_trace_mul_sub_le h)
  rwa [Complex.ofReal_re, Complex.sub_re, mul_re_of_im_zero (im_eq_zero_of_nonneg hA.trace_nonneg)
    (im_eq_zero_of_nonneg hC.trace_nonneg)] at hre

/-- **Kittaneh–Lin block trace sum inequality** (`ComplexOrder` form). -/
theorem posSemidef_fromBlocks_trace_mul_add_le {k : Type*} [Fintype k]
    {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef) :
    (A * C).trace + (Bᴴ * B).trace ≤ A.trace * C.trace + Bᴴ.trace * B.trace := by
  obtain ⟨hA, hC⟩ := fromBlocks_posSemidef_blocks h
  have h1 := fourfold_normSq_trace_identity h 1 (-1) (by norm_num) (by norm_num)
  have him_lhs : ((A * C).trace + (Bᴴ * B).trace).im = 0 := by
    rw [Complex.add_im, im_trace_mul_eq_zero_of_posSemidef hA hC,
      im_eq_zero_of_nonneg (trace_conjTranspose_mul_self_nonneg B), add_zero]
  have him_rhs : (A.trace * C.trace + Bᴴ.trace * B.trace).im = 0 := by
    rw [Complex.add_im, mul_im_of_im_zero (im_eq_zero_of_nonneg hA.trace_nonneg)
        (im_eq_zero_of_nonneg hC.trace_nonneg),
      im_eq_zero_of_nonneg (trace_conjTranspose_mul_trace_nonneg B), add_zero]
  exact complex_le_of_re_of_im_zero (by simpa using h1) him_lhs him_rhs

/-- **Kittaneh–Lin block trace sum inequality** (real part form). -/
theorem posSemidef_fromBlocks_trace_mul_add_le_re {k : Type*} [Fintype k]
    {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef) :
    (A * C).trace.re + (Bᴴ * B).trace.re ≤ A.trace.re * C.trace.re + (Bᴴ.trace * B.trace).re := by
  obtain ⟨hA, hC⟩ := fromBlocks_posSemidef_blocks h
  have hre := Complex.re_le_re (posSemidef_fromBlocks_trace_mul_add_le h)
  rwa [Complex.add_re, Complex.add_re, mul_re_of_im_zero (im_eq_zero_of_nonneg hA.trace_nonneg)
    (im_eq_zero_of_nonneg hC.trace_nonneg)] at hre

/-! ### Kronecker-Power Block Trace Inequalities -/

/-- The Kronecker power commutes with conjugate transpose. -/
@[scoped simp]
theorem conjTranspose_kroneckerPower {R m n : Type*} (κ : Type*) [CommMonoid R] [StarMul R]
    [Fintype κ] (A : Matrix m n R) : (A.kroneckerPower κ)ᴴ = Aᴴ.kroneckerPower κ := by
  ext v u; simp only [conjTranspose_apply, kroneckerPower_apply, star_prod]

/-- The trace of a `κ`-indexed Kronecker power equals `(X.trace) ^ Fintype.card κ`. -/
theorem trace_kroneckerPower_fintype {R m : Type*} (κ : Type*) [CommSemiring R] [Fintype m]
    [Fintype κ] [DecidableEq κ] (X : Matrix m m R) :
    (X.kroneckerPower κ).trace = X.trace ^ Fintype.card κ := by
  simp only [trace, diag_apply, kroneckerPower_apply]
  rw [← Fintype.prod_sum (fun _ i ↦ X i i), Finset.prod_const, Finset.card_univ]

/-- The trace of an `r`-fold Kronecker power equals `X.trace ^ r`. -/
@[scoped simp]
theorem trace_kroneckerPower {R m : Type*} [CommSemiring R] [Fintype m] (r : ℕ)
    (X : Matrix m m R) : (X.kroneckerPower (Fin r)).trace = X.trace ^ r := by
  rw [trace_kroneckerPower_fintype, Fintype.card_fin]

/-- Any Kronecker power of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_kroneckerPower {𝕜 n : Type*} [RCLike 𝕜] [Finite n]
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) (κ : Type*) [Fintype κ] :
    (M.kroneckerPower κ).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  let R : Matrix n n 𝕜 := CFC.sqrt M
  have hR_sq : Rᴴ * R = M := by
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self M hM.nonneg]
  have hpow : M.kroneckerPower κ = (R.kroneckerPower κ)ᴴ * R.kroneckerPower κ := by
    rw [conjTranspose_kroneckerPower, ← kroneckerPower_mul, hR_sq]
  rw [hpow]; exact posSemidef_conjTranspose_mul_self _

/-- For `1 ≤ r`, the $2 \times 2$ block matrix of `r`-fold Kronecker powers is a principal
submatrix of `(fromBlocks A B Bᴴ C).kroneckerPower (Fin r)` via an injective index map. -/
theorem fromBlocks_kroneckerPower_eq_submatrix {k : Type*} {A B C : Matrix k k ℂ}
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ e : (Fin r → k) ⊕ (Fin r → k) → (Fin r → k ⊕ k), Function.Injective e ∧
      ((fromBlocks A B Bᴴ C).kroneckerPower (Fin r)).submatrix e e =
        fromBlocks (A.kroneckerPower (Fin r)) (B.kroneckerPower (Fin r))
          (Bᴴ.kroneckerPower (Fin r)) (C.kroneckerPower (Fin r)) := by
  let e : (Fin r → k) ⊕ (Fin r → k) → (Fin r → k ⊕ k) :=
    Sum.elim (fun v i ↦ Sum.inl (v i)) (fun v i ↦ Sum.inr (v i))
  refine ⟨e, ?_, by ext (v | v) (w | w) <;> simp [e, submatrix_apply, kroneckerPower_apply]⟩
  intro u₁ u₂ hu; rcases u₁ with v₁ | v₁ <;> rcases u₂ with v₂ | v₂
  · congr 1; ext i; exact Sum.inl.inj (congrFun hu i)
  · have h0 := congrFun hu ⟨0, hr⟩; simp [e] at h0
  · have h0 := congrFun hu ⟨0, hr⟩; simp [e] at h0
  · congr 1; ext i; exact Sum.inr.inj (congrFun hu i)

/-- For `1 ≤ r`, the $2 \times 2$ block matrix of `r`-fold Kronecker powers of blocks of a
positive semidefinite block matrix is positive semidefinite. -/
theorem posSemidef_fromBlocks_kroneckerPower {k : Type*} [Finite k]
    {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef) {r : ℕ} (hr : 1 ≤ r) :
    (fromBlocks (A.kroneckerPower (Fin r)) (B.kroneckerPower (Fin r))
      (B.kroneckerPower (Fin r))ᴴ (C.kroneckerPower (Fin r))).PosSemidef := by
  obtain ⟨e, _, he⟩ := fromBlocks_kroneckerPower_eq_submatrix (A := A) (B := B) (C := C) hr
  rw [conjTranspose_kroneckerPower, ← he]; exact (posSemidef_kroneckerPower h (Fin r)).submatrix e

/-- **Kronecker-power block trace norm-difference inequality** (`ComplexOrder` form). -/
theorem posSemidef_fromBlocks_norm_trace_mul_pow_sub_le {k : Type*} [Fintype k]
    {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef) {r : ℕ} (hr : 1 ≤ r) :
    ((‖(A * C).trace ^ r - (Bᴴ * B).trace ^ r‖ : ℝ) : ℂ) ≤
      (A.trace * C.trace) ^ r - (Bᴴ.trace * B.trace) ^ r := by
  have hblk := posSemidef_fromBlocks_norm_trace_mul_sub_le
    (posSemidef_fromBlocks_kroneckerPower h hr)
  simpa [conjTranspose_kroneckerPower, ← kroneckerPower_mul, mul_pow] using hblk

/-- **Kronecker-power block trace norm-difference inequality** (real part form). -/
theorem posSemidef_fromBlocks_norm_trace_mul_pow_sub_le_re {k : Type*} [Fintype k]
    {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef) {r : ℕ} (hr : 1 ≤ r) :
    ‖(A * C).trace ^ r - (Bᴴ * B).trace ^ r‖ ≤
      (A.trace.re * C.trace.re) ^ r - (Bᴴ.trace * B.trace).re ^ r := by
  obtain ⟨hA, hC⟩ := fromBlocks_posSemidef_blocks h
  have hre := Complex.re_le_re (posSemidef_fromBlocks_norm_trace_mul_pow_sub_le h hr)
  have hAim := im_eq_zero_of_nonneg hA.trace_nonneg
  have hCim := im_eq_zero_of_nonneg hC.trace_nonneg
  rwa [Complex.ofReal_re, Complex.sub_re,
    pow_re_of_im_eq_zero (mul_im_of_im_zero hAim hCim) r, mul_re_of_im_zero hAim hCim,
    pow_re_of_im_eq_zero (im_eq_zero_of_nonneg (trace_conjTranspose_mul_trace_nonneg B)) r] at hre

/-- **Kronecker-power block trace sum inequality** (`ComplexOrder` form). -/
theorem posSemidef_fromBlocks_trace_mul_pow_add_le {k : Type*} [Fintype k]
    {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef) {r : ℕ} (hr : 1 ≤ r) :
    (A * C).trace ^ r + (Bᴴ * B).trace ^ r ≤
      (A.trace * C.trace) ^ r + (Bᴴ.trace * B.trace) ^ r := by
  have hblk := posSemidef_fromBlocks_trace_mul_add_le (posSemidef_fromBlocks_kroneckerPower h hr)
  simpa [conjTranspose_kroneckerPower, ← kroneckerPower_mul, mul_pow] using hblk

/-- **Kronecker-power block trace sum inequality** (real part form). -/
theorem posSemidef_fromBlocks_trace_mul_pow_add_le_re {k : Type*} [Fintype k]
    {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef) {r : ℕ} (hr : 1 ≤ r) :
    (A * C).trace.re ^ r + (Bᴴ * B).trace.re ^ r ≤
      (A.trace.re * C.trace.re) ^ r + (Bᴴ.trace * B.trace).re ^ r := by
  obtain ⟨hA, hC⟩ := fromBlocks_posSemidef_blocks h
  have hre := Complex.re_le_re (posSemidef_fromBlocks_trace_mul_pow_add_le h hr)
  have hAim := im_eq_zero_of_nonneg hA.trace_nonneg
  have hCim := im_eq_zero_of_nonneg hC.trace_nonneg
  rwa [Complex.add_re, Complex.add_re,
    pow_re_of_im_eq_zero (im_trace_mul_eq_zero_of_posSemidef hA hC) r,
    pow_re_of_im_eq_zero (im_eq_zero_of_nonneg (trace_conjTranspose_mul_self_nonneg B)) r,
    pow_re_of_im_eq_zero (mul_im_of_im_zero hAim hCim) r, mul_re_of_im_zero hAim hCim,
    pow_re_of_im_eq_zero (im_eq_zero_of_nonneg (trace_conjTranspose_mul_trace_nonneg B)) r] at hre

/-! ### Elementary Symmetric Eigenvalue Functions and Compound-Matrix Inequalities -/

/-- The `t`-th elementary symmetric polynomial of the eigenvalues (roots of `X.charpoly` counted
with algebraic multiplicity) of a complex square matrix `X`. -/
def eigenEsymm {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix k k ℂ) (t : ℕ) : ℂ :=
  X.charpoly.roots.esymm t

/-- Definitional expansion of `eigenEsymm`. -/
theorem eigenEsymm_def {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix k k ℂ) (t : ℕ) :
    eigenEsymm X t = X.charpoly.roots.esymm t := by rfl

/-- The `0`-th elementary symmetric eigenvalue polynomial is `1`. -/
@[simp] theorem eigenEsymm_zero {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix k k ℂ) :
    eigenEsymm X 0 = 1 := by exact Multiset.esymm_zero _

/-- The `1`-st elementary symmetric eigenvalue polynomial equals the trace. -/
@[simp] theorem eigenEsymm_one_eq_trace {k : Type*} [Fintype k] [DecidableEq k]
    (X : Matrix k k ℂ) : eigenEsymm X 1 = X.trace := by
  rw [eigenEsymm_def, Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map]
  simp [trace_eq_sum_roots_charpoly]

/-- The `Fintype.card k`-th elementary symmetric eigenvalue polynomial equals the determinant. -/
@[simp] theorem eigenEsymm_card_eq_det {k : Type*} [Fintype k] [DecidableEq k]
    (X : Matrix k k ℂ) : eigenEsymm X (Fintype.card k) = X.det := by
  have hcard : X.charpoly.roots.card = Fintype.card k := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits X.charpoly),
      charpoly_natDegree_eq_dim]
  rw [eigenEsymm_def, Multiset.esymm, ← hcard, Multiset.powersetCard_self,
    Multiset.map_singleton, Multiset.sum_singleton, det_eq_prod_roots_charpoly]

/-- For `Fintype.card k < t`, the `t`-th elementary symmetric eigenvalue polynomial vanishes. -/
theorem eigenEsymm_of_card_lt {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix k k ℂ)
    {t : ℕ} (ht : Fintype.card k < t) : eigenEsymm X t = 0 := by
  have hcard : X.charpoly.roots.card < t := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits X.charpoly),
      charpoly_natDegree_eq_dim]; exact ht
  rw [eigenEsymm_def]; exact Multiset.esymm_of_card_lt hcard

/-- Taking the conjugate transpose conjugates every elementary symmetric eigenvalue polynomial. -/
@[simp] theorem eigenEsymm_conjTranspose {k : Type*} [Fintype k] [DecidableEq k]
    (X : Matrix k k ℂ) (t : ℕ) : eigenEsymm Xᴴ t = star (eigenEsymm X t) := by
  have hX : Xᴴ = Xᵀ.map (starRingEnd ℂ) := by ext i j; rfl
  have hroots : Xᴴ.charpoly.roots = X.charpoly.roots.map (starRingEnd ℂ) := by
    rw [hX, charpoly_map, charpoly_transpose,
      (IsAlgClosed.splits X.charpoly).roots_map (starRingEnd ℂ)]
  rw [eigenEsymm_def, eigenEsymm_def, hroots, Multiset.esymm, Multiset.esymm,
    Multiset.powersetCard_map, Multiset.map_map, RCLike.star_def, map_multiset_sum,
    Multiset.map_map]
  congr 1; exact Multiset.map_congr rfl fun s _ ↦ by simp [map_multiset_prod]

/-- Commutativity of `eigenEsymm` on a matrix product: `e_t(X * Y) = e_t(Y * X)`. -/
theorem eigenEsymm_mul_comm {k : Type*} [Fintype k] [DecidableEq k]
    (X Y : Matrix k k ℂ) (t : ℕ) : eigenEsymm (X * Y) t = eigenEsymm (Y * X) t := by
  rw [eigenEsymm_def, eigenEsymm_def, charpoly_mul_comm]

/-- Reindexing row and column indices by an equivalence preserves `eigenEsymm`. -/
theorem eigenEsymm_reindex {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (e : m ≃ k) (X : Matrix k k ℂ) (t : ℕ) : eigenEsymm (X.submatrix e e) t = eigenEsymm X t := by
  rw [eigenEsymm_def, eigenEsymm_def]
  have hchar : (X.submatrix e e).charpoly = X.charpoly := by
    simpa [reindex_apply] using charpoly_reindex e.symm X
  rw [hchar]

/-- Every complex square matrix admits a `k`-indexed enumeration of `X.charpoly.roots`. -/
theorem exists_eigenvalue_enum_charpoly {k : Type*} [Fintype k] [DecidableEq k]
    (X : Matrix k k ℂ) : ∃ lam : k → ℂ, Finset.univ.val.map lam = X.charpoly.roots := by
  have hlen : X.charpoly.roots.toList.length = Fintype.card k := by
    rw [Multiset.length_toList, Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits X.charpoly),
      charpoly_natDegree_eq_dim]
  let e := Fintype.equivFin k
  let f : Fin (Fintype.card k) → ℂ :=
    fun j ↦ X.charpoly.roots.toList[j]'(by rw [hlen]; exact j.isLt)
  refine ⟨fun i ↦ f (e i), ?_⟩
  have hbij : Finset.univ.val.map (fun i ↦ f (e i)) = Finset.univ.val.map f := by
    conv_rhs => rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]; simp
  have hlist : List.ofFn f = X.charpoly.roots.toList :=
    List.ext_getElem (by simp [hlen]) fun j _ _ ↦ by simp [f]
  rw [hbij, Fin.univ_val_map, hlist, Multiset.coe_toList]

/-- For any enumeration `lam : k → ℂ` of `X.charpoly.roots`, `eigenEsymm X t` equals
`∑ s ∈ univ.powersetCard t, ∏ i ∈ s, lam i`. -/
theorem eigenEsymm_eq_sum_powersetCard {k : Type*} [Fintype k] [DecidableEq k]
    (X : Matrix k k ℂ) (t : ℕ) {lam : k → ℂ} (hlam : Finset.univ.val.map lam = X.charpoly.roots) :
    eigenEsymm X t = ∑ s ∈ Finset.univ.powersetCard t, ∏ i ∈ s, lam i := by
  rw [eigenEsymm_def, ← hlam, Finset.esymm_map_val]

/-- For positive semidefinite matrices `A` and `C`, `eigenEsymm (A * C) t` is real and
nonnegative. -/
theorem eigenEsymm_nonneg_of_posSemidef_mul {k : Type*} [Fintype k] [DecidableEq k]
    {A C : Matrix k k ℂ} (hA : A.PosSemidef) (hC : C.PosSemidef) (t : ℕ) :
    0 ≤ eigenEsymm (A * C) t := by
  let R : Matrix k k ℂ := CFC.sqrt A
  have hR_herm : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  let M : Matrix k k ℂ := R * C * Rᴴ
  have hM : M.PosSemidef := hC.mul_mul_conjTranspose_same R
  have hchar : (A * C).charpoly = M.charpoly := by
    calc (A * C).charpoly = (R * (R * C)).charpoly := by
          rw [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA.nonneg]
      _ = (R * C * R).charpoly := by rw [charpoly_mul_comm]
      _ = M.charpoly := by dsimp [M]; rw [hR_herm]
  rw [eigenEsymm_def, hchar, hM.isHermitian.roots_charpoly_eq_eigenvalues, Finset.esymm_map_val]
  exact Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun i _ ↦
    RCLike.ofReal_nonneg.mpr (hM.eigenvalues_nonneg i)

private lemma im_eigenEsymm_eq_zero_of_posSemidef {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℂ} (hA : A.PosSemidef) (t : ℕ) : (eigenEsymm A t).im = 0 := by
  have hnn := eigenEsymm_nonneg_of_posSemidef_mul hA (PosSemidef.one (n := k)) t
  rw [Matrix.mul_one] at hnn; exact im_eq_zero_of_nonneg hnn

private lemma trace_compoundMatrix_eq_sum_minors {k : ℕ} (t : ℕ) (X : Matrix (Fin k) (Fin k) ℂ) :
    (compoundMatrix t X).trace =
      ∑ s ∈ Finset.univ.powersetCard t,
        (X.submatrix (Subtype.val : s → Fin k) Subtype.val).det := by
  classical
  simp only [trace, diag_apply, compoundMatrix_apply]
  refine Finset.sum_bij (fun (I : Fin t ↪o Fin k) _ ↦ Finset.univ.image I)
    (fun I _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_image_of_injective _ I.injective, Finset.card_fin]⟩)
    (fun _ _ _ _ himg ↦ OrderEmbedding.eq_of_range_eq (by
      ext x; simpa using congrArg (x ∈ ·) himg))
    (fun s hs ↦ ?_) (fun I _ ↦ ?_)
  · have hs_card : s.card = t := (Finset.mem_powersetCard.mp hs).2
    refine ⟨s.orderEmbOfFin hs_card, Finset.mem_univ _, ?_⟩
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun hx ↦ ⟨(s.orderIsoOfFin hs_card).symm ⟨x, hx⟩, ?_⟩⟩
    · rintro ⟨i, rfl⟩
      rw [← Finset.coe_orderIsoOfFin_apply s hs_card i]; exact (s.orderIsoOfFin hs_card i).2
    · rw [← Finset.coe_orderIsoOfFin_apply s hs_card]
      exact congrArg Subtype.val ((s.orderIsoOfFin hs_card).apply_symm_apply ⟨x, hx⟩)
  · let e : Fin t ≃ Finset.univ.image I := Equiv.ofBijective
      (fun i ↦ ⟨I i, Finset.mem_image_of_mem I (Finset.mem_univ i)⟩)
      ⟨fun _ _ h ↦ I.injective (congrArg Subtype.val h),
        fun ⟨_, hy⟩ ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hy; ⟨i, Subtype.ext hi⟩⟩
    have hsub : (X.submatrix (Subtype.val : Finset.univ.image I → Fin k) Subtype.val).submatrix
        e e = X.submatrix I I := by ext i j; rfl
    rw [← hsub, Matrix.det_submatrix_equiv_self e]

private lemma trace_compoundMatrix_eq_eigenEsymm_of_le {k t : ℕ}
    (X : Matrix (Fin k) (Fin k) ℂ) (ht : t ≤ k) :
    (compoundMatrix t X).trace = eigenEsymm X t := by
  rw [trace_compoundMatrix_eq_sum_minors]
  have h1 := X.charpoly_coeff_eq_sum_minors t (by simpa [Fintype.card_fin] using ht)
  have h2 := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits X.charpoly)
    (k := k - t) (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
  rw [X.charpoly_monic.leadingCoeff, one_mul, charpoly_natDegree_eq_dim, Fintype.card_fin,
    Nat.sub_sub_self ht] at h2
  rw [Fintype.card_fin] at h1
  have heq : (-1 : ℂ) ^ t * ∑ s ∈ Finset.univ.powersetCard t,
      (X.submatrix (Subtype.val : s → Fin k) Subtype.val).det =
      (-1 : ℂ) ^ t * eigenEsymm X t := by rw [← h1, h2, eigenEsymm_def]
  exact mul_left_cancel₀ (pow_ne_zero t (by norm_num)) heq

/-- The trace of the `t`-th compound matrix `compoundMatrix t X` equals `eigenEsymm X t`. -/
theorem trace_compoundMatrix_eq_eigenEsymm {k : ℕ} (t : ℕ) (X : Matrix (Fin k) (Fin k) ℂ) :
    (compoundMatrix t X).trace = eigenEsymm X t := by
  by_cases ht : t ≤ k
  · exact trace_compoundMatrix_eq_eigenEsymm_of_le X ht
  · have hEmpty : IsEmpty (Fin t ↪o Fin k) := ⟨fun I ↦ by
      have hcard := Fintype.card_le_of_injective I I.injective
      simp only [Fintype.card_fin] at hcard; omega⟩
    rw [eigenEsymm_of_card_lt X (by simpa [Fintype.card_fin] using Nat.lt_of_not_ge ht)]
    simp [trace]

private def castAddOrderEmb (k : ℕ) : Fin k ↪o Fin (k + k) where
  toFun := Fin.castAdd k; inj' := Fin.castAdd_injective k k; map_rel_iff' := Iff.rfl

private def natAddOrderEmb (k : ℕ) : Fin k ↪o Fin (k + k) where
  toFun := Fin.natAdd k; inj' := Fin.natAdd_injective k k; map_rel_iff' := by intro a b; simp

@[simp] private lemma castAddOrderEmb_apply (k : ℕ) (i : Fin k) :
    castAddOrderEmb k i = Fin.castAdd k i := by rfl

@[simp] private lemma natAddOrderEmb_apply (k : ℕ) (i : Fin k) :
    natAddOrderEmb k i = Fin.natAdd k i := by rfl

/-- For `1 ≤ t`, the $2 \times 2$ block matrix of `t`-th compound matrices is a principal
submatrix of `compoundMatrix t` of the `Fin (k + k)` block matrix via an injective map. -/
theorem fromBlocks_compoundMatrix_eq_submatrix {k : ℕ} (A B C : Matrix (Fin k) (Fin k) ℂ)
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ e : (Fin t ↪o Fin k) ⊕ (Fin t ↪o Fin k) → (Fin t ↪o Fin (k + k)), Function.Injective e ∧
      (compoundMatrix t ((fromBlocks A B Bᴴ C).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm)).submatrix e e =
        fromBlocks (compoundMatrix t A) (compoundMatrix t B)
          (compoundMatrix t B)ᴴ (compoundMatrix t C) := by
  let e : (Fin t ↪o Fin k) ⊕ (Fin t ↪o Fin k) → (Fin t ↪o Fin (k + k)) :=
    Sum.elim (fun I ↦ I.trans (castAddOrderEmb k)) (fun I ↦ I.trans (natAddOrderEmb k))
  have h_inl : ∀ (I : Fin t ↪o Fin k) (a : Fin t),
      finSumFinEquiv.symm (I.trans (castAddOrderEmb k) a) = Sum.inl (I a) := fun I a ↦
    finSumFinEquiv_symm_apply_castAdd (I a)
  have h_inr : ∀ (I : Fin t ↪o Fin k) (a : Fin t),
      finSumFinEquiv.symm (I.trans (natAddOrderEmb k) a) = Sum.inr (I a) := fun I a ↦
    finSumFinEquiv_symm_apply_natAdd (I a)
  refine ⟨e, ?_, ?_⟩
  · intro u₁ u₂ hu; rcases u₁ with I₁ | I₁ <;> rcases u₂ with I₂ | I₂
    · congr 1; ext i; simpa [e] using congrArg (fun f : Fin t ↪o Fin (k + k) ↦ (f i).val) hu
    · have h0 := congrArg (fun f : Fin t ↪o Fin (k + k) ↦ (f ⟨0, ht⟩).val) hu
      have hlt := (I₁ ⟨0, ht⟩).isLt; simp [e] at h0; omega
    · have h0 := congrArg (fun f : Fin t ↪o Fin (k + k) ↦ (f ⟨0, ht⟩).val) hu
      have hlt := (I₂ ⟨0, ht⟩).isLt; simp [e] at h0; omega
    · congr 1; ext i
      have hi := congrArg (fun f : Fin t ↪o Fin (k + k) ↦ (f i).val) hu
      simp only [e, Sum.elim_inr, RelEmbedding.trans_apply, natAddOrderEmb_apply,
        Fin.val_natAdd, add_right_inj] at hi; exact hi
  · ext (I | I) (J | J)
    · simp only [submatrix_apply, e, Sum.elim_inl, compoundMatrix_apply, fromBlocks_apply₁₁]
      congr 1; ext a b; simp only [submatrix_apply, h_inl, fromBlocks_apply₁₁]
    · simp only [submatrix_apply, e, Sum.elim_inl, Sum.elim_inr, compoundMatrix_apply,
        fromBlocks_apply₁₂]
      congr 1; ext a b; simp only [submatrix_apply, h_inl, h_inr, fromBlocks_apply₁₂]
    · simp only [submatrix_apply, e, Sum.elim_inr, Sum.elim_inl, compoundMatrix_apply,
        fromBlocks_apply₂₁, compoundMatrix_conjTranspose]
      congr 1; ext a b; simp only [submatrix_apply, h_inl, h_inr, fromBlocks_apply₂₁]
    · simp only [submatrix_apply, e, Sum.elim_inr, compoundMatrix_apply, fromBlocks_apply₂₂]
      congr 1; ext a b; simp only [submatrix_apply, h_inr, fromBlocks_apply₂₂]

/-- For `1 ≤ t`, the $2 \times 2$ block matrix of `t`-th compound matrices of blocks of a
positive semidefinite block matrix is positive semidefinite. -/
theorem posSemidef_fromBlocks_compoundMatrix {k : ℕ} {A B C : Matrix (Fin k) (Fin k) ℂ}
    (h : (fromBlocks A B Bᴴ C).PosSemidef) {t : ℕ} (ht : 1 ≤ t) :
    (fromBlocks (compoundMatrix t A) (compoundMatrix t B)
      (compoundMatrix t B)ᴴ (compoundMatrix t C)).PosSemidef := by
  obtain ⟨e, _, he⟩ := fromBlocks_compoundMatrix_eq_submatrix A B C ht
  rw [← he]; exact ((h.submatrix finSumFinEquiv.symm).compoundMatrix_posSemidef t).submatrix e

/-- **Compound-matrix block trace norm-difference inequality** on `Fin k` (`ComplexOrder` form). -/
theorem posSemidef_fromBlocks_norm_eigenEsymm_mul_sub_le_fin {k : ℕ}
    {A B C : Matrix (Fin k) (Fin k) ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef)
    {t : ℕ} (ht : 1 ≤ t ∧ t ≤ k) :
    ((‖eigenEsymm (A * C) t - eigenEsymm (Bᴴ * B) t‖ : ℝ) : ℂ) ≤
      eigenEsymm A t * eigenEsymm C t - eigenEsymm Bᴴ t * eigenEsymm B t := by
  have hblk := posSemidef_fromBlocks_norm_trace_mul_sub_le
    (posSemidef_fromBlocks_compoundMatrix h ht.1)
  simpa [compoundMatrix_conjTranspose, ← compoundMatrix_mul,
    trace_compoundMatrix_eq_eigenEsymm_of_le _ ht.2] using hblk

/-- **Compound-matrix block trace sum inequality** on `Fin k` (`ComplexOrder` form). -/
theorem posSemidef_fromBlocks_eigenEsymm_mul_add_le_fin {k : ℕ}
    {A B C : Matrix (Fin k) (Fin k) ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef)
    {t : ℕ} (ht : 1 ≤ t ∧ t ≤ k) :
    eigenEsymm (A * C) t + eigenEsymm (Bᴴ * B) t ≤
      eigenEsymm A t * eigenEsymm C t + eigenEsymm Bᴴ t * eigenEsymm B t := by
  have hblk := posSemidef_fromBlocks_trace_mul_add_le (posSemidef_fromBlocks_compoundMatrix h ht.1)
  simpa [compoundMatrix_conjTranspose, ← compoundMatrix_mul,
    trace_compoundMatrix_eq_eigenEsymm_of_le _ ht.2] using hblk

private lemma fromBlocks_submatrix_equiv_posSemidef {k m : Type*}
    (e : m ≃ k) {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef) :
    (fromBlocks (A.submatrix e e) (B.submatrix e e)
      (B.submatrix e e)ᴴ (C.submatrix e e)).PosSemidef := by
  have hsub : (fromBlocks A B Bᴴ C).submatrix (Sum.map e e) (Sum.map e e) =
      fromBlocks (A.submatrix e e) (B.submatrix e e) (B.submatrix e e)ᴴ (C.submatrix e e) := by
    ext (i | i) (j | j) <;> simp [submatrix_apply, conjTranspose_apply]
  exact hsub ▸ h.submatrix (Sum.map e e)

private lemma eigenEsymm_submatrix_mul {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m]
    [DecidableEq m] (e : m ≃ k) (X Y : Matrix k k ℂ) (t : ℕ) :
    eigenEsymm (X.submatrix e e * Y.submatrix e e) t = eigenEsymm (X * Y) t := by
  rw [← submatrix_mul X Y e e e e.bijective, eigenEsymm_reindex]

/-- **Compound-matrix block trace norm-difference inequality** (`ComplexOrder` form). -/
theorem posSemidef_fromBlocks_norm_eigenEsymm_mul_sub_le {k : Type*} [Fintype k] [DecidableEq k]
    {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef)
    {t : ℕ} (ht : 1 ≤ t ∧ t ≤ Fintype.card k) :
    ((‖eigenEsymm (A * C) t - eigenEsymm (Bᴴ * B) t‖ : ℝ) : ℂ) ≤
      eigenEsymm A t * eigenEsymm C t - eigenEsymm Bᴴ t * eigenEsymm B t := by
  let e : Fin (Fintype.card k) ≃ k := (Fintype.equivFin k).symm
  have hfin := posSemidef_fromBlocks_norm_eigenEsymm_mul_sub_le_fin
    (fromBlocks_submatrix_equiv_posSemidef e h) ht
  rwa [eigenEsymm_submatrix_mul e A C t, conjTranspose_submatrix,
    eigenEsymm_submatrix_mul e Bᴴ B t, eigenEsymm_reindex, eigenEsymm_reindex,
    eigenEsymm_reindex, eigenEsymm_reindex] at hfin

/-- **Compound-matrix block trace norm-difference inequality** (real part form). -/
theorem posSemidef_fromBlocks_norm_eigenEsymm_mul_sub_le_re {k : Type*} [Fintype k]
    [DecidableEq k] {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef)
    {t : ℕ} (ht : 1 ≤ t ∧ t ≤ Fintype.card k) :
    ‖eigenEsymm (A * C) t - eigenEsymm (Bᴴ * B) t‖ ≤
      (eigenEsymm A t).re * (eigenEsymm C t).re - (eigenEsymm Bᴴ t * eigenEsymm B t).re := by
  obtain ⟨hA, hC⟩ := fromBlocks_posSemidef_blocks h
  have hre := Complex.re_le_re (posSemidef_fromBlocks_norm_eigenEsymm_mul_sub_le h ht)
  rwa [Complex.ofReal_re, Complex.sub_re,
    mul_re_of_im_zero (im_eigenEsymm_eq_zero_of_posSemidef hA t)
      (im_eigenEsymm_eq_zero_of_posSemidef hC t)] at hre

/-- **Compound-matrix block trace sum inequality** (`ComplexOrder` form). -/
theorem posSemidef_fromBlocks_eigenEsymm_mul_add_le {k : Type*} [Fintype k] [DecidableEq k]
    {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef)
    {t : ℕ} (ht : 1 ≤ t ∧ t ≤ Fintype.card k) :
    eigenEsymm (A * C) t + eigenEsymm (Bᴴ * B) t ≤
      eigenEsymm A t * eigenEsymm C t + eigenEsymm Bᴴ t * eigenEsymm B t := by
  let e : Fin (Fintype.card k) ≃ k := (Fintype.equivFin k).symm
  have hfin := posSemidef_fromBlocks_eigenEsymm_mul_add_le_fin
    (fromBlocks_submatrix_equiv_posSemidef e h) ht
  rwa [eigenEsymm_submatrix_mul e A C t, conjTranspose_submatrix,
    eigenEsymm_submatrix_mul e Bᴴ B t, eigenEsymm_reindex, eigenEsymm_reindex,
    eigenEsymm_reindex, eigenEsymm_reindex] at hfin

/-- **Compound-matrix block trace sum inequality** (real part form). -/
theorem posSemidef_fromBlocks_eigenEsymm_mul_add_le_re {k : Type*} [Fintype k] [DecidableEq k]
    {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef)
    {t : ℕ} (ht : 1 ≤ t ∧ t ≤ Fintype.card k) :
    (eigenEsymm (A * C) t).re + (eigenEsymm (Bᴴ * B) t).re ≤
      (eigenEsymm A t).re * (eigenEsymm C t).re + (eigenEsymm Bᴴ t * eigenEsymm B t).re := by
  obtain ⟨hA, hC⟩ := fromBlocks_posSemidef_blocks h
  have hre := Complex.re_le_re (posSemidef_fromBlocks_eigenEsymm_mul_add_le h ht)
  rwa [Complex.add_re, Complex.add_re,
    mul_re_of_im_zero (im_eigenEsymm_eq_zero_of_posSemidef hA t)
      (im_eigenEsymm_eq_zero_of_posSemidef hC t)] at hre

/-! ### Concrete `Fin 2` Non-Hermitian Witnesses -/

private def witnessBFinTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Complex.I else 1) else (if j = 0 then 0 else 1)

private lemma witness_posSemidef_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := witnessBFinTwo
    let C : Matrix (Fin 2) (Fin 2) ℂ := Bᴴ * B + 1
    (fromBlocks A B Bᴴ C).PosSemidef ∧ B ≠ Bᴴ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · have hfac : fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) witnessBFinTwo
        witnessBFinTwoᴴ (witnessBFinTwoᴴ * witnessBFinTwo + 1) =
        (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) witnessBFinTwo 0 1)ᴴ *
          fromBlocks 1 witnessBFinTwo 0 1 := by
      rw [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero, fromBlocks_multiply]
      simp
    exact hfac ▸ posSemidef_conjTranspose_mul_self _
  · have h00 := congrFun (congrFun h 0) 0
    simp [witnessBFinTwo, Complex.ext_iff] at h00; norm_num at h00

private lemma witness_traces_fin_two :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) * (witnessBFinTwoᴴ * witnessBFinTwo + 1)).trace = 5 ∧
      (witnessBFinTwoᴴ * witnessBFinTwo).trace = 3 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re *
        (witnessBFinTwoᴴ * witnessBFinTwo + 1).trace.re = 10 ∧
      (witnessBFinTwoᴴ.trace * witnessBFinTwo.trace).re = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp [witnessBFinTwo, trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- Concrete `Fin 2` witness with `B ≠ Bᴴ` and non-real `B.trace` strictly separating both
Kittaneh–Lin block trace inequalities. -/
theorem exists_blockTrace_witness_fin_two :
    ∃ A B C : Matrix (Fin 2) (Fin 2) ℂ,
      (fromBlocks A B Bᴴ C).PosSemidef ∧ B ≠ Bᴴ ∧ B.trace.im ≠ 0 ∧
        ((‖(A * C).trace - (Bᴴ * B).trace‖ : ℝ) : ℂ) ≤ A.trace * C.trace - Bᴴ.trace * B.trace ∧
        (A * C).trace + (Bᴴ * B).trace ≤ A.trace * C.trace + Bᴴ.trace * B.trace ∧
        ‖(A * C).trace - (Bᴴ * B).trace‖ < A.trace.re * C.trace.re - (Bᴴ.trace * B.trace).re := by
  obtain ⟨hM, hBne⟩ := witness_posSemidef_fin_two
  obtain ⟨hAC, hBB, hMul, hBMul⟩ := witness_traces_fin_two
  refine ⟨1, witnessBFinTwo, witnessBFinTwoᴴ * witnessBFinTwo + 1, hM, hBne,
    by simp [witnessBFinTwo, trace, Fin.sum_univ_two],
    posSemidef_fromBlocks_norm_trace_mul_sub_le hM,
    posSemidef_fromBlocks_trace_mul_add_le hM, ?_⟩
  rw [hAC, hBB, hMul, hBMul]; norm_num

/-- Concrete `Fin 2` witness with `B ≠ Bᴴ` verifying the Kronecker-power block trace
inequalities at `r = 2` with strict separation. -/
theorem exists_blockTrace_kroneckerPower_witness_fin_two :
    ∃ A B C : Matrix (Fin 2) (Fin 2) ℂ,
      (fromBlocks A B Bᴴ C).PosSemidef ∧ B ≠ Bᴴ ∧
        ((‖(A * C).trace ^ 2 - (Bᴴ * B).trace ^ 2‖ : ℝ) : ℂ) ≤
          (A.trace * C.trace) ^ 2 - (Bᴴ.trace * B.trace) ^ 2 ∧
        (A * C).trace ^ 2 + (Bᴴ * B).trace ^ 2 ≤
          (A.trace * C.trace) ^ 2 + (Bᴴ.trace * B.trace) ^ 2 ∧
        ‖(A * C).trace ^ 2 - (Bᴴ * B).trace ^ 2‖ <
          (A.trace.re * C.trace.re) ^ 2 - (Bᴴ.trace * B.trace).re ^ 2 := by
  obtain ⟨hM, hBne⟩ := witness_posSemidef_fin_two
  obtain ⟨hAC, hBB, hMul, hBMul⟩ := witness_traces_fin_two
  refine ⟨1, witnessBFinTwo, witnessBFinTwoᴴ * witnessBFinTwo + 1, hM, hBne,
    posSemidef_fromBlocks_norm_trace_mul_pow_sub_le hM (r := 2) (by norm_num),
    posSemidef_fromBlocks_trace_mul_pow_add_le hM (r := 2) (by norm_num), ?_⟩
  rw [hAC, hBB, hMul, hBMul]; norm_num

/-- Concrete `Fin 2` witness with `B ≠ Bᴴ` verifying the elementary symmetric eigenvalue block
inequalities at `t = 1` and `t = 2` (with non-real `eigenEsymm B 2`). -/
theorem exists_blockTrace_eigenEsymm_witness_fin_two :
    ∃ A B C : Matrix (Fin 2) (Fin 2) ℂ,
      (fromBlocks A B Bᴴ C).PosSemidef ∧ B ≠ Bᴴ ∧ (eigenEsymm B 2).im ≠ 0 ∧
        (∀ t ∈ ({1, 2} : Finset ℕ),
          ((‖eigenEsymm (A * C) t - eigenEsymm (Bᴴ * B) t‖ : ℝ) : ℂ) ≤
            eigenEsymm A t * eigenEsymm C t - eigenEsymm Bᴴ t * eigenEsymm B t ∧
          eigenEsymm (A * C) t + eigenEsymm (Bᴴ * B) t ≤
            eigenEsymm A t * eigenEsymm C t + eigenEsymm Bᴴ t * eigenEsymm B t) := by
  obtain ⟨hM, hBne⟩ := witness_posSemidef_fin_two
  refine ⟨1, witnessBFinTwo, witnessBFinTwoᴴ * witnessBFinTwo + 1, hM, hBne, ?_, ?_⟩
  · have hdet : eigenEsymm witnessBFinTwo 2 = witnessBFinTwo.det := by
      simpa using eigenEsymm_card_eq_det witnessBFinTwo
    rw [hdet]; simp [witnessBFinTwo, det_fin_two]
  · intro t ht
    rcases (by simpa using ht : t = 1 ∨ t = 2) with rfl | rfl
    · exact ⟨posSemidef_fromBlocks_norm_eigenEsymm_mul_sub_le hM (t := 1) (by decide),
        posSemidef_fromBlocks_eigenEsymm_mul_add_le hM (t := 1) (by decide)⟩
    · exact ⟨posSemidef_fromBlocks_norm_eigenEsymm_mul_sub_le hM (t := 2) (by decide),
        posSemidef_fromBlocks_eigenEsymm_mul_add_le hM (t := 2) (by decide)⟩

end Papers.arxiv_2003_04520
