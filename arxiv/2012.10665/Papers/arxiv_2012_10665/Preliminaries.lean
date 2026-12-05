

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijith Ajayakumar, Raju K. George,
   "Controllability of LTI Networked Systems with Heterogeneous Dynamics", arXiv:2012.10665v2,
   https://arxiv.org/abs/2012.10665v2, DOI: https://doi.org/10.1007/s00498-022-00340-3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import PaperLib.Optimization.Control.Controllability.Hautus
public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# Preliminaries on Left Eigenpairs, Kronecker Products, Block Matrices, and Jordan Forms

This module develops the foundational linear-algebraic and control-theoretic infrastructure for
heterogeneous networked linear systems, covering left eigenpairs, similarity transport of left
eigenvectors, the Popov–Belevitch–Hautus (PBH) controllability criterion over algebraically closed
fields and over `ℝ` via complexification, Kronecker product zero-product and left-action identities,
product-indexed block-diagonal and block-upper-triangular matrices, conjugation by `T ⊗ₖ 1`, and
upper-triangular Jordan canonical forms together with their existence over any algebraically closed
field.

## Main declarations

All declarations live in `namespace Papers.arxiv_2012_10665`:

* **Left eigenpairs, similarity transport, and PBH**: `IsLeftEigenpair`,
  `isLeftEigenpair_iff_hasEigenvector_transpose`, `mem_spectrum_iff_exists_isLeftEigenpair`,
  `IsLeftEigenpair.linearIndependent`, `isLeftEigenpair_vecMul_of_mul_eq_mul`,
  `IsLeftEigenpair.vecMul_similarity`, `isLeftEigenpair_vecMul_similarity_iff`,
  `isLeftEigenpair_similarity_iff`, `spectrum_eq_of_similarity`,
  `isControllable_iff_forall_isLeftEigenpair`, `isControllable_real_iff_forall_isLeftEigenpair`,
  `exists_not_isControllable_forall_real_isLeftEigenpair`.
* **Kronecker products and rank-one row vectors**: `kroneckerVec`, `kronecker_eq_zero_iff`,
  `kronecker_map`, `kroneckerVec_eq_zero_iff`, `kroneckerVec_vecMul_kronecker`,
  `kroneckerVec_vecMul_kronecker_one`, `kroneckerVec_vecMul_one_kronecker`,
  `kroneckerVec_single_vecMul_kronecker`, `eq_sum_kroneckerVec_single`,
  `sum_kroneckerVec_single_apply`, `linearIndependent_kroneckerVec_single`,
  `LinearIndependent.vecMul_of_isUnit`.
* **Product-indexed block-diagonal and block-triangular matrices**: `prodBlockDiagonal`,
  `prodBlockDiagonal_eq_reindex_blockDiagonal`, `prodBlockDiagonal_const`, `det_prodBlockDiagonal`,
  `isUnit_prodBlockDiagonal_iff`, `prodBlockDiagonal_inv`,
  `commute_kronecker_one_prodBlockDiagonal_iff`,
  `commute_kronecker_one_prodBlockDiagonal_iff_of_isDomain`,
  `isDiag_of_commute_kronecker_one_prodBlockDiagonal`,
  `kronecker_one_mul_add_kronecker_mul_inv`, `blockTriangular_prodBlockDiagonal_add_kronecker`,
  `det_prodBlockDiagonal_add_kronecker_of_isUpperTriangular`,
  `charpoly_prodBlockDiagonal_add_kronecker_of_isUpperTriangular`,
  `spectrum_prodBlockDiagonal_add_kronecker_of_isUpperTriangular`,
  `spectrum_prodBlockDiagonal_add_kronecker_of_similarity`,
  `kroneckerVec_single_vecMul_prodBlockDiagonal_add_kronecker`,
  `isLeftEigenpair_kroneckerVec_single_of_add_kronecker`.
* **Upper Jordan blocks and Jordan canonical form**: `upperJordanBlock`, `upperJordanMatrix`,
  `IsUpperJordanForm`, `HasJordanBlockAt`, `IsMaximalJordanBlockAt`,
  `IsUpperJordanForm.isUpperTriangular`, `IsUpperJordanForm.isDiag_iff`,
  `IsUpperJordanForm.exists_isMaximalJordanBlockAt_of_superdiag_eq_one`,
  `IsUpperJordanForm.not_isDiag_iff_exists_isMaximalJordanBlockAt`,
  `isUpperJordanForm_upperJordanMatrix`, `exists_upperJordanMatrix_similar`,
  `exists_upperJordanForm_similar`.

## Source correspondence

Corresponds to Section 2 (Preliminaries):
* Lemma 2.1 (PBH left-eigenvector controllability test): `IsLeftEigenpair`,
  `isControllable_iff_forall_isLeftEigenpair`, `isControllable_real_iff_forall_isLeftEigenpair`,
  `exists_not_isControllable_forall_real_isLeftEigenpair`.
* Lemma 2.2 (Kronecker product identities): Mathlib's `Matrix.mul_kronecker_mul`,
  `Matrix.inv_kronecker`, `Matrix.IsUnit.kronecker`, `Matrix.add_kronecker`,
  `Matrix.kronecker_add`, together with `kronecker_eq_zero_iff`, `kroneckerVec_eq_zero_iff`, and
  `kroneckerVec_vecMul_kronecker`.
* Lemma 2.3 (Similarity transport of left eigenvectors): `isLeftEigenpair_vecMul_of_mul_eq_mul`,
  `IsLeftEigenpair.vecMul_similarity`, `isLeftEigenpair_vecMul_similarity_iff`,
  `isLeftEigenpair_similarity_iff`, `spectrum_eq_of_similarity`.
-/

@[expose] public section

open scoped Kronecker Matrix Polynomial
open Matrix

namespace Papers.arxiv_2012_10665

/-! ### 1. Left eigenpairs, similarity transport, and PBH criteria -/

section LeftEigenpair

/-- A vector `v` and scalar `lam` form a *left eigenpair* of `A` when `v ≠ 0` and
`v ᵥ* A = lam • v`. -/
def IsLeftEigenpair {n R : Type*} [Fintype n] [Semiring R]
    (A : Matrix n n R) (lam : R) (v : n → R) : Prop :=
  v ≠ 0 ∧ v ᵥ* A = lam • v

/-- Definitional expansion of `IsLeftEigenpair`. -/
theorem isLeftEigenpair_def {n R : Type*} [Fintype n] [Semiring R]
    (A : Matrix n n R) (lam : R) (v : n → R) :
    IsLeftEigenpair A lam v ↔ v ≠ 0 ∧ v ᵥ* A = lam • v := Iff.rfl

@[simp, grind =]
theorem isLeftEigenpair_iff {n R : Type*} [Fintype n] [Semiring R]
    {A : Matrix n n R} {lam : R} {v : n → R} :
    IsLeftEigenpair A lam v ↔ v ≠ 0 ∧ v ᵥ* A = lam • v := Iff.rfl

/-- Nonzeroness of the left eigenvector in an `IsLeftEigenpair`. -/
theorem IsLeftEigenpair.ne_zero {n R : Type*} [Fintype n] [Semiring R]
    {A : Matrix n n R} {lam : R} {v : n → R} (h : IsLeftEigenpair A lam v) : v ≠ 0 :=
  h.1

/-- Eigenvalue equation `v ᵥ* A = lam • v` of an `IsLeftEigenpair`. -/
theorem IsLeftEigenpair.vecMul_eq_smul {n R : Type*} [Fintype n] [Semiring R]
    {A : Matrix n n R} {lam : R} {v : n → R} (h : IsLeftEigenpair A lam v) : v ᵥ* A = lam • v :=
  h.2

/-- `v` is a left eigenvector of `A` with eigenvalue `lam` if and only if `v` is a right
eigenvector of `Aᵀ.toLin'` with eigenvalue `lam`. -/
theorem isLeftEigenpair_iff_hasEigenvector_transpose {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : Matrix n n R} {lam : R} {v : n → R} :
    IsLeftEigenpair A lam v ↔ Module.End.HasEigenvector Aᵀ.toLin' lam v := by
  rw [isLeftEigenpair_iff, Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff,
    Matrix.toLin'_apply, Matrix.mulVec_transpose, and_comm]

/-- Over a field `K`, `lam` lies in `spectrum K A` if and only if `A` admits a left eigenpair
`(lam, v)`. -/
theorem mem_spectrum_iff_exists_isLeftEigenpair {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {A : Matrix n n K} {lam : K} :
    lam ∈ spectrum K A ↔ ∃ v : n → K, IsLeftEigenpair A lam v := by
  rw [← Matrix.spectrum_transpose, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  simp_rw [Matrix.mulVec_transpose, isLeftEigenpair_iff]

/-- Left eigenvectors of `A` associated with pairwise distinct eigenvalues are linearly
independent over any integral domain. -/
theorem IsLeftEigenpair.linearIndependent {n ι R : Type*} [Fintype n]
    [CommRing R] [IsDomain R] {A : Matrix n n R} {lam : ι → R} (hlam : Function.Injective lam)
    {v : ι → n → R} (hv : ∀ i, IsLeftEigenpair A (lam i) (v i)) :
    LinearIndependent R v := by
  classical
  exact Module.End.eigenvectors_linearIndependent' Aᵀ.toLin' lam hlam v fun i ↦
    isLeftEigenpair_iff_hasEigenvector_transpose.mp (hv i)

/-- Mapping a left eigenpair along an injective ring homomorphism preserves `IsLeftEigenpair`. -/
theorem IsLeftEigenpair.map {n R S : Type*} [Fintype n] [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) {A : Matrix n n R} {lam : R} {v : n → R}
    (h : IsLeftEigenpair A lam v) :
    IsLeftEigenpair (A.map f) (f lam) (f ∘ v) := by
  refine ⟨fun h0 ↦ h.1 (funext fun i ↦ hf ?_), ?_⟩
  · simpa [map_zero] using congrFun h0 i
  · ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul, ← map_mul, ← map_sum]
    simpa [Matrix.vecMul, dotProduct] using congrArg f (congrFun h.2 j)

/-- Similarity transport of left eigenpairs under `P * B = A * P` when `P.vecMul` is injective. -/
theorem isLeftEigenpair_vecMul_of_mul_eq_mul {n R : Type*} [Fintype n] [Semiring R]
    {A B P : Matrix n n R} (hP : Function.Injective P.vecMul) (hsim : P * B = A * P)
    {lam : R} {v : n → R} (hv : IsLeftEigenpair A lam v) :
    IsLeftEigenpair B lam (v ᵥ* P) := by
  refine ⟨fun h0 ↦ hv.1 (hP (by simpa [Matrix.zero_vecMul] using h0)), ?_⟩
  rw [Matrix.vecMul_vecMul, hsim, ← Matrix.vecMul_vecMul, hv.2, Matrix.smul_vecMul]

/-- **Similarity transport of left eigenpairs**: if `P` is a unit and `P * B * P⁻¹ = A`, then
every left eigenpair `(lam, v)` of `A` transports to the left eigenpair `(lam, v ᵥ* P)` of `B`. -/
theorem IsLeftEigenpair.vecMul_similarity {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A B P : Matrix n n R} (hP : IsUnit P) (hsim : P * B * P⁻¹ = A)
    {lam : R} {v : n → R} (hv : IsLeftEigenpair A lam v) :
    IsLeftEigenpair B lam (v ᵥ* P) := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPB : P * B = A * P := by
    calc P * B = P * B * (P⁻¹ * P) := by rw [Matrix.nonsing_inv_mul _ hPdet, Matrix.mul_one]
      _ = (P * B * P⁻¹) * P := by simp only [Matrix.mul_assoc]
      _ = A * P := by rw [hsim]
  exact isLeftEigenpair_vecMul_of_mul_eq_mul (Matrix.vecMul_injective_of_isUnit hP) hPB hv

/-- Bidirectional similarity transport of left eigenpairs under `P * B * P⁻¹ = A`. -/
theorem isLeftEigenpair_vecMul_similarity_iff {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A B P : Matrix n n R} (hP : IsUnit P) (hsim : P * B * P⁻¹ = A)
    {lam : R} {v : n → R} :
    IsLeftEigenpair B lam (v ᵥ* P) ↔ IsLeftEigenpair A lam v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.vecMul_similarity hP hsim⟩
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPinv : IsUnit P⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hP
  have hPA : P⁻¹ * A = B * P⁻¹ := by
    calc P⁻¹ * A = P⁻¹ * (P * B * P⁻¹) := by rw [hsim]
      _ = (P⁻¹ * P) * B * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B * P⁻¹ := by rw [Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul]
  have hv := isLeftEigenpair_vecMul_of_mul_eq_mul (Matrix.vecMul_injective_of_isUnit hPinv) hPA h
  rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hPdet, Matrix.vecMul_one] at hv

/-- Left eigenpairs of `B` correspond via `w ↦ w ᵥ* P⁻¹` to left eigenpairs of `A = P * B * P⁻¹`. -/
theorem isLeftEigenpair_similarity_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A B P : Matrix n n R} (hP : IsUnit P) (hsim : P * B * P⁻¹ = A)
    {lam : R} {w : n → R} :
    IsLeftEigenpair B lam w ↔ IsLeftEigenpair A lam (w ᵥ* P⁻¹) := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have h := isLeftEigenpair_vecMul_similarity_iff hP hsim (lam := lam) (v := w ᵥ* P⁻¹)
  rwa [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hPdet, Matrix.vecMul_one] at h

/-- Similar matrices over a field have the same spectrum. -/
theorem spectrum_eq_of_similarity {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A B P : Matrix n n K} (hP : IsUnit P) (hsim : P * B * P⁻¹ = A) :
    spectrum K A = spectrum K B := by
  ext lam
  simp_rw [mem_spectrum_iff_exists_isLeftEigenpair]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v ᵥ* P, hv.vecMul_similarity hP hsim⟩,
    fun ⟨w, hw⟩ ↦ ⟨w ᵥ* P⁻¹, (isLeftEigenpair_similarity_iff hP hsim).mp hw⟩⟩

/-- **PBH controllability criterion over an algebraically closed field**: `(A, B)` is controllable
if and only if every left eigenpair `(lam, v)` of `A` satisfies `v ᵥ* B ≠ 0`. -/
theorem isControllable_iff_forall_isLeftEigenpair {n m K : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Field K] [IsAlgClosed K] {A : Matrix n n K} {B : Matrix n m K} :
    IsControllable A B ↔
      ∀ (lam : K) (v : n → K), IsLeftEigenpair A lam v → v ᵥ* B ≠ 0 := by
  rw [isControllable_iff_pbh]
  simp only [isLeftEigenpair_iff, Matrix.mulVec_transpose]
  exact ⟨fun h lam v hv ↦ h lam v hv.1 hv.2, fun h lam v hv0 hveig ↦ h lam v ⟨hv0, hveig⟩⟩

/-- **PBH controllability criterion for real systems via complexification**: a real pair `(A, B)`
is controllable if and only if every complex left eigenpair `(lam, v)` of
`A.map (algebraMap ℝ ℂ)` satisfies `v ᵥ* (B.map (algebraMap ℝ ℂ)) ≠ 0`. -/
theorem isControllable_real_iff_forall_isLeftEigenpair {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsControllable A B ↔
      ∀ (lam : ℂ) (v : n → ℂ),
        IsLeftEigenpair (A.map (algebraMap ℝ ℂ)) lam v →
          v ᵥ* (B.map (algebraMap ℝ ℂ)) ≠ 0 := by
  rw [isControllable_real_iff_pbh]; simp only [isLeftEigenpair_iff]
  constructor
  · intro h lam v hv
    have htr : Aᵀ.map (algebraMap ℝ ℂ) *ᵥ v = lam • v := by
      simpa [Matrix.transpose_map, Matrix.mulVec_transpose] using hv.2
    simpa [Matrix.transpose_map, Matrix.mulVec_transpose] using h lam v hv.1 htr
  · intro h lam v hv0 hveig
    have hveig' : v ᵥ* (A.map (algebraMap ℝ ℂ)) = lam • v := by
      simpa [Matrix.transpose_map, Matrix.mulVec_transpose] using hveig
    simpa [Matrix.transpose_map, Matrix.mulVec_transpose] using h lam v ⟨hv0, hveig'⟩

/-- **Complexification necessity witness**: there exists an uncontrollable real pair `(A, B)` (a
`2 × 2` rotation matrix with `B = 0`) that satisfies the real-only left-eigenvector PBH condition
vacuously because `A` has no real eigenvalues. -/
theorem exists_not_isControllable_forall_real_isLeftEigenpair :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      ¬ IsControllable A B ∧
        ∀ (lam : ℝ) (v : Fin 2 → ℝ), IsLeftEigenpair A lam v → v ᵥ* B ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, 0, ?_, fun lam v ⟨hv0, hveig⟩ _ ↦ ?_⟩
  · intro hc
    apply isControllable_real_iff_forall_isLeftEigenpair.mp hc Complex.I
      (fun i ↦ if i = 0 then 1 else Complex.I)
    · refine ⟨fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
      ext j; fin_cases j <;> simp [A, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · ext j; simp
  · have h0 := congrFun hveig 0; have h1 := congrFun hveig 1
    simp only [A, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul] at h0 h1
    norm_num at h0 h1
    have hsq : (lam ^ 2 + 1) * v 0 = 0 := by
      calc (lam ^ 2 + 1) * v 0 = lam * (lam * v 0) + v 0 := by ring
        _ = lam * v 1 - (-v 0) := by rw [h0]; ring
        _ = 0 := by rw [h1]; ring
    have hv0' : v 0 = 0 := (mul_eq_zero.mp hsq).resolve_left (by positivity)
    have hv1 : v 1 = 0 := by simpa [hv0'] using h0
    exact hv0 (funext fun i ↦ by fin_cases i <;> assumption)

end LeftEigenpair

/-! ### 2. Kronecker products and rank-one row vectors -/

section Kronecker

/-- A Kronecker product `A ⊗ₖ B` over a `MulZeroClass` with no zero divisors vanishes if and only
if `A = 0` or `B = 0`. -/
theorem kronecker_eq_zero_iff {l m n p R : Type*} [MulZeroClass R] [NoZeroDivisors R]
    {A : Matrix l m R} {B : Matrix n p R} :
    A ⊗ₖ B = 0 ↔ A = 0 ∨ B = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hne
    have hA : ∃ i₁ j₁, A i₁ j₁ ≠ 0 := by by_contra! hall; exact hne.1 (Matrix.ext hall)
    have hB : ∃ i₂ j₂, B i₂ j₂ ≠ 0 := by by_contra! hall; exact hne.2 (Matrix.ext hall)
    rcases hA with ⟨i₁, j₁, hA⟩; rcases hB with ⟨i₂, j₂, hB⟩
    have hzero := congrFun (congrFun h (i₁, i₂)) (j₁, j₂)
    rw [Matrix.kronecker_apply, Matrix.zero_apply] at hzero
    exact mul_ne_zero hA hB hzero
  · rintro (rfl | rfl)
    · exact Matrix.zero_kronecker B
    · exact Matrix.kronecker_zero A

/-- Entrywise application of a multiplicative homomorphism commutes with `⊗ₖ`. -/
theorem kronecker_map {l m n p R S F : Type*} [Mul R] [Mul S]
    [FunLike F R S] [MulHomClass F R S] (f : F) (A : Matrix l m R) (B : Matrix n p R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.map_apply, map_mul]

/-- Rank-one Kronecker product of two vectors `u : m → R` and `v : n → R`, defined pointwise by
`kroneckerVec u v (i, j) = u i * v j`. -/
def kroneckerVec {m n R : Type*} [Mul R] (u : m → R) (v : n → R) : m × n → R :=
  fun p ↦ u p.1 * v p.2

/-- Definitional expansion of `kroneckerVec`. -/
theorem kroneckerVec_def {m n R : Type*} [Mul R] (u : m → R) (v : n → R) :
    kroneckerVec u v = fun p ↦ u p.1 * v p.2 := rfl

/-- Entrywise evaluation of `kroneckerVec`. -/
@[simp, grind =]
theorem kroneckerVec_apply {m n R : Type*} [Mul R] (u : m → R) (v : n → R) (i : m) (j : n) :
    kroneckerVec u v (i, j) = u i * v j := rfl

/-- Left-zero annihilation of `kroneckerVec`. -/
@[simp, grind =]
theorem kroneckerVec_zero_left {m n R : Type*} [MulZeroClass R] (g : n → R) :
    kroneckerVec (0 : m → R) g = 0 := by ext ⟨i, j⟩; simp

/-- Right-zero annihilation of `kroneckerVec`. -/
@[simp, grind =]
theorem kroneckerVec_zero_right {m n R : Type*} [MulZeroClass R] (f : m → R) :
    kroneckerVec f (0 : n → R) = 0 := by ext ⟨i, j⟩; simp

/-- Left-additivity of `kroneckerVec`. -/
theorem kroneckerVec_add_left {m n R : Type*} [Distrib R] (f₁ f₂ : m → R) (g : n → R) :
    kroneckerVec (f₁ + f₂) g = kroneckerVec f₁ g + kroneckerVec f₂ g := by
  ext ⟨i, j⟩; simp [add_mul]

/-- Right-additivity of `kroneckerVec`. -/
theorem kroneckerVec_add_right {m n R : Type*} [Distrib R] (f : m → R) (g₁ g₂ : n → R) :
    kroneckerVec f (g₁ + g₂) = kroneckerVec f g₁ + kroneckerVec f g₂ := by
  ext ⟨i, j⟩; simp [mul_add]

/-- Left-negation of `kroneckerVec`. -/
theorem kroneckerVec_neg_left {m n R : Type*} [NonUnitalNonAssocRing R] (f : m → R) (g : n → R) :
    kroneckerVec (-f) g = -kroneckerVec f g := by ext ⟨i, j⟩; simp

/-- Right-negation of `kroneckerVec`. -/
theorem kroneckerVec_neg_right {m n R : Type*} [NonUnitalNonAssocRing R] (f : m → R) (g : n → R) :
    kroneckerVec f (-g) = -kroneckerVec f g := by ext ⟨i, j⟩; simp

/-- Left scalar compatibility of `kroneckerVec`. -/
theorem kroneckerVec_smul_left {m n R S : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (c : S) (f : m → R) (g : n → R) :
    kroneckerVec (c • f) g = c • kroneckerVec f g := by ext ⟨i, j⟩; simp [smul_mul_assoc]

/-- Right scalar compatibility of `kroneckerVec`. -/
theorem kroneckerVec_smul_right {m n R S : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (c : S) (f : m → R) (g : n → R) :
    kroneckerVec f (c • g) = c • kroneckerVec f g := by ext ⟨i, j⟩; simp [mul_smul_comm]

/-- Finite sums distribute over the left factor of `kroneckerVec`. -/
theorem sum_kroneckerVec_left {ι m n R : Type*} [NonUnitalNonAssocSemiring R]
    (s : Finset ι) (f : ι → m → R) (g : n → R) :
    ∑ i ∈ s, kroneckerVec (f i) g = kroneckerVec (∑ i ∈ s, f i) g := by
  ext ⟨a, b⟩; simp [Finset.sum_apply, Finset.sum_mul]

/-- Finite sums distribute over the right factor of `kroneckerVec`. -/
theorem sum_kroneckerVec_right {ι m n R : Type*} [NonUnitalNonAssocSemiring R]
    (s : Finset ι) (f : m → R) (g : ι → n → R) :
    ∑ j ∈ s, kroneckerVec f (g j) = kroneckerVec f (∑ j ∈ s, g j) := by
  ext ⟨a, b⟩; simp [Finset.sum_apply, Finset.mul_sum]

/-- A rank-one vector `kroneckerVec f g` over a type with no zero divisors vanishes if and only if
`f = 0` or `g = 0`. -/
theorem kroneckerVec_eq_zero_iff {m n R : Type*} [MulZeroClass R] [NoZeroDivisors R]
    {f : m → R} {g : n → R} :
    kroneckerVec f g = 0 ↔ f = 0 ∨ g = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hne
    have hf : ∃ i, f i ≠ 0 := by by_contra! hall; exact hne.1 (funext hall)
    have hg : ∃ j, g j ≠ 0 := by by_contra! hall; exact hne.2 (funext hall)
    rcases hf with ⟨i, hi⟩; rcases hg with ⟨j, hj⟩
    have hzero := congrFun h (i, j); rw [kroneckerVec_apply, Pi.zero_apply] at hzero
    exact mul_ne_zero hi hj hzero
  · rintro (rfl | rfl) <;> simp

/-- Postcomposition with a multiplicative homomorphism commutes with `kroneckerVec`. -/
theorem kroneckerVec_map {m n R S F : Type*} [Mul R] [Mul S]
    [FunLike F R S] [MulHomClass F R S] (f : F) (u : m → R) (v : n → R) :
    f ∘ kroneckerVec u v = kroneckerVec (f ∘ u) (f ∘ v) := by ext ⟨i, j⟩; simp [map_mul]

/-- Left action of `A ⊗ₖ B` on `kroneckerVec u v` gives `kroneckerVec (u ᵥ* A) (v ᵥ* B)`. -/
theorem kroneckerVec_vecMul_kronecker {l m n p R : Type*} [CommSemiring R]
    [Fintype l] [Fintype n] (u : l → R) (v : n → R) (A : Matrix l m R) (B : Matrix n p R) :
    kroneckerVec u v ᵥ* (A ⊗ₖ B) = kroneckerVec (u ᵥ* A) (v ᵥ* B) := by
  ext ⟨j₁, j₂⟩
  simp only [Matrix.vecMul, dotProduct, kroneckerVec_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    mul_mul_mul_comm (u a) (v b) (A a j₁) (B b j₂)

/-- Left action of `A ⊗ₖ 1` on `kroneckerVec u v`. -/
theorem kroneckerVec_vecMul_kronecker_one {l m n R : Type*} [CommSemiring R]
    [Fintype l] [Fintype n] [DecidableEq n] (u : l → R) (v : n → R) (A : Matrix l m R) :
    kroneckerVec u v ᵥ* (A ⊗ₖ (1 : Matrix n n R)) = kroneckerVec (u ᵥ* A) v := by
  rw [kroneckerVec_vecMul_kronecker, Matrix.vecMul_one]

/-- Left action of `1 ⊗ₖ B` on `kroneckerVec u v`. -/
theorem kroneckerVec_vecMul_one_kronecker {l n p R : Type*} [CommSemiring R]
    [Fintype l] [DecidableEq l] [Fintype n] (u : l → R) (v : n → R) (B : Matrix n p R) :
    kroneckerVec u v ᵥ* ((1 : Matrix l l R) ⊗ₖ B) = kroneckerVec u (v ᵥ* B) := by
  rw [kroneckerVec_vecMul_kronecker, Matrix.vecMul_one]

/-- Left action of `A ⊗ₖ B` on the block-localized vector `kroneckerVec (Pi.single i 1) v`. -/
theorem kroneckerVec_single_vecMul_kronecker {l m n p R : Type*} [CommSemiring R]
    [Fintype l] [DecidableEq l] [Fintype n] (i : l) (v : n → R)
    (A : Matrix l m R) (B : Matrix n p R) :
    kroneckerVec (Pi.single i (1 : R)) v ᵥ* (A ⊗ₖ B) = kroneckerVec (A.row i) (v ᵥ* B) := by
  rw [kroneckerVec_vecMul_kronecker, Matrix.single_one_vecMul]

/-- Every vector on a product type `ι × n` decomposes as the sum of block-localized rank-one
Kronecker vectors `kroneckerVec (Pi.single i 1) (fun a ↦ w (i, a))`. -/
theorem eq_sum_kroneckerVec_single {ι n R : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (w : ι × n → R) :
    w = ∑ i : ι, kroneckerVec (Pi.single i (1 : R)) (fun a ↦ w (i, a)) := by
  ext ⟨j, a⟩; simp [Finset.sum_apply, Pi.single_apply]

/-- Pointwise evaluation of a sum of block-localized rank-one Kronecker vectors. -/
theorem sum_kroneckerVec_single_apply {ι n R : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (ξ : ι → n → R) (j : ι) (a : n) :
    (∑ i : ι, kroneckerVec (Pi.single i (1 : R)) (ξ i)) (j, a) = ξ j a := by
  simp [Finset.sum_apply, Pi.single_apply]

/-- Block-disjoint families of linearly independent vectors assemble via
`kroneckerVec (Pi.single i 1)` into a linearly independent family on `ι × n`. -/
theorem linearIndependent_kroneckerVec_single {ι n R : Type*} {κ : ι → Type*} [Ring R]
    [DecidableEq ι] {v : ∀ i : ι, κ i → (n → R)}
    (hv : ∀ i, LinearIndependent R (v i)) :
    LinearIndependent R
      (fun p : Σ i : ι, κ i ↦ kroneckerVec (Pi.single p.1 (1 : R)) (v p.1 p.2)) := by
  rw [linearIndependent_iff']
  intro s g hg p hp
  have hpi : ∑ k ∈ s.preimage (Sigma.mk p.1) (fun _ _ _ _ h ↦ by cases h; rfl),
      g ⟨p.1, k⟩ • v p.1 k = 0 := by
    ext a
    have hpt := congrFun hg (p.1, a)
    simp only [Finset.sum_apply, Pi.smul_apply, kroneckerVec_apply, Pi.zero_apply,
      smul_eq_mul] at hpt ⊢
    have hpre : ∑ k ∈ s.preimage (Sigma.mk p.1) (fun _ _ _ _ h ↦ by cases h; rfl),
        g ⟨p.1, k⟩ * v p.1 k a =
        ∑ q ∈ s, g q * (Pi.single (M := fun _ ↦ R) q.1 1 p.1 * v q.1 q.2 a) := by
      have h := Finset.sum_preimage (Sigma.mk p.1) s (fun _ _ _ _ h ↦ by cases h; rfl)
        (fun q ↦ g q * (Pi.single (M := fun _ ↦ R) q.1 1 p.1 * v q.1 q.2 a))
        (fun q _ hnq ↦ by
          have hne : q.1 ≠ p.1 := fun hq1 ↦ hnq ⟨cast (by rw [hq1]) q.2, by
            cases q; cases hq1; rfl⟩
          simp [hne])
      simpa using h
    rw [hpre, ← hpt]
  exact (linearIndependent_iff'.mp (hv p.1)) _ (fun k ↦ g ⟨p.1, k⟩) hpi p.2
    (Finset.mem_preimage.mpr hp)

/-- Right multiplication by an invertible matrix preserves linear independence of row vectors. -/
theorem LinearIndependent.vecMul_of_isUnit {ι n R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] {M : Matrix n n R} (hM : IsUnit M) {v : ι → n → R}
    (hv : LinearIndependent R v) :
    LinearIndependent R (fun i ↦ v i ᵥ* M) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  let e : (n → R) ≃ₗ[R] (n → R) :=
    { toFun := fun x ↦ x ᵥ* M
      map_add' := fun x y ↦ Matrix.add_vecMul M x y
      map_smul' := fun c x ↦ Matrix.smul_vecMul c x M
      invFun := fun y ↦ y ᵥ* M⁻¹
      left_inv := fun x ↦ by
        dsimp only
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
      right_inv := fun y ↦ by
        dsimp only
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one] }
  exact hv.map' e.toLinearMap e.ker

end Kronecker

/-! ### 3. Product-indexed block-diagonal and block-triangular matrices -/

section ProdBlockDiagonal

/-- Block-diagonal matrix on `ι × m` to `ι × n` built from a family `M : ι → Matrix m n R`,
matching the index order of `C ⊗ₖ H`. -/
def prodBlockDiagonal {ι m n R : Type*} [DecidableEq ι] [Zero R]
    (M : ι → Matrix m n R) : Matrix (ι × m) (ι × n) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0

/-- Definitional expansion of `prodBlockDiagonal`. -/
theorem prodBlockDiagonal_def {ι m n R : Type*} [DecidableEq ι] [Zero R]
    (M : ι → Matrix m n R) :
    prodBlockDiagonal M = Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0 := rfl

/-- Entrywise evaluation of `prodBlockDiagonal`. -/
@[simp, grind =]
theorem prodBlockDiagonal_apply {ι m n R : Type*} [DecidableEq ι] [Zero R]
    (M : ι → Matrix m n R) (p : ι × m) (q : ι × n) :
    prodBlockDiagonal M p q = if p.1 = q.1 then M p.1 p.2 q.2 else 0 := rfl

/-- Diagonal-block evaluation of `prodBlockDiagonal`. -/
theorem prodBlockDiagonal_apply_eq {ι m n R : Type*} [DecidableEq ι] [Zero R]
    (M : ι → Matrix m n R) (i : ι) (a : m) (b : n) :
    prodBlockDiagonal M (i, a) (i, b) = M i a b := by simp

/-- Off-diagonal blocks of `prodBlockDiagonal` vanish. -/
theorem prodBlockDiagonal_apply_ne {ι m n R : Type*} [DecidableEq ι] [Zero R]
    (M : ι → Matrix m n R) {i j : ι} (hij : i ≠ j) (a : m) (b : n) :
    prodBlockDiagonal M (i, a) (j, b) = 0 := by simp [hij]

/-- Reindexing Mathlib's `Matrix.blockDiagonal` via `Equiv.prodComm` recovers
`prodBlockDiagonal`. -/
theorem prodBlockDiagonal_eq_reindex_blockDiagonal {ι m n R : Type*} [DecidableEq ι] [Zero R]
    (M : ι → Matrix m n R) :
    prodBlockDiagonal M =
      (Matrix.blockDiagonal M).reindex (Equiv.prodComm m ι) (Equiv.prodComm n ι) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.blockDiagonal_apply]

/-- Entrywise mapping commutes with `prodBlockDiagonal` whenever `f 0 = 0`. -/
theorem prodBlockDiagonal_map {ι m n R S : Type*} [DecidableEq ι] [Zero R] [Zero S]
    (M : ι → Matrix m n R) (f : R → S) (hf : f 0 = 0) :
    (prodBlockDiagonal M).map f = prodBlockDiagonal (fun i ↦ (M i).map f) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h, hf]

/-- Transposing `prodBlockDiagonal M` transposes each diagonal block. -/
@[simp]
theorem prodBlockDiagonal_transpose {ι m n R : Type*} [DecidableEq ι] [Zero R]
    (M : ι → Matrix m n R) :
    (prodBlockDiagonal M)ᵀ = prodBlockDiagonal (fun i ↦ (M i)ᵀ) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h, eq_comm]

/-- `prodBlockDiagonal` sends the zero family to `0`. -/
@[simp]
theorem prodBlockDiagonal_zero {ι m n R : Type*} [DecidableEq ι] [Zero R] :
    prodBlockDiagonal (0 : ι → Matrix m n R) = 0 := by ext ⟨i, a⟩ ⟨j, b⟩; simp

/-- `prodBlockDiagonal` sends the constant identity family to `1`. -/
@[simp]
theorem prodBlockDiagonal_one {ι m R : Type*} [DecidableEq ι] [DecidableEq m]
    [Zero R] [One R] :
    prodBlockDiagonal (fun _ : ι ↦ (1 : Matrix m m R)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Additivity of `prodBlockDiagonal`. -/
@[simp]
theorem prodBlockDiagonal_add {ι m n R : Type*} [DecidableEq ι] [AddZeroClass R]
    (M N : ι → Matrix m n R) :
    prodBlockDiagonal (M + N) = prodBlockDiagonal M + prodBlockDiagonal N := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [hij]

/-- Negation commutes with `prodBlockDiagonal`. -/
@[simp]
theorem prodBlockDiagonal_neg {ι m n R : Type*} [DecidableEq ι] [AddGroup R]
    (M : ι → Matrix m n R) :
    prodBlockDiagonal (-M) = -prodBlockDiagonal M := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [hij]

/-- Subtraction commutes with `prodBlockDiagonal`. -/
@[simp]
theorem prodBlockDiagonal_sub {ι m n R : Type*} [DecidableEq ι] [AddGroup R]
    (M N : ι → Matrix m n R) :
    prodBlockDiagonal (M - N) = prodBlockDiagonal M - prodBlockDiagonal N := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [hij]

/-- Scalar multiplication commutes with `prodBlockDiagonal`. -/
@[simp]
theorem prodBlockDiagonal_smul {ι m n R S : Type*} [DecidableEq ι] [Zero R]
    [SMulZeroClass S R] (c : S) (M : ι → Matrix m n R) :
    prodBlockDiagonal (c • M) = c • prodBlockDiagonal M := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [hij]

/-- Multiplication of block-diagonal matrices multiplies corresponding blocks. -/
@[simp]
theorem prodBlockDiagonal_mul {ι m n p R : Type*} [DecidableEq ι] [Fintype ι] [Fintype n]
    [NonUnitalNonAssocSemiring R] (M : ι → Matrix m n R) (N : ι → Matrix n p R) :
    prodBlockDiagonal (fun i ↦ M i * N i) = prodBlockDiagonal M * prodBlockDiagonal N := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [prodBlockDiagonal_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · simp
  · simp only [hij, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hki : i = k <;> [subst hki; simp [hki]] ; simp [hij]

/-- Powers of a block-diagonal matrix take powers blockwise. -/
@[simp]
theorem prodBlockDiagonal_pow {ι m R : Type*} [DecidableEq ι] [Fintype ι] [Fintype m]
    [DecidableEq m] [Semiring R] (M : ι → Matrix m m R) (k : ℕ) :
    prodBlockDiagonal (fun i ↦ M i ^ k) = prodBlockDiagonal M ^ k := by
  induction k with | zero => simp | succ k ih => simp [pow_succ, ih]

/-- Constant block-diagonal assembly `(fun _ ↦ A₀)` equals `1 ⊗ₖ A₀`. -/
theorem prodBlockDiagonal_const {ι m n R : Type*} [DecidableEq ι] [MulZeroOneClass R]
    (A₀ : Matrix m n R) :
    prodBlockDiagonal (fun _ : ι ↦ A₀) = (1 : Matrix ι ι R) ⊗ₖ A₀ := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [hij]

/-- The determinant of `prodBlockDiagonal M` is the product of block determinants. -/
theorem det_prodBlockDiagonal {ι m R : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq m]
    [Fintype m] [CommRing R] (M : ι → Matrix m m R) :
    (prodBlockDiagonal M).det = ∏ i : ι, (M i).det := by
  rw [prodBlockDiagonal_eq_reindex_blockDiagonal, Matrix.det_reindex_self, Matrix.det_blockDiagonal]

/-- `prodBlockDiagonal M` is a unit if and only if each block `M i` is a unit. -/
theorem isUnit_prodBlockDiagonal_iff {ι m R : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq m]
    [Fintype m] [CommRing R] {M : ι → Matrix m m R} :
    IsUnit (prodBlockDiagonal M) ↔ ∀ i : ι, IsUnit (M i) := by
  simp_rw [Matrix.isUnit_iff_isUnit_det, det_prodBlockDiagonal, IsUnit.prod_iff]; simp

/-- The nonsingular inverse of `prodBlockDiagonal M` inverts each block. -/
theorem prodBlockDiagonal_inv {ι m R : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq m]
    [Fintype m] [CommRing R] {M : ι → Matrix m m R} (hM : ∀ i, IsUnit (M i)) :
    (prodBlockDiagonal M)⁻¹ = prodBlockDiagonal (fun i ↦ (M i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [← prodBlockDiagonal_mul]
  have h1 : (fun i ↦ M i * (M i)⁻¹) = fun _ ↦ (1 : Matrix m m R) :=
    funext fun i ↦ Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hM i))
  rw [h1, prodBlockDiagonal_one]

/-- Every `prodBlockDiagonal M` is block triangular with respect to `Prod.fst`. -/
theorem blockTriangular_prodBlockDiagonal {ι m R : Type*} [DecidableEq ι] [Preorder ι]
    [Zero R] (M : ι → Matrix m m R) :
    (prodBlockDiagonal M).BlockTriangular Prod.fst :=
  fun ⟨_, _⟩ ⟨_, _⟩ hji ↦ prodBlockDiagonal_apply_ne M (ne_of_gt hji) _ _

/-- Blockwise right multiplication of `prodBlockDiagonal M` on a vector `v`. -/
theorem prodBlockDiagonal_mulVec {ι m n R : Type*} [DecidableEq ι] [Fintype ι] [Fintype n]
    [NonUnitalNonAssocSemiring R] (M : ι → Matrix m n R) (v : ι × n → R) (i : ι) (a : m) :
    (prodBlockDiagonal M *ᵥ v) (i, a) = (M i *ᵥ fun b ↦ v (i, b)) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, prodBlockDiagonal_apply]
  rw [Finset.sum_eq_single i] <;> [simp; intro j _ hji; simp] ; simp [hji.symm]

/-- Blockwise left multiplication by `prodBlockDiagonal M` on a vector `v`. -/
theorem vecMul_prodBlockDiagonal {ι m n R : Type*} [DecidableEq ι] [Fintype ι] [Fintype m]
    [NonUnitalNonAssocSemiring R] (v : ι × m → R) (M : ι → Matrix m n R) (j : ι) (b : n) :
    (v ᵥ* prodBlockDiagonal M) (j, b) = ((fun a ↦ v (j, a)) ᵥ* M j) b := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, prodBlockDiagonal_apply]
  rw [Finset.sum_eq_single j] <;> [simp; intro i _ hij; simp] ; simp [hij]

/-- Left action of `prodBlockDiagonal M` on a block-localized rank-one vector. -/
theorem kroneckerVec_single_vecMul_prodBlockDiagonal {ι m n R : Type*} [DecidableEq ι]
    [Fintype ι] [Fintype m] [NonAssocSemiring R]
    (i : ι) (ξ : m → R) (M : ι → Matrix m n R) :
    kroneckerVec (Pi.single i (1 : R)) ξ ᵥ* prodBlockDiagonal M =
      kroneckerVec (Pi.single i (1 : R)) (ξ ᵥ* M i) := by
  ext ⟨j, b⟩; rw [vecMul_prodBlockDiagonal, kroneckerVec_apply]
  by_cases hij : i = j
  · subst hij; simp [Matrix.vecMul, dotProduct]
  · simp [Ne.symm hij, Matrix.vecMul, dotProduct]

/-- Entrywise evaluation of `(T ⊗ₖ 1) * prodBlockDiagonal A`. -/
theorem mul_kronecker_one_prodBlockDiagonal_apply {ι m R : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq m] [Fintype m] [Semiring R] (T : Matrix ι ι R) (A : ι → Matrix m m R)
    (i j : ι) (a b : m) :
    ((T ⊗ₖ (1 : Matrix m m R)) * prodBlockDiagonal A) (i, a) (j, b) = T i j * A j a b := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    prodBlockDiagonal_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single a] <;> [simp; intro c _ hca; simp] ; simp [hca.symm]
  · intro k _ hkj; simp [hkj]
  · simp

/-- Entrywise evaluation of `prodBlockDiagonal A * (T ⊗ₖ 1)`. -/
theorem prodBlockDiagonal_mul_kronecker_one_apply {ι m R : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq m] [Fintype m] [Semiring R] (A : ι → Matrix m m R) (T : Matrix ι ι R)
    (i j : ι) (a b : m) :
    (prodBlockDiagonal A * (T ⊗ₖ (1 : Matrix m m R))) (i, a) (j, b) = A i a b * T i j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    prodBlockDiagonal_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single b] <;> [simp; intro c _ hcb; simp] ; simp [hcb]
  · intro k _ hki; simp [hki.symm]
  · simp

/-- `T ⊗ₖ 1` commutes with `prodBlockDiagonal A` if and only if `T i j • A j = T i j • A i` for
all block indices `i, j`. -/
theorem commute_kronecker_one_prodBlockDiagonal_iff {ι m R : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq m] [Fintype m] [CommSemiring R] (T : Matrix ι ι R) (A : ι → Matrix m m R) :
    Commute (T ⊗ₖ (1 : Matrix m m R)) (prodBlockDiagonal A) ↔
      ∀ i j : ι, T i j • A j = T i j • A i := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · ext a b
    have hij := congrFun (congrFun h.eq (i, a)) (j, b)
    rwa [mul_kronecker_one_prodBlockDiagonal_apply,
      prodBlockDiagonal_mul_kronecker_one_apply, mul_comm (A i a b)] at hij
  · ext ⟨i, a⟩ ⟨j, b⟩
    rw [mul_kronecker_one_prodBlockDiagonal_apply,
      prodBlockDiagonal_mul_kronecker_one_apply, mul_comm (A i a b)]
    exact congrFun (congrFun (h i j) a) b

/-- Over an integral domain, `T ⊗ₖ 1` commutes with `prodBlockDiagonal A` if and only if every
nonzero entry `T i j ≠ 0` connects identical node matrices `A i = A j`. -/
theorem commute_kronecker_one_prodBlockDiagonal_iff_of_isDomain {ι m R : Type*} [DecidableEq ι]
    [Fintype ι] [DecidableEq m] [Fintype m] [CommRing R] [IsDomain R]
    (T : Matrix ι ι R) (A : ι → Matrix m m R) :
    Commute (T ⊗ₖ (1 : Matrix m m R)) (prodBlockDiagonal A) ↔
      ∀ i j : ι, T i j ≠ 0 → A i = A j := by
  rw [commute_kronecker_one_prodBlockDiagonal_iff]
  refine ⟨fun h i j hT ↦ ?_, fun h i j ↦ ?_⟩
  · ext a b; exact mul_left_cancel₀ hT (congrFun (congrFun (h i j) a) b).symm
  · by_cases hT : T i j = 0 <;> [simp [hT]; rw [h i j hT]]

/-- For a homogeneous node family `fun _ ↦ A₀`, `T ⊗ₖ 1` always commutes with
`prodBlockDiagonal (fun _ ↦ A₀)`. -/
theorem commute_kronecker_one_prodBlockDiagonal_const {ι m R : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq m] [Fintype m] [CommSemiring R] (T : Matrix ι ι R) (A₀ : Matrix m m R) :
    Commute (T ⊗ₖ (1 : Matrix m m R)) (prodBlockDiagonal fun _ : ι ↦ A₀) :=
  (commute_kronecker_one_prodBlockDiagonal_iff T _).mpr fun _ _ ↦ rfl

/-- Over an integral domain, if all diagonal blocks `A i` are pairwise distinct, then any `T` such
that `T ⊗ₖ 1` commutes with `prodBlockDiagonal A` must be diagonal. -/
theorem isDiag_of_commute_kronecker_one_prodBlockDiagonal {ι m R : Type*} [DecidableEq ι]
    [Fintype ι] [DecidableEq m] [Fintype m] [CommRing R] [IsDomain R]
    {T : Matrix ι ι R} {A : ι → Matrix m m R}
    (hcomm : Commute (T ⊗ₖ (1 : Matrix m m R)) (prodBlockDiagonal A))
    (hdiff : ∀ i j : ι, i ≠ j → A i ≠ A j) :
    T.IsDiag := by
  intro i j hij; by_contra hT
  have hiff := (commute_kronecker_one_prodBlockDiagonal_iff_of_isDomain T A).mp hcomm i j hT
  exact hdiff i j hij hiff

/-- Conjugating `A + C ⊗ₖ H` by `T ⊗ₖ 1` yields `A + (T * C * T⁻¹) ⊗ₖ H` whenever `T` is
invertible and `T ⊗ₖ 1` commutes with `A`. -/
theorem kronecker_one_mul_add_kronecker_mul_inv {ι m R : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq m] [Fintype m] [CommRing R]
    {T C : Matrix ι ι R} {A : Matrix (ι × m) (ι × m) R} {H : Matrix m m R}
    (hT : IsUnit T) (hcomm : Commute (T ⊗ₖ (1 : Matrix m m R)) A) :
    (T ⊗ₖ (1 : Matrix m m R)) * (A + C ⊗ₖ H) * (T ⊗ₖ (1 : Matrix m m R))⁻¹ =
      A + (T * C * T⁻¹) ⊗ₖ H := by
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have h1inv : (1 : Matrix m m R)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [Matrix.inv_kronecker, h1inv, Matrix.mul_add, Matrix.add_mul,
    hcomm.eq, Matrix.mul_assoc A, ← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv _ hTdet, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Variant of `kronecker_one_mul_add_kronecker_mul_inv` assuming `IsUnit T` and
`Commute (T ⊗ₖ 1) A`, with `T⁻¹ ⊗ₖ 1` written explicitly on the right. -/
theorem kronecker_one_mul_add_kronecker_mul_inv_kronecker_one {ι m R : Type*} [DecidableEq ι]
    [Fintype ι] [DecidableEq m] [Fintype m] [CommRing R]
    {T C : Matrix ι ι R} {A : Matrix (ι × m) (ι × m) R} {H : Matrix m m R}
    (hT : IsUnit T) (hcomm : Commute (T ⊗ₖ (1 : Matrix m m R)) A) :
    (T ⊗ₖ (1 : Matrix m m R)) * (A + C ⊗ₖ H) * (T⁻¹ ⊗ₖ (1 : Matrix m m R)) =
      A + (T * C * T⁻¹) ⊗ₖ H := by
  have h1inv : (1 : Matrix m m R)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  simpa [Matrix.inv_kronecker, h1inv] using kronecker_one_mul_add_kronecker_mul_inv hT hcomm

/-- If `J` is upper triangular, then `prodBlockDiagonal A + J ⊗ₖ H` is block upper triangular
with respect to `Prod.fst`. -/
theorem blockTriangular_prodBlockDiagonal_add_kronecker {ι m R : Type*} [DecidableEq ι]
    [LinearOrder ι] [Semiring R] (A : ι → Matrix m m R) {J : Matrix ι ι R}
    (hJ : J.IsUpperTriangular) (H : Matrix m m R) :
    (prodBlockDiagonal A + J ⊗ₖ H).BlockTriangular Prod.fst := by
  intro ⟨i, a⟩ ⟨j, b⟩ hji
  simp only [Matrix.add_apply, prodBlockDiagonal_apply_ne A (ne_of_gt hji), zero_add,
    Matrix.kronecker_apply, hJ hji, zero_mul]

/-- The determinant of a block-upper-triangular matrix on `ι × m` (with respect to `Prod.fst`)
equals the product of the determinants of its `m × m` diagonal blocks. -/
theorem det_of_blockTriangular_prod_fst {ι m R : Type*} [LinearOrder ι] [Fintype ι]
    [DecidableEq ι] [Fintype m] [DecidableEq m] [CommRing R]
    {M : Matrix (ι × m) (ι × m) R} (hM : M.BlockTriangular Prod.fst) :
    M.det = ∏ i : ι, (Matrix.of fun a b : m ↦ M (i, a) (i, b)).det := by
  rw [hM.det_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let e : {p : ι × m // p.1 = i} ≃ m :=
    { toFun := fun p ↦ p.1.2, invFun := fun a ↦ ⟨(i, a), rfl⟩
      left_inv := fun ⟨⟨j, a⟩, hj⟩ ↦ by cases hj; rfl, right_inv := fun a ↦ rfl }
  rw [← Matrix.det_reindex_self e]; rfl

/-- The characteristic polynomial of a block-upper-triangular matrix on `ι × m` (with respect to
`Prod.fst`) equals the product of the characteristic polynomials of its diagonal blocks. -/
theorem charpoly_of_blockTriangular_prod_fst {ι m R : Type*} [LinearOrder ι] [Fintype ι]
    [DecidableEq ι] [Fintype m] [DecidableEq m] [CommRing R]
    {M : Matrix (ι × m) (ι × m) R} (hM : M.BlockTriangular Prod.fst) :
    M.charpoly = ∏ i : ι, (Matrix.of fun a b : m ↦ M (i, a) (i, b)).charpoly := by
  change (Matrix.charmatrix M).det =
    ∏ i : ι, (Matrix.charmatrix (Matrix.of fun a b : m ↦ M (i, a) (i, b))).det
  have hchar : (Matrix.charmatrix M).BlockTriangular Prod.fst := by
    intro ⟨i, a⟩ ⟨j, b⟩ hji
    have hne : (i, a) ≠ (j, b) := fun h ↦ absurd (congrArg Prod.fst h) (ne_of_gt hji)
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, hM hji, map_zero, neg_zero]
  rw [det_of_blockTriangular_prod_fst hchar]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1; ext a b; by_cases hab : a = b <;> simp [hab]

/-- Determinant of `prodBlockDiagonal A + J ⊗ₖ H` when `J` is upper triangular. -/
theorem det_prodBlockDiagonal_add_kronecker_of_isUpperTriangular {ι m R : Type*} [LinearOrder ι]
    [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [CommRing R]
    (A : ι → Matrix m m R) {J : Matrix ι ι R} (hJ : J.IsUpperTriangular) (H : Matrix m m R) :
    (prodBlockDiagonal A + J ⊗ₖ H).det = ∏ i : ι, (A i + J i i • H).det := by
  rw [det_of_blockTriangular_prod_fst (blockTriangular_prodBlockDiagonal_add_kronecker A hJ H)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; ext a b; simp

/-- Characteristic polynomial of `prodBlockDiagonal A + J ⊗ₖ H` when `J` is upper triangular. -/
theorem charpoly_prodBlockDiagonal_add_kronecker_of_isUpperTriangular {ι m R : Type*}
    [LinearOrder ι] [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [CommRing R]
    (A : ι → Matrix m m R) {J : Matrix ι ι R} (hJ : J.IsUpperTriangular) (H : Matrix m m R) :
    (prodBlockDiagonal A + J ⊗ₖ H).charpoly = ∏ i : ι, (A i + J i i • H).charpoly := by
  rw [charpoly_of_blockTriangular_prod_fst
    (blockTriangular_prodBlockDiagonal_add_kronecker A hJ H)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; ext a b; simp

/-- Over a field `K`, the spectrum of `prodBlockDiagonal A + J ⊗ₖ H` for upper-triangular `J`
is the union of the spectra of the diagonal blocks `A i + J i i • H`. -/
theorem spectrum_prodBlockDiagonal_add_kronecker_of_isUpperTriangular {ι m K : Type*}
    [LinearOrder ι] [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Field K]
    (A : ι → Matrix m m K) {J : Matrix ι ι K} (hJ : J.IsUpperTriangular) (H : Matrix m m K) :
    spectrum K (prodBlockDiagonal A + J ⊗ₖ H) = ⋃ i : ι, spectrum K (A i + J i i • H) := by
  ext lam
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly,
    charpoly_prodBlockDiagonal_add_kronecker_of_isUpperTriangular A hJ H,
    Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and, Set.mem_iUnion]

/-- Over a field `K`, if `T` is invertible, `T ⊗ₖ 1` commutes with `prodBlockDiagonal A`, and
`T * C * T⁻¹ = J` is upper triangular, then the spectrum of `prodBlockDiagonal A + C ⊗ₖ H` equals
`⋃ i, spectrum K (A i + J i i • H)`. -/
theorem spectrum_prodBlockDiagonal_add_kronecker_of_similarity {ι m K : Type*} [LinearOrder ι]
    [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Field K]
    {T C J : Matrix ι ι K} {A : ι → Matrix m m K} {H : Matrix m m K}
    (hT : IsUnit T) (hcomm : Commute (T ⊗ₖ (1 : Matrix m m K)) (prodBlockDiagonal A))
    (hsim : T * C * T⁻¹ = J) (hJ : J.IsUpperTriangular) :
    spectrum K (prodBlockDiagonal A + C ⊗ₖ H) = ⋃ i : ι, spectrum K (A i + J i i • H) := by
  have hunit : IsUnit (T ⊗ₖ (1 : Matrix m m K)) := Matrix.IsUnit.kronecker hT isUnit_one
  have hconj := kronecker_one_mul_add_kronecker_mul_inv (A := prodBlockDiagonal A)
    (C := C) (H := H) hT hcomm
  rw [hsim] at hconj
  rw [← spectrum_eq_of_similarity hunit hconj,
    spectrum_prodBlockDiagonal_add_kronecker_of_isUpperTriangular A hJ H]

/-- Blockwise left action of `prodBlockDiagonal A + C ⊗ₖ H` on an arbitrary vector
`v : ι × m → R`. -/
theorem vecMul_prodBlockDiagonal_add_kronecker_slice {ι m R : Type*} [DecidableEq ι] [Fintype ι]
    [Fintype m] [CommSemiring R] (A : ι → Matrix m m R) (C : Matrix ι ι R) (H : Matrix m m R)
    (v : ι × m → R) (j : ι) :
    (fun b ↦ (v ᵥ* (prodBlockDiagonal A + C ⊗ₖ H)) (j, b)) =
      (fun a ↦ v (j, a)) ᵥ* (A j + C j j • H) +
        ∑ i ∈ Finset.univ.erase j, C i j • ((fun a ↦ v (i, a)) ᵥ* H) := by
  ext b
  simp only [Matrix.vecMul_add, Pi.add_apply, vecMul_prodBlockDiagonal, Matrix.vecMul_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [add_assoc]; congr 1
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  congr 1
  · simp [Finset.mul_sum, mul_left_comm]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Finset.mul_sum, mul_left_comm]

/-- Left action of `prodBlockDiagonal A + C ⊗ₖ H` on a block-localized rank-one vector
`kroneckerVec (Pi.single i 1) ξ`. -/
theorem kroneckerVec_single_vecMul_prodBlockDiagonal_add_kronecker {ι m R : Type*} [DecidableEq ι]
    [Fintype ι] [Fintype m] [CommRing R] (A : ι → Matrix m m R) (C : Matrix ι ι R)
    (H : Matrix m m R) (i : ι) (ξ : m → R) :
    kroneckerVec (Pi.single i (1 : R)) ξ ᵥ* (prodBlockDiagonal A + C ⊗ₖ H) =
      kroneckerVec (Pi.single i (1 : R)) (ξ ᵥ* (A i + C i i • H)) +
        ∑ j ∈ Finset.univ.erase i,
          kroneckerVec (Pi.single j (1 : R)) (C i j • (ξ ᵥ* H)) := by
  rw [Matrix.vecMul_add, kroneckerVec_single_vecMul_prodBlockDiagonal,
    kroneckerVec_single_vecMul_kronecker]
  ext ⟨k, b⟩
  simp only [Pi.add_apply, kroneckerVec_apply, Matrix.vecMul_add, Matrix.vecMul_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hki : k = i
  · subst hki
    have hzero : ∑ x ∈ Finset.univ.erase k,
        Pi.single (M := fun _ ↦ R) x 1 k * (C k x * (ξ ᵥ* H) b) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
    simp [hzero]
  · have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
    rw [Finset.sum_eq_single k]
    · simp [hki]
    · intro x _ hxk; simp [hxk.symm]
    · intro hnot; exact absurd hmem hnot

/-- Simplified left action of `prodBlockDiagonal A + C ⊗ₖ H` on `kroneckerVec (Pi.single i 1) ξ`
when all off-diagonal couplings out of row `i` vanish or annihilate `ξ ᵥ* H`. -/
theorem kroneckerVec_single_vecMul_prodBlockDiagonal_add_kronecker_eq {ι m R : Type*}
    [DecidableEq ι] [Fintype ι] [Fintype m] [CommRing R]
    {A : ι → Matrix m m R} {C : Matrix ι ι R} {H : Matrix m m R} {i : ι} {ξ : m → R}
    (hcoupl : ∀ j : ι, j ≠ i → C i j = 0 ∨ ξ ᵥ* H = 0) :
    kroneckerVec (Pi.single i (1 : R)) ξ ᵥ* (prodBlockDiagonal A + C ⊗ₖ H) =
      kroneckerVec (Pi.single i (1 : R)) (ξ ᵥ* (A i + C i i • H)) := by
  rw [kroneckerVec_single_vecMul_prodBlockDiagonal_add_kronecker]
  have hzero : ∑ j ∈ Finset.univ.erase i,
      kroneckerVec (Pi.single j (1 : R)) (C i j • (ξ ᵥ* H)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases hcoupl j (Finset.mem_erase.mp hj).1 with h | h <;> simp [h]
  rw [hzero, add_zero]

/-- If `(lam, ξ)` is a left eigenpair of `A i + C i i • H` and every `j ≠ i` satisfies
`C i j = 0 ∨ ξ ᵥ* H = 0`, then `(lam, kroneckerVec (Pi.single i 1) ξ)` is a left eigenpair of
`prodBlockDiagonal A + C ⊗ₖ H`. -/
theorem isLeftEigenpair_kroneckerVec_single_of_add_kronecker {ι m R : Type*}
    [DecidableEq ι] [Fintype ι] [Fintype m] [CommRing R]
    {A : ι → Matrix m m R} {C : Matrix ι ι R} {H : Matrix m m R} {i : ι}
    {lam : R} {ξ : m → R} (hξ : IsLeftEigenpair (A i + C i i • H) lam ξ)
    (hcoupl : ∀ j : ι, j ≠ i → C i j = 0 ∨ ξ ᵥ* H = 0) :
    IsLeftEigenpair (prodBlockDiagonal A + C ⊗ₖ H) lam
      (kroneckerVec (Pi.single i (1 : R)) ξ) := by
  refine ⟨fun h0 ↦ hξ.1 (funext fun a ↦ ?_), ?_⟩
  · simpa using congrFun h0 (i, a)
  · rw [kroneckerVec_single_vecMul_prodBlockDiagonal_add_kronecker_eq hcoupl, hξ.2,
      kroneckerVec_smul_right]

end ProdBlockDiagonal

/-! ### 4. Upper Jordan blocks, Jordan canonical forms, and existence -/

section UpperJordan

/-- The `k × k` upper-triangular Jordan block with eigenvalue `lam` on the diagonal and `1` on
the first superdiagonal `i + 1 = j`. -/
def upperJordanBlock (R : Type*) [Zero R] [One R] (lam : R) (k : ℕ) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j : Fin k ↦ if i = j then lam else if i.val + 1 = j.val then 1 else 0

/-- Definitional expansion of `upperJordanBlock`. -/
theorem upperJordanBlock_def (R : Type*) [Zero R] [One R] (lam : R) (k : ℕ) :
    upperJordanBlock R lam k =
      Matrix.of fun i j : Fin k ↦ if i = j then lam else if i.val + 1 = j.val then 1 else 0 := rfl

/-- Entrywise characterization of `upperJordanBlock`. -/
@[simp, grind =]
theorem upperJordanBlock_apply (R : Type*) [Zero R] [One R] (lam : R) (k : ℕ) (i j : Fin k) :
    upperJordanBlock R lam k i j =
      if i = j then lam else if i.val + 1 = j.val then 1 else 0 := rfl

/-- Over a semiring, `upperJordanBlock R lam k` equals `lam • 1 + jordanShift R k`. -/
theorem upperJordanBlock_eq_smul_one_add_jordanShift (R : Type*) [Semiring R] (lam : R) (k : ℕ) :
    upperJordanBlock R lam k = lam • (1 : Matrix (Fin k) (Fin k) R) + Matrix.jordanShift R k := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Every `upperJordanBlock` is upper triangular. -/
theorem upperJordanBlock_isUpperTriangular (R : Type*) [Zero R] [One R] (lam : R) (k : ℕ) :
    (upperJordanBlock R lam k).IsUpperTriangular := by
  intro i j hji; have hne : i ≠ j := ne_of_gt hji; have hlt : j.val < i.val := hji
  simp [hne, show i.val + 1 ≠ j.val by omega]

/-- Entrywise mapping preserving `0` and `1` commutes with `upperJordanBlock`. -/
theorem upperJordanBlock_map {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (lam : R) (k : ℕ) :
    (upperJordanBlock R lam k).map f = upperJordanBlock S (f lam) k := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · by_cases hs : i.val + 1 = j.val <;> simp [hij, hs, hf0, hf1]

/-- Block-diagonal assembly of upper Jordan blocks `upperJordanBlock R (lam s) (len s)` over
`s : Fin r`, canonically indexed by `Fin (∑ s, len s)` via `finSigmaFinEquiv`. -/
def upperJordanMatrix (R : Type*) [Zero R] [One R] {r : ℕ} (lam : Fin r → R)
    (len : Fin r → ℕ) : Matrix (Fin (∑ s, len s)) (Fin (∑ s, len s)) R :=
  (Matrix.blockDiagonal' fun s ↦ upperJordanBlock R (lam s) (len s)).reindex
    finSigmaFinEquiv finSigmaFinEquiv

/-- Definitional expansion of `upperJordanMatrix`. -/
theorem upperJordanMatrix_def (R : Type*) [Zero R] [One R] {r : ℕ} (lam : Fin r → R)
    (len : Fin r → ℕ) :
    upperJordanMatrix R lam len =
      (Matrix.blockDiagonal' fun s ↦ upperJordanBlock R (lam s) (len s)).reindex
        finSigmaFinEquiv finSigmaFinEquiv := rfl

/-- Blockwise entry evaluation of `upperJordanMatrix` along `finSigmaFinEquiv`. -/
theorem upperJordanMatrix_apply_finSigmaFinEquiv (R : Type*) [Zero R] [One R] {r : ℕ}
    (lam : Fin r → R) (len : Fin r → ℕ) (p q : (s : Fin r) × Fin (len s)) :
    upperJordanMatrix R lam len (finSigmaFinEquiv p) (finSigmaFinEquiv q) =
      if h : p.1 = q.1 then upperJordanBlock R (lam p.1) (len p.1) p.2 (cast (by rw [h]) q.2)
      else 0 := by simp [upperJordanMatrix_def, Matrix.blockDiagonal'_apply]

/-- Entrywise mapping preserving `0` and `1` commutes with `upperJordanMatrix`. -/
theorem upperJordanMatrix_map {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) {r : ℕ} (lam : Fin r → R) (len : Fin r → ℕ) :
    (upperJordanMatrix R lam len).map f = upperJordanMatrix S (f ∘ lam) len := by
  ext i j
  obtain ⟨p, rfl⟩ := finSigmaFinEquiv.surjective i; obtain ⟨q, rfl⟩ := finSigmaFinEquiv.surjective j
  simp only [Matrix.map_apply, upperJordanMatrix_apply_finSigmaFinEquiv, Function.comp_apply]
  split_ifs with h
  · rw [← upperJordanBlock_map f hf0 hf1 (lam p.1) (len p.1)]; rfl
  · exact hf0

/-- A square matrix `J : Matrix (Fin N) (Fin N) R` is in *upper-triangular Jordan canonical form*
if every entry outside the diagonal and first superdiagonal vanishes, every first-superdiagonal
entry is `0` or `1`, and every `1` on the first superdiagonal connects equal diagonal entries. -/
def IsUpperJordanForm {N : ℕ} {R : Type*} [Zero R] [One R] (J : Matrix (Fin N) (Fin N) R) :
    Prop :=
  (∀ i j : Fin N, j.val ≠ i.val → j.val ≠ i.val + 1 → J i j = 0) ∧
  (∀ i j : Fin N, i.val + 1 = j.val → J i j = 0 ∨ J i j = 1) ∧
  (∀ i j : Fin N, i.val + 1 = j.val → J i j = 1 → J i i = J j j)

/-- Definitional expansion of `IsUpperJordanForm`. -/
theorem isUpperJordanForm_def {N : ℕ} {R : Type*} [Zero R] [One R]
    (J : Matrix (Fin N) (Fin N) R) :
    IsUpperJordanForm J ↔
      (∀ i j : Fin N, j.val ≠ i.val → j.val ≠ i.val + 1 → J i j = 0) ∧
      (∀ i j : Fin N, i.val + 1 = j.val → J i j = 0 ∨ J i j = 1) ∧
      (∀ i j : Fin N, i.val + 1 = j.val → J i j = 1 → J i i = J j j) := Iff.rfl

/-- Characterization of `IsUpperJordanForm`. -/
@[simp, grind =]
theorem isUpperJordanForm_iff {N : ℕ} {R : Type*} [Zero R] [One R]
    {J : Matrix (Fin N) (Fin N) R} :
    IsUpperJordanForm J ↔
      (∀ i j : Fin N, j.val ≠ i.val → j.val ≠ i.val + 1 → J i j = 0) ∧
      (∀ i j : Fin N, i.val + 1 = j.val → J i j = 0 ∨ J i j = 1) ∧
      (∀ i j : Fin N, i.val + 1 = j.val → J i j = 1 → J i i = J j j) := Iff.rfl

/-- Every matrix in upper Jordan canonical form is upper triangular. -/
theorem IsUpperJordanForm.isUpperTriangular {N : ℕ} {R : Type*} [Zero R] [One R]
    {J : Matrix (Fin N) (Fin N) R} (hJ : IsUpperJordanForm J) : J.IsUpperTriangular := by
  intro i j hji; have hlt : j.val < i.val := hji; exact hJ.1 i j (by omega) (by omega)

/-- Entries off the diagonal and first superdiagonal of an upper Jordan form matrix vanish. -/
theorem IsUpperJordanForm.apply_eq_zero_of_ne {N : ℕ} {R : Type*} [Zero R] [One R]
    {J : Matrix (Fin N) (Fin N) R} (hJ : IsUpperJordanForm J) {i j : Fin N}
    (hne : j.val ≠ i.val) (hns : j.val ≠ i.val + 1) : J i j = 0 := hJ.1 i j hne hns

/-- First-superdiagonal entries of an upper Jordan form matrix are `0` or `1`. -/
theorem IsUpperJordanForm.superdiag_eq_zero_or_one {N : ℕ} {R : Type*} [Zero R] [One R]
    {J : Matrix (Fin N) (Fin N) R} (hJ : IsUpperJordanForm J) {i j : Fin N}
    (hs : i.val + 1 = j.val) : J i j = 0 ∨ J i j = 1 := hJ.2.1 i j hs

/-- A superdiagonal `1` in an upper Jordan form matrix connects equal diagonal entries. -/
theorem IsUpperJordanForm.diag_eq_of_superdiag_eq_one {N : ℕ} {R : Type*} [Zero R] [One R]
    {J : Matrix (Fin N) (Fin N) R} (hJ : IsUpperJordanForm J) {i j : Fin N}
    (hs : i.val + 1 = j.val) (h1 : J i j = 1) : J i i = J j j := hJ.2.2 i j hs h1

/-- A matrix in upper Jordan canonical form is diagonal if and only if all of its first
superdiagonal entries vanish. -/
theorem IsUpperJordanForm.isDiag_iff {N : ℕ} {R : Type*} [Zero R] [One R]
    {J : Matrix (Fin N) (Fin N) R} (hJ : IsUpperJordanForm J) :
    J.IsDiag ↔ ∀ i j : Fin N, i.val + 1 = j.val → J i j = 0 := by
  refine ⟨fun hd i j hs ↦ hd (by intro heq; rw [heq] at hs; omega), fun h i j hij ↦ ?_⟩
  by_cases hs : i.val + 1 = j.val
  · exact h i j hs
  · exact hJ.1 i j (fun hval ↦ hij (Fin.ext hval.symm)) (fun hval ↦ hs hval.symm)

/-- Entrywise mapping preserving `0` and `1` preserves `IsUpperJordanForm`. -/
theorem IsUpperJordanForm.map {N : ℕ} {R S : Type*} [Zero R] [One R] [Semiring S]
    {J : Matrix (Fin N) (Fin N) R} (hJ : IsUpperJordanForm J)
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    IsUpperJordanForm (J.map f) := by
  refine ⟨fun i j h1 h2 ↦ by simp [hJ.1 i j h1 h2, hf0], fun i j hs ↦ ?_,
    fun i j hs h1 ↦ ?_⟩
  · rcases hJ.2.1 i j hs with h | h
    · left; simp [h, hf0]
    · right; simp [h, hf1]
  · simp only [Matrix.map_apply] at h1 ⊢
    rcases hJ.2.1 i j hs with h0 | h1'
    · rw [h0, hf0] at h1; have : Subsingleton S := subsingleton_of_zero_eq_one h1
      exact Subsingleton.elim _ _
    · rw [hJ.2.2 i j hs h1']

/-- Reindexing along `finCongr` preserves `IsUpperJordanForm`. -/
theorem IsUpperJordanForm.reindex_finCongr {N M : ℕ} {R : Type*} [Zero R] [One R]
    (hNM : N = M) {J : Matrix (Fin N) (Fin N) R} (hJ : IsUpperJordanForm J) :
    IsUpperJordanForm (J.reindex (finCongr hNM) (finCongr hNM)) := by subst hNM; simpa using hJ

/-- Every `upperJordanBlock` is in upper Jordan canonical form. -/
theorem isUpperJordanForm_upperJordanBlock {k : ℕ} {R : Type*} [Zero R] [One R] (lam : R) :
    IsUpperJordanForm (upperJordanBlock R lam k) := by
  refine ⟨fun i j h1 h2 ↦ ?_, fun i j hs ↦ ?_, fun i j hs _ ↦ by simp⟩
  · have hij : i ≠ j := fun h ↦ h1 (congrArg Fin.val h).symm
    simp [hij, show i.val + 1 ≠ j.val by omega]
  · right
    have hij : i ≠ j := fun h ↦ by omega
    simp [hij, hs]

/-- Every `upperJordanMatrix` over a semiring is in upper Jordan canonical form. -/
theorem isUpperJordanForm_upperJordanMatrix {r : ℕ} {R : Type*} [Semiring R]
    (lam : Fin r → R) (len : Fin r → ℕ) :
    IsUpperJordanForm (upperJordanMatrix R lam len) := by
  refine ⟨fun i j h1 h2 ↦ ?_, fun i j hs ↦ ?_, fun i j hs h1 ↦ ?_⟩ <;>
    obtain ⟨⟨s₁, a₁⟩, rfl⟩ := finSigmaFinEquiv.surjective i <;>
    obtain ⟨⟨s₂, a₂⟩, rfl⟩ := finSigmaFinEquiv.surjective j
  · rw [upperJordanMatrix_apply_finSigmaFinEquiv]; split_ifs with h
    · dsimp only at h; subst h
      have hne : a₁ ≠ a₂ := fun heq ↦ h1 (by simp [heq])
      have hns : a₁.1 + 1 ≠ a₂.1 := fun _ ↦ by simp only [finSigmaFinEquiv_apply] at h2; omega
      simp [hne, hns]
    · rfl
  · rw [upperJordanMatrix_apply_finSigmaFinEquiv]; split_ifs with h
    · dsimp only at h; subst h
      have hne : a₁ ≠ a₂ := fun heq ↦ by simp [heq] at hs
      have hsucc : a₁.1 + 1 = a₂.1 := by simp only [finSigmaFinEquiv_apply] at hs; omega
      right; simp [hne, hsucc]
    · left; rfl
  · rw [upperJordanMatrix_apply_finSigmaFinEquiv] at h1; split_ifs at h1 with h
    · dsimp only at h; subst h; simp [upperJordanMatrix_apply_finSigmaFinEquiv]
    · have : Subsingleton R := subsingleton_of_zero_eq_one h1; exact Subsingleton.elim _ _

/-- Blockwise left action of `prodBlockDiagonal A + J ⊗ₖ H` at the head of a Jordan block (or
whenever no incoming superdiagonal entry at column `j` equals `1`). -/
theorem IsUpperJordanForm.vecMul_prodBlockDiagonal_add_kronecker_slice_eq_zero {N : ℕ}
    {m R : Type*} [Fintype m] [CommRing R] {A : Fin N → Matrix m m R}
    {J : Matrix (Fin N) (Fin N) R} (hJ : IsUpperJordanForm J) (H : Matrix m m R)
    (v : Fin N × m → R) {j : Fin N} (hprev : ∀ i : Fin N, i.val + 1 = j.val → J i j = 0) :
    (fun b ↦ (v ᵥ* (prodBlockDiagonal A + J ⊗ₖ H)) (j, b)) =
      (fun a ↦ v (j, a)) ᵥ* (A j + J j j • H) := by
  rw [vecMul_prodBlockDiagonal_add_kronecker_slice]
  have hzero : ∑ i ∈ Finset.univ.erase j, J i j • ((fun a ↦ v (i, a)) ᵥ* H) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    by_cases hs : i.val + 1 = j.val
    · simp [hprev i hs]
    · simp [hJ.1 i j (fun hval ↦ hij (Fin.ext hval.symm)) (fun hval ↦ hs hval.symm)]
  rw [hzero, add_zero]

/-- Blockwise left action of `prodBlockDiagonal A + J ⊗ₖ H` inside a Jordan block when
`i.val + 1 = j.val` and `J i j = 1`. -/
theorem IsUpperJordanForm.vecMul_prodBlockDiagonal_add_kronecker_slice_of_superdiag {N : ℕ}
    {m R : Type*} [Fintype m] [CommRing R] {A : Fin N → Matrix m m R}
    {J : Matrix (Fin N) (Fin N) R} (hJ : IsUpperJordanForm J) (H : Matrix m m R)
    (v : Fin N × m → R) {i j : Fin N} (hs : i.val + 1 = j.val) (h1 : J i j = 1) :
    (fun b ↦ (v ᵥ* (prodBlockDiagonal A + J ⊗ₖ H)) (j, b)) =
      (fun a ↦ v (j, a)) ᵥ* (A j + J j j • H) + (fun a ↦ v (i, a)) ᵥ* H := by
  rw [vecMul_prodBlockDiagonal_add_kronecker_slice]; congr 1
  have himem : i ∈ Finset.univ.erase j :=
    Finset.mem_erase.mpr ⟨fun h ↦ by subst h; omega, Finset.mem_univ i⟩
  rw [Finset.sum_eq_single i]
  · simp [h1]
  · intro k hk hki
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [hJ.1 k j (fun h ↦ hkj (Fin.ext h.symm)) (fun h ↦ hki (Fin.ext (by omega)))]
  · intro hnot; exact absurd himem hnot

/-- Simplified left action of `prodBlockDiagonal A + J ⊗ₖ H` on `kroneckerVec (Pi.single i 1) ξ`
when `J` is in upper Jordan canonical form and either `J i j = 0` or `ξ ᵥ* H = 0` on the
superdiagonal step out of `i`. -/
theorem IsUpperJordanForm.kroneckerVec_single_vecMul_prodBlockDiagonal_add_kronecker_eq {N : ℕ}
    {m R : Type*} [Fintype m] [CommRing R] {A : Fin N → Matrix m m R}
    {J : Matrix (Fin N) (Fin N) R} (hJ : IsUpperJordanForm J) {H : Matrix m m R} {i : Fin N}
    {ξ : m → R} (hcoupl : ∀ j : Fin N, i.val + 1 = j.val → J i j = 0 ∨ ξ ᵥ* H = 0) :
    kroneckerVec (Pi.single i (1 : R)) ξ ᵥ* (prodBlockDiagonal A + J ⊗ₖ H) =
      kroneckerVec (Pi.single i (1 : R)) (ξ ᵥ* (A i + J i i • H)) := by
  refine Papers.arxiv_2012_10665.kroneckerVec_single_vecMul_prodBlockDiagonal_add_kronecker_eq
    fun j hij ↦ ?_
  by_cases hs : i.val + 1 = j.val
  · exact hcoupl j hs
  · exact Or.inl (hJ.1 i j (fun hval ↦ hij (Fin.ext hval)) (fun hval ↦ hs hval.symm))

/-- Predicate asserting that `J : Matrix (Fin N) (Fin N) R` contains a Jordan chain of length `l`
starting at index `i₀`, i.e. `1 ≤ l`, `i₀.val + l ≤ N`, and `J i j = 1` on every consecutive
superdiagonal step inside `[i₀, i₀ + l - 1]`. -/
def HasJordanBlockAt {N : ℕ} {R : Type*} [One R]
    (J : Matrix (Fin N) (Fin N) R) (i₀ : Fin N) (l : ℕ) : Prop :=
  1 ≤ l ∧ i₀.val + l ≤ N ∧
    ∀ i j : Fin N, i₀.val ≤ i.val → j.val < i₀.val + l → i.val + 1 = j.val → J i j = 1

/-- Definitional expansion of `HasJordanBlockAt`. -/
theorem hasJordanBlockAt_def {N : ℕ} {R : Type*} [One R]
    (J : Matrix (Fin N) (Fin N) R) (i₀ : Fin N) (l : ℕ) :
    HasJordanBlockAt J i₀ l ↔
      1 ≤ l ∧ i₀.val + l ≤ N ∧
        ∀ i j : Fin N, i₀.val ≤ i.val → j.val < i₀.val + l → i.val + 1 = j.val → J i j = 1 :=
  Iff.rfl

/-- Characterization of `HasJordanBlockAt`. -/
@[simp, grind =]
theorem hasJordanBlockAt_iff {N : ℕ} {R : Type*} [One R]
    {J : Matrix (Fin N) (Fin N) R} {i₀ : Fin N} {l : ℕ} :
    HasJordanBlockAt J i₀ l ↔
      1 ≤ l ∧ i₀.val + l ≤ N ∧
        ∀ i j : Fin N, i₀.val ≤ i.val → j.val < i₀.val + l → i.val + 1 = j.val → J i j = 1 :=
  Iff.rfl

/-- Predicate asserting that `[i₀, i₀ + l - 1]` is a *maximal* Jordan block of `J` of order `l`. -/
def IsMaximalJordanBlockAt {N : ℕ} {R : Type*} [Zero R] [One R]
    (J : Matrix (Fin N) (Fin N) R) (i₀ : Fin N) (l : ℕ) : Prop :=
  HasJordanBlockAt J i₀ l ∧
    (∀ p : Fin N, p.val + 1 = i₀.val → J p i₀ = 0) ∧
    (∀ q r : Fin N, q.val + 1 = i₀.val + l → r.val = i₀.val + l → J q r = 0)

/-- Definitional expansion of `IsMaximalJordanBlockAt`. -/
theorem isMaximalJordanBlockAt_def {N : ℕ} {R : Type*} [Zero R] [One R]
    (J : Matrix (Fin N) (Fin N) R) (i₀ : Fin N) (l : ℕ) :
    IsMaximalJordanBlockAt J i₀ l ↔
      HasJordanBlockAt J i₀ l ∧
        (∀ p : Fin N, p.val + 1 = i₀.val → J p i₀ = 0) ∧
        (∀ q r : Fin N, q.val + 1 = i₀.val + l → r.val = i₀.val + l → J q r = 0) :=
  Iff.rfl

/-- Characterization of `IsMaximalJordanBlockAt`. -/
@[simp, grind =]
theorem isMaximalJordanBlockAt_iff {N : ℕ} {R : Type*} [Zero R] [One R]
    {J : Matrix (Fin N) (Fin N) R} {i₀ : Fin N} {l : ℕ} :
    IsMaximalJordanBlockAt J i₀ l ↔
      HasJordanBlockAt J i₀ l ∧
        (∀ p : Fin N, p.val + 1 = i₀.val → J p i₀ = 0) ∧
        (∀ q r : Fin N, q.val + 1 = i₀.val + l → r.val = i₀.val + l → J q r = 0) :=
  Iff.rfl

/-- All diagonal entries inside a Jordan block `[i₀, i₀ + l - 1]` are equal to `J i₀ i₀`. -/
theorem IsUpperJordanForm.diag_eq_of_hasJordanBlockAt {N : ℕ} {R : Type*} [Zero R] [One R]
    {J : Matrix (Fin N) (Fin N) R} (hJ : IsUpperJordanForm J) {i₀ : Fin N} {l : ℕ}
    (hblock : HasJordanBlockAt J i₀ l) {i : Fin N} (hi1 : i₀.val ≤ i.val)
    (hi2 : i.val < i₀.val + l) : J i i = J i₀ i₀ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi1
  induction k generalizing i with
  | zero => have heq : i = i₀ := Fin.ext (by omega); subst heq; rfl
  | succ k ih =>
    let p : Fin N := ⟨i₀.val + k, by omega⟩
    have hp : J p p = J i₀ i₀ := ih (i := p) (by simp [p]) (by simp [p]; omega) (by simp [p])
    have hs : p.val + 1 = i.val := by simp [p]; omega
    rw [← hJ.diag_eq_of_superdiag_eq_one hs (hblock.2.2 p i (by simp [p]) hi2 hs), hp]

/-- Every superdiagonal `1` in an upper Jordan form matrix belongs to a maximal Jordan block of
order at least `2`. -/
theorem IsUpperJordanForm.exists_isMaximalJordanBlockAt_of_superdiag_eq_one {N : ℕ} {R : Type*}
    [Zero R] [One R] {J : Matrix (Fin N) (Fin N) R} (hJ : IsUpperJordanForm J)
    {i₀ j₀ : Fin N} (hs : i₀.val + 1 = j₀.val) (h1 : J i₀ j₀ = 1) :
    ∃ (a : Fin N) (l : ℕ), 2 ≤ l ∧ IsMaximalJordanBlockAt J a l ∧
      a.val ≤ i₀.val ∧ j₀.val < a.val + l := by
  classical
  let leftSet : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦
    k.val ≤ i₀.val ∧ ∀ p q : Fin N, k.val ≤ p.val → q.val ≤ i₀.val → p.val + 1 = q.val →
      J p q = 1
  have hi₀_left : i₀ ∈ leftSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, le_rfl, fun p q hp hq hpq ↦ by omega⟩
  let a : Fin N := leftSet.min' ⟨i₀, hi₀_left⟩
  have ha_mem := Finset.mem_filter.mp (leftSet.min'_mem ⟨i₀, hi₀_left⟩)
  let rightSet : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦
    j₀.val ≤ k.val ∧ ∀ p q : Fin N, j₀.val ≤ p.val → q.val ≤ k.val → p.val + 1 = q.val →
      J p q = 1
  have hj₀_right : j₀ ∈ rightSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, le_rfl, fun p q hp hq hpq ↦ by omega⟩
  let b : Fin N := rightSet.max' ⟨j₀, hj₀_right⟩
  have hb_mem := Finset.mem_filter.mp (rightSet.max'_mem ⟨j₀, hj₀_right⟩)
  refine ⟨a, b.val + 1 - a.val, by omega, ⟨⟨by omega, by omega, ?_⟩, ?_, ?_⟩,
    ha_mem.2.1, by omega⟩
  · intro p q hp hq hpq
    by_cases hqi : q.val ≤ i₀.val
    · exact ha_mem.2.2 p q hp hqi hpq
    · by_cases hpj : j₀.val ≤ p.val
      · exact hb_mem.2.2 p q hpj (by omega) hpq
      · have hpi : p = i₀ := Fin.ext (by omega); have hqj : q = j₀ := Fin.ext (by omega)
        subst hpi hqj; exact h1
  · intro p hpa; rcases hJ.2.1 p a hpa with h0 | h1p
    · exact h0
    · have hp_mem : p ∈ leftSet := Finset.mem_filter.mpr
        ⟨Finset.mem_univ p, by omega, fun x y hx hy hxy ↦ by
          by_cases hya : y = a
          · subst hya; have hxp : x = p := Fin.ext (by omega); subst hxp; exact h1p
          · exact ha_mem.2.2 x y (by omega) hy hxy⟩
      exact absurd (leftSet.min'_le p hp_mem) (not_le.mpr (Fin.lt_def.mpr (by omega)))
  · intro q r hqb hrb; have hqb' : q = b := Fin.ext (by omega); subst hqb'
    rcases hJ.2.1 b r (by omega) with h0 | h1r
    · exact h0
    · have hr_mem : r ∈ rightSet := Finset.mem_filter.mpr
        ⟨Finset.mem_univ r, by omega, fun x y hx hy hxy ↦ by
          by_cases hxq : y = r
          · subst hxq; have hxq' : x = b := Fin.ext (by omega); subst hxq'; exact h1r
          · exact hb_mem.2.2 x y hx (by omega) hxy⟩
      exact absurd (rightSet.le_max' r hr_mem) (not_le.mpr (Fin.lt_def.mpr (by omega)))

/-- Over a nontrivial semiring, an upper Jordan form matrix fails to be diagonal if and only if
it contains a maximal Jordan block of order at least `2`. -/
theorem IsUpperJordanForm.not_isDiag_iff_exists_isMaximalJordanBlockAt {N : ℕ} {R : Type*}
    [Semiring R] [Nontrivial R] {J : Matrix (Fin N) (Fin N) R} (hJ : IsUpperJordanForm J) :
    ¬ J.IsDiag ↔ ∃ (a : Fin N) (l : ℕ), 2 ≤ l ∧ IsMaximalJordanBlockAt J a l := by
  constructor
  · intro hnd
    rw [hJ.isDiag_iff] at hnd
    push Not at hnd
    rcases hnd with ⟨i, j, hs, hne0⟩
    have h1 : J i j = 1 := (hJ.2.1 i j hs).resolve_left hne0
    obtain ⟨a, l, hl, hmax, -⟩ := hJ.exists_isMaximalJordanBlockAt_of_superdiag_eq_one hs h1
    exact ⟨a, l, hl, hmax⟩
  · rintro ⟨a, l, hl, hmax⟩ hd
    rw [hJ.isDiag_iff] at hd
    let j : Fin N := ⟨a.val + 1, by have := hmax.1.2.1; omega⟩
    have h1 : J a j = 1 := hmax.1.2.2 a j le_rfl (by simp [j]; omega) (by simp [j])
    have h0 : J a j = 0 := hd a j (by simp [j])
    exact zero_ne_one (h0.symm.trans h1)

/-- **Existence of Jordan canonical form (block-parametrized)**: over any algebraically closed
field `K`, every matrix `C : Matrix (Fin N) (Fin N) K` is similar to an explicit
`upperJordanMatrix K lam len` with positive block sizes `0 < len s`. -/
theorem exists_upperJordanMatrix_similar {N : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (C : Matrix (Fin N) (Fin N) K) :
    ∃ (r : ℕ) (lam : Fin r → K) (len : Fin r → ℕ) (hsum : ∑ s, len s = N)
      (T : Matrix (Fin N) (Fin N) K),
      (∀ s, 0 < len s) ∧ IsUnit T ∧
        T * C * T⁻¹ = (upperJordanMatrix K lam len).reindex (finCongr hsum) (finCongr hsum) := by
  classical
  let f : Module.End K (Fin N → K) := C.toLin'
  have h_fin : {μ : K | f.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  let s : Finset K := h_fin.toFinset
  let e_eig : Fin s.card ≃ s := (Finset.equivFin s).symm
  let μ : Fin s.card → K := fun k ↦ (e_eig k).1
  let W : Fin s.card → Submodule K (Fin N → K) := fun k ↦ f.maxGenEigenspace (μ k)
  have hμ_inj : Function.Injective μ := fun k₁ k₂ h ↦ e_eig.injective (Subtype.ext h)
  have hind : iSupIndep W := f.independent_maxGenEigenspace.comp hμ_inj
  have hsup : ⨆ k, W k = ⊤ := by
    rw [← f.iSup_maxGenEigenspace_eq_top]
    refine le_antisymm (iSup_le fun k ↦ le_iSup f.maxGenEigenspace (μ k)) (iSup_le fun lam ↦ ?_)
    by_cases hbot : f.maxGenEigenspace lam = ⊥
    · rw [hbot]; exact bot_le
    · have hmem : lam ∈ s := h_fin.mem_toFinset.mpr hbot
      have hμk : μ (e_eig.symm ⟨lam, hmem⟩) = lam :=
        congrArg Subtype.val (e_eig.apply_symm_apply ⟨lam, hmem⟩)
      rw [← hμk]; exact le_iSup W _
  have hds : DirectSum.IsInternal W :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hsup
  have hWn : ∀ k, ∀ x ∈ W k, (f - algebraMap K (Module.End K (Fin N → K)) (μ k)) x ∈ W k :=
    fun k x hx ↦ f.mapsTo_maxGenEigenspace_of_comm
      (Algebra.mul_sub_algebraMap_commutes f (μ k)) (μ k) hx
  let n_k (k : Fin s.card) : Module.End K (W k) :=
    (f - algebraMap K (Module.End K (Fin N → K)) (μ k)).restrict (hWn k)
  have hn_nil (k : Fin s.card) : IsNilpotent (n_k k) :=
    f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (μ k)
  choose ι_k hι_k hc_k using fun k ↦ Module.End.exists_jordanChainBasis (hn_nil k)
  let c_k (k : Fin s.card) : (n_k k).JordanChainBasis (ι_k k) := Classical.choice (hc_k k)
  let b_k (k : Fin s.card) : Module.Basis (Σ i : ι_k k, Fin ((c_k k).len i)) K (W k) :=
    (c_k k).basis.reindex (Equiv.sigmaCongrRight fun _ ↦ Fin.revPerm)
  let B : Module.Basis (Σ k : Fin s.card, Σ i : ι_k k, Fin ((c_k k).len i)) K (Fin N → K) :=
    hds.collectedBasis b_k
  let _ (k : Fin s.card) : Fintype (ι_k k) := hι_k k
  let I_tot := Σ k : Fin s.card, ι_k k
  let r : ℕ := Fintype.card I_tot
  let e_I : Fin r ≃ I_tot := (Fintype.equivFin I_tot).symm
  let lam : Fin r → K := fun t ↦ μ (e_I t).1
  let len : Fin r → ℕ := fun t ↦ (c_k (e_I t).1).len (e_I t).2
  have hlen_pos : ∀ t, 0 < len t := fun t ↦ (c_k (e_I t).1).len_pos (e_I t).2
  let e_sig : (Σ t : Fin r, Fin (len t)) ≃
      (Σ k : Fin s.card, Σ i : ι_k k, Fin ((c_k k).len i)) :=
    { toFun := fun ⟨t, a⟩ ↦ ⟨(e_I t).1, ⟨(e_I t).2, a⟩⟩
      invFun := fun ⟨k, ⟨i, a⟩⟩ ↦ ⟨e_I.symm ⟨k, i⟩,
        cast (congrArg (fun p : I_tot ↦ Fin ((c_k p.1).len p.2))
          (e_I.apply_symm_apply ⟨k, i⟩).symm) a⟩
      left_inv := fun ⟨t, a⟩ ↦ Sigma.ext (e_I.symm_apply_apply t) (cast_heq _ a)
      right_inv := fun ⟨k, ⟨i, a⟩⟩ ↦ by
        dsimp only
        have h : ∀ (p : I_tot) (hp : ⟨k, i⟩ = p),
            (⟨p.1, ⟨p.2, cast (congrArg (fun q : I_tot ↦ Fin ((c_k q.1).len q.2)) hp) a⟩⟩ :
              Σ k : Fin s.card, Σ i : ι_k k, Fin ((c_k k).len i)) = ⟨k, ⟨i, a⟩⟩ := by
          rintro p rfl; rfl
        exact h (e_I (e_I.symm ⟨k, i⟩)) (e_I.apply_symm_apply ⟨k, i⟩).symm }
  let B_sig : Module.Basis (Σ t : Fin r, Fin (len t)) K (Fin N → K) := B.reindex e_sig.symm
  have hsum : ∑ t : Fin r, len t = N := by
    have hcard := Module.finrank_eq_card_basis B_sig
    rw [Module.finrank_fin_fun] at hcard
    simpa [Fintype.card_sigma, Fintype.card_fin] using hcard.symm
  let e_fin : (Σ t : Fin r, Fin (len t)) ≃ Fin N := finSigmaFinEquiv.trans (finCongr hsum)
  let B_fin : Module.Basis (Fin N) K (Fin N → K) := B_sig.reindex e_fin
  have hB_sig_coe (t : Fin r) (a : Fin (len t)) :
      B_sig ⟨t, a⟩ = ((c_k (e_I t).1).basis ⟨(e_I t).2, a.rev⟩ : Fin N → K) := by
    simp [B_sig, B, hds.collectedBasis_coe, b_k, e_sig]
  have hf_B_sig (t : Fin r) (a : Fin (len t)) :
      f (B_sig ⟨t, a⟩) = lam t • B_sig ⟨t, a⟩ +
        if h : 0 < a.val then B_sig ⟨t, ⟨a.val - 1, by omega⟩⟩ else 0 := by
    rw [hB_sig_coe]
    let k := (e_I t).1; let i := (e_I t).2; let x : W k := (c_k k).basis ⟨i, a.rev⟩
    have hf_eq : f (x : Fin N → K) = μ k • (x : Fin N → K) + ((n_k k x : W k) : Fin N → K) := by
      have hsub : (f - algebraMap K (Module.End K (Fin N → K)) (μ k)) (x : Fin N → K) =
          ((n_k k x : W k) : Fin N → K) := rfl
      rw [← hsub]; simp [Algebra.algebraMap_eq_smul_one]
    rw [hf_eq]; congr 1; rw [Module.End.JordanChainBasis.apply_basis]
    by_cases ha : 0 < a.val
    · have hlt : (a.rev : ℕ) + 1 < (c_k k).len i := by
        simp only [Fin.val_rev]; change len t - (a.val + 1) + 1 < len t; omega
      simp only [hlt, ha, ↓reduceDIte]
      have ha_rev : (⟨(a.rev : ℕ) + 1, hlt⟩ : Fin ((c_k k).len i)) =
          (⟨a.val - 1, by omega⟩ : Fin (len t)).rev := by
        ext; simp only [Fin.val_rev]
        change len t - (a.val + 1) + 1 = len t - ((a.val - 1) + 1); omega
      rw [ha_rev, hB_sig_coe]
    · have hnot : ¬ (a.rev : ℕ) + 1 < (c_k k).len i := by
        simp only [Fin.val_rev]; change ¬ (len t - (a.val + 1) + 1 < len t)
        have hpos := hlen_pos t; omega
      simp only [hnot, ha, ↓reduceDIte]; rfl
  have hmat_sig : LinearMap.toMatrix B_sig B_sig f =
      Matrix.blockDiagonal' fun t ↦ upperJordanBlock K (lam t) (len t) := by
    ext ⟨t₁, a₁⟩ ⟨t₂, a₂⟩
    rw [LinearMap.toMatrix_apply, hf_B_sig, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul, Matrix.blockDiagonal'_apply]
    by_cases h12 : t₁ = t₂
    · subst h12
      simp only [↓reduceDIte, cast_eq, upperJordanBlock_apply, Finsupp.single_apply]
      by_cases ha0 : 0 < a₂.val
      · simp only [ha0, ↓reduceDIte, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases ha12 : a₁ = a₂
        · subst ha12
          simp [Fin.ext_iff, show a₁.val - 1 ≠ a₁.val by omega]
        · simp only [ha12, Ne.symm ha12, ↓reduceIte, mul_zero, zero_add, Sigma.mk.inj_iff,
            heq_eq_eq, true_and, Fin.ext_iff]
          by_cases hs : a₁.val + 1 = a₂.val <;> simp [hs] <;> omega
      · simp only [ha0, ↓reduceDIte, map_zero, Finsupp.zero_apply, add_zero]
        by_cases ha12 : a₁ = a₂
        · subst ha12; simp
        · simp [ha12, Ne.symm ha12, show a₂.val = 0 by omega]
    · simp only [h12, ↓reduceDIte, Finsupp.single_apply]
      by_cases ha0 : 0 < a₂.val
      · simp [ha0, Module.Basis.repr_self, Ne.symm h12]
      · simp [ha0, Ne.symm h12]
  have hmat_fin : LinearMap.toMatrix B_fin B_fin f =
      (upperJordanMatrix K lam len).reindex (finCongr hsum) (finCongr hsum) := by
    have hreidx : LinearMap.toMatrix B_fin B_fin f =
        (LinearMap.toMatrix B_sig B_sig f).reindex e_fin e_fin := by
      ext i j; simp [B_fin, LinearMap.toMatrix_apply]
    rw [hreidx, hmat_sig]; ext i j; simp [upperJordanMatrix_def, e_fin]
  let T : Matrix (Fin N) (Fin N) K := B_fin.toMatrix (Pi.basisFun K (Fin N))
  let Tinv : Matrix (Fin N) (Fin N) K := (Pi.basisFun K (Fin N)).toMatrix B_fin
  have hTTinv : T * Tinv = 1 := by
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  have hTinvT : Tinv * T = 1 := by
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  refine ⟨r, lam, len, hsum, T, hlen_pos, ⟨⟨T, Tinv, hTTinv, hTinvT⟩, rfl⟩, ?_⟩
  rw [Matrix.inv_eq_right_inv hTTinv, ← hmat_fin]
  have hC : C = LinearMap.toMatrix (Pi.basisFun K (Fin N)) (Pi.basisFun K (Fin N)) f :=
    (LinearMap.toMatrix'_toLin' C).symm
  rw [hC]; exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix _ _ _ _ _

/-- **Existence of Jordan canonical form**: over any algebraically closed field `K`, every matrix
`C : Matrix (Fin N) (Fin N) K` is similar to a matrix `J` satisfying `IsUpperJordanForm`. -/
theorem exists_upperJordanForm_similar {N : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (C : Matrix (Fin N) (Fin N) K) :
    ∃ T J : Matrix (Fin N) (Fin N) K, IsUnit T ∧ T * C * T⁻¹ = J ∧ IsUpperJordanForm J := by
  obtain ⟨r, lam, len, hsum, T, -, hT, hsim⟩ := exists_upperJordanMatrix_similar C
  exact ⟨T, (upperJordanMatrix K lam len).reindex (finCongr hsum) (finCongr hsum), hT, hsim,
    (isUpperJordanForm_upperJordanMatrix lam len).reindex_finCongr hsum⟩

end UpperJordan

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Nontrivial `Fin 2` witnesses for `IsUpperJordanForm`: a non-diagonal order-2 Jordan
block satisfies `IsUpperJordanForm`, while a strictly lower-triangular matrix does not. -/
theorem exists_isUpperJordanForm_fin_two_and_not :
    (∃ J : Matrix (Fin 2) (Fin 2) ℝ, IsUpperJordanForm J ∧ ¬ J.IsDiag) ∧
    (∃ M : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsUpperJordanForm M) := by
  refine ⟨⟨upperJordanBlock ℝ 3 2, isUpperJordanForm_upperJordanBlock 3, ?_⟩,
    ⟨Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0, ?_⟩⟩
  · intro hd; have h01 := hd (by decide : (0 : Fin 2) ≠ 1); simp at h01
  · intro hJ; have h10 := hJ.1 1 0 (by decide) (by decide); simp at h10

/-- Nontrivial `Fin 2` commutation witnesses for `T ⊗ₖ 1` and `prodBlockDiagonal A`: a
heterogeneous pair `A 0 ≠ A 1` forces `T` to be diagonal when `T ⊗ₖ 1` commutes with
`prodBlockDiagonal A`, whereas an arbitrary non-diagonal invertible `T` commutes with a
homogeneous block family. -/
theorem exists_commute_kronecker_one_prodBlockDiagonal_witness :
    (∃ (T : Matrix (Fin 2) (Fin 2) ℝ) (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j, i ≠ j → A i ≠ A j) ∧ IsUnit T ∧ T.IsDiag ∧
        Commute (T ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (prodBlockDiagonal A)) ∧
    (∃ (T : Matrix (Fin 2) (Fin 2) ℝ) (A₀ : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ T.IsDiag ∧ IsUnit T ∧
        Commute (T ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (prodBlockDiagonal fun _ : Fin 2 ↦ A₀)) := by
  let A_het : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i = 0 then 1 else 0
  let T_non : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i ≤ j then 1 else 0
  let T_inv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
  have hTT : T_non * T_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T_non, T_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hTT' : T_inv * T_non = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T_non, T_inv, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨1, A_het, ?_, isUnit_one, Matrix.isDiag_one, ?_⟩,
    ⟨T_non, 1, ?_, ⟨⟨T_non, T_inv, hTT, hTT'⟩, rfl⟩,
      commute_kronecker_one_prodBlockDiagonal_const T_non 1⟩⟩
  · intro i j hij heq
    have h00 := congrFun (congrFun heq 0) 0; fin_cases i <;> fin_cases j <;> simp_all [A_het]
  · rw [Matrix.one_kronecker_one]; exact Commute.one_left _
  · intro hd; have h01 := hd (by decide : (0 : Fin 2) ≠ 1); simp [T_non] at h01

end Witnesses

end Papers.arxiv_2012_10665
