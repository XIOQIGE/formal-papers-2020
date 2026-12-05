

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

public import Papers.arxiv_2012_10665.Model

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Controllability of Heterogeneous Networked Systems in a General Topology

This module formalizes Section 4.1 (Controllability in a General Network Topology) of Abhijith
Ajayakumar and Raju K. George, *Controllability of LTI Networked Systems with Heterogeneous
Dynamics* (`arXiv:2012.10665v2`), covering the left-eigenvector and spectrum representation theorem,
the main necessary and sufficient controllability criterion for heterogeneous and homogeneous
networked systems over general directed weighted topologies, its uncontrollability corollary, the
diagonalizable homogeneous corollary of Hao et al. (2018), and the structural remark on
block-diagonal commutation.

## Main declarations

* **Left eigenvectors and spectrum of `networkStateMatrix`**:
  `Papers.arxiv_2012_10665.spectrum_networkStateMatrix_eq_iUnion`,
  `Papers.arxiv_2012_10665.isLeftEigenpair_kroneckerVec_row_networkStateMatrix`,
  `Papers.arxiv_2012_10665.exists_eq_sum_kroneckerVec_of_isLeftEigenpair_networkStateMatrix`,
  `Papers.arxiv_2012_10665.isLeftEigenpair_networkStateMatrix_iff`.
* **General heterogeneous controllability criterion**:
  `Papers.arxiv_2012_10665.basisCond_of_basisFree`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_iff_basisFree_of_isAlgClosed`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_iff_of_isAlgClosed`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_iff_real`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_iff_of_isDiag_real`.
* **Uncontrollability corollary**:
  `not_isControllable_networkStateMatrix_of_row_vecMul_eq_zero_of_isAlgClosed`,
  `Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_row_vecMul_eq_zero_real`,
  `not_isControllable_networkStateMatrix_of_row_vecMul_eq_zero_of_isDiag_real`.
* **Homogeneous controllability criterion**:
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_const_iff_of_isAlgClosed`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_const_iff_real`.
* **Diagonalizable homogeneous corollary (Hao et al. 2018)**:
  `Papers.arxiv_2012_10665.isControllable_of_isControllable_networkStateMatrix_const`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_const_iff_hao_of_isAlgClosed`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_const_iff_hao_real`.
* **Commutation remark**: `Papers.arxiv_2012_10665.commute_kronecker_one_prodBlockDiagonal_remark`.

## Source correspondence

Corresponds to Section 4.1 (Controllability in a General Network Topology):
* Theorem 4.1 (left eigenvectors and spectrum of `F`):
  `Papers.arxiv_2012_10665.spectrum_networkStateMatrix_eq_iUnion`,
  `Papers.arxiv_2012_10665.isLeftEigenpair_kroneckerVec_row_networkStateMatrix`,
  `Papers.arxiv_2012_10665.exists_eq_sum_kroneckerVec_of_isLeftEigenpair_networkStateMatrix`,
  `Papers.arxiv_2012_10665.isLeftEigenpair_networkStateMatrix_iff`.
* Theorem 4.2 (necessary and sufficient heterogeneous controllability criterion):
  `Papers.arxiv_2012_10665.basisCond_of_basisFree`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_iff_of_isAlgClosed`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_iff_basisFree_of_isAlgClosed`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_iff_real`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_iff_of_isDiag_real`.
* Corollary 1 (uncontrollability when `e_i T D = 0`):
  `not_isControllable_networkStateMatrix_of_row_vecMul_eq_zero_of_isAlgClosed`,
  `Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_row_vecMul_eq_zero_real`,
  `not_isControllable_networkStateMatrix_of_row_vecMul_eq_zero_of_isDiag_real`.
* Theorem 4.3 (homogeneous specialization):
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_const_iff_of_isAlgClosed`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_const_iff_real`.
* Corollary 2 (Hao et al. 2018, diagonalizable `C`):
  `Papers.arxiv_2012_10665.isControllable_of_isControllable_networkStateMatrix_const`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_const_iff_hao_of_isAlgClosed`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_const_iff_hao_real`.
* Remark 4.1 (`T ⊗ I` commuting with block-diagonal `A`):
  `Papers.arxiv_2012_10665.commute_kronecker_one_prodBlockDiagonal_remark`.
-/

@[expose] public section

open scoped Kronecker Matrix
open Matrix

namespace Papers.arxiv_2012_10665

/-! ### 1. Spectrum and left-eigenvector representation (Theorem 4.1) -/

section LeftEigenvectorsAndSpectrum

private lemma isUpperJordanForm_of_isDiag {N : ℕ} {R : Type*} [MulZeroOneClass R]
    {J : Matrix (Fin N) (Fin N) R} (hJ : J.IsDiag) : IsUpperJordanForm J := by
  refine ⟨fun i j hij _ ↦ hJ (by intro heq; exact hij (congrArg Fin.val heq).symm),
    fun i j hs ↦ Or.inl (hJ (by intro heq; subst heq; omega)),
    fun i j hs h1 ↦ ?_⟩
  have h0 : J i j = 0 := hJ (by intro heq; subst heq; omega)
  rw [h0] at h1
  have hsub : Subsingleton R := subsingleton_of_zero_eq_one h1
  exact Subsingleton.elim _ _

private lemma isUpperJordanForm_annih_of_isDiag {N : ℕ} {n R : Type*} [Fintype n] [Semiring R]
    [Nontrivial R] {A : Fin N → Matrix n n R} {J : Matrix (Fin N) (Fin N) R} {H : Matrix n n R}
    (hJdiag : J.IsDiag) :
    ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : R) (ξ : n → R), IsLeftEigenpair (A i + J i i • H) μ ξ → ξ ᵥ* H = 0 := by
  intro i₀ l hl hmax
  have hnot := (isUpperJordanForm_of_isDiag hJdiag).not_isDiag_iff_exists_isMaximalJordanBlockAt
  exact False.elim (hnot.mpr ⟨i₀, l, hl, hmax⟩ hJdiag)

/-- Over any field `K`, if `T` is invertible, `T ⊗ₖ 1` commutes with `prodBlockDiagonal A`, and
`T * C * T⁻¹ = J` is in upper Jordan canonical form, then `spectrum K (networkStateMatrix A C H)`
equals `⋃ i, spectrum K (A i + J i i • H)`. -/
theorem spectrum_networkStateMatrix_eq_iUnion {N : ℕ} {n K : Type*} [Field K]
    [DecidableEq n] [Fintype n] {A : Fin N → Matrix n n K} {C T J : Matrix (Fin N) (Fin N) K}
    {H : Matrix n n K} (hT : IsUnit T)
    (hcomm : Commute (T ⊗ₖ (1 : Matrix n n K)) (prodBlockDiagonal A))
    (hsim : T * C * T⁻¹ = J) (hJ : IsUpperJordanForm J) :
    spectrum K (networkStateMatrix A C H) = ⋃ i : Fin N, spectrum K (A i + J i i • H) := by
  rw [networkStateMatrix_def]
  exact spectrum_prodBlockDiagonal_add_kronecker_of_similarity hT hcomm hsim hJ.isUpperTriangular

private lemma jordanBlock_annih_step {N : ℕ} {m R : Type*} [CommRing R] [Fintype m]
    {A : Fin N → Matrix m m R} {J : Matrix (Fin N) (Fin N) R} {H : Matrix m m R}
    (hJ : IsUpperJordanForm J)
    (hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : R) (ξ : m → R), IsLeftEigenpair (A i + J i i • H) μ ξ → ξ ᵥ* H = 0)
    {i j : Fin N} (hs : i.val + 1 = j.val) (hJij : J i j ≠ 0) {μ : R} {ξ : m → R}
    (hξ : IsLeftEigenpair (A i + J i i • H) μ ξ) :
    ξ ᵥ* H = 0 := by
  have h1 : J i j = 1 := (hJ.superdiag_eq_zero_or_one hs).resolve_left hJij
  obtain ⟨a, l, hl, hmax, ha_le, hj_lt⟩ :=
    hJ.exists_isMaximalJordanBlockAt_of_superdiag_eq_one hs h1
  exact hannih a l hl hmax i ha_le (by omega) μ ξ hξ

private lemma vecMul_tilde_kroneckerVec_single {N : ℕ} {m R : Type*} [CommRing R] [Fintype m]
    {A : Fin N → Matrix m m R} {J : Matrix (Fin N) (Fin N) R} {H : Matrix m m R}
    (hJ : IsUpperJordanForm J)
    (hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : R) (ξ : m → R), IsLeftEigenpair (A i + J i i • H) μ ξ → ξ ᵥ* H = 0)
    {i : Fin N} {μ : R} {ξ : m → R} (hξ : ξ ᵥ* (A i + J i i • H) = μ • ξ) :
    kroneckerVec (Pi.single i (1 : R)) ξ ᵥ* (prodBlockDiagonal A + J ⊗ₖ H) =
      μ • kroneckerVec (Pi.single i (1 : R)) ξ := by
  by_cases hξ0 : ξ = 0
  · subst hξ0; simp
  · have hcoupl : ∀ j : Fin N, i.val + 1 = j.val → J i j = 0 ∨ ξ ᵥ* H = 0 := by
      intro j hs
      by_cases h0 : J i j = 0
      · exact Or.inl h0
      · exact Or.inr (jordanBlock_annih_step hJ hannih hs h0 ⟨hξ0, hξ⟩)
    rw [hJ.kroneckerVec_single_vecMul_prodBlockDiagonal_add_kronecker_eq hcoupl, hξ,
      kroneckerVec_smul_right]

private lemma isLeftEigenpair_conj_of_tilde {N : ℕ} {m R : Type*} [CommRing R]
    [DecidableEq m] [Fintype m] {A : Fin N → Matrix m m R} {C T J : Matrix (Fin N) (Fin N) R}
    {H : Matrix m m R} (hT : IsUnit T)
    (hcomm : Commute (T ⊗ₖ (1 : Matrix m m R)) (prodBlockDiagonal A))
    (hsim : T * C * T⁻¹ = J) {μ : R} {w : Fin N × m → R}
    (hw : IsLeftEigenpair (prodBlockDiagonal A + J ⊗ₖ H) μ w) :
    IsLeftEigenpair (networkStateMatrix A C H) μ (w ᵥ* (T ⊗ₖ (1 : Matrix m m R))) := by
  have hunit : IsUnit (T ⊗ₖ (1 : Matrix m m R)) := Matrix.IsUnit.kronecker hT isUnit_one
  have hconj :
      (T ⊗ₖ (1 : Matrix m m R)) * networkStateMatrix A C H * (T ⊗ₖ (1 : Matrix m m R))⁻¹ =
        prodBlockDiagonal A + J ⊗ₖ H := by
    rw [kronecker_one_mul_networkStateMatrix_mul_inv hT hcomm, hsim, networkStateMatrix_def]
  exact hw.vecMul_similarity hunit hconj

/-- **Forward left-eigenvector construction**: over any commutative ring `R`, if `T` is invertible,
`T ⊗ₖ 1` commutes with `prodBlockDiagonal A`, `T * C * T⁻¹ = J` is in upper Jordan canonical form
satisfying the Jordan-block annihilation condition `ξ ᵥ* H = 0` on every maximal block of order
`≥ 2`, and `(μ, ξ)` is a left eigenpair of `A i + J i i • H`, then
`(μ, kroneckerVec (T.row i) ξ)` is a left eigenpair of `networkStateMatrix A C H`. -/
theorem isLeftEigenpair_kroneckerVec_row_networkStateMatrix {N : ℕ} {n R : Type*} [CommRing R]
    [DecidableEq n] [Fintype n] {A : Fin N → Matrix n n R} {C T J : Matrix (Fin N) (Fin N) R}
    {H : Matrix n n R} (hT : IsUnit T)
    (hcomm : Commute (T ⊗ₖ (1 : Matrix n n R)) (prodBlockDiagonal A))
    (hsim : T * C * T⁻¹ = J) (hJ : IsUpperJordanForm J)
    (hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : R) (ξ : n → R), IsLeftEigenpair (A i + J i i • H) μ ξ → ξ ᵥ* H = 0)
    {i : Fin N} {μ : R} {ξ : n → R} (hξ : IsLeftEigenpair (A i + J i i • H) μ ξ) :
    IsLeftEigenpair (networkStateMatrix A C H) μ (kroneckerVec (T.row i) ξ) := by
  have hsingle : IsLeftEigenpair (prodBlockDiagonal A + J ⊗ₖ H) μ
      (kroneckerVec (Pi.single i (1 : R)) ξ) := by
    refine ⟨fun h0 ↦ hξ.ne_zero (funext fun a ↦ by simpa using congrFun h0 (i, a)), ?_⟩
    exact vecMul_tilde_kroneckerVec_single hJ hannih hξ.vecMul_eq_smul
  have htr := isLeftEigenpair_conj_of_tilde hT hcomm hsim hsingle
  rwa [kroneckerVec_single_vecMul_kronecker, Matrix.vecMul_one] at htr

private lemma slice_vecMul_eq_smul_of_isLeftEigenpair_tilde {N : ℕ} {m R : Type*} [CommRing R]
    [Fintype m] {A : Fin N → Matrix m m R} {J : Matrix (Fin N) (Fin N) R} {H : Matrix m m R}
    (hJ : IsUpperJordanForm J)
    (hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : R) (ξ : m → R), IsLeftEigenpair (A i + J i i • H) μ ξ → ξ ᵥ* H = 0)
    {σ : R} {w : Fin N × m → R} (hweig : w ᵥ* (prodBlockDiagonal A + J ⊗ₖ H) = σ • w) :
    ∀ j : Fin N, (fun a ↦ w (j, a)) ᵥ* (A j + J j j • H) = σ • (fun a ↦ w (j, a)) := by
  suffices h : ∀ (k : ℕ) (hk : k < N),
      (fun a ↦ w (⟨k, hk⟩, a)) ᵥ* (A ⟨k, hk⟩ + J ⟨k, hk⟩ ⟨k, hk⟩ • H) =
        σ • (fun a ↦ w (⟨k, hk⟩, a)) by
    intro j
    simpa using h j.val j.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let j : Fin N := ⟨k, hk⟩
    have hj_slice :
        (fun b ↦ (w ᵥ* (prodBlockDiagonal A + J ⊗ₖ H)) (j, b)) = σ • fun a ↦ w (j, a) := by
      ext b
      exact congrFun hweig (j, b)
    by_cases hprev : ∀ i : Fin N, i.val + 1 = j.val → J i j = 0
    · rw [← hj_slice]
      exact (hJ.vecMul_prodBlockDiagonal_add_kronecker_slice_eq_zero H w hprev).symm
    · push Not at hprev
      rcases hprev with ⟨i, hs, hJij⟩
      have h1 : J i j = 1 := (hJ.superdiag_eq_zero_or_one hs).resolve_left hJij
      have hi_eig := ih i.val (by simp only [j] at hs; omega) i.isLt
      have hiH : (fun a ↦ w (i, a)) ᵥ* H = 0 := by
        by_cases hi0 : (fun a ↦ w (i, a)) = 0
        · simp [hi0]
        · exact jordanBlock_annih_step hJ hannih hs hJij ⟨hi0, hi_eig⟩
      have hslice :=
        hJ.vecMul_prodBlockDiagonal_add_kronecker_slice_of_superdiag (A := A) H w hs h1
      rw [hj_slice, hiH, add_zero] at hslice
      exact hslice.symm

/-- **Converse left-eigenvector decomposition**: over any commutative ring `R`, if `T` is
invertible, `T ⊗ₖ 1` commutes with `prodBlockDiagonal A`, `T * C * T⁻¹ = J` is in upper Jordan
canonical form satisfying the Jordan-block annihilation condition `ξ ᵥ* H = 0` on every maximal
block of order `≥ 2`, then every left eigenpair `(σ, v)` of `networkStateMatrix A C H` admits a
decomposition `v = ∑ i, kroneckerVec (T.row i) (ξ i)` where every `ξ i` solves
`ξ i ᵥ* (A i + J i i • H) = σ • ξ i` and at least one `ξ i ≠ 0`. -/
theorem exists_eq_sum_kroneckerVec_of_isLeftEigenpair_networkStateMatrix {N : ℕ} {n R : Type*}
    [CommRing R] [DecidableEq n] [Fintype n] {A : Fin N → Matrix n n R}
    {C T J : Matrix (Fin N) (Fin N) R} {H : Matrix n n R} (hT : IsUnit T)
    (hcomm : Commute (T ⊗ₖ (1 : Matrix n n R)) (prodBlockDiagonal A)) (hsim : T * C * T⁻¹ = J)
    (hJ : IsUpperJordanForm J)
    (hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : R) (ξ : n → R), IsLeftEigenpair (A i + J i i • H) μ ξ → ξ ᵥ* H = 0)
    {σ : R} {v : Fin N × n → R} (hv : IsLeftEigenpair (networkStateMatrix A C H) σ v) :
    ∃ ξ : Fin N → n → R,
      (v = ∑ i : Fin N, kroneckerVec (T.row i) (ξ i)) ∧
      (∀ i : Fin N, ξ i ᵥ* (A i + J i i • H) = σ • ξ i) ∧
      (∃ i : Fin N, ξ i ≠ 0) := by
  have hunit : IsUnit (T ⊗ₖ (1 : Matrix n n R)) := Matrix.IsUnit.kronecker hT isUnit_one
  have hunit_det : IsUnit (T ⊗ₖ (1 : Matrix n n R)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hconj :
      (T ⊗ₖ (1 : Matrix n n R)) * networkStateMatrix A C H * (T ⊗ₖ (1 : Matrix n n R))⁻¹ =
        prodBlockDiagonal A + J ⊗ₖ H := by
    rw [kronecker_one_mul_networkStateMatrix_mul_inv hT hcomm, hsim, networkStateMatrix_def]
  let w : Fin N × n → R := v ᵥ* (T ⊗ₖ (1 : Matrix n n R))⁻¹
  have hw_eig : IsLeftEigenpair (prodBlockDiagonal A + J ⊗ₖ H) σ w :=
    (isLeftEigenpair_similarity_iff hunit hconj).mp hv
  let ξ : Fin N → n → R := fun i a ↦ w (i, a)
  refine ⟨ξ, ?_, slice_vecMul_eq_smul_of_isLeftEigenpair_tilde hJ hannih hw_eig.vecMul_eq_smul, ?_⟩
  · have hw_sum : w = ∑ i : Fin N, kroneckerVec (Pi.single i (1 : R)) (ξ i) :=
      eq_sum_kroneckerVec_single w
    have hmul : w ᵥ* (T ⊗ₖ (1 : Matrix n n R)) = v := by
      dsimp only [w]
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hunit_det, Matrix.vecMul_one]
    rw [← hmul, hw_sum, Matrix.sum_vecMul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [kroneckerVec_single_vecMul_kronecker, Matrix.vecMul_one]
  · by_contra! hall
    apply hw_eig.ne_zero
    ext ⟨i, a⟩
    exact congrFun (hall i) a

/-- **Complete left-eigenvector characterization**: over any commutative ring `R`, if `T` is
invertible, `T ⊗ₖ 1` commutes with `prodBlockDiagonal A`, `T * C * T⁻¹ = J` is in upper Jordan
canonical form satisfying the Jordan-block annihilation condition `ξ ᵥ* H = 0` on every maximal
block of order `≥ 2`, then `(σ, v)` is a left eigenpair of `networkStateMatrix A C H` if and only
if `v` has the form `∑ i, kroneckerVec (T.row i) (ξ i)` where every `ξ i` solves
`ξ i ᵥ* (A i + J i i • H) = σ • ξ i` and some `ξ i ≠ 0`. -/
theorem isLeftEigenpair_networkStateMatrix_iff {N : ℕ} {n R : Type*}
    [CommRing R] [DecidableEq n] [Fintype n] {A : Fin N → Matrix n n R}
    {C T J : Matrix (Fin N) (Fin N) R} {H : Matrix n n R} (hT : IsUnit T)
    (hcomm : Commute (T ⊗ₖ (1 : Matrix n n R)) (prodBlockDiagonal A)) (hsim : T * C * T⁻¹ = J)
    (hJ : IsUpperJordanForm J)
    (hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : R) (ξ : n → R), IsLeftEigenpair (A i + J i i • H) μ ξ → ξ ᵥ* H = 0)
    {σ : R} {v : Fin N × n → R} :
    IsLeftEigenpair (networkStateMatrix A C H) σ v ↔
      ∃ ξ : Fin N → n → R,
        (v = ∑ i : Fin N, kroneckerVec (T.row i) (ξ i)) ∧
        (∀ i : Fin N, ξ i ᵥ* (A i + J i i • H) = σ • ξ i) ∧
        (∃ i : Fin N, ξ i ≠ 0) := by
  refine ⟨exists_eq_sum_kroneckerVec_of_isLeftEigenpair_networkStateMatrix
    hT hcomm hsim hJ hannih, ?_⟩
  rintro ⟨ξ, rfl, hξ, ⟨i₀, hi₀⟩⟩
  let w : Fin N × n → R := ∑ i : Fin N, kroneckerVec (Pi.single i (1 : R)) (ξ i)
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hi₀
    ext a
    have ha := congrFun h0 (i₀, a)
    exact (sum_kroneckerVec_single_apply ξ i₀ a).symm.trans ha
  have hw_eig : w ᵥ* (prodBlockDiagonal A + J ⊗ₖ H) = σ • w := by
    dsimp only [w]
    rw [Matrix.sum_vecMul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact vecMul_tilde_kroneckerVec_single hJ hannih (hξ i)
  have htr := isLeftEigenpair_conj_of_tilde hT hcomm hsim ⟨hw_ne, hw_eig⟩
  have hvec : w ᵥ* (T ⊗ₖ (1 : Matrix n n R)) = ∑ i : Fin N, kroneckerVec (T.row i) (ξ i) := by
    dsimp only [w]
    rw [Matrix.sum_vecMul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [kroneckerVec_single_vecMul_kronecker, Matrix.vecMul_one]
  rwa [hvec] at htr

end LeftEigenvectorsAndSpectrum

/-! ### 2. Main necessary and sufficient controllability criterion -/

section GeneralCriterion

private lemma eq_zero_of_isControllable_of_vecMul_eq_smul {R n m : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] [Fintype m] {A : Matrix n n R} {B : Matrix n m R}
    (hctrl : IsControllable A B) {lam : R} {v : n → R}
    (hv : v ᵥ* A = lam • v) (hB : v ᵥ* B = 0) : v = 0 := by
  have hpow : ∀ k : ℕ, v ᵥ* (A ^ k) = (lam ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hv, smul_smul, ← pow_succ]
  have hreach : ∀ y ∈ reachableSubmodule A B, dotProduct v y = 0 := by
    intro y hy
    obtain ⟨N, u, hu⟩ := mem_reachableSubmodule_iff_exists_control.mp hy
    rw [controlTrajectory_eq_pow_add_sum, mulVec_zero, zero_add] at hu
    rw [← hu, dotProduct_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, hpow, smul_dotProduct, dotProduct_mulVec, hB,
      zero_dotProduct, smul_zero]
  ext a
  have htop := Submodule.eq_top_iff'.mp (isControllable_iff.mp hctrl) (Pi.single a (1 : R))
  simpa using hreach (Pi.single a (1 : R)) htop

private lemma basisFree_of_basisCond {N : ℕ} {n m ι K : Type*} [Field K]
    [DecidableEq n] [Fintype n] [Fintype m]
    {M : Fin N → Matrix n n K} {r : Fin N → ι → K} {B : Matrix n m K}
    (h1 : ∀ i : Fin N, r i ≠ 0)
    (h2 : ∀ i : Fin N, IsControllable (M i) B)
    (h3 : ∀ (σ : K) (s : Finset (Fin N)), 1 < s.card →
      (∀ i ∈ s, σ ∈ spectrum K (M i)) →
      ∀ (b : ∀ i : s,
        Module.Basis
          (Fin (Module.finrank K (Module.End.eigenspace (M i.1)ᵀ.toLin' σ)))
          K (Module.End.eigenspace (M i.1)ᵀ.toLin' σ)),
      LinearIndependent K fun p : Σ i : s,
          Fin (Module.finrank K (Module.End.eigenspace (M i.1)ᵀ.toLin' σ)) ↦
        kroneckerVec (r p.1.1) ((b p.1 p.2 : n → K) ᵥ* B)) :
    ∀ (σ : K) (ξ : Fin N → n → K),
      (∀ i : Fin N, ξ i ᵥ* M i = σ • ξ i) →
      (∑ i : Fin N, kroneckerVec (r i) (ξ i ᵥ* B)) = 0 →
      ∀ i : Fin N, ξ i = 0 := by
  classical
  intro σ ξ hξ hsum
  let s : Finset (Fin N) := Finset.univ.filter fun i ↦ ξ i ≠ 0
  have hmem_spec : ∀ i ∈ s, σ ∈ spectrum K (M i) := by
    intro i hi
    rw [mem_spectrum_iff_exists_isLeftEigenpair]
    exact ⟨ξ i, (Finset.mem_filter.mp hi).2, hξ i⟩
  by_cases hcard0 : s.card = 0
  · rw [Finset.card_eq_zero] at hcard0
    intro i
    by_contra hi0
    have himem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩
    rw [hcard0] at himem
    exact Finset.notMem_empty i himem
  · by_cases hcard1 : s.card = 1
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
      have hi₀_mem : i₀ ∈ s := by rw [hi₀]; exact Finset.mem_singleton_self i₀
      have hi₀_ne : ξ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
      have hsingle : kroneckerVec (r i₀) (ξ i₀ ᵥ* B) = 0 := by
        rw [← hsum, Finset.sum_eq_single i₀]
        · intro j _ hji
          have hj_not : j ∉ s := by rw [hi₀]; exact Finset.mem_singleton.not.mpr hji
          have hj0 : ξ j = 0 := by simpa [s] using hj_not
          simp [hj0]
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
      rw [kroneckerVec_eq_zero_iff] at hsingle
      have hB : ξ i₀ ᵥ* B = 0 := hsingle.resolve_left (h1 i₀)
      exact False.elim (hi₀_ne (eq_zero_of_isControllable_of_vecMul_eq_smul (h2 i₀) (hξ i₀) hB))
    · have hcard : 1 < s.card := by omega
      let E (i : Fin N) : Submodule K (n → K) := Module.End.eigenspace (M i)ᵀ.toLin' σ
      let b : ∀ i : s, Module.Basis (Fin (Module.finrank K (E i.1))) K (E i.1) :=
        fun i ↦ Module.finBasis K (E i.1)
      have hξ_mem : ∀ i : Fin N, ξ i ∈ E i := fun i ↦
        Module.End.mem_eigenspace_iff.mpr
          (by rw [Matrix.toLin'_apply, Matrix.mulVec_transpose]; exact hξ i)
      let c : (Σ i : s, Fin (Module.finrank K (E i.1))) → K :=
        fun p ↦ (b p.1).repr ⟨ξ p.1.1, hξ_mem p.1.1⟩ p.2
      have hrepr_coe : ∀ i : s,
          ∑ k : Fin (Module.finrank K (E i.1)), c ⟨i, k⟩ • ((b i k : E i.1) : n → K) = ξ i.1 := by
        intro i
        have hsum_e := congrArg Subtype.val ((b i).sum_repr ⟨ξ i.1, hξ_mem i.1⟩)
        simpa only [Submodule.coe_sum, SetLike.val_smul, c] using hsum_e
      have hcomb :
          ∑ p : (Σ i : s, Fin (Module.finrank K (E i.1))),
            c p • kroneckerVec (r p.1.1) ((b p.1 p.2 : n → K) ᵥ* B) = 0 := by
        calc ∑ p : (Σ i : s, Fin (Module.finrank K (E i.1))),
              c p • kroneckerVec (r p.1.1) ((b p.1 p.2 : n → K) ᵥ* B)
            = ∑ i : s, ∑ k : Fin (Module.finrank K (E i.1)),
                kroneckerVec (r i.1) ((c ⟨i, k⟩ • ((b i k : E i.1) : n → K)) ᵥ* B) := by
              rw [Fintype.sum_sigma]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Matrix.smul_vecMul, kroneckerVec_smul_right]
          _ = ∑ i : s, kroneckerVec (r i.1) (ξ i.1 ᵥ* B) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [sum_kroneckerVec_right, ← Matrix.sum_vecMul, hrepr_coe i]
          _ = ∑ i ∈ s, kroneckerVec (r i) (ξ i ᵥ* B) := by
              exact Finset.sum_coe_sort s fun i ↦ kroneckerVec (r i) (ξ i ᵥ* B)
          _ = ∑ i : Fin N, kroneckerVec (r i) (ξ i ᵥ* B) := by
              refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_
              have hi0 : ξ i = 0 := by simpa [s] using hi
              simp [hi0]
          _ = 0 := hsum
      have hc0 := Fintype.linearIndependent_iff.mp (h3 σ s hcard hmem_spec b) c hcomb
      intro i
      by_cases hi : i ∈ s
      · have hi0 : ξ i = ∑ k, c ⟨⟨i, hi⟩, k⟩ • ((b ⟨i, hi⟩ k : E i) : n → K) :=
          (hrepr_coe ⟨i, hi⟩).symm
        simp [hi0, hc0]
      · simpa [s] using hi

/-- **Basis-free to basis-dependent common-eigenvalue criterion**: if every family of simultaneous
left eigenvectors `(ξ i)` of `M i` satisfying `∑ i, kroneckerVec (r i) (ξ i ᵥ* B) = 0` vanishes
identically, then for any shared eigenvalue `σ` over `1 < s.card` indices and any choice of
left-eigenspace bases `b`, the resulting Kronecker vectors `kroneckerVec (r i) (ξ ᵥ* B)` are
linearly independent over `K`. -/
theorem basisCond_of_basisFree {N : ℕ} {n m ι K : Type*} [Field K]
    [DecidableEq n] [Fintype n]
    {M : Fin N → Matrix n n K} {r : Fin N → ι → K} {B : Matrix n m K}
    (h3free : ∀ (σ : K) (ξ : Fin N → n → K),
      (∀ i : Fin N, ξ i ᵥ* M i = σ • ξ i) →
      (∑ i : Fin N, kroneckerVec (r i) (ξ i ᵥ* B)) = 0 →
      ∀ i : Fin N, ξ i = 0) :
    ∀ (σ : K) (s : Finset (Fin N)), 1 < s.card →
      (∀ i ∈ s, σ ∈ spectrum K (M i)) →
      ∀ (b : ∀ i : s,
        Module.Basis
          (Fin (Module.finrank K (Module.End.eigenspace (M i.1)ᵀ.toLin' σ)))
          K (Module.End.eigenspace (M i.1)ᵀ.toLin' σ)),
      LinearIndependent K fun p : Σ i : s,
          Fin (Module.finrank K (Module.End.eigenspace (M i.1)ᵀ.toLin' σ)) ↦
        kroneckerVec (r p.1.1) ((b p.1 p.2 : n → K) ᵥ* B) := by
  classical
  intro σ s _ _ b
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let E (i : Fin N) : Submodule K (n → K) := Module.End.eigenspace (M i)ᵀ.toLin' σ
  let ξ : Fin N → n → K := fun i ↦
    if hi : i ∈ s then
      ∑ k : Fin (Module.finrank K (E i)), g ⟨⟨i, hi⟩, k⟩ • ((b ⟨i, hi⟩ k : E i) : n → K)
    else 0
  have hξ_eig : ∀ i : Fin N, ξ i ᵥ* M i = σ • ξ i := by
    intro i
    by_cases hi : i ∈ s
    · have hmem : ξ i ∈ E i := by
        simp only [ξ, hi, ↓reduceDIte]
        refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (b ⟨i, hi⟩ k).2
      have hev := Module.End.mem_eigenspace_iff.mp hmem
      rwa [Matrix.toLin'_apply, Matrix.mulVec_transpose] at hev
    · simp [ξ, hi]
  have hξ_coe : ∀ i : s, ξ i.1 = ∑ k, g ⟨i, k⟩ • ((b i k : E i.1) : n → K) := by
    rintro ⟨i, hi⟩
    dsimp only [ξ]
    split_ifs
    rfl
  have hsum : ∑ i : Fin N, kroneckerVec (r i) (ξ i ᵥ* B) = 0 := by
    calc ∑ i : Fin N, kroneckerVec (r i) (ξ i ᵥ* B)
        = ∑ i ∈ s, kroneckerVec (r i) (ξ i ᵥ* B) := by
            refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_).symm
            simp [ξ, hi]
      _ = ∑ i : s, kroneckerVec (r i.1) (ξ i.1 ᵥ* B) := by
            exact (Finset.sum_coe_sort s fun i ↦ kroneckerVec (r i) (ξ i ᵥ* B)).symm
      _ = ∑ i : s, ∑ k : Fin (Module.finrank K (E i.1)),
            g ⟨i, k⟩ • kroneckerVec (r i.1) ((b i k : n → K) ᵥ* B) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hξ_coe i, Matrix.sum_vecMul, ← sum_kroneckerVec_right Finset.univ]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.smul_vecMul, kroneckerVec_smul_right]
      _ = ∑ p : (Σ i : s, Fin (Module.finrank K (E i.1))),
            g p • kroneckerVec (r p.1.1) ((b p.1 p.2 : n → K) ᵥ* B) := by
            exact (Fintype.sum_sigma fun p : Σ i : s, Fin (Module.finrank K (E i.1)) ↦
              g p • kroneckerVec (r p.1.1) ((b p.1 p.2 : n → K) ᵥ* B)).symm
      _ = 0 := hg
  have hξ0 := h3free σ ξ hξ_eig hsum
  rintro ⟨i, k⟩
  have hi0 : (∑ k', g ⟨i, k'⟩ • (b i k')) = 0 := by
    apply Subtype.ext
    have hξi0 : (∑ k', g ⟨i, k'⟩ • ((b i k' : E i.1) : n → K)) = 0 := by
      rw [← hξ_coe i, hξ0 i.1]
    simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hξi0
  exact Fintype.linearIndependent_iff.mp (b i).linearIndependent _ hi0 k

/-- **Basis-free main heterogeneous controllability criterion**: over an algebraically closed field
`K` with nonempty node state space `n`, under the JCF commutation and Jordan-block annihilation
hypotheses, `(networkStateMatrix A C H, networkInputMatrix D B)` is controllable if and only if
`(1)` `T.row i ᵥ* D ≠ 0` for all `i`, `(2)` `(A i + J i i • H, B)` is controllable for all `i`,
and `(3')` every simultaneous left-eigenvector family `ξ` satisfying
`∑ i, kroneckerVec (T.row i ᵥ* D) (ξ i ᵥ* B) = 0` vanishes identically. -/
theorem isControllable_networkStateMatrix_iff_basisFree_of_isAlgClosed {N : ℕ} {n m K : Type*}
    [Field K] [IsAlgClosed K] [DecidableEq n] [Fintype n] [Nonempty n] [Fintype m]
    {A : Fin N → Matrix n n K} {C T J D : Matrix (Fin N) (Fin N) K}
    {H : Matrix n n K} {B : Matrix n m K}
    (hT : IsUnit T) (hcomm : Commute (T ⊗ₖ (1 : Matrix n n K)) (prodBlockDiagonal A))
    (hsim : T * C * T⁻¹ = J) (hJ : IsUpperJordanForm J)
    (hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : K) (ξ : n → K), IsLeftEigenpair (A i + J i i • H) μ ξ → ξ ᵥ* H = 0) :
    IsControllable (networkStateMatrix A C H) (networkInputMatrix D B) ↔
      (∀ i : Fin N, T.row i ᵥ* D ≠ 0) ∧
      (∀ i : Fin N, IsControllable (A i + J i i • H) B) ∧
      (∀ (σ : K) (ξ : Fin N → n → K),
        (∀ i : Fin N, ξ i ᵥ* (A i + J i i • H) = σ • ξ i) →
        (∑ i : Fin N, kroneckerVec (T.row i ᵥ* D) (ξ i ᵥ* B)) = 0 →
        ∀ i : Fin N, ξ i = 0) := by
  constructor
  · intro hctrl
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun σ ξ hξ hsum ↦ ?_⟩
    · have hdom : Nontrivial (n → K) := Function.nontrivial
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (A i + J i i • H)ᵀ.toLin'
      obtain ⟨ξ, hξ⟩ := hμ.exists_hasEigenvector
      have hξ_eig : IsLeftEigenpair (A i + J i i • H) μ ξ :=
        isLeftEigenpair_iff_hasEigenvector_transpose.mpr hξ
      have hF_eig :=
        isLeftEigenpair_kroneckerVec_row_networkStateMatrix hT hcomm hsim hJ hannih hξ_eig
      have hG := isControllable_iff_forall_isLeftEigenpair.mp hctrl μ _ hF_eig
      rw [networkInputMatrix_def, kroneckerVec_vecMul_kronecker] at hG
      intro hrow0
      apply hG
      rw [hrow0, kroneckerVec_zero_left]
    · rw [isControllable_iff_forall_isLeftEigenpair]
      intro μ ξ hξ_eig
      have hF_eig :=
        isLeftEigenpair_kroneckerVec_row_networkStateMatrix hT hcomm hsim hJ hannih hξ_eig
      have hG := isControllable_iff_forall_isLeftEigenpair.mp hctrl μ _ hF_eig
      rw [networkInputMatrix_def, kroneckerVec_vecMul_kronecker] at hG
      intro hB0
      apply hG
      rw [hB0, kroneckerVec_zero_right]
    · by_contra! hne
      rcases hne with ⟨i₀, hi₀⟩
      let v : Fin N × n → K := ∑ i : Fin N, kroneckerVec (T.row i) (ξ i)
      have hv_eig : IsLeftEigenpair (networkStateMatrix A C H) σ v :=
        (isLeftEigenpair_networkStateMatrix_iff hT hcomm hsim hJ hannih).mpr
          ⟨ξ, rfl, hξ, i₀, hi₀⟩
      have hvG : v ᵥ* networkInputMatrix D B = 0 := by
        dsimp only [v]
        rw [Matrix.sum_vecMul, networkInputMatrix_def]
        calc ∑ i : Fin N, kroneckerVec (T.row i) (ξ i) ᵥ* (D ⊗ₖ B)
            = ∑ i : Fin N, kroneckerVec (T.row i ᵥ* D) (ξ i ᵥ* B) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                exact kroneckerVec_vecMul_kronecker _ _ D B
          _ = 0 := hsum
      exact isControllable_iff_forall_isLeftEigenpair.mp hctrl σ v hv_eig hvG
  · rintro ⟨_, _, h3free⟩
    rw [isControllable_iff_forall_isLeftEigenpair]
    intro σ v hv hvG
    obtain ⟨ξ, rfl, hξ, ⟨i₀, hi₀⟩⟩ :=
      exists_eq_sum_kroneckerVec_of_isLeftEigenpair_networkStateMatrix hT hcomm hsim hJ hannih hv
    have hsum : ∑ i : Fin N, kroneckerVec (T.row i ᵥ* D) (ξ i ᵥ* B) = 0 := by
      rw [← hvG, Matrix.sum_vecMul, networkInputMatrix_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (kroneckerVec_vecMul_kronecker (T.row i) (ξ i) D B).symm
    exact hi₀ (h3free σ ξ hξ hsum i₀)

/-- **Main heterogeneous controllability criterion**: over an algebraically closed field `K` with
nonempty node state space `n`, under the JCF commutation and Jordan-block annihilation hypotheses,
`(networkStateMatrix A C H, networkInputMatrix D B)` is controllable if and only if:
1. `T.row i ᵥ* D ≠ 0` for every node `i`;
2. `(A i + J i i • H, B)` is controllable for every node `i`;
3. Whenever `1 < s.card` nodes `s` share an eigenvalue `σ` of `A i + J i i • H`, the vectors
   `kroneckerVec (T.row i ᵥ* D) (ξ ᵥ* B)` over left-eigenspace bases `ξ` of
   `A i + J i i • H` at `σ` are linearly independent over `K`. -/
theorem isControllable_networkStateMatrix_iff_of_isAlgClosed {N : ℕ} {n m K : Type*}
    [Field K] [IsAlgClosed K] [DecidableEq n] [Fintype n] [Nonempty n] [Fintype m]
    {A : Fin N → Matrix n n K} {C T J D : Matrix (Fin N) (Fin N) K}
    {H : Matrix n n K} {B : Matrix n m K}
    (hT : IsUnit T) (hcomm : Commute (T ⊗ₖ (1 : Matrix n n K)) (prodBlockDiagonal A))
    (hsim : T * C * T⁻¹ = J) (hJ : IsUpperJordanForm J)
    (hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : K) (ξ : n → K), IsLeftEigenpair (A i + J i i • H) μ ξ → ξ ᵥ* H = 0) :
    IsControllable (networkStateMatrix A C H) (networkInputMatrix D B) ↔
      (∀ i : Fin N, T.row i ᵥ* D ≠ 0) ∧
      (∀ i : Fin N, IsControllable (A i + J i i • H) B) ∧
      (∀ (σ : K) (s : Finset (Fin N)), 1 < s.card →
        (∀ i ∈ s, σ ∈ spectrum K (A i + J i i • H)) →
        ∀ (b : ∀ i : s,
          Module.Basis
            (Fin (Module.finrank K
              (Module.End.eigenspace (A i.1 + J i.1 i.1 • H)ᵀ.toLin' σ)))
            K (Module.End.eigenspace (A i.1 + J i.1 i.1 • H)ᵀ.toLin' σ)),
        LinearIndependent K fun p : Σ i : s,
            Fin (Module.finrank K
              (Module.End.eigenspace (A i.1 + J i.1 i.1 • H)ᵀ.toLin' σ)) ↦
          kroneckerVec (T.row p.1.1 ᵥ* D) ((b p.1 p.2 : n → K) ᵥ* B)) := by
  rw [isControllable_networkStateMatrix_iff_basisFree_of_isAlgClosed hT hcomm hsim hJ hannih]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun σ s hcard hspec b ↦
      basisCond_of_basisFree (M := fun i ↦ A i + J i i • H) (r := fun i ↦ T.row i ᵥ* D) (B := B)
        h3 σ s hcard hspec b⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2,
      basisFree_of_basisCond (M := fun i ↦ A i + J i i • H) (r := fun i ↦ T.row i ᵥ* D) (B := B)
        h1 h2 h3⟩⟩

private lemma isUnit_map_of_isUnit {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [DecidableEq (Fin N)] (f : R →+* S) {T : Matrix (Fin N) (Fin N) R} (hT : IsUnit T) :
    IsUnit (T.map f) :=
  RingHom.isUnit_map f.mapMatrix hT

private lemma map_similarity_of_isUnit {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [DecidableEq (Fin N)] (f : R →+* S) {T C J : Matrix (Fin N) (Fin N) R}
    (hT : IsUnit T) (hsim : T * C * T⁻¹ = J) :
    (T.map f) * (C.map f) * (T.map f)⁻¹ = J.map f := by
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hinv_right : f.mapMatrix T * f.mapMatrix T⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hTdet, map_one]
  have hinv : (T.map f)⁻¹ = T⁻¹.map f := Matrix.inv_eq_right_inv hinv_right
  change f.mapMatrix T * f.mapMatrix C * (T.map f)⁻¹ = f.mapMatrix J
  rw [hinv]
  change f.mapMatrix T * f.mapMatrix C * f.mapMatrix T⁻¹ = f.mapMatrix J
  rw [← map_mul, ← map_mul, hsim]

private lemma commute_kronecker_one_prodBlockDiagonal_map {N : ℕ} {n R S : Type*}
    [CommRing R] [CommRing S] [DecidableEq n] [Fintype n] (f : R →+* S)
    {T : Matrix (Fin N) (Fin N) R} {A : Fin N → Matrix n n R}
    (hcomm : Commute (T ⊗ₖ (1 : Matrix n n R)) (prodBlockDiagonal A)) :
    Commute ((T.map f) ⊗ₖ (1 : Matrix n n S)) (prodBlockDiagonal (fun i ↦ (A i).map f)) := by
  have h1 : ((T ⊗ₖ (1 : Matrix n n R)).map f) = (T.map f) ⊗ₖ (1 : Matrix n n S) := by
    rw [kronecker_map f]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have h2 : (prodBlockDiagonal A).map f = prodBlockDiagonal (fun i ↦ (A i).map f) :=
    prodBlockDiagonal_map A f (map_zero f)
  rw [← h1, ← h2]
  exact hcomm.map f.mapMatrix

private lemma row_vecMul_map_ne_zero_iff {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (T D : Matrix (Fin N) (Fin N) R) (i : Fin N) :
    (T.map f).row i ᵥ* (D.map f) ≠ 0 ↔ T.row i ᵥ* D ≠ 0 := by
  have heq : (T.map f).row i ᵥ* (D.map f) = f ∘ (T.row i ᵥ* D) := by
    ext j
    simp [Matrix.vecMul, dotProduct, Matrix.row_apply, map_sum, map_mul]
  rw [heq]
  constructor <;> intro hne h0
  · apply hne; ext j; simp [congrFun h0 j, map_zero]
  · apply hne; ext j; exact hf (by simpa [map_zero] using congrFun h0 j)

/-- **Main heterogeneous controllability criterion for real systems**: over `ℝ` with nonempty node
state space `n`, under the commutation hypothesis on `(T, A)` and complex Jordan-block annihilation
condition on `J`, `(networkStateMatrix A C H, networkInputMatrix D B)` is controllable if and only
if `(1)` `T.row i ᵥ* D ≠ 0`, `(2)` `(A i + J i i • H, B)` is controllable, and `(3)` the
complexified common-eigenvalue Kronecker independence condition holds over `ℂ`. -/
theorem isControllable_networkStateMatrix_iff_real {N : ℕ} {n m : Type*}
    [DecidableEq n] [Fintype n] [Nonempty n] [Fintype m]
    {A : Fin N → Matrix n n ℝ} {C T J D : Matrix (Fin N) (Fin N) ℝ}
    {H : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hT : IsUnit T) (hcomm : Commute (T ⊗ₖ (1 : Matrix n n ℝ)) (prodBlockDiagonal A))
    (hsim : T * C * T⁻¹ = J) (hJ : IsUpperJordanForm J)
    (hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : ℂ) (ξ : n → ℂ),
          IsLeftEigenpair (((A i + J i i • H).map (algebraMap ℝ ℂ))) μ ξ →
            ξ ᵥ* (H.map (algebraMap ℝ ℂ)) = 0) :
    IsControllable (networkStateMatrix A C H) (networkInputMatrix D B) ↔
      (∀ i : Fin N, T.row i ᵥ* D ≠ 0) ∧
      (∀ i : Fin N, IsControllable (A i + J i i • H) B) ∧
      (∀ (σ : ℂ) (s : Finset (Fin N)), 1 < s.card →
        (∀ i ∈ s, σ ∈ spectrum ℂ ((A i + J i i • H).map (algebraMap ℝ ℂ))) →
        ∀ (b : ∀ i : s,
          Module.Basis
            (Fin (Module.finrank ℂ
              (Module.End.eigenspace ((A i.1 + J i.1 i.1 • H).map (algebraMap ℝ ℂ))ᵀ.toLin' σ)))
            ℂ (Module.End.eigenspace ((A i.1 + J i.1 i.1 • H).map (algebraMap ℝ ℂ))ᵀ.toLin' σ)),
        LinearIndependent ℂ fun p : Σ i : s,
            Fin (Module.finrank ℂ
              (Module.End.eigenspace
                ((A i.1 + J i.1 i.1 • H).map (algebraMap ℝ ℂ))ᵀ.toLin' σ)) ↦
          kroneckerVec (((T.map (algebraMap ℝ ℂ)).row p.1.1) ᵥ* (D.map (algebraMap ℝ ℂ)))
            ((b p.1 p.2 : n → ℂ) ᵥ* (B.map (algebraMap ℝ ℂ)))) := by
  have hAJ : ∀ i : Fin N,
      (A i + J i i • H).map (algebraMap ℝ ℂ) =
        (A i).map (algebraMap ℝ ℂ) + (J.map (algebraMap ℝ ℂ) i i) • H.map (algebraMap ℝ ℂ) := by
    intro i; ext a b; simp
  have hannihC : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l →
      IsMaximalJordanBlockAt (J.map (algebraMap ℝ ℂ)) i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : ℂ) (ξ : n → ℂ),
          IsLeftEigenpair ((A i).map (algebraMap ℝ ℂ) +
            (J.map (algebraMap ℝ ℂ) i i) • H.map (algebraMap ℝ ℂ)) μ ξ →
            ξ ᵥ* (H.map (algebraMap ℝ ℂ)) = 0 := by
    intro i₀ l hl hmax i hi1 hi2 μ ξ hξ
    have hmaxR : IsMaximalJordanBlockAt J i₀ l := by
      refine ⟨⟨hmax.1.1, hmax.1.2.1, fun p q hp hq hpq ↦ Complex.ofReal_injective ?_⟩,
        fun p hp ↦ Complex.ofReal_injective ?_, fun q r hq hr ↦ Complex.ofReal_injective ?_⟩
      · simpa using hmax.1.2.2 p q hp hq hpq
      · simpa using hmax.2.1 p hp
      · simpa using hmax.2.2 q r hq hr
    rw [← hAJ i] at hξ
    exact hannih i₀ l hl hmaxR i hi1 hi2 μ ξ hξ
  rw [← isControllable_map_iff (algebraMap ℝ ℂ)
      (networkStateMatrix A C H) (networkInputMatrix D B),
    networkStateMatrix_map (algebraMap ℝ ℂ) (map_zero _) (map_add _) (map_mul _),
    networkInputMatrix_map (algebraMap ℝ ℂ),
    isControllable_networkStateMatrix_iff_basisFree_of_isAlgClosed
      (isUnit_map_of_isUnit (algebraMap ℝ ℂ) hT)
      (commute_kronecker_one_prodBlockDiagonal_map (algebraMap ℝ ℂ) hcomm)
      (map_similarity_of_isUnit (algebraMap ℝ ℂ) hT hsim)
      (hJ.map (algebraMap ℝ ℂ) (map_zero _) (map_one _)) hannihC]
  constructor
  · rintro ⟨h1C, h2C, h3C⟩
    have h1 : ∀ i : Fin N, T.row i ᵥ* D ≠ 0 := fun i ↦
      (row_vecMul_map_ne_zero_iff (algebraMap ℝ ℂ) Complex.ofReal_injective T D i).mp (h1C i)
    have h2 : ∀ i : Fin N, IsControllable (A i + J i i • H) B := fun i ↦
      (isControllable_map_iff (algebraMap ℝ ℂ) (A i + J i i • H) B).mp
        (by rw [hAJ i]; exact h2C i)
    refine ⟨h1, h2, fun σ s hcard hspec b ↦
      basisCond_of_basisFree
        (M := fun i ↦ (A i + J i i • H).map (algebraMap ℝ ℂ))
        (r := fun i ↦ (T.map (algebraMap ℝ ℂ)).row i ᵥ* (D.map (algebraMap ℝ ℂ)))
        (B := B.map (algebraMap ℝ ℂ))
        (fun σ' ξ hξ hsum ↦ h3C σ' ξ (fun i ↦ by rw [← hAJ i]; exact hξ i) hsum)
        σ s hcard hspec b⟩
  · rintro ⟨h1, h2, h3⟩
    have h1C : ∀ i : Fin N, (T.map (algebraMap ℝ ℂ)).row i ᵥ* (D.map (algebraMap ℝ ℂ)) ≠ 0 :=
      fun i ↦ (row_vecMul_map_ne_zero_iff (algebraMap ℝ ℂ) Complex.ofReal_injective T D i).mpr
        (h1 i)
    have h2C : ∀ i : Fin N, IsControllable ((A i + J i i • H).map (algebraMap ℝ ℂ))
        (B.map (algebraMap ℝ ℂ)) :=
      fun i ↦ (isControllable_map_iff (algebraMap ℝ ℂ) (A i + J i i • H) B).mpr (h2 i)
    have h3free := basisFree_of_basisCond
      (M := fun i ↦ (A i + J i i • H).map (algebraMap ℝ ℂ))
      (r := fun i ↦ (T.map (algebraMap ℝ ℂ)).row i ᵥ* (D.map (algebraMap ℝ ℂ)))
      (B := B.map (algebraMap ℝ ℂ)) h1C h2C h3
    refine ⟨h1C, fun i ↦ by rw [← hAJ i]; exact h2C i, fun σ ξ hξ hsum ↦
      h3free σ ξ (fun i ↦ by rw [hAJ i]; exact hξ i) hsum⟩

/-- **Diagonal-JCF real specialization**: over `ℝ` with nonempty node state space `n`, invertible
`T`, `T ⊗ₖ 1` commuting with `prodBlockDiagonal A`, and `T * C * T⁻¹ = J` diagonal, the
Jordan-block annihilation condition holds automatically and vanishes from the hypotheses of the
controllability criterion. -/
theorem isControllable_networkStateMatrix_iff_of_isDiag_real {N : ℕ} {n m : Type*}
    [DecidableEq n] [Fintype n] [Nonempty n] [Fintype m]
    {A : Fin N → Matrix n n ℝ} {C T J D : Matrix (Fin N) (Fin N) ℝ}
    {H : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hT : IsUnit T) (hcomm : Commute (T ⊗ₖ (1 : Matrix n n ℝ)) (prodBlockDiagonal A))
    (hsim : T * C * T⁻¹ = J) (hJ : J.IsDiag) :
    IsControllable (networkStateMatrix A C H) (networkInputMatrix D B) ↔
      (∀ i : Fin N, T.row i ᵥ* D ≠ 0) ∧
      (∀ i : Fin N, IsControllable (A i + J i i • H) B) ∧
      (∀ (σ : ℂ) (s : Finset (Fin N)), 1 < s.card →
        (∀ i ∈ s, σ ∈ spectrum ℂ ((A i + J i i • H).map (algebraMap ℝ ℂ))) →
        ∀ (b : ∀ i : s,
          Module.Basis
            (Fin (Module.finrank ℂ
              (Module.End.eigenspace ((A i.1 + J i.1 i.1 • H).map (algebraMap ℝ ℂ))ᵀ.toLin' σ)))
            ℂ (Module.End.eigenspace ((A i.1 + J i.1 i.1 • H).map (algebraMap ℝ ℂ))ᵀ.toLin' σ)),
        LinearIndependent ℂ fun p : Σ i : s,
            Fin (Module.finrank ℂ
              (Module.End.eigenspace
                ((A i.1 + J i.1 i.1 • H).map (algebraMap ℝ ℂ))ᵀ.toLin' σ)) ↦
          kroneckerVec (((T.map (algebraMap ℝ ℂ)).row p.1.1) ᵥ* (D.map (algebraMap ℝ ℂ)))
            ((b p.1 p.2 : n → ℂ) ᵥ* (B.map (algebraMap ℝ ℂ)))) := by
  have hJdiagC : (J.map (algebraMap ℝ ℂ)).IsDiag := fun i j hij ↦ by simp [hJ hij]
  have hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : ℂ) (ξ : n → ℂ),
          IsLeftEigenpair (((A i + J i i • H).map (algebraMap ℝ ℂ))) μ ξ →
            ξ ᵥ* (H.map (algebraMap ℝ ℂ)) = 0 := by
    intro i₀ l hl hmax
    have hmaxC : IsMaximalJordanBlockAt (J.map (algebraMap ℝ ℂ)) i₀ l := by
      refine ⟨⟨hmax.1.1, hmax.1.2.1, fun p q hp hq hpq ↦ ?_⟩, fun p hp ↦ ?_, fun q r hq hr ↦ ?_⟩
      · simp [hmax.1.2.2 p q hp hq hpq]
      · simp [hmax.2.1 p hp]
      · simp [hmax.2.2 q r hq hr]
    exact False.elim
      ((isUpperJordanForm_of_isDiag hJdiagC).not_isDiag_iff_exists_isMaximalJordanBlockAt.mpr
        ⟨i₀, l, hl, hmaxC⟩ hJdiagC)
  exact isControllable_networkStateMatrix_iff_real hT hcomm hsim
    (isUpperJordanForm_of_isDiag hJ) hannih

end GeneralCriterion

/-! ### 3. Uncontrollability corollary -/

section UncontrollabilityCorollary

/-- **Uncontrollability from a decoupled transformed input row (algebraically closed fields)**: over
an algebraically closed field `K` with nonempty node state space `n`, if `T` is invertible,
`T ⊗ₖ 1` commutes with `prodBlockDiagonal A`, `T * C * T⁻¹ = J` is in upper Jordan canonical form
satisfying the Jordan-block annihilation condition `ξ ᵥ* H = 0` on every maximal block of order
`≥ 2`, and `T.row i ᵥ* D = 0` for some node `i`, then `(networkStateMatrix A C H,
networkInputMatrix D B)` is not controllable. -/
theorem not_isControllable_networkStateMatrix_of_row_vecMul_eq_zero_of_isAlgClosed
    {N : ℕ} {n m K : Type*} [Field K] [IsAlgClosed K] [DecidableEq n] [Fintype n]
    [Nonempty n] [Fintype m]
    {A : Fin N → Matrix n n K} {C T J D : Matrix (Fin N) (Fin N) K}
    {H : Matrix n n K} {B : Matrix n m K}
    (hT : IsUnit T) (hcomm : Commute (T ⊗ₖ (1 : Matrix n n K)) (prodBlockDiagonal A))
    (hsim : T * C * T⁻¹ = J) (hJ : IsUpperJordanForm J)
    (hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : K) (ξ : n → K), IsLeftEigenpair (A i + J i i • H) μ ξ → ξ ᵥ* H = 0)
    {i : Fin N} (hzero : T.row i ᵥ* D = 0) :
    ¬ IsControllable (networkStateMatrix A C H) (networkInputMatrix D B) := by
  intro hctrl
  have h1 := ((isControllable_networkStateMatrix_iff_of_isAlgClosed hT hcomm hsim hJ hannih).mp
    hctrl).1 i
  exact h1 hzero

/-- **Real uncontrollability from a decoupled transformed input row**: over `ℝ` with nonempty node
state space `n`, if `T` is invertible, `T ⊗ₖ 1` commutes with `prodBlockDiagonal A`,
`T * C * T⁻¹ = J` is in upper Jordan canonical form satisfying the complexified Jordan-block
annihilation condition `ξ ᵥ* (H.map (algebraMap ℝ ℂ)) = 0` on every maximal block of order `≥ 2`,
and `T.row i ᵥ* D = 0` for some `i`, then `(networkStateMatrix A C H, networkInputMatrix D B)` is
not controllable. -/
theorem not_isControllable_networkStateMatrix_of_row_vecMul_eq_zero_real
    {N : ℕ} {n m : Type*} [DecidableEq n] [Fintype n] [Nonempty n] [Fintype m]
    {A : Fin N → Matrix n n ℝ} {C T J D : Matrix (Fin N) (Fin N) ℝ}
    {H : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hT : IsUnit T) (hcomm : Commute (T ⊗ₖ (1 : Matrix n n ℝ)) (prodBlockDiagonal A))
    (hsim : T * C * T⁻¹ = J) (hJ : IsUpperJordanForm J)
    (hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : ℂ) (ξ : n → ℂ),
          IsLeftEigenpair (((A i + J i i • H).map (algebraMap ℝ ℂ))) μ ξ →
            ξ ᵥ* (H.map (algebraMap ℝ ℂ)) = 0)
    {i : Fin N} (hzero : T.row i ᵥ* D = 0) :
    ¬ IsControllable (networkStateMatrix A C H) (networkInputMatrix D B) := by
  intro hctrl
  have h1 := ((isControllable_networkStateMatrix_iff_real hT hcomm hsim hJ hannih).mp hctrl).1 i
  exact h1 hzero

/-- **Diagonal-JCF real uncontrollability corollary**: over `ℝ` with nonempty node state space `n`,
if `T` is invertible, `T ⊗ₖ 1` commutes with `prodBlockDiagonal A`, `T * C * T⁻¹ = J` is diagonal,
and `T.row i ᵥ* D = 0` for some `i`, then `(networkStateMatrix A C H, networkInputMatrix D B)` is
not controllable. -/
theorem not_isControllable_networkStateMatrix_of_row_vecMul_eq_zero_of_isDiag_real
    {N : ℕ} {n m : Type*} [DecidableEq n] [Fintype n] [Nonempty n] [Fintype m]
    {A : Fin N → Matrix n n ℝ} {C T J D : Matrix (Fin N) (Fin N) ℝ}
    {H : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hT : IsUnit T) (hcomm : Commute (T ⊗ₖ (1 : Matrix n n ℝ)) (prodBlockDiagonal A))
    (hsim : T * C * T⁻¹ = J) (hJ : J.IsDiag) {i : Fin N} (hzero : T.row i ᵥ* D = 0) :
    ¬ IsControllable (networkStateMatrix A C H) (networkInputMatrix D B) := by
  intro hctrl
  have h1 := ((isControllable_networkStateMatrix_iff_of_isDiag_real hT hcomm hsim hJ).mp hctrl).1 i
  exact h1 hzero

end UncontrollabilityCorollary

/-! ### 4. Homogeneous networks and diagonalizable topology criterion -/

section HomogeneousCriteria

/-- **Homogeneous controllability criterion (algebraically closed fields)**: over an algebraically
closed field `K` with nonempty node state space `n`, when all node state matrices equal `A₀`,
`T ⊗ₖ 1` automatically commutes with `prodBlockDiagonal (fun _ ↦ A₀)`; hence for invertible `T`
with `T * C * T⁻¹ = J` in upper Jordan canonical form satisfying the Jordan-block annihilation
condition, `(networkStateMatrix (fun _ ↦ A₀) C H, networkInputMatrix D B)` is controllable if and
only if `(1)` `T.row i ᵥ* D ≠ 0` for all `i`, `(2)` `(A₀ + J i i • H, B)` is controllable for all
`i`, and `(3)` common-eigenvalue Kronecker linear independence holds across left-eigenspace bases.
-/
theorem isControllable_networkStateMatrix_const_iff_of_isAlgClosed {N : ℕ} {n m K : Type*}
    [Field K] [IsAlgClosed K] [DecidableEq n] [Fintype n] [Nonempty n] [Fintype m]
    {A₀ H : Matrix n n K} {C T J D : Matrix (Fin N) (Fin N) K} {B : Matrix n m K}
    (hT : IsUnit T) (hsim : T * C * T⁻¹ = J) (hJ : IsUpperJordanForm J)
    (hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : K) (ξ : n → K), IsLeftEigenpair (A₀ + J i i • H) μ ξ → ξ ᵥ* H = 0) :
    IsControllable (networkStateMatrix (fun _ : Fin N ↦ A₀) C H) (networkInputMatrix D B) ↔
      (∀ i : Fin N, T.row i ᵥ* D ≠ 0) ∧
      (∀ i : Fin N, IsControllable (A₀ + J i i • H) B) ∧
      (∀ (σ : K) (s : Finset (Fin N)), 1 < s.card →
        (∀ i ∈ s, σ ∈ spectrum K (A₀ + J i i • H)) →
        ∀ (b : ∀ i : s,
          Module.Basis
            (Fin (Module.finrank K (Module.End.eigenspace (A₀ + J i.1 i.1 • H)ᵀ.toLin' σ)))
            K (Module.End.eigenspace (A₀ + J i.1 i.1 • H)ᵀ.toLin' σ)),
        LinearIndependent K fun p : Σ i : s,
            Fin (Module.finrank K (Module.End.eigenspace (A₀ + J i.1 i.1 • H)ᵀ.toLin' σ)) ↦
          kroneckerVec (T.row p.1.1 ᵥ* D) ((b p.1 p.2 : n → K) ᵥ* B)) :=
  isControllable_networkStateMatrix_iff_of_isAlgClosed hT
    (commute_kronecker_one_prodBlockDiagonal_const T A₀) hsim hJ hannih

/-- **Homogeneous controllability criterion (real systems)**: over `ℝ` with nonempty node state
space `n`, for identical node matrices `fun _ ↦ A₀`, invertible `T`, `T * C * T⁻¹ = J` in upper
Jordan canonical form satisfying complexified Jordan-block annihilation,
`(networkStateMatrix (fun _ ↦ A₀) C H, networkInputMatrix D B)` is controllable if and only if
`(1)` `T.row i ᵥ* D ≠ 0` for all `i`, `(2)` `(A₀ + J i i • H, B)` is controllable for all `i`, and
`(3)` complexified common-eigenvalue Kronecker linear independence holds over `ℂ`. -/
theorem isControllable_networkStateMatrix_const_iff_real {N : ℕ} {n m : Type*}
    [DecidableEq n] [Fintype n] [Nonempty n] [Fintype m]
    {A₀ H : Matrix n n ℝ} {C T J D : Matrix (Fin N) (Fin N) ℝ} {B : Matrix n m ℝ}
    (hT : IsUnit T) (hsim : T * C * T⁻¹ = J) (hJ : IsUpperJordanForm J)
    (hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt J i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : ℂ) (ξ : n → ℂ),
          IsLeftEigenpair (((A₀ + J i i • H).map (algebraMap ℝ ℂ))) μ ξ →
            ξ ᵥ* (H.map (algebraMap ℝ ℂ)) = 0) :
    IsControllable (networkStateMatrix (fun _ : Fin N ↦ A₀) C H) (networkInputMatrix D B) ↔
      (∀ i : Fin N, T.row i ᵥ* D ≠ 0) ∧
      (∀ i : Fin N, IsControllable (A₀ + J i i • H) B) ∧
      (∀ (σ : ℂ) (s : Finset (Fin N)), 1 < s.card →
        (∀ i ∈ s, σ ∈ spectrum ℂ ((A₀ + J i i • H).map (algebraMap ℝ ℂ))) →
        ∀ (b : ∀ i : s,
          Module.Basis
            (Fin (Module.finrank ℂ
              (Module.End.eigenspace ((A₀ + J i.1 i.1 • H).map (algebraMap ℝ ℂ))ᵀ.toLin' σ)))
            ℂ (Module.End.eigenspace ((A₀ + J i.1 i.1 • H).map (algebraMap ℝ ℂ))ᵀ.toLin' σ)),
        LinearIndependent ℂ fun p : Σ i : s,
            Fin (Module.finrank ℂ
              (Module.End.eigenspace
                ((A₀ + J i.1 i.1 • H).map (algebraMap ℝ ℂ))ᵀ.toLin' σ)) ↦
          kroneckerVec (((T.map (algebraMap ℝ ℂ)).row p.1.1) ᵥ* (D.map (algebraMap ℝ ℂ)))
            ((b p.1 p.2 : n → ℂ) ᵥ* (B.map (algebraMap ℝ ℂ)))) :=
  isControllable_networkStateMatrix_iff_real hT
    (commute_kronecker_one_prodBlockDiagonal_const T A₀) hsim hJ hannih

/-- Over an algebraically closed field `K` with nonempty `n`, controllability of a homogeneous
networked system `(networkStateMatrix (fun _ ↦ A₀) C H, networkInputMatrix D B)` implies
controllability of the topology pair `(C, D)` directly (without assuming `C` diagonalizable or
distinct eigenvalues of `C`). -/
theorem isControllable_of_isControllable_networkStateMatrix_const {ι n m K : Type*}
    [Field K] [IsAlgClosed K] [DecidableEq ι] [Fintype ι] [DecidableEq n] [Fintype n]
    [Nonempty n] [Fintype m]
    {A₀ H : Matrix n n K} {C D : Matrix ι ι K} {B : Matrix n m K}
    (hctrl : IsControllable (networkStateMatrix (fun _ : ι ↦ A₀) C H) (networkInputMatrix D B)) :
    IsControllable C D := by
  rw [isControllable_iff_forall_isLeftEigenpair]
  intro μ u ⟨hu0, huC⟩
  have hdom : Nontrivial (n → K) := Function.nontrivial
  obtain ⟨σ, hσ⟩ := Module.End.exists_eigenvalue (A₀ + μ • H)ᵀ.toLin'
  obtain ⟨ξ, hξ⟩ := hσ.exists_hasEigenvector
  have hξ_eig : IsLeftEigenpair (A₀ + μ • H) σ ξ :=
    isLeftEigenpair_iff_hasEigenvector_transpose.mpr hξ
  have hF_eig : IsLeftEigenpair (networkStateMatrix (fun _ : ι ↦ A₀) C H) σ
      (kroneckerVec u ξ) := by
    refine ⟨?_, ?_⟩
    · rw [ne_eq, kroneckerVec_eq_zero_iff]
      rintro (rfl | rfl) <;> [exact hu0 rfl; exact hξ_eig.ne_zero rfl]
    · rw [networkStateMatrix_const, Matrix.vecMul_add, kroneckerVec_vecMul_one_kronecker,
        kroneckerVec_vecMul_kronecker, huC, kroneckerVec_smul_left, ← kroneckerVec_smul_right,
        ← kroneckerVec_add_right, ← Matrix.vecMul_smul, ← Matrix.vecMul_add,
        hξ_eig.vecMul_eq_smul, kroneckerVec_smul_right]
  have hG := isControllable_iff_forall_isLeftEigenpair.mp hctrl σ _ hF_eig
  rw [networkInputMatrix_def, kroneckerVec_vecMul_kronecker, ne_eq, kroneckerVec_eq_zero_iff] at hG
  intro huD
  exact hG (Or.inl huD)

private lemma row_vecMul_ne_zero_of_isControllable_of_mul_inv_eq_diagonal {N : ℕ} {K : Type*}
    [Field K] {C T D : Matrix (Fin N) (Fin N) K} {lam : Fin N → K}
    (hT : IsUnit T) (hsim : T * C * T⁻¹ = Matrix.diagonal lam) (hCD : IsControllable C D) :
    ∀ i : Fin N, T.row i ᵥ* D ≠ 0 := by
  intro i
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTC : T * C = Matrix.diagonal lam * T := by
    calc T * C = (T * C * T⁻¹) * T := by simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hTdet]
      _ = Matrix.diagonal lam * T := by rw [hsim]
  have hrow_ne : T.row i ≠ 0 := by
    intro h0
    have hs : Pi.single i (1 : K) ᵥ* T = (0 : Fin N → K) ᵥ* T := by
      rw [Matrix.single_one_vecMul, h0, Matrix.zero_vecMul]
    have hpi := congrFun (Matrix.vecMul_injective_of_isUnit hT hs) i
    simp at hpi
  have hrow_eig : IsLeftEigenpair C (lam i) (T.row i) := by
    refine ⟨hrow_ne, ?_⟩
    ext j
    have hTCij := congrFun (congrFun hTC i) j
    simpa [Matrix.vecMul, dotProduct, Matrix.row_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      using hTCij
  intro hD
  exact hrow_ne (eq_zero_of_isControllable_of_vecMul_eq_smul hCD hrow_eig.2 hD)

private lemma isControllable_networkStateMatrix_const_iff_hao_basisFree_of_isAlgClosed
    {N : ℕ} {n m K : Type*} [Field K] [IsAlgClosed K] [DecidableEq n] [Fintype n]
    [Nonempty n] [Fintype m] {A₀ H : Matrix n n K} {C T D : Matrix (Fin N) (Fin N) K}
    {lam : Fin N → K} {B : Matrix n m K} (hT : IsUnit T)
    (hsim : T * C * T⁻¹ = Matrix.diagonal lam) :
    IsControllable (networkStateMatrix (fun _ : Fin N ↦ A₀) C H) (networkInputMatrix D B) ↔
      IsControllable C D ∧
      (∀ i : Fin N, IsControllable (A₀ + lam i • H) B) ∧
      (∀ (σ : K) (ξ : Fin N → n → K),
        (∀ i : Fin N, ξ i ᵥ* (A₀ + lam i • H) = σ • ξ i) →
        (∑ i : Fin N, kroneckerVec (T.row i ᵥ* D) (ξ i ᵥ* B)) = 0 →
        ∀ i : Fin N, ξ i = 0) := by
  have hJdiag : (Matrix.diagonal lam).IsDiag := Matrix.isDiag_diagonal lam
  have hJ : IsUpperJordanForm (Matrix.diagonal lam) := isUpperJordanForm_of_isDiag hJdiag
  have hannih : ∀ (i₀ : Fin N) (l : ℕ), 2 ≤ l → IsMaximalJordanBlockAt (Matrix.diagonal lam) i₀ l →
      ∀ (i : Fin N), i₀.val ≤ i.val → i.val < i₀.val + l →
        ∀ (μ : K) (ξ : n → K),
          IsLeftEigenpair (A₀ + (Matrix.diagonal lam) i i • H) μ ξ → ξ ᵥ* H = 0 :=
    isUpperJordanForm_annih_of_isDiag hJdiag
  have hthm := isControllable_networkStateMatrix_iff_basisFree_of_isAlgClosed (D := D) (B := B)
    hT (commute_kronecker_one_prodBlockDiagonal_const T A₀) hsim hJ hannih
  simp only [Matrix.diagonal_apply_eq] at hthm
  rw [hthm]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨isControllable_of_isControllable_networkStateMatrix_const (hthm.mpr ⟨h1, h2, h3⟩),
      h2, h3⟩
  · rintro ⟨hCD, h2, h3⟩
    exact ⟨row_vecMul_ne_zero_of_isControllable_of_mul_inv_eq_diagonal hT hsim hCD, h2, h3⟩

/-- **Diagonalizable homogeneous controllability criterion (algebraically closed fields)**: over an
algebraically closed field `K` with nonempty node state space `n`, if all nodes have identical state
matrix `A₀` and `T` is invertible with `T * C * T⁻¹ = Matrix.diagonal lam`, then
`(networkStateMatrix (fun _ ↦ A₀) C H, networkInputMatrix D B)` is controllable if and only if
`(C, D)` is controllable, `(A₀ + lam i • H, B)` is controllable for all `i`, and the common
eigenvalue Kronecker independence condition holds with left-eigenvector rows `T.row i`. -/
theorem isControllable_networkStateMatrix_const_iff_hao_of_isAlgClosed {N : ℕ} {n m K : Type*}
    [Field K] [IsAlgClosed K] [DecidableEq n] [Fintype n] [Nonempty n] [Fintype m]
    {A₀ H : Matrix n n K} {C T D : Matrix (Fin N) (Fin N) K} {lam : Fin N → K}
    {B : Matrix n m K} (hT : IsUnit T) (hsim : T * C * T⁻¹ = Matrix.diagonal lam) :
    IsControllable (networkStateMatrix (fun _ : Fin N ↦ A₀) C H) (networkInputMatrix D B) ↔
      IsControllable C D ∧
      (∀ i : Fin N, IsControllable (A₀ + lam i • H) B) ∧
      (∀ (σ : K) (s : Finset (Fin N)), 1 < s.card →
        (∀ i ∈ s, σ ∈ spectrum K (A₀ + lam i • H)) →
        ∀ (b : ∀ i : s,
          Module.Basis
            (Fin (Module.finrank K (Module.End.eigenspace (A₀ + lam i.1 • H)ᵀ.toLin' σ)))
            K (Module.End.eigenspace (A₀ + lam i.1 • H)ᵀ.toLin' σ)),
        LinearIndependent K fun p : Σ i : s,
            Fin (Module.finrank K (Module.End.eigenspace (A₀ + lam i.1 • H)ᵀ.toLin' σ)) ↦
          kroneckerVec (T.row p.1.1 ᵥ* D) ((b p.1 p.2 : n → K) ᵥ* B)) := by
  rw [isControllable_networkStateMatrix_const_iff_hao_basisFree_of_isAlgClosed hT hsim]
  constructor
  · rintro ⟨hCD, h2, h3⟩
    exact ⟨hCD, h2, fun σ s hcard hspec b ↦
      basisCond_of_basisFree (M := fun i ↦ A₀ + lam i • H) (r := fun i ↦ T.row i ᵥ* D) (B := B)
        h3 σ s hcard hspec b⟩
  · rintro ⟨hCD, h2, h3⟩
    exact ⟨hCD, h2, basisFree_of_basisCond
      (M := fun i ↦ A₀ + lam i • H) (r := fun i ↦ T.row i ᵥ* D) (B := B)
      (row_vecMul_ne_zero_of_isControllable_of_mul_inv_eq_diagonal hT hsim hCD) h2 h3⟩

/-- **Diagonalizable homogeneous controllability criterion (real systems)**: over `ℝ` with nonempty
node state space `n`, if all nodes have identical state matrix `A₀` and `T` is invertible with
`T * C * T⁻¹ = Matrix.diagonal lam`, then `(networkStateMatrix (fun _ ↦ A₀) C H,
networkInputMatrix D B)` is controllable if and only if `(C, D)` is controllable,
`(A₀ + lam i • H, B)` is controllable for all `i`, and complexified common-eigenvalue Kronecker
independence holds over `ℂ`. -/
theorem isControllable_networkStateMatrix_const_iff_hao_real {N : ℕ} {n m : Type*}
    [DecidableEq n] [Fintype n] [Nonempty n] [Fintype m]
    {A₀ H : Matrix n n ℝ} {C T D : Matrix (Fin N) (Fin N) ℝ} {lam : Fin N → ℝ}
    {B : Matrix n m ℝ} (hT : IsUnit T) (hsim : T * C * T⁻¹ = Matrix.diagonal lam) :
    IsControllable (networkStateMatrix (fun _ : Fin N ↦ A₀) C H) (networkInputMatrix D B) ↔
      IsControllable C D ∧
      (∀ i : Fin N, IsControllable (A₀ + lam i • H) B) ∧
      (∀ (σ : ℂ) (s : Finset (Fin N)), 1 < s.card →
        (∀ i ∈ s, σ ∈ spectrum ℂ ((A₀ + lam i • H).map (algebraMap ℝ ℂ))) →
        ∀ (b : ∀ i : s,
          Module.Basis
            (Fin (Module.finrank ℂ
              (Module.End.eigenspace ((A₀ + lam i.1 • H).map (algebraMap ℝ ℂ))ᵀ.toLin' σ)))
            ℂ (Module.End.eigenspace ((A₀ + lam i.1 • H).map (algebraMap ℝ ℂ))ᵀ.toLin' σ)),
        LinearIndependent ℂ fun p : Σ i : s,
            Fin (Module.finrank ℂ
              (Module.End.eigenspace
                ((A₀ + lam i.1 • H).map (algebraMap ℝ ℂ))ᵀ.toLin' σ)) ↦
          kroneckerVec (((T.map (algebraMap ℝ ℂ)).row p.1.1) ᵥ* (D.map (algebraMap ℝ ℂ)))
            ((b p.1 p.2 : n → ℂ) ᵥ* (B.map (algebraMap ℝ ℂ)))) := by
  have hdiag_map : (Matrix.diagonal lam).map (algebraMap ℝ ℂ) =
      Matrix.diagonal ((algebraMap ℝ ℂ) ∘ lam) :=
    Matrix.diagonal_map (map_zero (algebraMap ℝ ℂ))
  have hsimC : (T.map (algebraMap ℝ ℂ)) * (C.map (algebraMap ℝ ℂ)) *
      (T.map (algebraMap ℝ ℂ))⁻¹ = Matrix.diagonal ((algebraMap ℝ ℂ) ∘ lam) := by
    rw [← hdiag_map]
    exact map_similarity_of_isUnit (algebraMap ℝ ℂ) hT hsim
  have hALam : ∀ i : Fin N,
      (A₀ + lam i • H).map (algebraMap ℝ ℂ) =
        A₀.map (algebraMap ℝ ℂ) + ((algebraMap ℝ ℂ) ∘ lam) i • H.map (algebraMap ℝ ℂ) := by
    intro i; ext a b; simp
  rw [← isControllable_map_iff (algebraMap ℝ ℂ)
      (networkStateMatrix (fun _ : Fin N ↦ A₀) C H) (networkInputMatrix D B),
    ← isControllable_map_iff (algebraMap ℝ ℂ) C D,
    networkStateMatrix_map (algebraMap ℝ ℂ) (map_zero _) (map_add _) (map_mul _),
    networkInputMatrix_map (algebraMap ℝ ℂ),
    isControllable_networkStateMatrix_const_iff_hao_basisFree_of_isAlgClosed
      (isUnit_map_of_isUnit (algebraMap ℝ ℂ) hT) hsimC]
  constructor
  · rintro ⟨hCD, h2C, h3C⟩
    have h2 : ∀ i : Fin N, IsControllable (A₀ + lam i • H) B := fun i ↦
      (isControllable_map_iff (algebraMap ℝ ℂ) (A₀ + lam i • H) B).mp
        (by rw [hALam i]; exact h2C i)
    refine ⟨hCD, h2, fun σ s hcard hspec b ↦
      basisCond_of_basisFree
        (M := fun i ↦ (A₀ + lam i • H).map (algebraMap ℝ ℂ))
        (r := fun i ↦ (T.map (algebraMap ℝ ℂ)).row i ᵥ* (D.map (algebraMap ℝ ℂ)))
        (B := B.map (algebraMap ℝ ℂ))
        (fun σ' ξ hξ hsum ↦ h3C σ' ξ (fun i ↦ by rw [← hALam i]; exact hξ i) hsum)
        σ s hcard hspec b⟩
  · rintro ⟨hCD, h2, h3⟩
    have h1C := row_vecMul_ne_zero_of_isControllable_of_mul_inv_eq_diagonal
      (isUnit_map_of_isUnit (algebraMap ℝ ℂ) hT) hsimC hCD
    have h2C : ∀ i : Fin N, IsControllable ((A₀ + lam i • H).map (algebraMap ℝ ℂ))
        (B.map (algebraMap ℝ ℂ)) :=
      fun i ↦ (isControllable_map_iff (algebraMap ℝ ℂ) (A₀ + lam i • H) B).mpr (h2 i)
    have h3free := basisFree_of_basisCond
      (M := fun i ↦ (A₀ + lam i • H).map (algebraMap ℝ ℂ))
      (r := fun i ↦ (T.map (algebraMap ℝ ℂ)).row i ᵥ* (D.map (algebraMap ℝ ℂ)))
      (B := B.map (algebraMap ℝ ℂ)) h1C h2C h3
    refine ⟨hCD, fun i ↦ by rw [← hALam i]; exact h2C i, fun σ ξ hξ hsum ↦
      h3free σ ξ (fun i ↦ by rw [hALam i]; exact hξ i) hsum⟩

end HomogeneousCriteria

/-! ### 5. Block-diagonal commutation constraint on `T` -/

section CommutationRemark

/-- **`T ⊗ₖ 1` commuting with `prodBlockDiagonal A`**: over an integral domain `R`,
`T ⊗ₖ 1` commutes with `prodBlockDiagonal A` if and only if every off-diagonal entry `T i j ≠ 0`
connects identical node matrices `A i = A j`; in particular, if all node matrices `A i` are
pairwise distinct, then `T` must be diagonal. -/
theorem commute_kronecker_one_prodBlockDiagonal_remark {ι m R : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq m] [Fintype m] [CommRing R] [IsDomain R]
    (T : Matrix ι ι R) (A : ι → Matrix m m R) :
    (Commute (T ⊗ₖ (1 : Matrix m m R)) (prodBlockDiagonal A) ↔
      ∀ i j : ι, i ≠ j → T i j ≠ 0 → A i = A j) ∧
    ((∀ i j : ι, i ≠ j → A i ≠ A j) →
      Commute (T ⊗ₖ (1 : Matrix m m R)) (prodBlockDiagonal A) → T.IsDiag) := by
  refine ⟨?_, fun hdiff hcomm ↦ isDiag_of_commute_kronecker_one_prodBlockDiagonal hcomm hdiff⟩
  rw [commute_kronecker_one_prodBlockDiagonal_iff_of_isDomain]
  exact ⟨fun h i j _ hT ↦ h i j hT, fun h i j hT ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · exact h i j hij hT⟩

end CommutationRemark

end Papers.arxiv_2012_10665
