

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

public import Papers.arxiv_2012_10665.GeneralTopology

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Examples and Statement Counterexamples for Heterogeneous Networked Systems

This module formalizes Examples 1–4 of Abhijith Ajayakumar and Raju K. George,
*Controllability of LTI Networked Systems with Heterogeneous Dynamics* (`arXiv:2012.10665v2`),
together with Lean counterexamples witnessing three mathematical discrepancies in `main.tex`:

* **Example 1 (`main.tex:192-247`)**: 3-node heterogeneous system whose JCF of `C` has a Jordan
  block of order `2`, establishing similarity `T * C * T⁻¹ = J`, commutation `Commute (T ⊗ₖ 1) A`,
  node-level controllability, composite controllability via Kalman's rank certificate, and a
  counterexample showing `main.tex:227-230, 234-244` misidentifies the left eigenvector of
  `A₂ + H` (`[0, 1, 0]` is not a left eigenvector, and every left eigenvector of `A₂ + H` violates
  `ξ H = 0`).
* **Example 2 (`main.tex:248-297`)**: 3-node heterogeneous system with diagonalizable `C`, proving
  `T * C * T⁻¹ = J`, commutation, node controllability, common eigenvalue `1` Kronecker
  independence, the full basis-free condition, and composite controllability directly via
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_iff_of_isDiag_real`.
* **Example 3 (`main.tex:305-336`)**: 3-node homogeneous system with `T.row 1 ᵥ* D = 0`, proving
  uncontrollability directly via
  `not_isControllable_networkStateMatrix_of_row_vecMul_eq_zero_of_isDiag_real`.
* **Example 4 (`main.tex:350-380`)**: 2-node homogeneous system where `main.tex:377-379` asserts
  no common eigenvalue and controllability, refuting both claims via common left eigenpair
  `(1, ![0, 1])` of `A₀ - H` and `A₀ + H` and left eigenpair `(1, Pi.single (1, 1) 1)` of `F`.
* **Hao et al. corollary proof discrepancy (`main.tex:391-399`)**: `2 × 2` counterexample showing
  `T * C * T⁻¹ = diag(λ)` and `∀ i, T.row i ᵥ* D ≠ 0` do not imply `IsControllable C D`.

## Main declarations

* **Example 1 & Jordan-block discrepancy**: `Papers.arxiv_2012_10665.ex1StateMatrices`,
  `Papers.arxiv_2012_10665.ex1B`, `Papers.arxiv_2012_10665.ex1H`, `Papers.arxiv_2012_10665.ex1C`,
  `Papers.arxiv_2012_10665.ex1D`, `Papers.arxiv_2012_10665.ex1T`, `Papers.arxiv_2012_10665.ex1J`,
  `Papers.arxiv_2012_10665.example1_T_isUnit`, `Papers.arxiv_2012_10665.example1_similarity`,
  `Papers.arxiv_2012_10665.example1_isUpperJordanForm`,
  `Papers.arxiv_2012_10665.example1_commute`,
  `Papers.arxiv_2012_10665.example1_row_vecMul_ne_zero`,
  `Papers.arxiv_2012_10665.example1_nodes_isControllable`,
  `Papers.arxiv_2012_10665.example1_common_eigenvalue`,
  `Papers.arxiv_2012_10665.example1_isControllable`,
  `Papers.arxiv_2012_10665.example1_erratum_not_annih`.
* **Example 2**: `Papers.arxiv_2012_10665.ex2StateMatrices`, `Papers.arxiv_2012_10665.ex2B`,
  `Papers.arxiv_2012_10665.ex2H`, `Papers.arxiv_2012_10665.ex2C`, `Papers.arxiv_2012_10665.ex2D`,
  `Papers.arxiv_2012_10665.ex2T`, `Papers.arxiv_2012_10665.ex2J`,
  `Papers.arxiv_2012_10665.example2_T_isUnit`, `Papers.arxiv_2012_10665.example2_similarity`,
  `Papers.arxiv_2012_10665.example2_commute`,
  `Papers.arxiv_2012_10665.example2_row_vecMul_ne_zero`,
  `Papers.arxiv_2012_10665.example2_nodes_isControllable`,
  `Papers.arxiv_2012_10665.example2_common_eigenvalue`,
  `Papers.arxiv_2012_10665.example2_basisFree_condition`,
  `Papers.arxiv_2012_10665.example2_isControllable`.
* **Example 3**: `Papers.arxiv_2012_10665.ex3A₀`, `Papers.arxiv_2012_10665.ex3B`,
  `Papers.arxiv_2012_10665.ex3H`, `Papers.arxiv_2012_10665.ex3C`, `Papers.arxiv_2012_10665.ex3D`,
  `Papers.arxiv_2012_10665.ex3T`, `Papers.arxiv_2012_10665.ex3J`,
  `Papers.arxiv_2012_10665.example3_T_isUnit`, `Papers.arxiv_2012_10665.example3_similarity`,
  `Papers.arxiv_2012_10665.example3_row_one_vecMul_eq_zero`,
  `Papers.arxiv_2012_10665.example3_not_isControllable`.
* **Example 4 & common-eigenvalue discrepancy**: `Papers.arxiv_2012_10665.ex4A₀`,
  `Papers.arxiv_2012_10665.ex4B`, `Papers.arxiv_2012_10665.ex4H`, `Papers.arxiv_2012_10665.ex4C`,
  `Papers.arxiv_2012_10665.ex4D`, `Papers.arxiv_2012_10665.ex4T`, `Papers.arxiv_2012_10665.ex4J`,
  `Papers.arxiv_2012_10665.example4_T_isUnit`, `Papers.arxiv_2012_10665.example4_similarity`,
  `Papers.arxiv_2012_10665.example4_row_vecMul_ne_zero`,
  `Papers.arxiv_2012_10665.example4_nodes_isControllable`,
  `Papers.arxiv_2012_10665.example4_erratum_common_eigenvalue_and_uncontrollable`.
* **Corollary 2 proof discrepancy**:
  `Papers.arxiv_2012_10665.hao_corollary_diag_equivalence_counterexample`.

## Source correspondence

Corresponds to `main.tex`:
* Example 1 (`main.tex:192-247`): `Papers.arxiv_2012_10665.example1_*`.
* Example 2 (`main.tex:248-297`): `Papers.arxiv_2012_10665.example2_*`.
* Example 3 (`main.tex:305-336`): `Papers.arxiv_2012_10665.example3_*`.
* Example 4 (`main.tex:350-380`): `Papers.arxiv_2012_10665.example4_*`.
* Proof of Corollary 2 (`main.tex:391-399`):
  `Papers.arxiv_2012_10665.hao_corollary_diag_equivalence_counterexample`.
-/

@[expose] public section

open scoped Kronecker Matrix
open Matrix

namespace Papers.arxiv_2012_10665

private lemma linearIndependent_pair_kronecker {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    LinearIndependent ℝ fun k : Fin 2 ↦
      if k = 0 then kroneckerVec (fun i : Fin 3 ↦ if i = 0 then α else 0) (fun _ : Fin 1 ↦ 1)
      else kroneckerVec (fun i : Fin 3 ↦ if i = 1 then β else 0) (fun _ : Fin 1 ↦ 1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hc0 := congrFun hc (0, 0)
  have hc1 := congrFun hc (1, 0)
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at hc0 hc1
  simp only [↓reduceIte, Fin.reduceEq, kroneckerVec_apply, mul_one, mul_zero,
    add_zero, zero_add] at hc0 hc1
  fin_cases k
  · exact (mul_eq_zero.mp hc0).resolve_right hα
  · exact (mul_eq_zero.mp hc1).resolve_right hβ

/-! ### 1. Example 1 and Jordan-block annihilation counterexample -/

section Example1

/-- Node state matrices `A₁, A₂, A₃` (`A₁ = A₃ ≠ A₂`) for the 3-node heterogeneous
Jordan-block system. -/
def ex1StateMatrices (R : Type*) [Zero R] [One R] [Neg R] : Fin 3 → Matrix (Fin 3) (Fin 3) R
  | 0 => Matrix.of fun a b ↦
      if a = 0 ∧ b = 0 then 1
      else if (a = 1 ∨ a = 2) ∧ (b = 1 ∨ b = 2) then 1
      else 0
  | 1 => Matrix.of fun a b ↦
      if a = 0 ∧ b = 0 then 1
      else if a = 0 ∧ b = 1 then 1
      else if a = 1 ∧ b = 1 then 1
      else if a = 1 ∧ b = 2 then 1
      else if a = 2 ∧ b = 0 then -1
      else if a = 2 ∧ b = 2 then 1
      else 0
  | 2 => Matrix.of fun a b ↦
      if a = 0 ∧ b = 0 then 1
      else if (a = 1 ∨ a = 2) ∧ (b = 1 ∨ b = 2) then 1
      else 0

/-- Node input matrix `B = [[1], [2], [1]]` for the 3-node heterogeneous Jordan-block system. -/
def ex1B (R : Type*) [One R] [OfNat R 2] : Matrix (Fin 3) (Fin 1) R :=
  Matrix.of fun a _ ↦ if a = 1 then 2 else 1

/-- Inner coupling matrix `H` for the 3-node heterogeneous Jordan-block system. -/
def ex1H (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun a b ↦ if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1 else 0

/-- Network topology matrix `C` for the 3-node heterogeneous Jordan-block system. -/
def ex1C (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then 1
    else if i = 1 ∧ (j = 1 ∨ j = 2) then 1
    else if i = 2 ∧ j = 2 then 1
    else 0

/-- External control channel matrix `D = I₃` for the 3-node heterogeneous Jordan-block system. -/
def ex1D (R : Type*) [DecidableEq (Fin 3)] [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R := 1

/-- Similarity matrix `T` putting `ex1C` into upper Jordan form for the 3-node heterogeneous
Jordan-block system. -/
def ex1T (R : Type*) [Zero R] [One R] [Neg R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 2 then -1 else 0

/-- Jordan canonical form matrix `J` with eigenvalues `0, 1, 1` and a `2 × 2` Jordan block at
indices `1, 2`. -/
def ex1J (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    if (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) then 1 else 0

private def ex1TInv (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ if i = j ∨ (i = 0 ∧ j = 2) then 1 else 0

/-- `ex1T K` is invertible over any ring `K`. -/
theorem example1_T_isUnit (K : Type*) [Ring K] : IsUnit (ex1T K) := by
  refine ⟨⟨ex1T K, ex1TInv K, ?_, ?_⟩, rfl⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex1T, ex1TInv, Matrix.mul_apply, Fin.sum_univ_three]

/-- Similarity relation `ex1T K * ex1C K * (ex1T K)⁻¹ = ex1J K`. -/
theorem example1_similarity (K : Type*) [CommRing K] :
    ex1T K * ex1C K * (ex1T K)⁻¹ = ex1J K := by
  have hTT : ex1T K * ex1TInv K = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex1T, ex1TInv, Matrix.mul_apply, Fin.sum_univ_three]
  rw [Matrix.inv_eq_right_inv hTT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1T, ex1C, ex1TInv, ex1J, Matrix.mul_apply, Fin.sum_univ_three]

/-- `ex1J K` is in upper Jordan form and has a maximal Jordan block of order `2` at index `1`. -/
theorem example1_isUpperJordanForm (K : Type*) [CommRing K] [Nontrivial K] :
    IsUpperJordanForm (ex1J K) ∧ IsMaximalJordanBlockAt (ex1J K) 1 2 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨⟨by decide, by decide, ?_⟩, ?_, ?_⟩⟩
  · intro i j hne hns; fin_cases i <;> fin_cases j <;> simp_all [ex1J]
  · intro i j hs; fin_cases i <;> fin_cases j <;> simp_all [ex1J]
  · intro i j hs _; fin_cases i <;> fin_cases j <;> simp_all [ex1J]
  · intro i j hi1 hj2 hs; fin_cases i <;> fin_cases j <;> simp_all [ex1J]
  · intro p hp; fin_cases p <;> simp_all [ex1J]
  · intro q r hq hr; fin_cases q <;> fin_cases r <;> simp_all

/-- `ex1T K ⊗ₖ 1` commutes with `prodBlockDiagonal (ex1StateMatrices K)`. -/
theorem example1_commute (K : Type*) [CommRing K] :
    Commute (ex1T K ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) K))
      (prodBlockDiagonal (ex1StateMatrices K)) := by
  rw [commute_kronecker_one_prodBlockDiagonal_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ex1T, ex1StateMatrices]

/-- Transformed input rows `(ex1T K).row i ᵥ* ex1D K` are all nonzero. -/
theorem example1_row_vecMul_ne_zero (K : Type*) [Ring K] [Nontrivial K] (i : Fin 3) :
    (ex1T K).row i ᵥ* ex1D K ≠ 0 := by
  intro h0
  have hii := congrFun h0 i
  fin_cases i <;> simp [ex1T, ex1D] at hii

private lemma ex1_map_states {K : Type*} [Ring K] (i : Fin 3) :
    (ex1StateMatrices ℤ i).map (algebraMap ℤ K) = ex1StateMatrices K i := by
  ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [ex1StateMatrices]

private lemma ex1_map_B {K : Type*} [Ring K] :
    (ex1B ℤ).map (algebraMap ℤ K) = ex1B K := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [ex1B]

private lemma ex1_map_H {K : Type*} [Ring K] :
    (ex1H ℤ).map (algebraMap ℤ K) = ex1H K := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [ex1H]

private lemma ex1_map_C {K : Type*} [Ring K] :
    (ex1C ℤ).map (algebraMap ℤ K) = ex1C K := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex1C]

private lemma ex1_map_D {K : Type*} [Ring K] :
    (ex1D ℤ).map (algebraMap ℤ K) = ex1D K := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex1D]

private lemma ex1_map_J {K : Type*} [Ring K] :
    (ex1J ℤ).map (algebraMap ℤ K) = ex1J K := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex1J]

private def ex1NodeCertR₀ : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c ↦
    if r = 0 then if c = 0 then 0 else if c = 1 then 3 else -3
    else if r = 1 then if c = 0 then 6 else if c = 1 then -5 else 4
    else if c = 0 then -3 else if c = 1 then 2 else -1

private def ex1NodeCertR₁ : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c ↦
    if r = 0 then if c = 0 then 1 else if c = 1 then -4 else 8
    else if r = 1 then if c = 0 then -2 else if c = 1 then 7 else -12
    else if c = 0 then 1 else if c = 1 then -3 else 5

private def ex1NodeCertR₂ : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c ↦
    if r = 0 then if c = 0 then -1 else if c = 1 then 6 else -4
    else if r = 1 then if c = 0 then -11 else if c = 1 then 3 else 5
    else if c = 0 then 5 else if c = 1 then -2 else -1

private def ex1NodeM (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  let A := ex1StateMatrices ℤ i + ex1J ℤ i i • ex1H ℤ
  Matrix.of fun r c ↦ ((A ^ c.val * ex1B ℤ) *ᵥ fun _ ↦ 1) r

private lemma ex1_node_cols (i : Fin 3) :
    ∀ c : Fin 3, (fun r ↦ ex1NodeM i r c) =
      ((ex1StateMatrices ℤ i + ex1J ℤ i i • ex1H ℤ) ^ c.val * ex1B ℤ) *ᵥ fun _ ↦ 1 := by
  intro c; rfl

private lemma ex1_node_mul₀ :
    ex1NodeM 0 * ex1NodeCertR₀ = (3 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by decide

private lemma ex1_node_mul₁ :
    ex1NodeM 1 * ex1NodeCertR₁ = (1 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by decide

private lemma ex1_node_mul₂ :
    ex1NodeM 2 * ex1NodeCertR₂ = (7 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by decide

/-- All three shifted node subsystems `(A₁, B)`, `(A₂ + H, B)`, and `(A₃ + H, B)` of `ex1*` are
controllable over any `CharZero` field. -/
theorem example1_nodes_isControllable (K : Type*) [Field K] [CharZero K] (i : Fin 3) :
    IsControllable (ex1StateMatrices K i + ex1J K i i • ex1H K) (ex1B K) := by
  let f := algebraMap ℤ K
  have hmap : (ex1StateMatrices ℤ i + ex1J ℤ i i • ex1H ℤ).map f =
      ex1StateMatrices K i + ex1J K i i • ex1H K := by
    ext a b
    have h1 : f (ex1StateMatrices ℤ i a b) = ex1StateMatrices K i a b :=
      congrFun (congrFun (ex1_map_states i) a) b
    have h2 : f (ex1J ℤ i i) = ex1J K i i := congrFun (congrFun ex1_map_J i) i
    have h3 : f (ex1H ℤ a b) = ex1H K a b := congrFun (congrFun ex1_map_H a) b
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul]
    rw [h1, h2, h3]
  rw [← hmap, ← ex1_map_B (K := K)]
  fin_cases i
  · exact isControllable_map_of_int_certificate _ (ex1B ℤ) (ex1NodeM 0) ex1NodeCertR₀
      (fun c ↦ c.val) (fun _ _ ↦ 1) 3 (by decide) (ex1_node_cols 0) ex1_node_mul₀
  · exact isControllable_map_of_int_certificate _ (ex1B ℤ) (ex1NodeM 1) ex1NodeCertR₁
      (fun c ↦ c.val) (fun _ _ ↦ 1) 1 (by decide) (ex1_node_cols 1) ex1_node_mul₁
  · exact isControllable_map_of_int_certificate _ (ex1B ℤ) (ex1NodeM 2) ex1NodeCertR₂
      (fun c ↦ c.val) (fun _ _ ↦ 1) 7 (by decide) (ex1_node_cols 2) ex1_node_mul₂

/-- Common eigenvalue `σ = 1` of the shifted node matrices `A₁`, `A₂ + H`, and `A₃ + H` of
`ex1*`, together with their left eigenvectors `[1, 0, 0]`, `[0, 0, 1]`, and `[1, -1, 0]`. -/
theorem example1_common_eigenvalue :
    IsLeftEigenpair (ex1StateMatrices ℝ 0) 1 ![1, 0, 0] ∧
    IsLeftEigenpair (ex1StateMatrices ℝ 1 + ex1H ℝ) 1 ![0, 0, 1] ∧
    IsLeftEigenpair (ex1StateMatrices ℝ 2 + ex1H ℝ) 1 ![1, -1, 0] ∧
    (1 : ℝ) ∈ spectrum ℝ (ex1StateMatrices ℝ 0) ∧
    (1 : ℝ) ∈ spectrum ℝ (ex1StateMatrices ℝ 1 + ex1H ℝ) ∧
    (1 : ℝ) ∈ spectrum ℝ (ex1StateMatrices ℝ 2 + ex1H ℝ) := by
  have h1 : IsLeftEigenpair (ex1StateMatrices ℝ 0) 1 ![1, 0, 0] := by
    refine ⟨fun h0 ↦ by have h := congrFun h0 0; simp at h, ?_⟩
    ext j; fin_cases j <;> simp [ex1StateMatrices, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h2 : IsLeftEigenpair (ex1StateMatrices ℝ 1 + ex1H ℝ) 1 ![0, 0, 1] := by
    refine ⟨fun h0 ↦ by have h := congrFun h0 2; simp at h, ?_⟩
    ext j; fin_cases j <;>
      simp [ex1StateMatrices, ex1H, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h3 : IsLeftEigenpair (ex1StateMatrices ℝ 2 + ex1H ℝ) 1 ![1, -1, 0] := by
    refine ⟨fun h0 ↦ by have h := congrFun h0 0; simp at h, ?_⟩
    ext j; fin_cases j <;>
      simp [ex1StateMatrices, ex1H, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩ <;> rw [mem_spectrum_iff_exists_isLeftEigenpair]
  · exact ⟨_, h1⟩
  · exact ⟨_, h2⟩
  · exact ⟨_, h3⟩

private def ex1Fℤ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℤ :=
  networkStateMatrix (ex1StateMatrices ℤ) (ex1C ℤ) (ex1H ℤ)

private def ex1Gℤ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 1) ℤ :=
  networkInputMatrix (ex1D ℤ) (ex1B ℤ)

private def ex1K : Fin 3 × Fin 3 → ℕ
  | (0, _) => 0
  | (1, _) => 1
  | (2, _) => 2

private def ex1Vℤ : Fin 3 × Fin 3 → Fin 3 × Fin 1 → ℤ
  | (_, j) => fun q ↦ if q = (j, 0) then 1 else 0

private def ex1Mℤ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℤ :=
  Matrix.of fun r c ↦ ((ex1Fℤ ^ ex1K c * ex1Gℤ) *ᵥ ex1Vℤ c) r

private def ex1Rℤ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℤ :=
  Matrix.of fun r c ↦ match r, c with
    | (0, 0), (0, 1) => 21
    | (0, 0), (0, 2) => -21
    | (0, 0), (2, 0) => -3
    | (0, 0), (2, 1) => -3
    | (0, 0), (2, 2) => 9
    | (0, 1), (1, 0) => 21
    | (0, 1), (1, 1) => -84
    | (0, 1), (1, 2) => 168
    | (0, 1), (2, 0) => -93
    | (0, 1), (2, 1) => 75
    | (0, 1), (2, 2) => -57
    | (0, 2), (2, 0) => -3
    | (0, 2), (2, 1) => 18
    | (0, 2), (2, 2) => -12
    | (1, 0), (0, 0) => 42
    | (1, 0), (0, 1) => -35
    | (1, 0), (0, 2) => 28
    | (1, 0), (2, 0) => -75
    | (1, 0), (2, 1) => 44
    | (1, 0), (2, 2) => -13
    | (1, 1), (1, 0) => -42
    | (1, 1), (1, 1) => 147
    | (1, 1), (1, 2) => -252
    | (1, 1), (2, 0) => 153
    | (1, 1), (2, 1) => -120
    | (1, 1), (2, 2) => 87
    | (1, 2), (2, 0) => -33
    | (1, 2), (2, 1) => 9
    | (1, 2), (2, 2) => 15
    | (2, 0), (0, 0) => -21
    | (2, 0), (0, 1) => 14
    | (2, 0), (0, 2) => -7
    | (2, 0), (2, 0) => 36
    | (2, 0), (2, 1) => -20
    | (2, 0), (2, 2) => 4
    | (2, 1), (1, 0) => 21
    | (2, 1), (1, 1) => -63
    | (2, 1), (1, 2) => 105
    | (2, 1), (2, 0) => -72
    | (2, 1), (2, 1) => 54
    | (2, 1), (2, 2) => -36
    | (2, 2), (2, 0) => 15
    | (2, 2), (2, 1) => -6
    | (2, 2), (2, 2) => -3
    | _, _ => 0

private lemma ex1_cols :
    ∀ c : Fin 3 × Fin 3, (fun r ↦ ex1Mℤ r c) = (ex1Fℤ ^ ex1K c * ex1Gℤ) *ᵥ ex1Vℤ c := by
  intro c; rfl

private lemma ex1_mul_rightInv :
    ex1Mℤ * ex1Rℤ = (21 : ℤ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℤ) := by
  decide

/-- The composite 9-state heterogeneous Jordan-block network `ex1*` is controllable over any
`CharZero` field (and in particular over `ℝ`). -/
theorem example1_isControllable (K : Type*) [Field K] [CharZero K] :
    IsControllable (networkStateMatrix (ex1StateMatrices K) (ex1C K) (ex1H K))
      (networkInputMatrix (ex1D K) (ex1B K)) := by
  let f := algebraMap ℤ K
  have hF : ex1Fℤ.map f = networkStateMatrix (ex1StateMatrices K) (ex1C K) (ex1H K) := by
    rw [ex1Fℤ, networkStateMatrix_map f (map_zero f) (map_add f) (map_mul f),
      ex1_map_C, ex1_map_H]
    congr 1; funext i; exact ex1_map_states i
  have hG : ex1Gℤ.map f = networkInputMatrix (ex1D K) (ex1B K) := by
    rw [ex1Gℤ, networkInputMatrix_map f, ex1_map_D, ex1_map_B]
  rw [← hF, ← hG]
  exact isControllable_map_of_int_certificate ex1Fℤ ex1Gℤ ex1Mℤ ex1Rℤ ex1K ex1Vℤ 21
    (by decide) ex1_cols ex1_mul_rightInv

/-- **Jordan-block annihilation non-satisfaction on `ex1*`**: `(0, 1, 0)` is not a left eigenvector
of `A₂ + H` for any scalar `μ : ℝ`; moreover, every left eigenpair `(μ, ξ)` of `A₂ + H` (over `ℝ`
or `ℂ`) satisfies `ξ ᵥ* H ≠ 0`, so the Jordan-block annihilation condition fails on `ex1*` despite
composite controllability. -/
theorem example1_erratum_not_annih :
    (∀ μ : ℝ, ¬ IsLeftEigenpair (ex1StateMatrices ℝ 1 + ex1H ℝ) μ ![0, 1, 0]) ∧
    (∀ (μ : ℝ) (ξ : Fin 3 → ℝ),
      IsLeftEigenpair (ex1StateMatrices ℝ 1 + ex1H ℝ) μ ξ → ξ ᵥ* ex1H ℝ ≠ 0) ∧
    (∀ (μ : ℂ) (ξ : Fin 3 → ℂ),
      IsLeftEigenpair ((ex1StateMatrices ℝ 1 + ex1H ℝ).map (algebraMap ℝ ℂ)) μ ξ →
        ξ ᵥ* (ex1H ℝ).map (algebraMap ℝ ℂ) ≠ 0) := by
  have hcomplex : ∀ (μ : ℂ) (ξ : Fin 3 → ℂ),
      IsLeftEigenpair ((ex1StateMatrices ℝ 1 + ex1H ℝ).map (algebraMap ℝ ℂ)) μ ξ →
        ξ ᵥ* (ex1H ℝ).map (algebraMap ℝ ℂ) ≠ 0 := by
    intro μ ξ ⟨hne, heig⟩ hH
    have he2 := congrFun heig 2
    have hH0 := congrFun hH 0
    have hH2 := congrFun hH 2
    simp only [ex1StateMatrices, ex1H, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at he2 hH0 hH2
    norm_num at he2 hH0 hH2
    have hξ0 : ξ 0 = 0 := hH2
    have hξ2 : ξ 2 = 0 := hH0
    have hξ1 : ξ 1 = 0 := by
      simpa [hξ0, hξ2] using he2
    exact hne (funext fun i ↦ by fin_cases i <;> assumption)
  refine ⟨fun μ h ↦ ?_, fun μ ξ hξ hH ↦ ?_, hcomplex⟩
  · have h2 := congrFun h.2 2
    simp [ex1StateMatrices, ex1H, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h2
  · have hξC := hξ.map (algebraMap ℝ ℂ) Complex.ofReal_injective
    apply hcomplex (algebraMap ℝ ℂ μ) (algebraMap ℝ ℂ ∘ ξ) hξC
    ext j
    have hj := congrArg (algebraMap ℝ ℂ) (congrFun hH j)
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, map_zero] using hj

end Example1

/-! ### 2. Example 2: Diagonalizable heterogeneous system -/

section Example2

/-- Node state matrices `A₁, A₂, A₃` (`A₁ ≠ A₂ = A₃`) for the 3-node diagonalizable
heterogeneous system. -/
def ex2StateMatrices (R : Type*) [Zero R] [One R] : Fin 3 → Matrix (Fin 3) (Fin 3) R
  | 0 => Matrix.of fun a b ↦
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 2) then 1 else 0
  | 1 => Matrix.of fun a b ↦ if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then 1 else 0
  | 2 => Matrix.of fun a b ↦ if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then 1 else 0

/-- Node input matrix `B = [[1], [0], [1]]` for the 3-node diagonalizable heterogeneous system. -/
def ex2B (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 1) R :=
  Matrix.of fun a _ ↦ if a = 1 then 0 else 1

/-- Inner coupling matrix `H = I₃` for the 3-node diagonalizable heterogeneous system. -/
def ex2H (R : Type*) [DecidableEq (Fin 3)] [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R := 1

/-- Network topology matrix `C` for the 3-node diagonalizable heterogeneous system. -/
def ex2C (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then 1 else 0

/-- External control channel matrix `D = diag(1, 1, 0)` for the 3-node diagonalizable
heterogeneous system. -/
def ex2D (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0

/-- Diagonalizing similarity matrix `T` for the 3-node diagonalizable heterogeneous system. -/
noncomputable def ex2T : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then -1
    else if i = 1 ∧ j = 2 then 1
    else if i = 2 ∧ j = 1 then Real.sqrt 2
    else 0

private noncomputable def ex2TInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 2 then (Real.sqrt 2)⁻¹
    else if i = 2 ∧ j = 1 then 1
    else if i = 2 ∧ j = 2 then (Real.sqrt 2)⁻¹
    else 0

/-- Diagonal JCF matrix `J = diag(1, 0, 1)` for `ex2C`. -/
def ex2J (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal fun i : Fin 3 ↦ if i = 1 then 0 else 1

/-- `ex2T` is invertible over `ℝ`. -/
theorem example2_T_isUnit : IsUnit ex2T := by
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨⟨ex2T, ex2TInv, ?_, ?_⟩, rfl⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex2T, ex2TInv, Matrix.mul_apply, Fin.sum_univ_three, hsq]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex2T, ex2TInv, Matrix.mul_apply, Fin.sum_univ_three, hsq]

/-- Similarity relation `ex2T * ex2C ℝ * ex2T⁻¹ = ex2J ℝ`, with `ex2J ℝ` diagonal. -/
theorem example2_similarity :
    ex2T * ex2C ℝ * ex2T⁻¹ = ex2J ℝ ∧ (ex2J ℝ).IsDiag := by
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  have hTT : ex2T * ex2TInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex2T, ex2TInv, Matrix.mul_apply, Fin.sum_univ_three, hsq]
  refine ⟨?_, Matrix.isDiag_diagonal _⟩
  rw [Matrix.inv_eq_right_inv hTT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex2T, ex2C, ex2TInv, ex2J, Matrix.mul_apply, Fin.sum_univ_three, hsq]

/-- `ex2T ⊗ₖ 1` commutes with `prodBlockDiagonal (ex2StateMatrices ℝ)`. -/
theorem example2_commute :
    Commute (ex2T ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (prodBlockDiagonal (ex2StateMatrices ℝ)) := by
  rw [commute_kronecker_one_prodBlockDiagonal_iff]
  intro i j; fin_cases i <;> fin_cases j <;> simp [ex2T, ex2StateMatrices]

/-- Transformed input rows `ex2T.row i ᵥ* ex2D ℝ` are all nonzero. -/
theorem example2_row_vecMul_ne_zero (i : Fin 3) : ex2T.row i ᵥ* ex2D ℝ ≠ 0 := by
  intro h0
  fin_cases i
  · have h := congrFun h0 0
    simp [ex2T, ex2D, Matrix.vecMul, dotProduct] at h
  · have h := congrFun h0 1
    simp [ex2T, ex2D, Matrix.vecMul, dotProduct] at h
  · have h := congrFun h0 1
    simp [ex2T, ex2D, Matrix.vecMul, dotProduct] at h

private lemma ex2_map_states {K : Type*} [Ring K] (i : Fin 3) :
    (ex2StateMatrices ℤ i).map (algebraMap ℤ K) = ex2StateMatrices K i := by
  ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [ex2StateMatrices]

private lemma ex2_map_B {K : Type*} [Ring K] :
    (ex2B ℤ).map (algebraMap ℤ K) = ex2B K := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [ex2B]

private lemma ex2_map_H {K : Type*} [Ring K] :
    (ex2H ℤ).map (algebraMap ℤ K) = ex2H K := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [ex2H]

private lemma ex2_map_J {K : Type*} [Ring K] :
    (ex2J ℤ).map (algebraMap ℤ K) = ex2J K := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex2J]

private def ex2NodeCertR₀ : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c ↦
    if r = 0 then if c = 0 then 2 else if c = 1 then 0 else -1
    else if r = 1 then if c = 0 then -3 else if c = 1 then -2 else 3
    else if c = 0 then 1 else if c = 1 then 1 else -1

private def ex2NodeCertR₁ : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c ↦
    if r = 0 then if c = 0 then 0 else if c = 1 then 0 else 1
    else if r = 1 then if c = 0 then 0 else if c = 1 then 1 else 0
    else if c = 0 then 1 else if c = 1 then 0 else -1

private def ex2NodeCertR₂ : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c ↦
    if r = 0 then if c = 0 then 1 else if c = 1 then -1 else 0
    else if r = 1 then if c = 0 then -2 else if c = 1 then 1 else 2
    else if c = 0 then 1 else if c = 1 then 0 else -1

private def ex2NodeM (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  let A := ex2StateMatrices ℤ i + ex2J ℤ i i • ex2H ℤ
  Matrix.of fun r c ↦ ((A ^ c.val * ex2B ℤ) *ᵥ fun _ ↦ 1) r

private lemma ex2_node_cols (i : Fin 3) :
    ∀ c : Fin 3, (fun r ↦ ex2NodeM i r c) =
      ((ex2StateMatrices ℤ i + ex2J ℤ i i • ex2H ℤ) ^ c.val * ex2B ℤ) *ᵥ fun _ ↦ 1 := by
  intro c; rfl

private lemma ex2_node_mul₀ :
    ex2NodeM 0 * ex2NodeCertR₀ = (1 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by decide

private lemma ex2_node_mul₁ :
    ex2NodeM 1 * ex2NodeCertR₁ = (1 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by decide

private lemma ex2_node_mul₂ :
    ex2NodeM 2 * ex2NodeCertR₂ = (1 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by decide

/-- All three shifted node subsystems `(A₁ + H, B)`, `(A₂, B)`, and `(A₃ + H, B)` of `ex2*` are
controllable over `ℝ`. -/
theorem example2_nodes_isControllable (i : Fin 3) :
    IsControllable (ex2StateMatrices ℝ i + ex2J ℝ i i • ex2H ℝ) (ex2B ℝ) := by
  let f := algebraMap ℤ ℝ
  have hmap : (ex2StateMatrices ℤ i + ex2J ℤ i i • ex2H ℤ).map f =
      ex2StateMatrices ℝ i + ex2J ℝ i i • ex2H ℝ := by
    ext a b
    have h1 : f (ex2StateMatrices ℤ i a b) = ex2StateMatrices ℝ i a b :=
      congrFun (congrFun (ex2_map_states i) a) b
    have h2 : f (ex2J ℤ i i) = ex2J ℝ i i := congrFun (congrFun ex2_map_J i) i
    have h3 : f (ex2H ℤ a b) = ex2H ℝ a b := congrFun (congrFun ex2_map_H a) b
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul]
    rw [h1, h2, h3]
  rw [← hmap, ← ex2_map_B (K := ℝ)]
  fin_cases i
  · exact isControllable_map_of_int_certificate _ (ex2B ℤ) (ex2NodeM 0) ex2NodeCertR₀
      (fun c ↦ c.val) (fun _ _ ↦ 1) 1 (by decide) (ex2_node_cols 0) ex2_node_mul₀
  · exact isControllable_map_of_int_certificate _ (ex2B ℤ) (ex2NodeM 1) ex2NodeCertR₁
      (fun c ↦ c.val) (fun _ _ ↦ 1) 1 (by decide) (ex2_node_cols 1) ex2_node_mul₁
  · exact isControllable_map_of_int_certificate _ (ex2B ℤ) (ex2NodeM 2) ex2NodeCertR₂
      (fun c ↦ c.val) (fun _ _ ↦ 1) 1 (by decide) (ex2_node_cols 2) ex2_node_mul₂

/-- Common eigenvalue `1` of `A₁ + H` and `A₃ + H` for `ex2*` with left eigenvectors `[0, 1, -1]`
and `[0, 0, 1]`, and linear independence of `(e₁ T D) ⊗ (ξ₁ B)` and `(e₃ T D) ⊗ (ξ₃ B)`. -/
theorem example2_common_eigenvalue :
    IsLeftEigenpair (ex2StateMatrices ℝ 0 + ex2H ℝ) 1 ![0, 1, -1] ∧
    IsLeftEigenpair (ex2StateMatrices ℝ 2 + ex2H ℝ) 1 ![0, 0, 1] ∧
    LinearIndependent ℝ fun k : Fin 2 ↦
      if k = 0 then kroneckerVec (ex2T.row 0 ᵥ* ex2D ℝ) (![0, 1, -1] ᵥ* ex2B ℝ)
      else kroneckerVec (ex2T.row 2 ᵥ* ex2D ℝ) (![0, 0, 1] ᵥ* ex2B ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun h0 ↦ by have h := congrFun h0 1; simp at h, ?_⟩
    ext j; fin_cases j <;>
      simp [ex2StateMatrices, ex2H, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · refine ⟨fun h0 ↦ by have h := congrFun h0 2; simp at h, ?_⟩
    ext j; fin_cases j <;>
      simp [ex2StateMatrices, ex2H, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · have heq : (fun k : Fin 2 ↦
        if k = 0 then kroneckerVec (ex2T.row 0 ᵥ* ex2D ℝ) (![0, 1, -1] ᵥ* ex2B ℝ)
        else kroneckerVec (ex2T.row 2 ᵥ* ex2D ℝ) (![0, 0, 1] ᵥ* ex2B ℝ)) =
        fun k : Fin 2 ↦
          if k = 0 then
            kroneckerVec (fun i : Fin 3 ↦ if i = 0 then (-1 : ℝ) else 0) (fun _ : Fin 1 ↦ 1)
          else
            kroneckerVec (fun i : Fin 3 ↦ if i = 1 then Real.sqrt 2 else 0)
              (fun _ : Fin 1 ↦ 1) := by
      ext k ⟨i, a⟩
      fin_cases k <;> fin_cases i <;> fin_cases a <;>
        simp [ex2T, ex2D, ex2B, Matrix.vecMul, dotProduct, Matrix.vecHead, Matrix.vecTail]
    rw [heq]
    exact linearIndependent_pair_kronecker (by norm_num) (by positivity)

/-- Basis-free complexified condition `(3')` holds for all simultaneous left eigenvectors of the
3-node diagonalizable system `ex2*`. -/
theorem example2_basisFree_condition (σ : ℂ) (ξ : Fin 3 → Fin 3 → ℂ)
    (hξ : ∀ i : Fin 3,
      ξ i ᵥ* ((ex2StateMatrices ℝ i + ex2J ℝ i i • ex2H ℝ).map (algebraMap ℝ ℂ)) = σ • ξ i)
    (hsum : ∑ i : Fin 3,
      kroneckerVec ((ex2T.map (algebraMap ℝ ℂ)).row i ᵥ* (ex2D ℝ).map (algebraMap ℝ ℂ))
        (ξ i ᵥ* (ex2B ℝ).map (algebraMap ℝ ℂ)) = 0) :
    ∀ i : Fin 3, ξ i = 0 := by
  let f := algebraMap ℝ ℂ
  have hB0 : ξ 0 ᵥ* (ex2B ℝ).map f = 0 := by
    have h00 := congrFun hsum (0, 0)
    simp only [Finset.sum_apply, Fin.sum_univ_three, kroneckerVec_apply, Pi.zero_apply] at h00
    have hr0 : ((ex2T.map f).row 0 ᵥ* (ex2D ℝ).map f) 0 = 1 := by
      simp [ex2T, ex2D, Matrix.vecMul, dotProduct, Matrix.row_apply]
    have hr1 : ((ex2T.map f).row 1 ᵥ* (ex2D ℝ).map f) 0 = 0 := by
      simp [ex2T, ex2D, Matrix.vecMul, dotProduct, Matrix.row_apply]
    have hr2 : ((ex2T.map f).row 2 ᵥ* (ex2D ℝ).map f) 0 = 0 := by
      simp [ex2T, ex2D, Matrix.vecMul, dotProduct, Matrix.row_apply]
    rw [hr0, hr1, hr2, one_mul, zero_mul, zero_mul, add_zero, add_zero] at h00
    ext j; fin_cases j; exact h00
  have h0 : ξ 0 = 0 := by
    by_contra hne
    have hctrl0 : IsControllable ((ex2StateMatrices ℝ 0 + ex2J ℝ 0 0 • ex2H ℝ).map f)
        ((ex2B ℝ).map f) :=
      (isControllable_map_iff f _ _).mpr (example2_nodes_isControllable 0)
    exact isControllable_iff_forall_isLeftEigenpair.mp hctrl0 σ (ξ 0) ⟨hne, hξ 0⟩ hB0
  have h10 : ∑ i : Fin 3,
      ((ex2T.map f).row i ᵥ* (ex2D ℝ).map f) 1 * (ξ i ᵥ* (ex2B ℝ).map f) 0 = 0 := by
    have hpt := congrFun hsum (1, 0)
    simpa only [Finset.sum_apply, kroneckerVec_apply, Pi.zero_apply] using hpt
  have hr10 : ((ex2T.map f).row 0 ᵥ* (ex2D ℝ).map f) 1 = 0 := by
    simp [ex2T, ex2D, Matrix.vecMul, dotProduct, Matrix.row_apply]
  have hr11 : ((ex2T.map f).row 1 ᵥ* (ex2D ℝ).map f) 1 = -1 := by
    simp [ex2T, ex2D, Matrix.vecMul, dotProduct, Matrix.row_apply]
  have hr12 : ((ex2T.map f).row 2 ᵥ* (ex2D ℝ).map f) 1 = (Real.sqrt 2 : ℂ) := by
    simp [ex2T, ex2D, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.row_apply, f]
  rw [Fin.sum_univ_three, hr10, hr11, hr12, zero_mul, zero_add] at h10
  have hξ12 : -(ξ 1 ᵥ* (ex2B ℝ).map f) 0 + (Real.sqrt 2 : ℂ) * (ξ 2 ᵥ* (ex2B ℝ).map f) 0 = 0 := by
    simpa only [neg_one_mul] using h10
  have h1 : ξ 1 = 0 ∧ ξ 2 = 0 := by
    by_cases hσ0 : σ = 0
    · have h2eig := hξ 2
      have h20 := congrFun h2eig 0
      have h21 := congrFun h2eig 1
      have h22 := congrFun h2eig 2
      simp only [hσ0, zero_smul, ex2StateMatrices, ex2J, ex2H, Matrix.vecMul, dotProduct,
        Fin.sum_univ_three, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, Pi.zero_apply] at h20 h21 h22
      norm_num at h20 h21 h22
      have h2z : ξ 2 = 0 := by
        ext a; fin_cases a
        · exact h20
        · rw [h20, zero_add] at h21; exact h21
        · rw [h20, zero_add] at h21; rw [h21, zero_add] at h22; exact h22
      have hB1 : ξ 1 ᵥ* (ex2B ℝ).map f = 0 := by
        ext j; fin_cases j
        have h2B : (ξ 2 ᵥ* (ex2B ℝ).map f) 0 = 0 := by simp [h2z]
        rw [h2B, mul_zero, add_zero, neg_eq_zero] at hξ12
        exact hξ12
      have h1z : ξ 1 = 0 := by
        by_contra hne
        have hctrl1 : IsControllable ((ex2StateMatrices ℝ 1 + ex2J ℝ 1 1 • ex2H ℝ).map f)
            ((ex2B ℝ).map f) :=
          (isControllable_map_iff f _ _).mpr (example2_nodes_isControllable 1)
        exact isControllable_iff_forall_isLeftEigenpair.mp hctrl1 σ (ξ 1) ⟨hne, hξ 1⟩ hB1
      exact ⟨h1z, h2z⟩
    · have h1eig := hξ 1
      have h10' := congrFun h1eig 0
      have h11' := congrFun h1eig 1
      have h12' := congrFun h1eig 2
      simp only [ex2StateMatrices, ex2J, ex2H, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
        Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul] at h10' h11' h12'
      norm_num at h10' h11' h12'
      have hξ10 : ξ 1 0 = 0 := h10'.resolve_left hσ0
      have hξ11 : ξ 1 1 = 0 := by
        rw [hξ10] at h11'
        exact (mul_eq_zero.mp h11'.symm).resolve_left hσ0
      have hξ12' : ξ 1 2 = 0 := by
        rw [hξ11] at h12'
        exact (mul_eq_zero.mp h12'.symm).resolve_left hσ0
      have h1z : ξ 1 = 0 := by ext a; fin_cases a <;> assumption
      have hB2 : ξ 2 ᵥ* (ex2B ℝ).map f = 0 := by
        ext j; fin_cases j
        have h1B : (ξ 1 ᵥ* (ex2B ℝ).map f) 0 = 0 := by simp [h1z]
        rw [h1B, neg_zero, zero_add] at hξ12
        have hsqC : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        exact (mul_eq_zero.mp hξ12).resolve_left hsqC
      have h2z : ξ 2 = 0 := by
        by_contra hne
        have hctrl2 : IsControllable ((ex2StateMatrices ℝ 2 + ex2J ℝ 2 2 • ex2H ℝ).map f)
            ((ex2B ℝ).map f) :=
          (isControllable_map_iff f _ _).mpr (example2_nodes_isControllable 2)
        exact isControllable_iff_forall_isLeftEigenpair.mp hctrl2 σ (ξ 2) ⟨hne, hξ 2⟩ hB2
      exact ⟨h1z, h2z⟩
  intro i; fin_cases i
  · exact h0
  · exact h1.1
  · exact h1.2

/-- The composite 9-state diagonalizable heterogeneous system `ex2*` is controllable over `ℝ`,
proved directly via the real diagonalizable heterogeneous controllability theorem. -/
theorem example2_isControllable :
    IsControllable (networkStateMatrix (ex2StateMatrices ℝ) (ex2C ℝ) (ex2H ℝ))
      (networkInputMatrix (ex2D ℝ) (ex2B ℝ)) := by
  rw [isControllable_networkStateMatrix_iff_of_isDiag_real example2_T_isUnit example2_commute
    example2_similarity.1 example2_similarity.2]
  refine ⟨example2_row_vecMul_ne_zero, example2_nodes_isControllable,
    fun σ s hcard hspec b ↦ basisCond_of_basisFree
      (M := fun i ↦ (ex2StateMatrices ℝ i + ex2J ℝ i i • ex2H ℝ).map (algebraMap ℝ ℂ))
      (r := fun i ↦ (ex2T.map (algebraMap ℝ ℂ)).row i ᵥ* (ex2D ℝ).map (algebraMap ℝ ℂ))
      (B := (ex2B ℝ).map (algebraMap ℝ ℂ))
      example2_basisFree_condition σ s hcard hspec b⟩

end Example2

/-! ### 3. Example 3: Uncontrollability from a vanishing transformed input row -/

section Example3

/-- Shared node state matrix `A₀` for the 3-node homogeneous decoupled-row system. -/
def ex3A₀ (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun a b ↦ if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then 1 else 0

/-- Node input matrix `B = [[1], [1], [1]]` for the 3-node homogeneous decoupled-row system. -/
def ex3B (R : Type*) [One R] : Matrix (Fin 3) (Fin 1) R :=
  Matrix.of fun _ _ ↦ 1

/-- Inner coupling matrix `H = I₃` for the 3-node homogeneous decoupled-row system. -/
def ex3H (R : Type*) [DecidableEq (Fin 3)] [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R := 1

/-- Network topology matrix `C` for the 3-node homogeneous decoupled-row system. -/
def ex3C (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) then 1 else 0

/-- External control channel matrix `D = diag(0, 1, 0)` for the 3-node homogeneous decoupled-row
system. -/
def ex3D (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

/-- Diagonalizing similarity matrix `T` for the 3-node homogeneous decoupled-row system. -/
noncomputable def ex3T : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 0 ∧ j = 2 then -1
    else if i = 1 ∧ (j = 0 ∨ j = 2) then Real.sqrt 3 / 2
    else if i = 2 ∧ j = 0 then -(Real.sqrt 3 / 2)
    else if i = 2 ∧ j = 2 then Real.sqrt 3 / 2
    else 0

private noncomputable def ex3TInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then (Real.sqrt 3)⁻¹
    else if i = 0 ∧ j = 2 then -(Real.sqrt 3)⁻¹
    else if i = 1 ∧ j = 0 then 1
    else if i = 1 ∧ (j = 1 ∨ j = 2) then (Real.sqrt 3)⁻¹
    else if i = 2 ∧ (j = 1 ∨ j = 2) then (Real.sqrt 3)⁻¹
    else 0

/-- Diagonal JCF matrix `J = diag(0, 1, -1)` for `ex3C`. -/
def ex3J (R : Type*) [Zero R] [One R] [Neg R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then 0 else if i = 1 then 1 else -1

/-- `ex3T` is invertible over `ℝ`. -/
theorem example3_T_isUnit : IsUnit ex3T := by
  refine ⟨⟨ex3T, ex3TInv, ?_, ?_⟩, rfl⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex3T, ex3TInv, Matrix.mul_apply, Fin.sum_univ_three,
        div_eq_mul_inv, mul_comm, mul_left_comm] <;> ring_nf
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex3T, ex3TInv, Matrix.mul_apply, Fin.sum_univ_three,
        div_eq_mul_inv, mul_comm] <;> ring_nf

/-- Similarity relation `ex3T * ex3C ℝ * ex3T⁻¹ = ex3J ℝ`, with `ex3J ℝ` diagonal. -/
theorem example3_similarity :
    ex3T * ex3C ℝ * ex3T⁻¹ = ex3J ℝ ∧ (ex3J ℝ).IsDiag := by
  have hTT : ex3T * ex3TInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex3T, ex3TInv, Matrix.mul_apply, Fin.sum_univ_three,
        div_eq_mul_inv, mul_comm, mul_left_comm] <;> ring_nf
  refine ⟨?_, Matrix.isDiag_diagonal _⟩
  rw [Matrix.inv_eq_right_inv hTT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex3T, ex3C, ex3TInv, ex3J, Matrix.mul_apply, Fin.sum_univ_three,
      div_eq_mul_inv, mul_comm, mul_left_comm] <;> ring_nf

/-- Row `1` (`e₂` in 1-based indexing) of `ex3T` satisfies `ex3T.row 1 ᵥ* ex3D ℝ = 0`. -/
theorem example3_row_one_vecMul_eq_zero : ex3T.row 1 ᵥ* ex3D ℝ = 0 := by
  ext j; fin_cases j <;> simp [ex3T, ex3D, Matrix.vecMul, dotProduct]

/-- The composite 9-state homogeneous system `ex3*` is uncontrollable over `ℝ`, derived directly
from the decoupled transformed input-row criterion. -/
theorem example3_not_isControllable :
    ¬ IsControllable (networkStateMatrix (fun _ : Fin 3 ↦ ex3A₀ ℝ) (ex3C ℝ) (ex3H ℝ))
      (networkInputMatrix (ex3D ℝ) (ex3B ℝ)) :=
  not_isControllable_networkStateMatrix_of_row_vecMul_eq_zero_of_isDiag_real
    example3_T_isUnit (commute_kronecker_one_prodBlockDiagonal_const ex3T (ex3A₀ ℝ))
    example3_similarity.1 example3_similarity.2 example3_row_one_vecMul_eq_zero

end Example3

/-! ### 4. Example 4 and common-eigenvalue discrepancy -/

section Example4

/-- Shared node matrix `A₀ = [[1, 1], [0, 1]]` for the 2-node homogeneous common-eigenvalue
system. -/
def ex4A₀ (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b ↦ if (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) then 1 else 0

/-- Node input matrix `B = [[0], [1]]` for the 2-node homogeneous common-eigenvalue system. -/
def ex4B (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 1) R :=
  Matrix.of fun a _ ↦ if a = 1 then 1 else 0

/-- Inner coupling matrix `H = [[1, 0], [0, 0]]` for the 2-node homogeneous common-eigenvalue
system. -/
def ex4H (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b ↦ if a = 0 ∧ b = 0 then 1 else 0

/-- Network topology matrix `C = [[0, 1], [1, 0]]` for the 2-node homogeneous common-eigenvalue
system. -/
def ex4C (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

/-- External control channel matrix `D = diag(1, 0)` for the 2-node homogeneous common-eigenvalue
system. -/
def ex4D (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Diagonalizing similarity matrix `T = [[-1, 1], [1, 1]]` for the 2-node homogeneous
common-eigenvalue system. -/
def ex4T (R : Type*) [One R] [Neg R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 1

private noncomputable def ex4TInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -(1 / 2) else 1 / 2

/-- Diagonal JCF matrix `J = diag(-1, 1)` for `ex4C`. -/
def ex4J (R : Type*) [Zero R] [One R] [Neg R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then -1 else 1

/-- `ex4T ℝ` is invertible. -/
theorem example4_T_isUnit : IsUnit (ex4T ℝ) := by
  refine ⟨⟨ex4T ℝ, ex4TInv, ?_, ?_⟩, rfl⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4T, ex4TInv, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Similarity relation `ex4T ℝ * ex4C ℝ * (ex4T ℝ)⁻¹ = ex4J ℝ`, with `ex4J ℝ` diagonal. -/
theorem example4_similarity :
    ex4T ℝ * ex4C ℝ * (ex4T ℝ)⁻¹ = ex4J ℝ ∧ (ex4J ℝ).IsDiag := by
  have hTT : ex4T ℝ * ex4TInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4T, ex4TInv, Matrix.mul_apply, Fin.sum_univ_two]; ring
  refine ⟨?_, Matrix.isDiag_diagonal _⟩
  rw [Matrix.inv_eq_right_inv hTT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex4T, ex4C, ex4TInv, ex4J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Transformed input rows `(ex4T ℝ).row i ᵥ* ex4D ℝ` are nonzero for `i = 0, 1`. -/
theorem example4_row_vecMul_ne_zero (i : Fin 2) : (ex4T ℝ).row i ᵥ* ex4D ℝ ≠ 0 := by
  intro h0
  have h := congrFun h0 0
  fin_cases i <;> simp [ex4T, ex4D, Matrix.vecMul, dotProduct] at h

private lemma ex4_map_A₀ : (ex4A₀ ℤ).map (algebraMap ℤ ℝ) = ex4A₀ ℝ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [ex4A₀]

private lemma ex4_map_B : (ex4B ℤ).map (algebraMap ℤ ℝ) = ex4B ℝ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [ex4B]

private lemma ex4_map_H : (ex4H ℤ).map (algebraMap ℤ ℝ) = ex4H ℝ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [ex4H]

private lemma ex4_map_J : (ex4J ℤ).map (algebraMap ℤ ℝ) = ex4J ℝ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex4J]

private def ex4NodeM (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ :=
  let A := ex4A₀ ℤ + ex4J ℤ i i • ex4H ℤ
  Matrix.of fun r c ↦ ((A ^ c.val * ex4B ℤ) *ᵥ fun _ ↦ 1) r

private def ex4NodeR : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun r c ↦
    if r = 0 ∧ c = 0 then -1
    else if r = 1 ∧ c = 1 then 0
    else 1

private lemma ex4_node_cols (i : Fin 2) :
    ∀ c : Fin 2, (fun r ↦ ex4NodeM i r c) =
      ((ex4A₀ ℤ + ex4J ℤ i i • ex4H ℤ) ^ c.val * ex4B ℤ) *ᵥ fun _ ↦ 1 := by
  intro c; rfl

private lemma ex4_node_mul₀ :
    ex4NodeM 0 * ex4NodeR = (1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide

private lemma ex4_node_mul₁ :
    ex4NodeM 1 * ex4NodeR = (1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide

/-- Both shifted subsystems `(A₀ - H, B)` and `(A₀ + H, B)` of `ex4*` are controllable over `ℝ`.
-/
theorem example4_nodes_isControllable (i : Fin 2) :
    IsControllable (ex4A₀ ℝ + ex4J ℝ i i • ex4H ℝ) (ex4B ℝ) := by
  let f := algebraMap ℤ ℝ
  have hmap : (ex4A₀ ℤ + ex4J ℤ i i • ex4H ℤ).map f =
      ex4A₀ ℝ + ex4J ℝ i i • ex4H ℝ := by
    ext a b
    have h1 : f (ex4A₀ ℤ a b) = ex4A₀ ℝ a b := congrFun (congrFun ex4_map_A₀ a) b
    have h2 : f (ex4J ℤ i i) = ex4J ℝ i i := congrFun (congrFun ex4_map_J i) i
    have h3 : f (ex4H ℤ a b) = ex4H ℝ a b := congrFun (congrFun ex4_map_H a) b
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul]
    rw [h1, h2, h3]
  rw [← hmap, ← ex4_map_B]
  fin_cases i
  · exact isControllable_map_of_int_certificate _ (ex4B ℤ) (ex4NodeM 0) ex4NodeR
      (fun c ↦ c.val) (fun _ _ ↦ 1) 1 (by decide) (ex4_node_cols 0) ex4_node_mul₀
  · exact isControllable_map_of_int_certificate _ (ex4B ℤ) (ex4NodeM 1) ex4NodeR
      (fun c ↦ c.val) (fun _ _ ↦ 1) 1 (by decide) (ex4_node_cols 1) ex4_node_mul₁

/-- **Common-eigenvalue uncontrollability witness on `ex4*`**: `σ = 1` is a common eigenvalue of
`A₀ - H` and `A₀ + H` with shared left eigenvector `ξ = ![0, 1]`, the resulting vectors
`(e₁ T D) ⊗ (ξ B)` and `(e₂ T D) ⊗ (ξ B)` sum to `0` (so they are linearly dependent), and the
composite 4-state networked system is uncontrollable (witnessed by left eigenpair
`(1, Pi.single (1, 1) 1)` of `F`). -/
theorem example4_erratum_common_eigenvalue_and_uncontrollable :
    (IsLeftEigenpair (ex4A₀ ℝ + ex4J ℝ 0 0 • ex4H ℝ) 1 ![0, 1] ∧
      IsLeftEigenpair (ex4A₀ ℝ + ex4J ℝ 1 1 • ex4H ℝ) 1 ![0, 1] ∧
      (1 : ℝ) ∈ spectrum ℝ (ex4A₀ ℝ + ex4J ℝ 0 0 • ex4H ℝ) ∧
      (1 : ℝ) ∈ spectrum ℝ (ex4A₀ ℝ + ex4J ℝ 1 1 • ex4H ℝ)) ∧
    (∑ i : Fin 2, kroneckerVec ((ex4T ℝ).row i ᵥ* ex4D ℝ) (![0, 1] ᵥ* ex4B ℝ) = 0) ∧
    ¬ IsControllable (networkStateMatrix (fun _ : Fin 2 ↦ ex4A₀ ℝ) (ex4C ℝ) (ex4H ℝ))
      (networkInputMatrix (ex4D ℝ) (ex4B ℝ)) := by
  have heig0 : IsLeftEigenpair (ex4A₀ ℝ + ex4J ℝ 0 0 • ex4H ℝ) 1 ![0, 1] := by
    refine ⟨fun h0 ↦ by have h := congrFun h0 1; simp at h, ?_⟩
    ext j; fin_cases j <;>
      simp [ex4A₀, ex4J, ex4H, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have heig1 : IsLeftEigenpair (ex4A₀ ℝ + ex4J ℝ 1 1 • ex4H ℝ) 1 ![0, 1] := by
    refine ⟨fun h0 ↦ by have h := congrFun h0 1; simp at h, ?_⟩
    ext j; fin_cases j <;>
      simp [ex4A₀, ex4J, ex4H, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hsum : ∑ i : Fin 2,
      kroneckerVec ((ex4T ℝ).row i ᵥ* ex4D ℝ) (![0, 1] ᵥ* ex4B ℝ) = 0 := by
    ext ⟨i, a⟩
    fin_cases i <;> fin_cases a <;>
      simp [Fin.sum_univ_two, kroneckerVec_apply, ex4T, ex4D, ex4B, Matrix.vecMul, dotProduct]
  refine ⟨⟨heig0, heig1, ?_, ?_⟩, hsum, ?_⟩
  · exact mem_spectrum_iff_exists_isLeftEigenpair.mpr ⟨_, heig0⟩
  · exact mem_spectrum_iff_exists_isLeftEigenpair.mpr ⟨_, heig1⟩
  · intro hctrl
    let v : Fin 2 × Fin 2 → ℂ := Pi.single (1, 1) (1 : ℂ)
    have hv_eig : IsLeftEigenpair
        ((networkStateMatrix (fun _ : Fin 2 ↦ ex4A₀ ℝ) (ex4C ℝ) (ex4H ℝ)).map (algebraMap ℝ ℂ))
        1 v := by
      refine ⟨fun h0 ↦ by have h := congrFun h0 (1, 1); simp [v] at h, ?_⟩
      ext ⟨i, a⟩
      fin_cases i <;> fin_cases a <;>
        simp [v, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          ex4A₀, ex4C, ex4H]
    have hvG : v ᵥ* ((networkInputMatrix (ex4D ℝ) (ex4B ℝ)).map (algebraMap ℝ ℂ)) = 0 := by
      ext ⟨j, c⟩
      fin_cases j <;> fin_cases c <;>
        simp [v, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          ex4D, ex4B]
    exact isControllable_real_iff_forall_isLeftEigenpair.mp hctrl 1 v hv_eig hvG

end Example4

/-! ### 5. Corollary 2 proof equivalence discrepancy -/

section HaoProofDiscrepancy

/-- **Non-equivalence of rowwise `T.row i ᵥ* D ≠ 0` and `(C, D)` controllability**:
diagonalizability `T * C * T⁻¹ = Matrix.diagonal lam` together with `∀ i, T.row i ᵥ* D ≠ 0` does
not imply that `(C, D)` is controllable when `C` has repeated eigenvalues (`C = I₂`,
`T = [[1, 1], [1, -1]]`, `D = diag(1, 0)`). -/
theorem hao_corollary_diag_equivalence_counterexample :
    ∃ (C T D : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      IsUnit T ∧
      T * C * T⁻¹ = Matrix.diagonal lam ∧
      (∀ i : Fin 2, T.row i ᵥ* D ≠ 0) ∧
      ¬ IsControllable C D := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  let Tinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(1 / 2) else 1 / 2
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let lam : Fin 2 → ℝ := fun _ ↦ 1
  have hTT : T * Tinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, Tinv, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hTinvT : Tinv * T = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, Tinv, Matrix.mul_apply, Fin.sum_univ_two]; ring
  refine ⟨C, T, D, lam, ⟨⟨T, Tinv, hTT, hTinvT⟩, rfl⟩, ?_, ?_, ?_⟩
  · rw [Matrix.mul_one, Matrix.inv_eq_right_inv hTT, hTT]
    ext i j; fin_cases i <;> fin_cases j <;> simp [lam]
  · intro i h0
    have h := congrFun h0 0
    fin_cases i <;> simp [T, D, Matrix.vecMul, dotProduct] at h
  · intro hctrl
    let v : Fin 2 → ℂ := Pi.single 1 (1 : ℂ)
    have hv : IsLeftEigenpair (C.map (algebraMap ℝ ℂ)) 1 v := by
      refine ⟨fun h0 ↦ by have h := congrFun h0 1; simp [v] at h, ?_⟩
      ext j; fin_cases j <;> simp [v, C]
    have hvD : v ᵥ* (D.map (algebraMap ℝ ℂ)) = 0 := by
      ext j; fin_cases j <;>
        simp [v, D, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact isControllable_real_iff_forall_isLeftEigenpair.mp hctrl 1 v hv hvD

end HaoProofDiscrepancy

end Papers.arxiv_2012_10665
