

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

/-!
# Controllability of Heterogeneous Networked Systems over Special Topologies

This module formalizes Section 4.2 (Controllability in Special Network Topologies) of Abhijith
Ajayakumar and Raju K. George, *Controllability of LTI Networked Systems with Heterogeneous
Dynamics* (`arXiv:2012.10665v2`), establishing necessary and non-necessary node-level
controllability results when the network topology graph has source or sink nodes:

* **No incoming edges (`not_isControllable_networkStateMatrix_of_row_eq_zero`)**:
  if a node `j` receives no incoming edges (row `j` of `C` is zero) and `(A j, B)` is
  uncontrollable over any commutative ring `R`, then the composite networked system `(F, G)` is
  uncontrollable.
* **No outgoing edges counterexample (`Papers.arxiv_2012_10665.example5_isControllable`,
  `Papers.arxiv_2012_10665.exists_isControllable_network_of_outgoing_zero_not_isControllable`)**:
  formalizing Remark 4.2 and Example 5, when a node `j` has no outgoing edges (column `j` of `C` is
  zero), controllability of `(A j, B)` is not necessary for controllability of `(F, G)`.
* **No outgoing edges with `ξ ᵥ* H = 0`
  (`Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_col_eq_zero_of_isAlgClosed`,
  `Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_col_eq_zero_real`)**: if a
  node `j` has no outgoing edges and every left eigenvector `ξ` of `A j` satisfies `ξ ᵥ* H = 0`,
  then uncontrollability of `(A j, B)` implies uncontrollability of `(F, G)`.

## Main declarations

* `Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_row_eq_zero`
* `Papers.arxiv_2012_10665.example5StateMatrices`, `Papers.arxiv_2012_10665.example5C`,
  `Papers.arxiv_2012_10665.example5H`, `Papers.arxiv_2012_10665.example5B`,
  `Papers.arxiv_2012_10665.example5D`
* `Papers.arxiv_2012_10665.example5_col_eq_zero`,
  `Papers.arxiv_2012_10665.example5_not_isControllable_node_two`,
  `Papers.arxiv_2012_10665.example5_isControllable`
* `Papers.arxiv_2012_10665.exists_isControllable_network_of_outgoing_zero_not_isControllable`
* `Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_col_eq_zero_of_isAlgClosed`
* `Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_col_eq_zero_real`

## Source correspondence

Corresponds to Section 4.2 (Controllability in Special Network Topologies):
* Theorem 4.4 (node with no incoming edges):
  `Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_row_eq_zero`.
* Remark 4.2 and Example 5 (node with no outgoing edges):
  `Papers.arxiv_2012_10665.example5_col_eq_zero`,
  `Papers.arxiv_2012_10665.example5_not_isControllable_node_two`,
  `Papers.arxiv_2012_10665.example5_isControllable`,
  `Papers.arxiv_2012_10665.exists_isControllable_network_of_outgoing_zero_not_isControllable`.
* Theorem 4.5 (node with no outgoing edges and `ξ H = 0`):
  `Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_col_eq_zero_of_isAlgClosed`,
  `Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_col_eq_zero_real`.
-/

@[expose] public section

open scoped Kronecker Matrix
open Matrix

namespace Papers.arxiv_2012_10665

/-! ### 1. Node with no incoming edges -/

section NoIncomingEdges

private lemma slice_pow_mul_networkInputMatrix_mem {R ι n m : Type*} [CommRing R]
    [DecidableEq ι] [Fintype ι] [DecidableEq n] [Fintype n] [Fintype m]
    {A : ι → Matrix n n R} {C : Matrix ι ι R} (H : Matrix n n R)
    (D : Matrix ι ι R) (B : Matrix n m R) {j : ι} (hrow : ∀ k : ι, C j k = 0)
    (k : ℕ) (U : ι × m → R) :
    (fun a ↦ ((networkStateMatrix A C H ^ k * networkInputMatrix D B) *ᵥ U) (j, a)) ∈
      reachableSubmodule (A j) B := by
  have hstep : ∀ X : ι × n → R,
      (fun a ↦ (networkStateMatrix A C H *ᵥ X) (j, a)) = A j *ᵥ (fun b ↦ X (j, b)) := by
    intro X
    ext a
    rw [networkStateMatrix_mulVec_apply]
    simp [hrow]
  induction k generalizing U with
  | zero =>
    have heq : (fun a ↦ (networkInputMatrix D B *ᵥ U) (j, a)) =
        B *ᵥ ∑ r : ι, D j r • (fun c ↦ U (r, c)) := by
      ext a
      rw [networkInputMatrix_mulVec_apply, Finset.sum_apply, mulVec_sum]
      simp [mulVec_smul]
    simpa [heq] using mulVec_mem_reachableSubmodule (A j) B (∑ r : ι, D j r • fun c ↦ U (r, c))
  | succ k ih =>
    have hmul : (fun a ↦
        ((networkStateMatrix A C H ^ (k + 1) * networkInputMatrix D B) *ᵥ U) (j, a)) =
        A j *ᵥ (fun b ↦
          ((networkStateMatrix A C H ^ k * networkInputMatrix D B) *ᵥ U) (j, b)) := by
      rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec, hstep]
    rw [hmul]
    exact map_mulVecLin_reachableSubmodule_le (A j) B ⟨_, ih U, rfl⟩

/-- **No incoming edges necessity theorem**: over any commutative ring `R`, if some node `j`
receives no incoming edges (`∀ k, C j k = 0`) and `(A j, B)` is not controllable, then the
networked system `(networkStateMatrix A C H, networkInputMatrix D B)` is not controllable. -/
theorem not_isControllable_networkStateMatrix_of_row_eq_zero {R ι n m : Type*} [CommRing R]
    [DecidableEq ι] [Fintype ι] [DecidableEq n] [Fintype n] [Fintype m]
    {A : ι → Matrix n n R} {C : Matrix ι ι R} {H : Matrix n n R}
    {D : Matrix ι ι R} {B : Matrix n m R} {j : ι}
    (hrow : ∀ k : ι, C j k = 0) (hun : ¬ IsControllable (A j) B) :
    ¬ IsControllable (networkStateMatrix A C H) (networkInputMatrix D B) := by
  intro hctrl
  apply hun
  rw [isControllable_iff, Submodule.eq_top_iff'] at hctrl ⊢
  intro y
  let Y : ι × n → R := fun p ↦ if p.1 = j then y p.2 else 0
  obtain ⟨N, u, hu⟩ := mem_reachableSubmodule_iff_exists_control.mp (hctrl Y)
  rw [controlTrajectory_eq_pow_add_sum, mulVec_zero, zero_add] at hu
  have hy : y = ∑ k ∈ Finset.range N, fun a ↦
      ((networkStateMatrix A C H ^ (N - 1 - k) * networkInputMatrix D B) *ᵥ u k) (j, a) := by
    ext a
    have hYa := congrFun hu (j, a)
    simp only [Y, ↓reduceIte, Finset.sum_apply] at hYa ⊢
    exact hYa.symm
  rw [hy]
  exact Submodule.sum_mem _ fun k _ ↦ slice_pow_mul_networkInputMatrix_mem H D B hrow _ (u k)

end NoIncomingEdges

/-! ### 2. Example 5 and non-necessity for nodes without outgoing edges -/

section Example5

/-- Node state matrices `A₁` and `A₂` for the `Fin 2 × Fin 2` non-outgoing-edge system over any
scalar type `R` supporting numerals `0, 1, 2, 3`. -/
def example5StateMatrices (R : Type*) [Zero R] [One R] [OfNat R 2] [OfNat R 3] :
    Fin 2 → Matrix (Fin 2) (Fin 2) R := fun i ↦
  if i = 0 then Matrix.of fun a b ↦
    if a = 0 ∧ b = 0 then 1
    else if a = 0 ∧ b = 1 then 2
    else if a = 1 ∧ b = 0 then 1
    else 3
  else Matrix.of fun a _ ↦ if a = 0 then 1 else 0

/-- Network topology matrix `C` for the non-outgoing-edge example: only edge `(0 → 1)` has
nonzero weight `1`, so node `1` (second node) has no outgoing edges. -/
def example5C (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Inner coupling matrix `H = [[0, 1], [1, 0]]` for the non-outgoing-edge example. -/
def example5H (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b ↦ if a ≠ b then 1 else 0

/-- Node input matrix `B = [[1], [0]]` for the non-outgoing-edge example. -/
def example5B (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 1) R :=
  Matrix.of fun a _ ↦ if a = 0 then 1 else 0

/-- External control channel matrix `D = I₂` for the non-outgoing-edge example. -/
def example5D (R : Type*) [DecidableEq (Fin 2)] [Zero R] [One R] :
    Matrix (Fin 2) (Fin 2) R := 1

private lemma example5StateMatrices_map {K : Type*} [Ring K] (i : Fin 2) :
    (example5StateMatrices ℤ i).map (algebraMap ℤ K) = example5StateMatrices K i := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [example5StateMatrices]

private lemma example5C_map {K : Type*} [Ring K] :
    (example5C ℤ).map (algebraMap ℤ K) = example5C K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example5C]

private lemma example5H_map {K : Type*} [Ring K] :
    (example5H ℤ).map (algebraMap ℤ K) = example5H K := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [example5H]

private lemma example5B_map {K : Type*} [Ring K] :
    (example5B ℤ).map (algebraMap ℤ K) = example5B K := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [example5B]

private lemma example5D_map {K : Type*} [Ring K] :
    (example5D ℤ).map (algebraMap ℤ K) = example5D K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example5D]

/-- Node `1` (`2` in 1-based indexing) has no outgoing edges in `example5C`. -/
theorem example5_col_eq_zero (R : Type*) [Zero R] [One R] (i : Fin 2) :
    example5C R i 1 = 0 := by
  fin_cases i <;> simp [example5C]

/-- The isolated subsystem `(example5StateMatrices K 1, example5B K)` is uncontrollable over any
field `K`. -/
theorem example5_not_isControllable_node_two (K : Type*) [Field K] :
    ¬ IsControllable (example5StateMatrices K 1) (example5B K) := by
  intro hc
  have h1 := mem_reachableSubmodule_iff_exists_control.mp
    (Submodule.eq_top_iff'.mp (isControllable_iff.mp hc) (Pi.single 1 (1 : K)))
  rcases h1 with ⟨N, u, hu⟩
  rw [controlTrajectory_eq_pow_add_sum, mulVec_zero, zero_add] at hu
  have hrow1 : ∀ (k : ℕ) (v : Fin 1 → K),
      ((example5StateMatrices K 1 ^ k * example5B K) *ᵥ v) 1 = 0 := by
    intro k v
    cases k with
    | zero =>
      simp [example5B, Matrix.mulVec, dotProduct]
    | succ k =>
      have hpow0 : ∀ b : Fin 2, (example5StateMatrices K 1 ^ (k + 1)) 1 b = 0 := by
        intro b
        rw [pow_succ']
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        have hz0 : example5StateMatrices K 1 1 0 = 0 := by simp [example5StateMatrices]
        have hz1 : example5StateMatrices K 1 1 1 = 0 := by simp [example5StateMatrices]
        rw [hz0, hz1]
        ring
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, hpow0]
  have heq := congrFun hu 1
  simp only [Pi.single_apply, ↓reduceIte, Finset.sum_apply] at heq
  have hsum0 : ∑ k ∈ Finset.range N,
      ((example5StateMatrices K 1 ^ (N - 1 - k) * example5B K) *ᵥ u k) 1 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hrow1 _ _
  rw [hsum0] at heq
  exact zero_ne_one heq

private def ex5Fℤ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  networkStateMatrix (example5StateMatrices ℤ) (example5C ℤ) (example5H ℤ)

private def ex5Gℤ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 1) ℤ :=
  networkInputMatrix (example5D ℤ) (example5B ℤ)

private def ex5K : Fin 2 × Fin 2 → ℕ
  | (0, 0) => 0
  | (0, 1) => 0
  | (1, 0) => 1
  | (1, 1) => 2

private def ex5Vℤ : Fin 2 × Fin 2 → Fin 2 × Fin 1 → ℤ
  | (0, 0) => fun q ↦ if q = (0, 0) then 1 else 0
  | (0, 1) => fun q ↦ if q = (1, 0) then 1 else 0
  | (1, 0) => fun q ↦ if q = (0, 0) then 1 else 0
  | (1, 1) => fun q ↦ if q = (0, 0) then 1 else 0

private def ex5Mℤ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun r c ↦ ((ex5Fℤ ^ ex5K c * ex5Gℤ) *ᵥ ex5Vℤ c) r

private def ex5Rℤ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun r c ↦
    if r = (0, 0) then
      if c = (0, 0) then 3 else if c = (0, 1) then -2 else if c = (1, 0) then 0 else -1
    else if r = (0, 1) then
      if c = (0, 0) then 0 else if c = (0, 1) then -2 else if c = (1, 0) then 3 else 2
    else if r = (1, 0) then
      if c = (0, 0) then 0 else if c = (0, 1) then -1 else if c = (1, 0) then 0 else 4
    else
      if c = (0, 0) then 0 else if c = (0, 1) then 1 else if c = (1, 0) then 0 else -1

private lemma ex5_cols :
    ∀ c : Fin 2 × Fin 2, (fun r ↦ ex5Mℤ r c) = (ex5Fℤ ^ ex5K c * ex5Gℤ) *ᵥ ex5Vℤ c := by
  decide

private lemma ex5_mul_rightInv :
    ex5Mℤ * ex5Rℤ = (3 : ℤ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) := by
  decide

/-- The coupled `Fin 2 × Fin 2` sink-node counterexample network `example5*` is controllable over
every field `K` of characteristic zero, despite node `1` having no outgoing edges and
`(example5StateMatrices K 1, example5B K)` being uncontrollable. -/
theorem example5_isControllable (K : Type*) [Field K] [CharZero K] :
    IsControllable
      (networkStateMatrix (example5StateMatrices K) (example5C K) (example5H K))
      (networkInputMatrix (example5D K) (example5B K)) := by
  let f := algebraMap ℤ K
  have hF : ex5Fℤ.map f =
      networkStateMatrix (example5StateMatrices K) (example5C K) (example5H K) := by
    rw [ex5Fℤ, networkStateMatrix_map f (map_zero f) (map_add f) (map_mul f),
      example5C_map, example5H_map]
    congr 1
    funext i
    exact example5StateMatrices_map i
  have hG : ex5Gℤ.map f = networkInputMatrix (example5D K) (example5B K) := by
    rw [ex5Gℤ, networkInputMatrix_map f, example5D_map, example5B_map]
  rw [← hF, ← hG]
  exact isControllable_map_of_int_certificate ex5Fℤ ex5Gℤ ex5Mℤ ex5Rℤ ex5K ex5Vℤ 3
    (by decide) ex5_cols ex5_mul_rightInv

/-- **Non-necessity for nodes without outgoing edges**: there exists a real networked LTI system in
which node `j` has no outgoing edges (`∀ i, C i j = 0`) and `(A j, B)` is uncontrollable, yet the
overall networked system `(networkStateMatrix A C H, networkInputMatrix D B)` is controllable. -/
theorem exists_isControllable_network_of_outgoing_zero_not_isControllable :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (H : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)
      (B : Matrix (Fin 2) (Fin 1) ℝ) (j : Fin 2),
      (∀ i : Fin 2, C i j = 0) ∧ ¬ IsControllable (A j) B ∧
        IsControllable (networkStateMatrix A C H) (networkInputMatrix D B) :=
  ⟨example5StateMatrices ℝ, example5C ℝ, example5H ℝ, example5D ℝ, example5B ℝ, 1,
    example5_col_eq_zero ℝ, example5_not_isControllable_node_two ℝ, example5_isControllable ℝ⟩

end Example5

/-! ### 3. Node with no outgoing edges under `ξ ᵥ* H = 0` -/

section NoOutgoingEdges

/-- **No outgoing edges necessity theorem (algebraically closed fields)**: if some node `j` has no
outgoing edges (`∀ i, C i j = 0`), every left eigenvector `ξ` of `A j` satisfies `ξ ᵥ* H = 0`,
and `(A j, B)` is uncontrollable, then `(networkStateMatrix A C H, networkInputMatrix D B)` is
uncontrollable. -/
theorem not_isControllable_networkStateMatrix_of_col_eq_zero_of_isAlgClosed
    {K ι n m : Type*} [Field K] [IsAlgClosed K] [DecidableEq ι] [Fintype ι]
    [DecidableEq n] [Fintype n] [Fintype m]
    {A : ι → Matrix n n K} {C : Matrix ι ι K} {H : Matrix n n K}
    {D : Matrix ι ι K} {B : Matrix n m K} {j : ι}
    (hcol : ∀ i : ι, C i j = 0)
    (hannih : ∀ (μ : K) (ξ : n → K), IsLeftEigenpair (A j) μ ξ → ξ ᵥ* H = 0)
    (hun : ¬ IsControllable (A j) B) :
    ¬ IsControllable (networkStateMatrix A C H) (networkInputMatrix D B) := by
  have hnot := mt (isControllable_iff_forall_isLeftEigenpair (A := A j) (B := B)).mpr hun
  push Not at hnot
  rcases hnot with ⟨μ, ξ, hξ, hξB⟩
  have hξH : ξ ᵥ* H = 0 := hannih μ ξ hξ
  have hAj : A j + C j j • H = A j := by simp [hcol j]
  have hF_eig : IsLeftEigenpair (networkStateMatrix A C H) μ
      (kroneckerVec (Pi.single j (1 : K)) ξ) := by
    refine isLeftEigenpair_kroneckerVec_single_of_add_kronecker ?_ (fun _ _ ↦ Or.inr hξH)
    rwa [hAj]
  intro hctrl
  apply isControllable_iff_forall_isLeftEigenpair.mp hctrl μ _ hF_eig
  rw [networkInputMatrix_def, kroneckerVec_single_vecMul_kronecker, hξB, kroneckerVec_zero_right]

/-- **No outgoing edges necessity theorem (real systems)**: if some node `j` has no outgoing
edges (`∀ i, C i j = 0`), every complex left eigenvector `ξ` of `(A j).map (algebraMap ℝ ℂ)`
satisfies `ξ ᵥ* (H.map (algebraMap ℝ ℂ)) = 0`, and `(A j, B)` is uncontrollable over `ℝ`, then
the real networked system `(networkStateMatrix A C H, networkInputMatrix D B)` is uncontrollable. -/
theorem not_isControllable_networkStateMatrix_of_col_eq_zero_real
    {ι n m : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq n] [Fintype n] [Fintype m]
    {A : ι → Matrix n n ℝ} {C : Matrix ι ι ℝ} {H : Matrix n n ℝ}
    {D : Matrix ι ι ℝ} {B : Matrix n m ℝ} {j : ι}
    (hcol : ∀ i : ι, C i j = 0)
    (hannih : ∀ (μ : ℂ) (ξ : n → ℂ),
      IsLeftEigenpair ((A j).map (algebraMap ℝ ℂ)) μ ξ →
        ξ ᵥ* (H.map (algebraMap ℝ ℂ)) = 0)
    (hun : ¬ IsControllable (A j) B) :
    ¬ IsControllable (networkStateMatrix A C H) (networkInputMatrix D B) := by
  let f : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hhunC : ¬ IsControllable ((A j).map f) (B.map f) := by
    rwa [isControllable_map_iff f (A j) B]
  have hcolC : ∀ i : ι, (C.map f) i j = 0 := fun i ↦ by simp [hcol i]
  have hnotC := not_isControllable_networkStateMatrix_of_col_eq_zero_of_isAlgClosed
    (A := fun i ↦ (A i).map f) (C := C.map f) (H := H.map f) (D := D.map f) (B := B.map f)
    hcolC hannih hhunC
  intro hctrl
  apply hnotC
  rw [← networkStateMatrix_map f (map_zero f) (map_add f) (map_mul f),
    ← networkInputMatrix_map f]
  exact (isControllable_map_iff f _ _).mpr hctrl

end NoOutgoingEdges

end Papers.arxiv_2012_10665
