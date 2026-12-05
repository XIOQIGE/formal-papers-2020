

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

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Papers.arxiv_2012_10665.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Heterogeneous Networked LTI System Model and Controllability Invariance

This module formalizes Section 3 (Model formulation) of Abhijith Ajayakumar and Raju K. George,
*Controllability of LTI Networked Systems with Heterogeneous Dynamics* (`arXiv:2012.10665v2`),
defining the composite state and input matrices `Papers.arxiv_2012_10665.networkStateMatrix` and
`Papers.arxiv_2012_10665.networkInputMatrix` together with their flattened `Fin (N * n)` forms,
proving reindexing and conjugation invariance of controllability, establishing the exact
continuous-time ODE equivalence between the coupled node equations and the compact composite
equation, linking the model to variation of constants and the weighted continuous controllability
Gramian, and providing non-degenerate heterogeneous `Fin 2 × Fin 2` controllable and
uncontrollable witnesses.

## Main declarations

* **Composite system matrices**: `Papers.arxiv_2012_10665.networkStateMatrix`,
  `Papers.arxiv_2012_10665.networkInputMatrix`,
  `Papers.arxiv_2012_10665.networkStateMatrixFlat`,
  `Papers.arxiv_2012_10665.networkInputMatrixFlat`, together with `_def`, `@[simp]` `_apply`,
  `_map`, `_const`, and conjugation identities.
* **Controllability invariance and finite-column criterion**:
  `Papers.arxiv_2012_10665.isControllable_reindex_iff`,
  `Papers.arxiv_2012_10665.isControllable_conj_iff`,
  `Papers.arxiv_2012_10665.isControllable_networkFlat_iff`,
  `Papers.arxiv_2012_10665.controllabilityRank_reindex`,
  `Papers.arxiv_2012_10665.controllabilityRank_networkFlat_eq`,
  `Papers.arxiv_2012_10665.isControllable_of_col_mem_reachableSubmodule_of_mul_eq_smul_one`,
  `Papers.arxiv_2012_10665.isControllable_map_of_int_certificate`.
* **Coupled node ODE equivalence and Gramian bridge**:
  `Papers.arxiv_2012_10665.hasDerivAt_network_ode_iff`,
  `Papers.arxiv_2012_10665.hasDerivAt_network_diagonal_ode_iff`,
  `Papers.arxiv_2012_10665.eq_linearVariationOfConstants_network_of_hasDerivAt`,
  `Papers.arxiv_2012_10665.isControllable_network_iff_posDef_weightedControllabilityGramian`.
* **Intended-domain witnesses**:
  `Papers.arxiv_2012_10665.exists_controllable_heterogeneous_network_fin_two`.

## Source correspondence

Corresponds to Section 3 (Model formulation):
* Equation (3.1) (Coupled node state equations):
  `Papers.arxiv_2012_10665.hasDerivAt_network_diagonal_ode_iff`,
  `Papers.arxiv_2012_10665.hasDerivAt_network_ode_iff`.
* Equation (3.2) (Topology and external input channel matrices): `C : Matrix ι ι R`,
  `Matrix.diagonal d`.
* Equation (3.3) (Compact composite LTI form): `Papers.arxiv_2012_10665.networkStateMatrix`,
  `Papers.arxiv_2012_10665.networkInputMatrix`, `Papers.arxiv_2012_10665.networkStateMatrixFlat`,
  `Papers.arxiv_2012_10665.networkInputMatrixFlat`,
  `Papers.arxiv_2012_10665.isControllable_networkFlat_iff`,
  `Papers.arxiv_2012_10665.eq_linearVariationOfConstants_network_of_hasDerivAt`,
  `Papers.arxiv_2012_10665.isControllable_network_iff_posDef_weightedControllabilityGramian`.
* Equation (3.4) (Block formulas `F = A + C ⊗ H` and `G = D ⊗ B`):
  `Papers.arxiv_2012_10665.networkStateMatrix_def`,
  `Papers.arxiv_2012_10665.networkInputMatrix_def`,
  `Papers.arxiv_2012_10665.networkStateMatrix_const`.
-/

@[expose] public section

open scoped Kronecker Matrix
open Matrix

namespace Papers.arxiv_2012_10665

/-! ### 1. Composite networked state and input matrices -/

section NetworkMatrices

/-- The composite state matrix `F = prodBlockDiagonal A + C ⊗ₖ H` of a networked LTI system with
node dynamics `A : ι → Matrix n n R`, network coupling `C : Matrix ι ι R`, and inner coupling
`H : Matrix n n R`. -/
def networkStateMatrix {ι n R : Type*} [DecidableEq ι] [Zero R] [Add R] [Mul R]
    (A : ι → Matrix n n R) (C : Matrix ι ι R) (H : Matrix n n R) :
    Matrix (ι × n) (ι × n) R :=
  prodBlockDiagonal A + C ⊗ₖ H

/-- Definitional expansion of `networkStateMatrix`. -/
theorem networkStateMatrix_def {ι n R : Type*} [DecidableEq ι] [Zero R] [Add R] [Mul R]
    (A : ι → Matrix n n R) (C : Matrix ι ι R) (H : Matrix n n R) :
    networkStateMatrix A C H = prodBlockDiagonal A + C ⊗ₖ H := rfl

/-- Entrywise evaluation of `networkStateMatrix`. -/
@[simp, grind =]
theorem networkStateMatrix_apply {ι n R : Type*} [DecidableEq ι] [Zero R] [AddZeroClass R]
    [Mul R] (A : ι → Matrix n n R) (C : Matrix ι ι R) (H : Matrix n n R) (p q : ι × n) :
    networkStateMatrix A C H p q =
      (if p.1 = q.1 then A p.1 p.2 q.2 else 0) + C p.1 q.1 * H p.2 q.2 := by
  simp [networkStateMatrix]

/-- Entrywise transport of `networkStateMatrix` along a map preserving `0`, `+`, and `*`.
-/
theorem networkStateMatrix_map {ι n R S : Type*} [DecidableEq ι] [Zero R] [Add R] [Mul R]
    [Zero S] [Add S] [Mul S] (f : R → S) (hf0 : f 0 = 0)
    (hfadd : ∀ x y, f (x + y) = f x + f y) (hfmul : ∀ x y, f (x * y) = f x * f y)
    (A : ι → Matrix n n R) (C : Matrix ι ι R) (H : Matrix n n R) :
    (networkStateMatrix A C H).map f =
      networkStateMatrix (fun i ↦ (A i).map f) (C.map f) (H.map f) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij; simp [networkStateMatrix, hfadd, hfmul]
  · simp [networkStateMatrix, hij, hf0, hfadd, hfmul]

/-- For a homogeneous node family `fun _ ↦ A₀`, `networkStateMatrix` reduces to
`(1 ⊗ₖ A₀) + C ⊗ₖ H`. -/
theorem networkStateMatrix_const {ι n R : Type*} [DecidableEq ι] [NonAssocSemiring R]
    (A₀ : Matrix n n R) (C : Matrix ι ι R) (H : Matrix n n R) :
    networkStateMatrix (fun _ : ι ↦ A₀) C H = (1 : Matrix ι ι R) ⊗ₖ A₀ + C ⊗ₖ H := by
  rw [networkStateMatrix_def, prodBlockDiagonal_const]

/-- Conjugating `networkStateMatrix A C H` by `T ⊗ₖ 1` transforms `C` into `T * C * T⁻¹` whenever
`T` is invertible and `T ⊗ₖ 1` commutes with `prodBlockDiagonal A`. -/
theorem kronecker_one_mul_networkStateMatrix_mul_inv {ι n R : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq n] [Fintype n] [CommRing R] {T C : Matrix ι ι R}
    {A : ι → Matrix n n R} {H : Matrix n n R} (hT : IsUnit T)
    (hcomm : Commute (T ⊗ₖ (1 : Matrix n n R)) (prodBlockDiagonal A)) :
    (T ⊗ₖ (1 : Matrix n n R)) * networkStateMatrix A C H * (T ⊗ₖ (1 : Matrix n n R))⁻¹ =
      networkStateMatrix A (T * C * T⁻¹) H :=
  kronecker_one_mul_add_kronecker_mul_inv hT hcomm

/-- Blockwise right multiplication of `networkStateMatrix` on a product-indexed vector. -/
theorem networkStateMatrix_mulVec_apply {ι n R : Type*} [DecidableEq ι] [Fintype ι] [Fintype n]
    [CommSemiring R] (A : ι → Matrix n n R) (C : Matrix ι ι R) (H : Matrix n n R)
    (x : ι × n → R) (i : ι) (a : n) :
    (networkStateMatrix A C H *ᵥ x) (i, a) =
      (A i *ᵥ (fun b ↦ x (i, b)) + ∑ j : ι, C i j • (H *ᵥ fun b ↦ x (j, b))) a := by
  rw [networkStateMatrix_def, Matrix.add_mulVec, Pi.add_apply, prodBlockDiagonal_mulVec]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- The composite input matrix `G = D ⊗ₖ B` of a networked LTI system with external input channel
matrix `D : Matrix ι ι R` and node input matrix `B : Matrix n m R`. -/
def networkInputMatrix {ι n m R : Type*} [Mul R]
    (D : Matrix ι ι R) (B : Matrix n m R) : Matrix (ι × n) (ι × m) R :=
  D ⊗ₖ B

/-- Definitional expansion of `networkInputMatrix`. -/
theorem networkInputMatrix_def {ι n m R : Type*} [Mul R]
    (D : Matrix ι ι R) (B : Matrix n m R) :
    networkInputMatrix D B = D ⊗ₖ B := rfl

/-- Entrywise evaluation of `networkInputMatrix`. -/
@[simp, grind =]
theorem networkInputMatrix_apply {ι n m R : Type*} [Mul R]
    (D : Matrix ι ι R) (B : Matrix n m R) (p : ι × n) (q : ι × m) :
    networkInputMatrix D B p q = D p.1 q.1 * B p.2 q.2 := rfl

/-- Entrywise map along a multiplicative homomorphism commutes with `networkInputMatrix`. -/
theorem networkInputMatrix_map {ι n m R S F : Type*} [Mul R] [Mul S]
    [FunLike F R S] [MulHomClass F R S] (f : F) (D : Matrix ι ι R) (B : Matrix n m R) :
    (networkInputMatrix D B).map f = networkInputMatrix (D.map f) (B.map f) :=
  kronecker_map f D B

/-- Blockwise right multiplication of `networkInputMatrix` on a product-indexed vector. -/
theorem networkInputMatrix_mulVec_apply {ι n m R : Type*} [Fintype ι] [Fintype m]
    [CommSemiring R] (D : Matrix ι ι R) (B : Matrix n m R) (u : ι × m → R) (i : ι) (a : n) :
    (networkInputMatrix D B *ᵥ u) (i, a) =
      (∑ j : ι, D i j • (B *ᵥ fun c ↦ u (j, c))) a := by
  rw [networkInputMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- Blockwise right multiplication of `networkInputMatrix (Matrix.diagonal d) B` reduces to
diagonal scaling of each node input `B *ᵥ (fun c ↦ u (i, c))`. -/
theorem networkInputMatrix_diagonal_mulVec_apply {ι n m R : Type*} [DecidableEq ι] [Fintype ι]
    [Fintype m] [CommSemiring R] (d : ι → R) (B : Matrix n m R) (u : ι × m → R)
    (i : ι) (a : n) :
    (networkInputMatrix (Matrix.diagonal d) B *ᵥ u) (i, a) =
      (d i • (B *ᵥ fun c ↦ u (i, c))) a := by
  rw [networkInputMatrix_mulVec_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Conjugating `networkInputMatrix D B` on the left by `T ⊗ₖ 1` produces
`networkInputMatrix (T * D) B`. -/
theorem kronecker_one_mul_networkInputMatrix {ι n m R : Type*} [Fintype ι]
    [DecidableEq n] [Fintype n] [CommSemiring R] (T D : Matrix ι ι R) (B : Matrix n m R) :
    (T ⊗ₖ (1 : Matrix n n R)) * networkInputMatrix D B = networkInputMatrix (T * D) B := by
  classical
  rw [networkInputMatrix_def, networkInputMatrix_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Flattened `Fin (N * n) × Fin (N * n)` representation of `networkStateMatrix A C H` along
`finProdFinEquiv`, matching `X = [x₁ᵀ, …, x_Nᵀ]ᵀ`. -/
def networkStateMatrixFlat {N n : ℕ} {R : Type*} [Zero R] [Add R] [Mul R]
    (A : Fin N → Matrix (Fin n) (Fin n) R) (C : Matrix (Fin N) (Fin N) R)
    (H : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (N * n)) (Fin (N * n)) R :=
  (networkStateMatrix A C H).reindex finProdFinEquiv finProdFinEquiv

/-- Definitional expansion of `networkStateMatrixFlat`. -/
theorem networkStateMatrixFlat_def {N n : ℕ} {R : Type*} [Zero R] [Add R] [Mul R]
    (A : Fin N → Matrix (Fin n) (Fin n) R) (C : Matrix (Fin N) (Fin N) R)
    (H : Matrix (Fin n) (Fin n) R) :
    networkStateMatrixFlat A C H =
      (networkStateMatrix A C H).reindex finProdFinEquiv finProdFinEquiv := rfl

/-- Entrywise evaluation of `networkStateMatrixFlat` at `finProdFinEquiv` images. -/
@[simp, grind =]
theorem networkStateMatrixFlat_apply_finProdFinEquiv {N n : ℕ} {R : Type*}
    [Zero R] [Add R] [Mul R] (A : Fin N → Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin N) (Fin N) R) (H : Matrix (Fin n) (Fin n) R)
    (p q : Fin N × Fin n) :
    networkStateMatrixFlat A C H (finProdFinEquiv p) (finProdFinEquiv q) =
      networkStateMatrix A C H p q := by
  simp [networkStateMatrixFlat_def]

/-- Flattened `Fin (N * n) × Fin (N * m)` representation of `networkInputMatrix D B` along
`finProdFinEquiv`, matching `U = [u₁ᵀ, …, u_Nᵀ]ᵀ`. -/
def networkInputMatrixFlat {N n m : ℕ} {R : Type*} [Mul R]
    (D : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin (N * n)) (Fin (N * m)) R :=
  (networkInputMatrix D B).reindex finProdFinEquiv finProdFinEquiv

/-- Definitional expansion of `networkInputMatrixFlat`. -/
theorem networkInputMatrixFlat_def {N n m : ℕ} {R : Type*} [Mul R]
    (D : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin n) (Fin m) R) :
    networkInputMatrixFlat D B =
      (networkInputMatrix D B).reindex finProdFinEquiv finProdFinEquiv := rfl

/-- Entrywise evaluation of `networkInputMatrixFlat` at `finProdFinEquiv` images. -/
@[simp, grind =]
theorem networkInputMatrixFlat_apply_finProdFinEquiv {N n m : ℕ} {R : Type*} [Mul R]
    (D : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin n) (Fin m) R)
    (p : Fin N × Fin n) (q : Fin N × Fin m) :
    networkInputMatrixFlat D B (finProdFinEquiv p) (finProdFinEquiv q) =
      networkInputMatrix D B p q := by
  simp [networkInputMatrixFlat_def]

end NetworkMatrices

/-! ### 2. Reindexing, conjugation invariance, and finite-column controllability -/

section ControllabilityInvariance

private lemma reindex_mul_reindex {R l m n l' m' n' : Type*} [Fintype m] [Fintype m']
    [NonUnitalNonAssocSemiring R] (e₁ : l ≃ l') (e₂ : m ≃ m') (e₃ : n ≃ n')
    (A : Matrix l m R) (B : Matrix m n R) :
    A.reindex e₁ e₂ * B.reindex e₂ e₃ = (A * B).reindex e₁ e₃ := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e₂.symm fun x ↦ A (e₁.symm i) x * B x (e₃.symm k)

private lemma reindex_pow_mul_reindex {R n₁ n₂ m₁ m₂ : Type*} [Semiring R] [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (e₁ : n₁ ≃ n₂) (e₂ : m₁ ≃ m₂) (A : Matrix n₁ n₁ R) (B : Matrix n₁ m₁ R) (k : ℕ) :
    (A.reindex e₁ e₁) ^ k * B.reindex e₁ e₂ = (A ^ k * B).reindex e₁ e₂ := by
  induction k with
  | zero => ext i j; simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, reindex_mul_reindex, pow_succ', Matrix.mul_assoc]

private lemma isControllable_reindex {R n₁ n₂ m₁ m₂ : Type*} [CommRing R] [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m₁] [Fintype m₂]
    (e₁ : n₁ ≃ n₂) (e₂ : m₁ ≃ m₂) {A : Matrix n₁ n₁ R} {B : Matrix n₁ m₁ R}
    (hctrl : IsControllable A B) :
    IsControllable (A.reindex e₁ e₁) (B.reindex e₁ e₂) := by
  rw [isControllable_iff, Submodule.eq_top_iff'] at hctrl ⊢
  intro y
  obtain ⟨N, u, hu⟩ := mem_reachableSubmodule_iff_exists_control.mp (hctrl (y ∘ e₁))
  rw [mem_reachableSubmodule_iff_exists_control]
  refine ⟨N, fun k j ↦ u k (e₂.symm j), ?_⟩
  rw [controlTrajectory_eq_pow_add_sum] at hu ⊢
  simp only [mulVec_zero, zero_add] at hu ⊢
  ext i₂
  have hi := congrFun hu (e₁.symm i₂)
  simp only [Finset.sum_apply, Function.comp_apply, Equiv.apply_symm_apply] at hi ⊢
  rw [← hi]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [reindex_pow_mul_reindex]
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply]
  exact Equiv.sum_comp e₂.symm fun j ↦ (A ^ (N - 1 - k) * B) (e₁.symm i₂) j * u k j

/-- Reindexing state and input indices preserves `Matrix.IsControllable` over any commutative ring.
-/
theorem isControllable_reindex_iff {R n₁ n₂ m₁ m₂ : Type*} [CommRing R] [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m₁] [Fintype m₂]
    (e₁ : n₁ ≃ n₂) (e₂ : m₁ ≃ m₂) (A : Matrix n₁ n₁ R) (B : Matrix n₁ m₁ R) :
    IsControllable (A.reindex e₁ e₁) (B.reindex e₁ e₂) ↔ IsControllable A B := by
  refine ⟨fun h ↦ ?_, isControllable_reindex e₁ e₂⟩
  have h' := isControllable_reindex e₁.symm e₂.symm h
  have hA : (A.reindex e₁ e₁).reindex e₁.symm e₁.symm = A := by ext i j; simp
  have hB : (B.reindex e₁ e₂).reindex e₁.symm e₂.symm = B := by ext i j; simp
  rwa [hA, hB] at h'

/-- Flattening `ι = Fin N` blocks via `finProdFinEquiv` preserves `Matrix.IsControllable`. -/
theorem isControllable_networkFlat_iff {N n m : ℕ} {R : Type*} [CommRing R]
    (A : Fin N → Matrix (Fin n) (Fin n) R) (C : Matrix (Fin N) (Fin N) R)
    (H : Matrix (Fin n) (Fin n) R) (D : Matrix (Fin N) (Fin N) R)
    (B : Matrix (Fin n) (Fin m) R) :
    IsControllable (networkStateMatrixFlat A C H) (networkInputMatrixFlat D B) ↔
      IsControllable (networkStateMatrix A C H) (networkInputMatrix D B) :=
  isControllable_reindex_iff finProdFinEquiv finProdFinEquiv _ _

/-- Reindexing state and input indices preserves `Matrix.controllabilityRank` over any field. -/
theorem controllabilityRank_reindex {K n₁ n₂ m₁ m₂ : Type*} [Field K] [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m₁] [Fintype m₂]
    (e₁ : n₁ ≃ n₂) (e₂ : m₁ ≃ m₂) (A : Matrix n₁ n₁ K) (B : Matrix n₁ m₁ K) :
    controllabilityRank (A.reindex e₁ e₁) (B.reindex e₁ e₂) = controllabilityRank A B := by
  let f : (n₁ → K) ≃ₗ[K] (n₂ → K) := LinearEquiv.funCongrLeft K K e₁.symm
  have hsub : Submodule.map (f : (n₁ → K) →ₗ[K] (n₂ → K)) (controllabilitySubspace A B) =
      controllabilitySubspace (A.reindex e₁ e₁) (B.reindex e₁ e₂) := by
    rw [controllabilitySubspace_eq_reachableSubmodule,
      controllabilitySubspace_eq_reachableSubmodule]
    ext y
    simp only [Submodule.mem_map, mem_reachableSubmodule_iff_exists_control, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, ⟨N, u, hx⟩, rfl⟩
      refine ⟨N, fun k j ↦ u k (e₂.symm j), ?_⟩
      rw [controlTrajectory_eq_pow_add_sum] at hx ⊢
      simp only [mulVec_zero, zero_add] at hx ⊢
      ext i₂
      have hi := congrFun hx (e₁.symm i₂)
      simp only [Finset.sum_apply] at hi ⊢
      change (∑ k ∈ Finset.range N, ((A.reindex e₁ e₁ ^ (N - 1 - k) * B.reindex e₁ e₂) *ᵥ
        fun j ↦ u k (e₂.symm j)) i₂) = x (e₁.symm i₂)
      rw [← hi]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [reindex_pow_mul_reindex]
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply]
      exact Equiv.sum_comp e₂.symm fun j ↦ (A ^ (N - 1 - k) * B) (e₁.symm i₂) j * u k j
    · rintro ⟨N, u, hy⟩
      refine ⟨y ∘ e₁, ⟨N, fun k j ↦ u k (e₂ j), ?_⟩, by ext i₂; simp [f]⟩
      rw [controlTrajectory_eq_pow_add_sum] at hy ⊢
      simp only [mulVec_zero, zero_add] at hy ⊢
      ext i₁
      have hi := congrFun hy (e₁ i₁)
      simp only [Finset.sum_apply, Function.comp_apply] at hi ⊢
      rw [← hi]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [reindex_pow_mul_reindex]
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply]
      have hs := Equiv.sum_comp e₂
        fun y ↦ (A ^ (N - 1 - k) * B) i₁ (e₂.symm y) * u k y
      simpa using hs
  rw [controllabilityRank_def, controllabilityRank_def, ← hsub, LinearEquiv.finrank_map_eq]

/-- Flattening `ι = Fin N` blocks via `finProdFinEquiv` preserves `Matrix.controllabilityRank`. -/
theorem controllabilityRank_networkFlat_eq {N n m : ℕ} {K : Type*} [Field K]
    (A : Fin N → Matrix (Fin n) (Fin n) K) (C : Matrix (Fin N) (Fin N) K)
    (H : Matrix (Fin n) (Fin n) K) (D : Matrix (Fin N) (Fin N) K)
    (B : Matrix (Fin n) (Fin m) K) :
    controllabilityRank (networkStateMatrixFlat A C H) (networkInputMatrixFlat D B) =
      controllabilityRank (networkStateMatrix A C H) (networkInputMatrix D B) :=
  controllabilityRank_reindex finProdFinEquiv finProdFinEquiv _ _

private lemma isControllable_conj_dir {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] {A T : Matrix n n R} {B : Matrix n m R} (hT : IsUnit T)
    (hctrl : IsControllable A B) :
    IsControllable (T * A * T⁻¹) (T * B) := by
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hpow : ∀ k : ℕ, (T * A * T⁻¹) ^ k * (T * B) = T * (A ^ k * B) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (T * A * T⁻¹) ^ (k + 1) * (T * B)
          = (T * A * T⁻¹) * ((T * A * T⁻¹) ^ k * (T * B)) := by rw [pow_succ', Matrix.mul_assoc]
        _ = (T * A) * (T⁻¹ * T) * (A ^ k * B) := by rw [ih]; simp [Matrix.mul_assoc]
        _ = T * (A ^ (k + 1) * B) := by
            rw [Matrix.nonsing_inv_mul _ hTdet, Matrix.mul_one, Matrix.mul_assoc,
              ← Matrix.mul_assoc A, ← pow_succ']
  rw [isControllable_iff, Submodule.eq_top_iff'] at hctrl ⊢
  intro y
  obtain ⟨N, u, hu⟩ := mem_reachableSubmodule_iff_exists_control.mp (hctrl (T⁻¹ *ᵥ y))
  rw [mem_reachableSubmodule_iff_exists_control]
  refine ⟨N, u, ?_⟩
  rw [controlTrajectory_eq_pow_add_sum] at hu ⊢
  simp only [mulVec_zero, zero_add] at hu ⊢
  have h1 := congrArg T.mulVecLin hu
  rw [map_sum, mulVecLin_apply, mulVec_mulVec, Matrix.mul_nonsing_inv _ hTdet, one_mulVec] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hpow, mulVecLin_apply, mulVec_mulVec]

/-- Similarity conjugation `(T * A * T⁻¹, T * B)` by an invertible matrix `T` preserves
`Matrix.IsControllable` over any commutative ring. -/
theorem isControllable_conj_iff {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] {A T : Matrix n n R} {B : Matrix n m R} (hT : IsUnit T) :
    IsControllable (T * A * T⁻¹) (T * B) ↔ IsControllable A B := by
  refine ⟨fun h ↦ ?_, isControllable_conj_dir hT⟩
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTinv : IsUnit T⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hT
  have h' := isControllable_conj_dir hTinv h
  have hinv : (T⁻¹)⁻¹ = T := Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv _ hTdet)
  have hA : T⁻¹ * (T * A * T⁻¹) * (T⁻¹)⁻¹ = A := by
    calc T⁻¹ * (T * A * T⁻¹) * (T⁻¹)⁻¹
        = (T⁻¹ * T) * A * (T⁻¹ * T) := by rw [hinv]; simp only [Matrix.mul_assoc]
      _ = A := by rw [Matrix.nonsing_inv_mul _ hTdet, Matrix.one_mul, Matrix.mul_one]
  have hB : T⁻¹ * (T * B) = B := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hTdet, Matrix.one_mul]
  rwa [hA, hB] at h'

/-- Sufficient criterion for `IsControllable A B`: if each column `j` of a square matrix
`M : Matrix n n K` lies in `reachableSubmodule A B` and `M * R = c • 1` for some `c ≠ 0` and
`R : Matrix n n K`, then `(A, B)` is controllable. -/
theorem isControllable_of_col_mem_reachableSubmodule_of_mul_eq_smul_one
    {K n m : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n K} {B : Matrix n m K} (M R : Matrix n n K) {c : K} (hc : c ≠ 0)
    (hcols : ∀ j : n, (fun i ↦ M i j) ∈ reachableSubmodule A B) (hMR : M * R = c • 1) :
    IsControllable A B := by
  rw [isControllable_iff, Submodule.eq_top_iff']
  intro y
  let w : n → K := c⁻¹ • (R *ᵥ y)
  have hy : y = ∑ j : n, w j • (fun i ↦ M i j) := by
    have hmul : M *ᵥ w = y := by
      rw [mulVec_smul, mulVec_mulVec, hMR, smul_mulVec, one_mulVec, smul_smul, inv_mul_cancel₀ hc,
        one_smul]
    rw [← hmul]
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hy]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hcols j)

/-- Lifting an integer controllability certificate `Mℤ * Rℤ = c • 1` (`c ≠ 0`), whose columns are
generated from `(Aℤ ^ k j * Bℤ) *ᵥ vℤ j`, to any `CharZero` field `K`. -/
theorem isControllable_map_of_int_certificate
    {K n m : Type*} [Field K] [CharZero K] [Fintype n] [DecidableEq n] [Fintype m]
    (Aℤ : Matrix n n ℤ) (Bℤ : Matrix n m ℤ) (Mℤ Rℤ : Matrix n n ℤ)
    (k : n → ℕ) (vℤ : n → m → ℤ) (c : ℤ) (hc : c ≠ 0)
    (hcols : ∀ j : n, (fun i ↦ Mℤ i j) = (Aℤ ^ k j * Bℤ) *ᵥ vℤ j)
    (hMR : Mℤ * Rℤ = c • (1 : Matrix n n ℤ)) :
    IsControllable (Aℤ.map (algebraMap ℤ K)) (Bℤ.map (algebraMap ℤ K)) := by
  let f : ℤ →+* K := algebraMap ℤ K
  refine isControllable_of_col_mem_reachableSubmodule_of_mul_eq_smul_one
    (Mℤ.map f) (Rℤ.map f) (Int.cast_ne_zero.mpr hc) (fun j ↦ ?_) ?_
  · have hpow : (Aℤ.map f) ^ k j = (Aℤ ^ k j).map f := by
      simpa only [f.mapMatrix_apply] using (map_pow f.mapMatrix Aℤ (k j)).symm
    have hcolK : (fun i ↦ (Mℤ.map f) i j) =
        ((Aℤ.map f) ^ k j * (Bℤ.map f)) *ᵥ (fun x ↦ f (vℤ j x)) := by
      ext i
      rw [hpow]
      have hi := congrArg f (congrFun (hcols j) i)
      simp only [Matrix.map_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, map_sum,
        map_mul] at hi ⊢
      exact hi
    rw [hcolK]
    exact pow_mul_mulVec_mem_reachableSubmodule (Aℤ.map f) (Bℤ.map f) (k j) (fun x ↦ f (vℤ j x))
  · calc Mℤ.map f * Rℤ.map f = (Mℤ * Rℤ).map f := by
          ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
      _ = (c • (1 : Matrix n n ℤ)).map f := by rw [hMR]
      _ = (f c) • (1 : Matrix n n K) := by
          ext i j
          rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
          by_cases heq : i = j <;> simp only [Matrix.one_apply, heq, ↓reduceIte, mul_one,
            mul_zero, map_zero]

end ControllabilityInvariance

/-! ### 3. Coupled node ODE equivalence and continuous Gramian bridge -/

section ODEAndGramian

private lemma hasDerivAt_pi {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f : ℝ → ∀ i, E i} {f' : ∀ i, E i} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  simp only [hasDerivAt_iff_hasFDerivAt]
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by
    ext i; simp
  rw [hpi]
  exact hasFDerivAt_pi

private noncomputable def uncurryCLE (ι n : Type*) :
    (ι → n → ℝ) ≃L[ℝ] (ι × n → ℝ) where
  toFun := Function.uncurry
  invFun x i a := x (i, a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by
    refine continuous_pi fun p ↦ ?_
    exact (continuous_apply p.2).comp (continuous_apply p.1)
  continuous_invFun := by
    refine continuous_pi fun i ↦ continuous_pi fun a ↦ ?_
    exact continuous_apply (i, a)

/-- **Coupled node ODE equivalence**: node state curves `x : ℝ → ι → n → ℝ` solve the coupled
linear system
`x_i'(t) = A_i x_i(t) + ∑ j, C_{ij} H x_j(t) + ∑ j, D_{ij} B u_j(t)` at time `t` if and only
if the concatenated state `Function.uncurry ∘ x` solves
`X'(t) = networkStateMatrix A C H *ᵥ X(t) + networkInputMatrix D B *ᵥ U(t)`. -/
theorem hasDerivAt_network_ode_iff {ι n m : Type*} [DecidableEq ι] [Fintype ι]
    [Fintype n] [Fintype m] (A : ι → Matrix n n ℝ) (C : Matrix ι ι ℝ) (H : Matrix n n ℝ)
    (D : Matrix ι ι ℝ) (B : Matrix n m ℝ) (x : ℝ → ι → n → ℝ) (u : ℝ → ι → m → ℝ) (t : ℝ) :
    (∀ i : ι, HasDerivAt (fun s ↦ x s i)
      (A i *ᵥ x t i + ∑ j : ι, C i j • (H *ᵥ x t j) +
        ∑ j : ι, D i j • (B *ᵥ u t j)) t) ↔
      HasDerivAt (fun s ↦ Function.uncurry (x s))
        (networkStateMatrix A C H *ᵥ Function.uncurry (x t) +
          networkInputMatrix D B *ᵥ Function.uncurry (u t)) t := by
  let L := uncurryCLE ι n
  have hpi : HasDerivAt x (L.symm
      (networkStateMatrix A C H *ᵥ Function.uncurry (x t) +
        networkInputMatrix D B *ᵥ Function.uncurry (u t))) t ↔
      ∀ i : ι, HasDerivAt (fun s ↦ x s i)
        (A i *ᵥ x t i + ∑ j : ι, C i j • (H *ᵥ x t j) +
          ∑ j : ι, D i j • (B *ᵥ u t j)) t := by
    rw [hasDerivAt_pi]
    refine forall_congr' fun i ↦ ?_
    have hrhs : L.symm (networkStateMatrix A C H *ᵥ Function.uncurry (x t) +
        networkInputMatrix D B *ᵥ Function.uncurry (u t)) i =
        A i *ᵥ x t i + ∑ j : ι, C i j • (H *ᵥ x t j) +
          ∑ j : ι, D i j • (B *ᵥ u t j) := by
      ext a
      change (networkStateMatrix A C H *ᵥ Function.uncurry (x t)) (i, a) +
          (networkInputMatrix D B *ᵥ Function.uncurry (u t)) (i, a) = _
      rw [networkStateMatrix_mulVec_apply, networkInputMatrix_mulVec_apply]
      rfl
    rw [hrhs]
  rw [← hpi]
  constructor
  · intro h
    have hcomp := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
    change HasDerivAt (fun s ↦ L (x s)) (L (L.symm _)) t at hcomp
    rwa [L.apply_symm_apply] at hcomp
  · intro h
    exact L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- **Diagonal-channel node ODE equivalence**: specializes `hasDerivAt_network_ode_iff` to a
diagonal channel matrix `D = Matrix.diagonal d`, matching `x_i'(t) = A_i x_i(t) +
∑ j, C_{ij} H x_j(t) + d_i B u_i(t)`. -/
theorem hasDerivAt_network_diagonal_ode_iff {ι n m : Type*} [DecidableEq ι] [Fintype ι]
    [Fintype n] [Fintype m] (A : ι → Matrix n n ℝ) (C : Matrix ι ι ℝ) (H : Matrix n n ℝ)
    (d : ι → ℝ) (B : Matrix n m ℝ) (x : ℝ → ι → n → ℝ) (u : ℝ → ι → m → ℝ) (t : ℝ) :
    (∀ i : ι, HasDerivAt (fun s ↦ x s i)
      (A i *ᵥ x t i + ∑ j : ι, C i j • (H *ᵥ x t j) + d i • (B *ᵥ u t i)) t) ↔
      HasDerivAt (fun s ↦ Function.uncurry (x s))
        (networkStateMatrix A C H *ᵥ Function.uncurry (x t) +
          networkInputMatrix (Matrix.diagonal d) B *ᵥ Function.uncurry (u t)) t := by
  have hdiag : ∀ i : ι,
      ∑ j : ι, Matrix.diagonal d i j • (B *ᵥ u t j) = d i • (B *ᵥ u t i) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  simp_rw [← hdiag]
  exact hasDerivAt_network_ode_iff A C H (Matrix.diagonal d) B x u t

/-- Any continuous solution `x : ℝ → ι → n → ℝ` on `[a, b]` to the coupled heterogeneous node
equations with interval-integrable forcing satisfies `Matrix.linearVariationOfConstants` for
`(networkStateMatrix A C H, networkInputMatrix (Matrix.diagonal d) B)`. -/
theorem eq_linearVariationOfConstants_network_of_hasDerivAt {ι n m : Type*} [DecidableEq ι]
    [Fintype ι] [DecidableEq n] [Fintype n] [Fintype m]
    (A : ι → Matrix n n ℝ) (C : Matrix ι ι ℝ) (H : Matrix n n ℝ)
    (d : ι → ℝ) (B : Matrix n m ℝ) (x : ℝ → ι → n → ℝ) (u : ℝ → ι → m → ℝ)
    {a b : ℝ} (hab : a ≤ b) (hx : ContinuousOn (fun s ↦ Function.uncurry (x s)) (Set.Icc a b))
    (hf : IntervalIntegrable
      (fun s ↦ networkInputMatrix (Matrix.diagonal d) B *ᵥ Function.uncurry (u s))
      MeasureTheory.volume a b)
    (hode : ∀ t ∈ Set.Ioo a b, ∀ i : ι, HasDerivAt (fun s ↦ x s i)
      (A i *ᵥ x t i + ∑ j : ι, C i j • (H *ᵥ x t j) + d i • (B *ᵥ u t i)) t) :
    ∀ t ∈ Set.Icc a b, Function.uncurry (x t) =
      linearVariationOfConstants (networkStateMatrix A C H)
        (fun s ↦ networkInputMatrix (Matrix.diagonal d) B *ᵥ Function.uncurry (u s))
        a (Function.uncurry (x a)) t :=
  eq_linearVariationOfConstants_of_hasDerivAt hab hx hf fun t ht ↦
    (hasDerivAt_network_diagonal_ode_iff A C H d B x u t).mp (hode t ht)

/-- Continuous-time weighted Gramian characterization of controllability for a heterogeneous
networked system `(networkStateMatrix A C H, networkInputMatrix D B)`. -/
theorem isControllable_network_iff_posDef_weightedControllabilityGramian {ι n m : Type*}
    [DecidableEq ι] [Fintype ι] [DecidableEq n] [Fintype n] [Fintype m]
    (A : ι → Matrix n n ℝ) (C : Matrix ι ι ℝ) (H : Matrix n n ℝ)
    (D : Matrix ι ι ℝ) (B : Matrix n m ℝ) {S : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hS : ContinuousOn S (Set.Icc a b)) (hS_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ S s)
    (hS_pos : ∃ s₀ ∈ Set.Ioo a b, 0 < S s₀) :
    IsControllable (networkStateMatrix A C H) (networkInputMatrix D B) ↔
      (weightedControllabilityGramian (networkStateMatrix A C H) (networkInputMatrix D B)
        S a b).PosDef :=
  isControllable_iff_posDef_weightedControllabilityGramian hab hS hS_nonneg hS_pos

end ODEAndGramian

/-! ### 4. Concrete heterogeneous non-degenerate witnesses -/

section Witnesses

private def modelWitnessAℤ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := fun i ↦
  if i = 0 then Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0
  else Matrix.of fun _ b ↦ if b = 1 then 1 else 0

private def modelWitnessCℤ : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

private def modelWitnessHℤ : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun a b ↦ if a ≠ b then 1 else 0

private def modelWitnessBℤ : Matrix (Fin 2) (Fin 1) ℤ :=
  Matrix.of fun a _ ↦ if a = 1 then 1 else 0

private def modelWitnessD₁ℤ : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0

private def modelWitnessD₂ℤ : Fin 2 → ℤ := fun i ↦ if i = 1 then 1 else 0

private def modelWitnessFℤ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  networkStateMatrix modelWitnessAℤ modelWitnessCℤ modelWitnessHℤ

private def modelWitnessG₁ℤ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 1) ℤ :=
  networkInputMatrix (Matrix.diagonal modelWitnessD₁ℤ) modelWitnessBℤ

private def modelWitnessK : Fin 2 × Fin 2 → ℕ := fun p ↦ p.1.1 * 2 + p.2.1

private def modelWitnessMℤ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun r c ↦ (modelWitnessFℤ ^ modelWitnessK c * modelWitnessG₁ℤ) r (0, 0)

private def modelWitnessRℤ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun r c ↦
    if r = (0, 0) ∧ c = (0, 1) then 1
    else if r = (0, 1) ∧ c = (0, 0) then 1
    else if r = (1, 0) ∧ c = (0, 0) then 1
    else if r = (1, 0) ∧ c = (1, 0) then -1
    else if r = (1, 0) ∧ c = (1, 1) then 1
    else if r = (1, 1) ∧ c = (0, 0) then -1
    else if r = (1, 1) ∧ c = (1, 0) then 1
    else 0

private lemma modelWitness_cols :
    ∀ c : Fin 2 × Fin 2,
      (fun r ↦ modelWitnessMℤ r c) =
        (modelWitnessFℤ ^ modelWitnessK c * modelWitnessG₁ℤ) *ᵥ (fun _ ↦ 1) := by
  decide

private lemma modelWitness_mul_rightInv :
    modelWitnessMℤ * modelWitnessRℤ =
      (1 : ℤ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) := by
  decide

/-- Concrete heterogeneous `Fin 2 × Fin 2` network witness over `ℝ`: with distinct node matrices
`A 0 ≠ A 1`, nontrivial inner coupling `H ≠ 0`, directed coupling `C` from node `0` to node `1`,
and input channel `d = ![1, 0]` (`D` singular), the coupled network is controllable with a positive
definite continuous Gramian on `[0, 1]`, whereas actuating only node `1` yields an uncontrollable
system. -/
theorem exists_controllable_heterogeneous_network_fin_two :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (H : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (d₁ d₂ : Fin 2 → ℝ),
      A 0 ≠ A 1 ∧ H ≠ 0 ∧
      IsControllable (networkStateMatrix A C H) (networkInputMatrix (Matrix.diagonal d₁) B) ∧
      (weightedControllabilityGramian (networkStateMatrix A C H)
        (networkInputMatrix (Matrix.diagonal d₁) B) (fun _ ↦ 1) 0 1).PosDef ∧
      ¬ IsControllable (networkStateMatrix A C H) (networkInputMatrix (Matrix.diagonal d₂) B) := by
  let f := algebraMap ℤ ℝ
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ (modelWitnessAℤ i).map f
  let C : Matrix (Fin 2) (Fin 2) ℝ := modelWitnessCℤ.map f
  let H : Matrix (Fin 2) (Fin 2) ℝ := modelWitnessHℤ.map f
  let B : Matrix (Fin 2) (Fin 1) ℝ := modelWitnessBℤ.map f
  let d₁ : Fin 2 → ℝ := f ∘ modelWitnessD₁ℤ
  let d₂ : Fin 2 → ℝ := f ∘ modelWitnessD₂ℤ
  have hFmap : modelWitnessFℤ.map f = networkStateMatrix A C H :=
    networkStateMatrix_map f (map_zero f) (map_add f) (map_mul f)
      modelWitnessAℤ modelWitnessCℤ modelWitnessHℤ
  have hG₁map : modelWitnessG₁ℤ.map f = networkInputMatrix (Matrix.diagonal d₁) B := by
    rw [modelWitnessG₁ℤ, networkInputMatrix_map f, Matrix.diagonal_map (map_zero f)]; rfl
  have hctrl : IsControllable (networkStateMatrix A C H)
      (networkInputMatrix (Matrix.diagonal d₁) B) := by
    rw [← hFmap, ← hG₁map]
    exact isControllable_map_of_int_certificate modelWitnessFℤ modelWitnessG₁ℤ
      modelWitnessMℤ modelWitnessRℤ modelWitnessK (fun _ _ ↦ 1) 1 one_ne_zero
      modelWitness_cols modelWitness_mul_rightInv
  refine ⟨A, C, H, B, d₁, d₂, ?_, ?_, hctrl, ?_, ?_⟩
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [A, modelWitnessAℤ] at h11
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [H, modelWitnessHℤ] at h01
  · exact (isControllable_network_iff_posDef_weightedControllabilityGramian A C H
      (Matrix.diagonal d₁) B zero_lt_one continuousOn_const (fun _ _ ↦ zero_le_one)
      ⟨1 / 2, by norm_num, zero_lt_one⟩).mp hctrl
  · intro hc2
    apply isControllable_real_iff_forall_isLeftEigenpair.mp hc2 0
      (fun p ↦ if p = (0, 1) then 1 else 0)
    · refine ⟨fun h0 ↦ by simpa using congrFun h0 (0, 1), ?_⟩
      ext ⟨i, a⟩
      fin_cases i <;> fin_cases a <;>
        simp [Matrix.vecMul, dotProduct, A, modelWitnessAℤ, C, modelWitnessCℤ,
          H, modelWitnessHℤ]
    · ext ⟨j, c⟩
      fin_cases j <;> fin_cases c <;>
        simp [Matrix.vecMul, dotProduct, d₂, modelWitnessD₂ℤ, B, modelWitnessBℤ]

end Witnesses

end Papers.arxiv_2012_10665
