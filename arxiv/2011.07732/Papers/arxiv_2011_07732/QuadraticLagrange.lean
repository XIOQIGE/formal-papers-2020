

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshihiro Kanno, "Exploiting Lagrange
   duality for topology optimization with frictionless unilateral contact", arXiv:2011.07732v1,
   https://arxiv.org/abs/2011.07732v1, DOI: https://doi.org/10.1007/s13160-019-00375-1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment

/-!
# Strong Lagrange Duality for Finite-Dimensional Convex Quadratic Compliance

This module proves unconditional weak and strong Lagrange duality for finite-dimensional convex
quadratic compliance problems subject to homogeneous affine equality constraints `D *ᵥ u = 0` and
unilateral inequality constraints `Cn *ᵥ u ≤ g`, without requiring any Slater constraint
qualification.

Starting from Frank–Wolfe quadratic attainment (`Optimization.exists_isQPPrimalOpt_of_bddBelow`)
and polyhedral KKT necessity (`Optimization.exists_isQPKKT_of_isQPPrimalOpt`), finite compliance
implies the existence of a primal-dual KKT equilibrium `(uStar, t, r)` satisfying force balance,
nonpositivity of contact reactions, and complementary slackness. From this, strong duality is
established both for general positive semidefinite stiffness matrices `K` and for block-diagonal
constitutive assemblies `∑ e, α e • (B e * κ e * (B e)ᵀ)` with nonnegative element weights
`α e ≥ 0` and positive definite constitutive blocks `κ e`.

## Main declarations

- `Papers.arxiv_2011_07732.blockStiffness`, `Papers.arxiv_2011_07732.blockStiffness_def`,
  `Papers.arxiv_2011_07732.isSymm_blockStiffness`,
  `Papers.arxiv_2011_07732.dotProduct_blockStiffness_mulVec`,
  `Papers.arxiv_2011_07732.posSemidef_blockStiffness`.
- `Papers.arxiv_2011_07732.BlockDualFeasible`, `Papers.arxiv_2011_07732.blockDualFeasible_def`,
  `Papers.arxiv_2011_07732.blockDualFeasible_iff`.
- `Papers.arxiv_2011_07732.blockComplianceVal`, `Papers.arxiv_2011_07732.blockComplianceVal_def`,
  `Papers.arxiv_2011_07732.le_blockComplianceVal`,
  `Papers.arxiv_2011_07732.blockComplianceVal_le_iff`.
- `Papers.arxiv_2011_07732.blockDualVal`, `Papers.arxiv_2011_07732.blockDualVal_def`,
  `Papers.arxiv_2011_07732.blockDualVal_le_of_feasible`,
  `Papers.arxiv_2011_07732.le_blockDualVal_iff`.
- `Papers.arxiv_2011_07732.blockComplianceVal_le_blockDualVal`.
- `Papers.arxiv_2011_07732.exists_isQPKKT_equilibrium_of_compliance_lt_top`,
  `Papers.arxiv_2011_07732.quadratic_compliance_eq_equilibriumDualVal`.
- `Papers.arxiv_2011_07732.blockComplianceVal_eq_blockDualVal`.

## Source correspondence

Supports the Lagrange duality theorems in `main.tex` (`arXiv:2011.07732v1`)
(`\label{thm:truss.duality}`, `\label{thm:continuum.duality}`, and `\label{eq:compliance.body}`),
providing a self-contained finite-dimensional proof under standard Lean axioms.

## Formalization notes

`Papers.arxiv_2011_07732.BlockDualFeasible` includes `∀ e, 0 ≤ w e` so that weak and strong
duality remain valid when some element weights vanish (`α e = 0`).
-/

@[expose] public section

noncomputable section

open Matrix Optimization Set
open scoped BigOperators

namespace Papers.arxiv_2011_07732

/-! ### 1. Block-Assembled Stiffness Matrices and Algebraic APIs -/

section BlockStiffness

/-- Block-assembled stiffness matrix `∑ e, α e • (B e * κ e * (B e)ᵀ)` built from strain
factor matrices `B e`, local constitutive matrices `κ e`, and nonnegative element weights
`α e`. -/
def blockStiffness {M N k : Type*} [Fintype M] [Fintype k]
    (B : M → Matrix N k ℝ) (κ : M → Matrix k k ℝ) (α : M → ℝ) : Matrix N N ℝ :=
  ∑ e : M, α e • (B e * κ e * (B e)ᵀ)

/-- Definitional equality for `Papers.arxiv_2011_07732.blockStiffness`. -/
lemma blockStiffness_def {M N k : Type*} [Fintype M] [Fintype k]
    (B : M → Matrix N k ℝ) (κ : M → Matrix k k ℝ) (α : M → ℝ) :
    blockStiffness B κ α = ∑ e : M, α e • (B e * κ e * (B e)ᵀ) := rfl

/-- The block stiffness matrix `blockStiffness B κ α` is symmetric whenever every block `κ e`
is symmetric. -/
theorem isSymm_blockStiffness {M N k : Type*} [Fintype M] [Fintype k]
    (B : M → Matrix N k ℝ) {κ : M → Matrix k k ℝ} (hκ : ∀ e, (κ e).IsSymm) (α : M → ℝ) :
    (blockStiffness B κ α).IsSymm := by
  rw [Matrix.IsSymm, blockStiffness_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (hκ e).eq, Matrix.mul_assoc]

/-- Quadratic strain-energy identity for `Papers.arxiv_2011_07732.blockStiffness`. -/
theorem dotProduct_blockStiffness_mulVec {M N k : Type*} [Fintype M] [Fintype N] [Fintype k]
    (B : M → Matrix N k ℝ) (κ : M → Matrix k k ℝ) (α : M → ℝ) (u : N → ℝ) :
    u ⬝ᵥ (blockStiffness B κ α *ᵥ u) =
      ∑ e : M, α e * (((B e)ᵀ *ᵥ u) ⬝ᵥ (κ e *ᵥ ((B e)ᵀ *ᵥ u))) := by
  rw [blockStiffness_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

private lemma posSemidef_mul_mul_transpose_same {N k : Type*} [Fintype k]
    (B : Matrix N k ℝ) {κ : Matrix k k ℝ} (hκ : κ.PosSemidef) :
    (B * κ * Bᵀ).PosSemidef := by
  have hκ_symm : κ.IsSymm := Matrix.isHermitian_iff_isSymm.mp hκ.isHermitian
  have hsymm : (B * κ * Bᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hκ_symm.eq, Matrix.mul_assoc]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun y ↦ ?_⟩
  let v : k → ℝ := fun p ↦ ∑ i ∈ y.support, y i * B i p
  have hquad :
      (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * (B * κ * Bᵀ) i j * yj) =
        v ⬝ᵥ (κ *ᵥ v) := by
    simp only [star_trivial, Finsupp.sum, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, mulVec, v]
    have hlhs :
        (∑ i ∈ y.support, ∑ j ∈ y.support,
            y i * (∑ q : k, (∑ p : k, B i p * κ p q) * B j q) * y j) =
          ∑ ij ∈ y.support ×ˢ y.support, ∑ pq : k × k,
            (y ij.1 * B ij.1 pq.1) * (κ pq.1 pq.2 * (y ij.2 * B ij.2 pq.2)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      calc
        y i * (∑ q : k, (∑ p : k, B i p * κ p q) * B j q) * y j
          = ∑ q : k, ∑ p : k, y (i, j).1 * B (i, j).1 p *
              (κ p q * (y (i, j).2 * B (i, j).2 q)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ pq : k × k, (y (i, j).1 * B (i, j).1 pq.1) *
              (κ pq.1 pq.2 * (y (i, j).2 * B (i, j).2 pq.2)) := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hrhs :
        (∑ p : k, (∑ i ∈ y.support, y i * B i p) *
            ∑ q : k, κ p q * ∑ j ∈ y.support, y j * B j q) =
          ∑ pq : k × k, ∑ ij ∈ y.support ×ˢ y.support,
            (y ij.1 * B ij.1 pq.1) * (κ pq.1 pq.2 * (y ij.2 * B ij.2 pq.2)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact (Finset.sum_product' y.support y.support _).symm
    exact hlhs.trans (Finset.sum_comm.trans hrhs.symm)
  rw [hquad]
  simpa only [star_trivial] using hκ.dotProduct_mulVec_nonneg v

private lemma posSemidef_smul_real {N : Type*} {A : Matrix N N ℝ} (hA : A.PosSemidef)
    {a : ℝ} (ha : 0 ≤ a) : (a • A).PosSemidef := by
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hsymm : (a • A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, hA_symm.eq]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun y ↦ ?_⟩
  have hsum :
      (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * (a • A) i j * yj) =
        a * (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * A i j * yj) := by
    simp only [star_trivial, Finsupp.sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact mul_nonneg ha (hA.2 y)

/-- `blockStiffness B κ α` is positive semidefinite whenever every weight satisfies
`0 ≤ α e` and every constitutive matrix satisfies `(κ e).PosSemidef`. -/
theorem posSemidef_blockStiffness {M N k : Type*} [Fintype M] [Fintype k]
    (B : M → Matrix N k ℝ) {κ : M → Matrix k k ℝ} (hκ : ∀ e, (κ e).PosSemidef)
    {α : M → ℝ} (hα : ∀ e, 0 ≤ α e) :
    (blockStiffness B κ α).PosSemidef := by
  rw [blockStiffness_def]
  exact Matrix.posSemidef_sum Finset.univ fun e _ ↦
    posSemidef_smul_real (posSemidef_mul_mul_transpose_same (B e) (hκ e)) (hα e)

end BlockStiffness

/-! ### 2. Primal Compliance, Dual Feasibility, and Dual Objective Values -/

section PrimalDualDefs

/-- Dual feasibility predicate for block-assembled compliance optimization with Dirichlet boundary
conditions `D *ᵥ u = 0` and unilateral obstacle constraints `Cn *ᵥ u ≤ g`, including `0 ≤ w e`
for degenerate weights `α e = 0`. -/
def BlockDualFeasible {M N Didx Cidx k : Type*} [Fintype M] [Fintype Didx] [Fintype Cidx]
    [Fintype k] [DecidableEq k] (B : M → Matrix N k ℝ) (κ : M → Matrix k k ℝ)
    (D : Matrix Didx N ℝ) (Cn : Matrix Cidx N ℝ) (f : N → ℝ) (α w : M → ℝ)
    (s : M → k → ℝ) (t : Didx → ℝ) (r : Cidx → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧
  (∀ e, s e ⬝ᵥ ((κ e)⁻¹ *ᵥ s e) ≤ w e * α e) ∧
  (∑ e : M, B e *ᵥ s e = f + Dᵀ *ᵥ t + Cnᵀ *ᵥ r) ∧
  (∀ j, r j ≤ 0)

/-- Definitional equality for `Papers.arxiv_2011_07732.BlockDualFeasible`. -/
lemma blockDualFeasible_def {M N Didx Cidx k : Type*} [Fintype M] [Fintype Didx] [Fintype Cidx]
    [Fintype k] [DecidableEq k] (B : M → Matrix N k ℝ) (κ : M → Matrix k k ℝ)
    (D : Matrix Didx N ℝ) (Cn : Matrix Cidx N ℝ) (f : N → ℝ) (α w : M → ℝ)
    (s : M → k → ℝ) (t : Didx → ℝ) (r : Cidx → ℝ) :
    BlockDualFeasible B κ D Cn f α w s t r =
      ((∀ e, 0 ≤ w e) ∧
      (∀ e, s e ⬝ᵥ ((κ e)⁻¹ *ᵥ s e) ≤ w e * α e) ∧
      (∑ e : M, B e *ᵥ s e = f + Dᵀ *ᵥ t + Cnᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0)) := rfl

/-- Characterization of `Papers.arxiv_2011_07732.BlockDualFeasible`. -/
@[simp, grind =]
lemma blockDualFeasible_iff {M N Didx Cidx k : Type*} [Fintype M] [Fintype Didx] [Fintype Cidx]
    [Fintype k] [DecidableEq k] {B : M → Matrix N k ℝ} {κ : M → Matrix k k ℝ}
    {D : Matrix Didx N ℝ} {Cn : Matrix Cidx N ℝ} {f : N → ℝ} {α w : M → ℝ}
    {s : M → k → ℝ} {t : Didx → ℝ} {r : Cidx → ℝ} :
    BlockDualFeasible B κ D Cn f α w s t r ↔
      (∀ e, 0 ≤ w e) ∧
      (∀ e, s e ⬝ᵥ ((κ e)⁻¹ *ᵥ s e) ≤ w e * α e) ∧
      (∑ e : M, B e *ᵥ s e = f + Dᵀ *ᵥ t + Cnᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0) := Iff.rfl

/-- Extended-real primal compliance value `sup { 2 fᵀ u - uᵀ K u | D u = 0 ∧ Cn u ≤ g }`
for a block-assembled stiffness matrix `K = blockStiffness B κ α`. -/
def blockComplianceVal {M N Didx Cidx k : Type*} [Fintype M] [Fintype N] [Fintype k]
    (B : M → Matrix N k ℝ) (κ : M → Matrix k k ℝ) (D : Matrix Didx N ℝ)
    (Cn : Matrix Cidx N ℝ) (g : Cidx → ℝ) (f : N → ℝ) (α : M → ℝ) : EReal :=
  sSup ((fun u : N → ℝ ↦ ((2 * (f ⬝ᵥ u) - u ⬝ᵥ (blockStiffness B κ α *ᵥ u) : ℝ) : EReal)) ''
    {u | D *ᵥ u = 0 ∧ ∀ j, (Cn *ᵥ u) j ≤ g j})

/-- Definitional equality for `Papers.arxiv_2011_07732.blockComplianceVal`. -/
lemma blockComplianceVal_def {M N Didx Cidx k : Type*} [Fintype M] [Fintype N] [Fintype k]
    (B : M → Matrix N k ℝ) (κ : M → Matrix k k ℝ) (D : Matrix Didx N ℝ)
    (Cn : Matrix Cidx N ℝ) (g : Cidx → ℝ) (f : N → ℝ) (α : M → ℝ) :
    blockComplianceVal B κ D Cn g f α =
      sSup ((fun u : N → ℝ ↦
          ((2 * (f ⬝ᵥ u) - u ⬝ᵥ (blockStiffness B κ α *ᵥ u) : ℝ) : EReal)) ''
        {u | D *ᵥ u = 0 ∧ ∀ j, (Cn *ᵥ u) j ≤ g j}) := rfl

/-- Any primal-feasible displacement yields a lower bound on `blockComplianceVal`. -/
theorem le_blockComplianceVal {M N Didx Cidx k : Type*} [Fintype M] [Fintype N] [Fintype k]
    {B : M → Matrix N k ℝ} {κ : M → Matrix k k ℝ} {D : Matrix Didx N ℝ}
    {Cn : Matrix Cidx N ℝ} {g : Cidx → ℝ} {f : N → ℝ} {α : M → ℝ} {u : N → ℝ}
    (hD : D *ᵥ u = 0) (hC : ∀ j, (Cn *ᵥ u) j ≤ g j) :
    ((2 * (f ⬝ᵥ u) - u ⬝ᵥ (blockStiffness B κ α *ᵥ u) : ℝ) : EReal) ≤
      blockComplianceVal B κ D Cn g f α :=
  le_sSup ⟨u, ⟨hD, hC⟩, rfl⟩

/-- Upper-bound characterization of `Papers.arxiv_2011_07732.blockComplianceVal`. -/
theorem blockComplianceVal_le_iff {M N Didx Cidx k : Type*} [Fintype M] [Fintype N] [Fintype k]
    {B : M → Matrix N k ℝ} {κ : M → Matrix k k ℝ} {D : Matrix Didx N ℝ}
    {Cn : Matrix Cidx N ℝ} {g : Cidx → ℝ} {f : N → ℝ} {α : M → ℝ} {a : EReal} :
    blockComplianceVal B κ D Cn g f α ≤ a ↔
      ∀ u, D *ᵥ u = 0 → (∀ j, (Cn *ᵥ u) j ≤ g j) →
        ((2 * (f ⬝ᵥ u) - u ⬝ᵥ (blockStiffness B κ α *ᵥ u) : ℝ) : EReal) ≤ a := by
  rw [blockComplianceVal_def, sSup_le_iff]
  exact ⟨fun h u hD hC ↦ h _ ⟨u, ⟨hD, hC⟩, rfl⟩,
    fun h y ⟨u, ⟨hD, hC⟩, hy⟩ ↦ hy ▸ h u hD hC⟩

/-- Extended-real dual compliance value `inf { ∑ e, w e - 2 gᵀ r | BlockDualFeasible ... }`. -/
def blockDualVal {M N Didx Cidx k : Type*} [Fintype M] [Fintype Didx] [Fintype Cidx]
    [Fintype k] [DecidableEq k] (B : M → Matrix N k ℝ) (κ : M → Matrix k k ℝ)
    (D : Matrix Didx N ℝ) (Cn : Matrix Cidx N ℝ) (g : Cidx → ℝ) (f : N → ℝ)
    (α : M → ℝ) : EReal :=
  sInf ((fun d : (M → ℝ) × (M → k → ℝ) × (Didx → ℝ) × (Cidx → ℝ) ↦
      ((∑ e, d.1 e - 2 * (g ⬝ᵥ d.2.2.2) : ℝ) : EReal)) ''
    {d | BlockDualFeasible B κ D Cn f α d.1 d.2.1 d.2.2.1 d.2.2.2})

/-- Definitional equality for `Papers.arxiv_2011_07732.blockDualVal`. -/
lemma blockDualVal_def {M N Didx Cidx k : Type*} [Fintype M] [Fintype Didx] [Fintype Cidx]
    [Fintype k] [DecidableEq k] (B : M → Matrix N k ℝ) (κ : M → Matrix k k ℝ)
    (D : Matrix Didx N ℝ) (Cn : Matrix Cidx N ℝ) (g : Cidx → ℝ) (f : N → ℝ)
    (α : M → ℝ) :
    blockDualVal B κ D Cn g f α =
      sInf ((fun d : (M → ℝ) × (M → k → ℝ) × (Didx → ℝ) × (Cidx → ℝ) ↦
          ((∑ e, d.1 e - 2 * (g ⬝ᵥ d.2.2.2) : ℝ) : EReal)) ''
        {d | BlockDualFeasible B κ D Cn f α d.1 d.2.1 d.2.2.1 d.2.2.2}) := rfl

/-- Any dual-feasible tuple `(w, s, t, r)` yields an upper bound on
`Papers.arxiv_2011_07732.blockDualVal`. -/
theorem blockDualVal_le_of_feasible {M N Didx Cidx k : Type*} [Fintype M] [Fintype Didx]
    [Fintype Cidx] [Fintype k] [DecidableEq k] {B : M → Matrix N k ℝ} {κ : M → Matrix k k ℝ}
    {D : Matrix Didx N ℝ} {Cn : Matrix Cidx N ℝ} {g : Cidx → ℝ} {f : N → ℝ} {α w : M → ℝ}
    {s : M → k → ℝ} {t : Didx → ℝ} {r : Cidx → ℝ}
    (hd : BlockDualFeasible B κ D Cn f α w s t r) :
    blockDualVal B κ D Cn g f α ≤ ((∑ e, w e - 2 * (g ⬝ᵥ r) : ℝ) : EReal) :=
  sInf_le ⟨(w, s, t, r), hd, rfl⟩

/-- Lower-bound characterization of `Papers.arxiv_2011_07732.blockDualVal`. -/
theorem le_blockDualVal_iff {M N Didx Cidx k : Type*} [Fintype M] [Fintype Didx] [Fintype Cidx]
    [Fintype k] [DecidableEq k] {B : M → Matrix N k ℝ} {κ : M → Matrix k k ℝ}
    {D : Matrix Didx N ℝ} {Cn : Matrix Cidx N ℝ} {g : Cidx → ℝ} {f : N → ℝ} {α : M → ℝ}
    {a : EReal} :
    a ≤ blockDualVal B κ D Cn g f α ↔
      ∀ w s t r, BlockDualFeasible B κ D Cn f α w s t r →
        a ≤ ((∑ e, w e - 2 * (g ⬝ᵥ r) : ℝ) : EReal) := by
  rw [blockDualVal_def, le_sInf_iff]
  exact ⟨fun h w s t r hd ↦ h _ ⟨(w, s, t, r), hd, rfl⟩,
    fun h y ⟨d, hd, hy⟩ ↦ hy ▸ h d.1 d.2.1 d.2.2.1 d.2.2.2 hd⟩

end PrimalDualDefs

/-! ### 3. Unconditional Weak Duality -/

section WeakDuality

private lemma dotProduct_mulVec_comm_of_isSymm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (x y : ι → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  calc
    x ⬝ᵥ (A *ᵥ y) = (x ᵥ* A) ⬝ᵥ y := Matrix.dotProduct_mulVec x A y
    _ = (Aᵀ *ᵥ x) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
    _ = (A *ᵥ x) ⬝ᵥ y := by rw [hA.eq]
    _ = y ⬝ᵥ (A *ᵥ x) := dotProduct_comm _ _

private lemma transpose_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

private lemma two_dotProduct_sub_mul_le_of_posDef {k : Type*} [Fintype k] [DecidableEq k]
    {κ : Matrix k k ℝ} (hκ : κ.PosDef) {α w : ℝ} (hα : 0 ≤ α) (hw : 0 ≤ w)
    {s : k → ℝ} (hsw : s ⬝ᵥ (κ⁻¹ *ᵥ s) ≤ w * α) (c : k → ℝ) :
    2 * (s ⬝ᵥ c) - α * (c ⬝ᵥ (κ *ᵥ c)) ≤ w := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [mul_zero] at hsw
    have hs0 : s = 0 := by
      by_contra hne
      have hpos : 0 < s ⬝ᵥ (κ⁻¹ *ᵥ s) := by
        simpa only [star_trivial] using hκ.inv.dotProduct_mulVec_pos hne
      linarith
    simp [hs0, hw]
  · have hdet : IsUnit κ.det := (Matrix.isUnit_iff_isUnit_det κ).mp hκ.isUnit
    have hκ_inv : κ *ᵥ (κ⁻¹ *ᵥ s) = s := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv κ hdet, Matrix.one_mulVec]
    have hκ_symm : κ.IsSymm := Matrix.isHermitian_iff_isSymm.mp hκ.isHermitian
    let v : k → ℝ := κ⁻¹ *ᵥ s - α • c
    have hquad_nn : 0 ≤ v ⬝ᵥ (κ *ᵥ v) := by
      simpa only [star_trivial] using hκ.posSemidef.dotProduct_mulVec_nonneg v
    have hcross : (κ⁻¹ *ᵥ s) ⬝ᵥ (κ *ᵥ c) = s ⬝ᵥ c := by
      rw [dotProduct_mulVec_comm_of_isSymm hκ_symm, hκ_inv, dotProduct_comm]
    have hquad_eq :
        v ⬝ᵥ (κ *ᵥ v) =
          s ⬝ᵥ (κ⁻¹ *ᵥ s) - 2 * α * (s ⬝ᵥ c) + α ^ 2 * (c ⬝ᵥ (κ *ᵥ c)) := by
      simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hκ_inv, hcross, dotProduct_comm (κ⁻¹ *ᵥ s) s,
        dotProduct_comm c s]
      ring
    have hmul : α * (2 * (s ⬝ᵥ c) - α * (c ⬝ᵥ (κ *ᵥ c))) ≤ α * w := by
      linarith
    exact le_of_mul_le_mul_left hmul hα_pos

private lemma neg_dotProduct_mulVec_le_of_nonpos {Cidx N : Type*} [Fintype Cidx] [Fintype N]
    {Cn : Matrix Cidx N ℝ} {g : Cidx → ℝ} {u : N → ℝ} {r : Cidx → ℝ}
    (hr : ∀ j, r j ≤ 0) (hC : ∀ j, (Cn *ᵥ u) j ≤ g j) :
    -(r ⬝ᵥ (Cn *ᵥ u)) ≤ -(g ⬝ᵥ r) := by
  have hnonpos : ∑ j : Cidx, r j * (g j - (Cn *ᵥ u) j) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hr j) (sub_nonneg.mpr (hC j))
  have hexp : ∑ j : Cidx, r j * (g j - (Cn *ᵥ u) j) = g ⬝ᵥ r - r ⬝ᵥ (Cn *ᵥ u) := by
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
    refine congrArg (· - _) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  linarith

private lemma dotProduct_mulVec_of_eq_add_transpose {N Didx Cidx : Type*}
    [Fintype N] [Fintype Didx] [Fintype Cidx] {K : Matrix N N ℝ} {D : Matrix Didx N ℝ}
    {Cn : Matrix Cidx N ℝ} {f : N → ℝ} {u v : N → ℝ} {t : Didx → ℝ} {r : Cidx → ℝ}
    (hD : D *ᵥ u = 0) (hbal : K *ᵥ v = f + Dᵀ *ᵥ t + Cnᵀ *ᵥ r) :
    u ⬝ᵥ (K *ᵥ v) = f ⬝ᵥ u + r ⬝ᵥ (Cn *ᵥ u) := by
  have h1 := congrArg (u ⬝ᵥ ·) hbal
  simp only [dotProduct_add] at h1
  have hDu : u ⬝ᵥ (Dᵀ *ᵥ t) = 0 := by
    rw [dotProduct_comm, transpose_mulVec_dotProduct, hD, dotProduct_zero]
  have hCu : u ⬝ᵥ (Cnᵀ *ᵥ r) = r ⬝ᵥ (Cn *ᵥ u) := by
    rw [dotProduct_comm, transpose_mulVec_dotProduct]
  rw [dotProduct_comm u f, hDu, hCu] at h1
  linarith

/-- Unconditional weak Lagrange duality for block-assembled quadratic compliance under positive
definite constitutive blocks `hκ : ∀ e, (κ e).PosDef` and nonnegative weights `hα : ∀ e, 0 ≤ α e`.
-/
theorem blockComplianceVal_le_blockDualVal {M N Didx Cidx k : Type*}
    [Fintype M] [Fintype N] [Fintype Didx] [Fintype Cidx] [Fintype k] [DecidableEq k]
    (B : M → Matrix N k ℝ) (κ : M → Matrix k k ℝ) (D : Matrix Didx N ℝ)
    (Cn : Matrix Cidx N ℝ) (g : Cidx → ℝ) (f : N → ℝ) (α : M → ℝ)
    (hκ : ∀ e, (κ e).PosDef) (hα : ∀ e, 0 ≤ α e) :
    blockComplianceVal B κ D Cn g f α ≤ blockDualVal B κ D Cn g f α := by
  rw [blockComplianceVal_le_iff]
  intro u hD hC
  rw [le_blockDualVal_iff]
  intro w s t r hd
  rcases blockDualFeasible_iff.mp hd with ⟨hw, hsw, hbal, hr⟩
  rw [EReal.coe_le_coe_iff]
  have hbal_dot :
      ∑ e : M, s e ⬝ᵥ ((B e)ᵀ *ᵥ u) = f ⬝ᵥ u + r ⬝ᵥ (Cn *ᵥ u) := by
    have h1 := congrArg (· ⬝ᵥ u) hbal
    simp only [sum_dotProduct, add_dotProduct] at h1
    have hlhs :
        ∑ e : M, (B e *ᵥ s e) ⬝ᵥ u = ∑ e : M, s e ⬝ᵥ ((B e)ᵀ *ᵥ u) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [dotProduct_comm, ← transpose_mulVec_dotProduct (B e) u (s e), dotProduct_comm]
    have hrhs_D : (Dᵀ *ᵥ t) ⬝ᵥ u = 0 := by
      rw [transpose_mulVec_dotProduct, hD, dotProduct_zero]
    have hrhs_C : (Cnᵀ *ᵥ r) ⬝ᵥ u = r ⬝ᵥ (Cn *ᵥ u) :=
      transpose_mulVec_dotProduct Cn r u
    linarith
  have hcontact := neg_dotProduct_mulVec_le_of_nonpos hr hC
  have hsum_bound :
      ∑ e : M, (2 * (s e ⬝ᵥ ((B e)ᵀ *ᵥ u)) -
          α e * (((B e)ᵀ *ᵥ u) ⬝ᵥ (κ e *ᵥ ((B e)ᵀ *ᵥ u)))) ≤
        ∑ e : M, w e :=
    Finset.sum_le_sum fun e _ ↦
      two_dotProduct_sub_mul_le_of_posDef (hκ e) (hα e) (hw e) (hsw e) ((B e)ᵀ *ᵥ u)
  rw [dotProduct_blockStiffness_mulVec]
  have hid :
      2 * (f ⬝ᵥ u) - ∑ e : M, α e * (((B e)ᵀ *ᵥ u) ⬝ᵥ (κ e *ᵥ ((B e)ᵀ *ᵥ u))) =
        (∑ e : M, (2 * (s e ⬝ᵥ ((B e)ᵀ *ᵥ u)) -
          α e * (((B e)ᵀ *ᵥ u) ⬝ᵥ (κ e *ᵥ ((B e)ᵀ *ᵥ u))))) - 2 * (r ⬝ᵥ (Cn *ᵥ u)) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  linarith

end WeakDuality

/-! ### 4. KKT Equilibrium Attainment and General Quadratic Strong Duality -/

section GeneralQuadraticDuality

/-- When a positive semidefinite quadratic compliance problem is feasible (`hfeas`) and has
finite primal supremum (`hlt`), there exists a primal-dual KKT equilibrium `(uStar, t, r)`
attaining the compliance supremum, without requiring Slater qualification. -/
theorem exists_isQPKKT_equilibrium_of_compliance_lt_top {N Didx Cidx : Type*}
    [Fintype N] [Fintype Didx] [Fintype Cidx]
    (K : Matrix N N ℝ) (D : Matrix Didx N ℝ) (Cn : Matrix Cidx N ℝ)
    (g : Cidx → ℝ) (f : N → ℝ) (hK : K.PosSemidef)
    (hfeas : ∃ u : N → ℝ, D *ᵥ u = 0 ∧ ∀ j, (Cn *ᵥ u) j ≤ g j)
    (hlt : sSup ((fun u : N → ℝ ↦ ((2 * (f ⬝ᵥ u) - u ⬝ᵥ (K *ᵥ u) : ℝ) : EReal)) ''
      {u | D *ᵥ u = 0 ∧ ∀ j, (Cn *ᵥ u) j ≤ g j}) < ⊤) :
    ∃ (uStar : N → ℝ) (t : Didx → ℝ) (r : Cidx → ℝ),
      D *ᵥ uStar = 0 ∧
      (∀ j, (Cn *ᵥ uStar) j ≤ g j) ∧
      (∀ j, r j ≤ 0) ∧
      r ⬝ᵥ (g - Cn *ᵥ uStar) = 0 ∧
      K *ᵥ uStar = f + Dᵀ *ᵥ t + Cnᵀ *ᵥ r ∧
      ((2 * (f ⬝ᵥ uStar) - uStar ⬝ᵥ (K *ᵥ uStar) : ℝ) : EReal) =
        sSup ((fun u : N → ℝ ↦ ((2 * (f ⬝ᵥ u) - u ⬝ᵥ (K *ᵥ u) : ℝ) : EReal)) ''
          {u | D *ᵥ u = 0 ∧ ∀ j, (Cn *ᵥ u) j ≤ g j}) := by
  let S : Set EReal :=
    (fun u : N → ℝ ↦ ((2 * (f ⬝ᵥ u) - u ⬝ᵥ (K *ᵥ u) : ℝ) : EReal)) ''
      {u | D *ᵥ u = 0 ∧ ∀ j, (Cn *ᵥ u) j ≤ g j}
  obtain ⟨u₀, hu₀_D, hu₀_C⟩ := hfeas
  have hu₀_le : ((2 * (f ⬝ᵥ u₀) - u₀ ⬝ᵥ (K *ᵥ u₀) : ℝ) : EReal) ≤ sSup S :=
    le_sSup ⟨u₀, ⟨hu₀_D, hu₀_C⟩, rfl⟩
  have hne_bot : sSup S ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hu₀_le)
  have hcoe : ((sSup S).toReal : EReal) = sSup S := EReal.coe_toReal hlt.ne hne_bot
  let M_val : ℝ := (sSup S).toReal
  have hM_bound : ∀ u : N → ℝ, D *ᵥ u = 0 → (∀ j, (Cn *ᵥ u) j ≤ g j) →
      2 * (f ⬝ᵥ u) - u ⬝ᵥ (K *ᵥ u) ≤ M_val := by
    intro u hD hC
    have hle : ((2 * (f ⬝ᵥ u) - u ⬝ᵥ (K *ᵥ u) : ℝ) : EReal) ≤ (M_val : EReal) := by
      rw [hcoe]
      exact le_sSup ⟨u, ⟨hD, hC⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mp hle
  let A_comb : Matrix ((Didx ⊕ Didx) ⊕ Cidx) N ℝ :=
    Matrix.of fun i j ↦ match i with
      | Sum.inl (Sum.inl d) => D d j
      | Sum.inl (Sum.inr d) => -D d j
      | Sum.inr c => Cn c j
  let b_comb : (Didx ⊕ Didx) ⊕ Cidx → ℝ := Sum.elim (Sum.elim 0 0) g
  have hA_inl_inl (u : N → ℝ) (d : Didx) :
      (A_comb *ᵥ u) (Sum.inl (Sum.inl d)) = (D *ᵥ u) d := by
    simp [A_comb, mulVec, dotProduct]
  have hA_inl_inr (u : N → ℝ) (d : Didx) :
      (A_comb *ᵥ u) (Sum.inl (Sum.inr d)) = -(D *ᵥ u) d := by
    simp [A_comb, mulVec, dotProduct, Finset.sum_neg_distrib]
  have hA_inr (u : N → ℝ) (j : Cidx) :
      (A_comb *ᵥ u) (Sum.inr j) = (Cn *ᵥ u) j := by
    simp [A_comb, mulVec, dotProduct]
  have hfeas_iff (u : N → ℝ) :
      IsQPFeasible A_comb b_comb u ↔ D *ᵥ u = 0 ∧ ∀ j, (Cn *ᵥ u) j ≤ g j := by
    rw [isQPFeasible_iff]
    constructor
    · intro h
      refine ⟨funext fun d ↦ ?_, fun j ↦ ?_⟩
      · rw [Pi.zero_apply]
        have h1 : (D *ᵥ u) d ≤ 0 := by
          simpa [b_comb, hA_inl_inl, Pi.zero_apply] using h (Sum.inl (Sum.inl d))
        have h2 : -(D *ᵥ u) d ≤ 0 := by
          simpa [b_comb, hA_inl_inr, Pi.zero_apply] using h (Sum.inl (Sum.inr d))
        linarith
      · simpa [b_comb, hA_inr] using h (Sum.inr j)
    · rintro ⟨hD, hC⟩ i
      rcases i with (d | d) | j
      · simp [b_comb, hA_inl_inl, hD]
      · simp [b_comb, hA_inl_inr, hD]
      · simpa [b_comb, hA_inr] using hC j
  let H : Matrix N N ℝ := (2 : ℝ) • K
  let grad : N → ℝ := (-2 : ℝ) • f
  have hqp_eq (u : N → ℝ) : qpObj H grad u = -(2 * (f ⬝ᵥ u) - u ⬝ᵥ (K *ᵥ u)) := by
    rw [qpObj_def]
    simp only [H, grad, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hfeas_qp : ∃ u : N → ℝ, IsQPFeasible A_comb b_comb u :=
    ⟨u₀, (hfeas_iff u₀).mpr ⟨hu₀_D, hu₀_C⟩⟩
  have hbdd : BddBelow (qpObj H grad '' qpFeasibleSet A_comb b_comb) := by
    refine ⟨-M_val, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_qpFeasibleSet_iff, hfeas_iff] at hu
    rw [hqp_eq]
    exact neg_le_neg (hM_bound u hu.1 hu.2)
  obtain ⟨uStar, huStar_opt⟩ :=
    exists_isQPPrimalOpt_of_bddBelow H grad A_comb b_comb hfeas_qp hbdd
  have hK_symm : K.IsSymm := Matrix.isHermitian_iff_isSymm.mp hK.isHermitian
  have hH_symm : H.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, hK_symm.eq]
  obtain ⟨lam, hKKT⟩ := exists_isQPKKT_of_isQPPrimalOpt hH_symm huStar_opt
  have huStar_feas : D *ᵥ uStar = 0 ∧ ∀ j, (Cn *ᵥ uStar) j ≤ g j :=
    (hfeas_iff uStar).mp hKKT.feasible
  let t : Didx → ℝ := fun d ↦
    -(1 / 2 : ℝ) * (lam (Sum.inl (Sum.inl d)) - lam (Sum.inl (Sum.inr d)))
  let r : Cidx → ℝ := fun j ↦ -(1 / 2 : ℝ) * lam (Sum.inr j)
  have hA_trans (n : N) :
      (A_combᵀ *ᵥ lam) n =
        (Dᵀ *ᵥ fun d ↦ lam (Sum.inl (Sum.inl d)) - lam (Sum.inl (Sum.inr d))) n +
          (Cnᵀ *ᵥ fun j ↦ lam (Sum.inr j)) n := by
    simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, A_comb, Matrix.of_apply]
    have hd :
        (∑ x : Didx, D x n * lam (Sum.inl (Sum.inl x))) +
            ∑ x : Didx, -D x n * lam (Sum.inl (Sum.inr x)) =
          ∑ x : Didx, D x n * (lam (Sum.inl (Sum.inl x)) - lam (Sum.inl (Sum.inr x))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hd]
  have hstat : K *ᵥ uStar = f + Dᵀ *ᵥ t + Cnᵀ *ᵥ r := by
    ext n
    have h0 := congr_fun hKKT.stationarity n
    simp only [Pi.add_apply, Pi.zero_apply, H, grad, Pi.smul_apply, Matrix.smul_mulVec,
      smul_eq_mul] at h0
    rw [hA_trans] at h0
    have ht_eq : (Dᵀ *ᵥ t) n =
        -(1 / 2 : ℝ) * (Dᵀ *ᵥ fun d ↦ lam (Sum.inl (Sum.inl d)) - lam (Sum.inl (Sum.inr d))) n := by
      simp only [mulVec, dotProduct, t]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    have hr_eq : (Cnᵀ *ᵥ r) n = -(1 / 2 : ℝ) * (Cnᵀ *ᵥ fun j ↦ lam (Sum.inr j)) n := by
      simp only [mulVec, dotProduct, r]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [Pi.add_apply]
    linarith
  have hr_nonpos : ∀ j, r j ≤ 0 := fun j ↦ by
    dsimp [r]
    linarith [hKKT.lam_nonneg (Sum.inr j)]
  have hcomp : r ⬝ᵥ (g - Cn *ᵥ uStar) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := hKKT.comp_slack (Sum.inr j)
    rw [hA_inr] at hj
    change r j * (g j - (Cn *ᵥ uStar) j) = 0
    have hfac : r j * (g j - (Cn *ᵥ uStar) j) =
        (1 / 2 : ℝ) * (lam (Sum.inr j) * ((Cn *ᵥ uStar) j - b_comb (Sum.inr j))) := by
      dsimp [r, b_comb]
      ring
    rw [hfac, hj, mul_zero]
  have hsup_eq : ((2 * (f ⬝ᵥ uStar) - uStar ⬝ᵥ (K *ᵥ uStar) : ℝ) : EReal) = sSup S := by
    refine le_antisymm (le_sSup ⟨uStar, huStar_feas, rfl⟩) ?_
    refine sSup_le ?_
    rintro _ ⟨u, ⟨hD, hC⟩, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hopt := huStar_opt.le_of_feasible ((hfeas_iff u).mpr ⟨hD, hC⟩)
    rw [hqp_eq, hqp_eq] at hopt
    linarith
  exact ⟨uStar, t, r, huStar_feas.1, huStar_feas.2, hr_nonpos, hcomp, hstat, hsup_eq⟩

/-- Strong duality between quadratic compliance maximization and equilibrium-constrained dual
minimization for any positive semidefinite matrix `K`, with no Slater qualification. -/
theorem quadratic_compliance_eq_equilibriumDualVal {N Didx Cidx : Type*}
    [Fintype N] [Fintype Didx] [Fintype Cidx]
    (K : Matrix N N ℝ) (D : Matrix Didx N ℝ) (Cn : Matrix Cidx N ℝ)
    (g : Cidx → ℝ) (f : N → ℝ) (hK : K.PosSemidef)
    (hfeas : ∃ u : N → ℝ, D *ᵥ u = 0 ∧ ∀ j, (Cn *ᵥ u) j ≤ g j) :
    sSup ((fun u : N → ℝ ↦ ((2 * (f ⬝ᵥ u) - u ⬝ᵥ (K *ᵥ u) : ℝ) : EReal)) ''
        {u | D *ᵥ u = 0 ∧ ∀ j, (Cn *ᵥ u) j ≤ g j}) =
      sInf ((fun d : (N → ℝ) × (Didx → ℝ) × (Cidx → ℝ) ↦
          ((d.1 ⬝ᵥ (K *ᵥ d.1) - 2 * (g ⬝ᵥ d.2.2) : ℝ) : EReal)) ''
        {d | K *ᵥ d.1 = f + Dᵀ *ᵥ d.2.1 + Cnᵀ *ᵥ d.2.2 ∧ ∀ j, d.2.2 j ≤ 0}) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨u, ⟨hD, hC⟩, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨⟨v, t, r⟩, ⟨hbal, hr⟩, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hK_symm : K.IsSymm := Matrix.isHermitian_iff_isSymm.mp hK.isHermitian
    have hquad_nn : 0 ≤ (v - u) ⬝ᵥ (K *ᵥ (v - u)) := by
      simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg (v - u)
    have hquad_exp :
        (v - u) ⬝ᵥ (K *ᵥ (v - u)) =
          v ⬝ᵥ (K *ᵥ v) - 2 * (u ⬝ᵥ (K *ᵥ v)) + u ⬝ᵥ (K *ᵥ u) := by
      simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
      rw [dotProduct_mulVec_comm_of_isSymm hK_symm v u]
      ring
    have hbal_u := dotProduct_mulVec_of_eq_add_transpose hD hbal
    have hcontact := neg_dotProduct_mulVec_le_of_nonpos hr hC
    linarith
  · rcases eq_top_or_lt_top
        (sSup ((fun u : N → ℝ ↦ ((2 * (f ⬝ᵥ u) - u ⬝ᵥ (K *ᵥ u) : ℝ) : EReal)) ''
          {u | D *ᵥ u = 0 ∧ ∀ j, (Cn *ᵥ u) j ≤ g j})) with htop | hlt
    · rw [htop]
      exact le_top
    · obtain ⟨uStar, t, r, hD, _, hr, hcomp, hbal, hsup⟩ :=
        exists_isQPKKT_equilibrium_of_compliance_lt_top K D Cn g f hK hfeas hlt
      rw [← hsup]
      have hmem :
          ((uStar ⬝ᵥ (K *ᵥ uStar) - 2 * (g ⬝ᵥ r) : ℝ) : EReal) ∈
            (fun d : (N → ℝ) × (Didx → ℝ) × (Cidx → ℝ) ↦
                ((d.1 ⬝ᵥ (K *ᵥ d.1) - 2 * (g ⬝ᵥ d.2.2) : ℝ) : EReal)) ''
              {d | K *ᵥ d.1 = f + Dᵀ *ᵥ d.2.1 + Cnᵀ *ᵥ d.2.2 ∧ ∀ j, d.2.2 j ≤ 0} :=
        ⟨(uStar, t, r), ⟨hbal, hr⟩, rfl⟩
      refine (sInf_le hmem).trans_eq ?_
      have hbal_u := dotProduct_mulVec_of_eq_add_transpose hD hbal
      have hr_eq : r ⬝ᵥ (Cn *ᵥ uStar) = g ⬝ᵥ r := by
        have hsub : r ⬝ᵥ g - r ⬝ᵥ (Cn *ᵥ uStar) = 0 := by
          rw [← dotProduct_sub]
          exact hcomp
        rw [dotProduct_comm r g] at hsub
        linarith
      congr 1
      linarith

end GeneralQuadraticDuality

/-! ### 5. Strong Duality for Block-Assembled Compliance -/

section StrongDuality

/-- Strong Lagrange duality `blockComplianceVal B κ D Cn g f α = blockDualVal B κ D Cn g f α`
for finite-dimensional block-assembled quadratic compliance with positive definite constitutive
blocks `hκ : ∀ e, (κ e).PosDef`, nonnegative element weights `hα : ∀ e, 0 ≤ α e`, and a
feasible primal displacement `hfeas`. -/
theorem blockComplianceVal_eq_blockDualVal {M N Didx Cidx k : Type*}
    [Fintype M] [Fintype N] [Fintype Didx] [Fintype Cidx] [Fintype k] [DecidableEq k]
    (B : M → Matrix N k ℝ) (κ : M → Matrix k k ℝ) (D : Matrix Didx N ℝ)
    (Cn : Matrix Cidx N ℝ) (g : Cidx → ℝ) (f : N → ℝ) (α : M → ℝ)
    (hκ : ∀ e, (κ e).PosDef) (hα : ∀ e, 0 ≤ α e)
    (hfeas : ∃ u : N → ℝ, D *ᵥ u = 0 ∧ ∀ j, (Cn *ᵥ u) j ≤ g j) :
    blockComplianceVal B κ D Cn g f α = blockDualVal B κ D Cn g f α := by
  refine le_antisymm (blockComplianceVal_le_blockDualVal B κ D Cn g f α hκ hα) ?_
  have hK : (blockStiffness B κ α).PosSemidef :=
    posSemidef_blockStiffness B (fun e ↦ (hκ e).posSemidef) hα
  rw [blockComplianceVal_def,
    quadratic_compliance_eq_equilibriumDualVal (blockStiffness B κ α) D Cn g f hK hfeas]
  refine le_sInf ?_
  rintro _ ⟨⟨u, t, r⟩, ⟨hbal, hr⟩, rfl⟩
  let s : M → k → ℝ := fun e ↦ α e • (κ e *ᵥ ((B e)ᵀ *ᵥ u))
  let w : M → ℝ := fun e ↦ α e * (((B e)ᵀ *ᵥ u) ⬝ᵥ (κ e *ᵥ ((B e)ᵀ *ᵥ u)))
  have hd_feas : BlockDualFeasible B κ D Cn f α w s t r := by
    refine blockDualFeasible_iff.mpr ⟨?_, ?_, ?_, hr⟩
    · intro e
      have hnn : 0 ≤ ((B e)ᵀ *ᵥ u) ⬝ᵥ (κ e *ᵥ ((B e)ᵀ *ᵥ u)) := by
        simpa only [star_trivial] using (hκ e).posSemidef.dotProduct_mulVec_nonneg ((B e)ᵀ *ᵥ u)
      exact mul_nonneg (hα e) hnn
    · intro e
      have hdet : IsUnit (κ e).det := (Matrix.isUnit_iff_isUnit_det (κ e)).mp (hκ e).isUnit
      have hinv : (κ e)⁻¹ *ᵥ s e = α e • ((B e)ᵀ *ᵥ u) := by
        dsimp [s]
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (κ e) hdet,
          Matrix.one_mulVec]
      rw [hinv]
      dsimp [s, w]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm (κ e *ᵥ ((B e)ᵀ *ᵥ u))]
      exact le_of_eq (by ring)
    · have hsum : ∑ e : M, B e *ᵥ s e = blockStiffness B κ α *ᵥ u := by
        rw [blockStiffness_def, Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        dsimp [s]
        rw [Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hsum, hbal]
  refine (blockDualVal_le_of_feasible hd_feas).trans_eq ?_
  congr 1
  rw [dotProduct_blockStiffness_mulVec]

end StrongDuality

end Papers.arxiv_2011_07732

end

end
