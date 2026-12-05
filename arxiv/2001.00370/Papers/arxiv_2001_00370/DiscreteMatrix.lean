module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Miguel de Oliveira Vilaca, Bryan
   Gomez-Vargas, Sarvesh Kumar, Ricardo Ruiz-Baier, Nitesh Verma, "Stability analysis for a new
   model of multispecies convection-diffusion-reaction in poroelastic tissue", arXiv:2001.00370,
   https://arxiv.org/abs/2001.00370, DOI: https://doi.org/10.1016/j.apm.2020.04.014. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2001_00370.DiscreteScheme

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repaired Finite-Dimensional Block Linear System for the Mixed FEM Scheme

Formalizes the basis-expanded block matrix formulation of Section 3 of De Oliveira Vilaca,
Gomez-Vargas, Kumar, Ruiz-Baier, and Verma (`arXiv:2001.00370`) over the five-block unknown
space `Fin N₁ ⊕ Fin N₃ ⊕ Fin N₂ ⊕ (Fin N₄ ⊕ Fin N₄)`.

## Main declarations

* `gramMatrix`, `gramMatrix_apply`, `gramMatrix_mulVec`, `gramMatrix_transpose_mulVec`.
* `repairedBlockMatrix`, `repairedRhsVector`, and the five block-row `mulVec` lemmas
  `repairedBlockMatrix_mulVec_{u,p,psi,w1,w2}`.
* `discreteCoupledStep_iff_repairedBlockMatrix_mulVec`: equivalence between the five discrete
  variational equations on spanned finite-dimensional subspaces and the repaired block matrix
  system `repairedBlockMatrix *ᵥ X = repairedRhsVector`.
* `isUnit_det_repairedBlockMatrix`, `existsUnique_repairedBlockMatrix_mulVec`: nonsingularity
  and unique solvability of the repaired block matrix under positive-definiteness of the
  displacement, coupled pressure/total-pressure, and species blocks.

## Source correspondence

- `z-for-arxiv.tex`, Section 3 (`sec:FE`, lines 799–855):
  basis expansions for `u_h^s, ψ_h, p_h, w_{1,h}, w_{2,h}`, elementary matrix entries, and
  block linear system `A X^{n+1} = H^n`.

## Formalization Notes

This module implements the repaired block matrix assembly consistent with `(3.1)`–`(3.6)`
(fixing the factor `2` on `U^n`, the `+Δt` diffusion signs, the `c_0 + α^2 / λ` storage weight,
the `J_2 = Δt J_g` load, the column placement of `Δt^2 B_1^T`, moving `F` to `H`, and
decoupling the `(W_1, W_2)` species rows with `M_4 W_2^n`). Explicit counterexamples to each
printed discrepancy are proved in `DiscreteWitness.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00370

open ContinuousLinearMap Elasticity Matrix
open scoped Matrix

/-! ### 1. Galerkin Gram and Stiffness Matrices -/

section GramMatrices

/-- Galerkin Gram/stiffness matrix `(G)_{i,j} = B(e_j, f_i)` for a continuous bilinear form `B`
and finite basis families `e`, `f`. -/
def gramMatrix {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {m n : ℕ}
    (B : E →L[ℝ] E' →L[ℝ] ℝ) (e : Fin n → E) (f : Fin m → E') :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ B (e j) (f i)

/-- Entrywise evaluation of `gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {m n : ℕ}
    (B : E →L[ℝ] E' →L[ℝ] ℝ) (e : Fin n → E) (f : Fin m → E') (i : Fin m) (j : Fin n) :
    gramMatrix B e f i j = B (e j) (f i) := by rfl

/-- Action of `gramMatrix B e f` on a coefficient vector `c` evaluates `B` on the basis expansion
`∑ j, c j • e j` tested against `f i`. -/
theorem gramMatrix_mulVec {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {m n : ℕ}
    (B : E →L[ℝ] E' →L[ℝ] ℝ) (e : Fin n → E) (f : Fin m → E')
    (c : Fin n → ℝ) (i : Fin m) :
    (gramMatrix B e f *ᵥ c) i = B (∑ j, c j • e j) (f i) := by
  simp only [Matrix.mulVec, dotProduct, gramMatrix_apply, map_sum, map_smul,
    FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Action of `(gramMatrix B e f)ᵀ` on a coefficient vector `c` evaluates `B (e i)` on the basis
expansion `∑ j, c j • f j`. -/
theorem gramMatrix_transpose_mulVec {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {m n : ℕ}
    (B : E →L[ℝ] E' →L[ℝ] ℝ) (e : Fin n → E) (f : Fin m → E')
    (c : Fin m → ℝ) (i : Fin n) :
    ((gramMatrix B e f)ᵀ *ᵥ c) i = B (e i) (∑ j, c j • f j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, gramMatrix_apply, map_sum,
    map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end GramMatrices

/-! ### 2. Repaired Five-Block Matrix, Right-Hand Side, and Invertibility -/

section BlockMatrixDefs

variable {N₁ N₂ N₃ N₄ : ℕ}
  (M₁ A₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (B₁ : Matrix (Fin N₂) (Fin N₁) ℝ)
  (M₂ A₂ : Matrix (Fin N₃) (Fin N₃) ℝ) (B₂ : Matrix (Fin N₂) (Fin N₃) ℝ)
  (A₃ : Matrix (Fin N₂) (Fin N₂) ℝ)
  (M₄ A₄ A₅ : Matrix (Fin N₄) (Fin N₄) ℝ) (Δt : ℝ)

/-- Repaired five-block linear system matrix over
`Fin N₁ ⊕ Fin N₃ ⊕ Fin N₂ ⊕ (Fin N₄ ⊕ Fin N₄)` for the unknown ordering
`(U, P, Φ, (W₁, W₂))`. -/
def repairedBlockMatrix :
    Matrix (Fin N₁ ⊕ Fin N₃ ⊕ Fin N₂ ⊕ (Fin N₄ ⊕ Fin N₄))
      (Fin N₁ ⊕ Fin N₃ ⊕ Fin N₂ ⊕ (Fin N₄ ⊕ Fin N₄)) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl r, Sum.inl c => M₁ r c + A₁ r c
    | Sum.inl r, Sum.inr (Sum.inr (Sum.inl c)) => Δt ^ 2 * B₁ c r
    | Sum.inr (Sum.inl r), Sum.inr (Sum.inl c) => M₂ r c + A₂ r c
    | Sum.inr (Sum.inl r), Sum.inr (Sum.inr (Sum.inl c)) => -B₂ c r
    | Sum.inr (Sum.inr (Sum.inl r)), Sum.inl c => B₁ r c
    | Sum.inr (Sum.inr (Sum.inl r)), Sum.inr (Sum.inl c) => B₂ r c
    | Sum.inr (Sum.inr (Sum.inl r)), Sum.inr (Sum.inr (Sum.inl c)) => -A₃ r c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl r))), Sum.inr (Sum.inr (Sum.inr (Sum.inl c))) =>
        M₄ r c + A₄ r c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr r))), Sum.inr (Sum.inr (Sum.inr (Sum.inr c))) =>
        M₄ r c + A₅ r c
    | _, _ => 0

/-- Definitional unfolding of `repairedBlockMatrix`. -/
theorem repairedBlockMatrix_def :
    repairedBlockMatrix M₁ A₁ B₁ M₂ A₂ B₂ A₃ M₄ A₄ A₅ Δt =
    Matrix.of fun i j ↦ match i, j with
      | Sum.inl r, Sum.inl c => M₁ r c + A₁ r c
      | Sum.inl r, Sum.inr (Sum.inr (Sum.inl c)) => Δt ^ 2 * B₁ c r
      | Sum.inr (Sum.inl r), Sum.inr (Sum.inl c) => M₂ r c + A₂ r c
      | Sum.inr (Sum.inl r), Sum.inr (Sum.inr (Sum.inl c)) => -B₂ c r
      | Sum.inr (Sum.inr (Sum.inl r)), Sum.inl c => B₁ r c
      | Sum.inr (Sum.inr (Sum.inl r)), Sum.inr (Sum.inl c) => B₂ r c
      | Sum.inr (Sum.inr (Sum.inl r)), Sum.inr (Sum.inr (Sum.inl c)) => -A₃ r c
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl r))), Sum.inr (Sum.inr (Sum.inr (Sum.inl c))) =>
          M₄ r c + A₄ r c
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr r))), Sum.inr (Sum.inr (Sum.inr (Sum.inr c))) =>
          M₄ r c + A₅ r c
      | _, _ => 0 := by rfl

/-- Repaired five-block right-hand side vector over
`Fin N₁ ⊕ Fin N₃ ⊕ Fin N₂ ⊕ (Fin N₄ ⊕ Fin N₄)`. -/
def repairedRhsVector
    (Fvec : Fin N₁ → ℝ) (Gvec : Fin N₃ → ℝ) (J₁vec J₂vec : Fin N₄ → ℝ)
    (uCurr uPrev : Fin N₁ → ℝ) (pCurr : Fin N₃ → ℝ) (ψCurr : Fin N₂ → ℝ)
    (w₁Curr w₂Curr : Fin N₄ → ℝ) :
    Fin N₁ ⊕ Fin N₃ ⊕ Fin N₂ ⊕ (Fin N₄ ⊕ Fin N₄) → ℝ :=
  Sum.elim (Fvec + (2 : ℝ) • (M₁ *ᵥ uCurr) - M₁ *ᵥ uPrev)
    (Sum.elim (Gvec + M₂ *ᵥ pCurr - B₂ᵀ *ᵥ ψCurr)
      (Sum.elim 0
        (Sum.elim (J₁vec + M₄ *ᵥ w₁Curr) (J₂vec + M₄ *ᵥ w₂Curr))))

/-- Definitional unfolding of `repairedRhsVector`. -/
theorem repairedRhsVector_def
    (Fvec : Fin N₁ → ℝ) (Gvec : Fin N₃ → ℝ) (J₁vec J₂vec : Fin N₄ → ℝ)
    (uCurr uPrev : Fin N₁ → ℝ) (pCurr : Fin N₃ → ℝ) (ψCurr : Fin N₂ → ℝ)
    (w₁Curr w₂Curr : Fin N₄ → ℝ) :
    repairedRhsVector M₁ M₂ B₂ M₄ Fvec Gvec J₁vec J₂vec uCurr uPrev pCurr ψCurr w₁Curr w₂Curr =
    Sum.elim (Fvec + (2 : ℝ) • (M₁ *ᵥ uCurr) - M₁ *ᵥ uPrev)
      (Sum.elim (Gvec + M₂ *ᵥ pCurr - B₂ᵀ *ᵥ ψCurr)
        (Sum.elim 0
          (Sum.elim (J₁vec + M₄ *ᵥ w₁Curr) (J₂vec + M₄ *ᵥ w₂Curr)))) := by rfl

/-- Displacement block row of `repairedBlockMatrix *ᵥ X`. -/
@[simp, grind =]
theorem repairedBlockMatrix_mulVec_u
    (U : Fin N₁ → ℝ) (P : Fin N₃ → ℝ) (Φ : Fin N₂ → ℝ) (W₁ W₂ : Fin N₄ → ℝ) (i : Fin N₁) :
    (repairedBlockMatrix M₁ A₁ B₁ M₂ A₂ B₂ A₃ M₄ A₄ A₅ Δt *ᵥ
      Sum.elim U (Sum.elim P (Sum.elim Φ (Sum.elim W₁ W₂)))) (Sum.inl i) =
    ((M₁ + A₁) *ᵥ U) i + Δt ^ 2 * (B₁ᵀ *ᵥ Φ) i := by
  simp only [repairedBlockMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, Matrix.add_apply, Matrix.transpose_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fluid-pressure block row of `repairedBlockMatrix *ᵥ X`. -/
@[simp, grind =]
theorem repairedBlockMatrix_mulVec_p
    (U : Fin N₁ → ℝ) (P : Fin N₃ → ℝ) (Φ : Fin N₂ → ℝ) (W₁ W₂ : Fin N₄ → ℝ) (i : Fin N₃) :
    (repairedBlockMatrix M₁ A₁ B₁ M₂ A₂ B₂ A₃ M₄ A₄ A₅ Δt *ᵥ
      Sum.elim U (Sum.elim P (Sum.elim Φ (Sum.elim W₁ W₂)))) (Sum.inr (Sum.inl i)) =
    ((M₂ + A₂) *ᵥ P) i - (B₂ᵀ *ᵥ Φ) i := by
  simp only [repairedBlockMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, Matrix.add_apply, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- Total-pressure block row of `repairedBlockMatrix *ᵥ X`. -/
@[simp, grind =]
theorem repairedBlockMatrix_mulVec_psi
    (U : Fin N₁ → ℝ) (P : Fin N₃ → ℝ) (Φ : Fin N₂ → ℝ) (W₁ W₂ : Fin N₄ → ℝ) (i : Fin N₂) :
    (repairedBlockMatrix M₁ A₁ B₁ M₂ A₂ B₂ A₃ M₄ A₄ A₅ Δt *ᵥ
      Sum.elim U (Sum.elim P (Sum.elim Φ (Sum.elim W₁ W₂))))
        (Sum.inr (Sum.inr (Sum.inl i))) =
    (B₁ *ᵥ U) i + (B₂ *ᵥ P) i - (A₃ *ᵥ Φ) i := by
  simp only [repairedBlockMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
    neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc]

/-- First chemical species block row of `repairedBlockMatrix *ᵥ X`. -/
@[simp, grind =]
theorem repairedBlockMatrix_mulVec_w1
    (U : Fin N₁ → ℝ) (P : Fin N₃ → ℝ) (Φ : Fin N₂ → ℝ) (W₁ W₂ : Fin N₄ → ℝ) (i : Fin N₄) :
    (repairedBlockMatrix M₁ A₁ B₁ M₂ A₂ B₂ A₃ M₄ A₄ A₅ Δt *ᵥ
      Sum.elim U (Sum.elim P (Sum.elim Φ (Sum.elim W₁ W₂))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) =
    ((M₄ + A₄) *ᵥ W₁) i := by
  simp only [repairedBlockMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, Matrix.add_apply]

/-- Second chemical species block row of `repairedBlockMatrix *ᵥ X`. -/
@[simp, grind =]
theorem repairedBlockMatrix_mulVec_w2
    (U : Fin N₁ → ℝ) (P : Fin N₃ → ℝ) (Φ : Fin N₂ → ℝ) (W₁ W₂ : Fin N₄ → ℝ) (i : Fin N₄) :
    (repairedBlockMatrix M₁ A₁ B₁ M₂ A₂ B₂ A₃ M₄ A₄ A₅ Δt *ᵥ
      Sum.elim U (Sum.elim P (Sum.elim Φ (Sum.elim W₁ W₂))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) =
    ((M₄ + A₅) *ᵥ W₂) i := by
  simp only [repairedBlockMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
    Matrix.add_apply]

/-- Nonsingularity of `repairedBlockMatrix` under positive-definiteness of the displacement,
fluid-pressure/total-pressure coupled quadratic form, and chemical-species blocks. -/
theorem isUnit_det_repairedBlockMatrix (hΔt : Δt ≠ 0)
    (hU : ∀ U : Fin N₁ → ℝ, U ≠ 0 → 0 < dotProduct U ((M₁ + A₁) *ᵥ U))
    (hPΨ : ∀ (P : Fin N₃ → ℝ) (Φ : Fin N₂ → ℝ), (P ≠ 0 ∨ Φ ≠ 0) →
      0 < dotProduct P ((M₂ + A₂) *ᵥ P) - 2 * dotProduct Φ (B₂ *ᵥ P) +
        dotProduct Φ (A₃ *ᵥ Φ))
    (hW₁ : ∀ W₁ : Fin N₄ → ℝ, W₁ ≠ 0 → 0 < dotProduct W₁ ((M₄ + A₄) *ᵥ W₁))
    (hW₂ : ∀ W₂ : Fin N₄ → ℝ, W₂ ≠ 0 → 0 < dotProduct W₂ ((M₄ + A₅) *ᵥ W₂)) :
    IsUnit (repairedBlockMatrix M₁ A₁ B₁ M₂ A₂ B₂ A₃ M₄ A₄ A₅ Δt).det := by
  set M := repairedBlockMatrix M₁ A₁ B₁ M₂ A₂ B₂ A₃ M₄ A₄ A₅ Δt
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hker : M *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  set d := x - y
  set U : Fin N₁ → ℝ := fun i ↦ d (Sum.inl i)
  set P : Fin N₃ → ℝ := fun i ↦ d (Sum.inr (Sum.inl i))
  set Φ : Fin N₂ → ℝ := fun i ↦ d (Sum.inr (Sum.inr (Sum.inl i)))
  set W₁ : Fin N₄ → ℝ := fun i ↦ d (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
  set W₂ : Fin N₄ → ℝ := fun i ↦ d (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  have hd : d = Sum.elim U (Sum.elim P (Sum.elim Φ (Sum.elim W₁ W₂))) := by
    ext idx; rcases idx with i | (i | (i | (i | i))) <;> rfl
  rw [hd] at hker
  have hr1 : (M₁ + A₁) *ᵥ U + Δt ^ 2 • (B₁ᵀ *ᵥ Φ) = 0 := by
    ext i; simpa [M] using congrFun hker (Sum.inl i)
  have hr2 : (M₂ + A₂) *ᵥ P - B₂ᵀ *ᵥ Φ = 0 := by
    ext i; simpa [M] using congrFun hker (Sum.inr (Sum.inl i))
  have hr3 : B₁ *ᵥ U + B₂ *ᵥ P - A₃ *ᵥ Φ = 0 := by
    ext i; simpa [M] using congrFun hker (Sum.inr (Sum.inr (Sum.inl i)))
  have hr4 : (M₄ + A₄) *ᵥ W₁ = 0 := by
    ext i; simpa [M] using congrFun hker (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
  have hr5 : (M₄ + A₅) *ᵥ W₂ = 0 := by
    ext i; simpa [M] using congrFun hker (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  have hW₁0 : W₁ = 0 := by
    by_contra hne; have hpos := hW₁ W₁ hne; rw [hr4, dotProduct_zero] at hpos; linarith
  have hW₂0 : W₂ = 0 := by
    by_contra hne; have hpos := hW₂ W₂ hne; rw [hr5, dotProduct_zero] at hpos; linarith
  have hdot1 : dotProduct U ((M₁ + A₁) *ᵥ U) + Δt ^ 2 * dotProduct U (B₁ᵀ *ᵥ Φ) = 0 := by
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] using
      congrArg (dotProduct U) hr1
  have hdot2 : dotProduct P ((M₂ + A₂) *ᵥ P) - dotProduct P (B₂ᵀ *ᵥ Φ) = 0 := by
    simpa [dotProduct_sub, dotProduct_zero] using congrArg (dotProduct P) hr2
  have hdot3 : dotProduct Φ (B₁ *ᵥ U) + dotProduct Φ (B₂ *ᵥ P) - dotProduct Φ (A₃ *ᵥ Φ) = 0 := by
    simpa [dotProduct_sub, dotProduct_add, dotProduct_zero] using congrArg (dotProduct Φ) hr3
  have hB1 : dotProduct U (B₁ᵀ *ᵥ Φ) = dotProduct Φ (B₁ *ᵥ U) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hB2 : dotProduct P (B₂ᵀ *ᵥ Φ) = dotProduct Φ (B₂ *ᵥ P) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hΔt2_pos : 0 < Δt ^ 2 := sq_pos_of_ne_zero hΔt
  have hsum : (Δt ^ 2)⁻¹ * dotProduct U ((M₁ + A₁) *ᵥ U) +
      (dotProduct P ((M₂ + A₂) *ᵥ P) - 2 * dotProduct Φ (B₂ *ᵥ P) +
        dotProduct Φ (A₃ *ᵥ Φ)) = 0 := by
    have hmul := congrArg (fun t ↦ (Δt ^ 2)⁻¹ * t) hdot1
    rw [hB1] at hmul
    have hΔt2_ne : Δt ^ 2 ≠ 0 := hΔt2_pos.ne'
    have hsimp : (Δt ^ 2)⁻¹ * (dotProduct U ((M₁ + A₁) *ᵥ U) +
        Δt ^ 2 * dotProduct Φ (B₁ *ᵥ U)) =
        (Δt ^ 2)⁻¹ * dotProduct U ((M₁ + A₁) *ᵥ U) + dotProduct Φ (B₁ *ᵥ U) := by field_simp
    rw [hB2] at hdot2
    linarith
  have hU_nonneg : 0 ≤ (Δt ^ 2)⁻¹ * dotProduct U ((M₁ + A₁) *ᵥ U) := by
    by_cases hU0 : U = 0
    · simp [hU0]
    · exact mul_nonneg (inv_nonneg.mpr hΔt2_pos.le) (hU U hU0).le
  have hPΨ_nonneg : 0 ≤ dotProduct P ((M₂ + A₂) *ᵥ P) - 2 * dotProduct Φ (B₂ *ᵥ P) +
      dotProduct Φ (A₃ *ᵥ Φ) := by
    by_cases h0 : P = 0 ∧ Φ = 0
    · simp [h0.1, h0.2]
    · exact (hPΨ P Φ (by tauto)).le
  have hU0 : U = 0 := by
    by_contra hne
    have hpos : 0 < (Δt ^ 2)⁻¹ * dotProduct U ((M₁ + A₁) *ᵥ U) :=
      mul_pos (inv_pos.mpr hΔt2_pos) (hU U hne)
    linarith
  have hPΨ0 : P = 0 ∧ Φ = 0 := by
    by_contra hne
    linarith [hPΨ P Φ (by tauto)]
  have hd0 : d = 0 := by
    rw [hd, hU0, hPΨ0.1, hPΨ0.2, hW₁0, hW₂0]
    ext idx; rcases idx with i | (i | (i | (i | i))) <;> rfl
  exact sub_eq_zero.mp hd0

/-- Unique solvability of the repaired block linear system for every right-hand side vector
whenever the determinant is a unit. -/
theorem existsUnique_repairedBlockMatrix_mulVec
    (hdet : IsUnit (repairedBlockMatrix M₁ A₁ B₁ M₂ A₂ B₂ A₃ M₄ A₄ A₅ Δt).det)
    (H : Fin N₁ ⊕ Fin N₃ ⊕ Fin N₂ ⊕ (Fin N₄ ⊕ Fin N₄) → ℝ) :
    ∃! X, repairedBlockMatrix M₁ A₁ B₁ M₂ A₂ B₂ A₃ M₄ A₄ A₅ Δt *ᵥ X = H := by
  set M := repairedBlockMatrix M₁ A₁ B₁ M₂ A₂ B₂ A₃ M₄ A₄ A₅ Δt
  refine ⟨M⁻¹ *ᵥ H, ?_, ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · intro X hX
    calc
      X = (1 : Matrix _ _ ℝ) *ᵥ X := by rw [Matrix.one_mulVec]
      _ = (M⁻¹ * M) *ᵥ X := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = M⁻¹ *ᵥ (M *ᵥ X) := by rw [Matrix.mulVec_mulVec]
      _ = M⁻¹ *ᵥ H := by rw [hX]

end BlockMatrixDefs

/-! ### 3. Equivalence with the Discrete Variational System -/

section VariationalEquivalence

private lemma forall_span_range_eq_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (φ : Fin n → E) (L₁ L₂ : E →L[ℝ] ℝ) :
    (∀ v ∈ Submodule.span ℝ (Set.range φ), L₁ v = L₂ v) ↔ ∀ i : Fin n, L₁ (φ i) = L₂ (φ i) := by
  constructor
  · intro h i; exact h (φ i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro h v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩; exact h i
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]

/-- Equivalence between the five time-discrete mixed variational equations on spanned discrete
subspaces and the repaired five-block matrix linear system whenever `Δt ≠ 0`. -/
theorem discreteCoupledStep_iff_repairedBlockMatrix_mulVec
    {V Q Z W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N₁ N₂ N₃ N₄ : ℕ}
    (φ : Fin N₁ → V) (φP : Fin N₃ → Q) (φPsi : Fin N₂ → Z) (φW : Fin N₄ → W)
    (m₁ a₁ : V →L[ℝ] V →L[ℝ] ℝ) (b₁ : V →L[ℝ] Z →L[ℝ] ℝ)
    (m₂ a₂ : Q →L[ℝ] Q →L[ℝ] ℝ) (b₂ : Q →L[ℝ] Z →L[ℝ] ℝ)
    (a₃ : Z →L[ℝ] Z →L[ℝ] ℝ) (m₄ a₄ a₅ : W →L[ℝ] W →L[ℝ] ℝ)
    (F : V →L[ℝ] ℝ) (G : Q →L[ℝ] ℝ) (J₁ J₂ : W →L[ℝ] ℝ)
    {Δt : ℝ} (hΔt : Δt ≠ 0) (c₀ α lam : ℝ)
    (uPrev uCurr uNext : Fin N₁ → ℝ) (pCurr pNext : Fin N₃ → ℝ)
    (ψCurr ψNext : Fin N₂ → ℝ) (w₁Curr w₁Next w₂Curr w₂Next : Fin N₄ → ℝ) :
    DiscreteCoupledStep
        (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range φP))
        (Submodule.span ℝ (Set.range φPsi)) (Submodule.span ℝ (Set.range φW))
        m₁ a₁ b₁ m₂ a₂ b₂ a₃ m₄ a₄ a₅ F G J₁ J₂ Δt c₀ α lam
        (∑ j, uPrev j • φ j) (∑ j, uCurr j • φ j) (∑ j, uNext j • φ j)
        (∑ j, pCurr j • φP j) (∑ j, pNext j • φP j)
        (∑ j, ψCurr j • φPsi j) (∑ j, ψNext j • φPsi j)
        (∑ j, w₁Curr j • φW j) (∑ j, w₁Next j • φW j)
        (∑ j, w₂Curr j • φW j) (∑ j, w₂Next j • φW j) ↔
    repairedBlockMatrix
        (gramMatrix m₁ φ φ) (Δt ^ 2 • gramMatrix a₁ φ φ) (gramMatrix b₁ φ φPsi)
        ((c₀ + α ^ 2 / lam) • gramMatrix m₂ φP φP) (Δt • gramMatrix a₂ φP φP)
        (gramMatrix b₂ φP φPsi) (gramMatrix a₃ φPsi φPsi)
        (gramMatrix m₄ φW φW) (Δt • gramMatrix a₄ φW φW) (Δt • gramMatrix a₅ φW φW) Δt *ᵥ
      Sum.elim uNext (Sum.elim pNext (Sum.elim ψNext (Sum.elim w₁Next w₂Next))) =
    repairedRhsVector
        (gramMatrix m₁ φ φ) ((c₀ + α ^ 2 / lam) • gramMatrix m₂ φP φP)
        (gramMatrix b₂ φP φPsi) (gramMatrix m₄ φW φW)
        (fun i ↦ Δt ^ 2 * F (φ i)) (fun i ↦ Δt * G (φP i))
        (fun i ↦ Δt * J₁ (φW i)) (fun i ↦ Δt * J₂ (φW i))
        uCurr uPrev pCurr ψCurr w₁Curr w₂Curr := by
  have h1 : (∀ v ∈ Submodule.span ℝ (Set.range φ),
      m₁ (backwardDiff2 Δt (∑ j, uNext j • φ j) (∑ j, uCurr j • φ j) (∑ j, uPrev j • φ j)) v +
        a₁ (∑ j, uNext j • φ j) v + b₁ v (∑ j, ψNext j • φPsi j) = F v) ↔
      ∀ i : Fin N₁,
        ((gramMatrix m₁ φ φ + Δt ^ 2 • gramMatrix a₁ φ φ) *ᵥ uNext) i +
          Δt ^ 2 * ((gramMatrix b₁ φ φPsi)ᵀ *ᵥ ψNext) i =
        (Δt ^ 2 * F (φ i) + 2 * (gramMatrix m₁ φ φ *ᵥ uCurr) i -
          (gramMatrix m₁ φ φ *ᵥ uPrev) i) := by
    let L₁ : V →L[ℝ] ℝ :=
      m₁ (backwardDiff2 Δt (∑ j, uNext j • φ j) (∑ j, uCurr j • φ j) (∑ j, uPrev j • φ j)) +
        a₁ (∑ j, uNext j • φ j) + b₁.flip (∑ j, ψNext j • φPsi j)
    change (∀ v ∈ Submodule.span ℝ (Set.range φ), L₁ v = F v) ↔ _
    rw [forall_span_range_eq_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [L₁, add_apply, flip_apply, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, gramMatrix_mulVec, gramMatrix_transpose_mulVec,
      backwardDiff2_def, map_smul, map_add, map_sub, smul_apply, sub_apply]
    have hΔt2 : Δt ^ 2 ≠ 0 := pow_ne_zero 2 hΔt
    have hsimp : Δt ^ 2 * ((Δt ^ 2)⁻¹ *
          (m₁ (∑ j, uNext j • φ j) (φ i) - 2 * m₁ (∑ j, uCurr j • φ j) (φ i) +
            m₁ (∑ j, uPrev j • φ j) (φ i)) +
        a₁ (∑ j, uNext j • φ j) (φ i) + b₁ (φ i) (∑ j, ψNext j • φPsi j)) =
        m₁ (∑ j, uNext j • φ j) (φ i) - 2 * m₁ (∑ j, uCurr j • φ j) (φ i) +
          m₁ (∑ j, uPrev j • φ j) (φ i) + Δt ^ 2 * a₁ (∑ j, uNext j • φ j) (φ i) +
          Δt ^ 2 * b₁ (φ i) (∑ j, ψNext j • φPsi j) := by field_simp
    constructor <;> intro h
    · have hmul := congrArg (fun t ↦ Δt ^ 2 * t) h; linarith
    · apply mul_left_cancel₀ hΔt2; linarith
  have h2 : (∀ q ∈ Submodule.span ℝ (Set.range φP),
      (c₀ + α ^ 2 / lam) * m₂ (backwardDiff1 Δt (∑ j, pNext j • φP j) (∑ j, pCurr j • φP j)) q +
        a₂ (∑ j, pNext j • φP j) q -
        b₂ q (backwardDiff1 Δt (∑ j, ψNext j • φPsi j) (∑ j, ψCurr j • φPsi j)) = G q) ↔
      ∀ i : Fin N₃,
        (((c₀ + α ^ 2 / lam) • gramMatrix m₂ φP φP + Δt • gramMatrix a₂ φP φP) *ᵥ pNext) i -
          ((gramMatrix b₂ φP φPsi)ᵀ *ᵥ ψNext) i =
        Δt * G (φP i) + (((c₀ + α ^ 2 / lam) • gramMatrix m₂ φP φP) *ᵥ pCurr) i -
          ((gramMatrix b₂ φP φPsi)ᵀ *ᵥ ψCurr) i := by
    let L₂ : Q →L[ℝ] ℝ :=
      (c₀ + α ^ 2 / lam) • m₂ (backwardDiff1 Δt (∑ j, pNext j • φP j) (∑ j, pCurr j • φP j)) +
        a₂ (∑ j, pNext j • φP j) -
        b₂.flip (backwardDiff1 Δt (∑ j, ψNext j • φPsi j) (∑ j, ψCurr j • φPsi j))
    change (∀ q ∈ Submodule.span ℝ (Set.range φP), L₂ q = G q) ↔ _
    rw [forall_span_range_eq_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [L₂, sub_apply, add_apply, smul_apply, flip_apply, smul_eq_mul, Matrix.add_mulVec,
      Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, gramMatrix_mulVec,
      gramMatrix_transpose_mulVec, backwardDiff1_def, map_smul, map_sub]
    have hsimp : Δt * ((c₀ + α ^ 2 / lam) * (Δt⁻¹ *
          (m₂ (∑ j, pNext j • φP j) (φP i) - m₂ (∑ j, pCurr j • φP j) (φP i))) +
        a₂ (∑ j, pNext j • φP j) (φP i) -
        Δt⁻¹ * (b₂ (φP i) (∑ j, ψNext j • φPsi j) - b₂ (φP i) (∑ j, ψCurr j • φPsi j))) =
        (c₀ + α ^ 2 / lam) *
          (m₂ (∑ j, pNext j • φP j) (φP i) - m₂ (∑ j, pCurr j • φP j) (φP i)) +
        Δt * a₂ (∑ j, pNext j • φP j) (φP i) -
        (b₂ (φP i) (∑ j, ψNext j • φPsi j) - b₂ (φP i) (∑ j, ψCurr j • φPsi j)) := by
      field_simp
    constructor <;> intro h
    · have hmul := congrArg (fun t ↦ Δt * t) h; linarith
    · apply mul_left_cancel₀ hΔt; linarith
  have h3 : (∀ φz ∈ Submodule.span ℝ (Set.range φPsi),
      b₁ (∑ j, uNext j • φ j) φz + b₂ (∑ j, pNext j • φP j) φz -
        a₃ (∑ j, ψNext j • φPsi j) φz = 0) ↔
      ∀ i : Fin N₂,
        (gramMatrix b₁ φ φPsi *ᵥ uNext) i + (gramMatrix b₂ φP φPsi *ᵥ pNext) i -
          (gramMatrix a₃ φPsi φPsi *ᵥ ψNext) i = 0 := by
    let L₃ : Z →L[ℝ] ℝ :=
      b₁ (∑ j, uNext j • φ j) + b₂ (∑ j, pNext j • φP j) - a₃ (∑ j, ψNext j • φPsi j)
    change (∀ φz ∈ Submodule.span ℝ (Set.range φPsi), L₃ φz = (0 : Z →L[ℝ] ℝ) φz) ↔ _
    rw [forall_span_range_eq_iff]
    refine forall_congr' fun i ↦ ?_
    simp [L₃, gramMatrix_mulVec]
  have hSp : ∀ (aS : W →L[ℝ] W →L[ℝ] ℝ) (J : W →L[ℝ] ℝ) (wC wN : Fin N₄ → ℝ),
      (∀ s ∈ Submodule.span ℝ (Set.range φW),
        m₄ (backwardDiff1 Δt (∑ j, wN j • φW j) (∑ j, wC j • φW j)) s +
          aS (∑ j, wN j • φW j) s = J s) ↔
      ∀ i : Fin N₄,
        ((gramMatrix m₄ φW φW + Δt • gramMatrix aS φW φW) *ᵥ wN) i =
          Δt * J (φW i) + (gramMatrix m₄ φW φW *ᵥ wC) i := by
    intro aS J wC wN
    let LS : W →L[ℝ] ℝ :=
      m₄ (backwardDiff1 Δt (∑ j, wN j • φW j) (∑ j, wC j • φW j)) + aS (∑ j, wN j • φW j)
    change (∀ s ∈ Submodule.span ℝ (Set.range φW), LS s = J s) ↔ _
    rw [forall_span_range_eq_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [LS, add_apply, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, gramMatrix_mulVec, backwardDiff1_def, map_smul, map_sub, smul_apply, sub_apply]
    have hsimp : Δt * (Δt⁻¹ * (m₄ (∑ j, wN j • φW j) (φW i) -
          m₄ (∑ j, wC j • φW j) (φW i)) + aS (∑ j, wN j • φW j) (φW i)) =
        m₄ (∑ j, wN j • φW j) (φW i) - m₄ (∑ j, wC j • φW j) (φW i) +
          Δt * aS (∑ j, wN j • φW j) (φW i) := by field_simp
    constructor <;> intro h
    · have hmul := congrArg (fun t ↦ Δt * t) h; linarith
    · apply mul_left_cancel₀ hΔt; linarith
  rw [discreteCoupledStep_def, discretePoroelasticStep_def, discreteSpeciesStep_def,
    h1, h2, h3, hSp a₄ J₁ w₁Curr w₁Next, hSp a₅ J₂ w₂Curr w₂Next]
  constructor
  · rintro ⟨⟨hu, hp, hψ⟩, ⟨hw₁, hw₂⟩⟩
    ext idx
    rcases idx with i | (i | (i | (i | i)))
    · simpa [repairedRhsVector_def] using hu i
    · simpa [repairedRhsVector_def] using hp i
    · simpa [repairedRhsVector_def] using hψ i
    · simpa [repairedRhsVector_def] using hw₁ i
    · simpa [repairedRhsVector_def] using hw₂ i
  · intro heq
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩, ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · simpa [repairedRhsVector_def] using congrFun heq (Sum.inl i)
    · simpa [repairedRhsVector_def] using congrFun heq (Sum.inr (Sum.inl i))
    · simpa [repairedRhsVector_def] using congrFun heq (Sum.inr (Sum.inr (Sum.inl i)))
    · simpa [repairedRhsVector_def] using congrFun heq (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    · simpa [repairedRhsVector_def] using congrFun heq (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))

end VariationalEquivalence

end Papers.arxiv_2001_00370
