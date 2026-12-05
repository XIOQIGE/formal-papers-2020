module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Jiawei Wang, Qing Xu,
   Jianqiang Wang, Keqiang Li, "Mixed platoon control of automated and human-driven vehicles at
   a signalized intersection: dynamical analysis and optimal control", arXiv:2010.16105,
   https://arxiv.org/abs/2010.16105. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lumped $1 + n$ Mixed Platoon State-Space Block Matrices and Subsystems

This module formalizes under standard Lean axioms the block state-space representation of the
linearized $1 + n$ mixed vehicle platoon:

1. **Elementary $2 \times 2$ and $2 \times 1$ vehicle blocks**: HDV diagonal block `blockA1`,
   inter-vehicle coupling block `blockA2`, leading-CAV input block `blockB1`, HDV zero input
   block `blockB2`, and leading-CAV double-integrator block `blockC1`, with exact trace,
   determinant, characteristic polynomial, and nilpotency identities.
2. **Lumped $(2n + 2)$-dimensional state-space matrices and principal subsystems**: state vector
   `platoonStateVec`, full state matrix `platoonMatrixA`, full input matrix `platoonMatrixB`,
   $2n$-state HDV error submatrix `hdvSubsystemMatrixA`, and $(2n + 1)$-state velocity-headway
   submatrix `reducedPlatoonMatrixA`.
3. **Structural entrywise, matrix-vector, and covector-transpose APIs**: base cases ($n = 0, 1$),
   row and column entry formulas, exact `mulVec` identities over $\mathbb{R}$, complexified
   transpose-`mulVec` (`Aᵀ_ℂ *ᵥ ρ`) and `vecMul` bridges over $\mathbb{R}$ and $\mathbb{C}$.
4. **Block-lower-triangular recursions and ODE tail projections**: `Matrix.fromBlocks` step
   equivalences `reindex_platoonStepEquiv_fromBlocks`, `reindex_hdvStepEquiv_fromBlocks`, and
   `reindex_reducedSplitEquiv_fromBlocks`, together with ODE trajectory projection theorems onto
   `reducedPlatoonMatrixA` and `hdvSubsystemMatrixA`.

## Main declarations

- `Papers.arxiv_2010_16105.blockA1`, `Papers.arxiv_2010_16105.blockA2`,
  `Papers.arxiv_2010_16105.blockB1`, `Papers.arxiv_2010_16105.blockB2`,
  `Papers.arxiv_2010_16105.blockC1`.
- `Papers.arxiv_2010_16105.platoonStateVec`, `Papers.arxiv_2010_16105.platoonMatrixA`,
  `Papers.arxiv_2010_16105.platoonMatrixB`,
  `Papers.arxiv_2010_16105.hdvSubsystemMatrixA`,
  `Papers.arxiv_2010_16105.reducedPlatoonMatrixA`.
- `Papers.arxiv_2010_16105.platoonStepEquiv`, `Papers.arxiv_2010_16105.hdvStepEquiv`,
  `Papers.arxiv_2010_16105.reducedSplitEquiv`,
  `Papers.arxiv_2010_16105.reindex_platoonStepEquiv_fromBlocks`,
  `Papers.arxiv_2010_16105.reindex_hdvStepEquiv_fromBlocks`,
  `Papers.arxiv_2010_16105.reindex_reducedSplitEquiv_fromBlocks`.
- `Papers.arxiv_2010_16105.hasDerivAt_reducedTail_of_platoonMatrixA`,
  `Papers.arxiv_2010_16105.hasDerivAt_hdvTail_of_platoonMatrixA`.

## Source correspondence

- `elsarticle-template_revised_v2.tex` (`arXiv:2010.16105`):
  - Section 2.2: `platoonStateVec`, `platoonMatrixA`, `platoonMatrixB`, `blockA1`,
    `blockA2`, `blockB1`, `blockB2`, `blockC1`
  - Appendix A (block-lower-triangular recursion): `reindex_platoonStepEquiv_fromBlocks`,
    `reindex_hdvStepEquiv_fromBlocks`, `reindex_reducedSplitEquiv_fromBlocks`

## Formalization Notes

None in the matrix constructions and algebraic identities formalized in this module; see
`README.md#formalization-notes` for downstream stability, controllability, and inverse-headway
statement discrepancies.
-/

public section

namespace Papers.arxiv_2010_16105

open scoped Matrix

/-! ### 1. Elementary $2 \times 2$ and $2 \times 1$ state-space blocks -/

/-- Diagonal HDV $2 \times 2$ state block $A_1 = \begin{bmatrix} 0 & -1 \\ \alpha_1 & -\alpha_2
\end{bmatrix}$. -/
def blockA1 (α₁ α₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![α₁, -α₂]]

theorem blockA1_def (α₁ α₂ : ℝ) : blockA1 α₁ α₂ = Matrix.of ![![0, -1], ![α₁, -α₂]] := by rfl

@[simp, grind =] theorem blockA1_zero_zero (α₁ α₂ : ℝ) : blockA1 α₁ α₂ 0 0 = 0 := by rfl
@[simp, grind =] theorem blockA1_zero_one (α₁ α₂ : ℝ) : blockA1 α₁ α₂ 0 1 = -1 := by rfl
@[simp, grind =] theorem blockA1_one_zero (α₁ α₂ : ℝ) : blockA1 α₁ α₂ 1 0 = α₁ := by rfl
@[simp, grind =] theorem blockA1_one_one (α₁ α₂ : ℝ) : blockA1 α₁ α₂ 1 1 = -α₂ := by rfl

/-- Subdiagonal inter-vehicle coupling $2 \times 2$ block
$A_2 = \begin{bmatrix} 0 & 1 \\ 0 & \alpha_3 \end{bmatrix}$. -/
def blockA2 (α₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![0, α₃]]

theorem blockA2_def (α₃ : ℝ) : blockA2 α₃ = Matrix.of ![![0, 1], ![0, α₃]] := by rfl

@[simp, grind =] theorem blockA2_zero_zero (α₃ : ℝ) : blockA2 α₃ 0 0 = 0 := by rfl
@[simp, grind =] theorem blockA2_zero_one (α₃ : ℝ) : blockA2 α₃ 0 1 = 1 := by rfl
@[simp, grind =] theorem blockA2_one_zero (α₃ : ℝ) : blockA2 α₃ 1 0 = 0 := by rfl
@[simp, grind =] theorem blockA2_one_one (α₃ : ℝ) : blockA2 α₃ 1 1 = α₃ := by rfl

/-- Leading CAV $2 \times 1$ input block $B_1 = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$. -/
def blockB1 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![1]]

theorem blockB1_def : blockB1 = Matrix.of ![![0], ![1]] := by rfl

@[simp, grind =] theorem blockB1_zero_zero : blockB1 0 0 = 0 := by rfl
@[simp, grind =] theorem blockB1_one_zero : blockB1 1 0 = 1 := by rfl

/-- Following HDV $2 \times 1$ zero input block $B_2 = \begin{bmatrix} 0 \\ 0 \end{bmatrix}$. -/
def blockB2 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![0]]

theorem blockB2_def : blockB2 = Matrix.of ![![0], ![0]] := by rfl

@[simp, grind =]
theorem blockB2_eq_zero : blockB2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem blockB2_apply (i : Fin 2) (j : Fin 1) : blockB2 i j = 0 := by simp

/-- Leading CAV $2 \times 2$ double-integrator state block
$C_1 = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$. -/
def blockC1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![0, 0]]

theorem blockC1_def : blockC1 = Matrix.of ![![0, 1], ![0, 0]] := by rfl

@[simp, grind =] theorem blockC1_zero_zero : blockC1 0 0 = 0 := by rfl
@[simp, grind =] theorem blockC1_zero_one : blockC1 0 1 = 1 := by rfl
@[simp, grind =] theorem blockC1_one_zero : blockC1 1 0 = 0 := by rfl
@[simp, grind =] theorem blockC1_one_one : blockC1 1 1 = 0 := by rfl

@[simp, grind =]
theorem trace_blockA1 (α₁ α₂ : ℝ) : Matrix.trace (blockA1 α₁ α₂) = -α₂ := by
  simp [Matrix.trace, Fin.sum_univ_two]

@[simp, grind =]
theorem det_blockA1 (α₁ α₂ : ℝ) : Matrix.det (blockA1 α₁ α₂) = α₁ := by
  simp [Matrix.det_fin_two]

/-- Characteristic polynomial $\det(\lambda I - A_1) = \lambda^2 + \alpha_2 \lambda + \alpha_1$. -/
@[simp, grind =]
theorem charpoly_blockA1 (α₁ α₂ : ℝ) :
    (blockA1 α₁ α₂).charpoly =
      Polynomial.X ^ 2 + Polynomial.C α₂ * Polynomial.X + Polynomial.C α₁ := by
  rw [Matrix.charpoly_fin_two, trace_blockA1, det_blockA1, map_neg]
  ring

@[simp, grind =]
theorem trace_blockC1 : Matrix.trace blockC1 = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

@[simp, grind =]
theorem det_blockC1 : Matrix.det blockC1 = 0 := by
  simp [Matrix.det_fin_two]

/-- Characteristic polynomial $\det(\lambda I - C_1) = \lambda^2$. -/
@[simp, grind =]
theorem charpoly_blockC1 : blockC1.charpoly = Polynomial.X ^ 2 := by
  simp [Matrix.charpoly_fin_two]

/-- Nilpotency $C_1^2 = 0$ of the leading-CAV Jordan block `blockC1`. -/
@[simp, grind =]
theorem blockC1_sq_eq_zero : blockC1 ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### 2. Lumped $(2n + 2)$-dimensional state vector, matrices, and principal subsystems -/

/-- Lumped $(2n + 2)$-dimensional platoon state vector
$X = [x_0, v_0, \tilde{d}_1, \tilde{v}_1, \ldots, \tilde{d}_n, \tilde{v}_n]^{\top}$. -/
def platoonStateVec {n : ℕ} (x₀ v₀ : ℝ) (d_err v_err : Fin n → ℝ)
    (k : Fin (2 * n + 2)) : ℝ :=
  if h0 : k.val = 0 then x₀
  else if h1 : k.val = 1 then v₀
  else if k.val % 2 = 0 then d_err ⟨(k.val - 2) / 2, by omega⟩
  else v_err ⟨(k.val - 2) / 2, by omega⟩

theorem platoonStateVec_def {n : ℕ} (x₀ v₀ : ℝ) (d_err v_err : Fin n → ℝ)
    (k : Fin (2 * n + 2)) :
    platoonStateVec x₀ v₀ d_err v_err k =
      if h : k.val < 2 then
        if k.val = 0 then x₀ else v₀
      else if k.val % 2 = 0 then
        d_err ⟨(k.val - 2) / 2, by omega⟩
      else
        v_err ⟨(k.val - 2) / 2, by omega⟩ := by
  dsimp [platoonStateVec]
  by_cases h0 : k.val = 0
  · simp [h0]
  · by_cases h1 : k.val = 1
    · simp [h1]
    · have hnlt : ¬ k.val < 2 := by omega
      simp [h0, h1, hnlt]

private lemma fin_two_mul_add_two_val_one (n : ℕ) : (1 : Fin (2 * n + 2)).val = 1 :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 (2 * n)))

@[simp, grind =]
theorem platoonStateVec_zero {n : ℕ} (x₀ v₀ : ℝ) (d_err v_err : Fin n → ℝ) :
    platoonStateVec x₀ v₀ d_err v_err 0 = x₀ := by rfl

@[simp, grind =]
theorem platoonStateVec_one {n : ℕ} (x₀ v₀ : ℝ) (d_err v_err : Fin n → ℝ) :
    platoonStateVec x₀ v₀ d_err v_err 1 = v₀ := by
  rw [platoonStateVec_def, dite_eq_left_iff.mpr (fun h ↦ False.elim (h (by
    rw [fin_two_mul_add_two_val_one]; omega))),
    ite_eq_right_iff.mpr (fun h ↦ by rw [fin_two_mul_add_two_val_one] at h; omega)]

@[simp, grind =]
theorem platoonStateVec_even {n : ℕ} (x₀ v₀ : ℝ) (d_err v_err : Fin n → ℝ)
    (i : Fin n) {h : 2 * i.val + 2 < 2 * n + 2} :
    platoonStateVec x₀ v₀ d_err v_err ⟨2 * i.val + 2, h⟩ = d_err i := by
  rw [platoonStateVec_def]
  have hnlt : ¬ (⟨2 * i.val + 2, h⟩ : Fin (2 * n + 2)).val < 2 := by dsimp; omega
  have hev : (⟨2 * i.val + 2, h⟩ : Fin (2 * n + 2)).val % 2 = 0 := by dsimp; omega
  simp only [hnlt, dite_false, hev, ite_true]
  exact congrArg d_err (Fin.ext (by dsimp; omega))

@[simp, grind =]
theorem platoonStateVec_odd {n : ℕ} (x₀ v₀ : ℝ) (d_err v_err : Fin n → ℝ)
    (i : Fin n) {h : 2 * i.val + 3 < 2 * n + 2} :
    platoonStateVec x₀ v₀ d_err v_err ⟨2 * i.val + 3, h⟩ = v_err i := by
  rw [platoonStateVec_def]
  have hnlt : ¬ (⟨2 * i.val + 3, h⟩ : Fin (2 * n + 2)).val < 2 := by dsimp; omega
  have hodd : (⟨2 * i.val + 3, h⟩ : Fin (2 * n + 2)).val % 2 ≠ 0 := by dsimp; omega
  simp only [hnlt, dite_false, hodd, ite_false]
  exact congrArg v_err (Fin.ext (by dsimp; omega))

/-- Exhaustive case principle on `Fin (2 * n + 2)` splitting into CAV position `0`, CAV velocity
`1`, HDV headway indices `2 * i + 2`, and HDV velocity indices `2 * i + 3`. -/
theorem fin_two_mul_add_two_cases {n : ℕ} {P : Fin (2 * n + 2) → Prop}
    (h0 : P 0) (h1 : P 1)
    (hd : ∀ i : Fin n, P ⟨2 * i.val + 2, by omega⟩)
    (hv : ∀ i : Fin n, P ⟨2 * i.val + 3, by omega⟩)
    (k : Fin (2 * n + 2)) : P k := by
  rcases k with ⟨m, hm⟩
  by_cases hm0 : m = 0
  · subst hm0; exact h0
  · by_cases hm1 : m = 1
    · subst hm1
      have hk1 : (⟨1, hm⟩ : Fin (2 * n + 2)) = 1 := Fin.ext (fin_two_mul_add_two_val_one n).symm
      exact hk1 ▸ h1
    · let i : Fin n := ⟨(m - 2) / 2, by omega⟩
      by_cases hpar : m % 2 = 0
      · have hmk : (⟨m, hm⟩ : Fin (2 * n + 2)) = ⟨2 * i.val + 2, by omega⟩ := by
          ext; dsimp [i]; omega
        exact hmk ▸ hd i
      · have hmk : (⟨m, hm⟩ : Fin (2 * n + 2)) = ⟨2 * i.val + 3, by omega⟩ := by
          ext; dsimp [i]; omega
        exact hmk ▸ hv i

/-- Coordinate extensionality on `Fin (2 * n + 2) → α` along indices `0`, `1`, `2 * i + 2`, and
`2 * i + 3`. -/
theorem platoonVec_ext {n : ℕ} {α : Type*} {X Y : Fin (2 * n + 2) → α}
    (h0 : X 0 = Y 0) (h1 : X 1 = Y 1)
    (hd : ∀ i : Fin n, X ⟨2 * i.val + 2, by omega⟩ = Y ⟨2 * i.val + 2, by omega⟩)
    (hv : ∀ i : Fin n, X ⟨2 * i.val + 3, by omega⟩ = Y ⟨2 * i.val + 3, by omega⟩) :
    X = Y :=
  funext fun k ↦ fin_two_mul_add_two_cases (P := fun m ↦ X m = Y m) h0 h1 hd hv k

/-- A vector on `Fin (2 * n + 2)` vanishes if and only if its entries at `0`, `1`, `2 * i + 2`,
and `2 * i + 3` all vanish. -/
theorem platoonVec_eq_zero_iff {n : ℕ} {α : Type*} [Zero α] {X : Fin (2 * n + 2) → α} :
    X = 0 ↔
      X 0 = 0 ∧ X 1 = 0 ∧
        (∀ i : Fin n, X ⟨2 * i.val + 2, by omega⟩ = 0) ∧
        (∀ i : Fin n, X ⟨2 * i.val + 3, by omega⟩ = 0) :=
  ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1, hd, hv⟩ ↦ platoonVec_ext h0 h1 hd hv⟩

/-- Canonical decomposition of any state vector $X \in \mathbb{R}^{2n + 2}$ as a
`platoonStateVec`. -/
theorem eq_platoonStateVec {n : ℕ} (X : Fin (2 * n + 2) → ℝ) :
    X = platoonStateVec (X 0) (X 1)
      (fun i ↦ X ⟨2 * i.val + 2, by omega⟩)
      (fun i ↦ X ⟨2 * i.val + 3, by omega⟩) := by
  refine platoonVec_ext ?_ ?_ (fun i ↦ ?_) (fun i ↦ ?_) <;> simp

/-- Parity coordinate in `Fin 2` for block indexing inside `platoonMatrixA` and `platoonMatrixB`.
-/
def finMod2 (m : ℕ) : Fin 2 := ⟨m % 2, Nat.mod_lt m two_pos⟩

/-- Definitional unfolding of `finMod2`. -/
theorem finMod2_def (m : ℕ) : finMod2 m = ⟨m % 2, Nat.mod_lt m two_pos⟩ := by rfl

@[simp, grind =]
theorem finMod2_val (m : ℕ) : (finMod2 m).val = m % 2 := by rfl

@[simp, grind =]
theorem finMod2_zero : finMod2 0 = 0 := by rfl

@[simp, grind =]
theorem finMod2_one : finMod2 1 = 1 := by rfl

private lemma finMod2_even (k : ℕ) : finMod2 (2 * k) = 0 := by ext; simp
private lemma finMod2_odd (k : ℕ) : finMod2 (2 * k + 1) = 1 := by ext; simp
private lemma finMod2_add_two (k : ℕ) : finMod2 (k + 2) = finMod2 k := by ext; simp

/-- Lumped $(2n + 2) \times (2n + 2)$ state matrix $A$ of the linearized $1 + n$ mixed platoon
with top-left CAV block `blockC1`, diagonal HDV blocks `blockA1 α₁ α₂`, and subdiagonal coupling
blocks `blockA2 α₃`. -/
def platoonMatrixA (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) ℝ :=
  Matrix.of fun r c ↦
    if r.val / 2 = 0 then
      if c.val / 2 = 0 then blockC1 (finMod2 r.val) (finMod2 c.val) else 0
    else if c.val / 2 = r.val / 2 then
      blockA1 α₁ α₂ (finMod2 r.val) (finMod2 c.val)
    else if c.val / 2 + 1 = r.val / 2 then
      blockA2 α₃ (finMod2 r.val) (finMod2 c.val)
    else
      0

theorem platoonMatrixA_def (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    platoonMatrixA n α₁ α₂ α₃ =
      Matrix.of fun r c ↦
        if r.val / 2 = 0 then
          if c.val / 2 = 0 then blockC1 (finMod2 r.val) (finMod2 c.val) else 0
        else if c.val / 2 = r.val / 2 then
          blockA1 α₁ α₂ (finMod2 r.val) (finMod2 c.val)
        else if c.val / 2 + 1 = r.val / 2 then
          blockA2 α₃ (finMod2 r.val) (finMod2 c.val)
        else
          0 := by rfl

/-- Lumped $(2n + 2) \times 1$ input matrix
$B = [B_1^{\top}, B_2^{\top}, \ldots, B_2^{\top}]^{\top}$ of the $1 + n$ mixed platoon. -/
def platoonMatrixB (n : ℕ) : Matrix (Fin (2 * n + 2)) (Fin 1) ℝ :=
  Matrix.of fun r c ↦
    if r.val / 2 = 0 then blockB1 (finMod2 r.val) c else blockB2 (finMod2 r.val) c

theorem platoonMatrixB_def (n : ℕ) :
    platoonMatrixB n =
      Matrix.of fun r c ↦
        if r.val / 2 = 0 then blockB1 (finMod2 r.val) c else blockB2 (finMod2 r.val) c := by rfl

/-- Principal $2n \times 2n$ submatrix of `platoonMatrixA` governing the $n$ following HDVs'
headway and velocity error states $(\tilde{d}_1, \tilde{v}_1, \ldots, \tilde{d}_n, \tilde{v}_n)$. -/
def hdvSubsystemMatrixA (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  (platoonMatrixA n α₁ α₂ α₃).submatrix
    (fun k : Fin (2 * n) ↦ (⟨k.val + 2, by omega⟩ : Fin (2 * n + 2)))
    (fun k : Fin (2 * n) ↦ (⟨k.val + 2, by omega⟩ : Fin (2 * n + 2)))

theorem hdvSubsystemMatrixA_def (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    hdvSubsystemMatrixA n α₁ α₂ α₃ =
      (platoonMatrixA n α₁ α₂ α₃).submatrix
        (fun k : Fin (2 * n) ↦ (⟨k.val + 2, by omega⟩ : Fin (2 * n + 2)))
        (fun k : Fin (2 * n) ↦ (⟨k.val + 2, by omega⟩ : Fin (2 * n + 2))) := by rfl

/-- Principal $(2n + 1) \times (2n + 1)$ translation-quotient submatrix of `platoonMatrixA`
governing $(v_0, \tilde{d}_1, \tilde{v}_1, \ldots, \tilde{d}_n, \tilde{v}_n)$ after dropping the
cyclic CAV position coordinate $x_0$. -/
def reducedPlatoonMatrixA (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  (platoonMatrixA n α₁ α₂ α₃).submatrix
    (fun k : Fin (2 * n + 1) ↦ (⟨k.val + 1, by omega⟩ : Fin (2 * n + 2)))
    (fun k : Fin (2 * n + 1) ↦ (⟨k.val + 1, by omega⟩ : Fin (2 * n + 2)))

theorem reducedPlatoonMatrixA_def (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    reducedPlatoonMatrixA n α₁ α₂ α₃ =
      (platoonMatrixA n α₁ α₂ α₃).submatrix
        (fun k : Fin (2 * n + 1) ↦ (⟨k.val + 1, by omega⟩ : Fin (2 * n + 2)))
        (fun k : Fin (2 * n + 1) ↦ (⟨k.val + 1, by omega⟩ : Fin (2 * n + 2))) := by rfl

/-! ### 3. Base cases and structural row/column identities -/

@[simp, grind =]
theorem platoonMatrixA_zero (α₁ α₂ α₃ : ℝ) : platoonMatrixA 0 α₁ α₂ α₃ = blockC1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> rfl

@[simp, grind =]
theorem platoonMatrixB_zero : platoonMatrixB 0 = blockB1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> rfl

@[simp, grind =]
theorem hdvSubsystemMatrixA_one (α₁ α₂ α₃ : ℝ) :
    hdvSubsystemMatrixA 1 α₁ α₂ α₃ = blockA1 α₁ α₂ := by
  ext r c
  fin_cases r <;> fin_cases c <;> rfl

/-- Column `0` of `platoonMatrixA` vanishes identically because absolute CAV position $x_0$ does
not feed back into any vehicle's velocity or headway rate. -/
@[simp, grind =]
theorem platoonMatrixA_apply_zero_col (n : ℕ) (α₁ α₂ α₃ : ℝ) (r : Fin (2 * n + 2)) :
    platoonMatrixA n α₁ α₂ α₃ r 0 = 0 := by
  dsimp [platoonMatrixA]
  change (if r.val / 2 = 0 then if 0 / 2 = 0 then blockC1 (finMod2 r.val) (finMod2 0) else 0
    else if 0 / 2 = r.val / 2 then blockA1 α₁ α₂ (finMod2 r.val) (finMod2 0)
    else if 0 / 2 + 1 = r.val / 2 then blockA2 α₃ (finMod2 r.val) (finMod2 0) else 0) = 0
  rw [finMod2_zero]
  generalize hi : finMod2 r.val = i
  fin_cases i
  · split_ifs <;> simp
  · by_cases hr0 : r.val / 2 = 0
    · simp [hr0]
    · by_cases hr1 : 0 / 2 + 1 = r.val / 2
      · have hneq : ¬ (0 / 2 = r.val / 2) := by omega
        simp [hr0, hr1, hneq]
      · have hneq : ¬ (0 / 2 = r.val / 2) := by omega
        simp [hr0, hr1, hneq]

/-- Row `0` of `platoonMatrixA` equals $1$ at column `1` and $0$ elsewhere. -/
theorem platoonMatrixA_apply_zero_row (n : ℕ) (α₁ α₂ α₃ : ℝ) (c : Fin (2 * n + 2)) :
    platoonMatrixA n α₁ α₂ α₃ 0 c = if c = 1 then 1 else 0 := by
  have hc1_iff : c = 1 ↔ c.val = 1 := ⟨fun h ↦ h ▸ fin_two_mul_add_two_val_one n,
    fun h ↦ Fin.ext (h.trans (fin_two_mul_add_two_val_one n).symm)⟩
  dsimp [platoonMatrixA]
  change (if 0 / 2 = 0 then if c.val / 2 = 0 then blockC1 (finMod2 0) (finMod2 c.val) else 0
    else if c.val / 2 = 0 / 2 then blockA1 α₁ α₂ (finMod2 0) (finMod2 c.val)
    else if c.val / 2 + 1 = 0 / 2 then blockA2 α₃ (finMod2 0) (finMod2 c.val) else 0) = _
  rw [finMod2_zero]
  by_cases hc0 : c.val = 0
  · have hcne : c ≠ 1 := fun h ↦ by rw [hc1_iff] at h; omega
    simp [hc0, hcne, finMod2_zero]
  · by_cases hc1 : c.val = 1
    · have hceq : c = 1 := hc1_iff.mpr hc1
      simp [hceq, finMod2_one]
    · have hcne : c ≠ 1 := fun h ↦ hc1 (hc1_iff.mp h)
      have hdiv : c.val / 2 ≠ 0 := by omega
      simp [hdiv, hcne]

/-- Row `1` of `platoonMatrixA` vanishes identically because $\dot{v}_0 = u$ has zero autonomous
drift. -/
@[simp, grind =]
theorem platoonMatrixA_apply_one_row (n : ℕ) (α₁ α₂ α₃ : ℝ) (c : Fin (2 * n + 2)) :
    platoonMatrixA n α₁ α₂ α₃ 1 c = 0 := by
  dsimp [platoonMatrixA]
  have h1 := fin_two_mul_add_two_val_one n
  change (if (1 : Fin (2 * n + 2)).val / 2 = 0 then
      if c.val / 2 = 0 then blockC1 (finMod2 (1 : Fin (2 * n + 2)).val) (finMod2 c.val) else 0
    else if c.val / 2 = (1 : Fin (2 * n + 2)).val / 2 then
      blockA1 α₁ α₂ (finMod2 (1 : Fin (2 * n + 2)).val) (finMod2 c.val)
    else if c.val / 2 + 1 = (1 : Fin (2 * n + 2)).val / 2 then
      blockA2 α₃ (finMod2 (1 : Fin (2 * n + 2)).val) (finMod2 c.val)
    else 0) = 0
  rw [h1, finMod2_one]
  have h1div : (1 : ℕ) / 2 = 0 := rfl
  rw [h1div, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
  split_ifs
  · generalize hj : finMod2 c.val = j; fin_cases j <;> simp
  · rfl

/-- Row `2 * i + 2` of `platoonMatrixA` has $+1$ at column `2 * i + 1`, $-1$ at column
`2 * i + 3`, and $0$ elsewhere. -/
theorem platoonMatrixA_apply_even_row {n : ℕ} (α₁ α₂ α₃ : ℝ) (i : Fin n)
    {h : 2 * i.val + 2 < 2 * n + 2} (c : Fin (2 * n + 2)) :
    platoonMatrixA n α₁ α₂ α₃ ⟨2 * i.val + 2, h⟩ c =
      if c.val = 2 * i.val + 1 then 1
      else if c.val = 2 * i.val + 3 then -1
      else 0 := by
  dsimp [platoonMatrixA]
  change (if (2 * i.val + 2) / 2 = 0 then _ else if c.val / 2 = (2 * i.val + 2) / 2 then
    blockA1 α₁ α₂ (finMod2 (2 * i.val + 2)) (finMod2 c.val) else if c.val / 2 + 1 =
    (2 * i.val + 2) / 2 then blockA2 α₃ (finMod2 (2 * i.val + 2)) (finMod2 c.val) else 0) = _
  rw [finMod2_add_two, finMod2_even, ite_eq_right_iff.mpr (by omega)]
  have hmod : (c.val % 2 = 0 ∧ finMod2 c.val = 0) ∨ (c.val % 2 = 1 ∧ finMod2 c.val = 1) := by
    by_cases hp : c.val % 2 = 0
    · left; exact ⟨hp, by ext; simp [finMod2, hp]⟩
    · right; have hp1 : c.val % 2 = 1 := by omega
      exact ⟨hp1, by ext; simp [finMod2, hp1]⟩
  by_cases hc1 : c.val = 2 * i.val + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc1)), hc1, finMod2_odd,
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hc1 h))]
    by_cases hc3 : c.val = 2 * i.val + 3
    · have hm3 : finMod2 (2 * i.val + 3) = 1 := by
        change finMod2 (2 * i.val + 1 + 2) = 1; rw [finMod2_add_two, finMod2_odd]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc3)), hc3, hm3,
        ite_eq_left_iff.mpr (by omega)]
      rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hc3 h))]
      rcases hmod with ⟨hp0, hm0⟩ | ⟨hp1, hm1⟩
      · rw [hm0]; split_ifs <;> simp
      · have hne_a : c.val / 2 ≠ (2 * i.val + 2) / 2 := fun hd ↦ hc3 (by omega)
        have hne_b : c.val / 2 + 1 ≠ (2 * i.val + 2) / 2 := fun hd ↦ hc1 (by omega)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_a h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_b h))]

/-- Row `2 * i + 3` of `platoonMatrixA` has $\alpha_3$ at column `2 * i + 1`, $\alpha_1$ at
column `2 * i + 2`, $-\alpha_2$ at column `2 * i + 3`, and $0$ elsewhere. -/
theorem platoonMatrixA_apply_odd_row {n : ℕ} (α₁ α₂ α₃ : ℝ) (i : Fin n)
    {h : 2 * i.val + 3 < 2 * n + 2} (c : Fin (2 * n + 2)) :
    platoonMatrixA n α₁ α₂ α₃ ⟨2 * i.val + 3, h⟩ c =
      if c.val = 2 * i.val + 1 then α₃
      else if c.val = 2 * i.val + 2 then α₁
      else if c.val = 2 * i.val + 3 then -α₂
      else 0 := by
  dsimp [platoonMatrixA]
  change (if (2 * i.val + 3) / 2 = 0 then _ else if c.val / 2 = (2 * i.val + 3) / 2 then
    blockA1 α₁ α₂ (finMod2 (2 * i.val + 3)) (finMod2 c.val) else if c.val / 2 + 1 =
    (2 * i.val + 3) / 2 then blockA2 α₃ (finMod2 (2 * i.val + 3)) (finMod2 c.val) else 0) = _
  have hm3 : finMod2 (2 * i.val + 3) = 1 := by
    change finMod2 (2 * i.val + 1 + 2) = 1; rw [finMod2_add_two, finMod2_odd]
  rw [hm3, ite_eq_right_iff.mpr (by omega)]
  have hmod : (c.val % 2 = 0 ∧ finMod2 c.val = 0) ∨ (c.val % 2 = 1 ∧ finMod2 c.val = 1) := by
    by_cases hp : c.val % 2 = 0
    · left; exact ⟨hp, by ext; simp [finMod2, hp]⟩
    · right; have hp1 : c.val % 2 = 1 := by omega
      exact ⟨hp1, by ext; simp [finMod2, hp1]⟩
  by_cases hc1 : c.val = 2 * i.val + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc1)), hc1, finMod2_odd,
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hc1 h))]
    by_cases hc2 : c.val = 2 * i.val + 2
    · have hm2 : finMod2 (2 * i.val + 2) = 0 := by rw [finMod2_add_two, finMod2_even]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc2)), hc2, hm2,
        ite_eq_left_iff.mpr (by omega)]
      rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hc2 h))]
      by_cases hc3 : c.val = 2 * i.val + 3
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc3)), hc3, hm3,
          ite_eq_left_iff.mpr (by omega)]
        rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hc3 h))]
        rcases hmod with ⟨hp0, hm0⟩ | ⟨hp1, hm1⟩
        · have hne_a : c.val / 2 ≠ (2 * i.val + 3) / 2 := fun hd ↦ hc2 (by omega)
          rw [hm0, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_a h))]; split_ifs <;> simp
        · have hne_a : c.val / 2 ≠ (2 * i.val + 3) / 2 := fun hd ↦ hc3 (by omega)
          have hne_b : c.val / 2 + 1 ≠ (2 * i.val + 3) / 2 := fun hd ↦ hc1 (by omega)
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_a h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_b h))]

/-- Column `1` of `platoonMatrixA` equals $1$ at rows `0` and `2`, $\alpha_3$ at row `3`, and $0$
elsewhere. -/
theorem platoonMatrixA_apply_one_col (n : ℕ) (α₁ α₂ α₃ : ℝ) (r : Fin (2 * n + 2)) :
    platoonMatrixA n α₁ α₂ α₃ r 1 =
      if r.val = 0 then 1
      else if r.val = 2 then 1
      else if r.val = 3 then α₃
      else 0 := by
  dsimp [platoonMatrixA]
  have h1 := fin_two_mul_add_two_val_one n
  change (if r.val / 2 = 0 then
      if (1 : Fin (2 * n + 2)).val / 2 = 0 then
        blockC1 (finMod2 r.val) (finMod2 (1 : Fin (2 * n + 2)).val) else 0
    else if (1 : Fin (2 * n + 2)).val / 2 = r.val / 2 then
      blockA1 α₁ α₂ (finMod2 r.val) (finMod2 (1 : Fin (2 * n + 2)).val)
    else if (1 : Fin (2 * n + 2)).val / 2 + 1 = r.val / 2 then
      blockA2 α₃ (finMod2 r.val) (finMod2 (1 : Fin (2 * n + 2)).val)
    else 0) = _
  rw [h1, finMod2_one]
  by_cases hr0 : r.val = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr0)), hr0, finMod2_zero]; rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr0 h))]
    by_cases hr2 : r.val = 2
    · have hm2 : finMod2 2 = 0 := rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr2)), hr2, hm2]
      have hne0 : (2 : ℕ) / 2 ≠ 0 := by omega
      have hne0' : (1 : ℕ) / 2 ≠ (2 : ℕ) / 2 := by omega
      have heq1 : (1 : ℕ) / 2 + 1 = (2 : ℕ) / 2 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne0 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne0' h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq1))]
      rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr2 h))]
      by_cases hr3 : r.val = 3
      · have hm3 : finMod2 3 = 1 := rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr3)), hr3, hm3]
        have hne0 : (3 : ℕ) / 2 ≠ 0 := by omega
        have hne0' : (1 : ℕ) / 2 ≠ (3 : ℕ) / 2 := by omega
        have heq1 : (1 : ℕ) / 2 + 1 = (3 : ℕ) / 2 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne0 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne0' h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq1))]
        rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr3 h))]
        by_cases hr1 : r.val = 1
        · rw [hr1, finMod2_one]; rfl
        · have hne0 : r.val / 2 ≠ 0 := by omega
          have hne0' : (1 : ℕ) / 2 ≠ r.val / 2 := by omega
          have hne1 : (1 : ℕ) / 2 + 1 ≠ r.val / 2 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne0 h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hne0' h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hne1 h))]

/-- Column `2 * i + 2` of `platoonMatrixA` equals $\alpha_1$ at row `2 * i + 3` and $0$
elsewhere. -/
theorem platoonMatrixA_apply_even_col {n : ℕ} (α₁ α₂ α₃ : ℝ) (i : Fin n)
    {h : 2 * i.val + 2 < 2 * n + 2} (r : Fin (2 * n + 2)) :
    platoonMatrixA n α₁ α₂ α₃ r ⟨2 * i.val + 2, h⟩ =
      if r.val = 2 * i.val + 3 then α₁ else 0 := by
  dsimp [platoonMatrixA]
  change (if r.val / 2 = 0 then _ else if (2 * i.val + 2) / 2 = r.val / 2 then
    blockA1 α₁ α₂ (finMod2 r.val) (finMod2 (2 * i.val + 2)) else if (2 * i.val + 2) / 2 + 1 =
    r.val / 2 then blockA2 α₃ (finMod2 r.val) (finMod2 (2 * i.val + 2)) else 0) = _
  rw [finMod2_add_two, finMod2_even]
  by_cases hr3 : r.val = 2 * i.val + 3
  · have hm3 : finMod2 (2 * i.val + 3) = 1 := by
      change finMod2 (2 * i.val + 1 + 2) = 1; rw [finMod2_add_two, finMod2_odd]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr3)), hr3, hm3,
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr3 h))]
    have hmod : (r.val % 2 = 0 ∧ finMod2 r.val = 0) ∨ (r.val % 2 = 1 ∧ finMod2 r.val = 1) := by
      by_cases hp : r.val % 2 = 0
      · left; exact ⟨hp, by ext; simp [finMod2, hp]⟩
      · right; have hp1 : r.val % 2 = 1 := by omega
        exact ⟨hp1, by ext; simp [finMod2, hp1]⟩
    have hc0 : (2 * i.val + 2) / 2 ≠ 0 := by omega
    rcases hmod with ⟨hp0, hm0⟩ | ⟨hp1, hm1⟩
    · rw [hm0]
      by_cases hr0 : r.val / 2 = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr0)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hc0 h))]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr0 h))]; split_ifs <;> simp
    · have hne : (2 * i.val + 2) / 2 ≠ r.val / 2 := fun hd ↦ hr3 (by omega)
      rw [hm1]
      by_cases hr0 : r.val / 2 = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr0)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hc0 h))]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr0 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]; split_ifs <;> simp

/-- Column `2 * i + 3` of `platoonMatrixA` equals $-1$ at row `2 * i + 2`, $-\alpha_2$ at row
`2 * i + 3`, $+1$ at row `2 * i + 4` (when in range), $\alpha_3$ at row `2 * i + 5` (when in
range), and $0$ elsewhere. -/
theorem platoonMatrixA_apply_odd_col {n : ℕ} (α₁ α₂ α₃ : ℝ) (i : Fin n)
    {h : 2 * i.val + 3 < 2 * n + 2} (r : Fin (2 * n + 2)) :
    platoonMatrixA n α₁ α₂ α₃ r ⟨2 * i.val + 3, h⟩ =
      if r.val = 2 * i.val + 2 then -1
      else if r.val = 2 * i.val + 3 then -α₂
      else if r.val = 2 * i.val + 4 then 1
      else if r.val = 2 * i.val + 5 then α₃
      else 0 := by
  dsimp [platoonMatrixA]
  change (if r.val / 2 = 0 then _ else if (2 * i.val + 3) / 2 = r.val / 2 then
    blockA1 α₁ α₂ (finMod2 r.val) (finMod2 (2 * i.val + 3)) else if (2 * i.val + 3) / 2 + 1 =
    r.val / 2 then blockA2 α₃ (finMod2 r.val) (finMod2 (2 * i.val + 3)) else 0) = _
  have hm3 : finMod2 (2 * i.val + 3) = 1 := by
    change finMod2 (2 * i.val + 1 + 2) = 1; rw [finMod2_add_two, finMod2_odd]
  rw [hm3]
  by_cases hr2 : r.val = 2 * i.val + 2
  · have hm2 : finMod2 (2 * i.val + 2) = 0 := by rw [finMod2_add_two, finMod2_even]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr2)), hr2, hm2,
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr2 h))]
    by_cases hr3 : r.val = 2 * i.val + 3
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr3)), hr3, hm3,
        ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr3 h))]
      by_cases hr4 : r.val = 2 * i.val + 4
      · have hm4 : finMod2 (2 * i.val + 4) = 0 := by
          change finMod2 (2 * i.val + 2 + 2) = 0
          rw [finMod2_add_two, finMod2_add_two, finMod2_even]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr4)), hr4, hm4,
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (by omega)]
        rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr4 h))]
        by_cases hr5 : r.val = 2 * i.val + 5
        · have hm5 : finMod2 (2 * i.val + 5) = 1 := by
            change finMod2 (2 * i.val + 3 + 2) = 1; rw [finMod2_add_two, hm3]
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr5)), hr5, hm5,
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr (by omega)]
          rfl
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr5 h))]
          have hc0 : (2 * i.val + 3) / 2 ≠ 0 := by omega
          by_cases hr0 : r.val / 2 = 0
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr0)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hc0 h))]
          · have h1 : (2 * i.val + 3) / 2 ≠ r.val / 2 := fun hd ↦ by
              by_cases hp : r.val % 2 = 0
              · exact hr2 (by omega)
              · exact hr3 (by omega)
            have h2 : (2 * i.val + 3) / 2 + 1 ≠ r.val / 2 := fun hd ↦ by
              by_cases hp : r.val % 2 = 0
              · exact hr4 (by omega)
              · exact hr5 (by omega)
            rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr0 h)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]

/-- Entrywise characterization of `platoonMatrixB`: entry `(r, c)` equals $1$ at row `1` and $0$
elsewhere. -/
theorem platoonMatrixB_apply (n : ℕ) (r : Fin (2 * n + 2)) (c : Fin 1) :
    platoonMatrixB n r c = if r = 1 then 1 else 0 := by
  fin_cases c
  have hr1_iff : r = 1 ↔ r.val = 1 := ⟨fun h ↦ h ▸ fin_two_mul_add_two_val_one n,
    fun h ↦ Fin.ext (h.trans (fin_two_mul_add_two_val_one n).symm)⟩
  dsimp [platoonMatrixB]
  by_cases hr0 : r.val = 0
  · have hrne : r ≠ 1 := fun h ↦ by rw [hr1_iff] at h; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hrne h)), hr0, finMod2_zero]
    rfl
  · by_cases hr1 : r.val = 1
    · have hreq : r = 1 := hr1_iff.mpr hr1
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hreq)), hr1, finMod2_one]
      rfl
    · have hrne : r ≠ 1 := fun h ↦ hr1 (hr1_iff.mp h)
      have hdiv : r.val / 2 ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hrne h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hdiv h))]
      exact blockB2_apply _ _

/-! ### 4. Right matrix-vector (`mulVec`) and left covector-transpose (`Aᵀ *ᵥ ρ`) APIs -/

private lemma sum_fin_eq_of_support_two {m : ℕ} {S : Type*} [AddCommMonoid S]
    (f : Fin m → S) (a b : Fin m) (hab : a ≠ b)
    (hz : ∀ x : Fin m, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : Fin m, f x = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin m))), Finset.sum_pair hab]
  intro x _ hx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact hz x hx.1 hx.2

private lemma sum_fin_eq_of_support_three {m : ℕ} {S : Type*} [AddCommMonoid S]
    (f : Fin m → S) (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hz : ∀ x : Fin m, x ≠ a → x ≠ b → x ≠ c → f x = 0) :
    ∑ x : Fin m, f x = f a + f b + f c := by
  classical
  have ha : a ∉ ({b, c} : Finset (Fin m)) := by simp [hab, hac]
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c} : Finset (Fin m))),
    Finset.sum_insert ha, Finset.sum_pair hbc, add_assoc]
  intro x _ hx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact hz x hx.1 hx.2.1 hx.2.2

private lemma sum_fin_eq_of_support_four {m : ℕ} {S : Type*} [AddCommMonoid S]
    (f : Fin m → S) (a b c d : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hz : ∀ x : Fin m, x ≠ a → x ≠ b → x ≠ c → x ≠ d → f x = 0) :
    ∑ x : Fin m, f x = f a + f b + f c + f d := by
  classical
  have ha : a ∉ ({b, c, d} : Finset (Fin m)) := by simp [hab, hac, had]
  have hb : b ∉ ({c, d} : Finset (Fin m)) := by simp [hbc, hbd]
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c, d} : Finset (Fin m))),
    Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_pair hcd]
  · abel
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hz x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

@[simp, grind =]
theorem platoonMatrixA_mulVec_zero {n : ℕ} (α₁ α₂ α₃ : ℝ) (X : Fin (2 * n + 2) → ℝ) :
    (platoonMatrixA n α₁ α₂ α₃ *ᵥ X) 0 = X 1 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (1 : Fin (2 * n + 2))]
  · simp [platoonMatrixA_apply_zero_row]
  · intro c hc; simp [platoonMatrixA_apply_zero_row, hc]

@[simp, grind =]
theorem platoonMatrixA_mulVec_one {n : ℕ} (α₁ α₂ α₃ : ℝ) (X : Fin (2 * n + 2) → ℝ) :
    (platoonMatrixA n α₁ α₂ α₃ *ᵥ X) 1 = 0 := by
  simp [Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem platoonMatrixA_mulVec_even {n : ℕ} (α₁ α₂ α₃ : ℝ) (X : Fin (2 * n + 2) → ℝ)
    (i : Fin n) {h : 2 * i.val + 2 < 2 * n + 2} :
    (platoonMatrixA n α₁ α₂ α₃ *ᵥ X) ⟨2 * i.val + 2, h⟩ =
      X ⟨2 * i.val + 1, by omega⟩ - X ⟨2 * i.val + 3, by omega⟩ := by
  let c₁ : Fin (2 * n + 2) := ⟨2 * i.val + 1, by omega⟩
  let c₃ : Fin (2 * n + 2) := ⟨2 * i.val + 3, by omega⟩
  have h13 : c₁ ≠ c₃ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [c₁, c₃] at this; omega
  rw [Matrix.mulVec, dotProduct, sum_fin_eq_of_support_two _ c₁ c₃ h13]
  · simp only [platoonMatrixA_apply_even_row, c₁, c₃]
    have hne : (2 * i.val + 3 = 2 * i.val + 1) = False := eq_false (by omega)
    simp only [ite_true, hne, ite_false]
    ring
  · intro c hc1 hc3
    have hv1 : c.val ≠ 2 * i.val + 1 := fun hv ↦ hc1 (Fin.ext hv)
    have hv3 : c.val ≠ 2 * i.val + 3 := fun hv ↦ hc3 (Fin.ext hv)
    simp [platoonMatrixA_apply_even_row, hv1, hv3]

@[simp, grind =]
theorem platoonMatrixA_mulVec_odd {n : ℕ} (α₁ α₂ α₃ : ℝ) (X : Fin (2 * n + 2) → ℝ)
    (i : Fin n) {h : 2 * i.val + 3 < 2 * n + 2} :
    (platoonMatrixA n α₁ α₂ α₃ *ᵥ X) ⟨2 * i.val + 3, h⟩ =
      α₁ * X ⟨2 * i.val + 2, by omega⟩ - α₂ * X ⟨2 * i.val + 3, by omega⟩ +
        α₃ * X ⟨2 * i.val + 1, by omega⟩ := by
  let c₁ : Fin (2 * n + 2) := ⟨2 * i.val + 1, by omega⟩
  let c₂ : Fin (2 * n + 2) := ⟨2 * i.val + 2, by omega⟩
  let c₃ : Fin (2 * n + 2) := ⟨2 * i.val + 3, by omega⟩
  have h12 : c₁ ≠ c₂ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [c₁, c₂] at this; omega
  have h13 : c₁ ≠ c₃ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [c₁, c₃] at this; omega
  have h23 : c₂ ≠ c₃ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [c₂, c₃] at this; omega
  rw [Matrix.mulVec, dotProduct, sum_fin_eq_of_support_three _ c₁ c₂ c₃ h12 h13 h23]
  · simp only [platoonMatrixA_apply_odd_row, c₁, c₂, c₃]
    have h21 : (2 * i.val + 2 = 2 * i.val + 1) = False := eq_false (by omega)
    have h31 : (2 * i.val + 3 = 2 * i.val + 1) = False := eq_false (by omega)
    have h32 : (2 * i.val + 3 = 2 * i.val + 2) = False := eq_false (by omega)
    simp only [ite_true, h21, h31, h32, ite_false]
    ring
  · intro c hc1 hc2 hc3
    have hv1 : c.val ≠ 2 * i.val + 1 := fun hv ↦ hc1 (Fin.ext hv)
    have hv2 : c.val ≠ 2 * i.val + 2 := fun hv ↦ hc2 (Fin.ext hv)
    have hv3 : c.val ≠ 2 * i.val + 3 := fun hv ↦ hc3 (Fin.ext hv)
    simp [platoonMatrixA_apply_odd_row, hv1, hv2, hv3]

@[simp, grind =]
theorem platoonMatrixB_mulVec_zero {n : ℕ} (u : Fin 1 → ℝ) :
    (platoonMatrixB n *ᵥ u) 0 = 0 := by
  have h01 : (0 : Fin (2 * n + 2)) ≠ 1 := fun heq ↦ by
    have := congrArg Fin.val heq; rw [Fin.val_zero, fin_two_mul_add_two_val_one] at this; omega
  simp [Matrix.mulVec, dotProduct, platoonMatrixB_apply, h01]

@[simp, grind =]
theorem platoonMatrixB_mulVec_one {n : ℕ} (u : Fin 1 → ℝ) :
    (platoonMatrixB n *ᵥ u) 1 = u 0 := by
  simp [Matrix.mulVec, dotProduct, platoonMatrixB_apply]

@[simp, grind =]
theorem platoonMatrixB_mulVec_even {n : ℕ} (u : Fin 1 → ℝ) (i : Fin n)
    {h : 2 * i.val + 2 < 2 * n + 2} :
    (platoonMatrixB n *ᵥ u) ⟨2 * i.val + 2, h⟩ = 0 := by
  have hne : (⟨2 * i.val + 2, h⟩ : Fin (2 * n + 2)) ≠ 1 := fun heq ↦ by
    have hv := congrArg Fin.val heq
    rw [fin_two_mul_add_two_val_one] at hv
    dsimp at hv
    exact absurd (Nat.succ.inj hv) (Nat.succ_ne_zero (2 * i.val))
  simp [Matrix.mulVec, dotProduct, platoonMatrixB_apply, hne]

@[simp, grind =]
theorem platoonMatrixB_mulVec_odd {n : ℕ} (u : Fin 1 → ℝ) (i : Fin n)
    {h : 2 * i.val + 3 < 2 * n + 2} :
    (platoonMatrixB n *ᵥ u) ⟨2 * i.val + 3, h⟩ = 0 := by
  have hne : (⟨2 * i.val + 3, h⟩ : Fin (2 * n + 2)) ≠ 1 := fun heq ↦ by
    have hv := congrArg Fin.val heq
    rw [fin_two_mul_add_two_val_one] at hv
    dsimp at hv
    exact absurd (Nat.succ.inj hv) (Nat.succ_ne_zero (2 * i.val + 1))
  simp [Matrix.mulVec, dotProduct, platoonMatrixB_apply, hne]

private lemma platoonMatrixA_transpose_ringHom_mulVec_zero {n : ℕ} {S : Type*} [CommRing S]
    (f : ℝ →+* S) (α₁ α₂ α₃ : ℝ) (ρ : Fin (2 * n + 2) → S) :
    (((platoonMatrixA n α₁ α₂ α₃)ᵀ.map f) *ᵥ ρ) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct]

private lemma platoonMatrixA_zero_transpose_ringHom_mulVec_one {S : Type*} [CommRing S]
    (f : ℝ →+* S) (α₁ α₂ α₃ : ℝ) (ρ : Fin 2 → S) :
    (((platoonMatrixA 0 α₁ α₂ α₃)ᵀ.map f) *ᵥ ρ) 1 = ρ 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma platoonMatrixA_transpose_ringHom_mulVec_one_of_pos {n : ℕ} (hn : 0 < n)
    {S : Type*} [CommRing S] (f : ℝ →+* S) (α₁ α₂ α₃ : ℝ) (ρ : Fin (2 * n + 2) → S) :
    (((platoonMatrixA n α₁ α₂ α₃)ᵀ.map f) *ᵥ ρ) 1 =
      ρ 0 + ρ ⟨2, by omega⟩ + f α₃ * ρ ⟨3, by omega⟩ := by
  let r₀ : Fin (2 * n + 2) := 0
  let r₂ : Fin (2 * n + 2) := ⟨2, by omega⟩
  let r₃ : Fin (2 * n + 2) := ⟨3, by omega⟩
  have h02 : r₀ ≠ r₂ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [r₀, r₂] at this; omega
  have h03 : r₀ ≠ r₃ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [r₀, r₃] at this; omega
  have h23 : r₂ ≠ r₃ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [r₂, r₃] at this; omega
  rw [Matrix.mulVec, dotProduct, sum_fin_eq_of_support_three _ r₀ r₂ r₃ h02 h03 h23]
  · simp [Matrix.transpose_apply, platoonMatrixA_apply_one_col, r₀, r₂, r₃]
  · intro r hr0 hr2 hr3
    have hv0 : r.val ≠ 0 := fun hv ↦ hr0 (Fin.ext hv)
    have hv2 : r.val ≠ 2 := fun hv ↦ hr2 (Fin.ext hv)
    have hv3 : r.val ≠ 3 := fun hv ↦ hr3 (Fin.ext hv)
    simp [Matrix.transpose_apply, platoonMatrixA_apply_one_col, hv0, hv2, hv3]

private lemma platoonMatrixA_transpose_ringHom_mulVec_even {n : ℕ} {S : Type*} [CommRing S]
    (f : ℝ →+* S) (α₁ α₂ α₃ : ℝ) (ρ : Fin (2 * n + 2) → S)
    (i : Fin n) {h : 2 * i.val + 2 < 2 * n + 2} :
    (((platoonMatrixA n α₁ α₂ α₃)ᵀ.map f) *ᵥ ρ) ⟨2 * i.val + 2, h⟩ =
      f α₁ * ρ ⟨2 * i.val + 3, by omega⟩ := by
  let r₃ : Fin (2 * n + 2) := ⟨2 * i.val + 3, by omega⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single r₃]
  · simp [Matrix.transpose_apply, platoonMatrixA_apply_even_col, r₃]
  · intro r hr
    have hv : r.val ≠ 2 * i.val + 3 := fun hv ↦ hr (Fin.ext hv)
    simp [Matrix.transpose_apply, platoonMatrixA_apply_even_col, hv]

private lemma platoonMatrixA_transpose_ringHom_mulVec_odd_of_lt {n : ℕ} {S : Type*} [CommRing S]
    (f : ℝ →+* S) (α₁ α₂ α₃ : ℝ) (ρ : Fin (2 * n + 2) → S)
    (i : Fin n) (hlt : i.val + 1 < n) {h : 2 * i.val + 3 < 2 * n + 2} :
    (((platoonMatrixA n α₁ α₂ α₃)ᵀ.map f) *ᵥ ρ) ⟨2 * i.val + 3, h⟩ =
      -ρ ⟨2 * i.val + 2, by omega⟩ - f α₂ * ρ ⟨2 * i.val + 3, by omega⟩ +
        ρ ⟨2 * i.val + 4, by omega⟩ + f α₃ * ρ ⟨2 * i.val + 5, by omega⟩ := by
  let r₂ : Fin (2 * n + 2) := ⟨2 * i.val + 2, by omega⟩
  let r₃ : Fin (2 * n + 2) := ⟨2 * i.val + 3, by omega⟩
  let r₄ : Fin (2 * n + 2) := ⟨2 * i.val + 4, by omega⟩
  let r₅ : Fin (2 * n + 2) := ⟨2 * i.val + 5, by omega⟩
  have h23 : r₂ ≠ r₃ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [r₂, r₃] at this; omega
  have h24 : r₂ ≠ r₄ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [r₂, r₄] at this; omega
  have h25 : r₂ ≠ r₅ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [r₂, r₅] at this; omega
  have h34 : r₃ ≠ r₄ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [r₃, r₄] at this; omega
  have h35 : r₃ ≠ r₅ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [r₃, r₅] at this; omega
  have h45 : r₄ ≠ r₅ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [r₄, r₅] at this; omega
  rw [Matrix.mulVec, dotProduct,
    sum_fin_eq_of_support_four _ r₂ r₃ r₄ r₅ h23 h24 h25 h34 h35 h45]
  · simp only [Matrix.map_apply, Matrix.transpose_apply, platoonMatrixA_apply_odd_col,
      r₂, r₃, r₄, r₅]
    have h32 : (2 * i.val + 3 = 2 * i.val + 2) = False := eq_false (by omega)
    have h42 : (2 * i.val + 4 = 2 * i.val + 2) = False := eq_false (by omega)
    have h43 : (2 * i.val + 4 = 2 * i.val + 3) = False := eq_false (by omega)
    have h52 : (2 * i.val + 5 = 2 * i.val + 2) = False := eq_false (by omega)
    have h53 : (2 * i.val + 5 = 2 * i.val + 3) = False := eq_false (by omega)
    have h54 : (2 * i.val + 5 = 2 * i.val + 4) = False := eq_false (by omega)
    simp only [ite_true, h32, h42, h43, h52, h53, h54, ite_false, map_neg, map_one]
    ring
  · intro r hr2 hr3 hr4 hr5
    have hv2 : r.val ≠ 2 * i.val + 2 := fun hv ↦ hr2 (Fin.ext hv)
    have hv3 : r.val ≠ 2 * i.val + 3 := fun hv ↦ hr3 (Fin.ext hv)
    have hv4 : r.val ≠ 2 * i.val + 4 := fun hv ↦ hr4 (Fin.ext hv)
    have hv5 : r.val ≠ 2 * i.val + 5 := fun hv ↦ hr5 (Fin.ext hv)
    simp [Matrix.transpose_apply, platoonMatrixA_apply_odd_col, hv2, hv3, hv4, hv5]

private lemma platoonMatrixA_transpose_ringHom_mulVec_odd_of_eq {n : ℕ} {S : Type*} [CommRing S]
    (f : ℝ →+* S) (α₁ α₂ α₃ : ℝ) (ρ : Fin (2 * n + 2) → S)
    (i : Fin n) (heq_last : i.val + 1 = n) {h : 2 * i.val + 3 < 2 * n + 2} :
    (((platoonMatrixA n α₁ α₂ α₃)ᵀ.map f) *ᵥ ρ) ⟨2 * i.val + 3, h⟩ =
      -ρ ⟨2 * i.val + 2, by omega⟩ - f α₂ * ρ ⟨2 * i.val + 3, by omega⟩ := by
  let r₂ : Fin (2 * n + 2) := ⟨2 * i.val + 2, by omega⟩
  let r₃ : Fin (2 * n + 2) := ⟨2 * i.val + 3, by omega⟩
  have h23 : r₂ ≠ r₃ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [r₂, r₃] at this; omega
  rw [Matrix.mulVec, dotProduct, sum_fin_eq_of_support_two _ r₂ r₃ h23]
  · simp only [Matrix.map_apply, Matrix.transpose_apply, platoonMatrixA_apply_odd_col, r₂, r₃]
    have h32 : (2 * i.val + 3 = 2 * i.val + 2) = False := eq_false (by omega)
    simp only [ite_true, h32, ite_false, map_neg, map_one]
    ring
  · intro r hr2 hr3
    have hv2 : r.val ≠ 2 * i.val + 2 := fun hv ↦ hr2 (Fin.ext hv)
    have hv3 : r.val ≠ 2 * i.val + 3 := fun hv ↦ hr3 (Fin.ext hv)
    have hv4 : r.val ≠ 2 * i.val + 4 := by omega
    have hv5 : r.val ≠ 2 * i.val + 5 := by omega
    simp [Matrix.transpose_apply, platoonMatrixA_apply_odd_col, hv2, hv3, hv4, hv5]

private lemma platoonMatrixB_transpose_ringHom_mulVec_zero {n : ℕ} {S : Type*} [CommRing S]
    (f : ℝ →+* S) (ρ : Fin (2 * n + 2) → S) :
    (((platoonMatrixB n)ᵀ.map f) *ᵥ ρ) 0 = ρ 1 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (1 : Fin (2 * n + 2))]
  · simp [Matrix.transpose_apply, platoonMatrixB_apply]
  · intro r hr; simp [Matrix.transpose_apply, platoonMatrixB_apply, hr]

@[simp, grind =]
theorem platoonMatrixA_transpose_mulVec_zero {n : ℕ} (α₁ α₂ α₃ : ℝ)
    (ρ : Fin (2 * n + 2) → ℝ) :
    ((platoonMatrixA n α₁ α₂ α₃)ᵀ *ᵥ ρ) 0 = 0 := by
  simpa using platoonMatrixA_transpose_ringHom_mulVec_zero (RingHom.id ℝ) α₁ α₂ α₃ ρ

@[grind =]
theorem platoonMatrixA_zero_transpose_mulVec_one (α₁ α₂ α₃ : ℝ) (ρ : Fin 2 → ℝ) :
    ((platoonMatrixA 0 α₁ α₂ α₃)ᵀ *ᵥ ρ) 1 = ρ 0 := by
  simpa using platoonMatrixA_zero_transpose_ringHom_mulVec_one (RingHom.id ℝ) α₁ α₂ α₃ ρ

theorem platoonMatrixA_transpose_mulVec_one_of_pos {n : ℕ} (hn : 0 < n) (α₁ α₂ α₃ : ℝ)
    (ρ : Fin (2 * n + 2) → ℝ) :
    ((platoonMatrixA n α₁ α₂ α₃)ᵀ *ᵥ ρ) 1 =
      ρ 0 + ρ ⟨2, by omega⟩ + α₃ * ρ ⟨3, by omega⟩ := by
  simpa using platoonMatrixA_transpose_ringHom_mulVec_one_of_pos hn (RingHom.id ℝ) α₁ α₂ α₃ ρ

@[simp, grind =]
theorem platoonMatrixA_transpose_mulVec_even {n : ℕ} (α₁ α₂ α₃ : ℝ)
    (ρ : Fin (2 * n + 2) → ℝ) (i : Fin n) {h : 2 * i.val + 2 < 2 * n + 2} :
    ((platoonMatrixA n α₁ α₂ α₃)ᵀ *ᵥ ρ) ⟨2 * i.val + 2, h⟩ =
      α₁ * ρ ⟨2 * i.val + 3, by omega⟩ := by
  simpa using platoonMatrixA_transpose_ringHom_mulVec_even (RingHom.id ℝ) α₁ α₂ α₃ ρ i

theorem platoonMatrixA_transpose_mulVec_odd_of_lt {n : ℕ} (α₁ α₂ α₃ : ℝ)
    (ρ : Fin (2 * n + 2) → ℝ) (i : Fin n) (hlt : i.val + 1 < n)
    {h : 2 * i.val + 3 < 2 * n + 2} :
    ((platoonMatrixA n α₁ α₂ α₃)ᵀ *ᵥ ρ) ⟨2 * i.val + 3, h⟩ =
      -ρ ⟨2 * i.val + 2, by omega⟩ - α₂ * ρ ⟨2 * i.val + 3, by omega⟩ +
        ρ ⟨2 * i.val + 4, by omega⟩ + α₃ * ρ ⟨2 * i.val + 5, by omega⟩ := by
  simpa using platoonMatrixA_transpose_ringHom_mulVec_odd_of_lt (RingHom.id ℝ) α₁ α₂ α₃ ρ i hlt

theorem platoonMatrixA_transpose_mulVec_odd_of_eq {n : ℕ} (α₁ α₂ α₃ : ℝ)
    (ρ : Fin (2 * n + 2) → ℝ) (i : Fin n) (heq_last : i.val + 1 = n)
    {h : 2 * i.val + 3 < 2 * n + 2} :
    ((platoonMatrixA n α₁ α₂ α₃)ᵀ *ᵥ ρ) ⟨2 * i.val + 3, h⟩ =
      -ρ ⟨2 * i.val + 2, by omega⟩ - α₂ * ρ ⟨2 * i.val + 3, by omega⟩ := by
  simpa using
    platoonMatrixA_transpose_ringHom_mulVec_odd_of_eq (RingHom.id ℝ) α₁ α₂ α₃ ρ i heq_last

@[simp, grind =]
theorem platoonMatrixB_transpose_mulVec_zero {n : ℕ} (ρ : Fin (2 * n + 2) → ℝ) :
    ((platoonMatrixB n)ᵀ *ᵥ ρ) 0 = ρ 1 := by
  simpa using platoonMatrixB_transpose_ringHom_mulVec_zero (RingHom.id ℝ) ρ

@[simp, grind =]
theorem platoonMatrixB_transpose_mulVec_eq_zero_iff {n : ℕ} (ρ : Fin (2 * n + 2) → ℝ) :
    (platoonMatrixB n)ᵀ *ᵥ ρ = 0 ↔ ρ 1 = 0 :=
  ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ by ext c; fin_cases c; simpa⟩

/-- Real `vecMul` bridge `ρ ᵥ* A = Aᵀ *ᵥ ρ` for `platoonMatrixA`. -/
theorem vecMul_platoonMatrixA {n : ℕ} (α₁ α₂ α₃ : ℝ) (ρ : Fin (2 * n + 2) → ℝ) :
    ρ ᵥ* platoonMatrixA n α₁ α₂ α₃ = (platoonMatrixA n α₁ α₂ α₃)ᵀ *ᵥ ρ :=
  (Matrix.mulVec_transpose (platoonMatrixA n α₁ α₂ α₃) ρ).symm

/-- Real `vecMul` bridge `ρ ᵥ* B = Bᵀ *ᵥ ρ` for `platoonMatrixB`. -/
theorem vecMul_platoonMatrixB {n : ℕ} (ρ : Fin (2 * n + 2) → ℝ) :
    ρ ᵥ* platoonMatrixB n = (platoonMatrixB n)ᵀ *ᵥ ρ :=
  (Matrix.mulVec_transpose (platoonMatrixB n) ρ).symm

@[grind =]
theorem platoonMatrixA_transpose_map_complex_mulVec_zero {n : ℕ} (α₁ α₂ α₃ : ℝ)
    (ρ : Fin (2 * n + 2) → ℂ) :
    (((platoonMatrixA n α₁ α₂ α₃)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ) 0 = 0 :=
  platoonMatrixA_transpose_ringHom_mulVec_zero (algebraMap ℝ ℂ) α₁ α₂ α₃ ρ

@[grind =]
theorem platoonMatrixA_zero_transpose_map_complex_mulVec_one (α₁ α₂ α₃ : ℝ) (ρ : Fin 2 → ℂ) :
    (((platoonMatrixA 0 α₁ α₂ α₃)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ) 1 = ρ 0 :=
  platoonMatrixA_zero_transpose_ringHom_mulVec_one (algebraMap ℝ ℂ) α₁ α₂ α₃ ρ

theorem platoonMatrixA_transpose_map_complex_mulVec_one_of_pos {n : ℕ} (hn : 0 < n)
    (α₁ α₂ α₃ : ℝ) (ρ : Fin (2 * n + 2) → ℂ) :
    (((platoonMatrixA n α₁ α₂ α₃)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ) 1 =
      ρ 0 + ρ ⟨2, by omega⟩ + (α₃ : ℂ) * ρ ⟨3, by omega⟩ :=
  platoonMatrixA_transpose_ringHom_mulVec_one_of_pos hn (algebraMap ℝ ℂ) α₁ α₂ α₃ ρ

@[grind =]
theorem platoonMatrixA_transpose_map_complex_mulVec_even {n : ℕ} (α₁ α₂ α₃ : ℝ)
    (ρ : Fin (2 * n + 2) → ℂ) (i : Fin n) {h : 2 * i.val + 2 < 2 * n + 2} :
    (((platoonMatrixA n α₁ α₂ α₃)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ) ⟨2 * i.val + 2, h⟩ =
      (α₁ : ℂ) * ρ ⟨2 * i.val + 3, by omega⟩ :=
  platoonMatrixA_transpose_ringHom_mulVec_even (algebraMap ℝ ℂ) α₁ α₂ α₃ ρ i

theorem platoonMatrixA_transpose_map_complex_mulVec_odd_of_lt {n : ℕ} (α₁ α₂ α₃ : ℝ)
    (ρ : Fin (2 * n + 2) → ℂ) (i : Fin n) (hlt : i.val + 1 < n)
    {h : 2 * i.val + 3 < 2 * n + 2} :
    (((platoonMatrixA n α₁ α₂ α₃)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ) ⟨2 * i.val + 3, h⟩ =
      -ρ ⟨2 * i.val + 2, by omega⟩ - (α₂ : ℂ) * ρ ⟨2 * i.val + 3, by omega⟩ +
        ρ ⟨2 * i.val + 4, by omega⟩ + (α₃ : ℂ) * ρ ⟨2 * i.val + 5, by omega⟩ :=
  platoonMatrixA_transpose_ringHom_mulVec_odd_of_lt (algebraMap ℝ ℂ) α₁ α₂ α₃ ρ i hlt

theorem platoonMatrixA_transpose_map_complex_mulVec_odd_of_eq {n : ℕ} (α₁ α₂ α₃ : ℝ)
    (ρ : Fin (2 * n + 2) → ℂ) (i : Fin n) (heq_last : i.val + 1 = n)
    {h : 2 * i.val + 3 < 2 * n + 2} :
    (((platoonMatrixA n α₁ α₂ α₃)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ) ⟨2 * i.val + 3, h⟩ =
      -ρ ⟨2 * i.val + 2, by omega⟩ - (α₂ : ℂ) * ρ ⟨2 * i.val + 3, by omega⟩ :=
  platoonMatrixA_transpose_ringHom_mulVec_odd_of_eq (algebraMap ℝ ℂ) α₁ α₂ α₃ ρ i heq_last

@[grind =]
theorem platoonMatrixB_transpose_map_complex_mulVec_zero {n : ℕ} (ρ : Fin (2 * n + 2) → ℂ) :
    (((platoonMatrixB n)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ) 0 = ρ 1 :=
  platoonMatrixB_transpose_ringHom_mulVec_zero (algebraMap ℝ ℂ) ρ

@[grind =]
theorem platoonMatrixB_transpose_map_complex_mulVec_eq_zero_iff {n : ℕ}
    (ρ : Fin (2 * n + 2) → ℂ) :
    ((platoonMatrixB n)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ = 0 ↔ ρ 1 = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun h 0
    rwa [platoonMatrixB_transpose_map_complex_mulVec_zero] at h0
  · ext c
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    rw [Pi.zero_apply, platoonMatrixB_transpose_map_complex_mulVec_zero, h]

/-- Complexified `vecMul` bridge `ρ ᵥ* A_ℂ = Aᵀ_ℂ *ᵥ ρ` for `platoonMatrixA`. -/
theorem vecMul_platoonMatrixA_map_complex {n : ℕ} (α₁ α₂ α₃ : ℝ) (ρ : Fin (2 * n + 2) → ℂ) :
    ρ ᵥ* ((platoonMatrixA n α₁ α₂ α₃).map (algebraMap ℝ ℂ)) =
      ((platoonMatrixA n α₁ α₂ α₃)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ := by
  rw [← Matrix.mulVec_transpose, Matrix.transpose_map]

/-- Complexified `vecMul` bridge `ρ ᵥ* B_ℂ = Bᵀ_ℂ *ᵥ ρ` for `platoonMatrixB`. -/
theorem vecMul_platoonMatrixB_map_complex {n : ℕ} (ρ : Fin (2 * n + 2) → ℂ) :
    ρ ᵥ* ((platoonMatrixB n).map (algebraMap ℝ ℂ)) =
      ((platoonMatrixB n)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ := by
  rw [← Matrix.mulVec_transpose, Matrix.transpose_map]

/-! ### 5. Block-lower-triangular `Matrix.fromBlocks` step equivalences -/

/-- Index equivalence `(Fin (2 * n + 2)) ⊕ Fin 2 ≃ Fin (2 * (n + 1) + 2)` splitting the last
HDV's $2$-state block off `platoonMatrixA (n + 1)`. -/
def platoonStepEquiv (n : ℕ) : Fin (2 * n + 2) ⊕ Fin 2 ≃ Fin (2 * (n + 1) + 2) where
  toFun
    | Sum.inl k => ⟨k.val, by omega⟩
    | Sum.inr j => ⟨2 * n + 2 + j.val, by omega⟩
  invFun m :=
    if h : m.val < 2 * n + 2 then Sum.inl ⟨m.val, h⟩
    else Sum.inr ⟨m.val - (2 * n + 2), by omega⟩
  left_inv x := by
    rcases x with k | j
    · simp [k.isLt]
    · have hnot : ¬ (2 * n + 2 + j.val < 2 * n + 2) := by omega
      simp [hnot]
  right_inv m := by
    dsimp
    split_ifs with h
    · rfl
    · ext; dsimp; omega

@[simp, grind =]
theorem platoonStepEquiv_inl (n : ℕ) (k : Fin (2 * n + 2)) :
    platoonStepEquiv n (Sum.inl k) = ⟨k.val, by omega⟩ := by rfl

@[simp, grind =]
theorem platoonStepEquiv_inr (n : ℕ) (j : Fin 2) :
    platoonStepEquiv n (Sum.inr j) = ⟨2 * n + 2 + j.val, by omega⟩ := by rfl

@[simp, grind =]
theorem platoonStepEquiv_symm_apply (n : ℕ) (m : Fin (2 * (n + 1) + 2)) :
    (platoonStepEquiv n).symm m =
      if h : m.val < 2 * n + 2 then Sum.inl ⟨m.val, h⟩
      else Sum.inr ⟨m.val - (2 * n + 2), by omega⟩ := by rfl

/-- Bottom-left $2 \times (2n + 2)$ coupling block $[0, \ldots, 0, A_2]$ connecting vehicle $n$
to vehicle $n + 1$ in `platoonMatrixA (n + 1)`. -/
def platoonStepCoupling (n : ℕ) (α₃ : ℝ) : Matrix (Fin 2) (Fin (2 * n + 2)) ℝ :=
  Matrix.of fun i c ↦ if c.val / 2 = n then blockA2 α₃ i (finMod2 c.val) else 0

theorem platoonStepCoupling_def (n : ℕ) (α₃ : ℝ) :
    platoonStepCoupling n α₃ =
      Matrix.of fun i c ↦ if c.val / 2 = n then blockA2 α₃ i (finMod2 c.val) else 0 := by rfl

/-- Block-lower-triangular recursion for `platoonMatrixA (n + 1)` via `platoonStepEquiv`. -/
theorem reindex_platoonStepEquiv_fromBlocks (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    Matrix.reindex (platoonStepEquiv n) (platoonStepEquiv n)
        (Matrix.fromBlocks (platoonMatrixA n α₁ α₂ α₃) 0
          (platoonStepCoupling n α₃) (blockA1 α₁ α₂)) =
      platoonMatrixA (n + 1) α₁ α₂ α₃ := by
  suffices hsub :
      Matrix.fromBlocks (platoonMatrixA n α₁ α₂ α₃) 0
          (platoonStepCoupling n α₃) (blockA1 α₁ α₂) =
        (platoonMatrixA (n + 1) α₁ α₂ α₃).submatrix
          (platoonStepEquiv n) (platoonStepEquiv n) by
    rw [Matrix.reindex_apply, hsub, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id]
  ext (r | i) (c | j)
  · rfl
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.submatrix_apply,
      platoonStepEquiv_inl, platoonStepEquiv_inr, platoonMatrixA_def, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  · simp only [Matrix.fromBlocks_apply₂₁, platoonStepCoupling_def, Matrix.submatrix_apply,
      platoonStepEquiv_inr, platoonStepEquiv_inl, platoonMatrixA_def, Matrix.of_apply]
    have hi : finMod2 (2 * n + 2 + i.val) = i := by ext; dsimp [finMod2]; omega
    rw [hi]
    split_ifs <;> first | rfl | omega
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, platoonStepEquiv_inr,
      platoonMatrixA_def, Matrix.of_apply]
    have hi : finMod2 (2 * n + 2 + i.val) = i := by ext; dsimp [finMod2]; omega
    have hj : finMod2 (2 * n + 2 + j.val) = j := by ext; dsimp [finMod2]; omega
    rw [hi, hj]
    split_ifs <;> first | rfl | omega

/-- Index equivalence `(Fin (2 * n)) ⊕ Fin 2 ≃ Fin (2 * (n + 1))` splitting the last HDV's
$2$-state block off `hdvSubsystemMatrixA (n + 1)`. -/
def hdvStepEquiv (n : ℕ) : Fin (2 * n) ⊕ Fin 2 ≃ Fin (2 * (n + 1)) where
  toFun
    | Sum.inl k => ⟨k.val, by omega⟩
    | Sum.inr j => ⟨2 * n + j.val, by omega⟩
  invFun m :=
    if h : m.val < 2 * n then Sum.inl ⟨m.val, h⟩
    else Sum.inr ⟨m.val - 2 * n, by omega⟩
  left_inv x := by
    rcases x with k | j
    · simp [k.isLt]
    · have hnot : ¬ (2 * n + j.val < 2 * n) := by omega
      simp [hnot]
  right_inv m := by
    dsimp
    split_ifs with h
    · rfl
    · ext; dsimp; omega

@[simp, grind =]
theorem hdvStepEquiv_inl (n : ℕ) (k : Fin (2 * n)) :
    hdvStepEquiv n (Sum.inl k) = ⟨k.val, by omega⟩ := by rfl

@[simp, grind =]
theorem hdvStepEquiv_inr (n : ℕ) (j : Fin 2) :
    hdvStepEquiv n (Sum.inr j) = ⟨2 * n + j.val, by omega⟩ := by rfl

@[simp, grind =]
theorem hdvStepEquiv_symm_apply (n : ℕ) (m : Fin (2 * (n + 1))) :
    (hdvStepEquiv n).symm m =
      if h : m.val < 2 * n then Sum.inl ⟨m.val, h⟩
      else Sum.inr ⟨m.val - 2 * n, by omega⟩ := by rfl

/-- Bottom-left $2 \times 2n$ coupling block connecting HDV $n$ to HDV $n + 1$ in
`hdvSubsystemMatrixA (n + 1)`. -/
def hdvStepCoupling (n : ℕ) (α₃ : ℝ) : Matrix (Fin 2) (Fin (2 * n)) ℝ :=
  Matrix.of fun i c ↦ if (c.val + 2) / 2 = n then blockA2 α₃ i (finMod2 (c.val + 2)) else 0

theorem hdvStepCoupling_def (n : ℕ) (α₃ : ℝ) :
    hdvStepCoupling n α₃ =
      Matrix.of fun i c ↦
        if (c.val + 2) / 2 = n then blockA2 α₃ i (finMod2 (c.val + 2)) else 0 := by rfl

/-- Block-lower-triangular recursion for `hdvSubsystemMatrixA (n + 1)` via `hdvStepEquiv`. -/
theorem reindex_hdvStepEquiv_fromBlocks (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    Matrix.reindex (hdvStepEquiv n) (hdvStepEquiv n)
        (Matrix.fromBlocks (hdvSubsystemMatrixA n α₁ α₂ α₃) 0
          (hdvStepCoupling n α₃) (blockA1 α₁ α₂)) =
      hdvSubsystemMatrixA (n + 1) α₁ α₂ α₃ := by
  suffices hsub :
      Matrix.fromBlocks (hdvSubsystemMatrixA n α₁ α₂ α₃) 0
          (hdvStepCoupling n α₃) (blockA1 α₁ α₂) =
        (hdvSubsystemMatrixA (n + 1) α₁ α₂ α₃).submatrix
          (hdvStepEquiv n) (hdvStepEquiv n) by
    rw [Matrix.reindex_apply, hsub, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id]
  ext (r | i) (c | j)
  · rfl
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.submatrix_apply,
      hdvStepEquiv_inl, hdvStepEquiv_inr, hdvSubsystemMatrixA_def, platoonMatrixA_def,
      Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  · simp only [Matrix.fromBlocks_apply₂₁, hdvStepCoupling_def, Matrix.submatrix_apply,
      hdvStepEquiv_inr, hdvStepEquiv_inl, hdvSubsystemMatrixA_def, platoonMatrixA_def,
      Matrix.of_apply]
    have hi : finMod2 (2 * n + i.val + 2) = i := by ext; dsimp [finMod2]; omega
    rw [hi]
    split_ifs <;> first | rfl | omega
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, hdvStepEquiv_inr,
      hdvSubsystemMatrixA_def, platoonMatrixA_def, Matrix.of_apply]
    have hi : finMod2 (2 * n + i.val + 2) = i := by ext; dsimp [finMod2]; omega
    have hj : finMod2 (2 * n + j.val + 2) = j := by ext; dsimp [finMod2]; omega
    rw [hi, hj]
    split_ifs <;> first | rfl | omega

/-- Index equivalence `Fin 1 ⊕ Fin (2 * n) ≃ Fin (2 * n + 1)` splitting the leading CAV velocity
coordinate $v_0$ from the $2n$-dimensional HDV error block in `reducedPlatoonMatrixA n`. -/
def reducedSplitEquiv (n : ℕ) : Fin 1 ⊕ Fin (2 * n) ≃ Fin (2 * n + 1) where
  toFun
    | Sum.inl k => ⟨k.val, by omega⟩
    | Sum.inr k => ⟨k.val + 1, by omega⟩
  invFun m :=
    if h : m.val = 0 then Sum.inl ⟨0, by omega⟩
    else Sum.inr ⟨m.val - 1, by omega⟩
  left_inv x := by
    rcases x with k | k
    · fin_cases k; simp
    · simp
  right_inv m := by
    dsimp
    split_ifs with h
    · ext; dsimp; omega
    · ext; dsimp; omega

@[simp, grind =]
theorem reducedSplitEquiv_inl (n : ℕ) (k : Fin 1) :
    reducedSplitEquiv n (Sum.inl k) = ⟨k.val, by omega⟩ := by rfl

@[simp, grind =]
theorem reducedSplitEquiv_inr (n : ℕ) (k : Fin (2 * n)) :
    reducedSplitEquiv n (Sum.inr k) = ⟨k.val + 1, by omega⟩ := by rfl

@[simp, grind =]
theorem reducedSplitEquiv_symm_apply (n : ℕ) (m : Fin (2 * n + 1)) :
    (reducedSplitEquiv n).symm m =
      if h : m.val = 0 then Sum.inl ⟨0, by omega⟩ else Sum.inr ⟨m.val - 1, by omega⟩ := by rfl

/-- Bottom-left $2n \times 1$ coupling column feeding leading-CAV velocity $v_0$ into the first
HDV's $(d_1, v_1)$ equations inside `reducedPlatoonMatrixA n`. -/
def reducedLeadCoupling (n : ℕ) (α₃ : ℝ) : Matrix (Fin (2 * n)) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ if r.val / 2 = 0 then blockA2 α₃ (finMod2 r.val) 1 else 0

theorem reducedLeadCoupling_def (n : ℕ) (α₃ : ℝ) :
    reducedLeadCoupling n α₃ =
      Matrix.of fun r _ ↦ if r.val / 2 = 0 then blockA2 α₃ (finMod2 r.val) 1 else 0 := by rfl

/-- Block-lower-triangular decomposition of `reducedPlatoonMatrixA n` with zero top row (`0` on
`Fin 1 × Fin 1` and `Fin 1 × Fin (2 * n)`), bottom-left `reducedLeadCoupling n α₃`, and
bottom-right `hdvSubsystemMatrixA n α₁ α₂ α₃`. -/
theorem reindex_reducedSplitEquiv_fromBlocks (n : ℕ) (α₁ α₂ α₃ : ℝ) :
    Matrix.reindex (reducedSplitEquiv n) (reducedSplitEquiv n)
        (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
          (reducedLeadCoupling n α₃) (hdvSubsystemMatrixA n α₁ α₂ α₃)) =
      reducedPlatoonMatrixA n α₁ α₂ α₃ := by
  suffices hsub :
      Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
          (reducedLeadCoupling n α₃) (hdvSubsystemMatrixA n α₁ α₂ α₃) =
        (reducedPlatoonMatrixA n α₁ α₂ α₃).submatrix
          (reducedSplitEquiv n) (reducedSplitEquiv n) by
    rw [Matrix.reindex_apply, hsub, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id]
  have h1 : (⟨0 + 1, by omega⟩ : Fin (2 * n + 2)) = 1 :=
    Fin.ext (fin_two_mul_add_two_val_one n).symm
  ext (a | r) (b | c)
  · fin_cases a; fin_cases b
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, Matrix.submatrix_apply,
      reducedSplitEquiv_inl, reducedPlatoonMatrixA_def]
    change 0 = platoonMatrixA n α₁ α₂ α₃ ⟨0 + 1, by omega⟩ ⟨0 + 1, by omega⟩
    rw [h1, platoonMatrixA_apply_one_row]
  · fin_cases a
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.submatrix_apply,
      reducedSplitEquiv_inl, reducedSplitEquiv_inr, reducedPlatoonMatrixA_def]
    change 0 = platoonMatrixA n α₁ α₂ α₃ ⟨0 + 1, by omega⟩ ⟨c.val + 1 + 1, by omega⟩
    rw [h1, platoonMatrixA_apply_one_row]
  · fin_cases b
    simp only [Matrix.fromBlocks_apply₂₁, reducedLeadCoupling_def, Matrix.submatrix_apply,
      reducedSplitEquiv_inr, reducedSplitEquiv_inl, reducedPlatoonMatrixA_def, platoonMatrixA_def,
      Matrix.of_apply]
    have hmod : finMod2 (r.val + 1 + 1) = finMod2 r.val := finMod2_add_two r.val
    have hm1 : finMod2 (0 + 1) = 1 := finMod2_one
    rw [hmod, hm1]
    split_ifs <;> first | rfl | omega
  · rfl

/-! ### 6. Subsystem `mulVec` identities and autonomous ODE trajectory projections -/

/-- Row `0` of `reducedPlatoonMatrixA` vanishes identically. -/
@[simp, grind =]
theorem reducedPlatoonMatrixA_apply_zero_row (n : ℕ) (α₁ α₂ α₃ : ℝ) (c : Fin (2 * n + 1)) :
    reducedPlatoonMatrixA n α₁ α₂ α₃ 0 c = 0 := by
  have h1 : (⟨(0 : Fin (2 * n + 1)).val + 1, by omega⟩ : Fin (2 * n + 2)) = 1 :=
    Fin.ext (fin_two_mul_add_two_val_one n).symm
  rw [reducedPlatoonMatrixA_def, Matrix.submatrix_apply, h1, platoonMatrixA_apply_one_row]

@[simp, grind =]
theorem reducedPlatoonMatrixA_mulVec_zero (n : ℕ) (α₁ α₂ α₃ : ℝ) (Y : Fin (2 * n + 1) → ℝ) :
    (reducedPlatoonMatrixA n α₁ α₂ α₃ *ᵥ Y) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Because column `0` of `platoonMatrixA` vanishes, the tail coordinates `1, ..., 2n + 1` of
`platoonMatrixA *ᵥ X` coincide with `reducedPlatoonMatrixA *ᵥ Y` on the tail vector
$Y_j = X_{j + 1}$. -/
theorem platoonMatrixA_mulVec_tail_reduced {n : ℕ} (α₁ α₂ α₃ : ℝ)
    (X : Fin (2 * n + 2) → ℝ) (k : Fin (2 * n + 1)) :
    (platoonMatrixA n α₁ α₂ α₃ *ᵥ X) ⟨k.val + 1, by omega⟩ =
      (reducedPlatoonMatrixA n α₁ α₂ α₃ *ᵥ
        fun j : Fin (2 * n + 1) ↦ X ⟨j.val + 1, by omega⟩) k := by
  simp only [Matrix.mulVec, dotProduct, reducedPlatoonMatrixA_def, Matrix.submatrix_apply]
  rw [Fin.sum_univ_succ, platoonMatrixA_apply_zero_col, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Inhomogeneous decomposition of the HDV tail of `reducedPlatoonMatrixA *ᵥ Y` into the
autonomous HDV action `hdvSubsystemMatrixA *ᵥ Z` plus leading-CAV velocity forcing
`reducedLeadCoupling n α₃ k 0 * Y 0`. -/
theorem reducedPlatoonMatrixA_mulVec_succ {n : ℕ} (α₁ α₂ α₃ : ℝ)
    (Y : Fin (2 * n + 1) → ℝ) (k : Fin (2 * n)) :
    (reducedPlatoonMatrixA n α₁ α₂ α₃ *ᵥ Y) ⟨k.val + 1, by omega⟩ =
      (hdvSubsystemMatrixA n α₁ α₂ α₃ *ᵥ
          fun j : Fin (2 * n) ↦ Y ⟨j.val + 1, by omega⟩) k +
        reducedLeadCoupling n α₃ k 0 * Y 0 := by
  have hentry : reducedPlatoonMatrixA n α₁ α₂ α₃ ⟨k.val + 1, by omega⟩ 0 =
      reducedLeadCoupling n α₃ k 0 := by
    have h := congrArg (fun M ↦ M (Sum.inr k) (Sum.inl 0))
      (show Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
          (reducedLeadCoupling n α₃) (hdvSubsystemMatrixA n α₁ α₂ α₃) =
        (reducedPlatoonMatrixA n α₁ α₂ α₃).submatrix
          (reducedSplitEquiv n) (reducedSplitEquiv n) by
        rw [← reindex_reducedSplitEquiv_fromBlocks n α₁ α₂ α₃, Matrix.reindex_apply,
          Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id])
    exact h.symm
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_succ, hentry, add_comm]
  exact congrArg (· + reducedLeadCoupling n α₃ k 0 * Y 0) (Finset.sum_congr rfl fun _ _ ↦ rfl)

/-- When the leading CAV velocity perturbation vanishes (`X 1 = 0`), the HDV error coordinates
`2, ..., 2n + 1` of `platoonMatrixA *ᵥ X` evolve purely via `hdvSubsystemMatrixA *ᵥ Z`. -/
theorem platoonMatrixA_mulVec_tail_hdv_of_one_eq_zero {n : ℕ} (α₁ α₂ α₃ : ℝ)
    {X : Fin (2 * n + 2) → ℝ} (hX1 : X 1 = 0) (k : Fin (2 * n)) :
    (platoonMatrixA n α₁ α₂ α₃ *ᵥ X) ⟨k.val + 2, by omega⟩ =
      (hdvSubsystemMatrixA n α₁ α₂ α₃ *ᵥ
        fun j : Fin (2 * n) ↦ X ⟨j.val + 2, by omega⟩) k := by
  have hk : (⟨k.val + 2, by omega⟩ : Fin (2 * n + 2)) =
      ⟨(⟨k.val + 1, by omega⟩ : Fin (2 * n + 1)).val + 1, by omega⟩ := rfl
  rw [hk, platoonMatrixA_mulVec_tail_reduced, reducedPlatoonMatrixA_mulVec_succ]
  have hY0 : (⟨(0 : Fin (2 * n + 1)).val + 1, by omega⟩ : Fin (2 * n + 2)) = 1 :=
    Fin.ext (fin_two_mul_add_two_val_one n).symm
  rw [hY0, hX1, mul_zero, add_zero]

/-- Along any solution of the autonomous full-platoon ODE $\dot{X} = A X$ within $I$ at time $t$,
the $(2n + 1)$-dimensional velocity-headway tail $Y_k(s) = X_{k + 1}(s)$ satisfies
$\dot{Y} = A_{\mathrm{red}} Y$. -/
theorem hasDerivWithinAt_reducedTail_of_platoonMatrixA {n : ℕ} {α₁ α₂ α₃ : ℝ}
    {X : ℝ → Fin (2 * n + 2) → ℝ} {I : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X (platoonMatrixA n α₁ α₂ α₃ *ᵥ X t) I t) :
    HasDerivWithinAt (fun s (k : Fin (2 * n + 1)) ↦ X s ⟨k.val + 1, by omega⟩)
      (reducedPlatoonMatrixA n α₁ α₂ α₃ *ᵥ
        fun k : Fin (2 * n + 1) ↦ X t ⟨k.val + 1, by omega⟩) I t := by
  rw [hasDerivWithinAt_pi] at hX ⊢
  intro k
  rw [← platoonMatrixA_mulVec_tail_reduced]
  exact hX ⟨k.val + 1, by omega⟩

/-- Global `HasDerivAt` specialization: along any solution of $\dot{X} = A X$ at $t$, the
$(2n + 1)$-dimensional velocity-headway tail $Y_k(s) = X_{k + 1}(s)$ satisfies
$\dot{Y} = A_{\mathrm{red}} Y$. -/
theorem hasDerivAt_reducedTail_of_platoonMatrixA {n : ℕ} {α₁ α₂ α₃ : ℝ}
    {X : ℝ → Fin (2 * n + 2) → ℝ} {t : ℝ}
    (hX : HasDerivAt X (platoonMatrixA n α₁ α₂ α₃ *ᵥ X t) t) :
    HasDerivAt (fun s (k : Fin (2 * n + 1)) ↦ X s ⟨k.val + 1, by omega⟩)
      (reducedPlatoonMatrixA n α₁ α₂ α₃ *ᵥ
        fun k : Fin (2 * n + 1) ↦ X t ⟨k.val + 1, by omega⟩) t := by
  rw [← hasDerivWithinAt_univ] at hX ⊢
  exact hasDerivWithinAt_reducedTail_of_platoonMatrixA hX

/-- Along any solution of $\dot{X} = A X$ within $I$ satisfying $X_1(t) = 0$, the $2n$-dimensional
HDV error tail $Z_k(s) = X_{k + 2}(s)$ satisfies $\dot{Z} = A_{\mathrm{HDV}} Z$ at $t$. -/
theorem hasDerivWithinAt_hdvTail_of_platoonMatrixA {n : ℕ} {α₁ α₂ α₃ : ℝ}
    {X : ℝ → Fin (2 * n + 2) → ℝ} {I : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X (platoonMatrixA n α₁ α₂ α₃ *ᵥ X t) I t)
    (hX1 : X t 1 = 0) :
    HasDerivWithinAt (fun s (k : Fin (2 * n)) ↦ X s ⟨k.val + 2, by omega⟩)
      (hdvSubsystemMatrixA n α₁ α₂ α₃ *ᵥ
        fun k : Fin (2 * n) ↦ X t ⟨k.val + 2, by omega⟩) I t := by
  rw [hasDerivWithinAt_pi] at hX ⊢
  intro k
  rw [← platoonMatrixA_mulVec_tail_hdv_of_one_eq_zero α₁ α₂ α₃ hX1 k]
  exact hX ⟨k.val + 2, by omega⟩

/-- Global `HasDerivAt` specialization: along any solution of $\dot{X} = A X$ with $X_1(t) = 0$,
the $2n$-dimensional HDV error tail $Z_k(s) = X_{k + 2}(s)$ satisfies
$\dot{Z} = A_{\mathrm{HDV}} Z$ at $t$. -/
theorem hasDerivAt_hdvTail_of_platoonMatrixA {n : ℕ} {α₁ α₂ α₃ : ℝ}
    {X : ℝ → Fin (2 * n + 2) → ℝ} {t : ℝ}
    (hX : HasDerivAt X (platoonMatrixA n α₁ α₂ α₃ *ᵥ X t) t)
    (hX1 : X t 1 = 0) :
    HasDerivAt (fun s (k : Fin (2 * n)) ↦ X s ⟨k.val + 2, by omega⟩)
      (hdvSubsystemMatrixA n α₁ α₂ α₃ *ᵥ
        fun k : Fin (2 * n) ↦ X t ⟨k.val + 2, by omega⟩) t := by
  rw [← hasDerivWithinAt_univ] at hX ⊢
  exact hasDerivWithinAt_hdvTail_of_platoonMatrixA hX hX1

end Papers.arxiv_2010_16105
