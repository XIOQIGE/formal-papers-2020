module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Nava-Tudela, "Predictive refinement
   methodology for compressed sensing imaging", arXiv:2002.09765 (v1),
   https://arxiv.org/abs/2002.09765. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2002_09765.WeakLp

/-!
# The Single-Pixel Camera Compressed Sensing Model, 2D DCT Basis, OMP, and Basis Pursuit

This module formalizes the single-pixel camera measurement model, 2D discrete cosine transform
synthesis basis, Orthogonal Matching Pursuit, and column-normalized Basis Pursuit objective from
Section 3 of Alfredo Nava-Tudela,
*"Predictive refinement methodology for compressed sensing imaging"*, `arXiv:2002.09765v1`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `pixelVecEquiv`, `pixelVecEquiv_def`, `coe_pixelVecEquiv_apply`, `stackCols`, `stackCols_def`,
  `stackCols_apply`, `stackCols_apply_pixelVecEquiv`, `unstackCols`, `unstackCols_def`,
  `unstackCols_apply`, `unstackCols_stackCols`, `stackCols_unstackCols`, `norm_stackCols_sq`:
  column-major pixel bijection and linear isometry stacking/unstacking between
  `Matrix (Fin k) (Fin l) ℝ` and `EuclideanSpace ℝ (Fin (k * l))`.
* `discretizedImage`, `discretizedImage_def`, `discretizedImage_apply`, `maskMeasurement`,
  `maskMeasurement_def`, `maskMeasurement_eq_double_sum`, `single_mask_apply_zero_or_one`,
  `maskMeasurement_single`, `eq_of_forall_maskMeasurement_single_eq`, `multiMaskMeasurement`,
  `multiMaskMeasurement_def`, `multiMaskMeasurement_stackCols_apply`: pixel integral
  discretization, single- and multi-mask measurements, and naive sensing exact recovery.
* `dct2`, `dct2_def`, `idct2`, `idct2_def`, `idct2_dct2`, `dct2_idct2`, `norm_stackCols_dct2`,
  `idct2SynthesisMatrix`, `idct2SynthesisMatrix_def`, `idct2SynthesisMatrix_apply`,
  `idct2SynthesisMatrix_toEuclideanLin_stackCols`, `idct2SynthesisMatrix_mem_orthogonalGroup`,
  `isUnit_idct2SynthesisMatrix`, `stackCols_dct2_unstackCols_idct2SynthesisMatrix`:
  2D DCT-II / inverse DCT-II via `Matrix.dctTwoMatrix` and orthogonal synthesis matrix `A`.
* `ompAtomCoeff`, `ompAtomCoeff_def`, `norm_ompAtomCoeff_smul_sub_sq`,
  `norm_ompAtomCoeff_smul_sub_le`, `ompColSpan`, `ompColSpan_def`, `mem_ompColSpan_iff`,
  `ompProvisionalSol`, `ompProvisionalSol_apply_of_notMem`, `l0Count_ompProvisionalSol_le`,
  `toEuclideanLin_ompProvisionalSol`, `norm_sub_ompProvisionalSol_le`,
  `inner_col_sub_ompProvisionalSol`, `OMPState`, `ompInit`, `ompInit_def`, `ompSweepError`,
  `ompSweepError_def`, `ompStep`, `ompRun`, `ompRun_def`, `rank_eq_of_surjective_toEuclideanLin`,
  `exists_ompRun_residual_le`, `ompSuboptMatrix`, `ompSuboptTarget`, `ompSuboptSparseSol`,
  `surjective_ompSuboptMatrix`, `ompSuboptMatrix_sparse_exact`, `ompSuboptMatrix_ompRun_l0Count`:
  Orthogonal Matching Pursuit, finite termination within `Matrix.rank Φ` steps, and explicit
  greedy suboptimality witness on `Fin 3 × Fin 4`.
* `columnNormDiag`, `columnNormDiag_def`, `columnNormDiag_apply_self`, `weightedL1Obj`,
  `weightedL1Obj_def`, `weightedL1Obj_nonneg`, `convexOn_weightedL1Obj`: column-norm diagonal
  weight matrix `W` and convexity of the weighted `ℓ¹` Basis Pursuit objective.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2002_09765

/-! ### Column-major vectorization and Frobenius norm preservation -/

/-- Column-major bijection `Fin k × Fin l ≃ Fin (k * l)` mapping pixel `(i, j)` (row `i`,
column `j`) to linear index `j * k + i`, stacking columns from left to right. -/
def pixelVecEquiv (k l : ℕ) : Fin k × Fin l ≃ Fin (k * l) where
  toFun p :=
    ⟨p.2.1 * k + p.1.1,
      calc p.2.1 * k + p.1.1
          < p.2.1 * k + k := Nat.add_lt_add_left p.1.2 _
        _ = (p.2.1 + 1) * k := (Nat.succ_mul p.2.1 k).symm
        _ ≤ l * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt p.2.2)
        _ = k * l := Nat.mul_comm l k⟩
  invFun idx :=
    have hk : 0 < k := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt idx.2)
    (⟨idx.1 % k, Nat.mod_lt idx.1 hk⟩,
      ⟨idx.1 / k, (Nat.div_lt_iff_lt_mul hk).2 (Nat.mul_comm k l ▸ idx.2)⟩)
  left_inv := fun ⟨i, j⟩ ↦ by
    have hk : 0 < k := Nat.zero_lt_of_lt i.2
    ext <;> dsimp
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt i.2, zero_add]
  right_inv idx := by ext; dsimp; rw [Nat.mul_comm (idx.1 / k) k, Nat.div_add_mod]

/-- Definitional unfolding of `pixelVecEquiv` on coordinate pairs. -/
theorem pixelVecEquiv_def (k l : ℕ) (p : Fin k × Fin l) :
    (pixelVecEquiv k l p : ℕ) = p.2.1 * k + p.1.1 := rfl

/-- Natural-number value of `pixelVecEquiv k l (i, j)`. -/
@[simp] theorem coe_pixelVecEquiv_apply (k l : ℕ) (i : Fin k) (j : Fin l) :
    (pixelVecEquiv k l (i, j) : ℕ) = j.1 * k + i.1 := rfl

/-- Linear map stacking the columns of `V : Matrix (Fin k) (Fin l) ℝ` from left to right into a
vector in `EuclideanSpace ℝ (Fin (k * l))`. -/
def stackCols (k l : ℕ) : Matrix (Fin k) (Fin l) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (k * l)) where
  toFun V :=
    WithLp.toLp 2 fun idx ↦ V ((pixelVecEquiv k l).symm idx).1 ((pixelVecEquiv k l).symm idx).2
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Definitional unfolding of `stackCols` on a matrix `V`. -/
theorem stackCols_def (k l : ℕ) (V : Matrix (Fin k) (Fin l) ℝ) :
    stackCols k l V = WithLp.toLp 2
      (fun idx ↦ V ((pixelVecEquiv k l).symm idx).1 ((pixelVecEquiv k l).symm idx).2) := rfl

/-- Coordinate evaluation of `stackCols k l V` at `idx : Fin (k * l)`. -/
theorem stackCols_apply (k l : ℕ) (V : Matrix (Fin k) (Fin l) ℝ) (idx : Fin (k * l)) :
    stackCols k l V idx =
      V ((pixelVecEquiv k l).symm idx).1 ((pixelVecEquiv k l).symm idx).2 := rfl

/-- Coordinate of `stackCols k l V` at `pixelVecEquiv k l (i, j)` equals `V i j`. -/
@[simp] theorem stackCols_apply_pixelVecEquiv {k l : ℕ} (V : Matrix (Fin k) (Fin l) ℝ)
    (i : Fin k) (j : Fin l) :
    stackCols k l V (pixelVecEquiv k l (i, j)) = V i j := by simp [stackCols_apply]

/-- Linear map reshaping a vector in `EuclideanSpace ℝ (Fin (k * l))` into a `k × l` matrix in
column-major order. -/
def unstackCols (k l : ℕ) : EuclideanSpace ℝ (Fin (k * l)) →ₗ[ℝ] Matrix (Fin k) (Fin l) ℝ where
  toFun v := Matrix.of fun i j ↦ v (pixelVecEquiv k l (i, j))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Definitional unfolding of `unstackCols` on a vector `v`. -/
theorem unstackCols_def (k l : ℕ) (v : EuclideanSpace ℝ (Fin (k * l))) :
    unstackCols k l v = Matrix.of fun i j ↦ v (pixelVecEquiv k l (i, j)) := rfl

/-- Entry evaluation of `unstackCols k l v` at `(i, j)`. -/
@[simp] theorem unstackCols_apply (k l : ℕ) (v : EuclideanSpace ℝ (Fin (k * l)))
    (i : Fin k) (j : Fin l) :
    unstackCols k l v i j = v (pixelVecEquiv k l (i, j)) := rfl

/-- Left-inverse identity `unstackCols k l (stackCols k l V) = V`. -/
@[simp] theorem unstackCols_stackCols (k l : ℕ) (V : Matrix (Fin k) (Fin l) ℝ) :
    unstackCols k l (stackCols k l V) = V := by ext; simp

/-- Right-inverse identity `stackCols k l (unstackCols k l v) = v`. -/
@[simp] theorem stackCols_unstackCols (k l : ℕ) (v : EuclideanSpace ℝ (Fin (k * l))) :
    stackCols k l (unstackCols k l v) = v := by ext; simp [stackCols_apply]

private lemma inner_stackCols {k l : ℕ} (V W : Matrix (Fin k) (Fin l) ℝ) :
    ⟪stackCols k l V, stackCols k l W⟫_ℝ = ∑ i : Fin k, ∑ j : Fin l, V i j * W i j := by
  rw [PiLp.inner_apply, ← (pixelVecEquiv k l).sum_comp, Fintype.sum_prod_type]
  simp [mul_comm]

/-- Squared Euclidean norm of `stackCols k l V` equals the sum of squared entries of `V`. -/
theorem norm_stackCols_sq {k l : ℕ} (V : Matrix (Fin k) (Fin l) ℝ) :
    ‖stackCols k l V‖ ^ 2 = ∑ i : Fin k, ∑ j : Fin l, (V i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_stackCols]; simp_rw [sq]

/-! ### Single-pixel camera discretization, naive sensing, and multi-mask measurements -/

/-- Discretized `m × n` pixel intensity matrix with `(i, j)` entry `∫ q in Q i j, f q` for an
image intensity density `f : (Fin 2 → ℝ) → ℝ` and pixel regions `Q i j`. -/
def discretizedImage {m n : ℕ} (f : (Fin 2 → ℝ) → ℝ)
    (Q : Fin m → Fin n → Set (Fin 2 → ℝ)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ q in Q i j, f q

/-- Definitional unfolding of `discretizedImage`. -/
theorem discretizedImage_def {m n : ℕ} (f : (Fin 2 → ℝ) → ℝ)
    (Q : Fin m → Fin n → Set (Fin 2 → ℝ)) :
    discretizedImage f Q = Matrix.of fun i j ↦ ∫ q in Q i j, f q := rfl

/-- Entry evaluation of `discretizedImage f Q` at pixel `(i, j)`. -/
@[simp] theorem discretizedImage_apply {m n : ℕ} (f : (Fin 2 → ℝ) → ℝ)
    (Q : Fin m → Fin n → Set (Fin 2 → ℝ)) (i : Fin m) (j : Fin n) :
    discretizedImage f Q i j = ∫ q in Q i j, f q := rfl

/-- Total light intensity `y_p = ⟪v, p⟫` recorded by the single-pixel sensor for image `V` under
LCD mask vector `p`. -/
def maskMeasurement {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin (m * n))) : ℝ :=
  ⟪stackCols m n V, p⟫_ℝ

/-- Definitional unfolding of `maskMeasurement`. -/
theorem maskMeasurement_def {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin (m * n))) :
    maskMeasurement V p = ⟪stackCols m n V, p⟫_ℝ := rfl

/-- Double-sum expansion `y_p = ∑ i, ∑ j, V i j * p (vec(i, j))` of a single-mask measurement. -/
theorem maskMeasurement_eq_double_sum {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin (m * n))) :
    maskMeasurement V p = ∑ i : Fin m, ∑ j : Fin n, V i j * p (pixelVecEquiv m n (i, j)) := by
  rw [maskMeasurement_def, PiLp.inner_apply, ← (pixelVecEquiv m n).sum_comp, Fintype.sum_prod_type]
  simp [mul_comm]

/-- Every coordinate of the single-pixel indicator mask `EuclideanSpace.single idx 1` lies in
`{0, 1}`. -/
theorem single_mask_apply_zero_or_one {M : ℕ} (idx k : Fin M) :
    EuclideanSpace.single idx (1 : ℝ) k = 0 ∨ EuclideanSpace.single idx (1 : ℝ) k = 1 := by
  by_cases h : k = idx <;> simp [PiLp.single_apply, h]

/-- Naive sensing recovery of a single pixel: setting mask entry `vec(i, j)` to `1` and all other
entries to `0` yields `y_p = V i j`. -/
@[simp] theorem maskMeasurement_single {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    maskMeasurement V (EuclideanSpace.single (pixelVecEquiv m n (i, j)) (1 : ℝ)) = V i j := by
  rw [maskMeasurement_def, EuclideanSpace.inner_single_right]; simp

/-- The `m * n` single-pixel binary indicator masks uniquely determine any `m × n` image `V`. -/
theorem eq_of_forall_maskMeasurement_single_eq {m n : ℕ} {V W : Matrix (Fin m) (Fin n) ℝ}
    (h : ∀ (i : Fin m) (j : Fin n),
      maskMeasurement V (EuclideanSpace.single (pixelVecEquiv m n (i, j)) (1 : ℝ)) =
        maskMeasurement W (EuclideanSpace.single (pixelVecEquiv m n (i, j)) (1 : ℝ))) :
    V = W := by ext i j; simpa using h i j

/-- Condensed `K`-sample measurement vector `y = Pᵀ v` obtained from `K` column masks in
`P : Matrix (Fin M) (Fin K) ℝ`. -/
def multiMaskMeasurement {M K : ℕ} (P : Matrix (Fin M) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin K) :=
  Pᵀ.toEuclideanLin v

/-- Definitional unfolding of `multiMaskMeasurement`. -/
theorem multiMaskMeasurement_def {M K : ℕ} (P : Matrix (Fin M) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin M)) :
    multiMaskMeasurement P v = Pᵀ.toEuclideanLin v := rfl

/-- For a stacked image `v = stackCols m n V`, the `r`-th entry of `multiMaskMeasurement P v`
equals `maskMeasurement V` evaluated at the `r`-th column mask of `P`. -/
@[simp] theorem multiMaskMeasurement_stackCols_apply {m n K : ℕ}
    (P : Matrix (Fin (m * n)) (Fin K) ℝ) (V : Matrix (Fin m) (Fin n) ℝ) (r : Fin K) :
    multiMaskMeasurement P (stackCols m n V) r =
      maskMeasurement V (P.toEuclideanLin (EuclideanSpace.single r (1 : ℝ))) := by
  simp [multiMaskMeasurement_def, maskMeasurement_def, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, PiLp.inner_apply]

/-! ### Two-dimensional DCT-II, inverse DCT-II, and orthogonal synthesis matrix -/

/-- Two-dimensional orthonormal DCT-II `dct2(V) = C_kᵀ * V * C_l` on `Matrix (Fin k) (Fin l) ℝ`,
where `C_N = Matrix.dctTwoMatrix N`. -/
def dct2 {k l : ℕ} (V : Matrix (Fin k) (Fin l) ℝ) : Matrix (Fin k) (Fin l) ℝ :=
  (Matrix.dctTwoMatrix k)ᵀ * V * Matrix.dctTwoMatrix l

/-- Definitional unfolding of `dct2`. -/
theorem dct2_def {k l : ℕ} (V : Matrix (Fin k) (Fin l) ℝ) :
    dct2 V = (Matrix.dctTwoMatrix k)ᵀ * V * Matrix.dctTwoMatrix l := rfl

/-- Two-dimensional inverse DCT-II `idct2(X) = C_k * X * C_lᵀ` on `Matrix (Fin k) (Fin l) ℝ`. -/
def idct2 {k l : ℕ} (X : Matrix (Fin k) (Fin l) ℝ) : Matrix (Fin k) (Fin l) ℝ :=
  Matrix.dctTwoMatrix k * X * (Matrix.dctTwoMatrix l)ᵀ

/-- Definitional unfolding of `idct2`. -/
theorem idct2_def {k l : ℕ} (X : Matrix (Fin k) (Fin l) ℝ) :
    idct2 X = Matrix.dctTwoMatrix k * X * (Matrix.dctTwoMatrix l)ᵀ := rfl

/-- `idct2` is a left inverse to `dct2`. -/
@[simp] theorem idct2_dct2 {k l : ℕ} (V : Matrix (Fin k) (Fin l) ℝ) :
    idct2 (dct2 V) = V := by
  calc idct2 (dct2 V)
      = (Matrix.dctTwoMatrix k * (Matrix.dctTwoMatrix k)ᵀ) * V *
          (Matrix.dctTwoMatrix l * (Matrix.dctTwoMatrix l)ᵀ) := by
        simp only [idct2_def, dct2_def, Matrix.mul_assoc]
    _ = V := by simp [Matrix.dctTwoMatrix_mul_transpose]

/-- `dct2` is a left inverse to `idct2`. -/
@[simp] theorem dct2_idct2 {k l : ℕ} (X : Matrix (Fin k) (Fin l) ℝ) :
    dct2 (idct2 X) = X := by
  calc dct2 (idct2 X)
      = ((Matrix.dctTwoMatrix k)ᵀ * Matrix.dctTwoMatrix k) * X *
          ((Matrix.dctTwoMatrix l)ᵀ * Matrix.dctTwoMatrix l) := by
        simp only [dct2_def, idct2_def, Matrix.mul_assoc]
    _ = X := by simp [Matrix.dctTwoMatrix_transpose_mul_self]

private lemma inner_stackCols_dct2 {k l : ℕ} (V W : Matrix (Fin k) (Fin l) ℝ) :
    ⟪stackCols k l (dct2 V), stackCols k l (dct2 W)⟫_ℝ = ⟪stackCols k l V, stackCols k l W⟫_ℝ := by
  have htr : ∀ A B : Matrix (Fin k) (Fin l) ℝ,
      ⟪stackCols k l A, stackCols k l B⟫_ℝ = Matrix.trace (Aᵀ * B) := fun A B ↦ by
    rw [inner_stackCols, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]; exact Finset.sum_comm
  rw [htr, htr]
  have hmul : (dct2 V)ᵀ * dct2 W =
      (Matrix.dctTwoMatrix l)ᵀ * (Vᵀ * W * Matrix.dctTwoMatrix l) := by
    calc (dct2 V)ᵀ * dct2 W
        = (Matrix.dctTwoMatrix l)ᵀ *
            (Vᵀ * (Matrix.dctTwoMatrix k * (Matrix.dctTwoMatrix k)ᵀ) * W *
              Matrix.dctTwoMatrix l) := by
          simp only [dct2_def, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Matrix.dctTwoMatrix l)ᵀ * (Vᵀ * W * Matrix.dctTwoMatrix l) := by
          rw [Matrix.dctTwoMatrix_mul_transpose, Matrix.mul_one]
  rw [hmul, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.dctTwoMatrix_mul_transpose,
    Matrix.mul_one]

/-- Two-dimensional DCT-II preserves the Euclidean norm of column-stacked matrices. -/
theorem norm_stackCols_dct2 {k l : ℕ} (V : Matrix (Fin k) (Fin l) ℝ) :
    ‖stackCols k l (dct2 V)‖ = ‖stackCols k l V‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_stackCols_dct2]

/-- The `l² × l²` synthesis matrix `A` whose column at `pixelVecEquiv l l (row, col)` is the
stacked 2D inverse DCT `stackCols l l (idct2 (Matrix.single row col 1))`. -/
def idct2SynthesisMatrix (l : ℕ) : Matrix (Fin (l * l)) (Fin (l * l)) ℝ :=
  Matrix.of fun r c ↦
    let rc := (pixelVecEquiv l l).symm c
    stackCols l l (idct2 (Matrix.single rc.1 rc.2 (1 : ℝ))) r

/-- Definitional unfolding of `idct2SynthesisMatrix`. -/
theorem idct2SynthesisMatrix_def (l : ℕ) :
    idct2SynthesisMatrix l = Matrix.of fun r c ↦
      let rc := (pixelVecEquiv l l).symm c
      stackCols l l (idct2 (Matrix.single rc.1 rc.2 (1 : ℝ))) r := rfl

/-- Entry formula for `idct2SynthesisMatrix l`. -/
@[simp] theorem idct2SynthesisMatrix_apply (l : ℕ) (r c : Fin (l * l)) :
    idct2SynthesisMatrix l r c =
      stackCols l l (idct2 (Matrix.single ((pixelVecEquiv l l).symm c).1
        ((pixelVecEquiv l l).symm c).2 (1 : ℝ))) r := rfl

private lemma euclid_sum_apply {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    (∑ i ∈ s, f i) r = ∑ i ∈ s, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma idct2_sum {ι : Type*} {k l : ℕ} (s : Finset ι) (f : ι → Matrix (Fin k) (Fin l) ℝ) :
    idct2 (∑ i ∈ s, f i) = ∑ i ∈ s, idct2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [idct2_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, idct2_def, Matrix.mul_add, Matrix.add_mul, ← idct2_def, ← idct2_def,
      ih, Finset.sum_insert ha]

/-- Multiplying `idct2SynthesisMatrix l` by `stackCols l l X` computes `stackCols l l (idct2 X)`. -/
theorem idct2SynthesisMatrix_toEuclideanLin_stackCols (l : ℕ) (X : Matrix (Fin l) (Fin l) ℝ) :
    (idct2SynthesisMatrix l).toEuclideanLin (stackCols l l X) = stackCols l l (idct2 X) := by
  have hX : X = ∑ i : Fin l, ∑ j : Fin l, X i j • Matrix.single i j (1 : ℝ) := by
    ext i' j'; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  ext r
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    ← (pixelVecEquiv l l).sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [hX, idct2_sum, map_sum, euclid_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [idct2_sum, map_sum, euclid_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul : idct2 (X i j • Matrix.single i j (1 : ℝ)) =
      X i j • idct2 (Matrix.single i j (1 : ℝ)) := by
    simp only [idct2_def, Matrix.mul_smul, Matrix.smul_mul]
  simp only [idct2SynthesisMatrix_apply, Equiv.symm_apply_apply, stackCols_apply_pixelVecEquiv,
    hsmul, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- The 2D inverse DCT synthesis matrix `idct2SynthesisMatrix l` is orthogonal. -/
theorem idct2SynthesisMatrix_mem_orthogonalGroup (l : ℕ) :
    idct2SynthesisMatrix l ∈ Matrix.orthogonalGroup (Fin (l * l)) ℝ := by
  have hAtA : (idct2SynthesisMatrix l)ᵀ * idct2SynthesisMatrix l = 1 := by
    ext c₁ c₂
    let e₁ := EuclideanSpace.single c₁ (1 : ℝ)
    let e₂ := EuclideanSpace.single c₂ (1 : ℝ)
    have hlin : ∀ z : EuclideanSpace ℝ (Fin (l * l)),
        (idct2SynthesisMatrix l).toEuclideanLin z = stackCols l l (idct2 (unstackCols l l z)) :=
      fun z ↦ by rw [← idct2SynthesisMatrix_toEuclideanLin_stackCols, stackCols_unstackCols]
    have hiso : ⟪(idct2SynthesisMatrix l).toEuclideanLin e₁,
        (idct2SynthesisMatrix l).toEuclideanLin e₂⟫_ℝ = ⟪e₁, e₂⟫_ℝ := by
      rw [hlin e₁, hlin e₂, ← inner_stackCols_dct2, dct2_idct2, dct2_idct2,
        stackCols_unstackCols, stackCols_unstackCols]
    have hlhs : ∀ A : Matrix (Fin (l * l)) (Fin (l * l)) ℝ,
        ⟪A.toEuclideanLin e₁, A.toEuclideanLin e₂⟫_ℝ = (Aᵀ * A) c₁ c₂ := fun A ↦ by
      simp [e₁, e₂, Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mul_apply, mul_comm]
    have hrhs : ⟪e₁, e₂⟫_ℝ = (1 : Matrix (Fin (l * l)) (Fin (l * l)) ℝ) c₁ c₂ := by
      simp [e₁, e₂, EuclideanSpace.inner_single_left, PiLp.single_apply, Matrix.one_apply]
    exact (hlhs (idct2SynthesisMatrix l)).symm.trans (hiso.trans hrhs)
  exact (Matrix.mem_orthogonalGroup_iff (Fin (l * l)) ℝ).2 (mul_eq_one_comm.1 hAtA)

/-- The synthesis matrix `idct2SynthesisMatrix l` is invertible. -/
theorem isUnit_idct2SynthesisMatrix (l : ℕ) : IsUnit (idct2SynthesisMatrix l) := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin (l * l)) ℝ).1
    (idct2SynthesisMatrix_mem_orthogonalGroup l)
  exact isUnit_iff_exists.2 ⟨(idct2SynthesisMatrix l)ᵀ, h, mul_eq_one_comm.1 h⟩

/-- Stacking the 2D DCT of the unstacked synthesis image `A x` recovers the coefficient vector
`x`. -/
@[simp] theorem stackCols_dct2_unstackCols_idct2SynthesisMatrix (l : ℕ)
    (x : EuclideanSpace ℝ (Fin (l * l))) :
    stackCols l l (dct2 (unstackCols l l ((idct2SynthesisMatrix l).toEuclideanLin x))) = x := by
  conv_lhs =>
    rw [← stackCols_unstackCols l l x, idct2SynthesisMatrix_toEuclideanLin_stackCols,
      unstackCols_stackCols, dct2_idct2, stackCols_unstackCols]

/-! ### Orthogonal Matching Pursuit: atom sweep, subspace projection, and termination -/

/-- Optimal scalar coefficient `z* = ⟪φ, r⟫ / ‖φ‖²` in the single-atom OMP sweep minimizing
`‖z • φ - r‖` over `z ∈ ℝ`. -/
def ompAtomCoeff {K : ℕ} (φ r : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ⟪φ, r⟫_ℝ / ‖φ‖ ^ 2

/-- Definitional unfolding of `ompAtomCoeff`. -/
theorem ompAtomCoeff_def {K : ℕ} (φ r : EuclideanSpace ℝ (Fin K)) :
    ompAtomCoeff φ r = ⟪φ, r⟫_ℝ / ‖φ‖ ^ 2 := rfl

private lemma norm_smul_sub_sq_eq_ompAtomCoeff {K : ℕ} {φ : EuclideanSpace ℝ (Fin K)}
    (hφ : φ ≠ 0) (r : EuclideanSpace ℝ (Fin K)) (z : ℝ) :
    ‖z • φ - r‖ ^ 2 =
      (z - ompAtomCoeff φ r) ^ 2 * ‖φ‖ ^ 2 + (‖r‖ ^ 2 - ⟪φ, r⟫_ℝ ^ 2 / ‖φ‖ ^ 2) := by
  have hnorm : ‖φ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hφ)
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    ompAtomCoeff_def]
  field_simp
  ring

/-- Squared residual norm `‖z* • φ - r‖² = ‖r‖² - ⟪φ, r⟫² / ‖φ‖²` at `z* = ompAtomCoeff φ r`
for a nonzero atom `φ ≠ 0`. -/
theorem norm_ompAtomCoeff_smul_sub_sq {K : ℕ} {φ : EuclideanSpace ℝ (Fin K)} (hφ : φ ≠ 0)
    (r : EuclideanSpace ℝ (Fin K)) :
    ‖ompAtomCoeff φ r • φ - r‖ ^ 2 = ‖r‖ ^ 2 - ⟪φ, r⟫_ℝ ^ 2 / ‖φ‖ ^ 2 := by
  rw [norm_smul_sub_sq_eq_ompAtomCoeff hφ]; ring

/-- Single-atom optimality: `ompAtomCoeff φ r` minimizes `z ↦ ‖z • φ - r‖` over all `z : ℝ`. -/
theorem norm_ompAtomCoeff_smul_sub_le {K : ℕ} (φ r : EuclideanSpace ℝ (Fin K)) (z : ℝ) :
    ‖ompAtomCoeff φ r • φ - r‖ ≤ ‖z • φ - r‖ := by
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_ompAtomCoeff_smul_sub_sq hφ, norm_smul_sub_sq_eq_ompAtomCoeff hφ]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Subspace of `EuclideanSpace ℝ (Fin K)` spanned by the columns of `Φ` indexed by `S`. -/
def ompColSpan {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ) (S : Finset (Fin N)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin K)) :=
  Submodule.span ℝ
    ((fun j : Fin N ↦ Φ.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))) '' (S : Set (Fin N)))

/-- Definitional unfolding of `ompColSpan`. -/
theorem ompColSpan_def {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ) (S : Finset (Fin N)) :
    ompColSpan Φ S = Submodule.span ℝ
      ((fun j : Fin N ↦ Φ.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))) ''
        (S : Set (Fin N))) := rfl

private lemma euclidean_eq_sum_single {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    x = ∑ j : Fin N, x j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [euclid_sum_apply, PiLp.single_apply]

/-- A vector `w` lies in `ompColSpan Φ S` if and only if `w = Φ.toEuclideanLin x` for some `x`
vanishing outside `S`. -/
theorem mem_ompColSpan_iff {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ) (S : Finset (Fin N))
    (w : EuclideanSpace ℝ (Fin K)) :
    w ∈ ompColSpan Φ S ↔
      ∃ x : EuclideanSpace ℝ (Fin N), (∀ j ∉ S, x j = 0) ∧ Φ.toEuclideanLin x = w := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j₀, hj₀, rfl⟩
      refine ⟨EuclideanSpace.single j₀ (1 : ℝ), fun j hj ↦ ?_, rfl⟩
      have hne : j ≠ j₀ := fun h ↦ hj (h ▸ hj₀)
      simp [hne]
    · exact ⟨0, fun _ _ ↦ rfl, map_zero _⟩
    · rintro _ _ _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
      exact ⟨x₁ + x₂, fun j hj ↦ by simp [hx₁ j hj, hx₂ j hj], map_add _ x₁ x₂⟩
    · rintro c _ _ ⟨x, hx, rfl⟩
      exact ⟨c • x, fun j hj ↦ by simp [hx j hj], map_smul _ c x⟩
  · rintro ⟨x, hx, rfl⟩
    have hxS : x = ∑ j ∈ S, x j • EuclideanSpace.single j (1 : ℝ) := by
      conv_lhs => rw [euclidean_eq_sum_single x]
      exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
        rw [hx j hj, zero_smul]).symm
    rw [hxS, map_sum]
    exact Submodule.sum_mem _ fun j hj ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- Provisional OMP solution supported in `S` whose image under `Φ` equals the orthogonal
projection `(ompColSpan Φ S).starProjection y`. -/
def ompProvisionalSol {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin K)) (S : Finset (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ((mem_ompColSpan_iff Φ S ((ompColSpan Φ S).starProjection y)).1
    (Submodule.starProjection_apply_mem (ompColSpan Φ S) y)).choose

/-- Coordinates of `ompProvisionalSol Φ y S` vanish outside `S`. -/
theorem ompProvisionalSol_apply_of_notMem {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin K)) (S : Finset (Fin N)) {j : Fin N} (hj : j ∉ S) :
    ompProvisionalSol Φ y S j = 0 :=
  ((mem_ompColSpan_iff Φ S ((ompColSpan Φ S).starProjection y)).1
    (Submodule.starProjection_apply_mem (ompColSpan Φ S) y)).choose_spec.1 j hj

/-- Support cardinality bound `l0Count (ompProvisionalSol Φ y S) ≤ S.card`. -/
theorem l0Count_ompProvisionalSol_le {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin K)) (S : Finset (Fin N)) :
    l0Count (ompProvisionalSol Φ y S) ≤ S.card := by
  rw [l0Count_def]; refine Finset.card_le_card fun j hj ↦ ?_
  by_contra hnot; exact (Finset.mem_filter.1 hj).2 (ompProvisionalSol_apply_of_notMem Φ y S hnot)

/-- Image of `ompProvisionalSol Φ y S` under `Φ` is the orthogonal projection of `y` onto
`ompColSpan Φ S`. -/
@[simp] theorem toEuclideanLin_ompProvisionalSol {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin K)) (S : Finset (Fin N)) :
    Φ.toEuclideanLin (ompProvisionalSol Φ y S) = (ompColSpan Φ S).starProjection y :=
  ((mem_ompColSpan_iff Φ S ((ompColSpan Φ S).starProjection y)).1
    (Submodule.starProjection_apply_mem (ompColSpan Φ S) y)).choose_spec.2

/-- Least-squares optimality of `ompProvisionalSol Φ y S` among all vectors supported in `S`. -/
theorem norm_sub_ompProvisionalSol_le {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin K)) (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    (hx : ∀ j ∉ S, x j = 0) :
    ‖y - Φ.toEuclideanLin (ompProvisionalSol Φ y S)‖ ≤ ‖y - Φ.toEuclideanLin x‖ := by
  rw [toEuclideanLin_ompProvisionalSol]
  set u := (ompColSpan Φ S).starProjection y
  have hmem : u - Φ.toEuclideanLin x ∈ ompColSpan Φ S :=
    (ompColSpan Φ S).sub_mem (Submodule.starProjection_apply_mem _ y)
      ((mem_ompColSpan_iff Φ S _).2 ⟨x, hx, rfl⟩)
  have horth : ⟪y - u, u - Φ.toEuclideanLin x⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero y _ hmem
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hdecomp : y - Φ.toEuclideanLin x = (y - u) + (u - Φ.toEuclideanLin x) := by abel
  rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Orthogonality of the OMP residual `y - Φ.toEuclideanLin (ompProvisionalSol Φ y S)` to every
selected column `j ∈ S`. -/
theorem inner_col_sub_ompProvisionalSol {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin K)) (S : Finset (Fin N)) {j : Fin N} (hj : j ∈ S) :
    ⟪Φ.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)),
      y - Φ.toEuclideanLin (ompProvisionalSol Φ y S)⟫_ℝ = 0 := by
  rw [toEuclideanLin_ompProvisionalSol, real_inner_comm]
  exact Submodule.starProjection_inner_eq_zero y _ (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- Iteration state `(x, r, S)` of Orthogonal Matching Pursuit with provisional solution `x`,
residual `r`, and active support set `S`. -/
@[ext] structure OMPState (K N : ℕ) where
  /-- Provisional sparse coefficient vector `x^k`. -/
  x : EuclideanSpace ℝ (Fin N)
  /-- Residual vector `r^k = y - Φ x^k`. -/
  r : EuclideanSpace ℝ (Fin K)
  /-- Active column index set `S^k`. -/
  S : Finset (Fin N)

/-- Initial OMP state `x^0 = 0`, `r^0 = y`, `S^0 = ∅`. -/
def ompInit {K N : ℕ} (y : EuclideanSpace ℝ (Fin K)) : OMPState K N := ⟨0, y, ∅⟩

/-- Definitional unfolding of `ompInit`. -/
theorem ompInit_def {K N : ℕ} (y : EuclideanSpace ℝ (Fin K)) :
    ompInit (N := N) y = ⟨0, y, ∅⟩ := rfl

/-- Sweep error `ε(j) = ‖ompAtomCoeff φ_j r • φ_j - r‖` for column `j` of `Φ` against residual
`r`. -/
def ompSweepError {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin K)) (j : Fin N) : ℝ :=
  let φ := Φ.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))
  ‖ompAtomCoeff φ r • φ - r‖

/-- Definitional unfolding of `ompSweepError`. -/
theorem ompSweepError_def {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin K)) (j : Fin N) :
    ompSweepError Φ r j =
      let φ := Φ.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))
      ‖ompAtomCoeff φ r • φ - r‖ := rfl

/-- One iteration of Orthogonal Matching Pursuit: halts if `‖st.r‖ ≤ ε`, and otherwise adjoins a
column `j₀ ∉ st.S` minimizing `ompSweepError Φ st.r` and updates `x` and `r` via orthogonal
projection onto `ompColSpan Φ (insert j₀ st.S)`. -/
def ompStep {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin K))
    (ε : ℝ) (st : OMPState K N) : OMPState K N :=
  if ‖st.r‖ ≤ ε then st
  else if h : (Finset.univ \ st.S).Nonempty then
    let j₀ := (Finset.exists_min_image (Finset.univ \ st.S) (ompSweepError Φ st.r) h).choose
    let S' := insert j₀ st.S
    let x' := ompProvisionalSol Φ y S'
    ⟨x', y - Φ.toEuclideanLin x', S'⟩
  else st

/-- State after `k` iterations of Orthogonal Matching Pursuit starting from `ompInit y`. -/
def ompRun {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin K))
    (ε : ℝ) (k : ℕ) : OMPState K N :=
  (ompStep Φ y ε)^[k] (ompInit y)

/-- Definitional unfolding of `ompRun`. -/
theorem ompRun_def {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin K))
    (ε : ℝ) (k : ℕ) :
    ompRun Φ y ε k = (ompStep Φ y ε)^[k] (ompInit y) := rfl

private lemma ompRun_invariant {K N : ℕ} (Φ : Matrix (Fin K) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin K)) (ε : ℝ) (k : ℕ) :
    (ompRun Φ y ε k).x = ompProvisionalSol Φ y (ompRun Φ y ε k).S ∧
      (ompRun Φ y ε k).r = y - Φ.toEuclideanLin (ompRun Φ y ε k).x ∧
      (ompRun Φ y ε k).S.card ≤ k := by
  induction k with
  | zero =>
    refine ⟨?_, by simp [ompRun, ompInit], by simp [ompRun, ompInit]⟩
    ext j; simp [ompRun, ompInit, ompProvisionalSol_apply_of_notMem]
  | succ k ih =>
    rcases ih with ⟨hx, hr, hcard⟩
    rw [ompRun, Function.iterate_succ_apply', ← ompRun_def]
    unfold ompStep; split_ifs with hle hne
    · exact ⟨hx, hr, hcard.trans (Nat.le_succ k)⟩
    · exact ⟨rfl, rfl, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard)⟩
    · exact ⟨hx, hr, hcard.trans (Nat.le_succ k)⟩

private lemma ompRun_finrank_succ_gt {K N : ℕ} {Φ : Matrix (Fin K) (Fin N) ℝ}
    (hΦ : Function.Surjective Φ.toEuclideanLin) (y : EuclideanSpace ℝ (Fin K)) {ε : ℝ}
    (hε : 0 ≤ ε) {k : ℕ} (hact : ¬ ‖(ompRun Φ y ε k).r‖ ≤ ε) :
    Module.finrank ℝ (ompColSpan Φ (ompRun Φ y ε k).S) <
      Module.finrank ℝ (ompColSpan Φ (ompRun Φ y ε (k + 1)).S) := by
  set st := ompRun Φ y ε k
  rcases ompRun_invariant Φ y ε k with ⟨hx, hr, _⟩
  have hr_ne : st.r ≠ 0 := norm_ne_zero_iff.1 (lt_of_le_of_lt hε (not_le.1 hact)).ne'
  have hex_col : ∃ j₁ : Fin N,
      ⟪Φ.toEuclideanLin (EuclideanSpace.single j₁ (1 : ℝ)), st.r⟫_ℝ ≠ 0 := by
    by_contra! hall
    rcases hΦ st.r with ⟨z, hz⟩
    have hinner : ⟪Φ.toEuclideanLin z, st.r⟫_ℝ = 0 := by
      rw [euclidean_eq_sum_single z, map_sum, sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, real_inner_smul_left, hall j, mul_zero]
    rw [hz] at hinner; exact hr_ne (inner_self_eq_zero.1 hinner)
  rcases hex_col with ⟨j₁, hj₁_ne⟩
  have hj₁_sdiff : j₁ ∈ Finset.univ \ st.S := Finset.mem_sdiff.2 ⟨Finset.mem_univ j₁,
    fun hj₁S ↦ hj₁_ne (by
      have h0 := inner_col_sub_ompProvisionalSol Φ y st.S hj₁S; rwa [← hx, ← hr] at h0)⟩
  have hne : (Finset.univ \ st.S).Nonempty := ⟨j₁, hj₁_sdiff⟩
  have hS_next : (ompRun Φ y ε (k + 1)).S =
      insert (Finset.exists_min_image (Finset.univ \ st.S) (ompSweepError Φ st.r) hne).choose
        st.S := by
    have hstep : ompRun Φ y ε (k + 1) = ompStep Φ y ε st := Function.iterate_succ_apply' _ k _
    rw [hstep]; unfold ompStep; rw [ite_eq_right hact, dite_eq_left hne]
  set j₀ := (Finset.exists_min_image (Finset.univ \ st.S) (ompSweepError Φ st.r) hne).choose
  have hj₀_spec :=
    (Finset.exists_min_image (Finset.univ \ st.S) (ompSweepError Φ st.r) hne).choose_spec
  have hφ₁_ne : Φ.toEuclideanLin (EuclideanSpace.single j₁ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    simp [h0] at hj₁_ne
  have herr₁_lt : ompSweepError Φ st.r j₁ < ‖st.r‖ := by
    have hsq : ompSweepError Φ st.r j₁ ^ 2 < ‖st.r‖ ^ 2 := by
      rw [ompSweepError_def, norm_ompAtomCoeff_smul_sub_sq hφ₁_ne]
      have hpos := div_pos (sq_pos_of_ne_zero hj₁_ne)
        (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hφ₁_ne))
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have herr₀_lt : ompSweepError Φ st.r j₀ < ‖st.r‖ := (hj₀_spec.2 j₁ hj₁_sdiff).trans_lt herr₁_lt
  have hj₀_notSpan : Φ.toEuclideanLin (EuclideanSpace.single j₀ (1 : ℝ)) ∉ ompColSpan Φ st.S := by
    intro hmem
    have horth : ⟪Φ.toEuclideanLin (EuclideanSpace.single j₀ (1 : ℝ)), st.r⟫_ℝ = 0 := by
      rw [hr, hx, toEuclideanLin_ompProvisionalSol, real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero y _ hmem
    exact herr₀_lt.ne (by simp [ompSweepError_def, ompAtomCoeff_def, horth])
  rw [hS_next]
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
    (Submodule.span_mono (Set.image_mono (Finset.subset_insert j₀ st.S))) fun heq ↦
      hj₀_notSpan (heq ▸ Submodule.subset_span ⟨j₀, Finset.mem_insert_self j₀ st.S, rfl⟩))

/-- Full row rank (`Function.Surjective Φ.toEuclideanLin`) implies `Φ.rank = K`. -/
theorem rank_eq_of_surjective_toEuclideanLin {K N : ℕ} {Φ : Matrix (Fin K) (Fin N) ℝ}
    (hΦ : Function.Surjective Φ.toEuclideanLin) :
    Φ.rank = K := by
  rw [Φ.rank_eq_finrank_range_toLin (PiLp.basisFun 2 ℝ (Fin K)) (PiLp.basisFun 2 ℝ (Fin N)),
    ← Matrix.toLpLin_eq_toLin, LinearMap.range_eq_top.2 hΦ, finrank_top,
    finrank_euclideanSpace_fin]

/-- Finite termination and correctness of Orthogonal Matching Pursuit: for any full-row-rank
matrix `Φ` (`Function.Surjective Φ.toEuclideanLin`) and threshold `0 ≤ ε`, OMP halts at some step
`k ≤ Φ.rank = K` with residual `‖y - Φ x^k‖ ≤ ε` and sparsity `l0Count x^k ≤ k`. -/
theorem exists_ompRun_residual_le {K N : ℕ} {Φ : Matrix (Fin K) (Fin N) ℝ}
    (hΦ : Function.Surjective Φ.toEuclideanLin) (y : EuclideanSpace ℝ (Fin K)) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ k ≤ Φ.rank,
      ‖y - Φ.toEuclideanLin (ompRun Φ y ε k).x‖ ≤ ε ∧
        l0Count (ompRun Φ y ε k).x ≤ k ∧
        ompStep Φ y ε (ompRun Φ y ε k) = ompRun Φ y ε k := by
  have hstop : ∃ k ≤ K, ‖(ompRun Φ y ε k).r‖ ≤ ε := by
    by_contra! hall
    have hdim : ∀ t ≤ K + 1, t ≤ Module.finrank ℝ (ompColSpan Φ (ompRun Φ y ε t).S) := by
      intro t ht
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        have hprev := ih (Nat.le_of_succ_le ht)
        have hlt := ompRun_finrank_succ_gt hΦ y hε (not_le_of_gt (hall t (Nat.lt_succ_iff.1 ht)))
        omega
    have hbound : Module.finrank ℝ (ompColSpan Φ (ompRun Φ y ε (K + 1)).S) ≤ K :=
      (Submodule.finrank_le _).trans (by simp)
    have hcontra := hdim (K + 1) le_rfl
    omega
  rcases hstop with ⟨k, hkK, hrk⟩
  rcases ompRun_invariant Φ y ε k with ⟨hx, hr, hcard⟩
  refine ⟨k, hkK.trans_eq (rank_eq_of_surjective_toEuclideanLin hΦ).symm, hr ▸ hrk, ?_, ?_⟩
  · exact hx ▸ (l0Count_ompProvisionalSol_le Φ y _).trans hcard
  · unfold ompStep; simp [hrk]

/-! ### Explicit greedy suboptimality witness for Orthogonal Matching Pursuit -/

/-- Explicit `3 × 4` full-row-rank sensing matrix exhibiting greedy OMP suboptimality. -/
def ompSuboptMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 3, 0], ![0, 1, 4, 0], ![0, 0, 2, 1]]

/-- Measurement vector `y = (1, 1, 0)` for `ompSuboptMatrix`. -/
def ompSuboptTarget : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]

/-- Exact `2`-sparse solution `x* = (1, 1, 0, 0)` satisfying `ompSuboptMatrix x* = ompSuboptTarget`
with `l0Count x* = 2 < 3`. -/
def ompSuboptSparseSol : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 0, 0]

/-- `ompSuboptMatrix` has full row rank (`Function.Surjective ompSuboptMatrix.toEuclideanLin`). -/
theorem surjective_ompSuboptMatrix : Function.Surjective ompSuboptMatrix.toEuclideanLin := by
  intro v; refine ⟨WithLp.toLp 2 ![v 0, v 1, 0, v 2], ?_⟩
  ext i; fin_cases i <;> simp [ompSuboptMatrix, Matrix.toLpLin_apply]

/-- `ompSuboptSparseSol` solves `Φ x* = y` exactly with `l0Count x* = 2 < 3`. -/
theorem ompSuboptMatrix_sparse_exact :
    ompSuboptMatrix.toEuclideanLin ompSuboptSparseSol = ompSuboptTarget ∧
      l0Count ompSuboptSparseSol = 2 := by
  refine ⟨by ext i; fin_cases i <;>
    simp [ompSuboptMatrix, ompSuboptSparseSol, ompSuboptTarget, Matrix.toLpLin_apply], ?_⟩
  have hfilter : (Finset.univ.filter fun j : Fin 4 ↦ ompSuboptSparseSol j ≠ 0) = {0, 1} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j <;> norm_num [ompSuboptSparseSol]
  rw [l0Count_def, hfilter]; decide

private lemma toEuclideanLin_apply_coord {K N : ℕ} (M : Matrix (Fin K) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin K) :
    M.toEuclideanLin x i = ∑ j : Fin N, M i j * x j := rfl

private lemma ompSubopt_mul_eq (x : EuclideanSpace ℝ (Fin 4)) :
    ompSuboptMatrix.toEuclideanLin x 0 = x 0 + 3 * x 2 ∧
      ompSuboptMatrix.toEuclideanLin x 1 = x 1 + 4 * x 2 ∧
      ompSuboptMatrix.toEuclideanLin x 2 = 2 * x 2 + x 3 := by
  simp only [toEuclideanLin_apply_coord, Fin.sum_univ_four, ompSuboptMatrix, Matrix.of_apply]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

private lemma ompStep_S_eq {K N : ℕ} {Φ : Matrix (Fin K) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin K)} {ε : ℝ} {st : OMPState K N} (hr : ¬ ‖st.r‖ ≤ ε)
    {j₀ : Fin N} (hj₀ : j₀ ∉ st.S)
    (hmin : ∀ j ∉ st.S, j ≠ j₀ → ompSweepError Φ st.r j₀ < ompSweepError Φ st.r j) :
    (ompStep Φ y ε st).S = insert j₀ st.S := by
  have hmem : j₀ ∈ Finset.univ \ st.S := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj₀⟩
  have hne : (Finset.univ \ st.S).Nonempty := ⟨j₀, hmem⟩
  unfold ompStep
  rw [ite_eq_right hr, dite_eq_left hne]
  have hspec :=
    (Finset.exists_min_image (Finset.univ \ st.S) (ompSweepError Φ st.r) hne).choose_spec
  have heq :
      (Finset.exists_min_image (Finset.univ \ st.S) (ompSweepError Φ st.r) hne).choose = j₀ := by
    by_contra hne0
    exact (hmin _ (Finset.mem_sdiff.1 hspec.1).2 hne0).not_ge (hspec.2 j₀ hmem)
  dsimp only; rw [heq]

private lemma ompSubopt_col_norm_sq (j : Fin 4) :
    ‖ompSuboptMatrix.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 = ![1, 1, 29, 1] j := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases j <;> norm_num [ompSuboptMatrix, Matrix.toLpLin_apply]

private lemma ompSubopt_col_inner (j : Fin 4) (r : EuclideanSpace ℝ (Fin 3)) :
    ⟪ompSuboptMatrix.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)), r⟫_ℝ =
      r 0 * ompSuboptMatrix 0 j + r 1 * ompSuboptMatrix 1 j + r 2 * ompSuboptMatrix 2 j := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, Matrix.toLpLin_apply]

private lemma ompSubopt_sweep_lt {r : EuclideanSpace ℝ (Fin 3)} {j₀ j : Fin 4}
    (hratio : ⟪ompSuboptMatrix.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)), r⟫_ℝ ^ 2 /
        ‖ompSuboptMatrix.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 <
      ⟪ompSuboptMatrix.toEuclideanLin (EuclideanSpace.single j₀ (1 : ℝ)), r⟫_ℝ ^ 2 /
        ‖ompSuboptMatrix.toEuclideanLin (EuclideanSpace.single j₀ (1 : ℝ))‖ ^ 2) :
    ompSweepError ompSuboptMatrix r j₀ < ompSweepError ompSuboptMatrix r j := by
  have hne : ∀ idx : Fin 4,
      ompSuboptMatrix.toEuclideanLin (EuclideanSpace.single idx (1 : ℝ)) ≠ 0 := fun idx h0 ↦ by
    have hsq := ompSubopt_col_norm_sq idx; rw [h0, norm_zero] at hsq
    fin_cases idx <;> norm_num at hsq
  have hsq : ompSweepError ompSuboptMatrix r j₀ ^ 2 < ompSweepError ompSuboptMatrix r j ^ 2 := by
    rw [ompSweepError_def, ompSweepError_def, norm_ompAtomCoeff_smul_sub_sq (hne j₀),
      norm_ompAtomCoeff_smul_sub_sq (hne j)]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by unfold ompSweepError; positivity) hsq

/-- Greedy suboptimality of exact OMP (`ε = 0`): although `ompSuboptTarget` admits the exact
`2`-sparse representation `ompSuboptSparseSol`, `ompRun ompSuboptMatrix ompSuboptTarget 0 3`
produces an exact representation with `l0Count = 3`. -/
theorem ompSuboptMatrix_ompRun_l0Count :
    ompSuboptMatrix.toEuclideanLin (ompRun ompSuboptMatrix ompSuboptTarget 0 3).x =
        ompSuboptTarget ∧
      l0Count (ompRun ompSuboptMatrix ompSuboptTarget 0 3).x = 3 := by
  set Φ := ompSuboptMatrix
  set y := ompSuboptTarget
  have hy0 : y 0 = 1 := rfl
  have hy1 : y 1 = 1 := rfl
  have hy2 : y 2 = 0 := rfl
  have hr0_not_le : ¬ ‖(ompRun Φ y 0 0).r‖ ≤ 0 := not_le.2 (norm_pos_iff.2 fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [ompRun, ompInit, hy0] at h0)
  have hS1 : (ompRun Φ y 0 1).S = {2} := by
    simpa [ompRun, ompInit] using ompStep_S_eq (Φ := Φ) (y := y) hr0_not_le (j₀ := 2)
      (by simp [ompRun, ompInit]) fun j _ hj ↦ ompSubopt_sweep_lt (by
        rw [ompSubopt_col_inner, ompSubopt_col_inner, ompSubopt_col_norm_sq, ompSubopt_col_norm_sq]
        fin_cases j <;> [skip; skip; contradiction; skip] <;>
          norm_num [ompRun, ompInit, hy0, hy1, hy2, ompSuboptMatrix])
  rcases ompRun_invariant Φ y 0 1 with ⟨hx1, hr1_eq, _⟩
  have hr1_val : (ompRun Φ y 0 1).r = WithLp.toLp 2 ![(8 : ℝ) / 29, 1 / 29, -14 / 29] := by
    have hx1_0 : (ompRun Φ y 0 1).x 0 = 0 :=
      hx1 ▸ ompProvisionalSol_apply_of_notMem Φ y _ (by simp [hS1])
    have hx1_1 : (ompRun Φ y 0 1).x 1 = 0 :=
      hx1 ▸ ompProvisionalSol_apply_of_notMem Φ y _ (by simp [hS1])
    have hx1_3 : (ompRun Φ y 0 1).x 3 = 0 :=
      hx1 ▸ ompProvisionalSol_apply_of_notMem Φ y _ (by simp [hS1])
    rcases ompSubopt_mul_eq (ompRun Φ y 0 1).x with ⟨hm0, hm1, hm2⟩
    have horth := inner_col_sub_ompProvisionalSol Φ y (ompRun Φ y 0 1).S (j := 2) (by simp [hS1])
    rw [← hx1, ompSubopt_col_inner] at horth
    have hsub : ∀ i : Fin 3,
        (y - Φ.toEuclideanLin (ompRun Φ y 0 1).x) i =
          y i - ompSuboptMatrix.toEuclideanLin (ompRun Φ y 0 1).x i := fun _ ↦ rfl
    rw [hsub 0, hsub 1, hsub 2, hy0, hy1, hy2, hm0, hm1, hm2, hx1_0, hx1_1, hx1_3] at horth
    have hc : (ompRun Φ y 0 1).x 2 = (7 : ℝ) / 29 := by
      norm_num [ompSuboptMatrix] at horth; linarith
    have hr1_c : ∀ i : Fin 3,
        (ompRun Φ y 0 1).r i = y i - ompSuboptMatrix.toEuclideanLin (ompRun Φ y 0 1).x i :=
      fun i ↦ by rw [hr1_eq]; rfl
    ext i; fin_cases i
    · change (ompRun Φ y 0 1).r 0 = (8 : ℝ) / 29; rw [hr1_c 0, hy0, hm0, hx1_0, hc]; ring
    · change (ompRun Φ y 0 1).r 1 = (1 : ℝ) / 29; rw [hr1_c 1, hy1, hm1, hx1_1, hc]; ring
    · change (ompRun Φ y 0 1).r 2 = -(14 : ℝ) / 29; rw [hr1_c 2, hy2, hm2, hx1_3, hc]; ring
  have hr1_not_le : ¬ ‖(ompRun Φ y 0 1).r‖ ≤ 0 := not_le.2 (norm_pos_iff.2 fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (hr1_val.symm.trans h)
    norm_num at h0)
  have hS2 : (ompRun Φ y 0 2).S = {3, 2} := by
    rw [ompRun, Function.iterate_succ_apply', ← ompRun_def]
    simpa [hS1] using ompStep_S_eq (Φ := Φ) (y := y) hr1_not_le (j₀ := 3) (by simp [hS1])
      fun j hjS hj3 ↦ ompSubopt_sweep_lt (by
        have hj2 : j ≠ 2 := by simpa [hS1] using hjS
        rw [hr1_val, ompSubopt_col_inner, ompSubopt_col_inner, ompSubopt_col_norm_sq,
          ompSubopt_col_norm_sq]
        fin_cases j <;> [skip; skip; contradiction; contradiction] <;> norm_num [ompSuboptMatrix])
  rcases ompRun_invariant Φ y 0 2 with ⟨hx2, hr2_eq, _⟩
  have hr2_not_le : ¬ ‖(ompRun Φ y 0 2).r‖ ≤ 0 := fun hle ↦ by
    have hsol2 : Φ.toEuclideanLin (ompRun Φ y 0 2).x = y :=
      (sub_eq_zero.1 (hr2_eq.symm.trans (norm_le_zero_iff.1 hle))).symm
    have hx2_0 : (ompRun Φ y 0 2).x 0 = 0 :=
      hx2 ▸ ompProvisionalSol_apply_of_notMem Φ y _ (by simp [hS2])
    have hx2_1 : (ompRun Φ y 0 2).x 1 = 0 :=
      hx2 ▸ ompProvisionalSol_apply_of_notMem Φ y _ (by simp [hS2])
    rcases ompSubopt_mul_eq (ompRun Φ y 0 2).x with ⟨hm0, hm1, _⟩
    have hrow0 : Φ.toEuclideanLin (ompRun Φ y 0 2).x 0 = 1 := congr_arg (fun v ↦ v 0) hsol2
    have hrow1 : Φ.toEuclideanLin (ompRun Φ y 0 2).x 1 = 1 := congr_arg (fun v ↦ v 1) hsol2
    linarith
  rcases exists_ompRun_residual_le surjective_ompSuboptMatrix y le_rfl with
    ⟨k, hk_le, hrk_le, _, _⟩
  have hk_eq : k = 3 := by
    have hk_le3 : k ≤ 3 := hk_le.trans_eq (rank_eq_of_surjective_toEuclideanLin
      surjective_ompSuboptMatrix)
    rcases ompRun_invariant Φ y 0 k with ⟨_, hrk_eq, _⟩
    have hrk_norm : ‖(ompRun Φ y 0 k).r‖ ≤ 0 := hrk_eq ▸ hrk_le
    by_contra hk_ne
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact hr0_not_le hrk_norm
    · exact hr1_not_le hrk_norm
    · exact hr2_not_le hrk_norm
  subst hk_eq
  have hexact : Φ.toEuclideanLin (ompRun Φ y 0 3).x = y :=
    (sub_eq_zero.1 (norm_le_zero_iff.1 hrk_le)).symm
  refine ⟨hexact, ?_⟩
  rcases ompRun_invariant Φ y 0 3 with ⟨hx3, _, hS3_card⟩
  have hS2_sub : ({3, 2} : Finset (Fin 4)) ⊆ (ompRun Φ y 0 3).S := by
    rw [ompRun, Function.iterate_succ_apply', ← ompRun_def]; unfold ompStep
    have hne2 : (Finset.univ \ (ompRun Φ y 0 2).S).Nonempty := ⟨0, by simp [hS2]⟩
    simp only [hr2_not_le, ↓reduceIte, hne2]; exact hS2 ▸ Finset.subset_insert _ _
  have h01_not : (0 : Fin 4) ∉ (ompRun Φ y 0 3).S ∨ (1 : Fin 4) ∉ (ompRun Φ y 0 3).S := by
    by_contra! hboth
    have huniv : (ompRun Φ y 0 3).S = Finset.univ := by
      ext j; fin_cases j
      · exact iff_of_true hboth.1 (Finset.mem_univ _)
      · exact iff_of_true hboth.2 (Finset.mem_univ _)
      · exact iff_of_true (hS2_sub (by decide)) (Finset.mem_univ _)
      · exact iff_of_true (hS2_sub (by decide)) (Finset.mem_univ _)
    rw [huniv] at hS3_card; norm_num at hS3_card
  rcases ompSubopt_mul_eq (ompRun Φ y 0 3).x with ⟨hm0, hm1, hm2⟩
  have hrow0 : Φ.toEuclideanLin (ompRun Φ y 0 3).x 0 = 1 := congr_arg (fun v ↦ v 0) hexact
  have hrow1 : Φ.toEuclideanLin (ompRun Φ y 0 3).x 1 = 1 := congr_arg (fun v ↦ v 1) hexact
  have hrow2 : Φ.toEuclideanLin (ompRun Φ y 0 3).x 2 = 0 := congr_arg (fun v ↦ v 2) hexact
  rcases h01_not with h0_not | h1_not
  · have hx0 : (ompRun Φ y 0 3).x 0 = 0 :=
      hx3 ▸ ompProvisionalSol_apply_of_notMem Φ y _ h0_not
    have hx2_v : (ompRun Φ y 0 3).x 2 = (1 : ℝ) / 3 := by linarith
    have hx1_v : (ompRun Φ y 0 3).x 1 = -(1 : ℝ) / 3 := by linarith
    have hx3_v : (ompRun Φ y 0 3).x 3 = -(2 : ℝ) / 3 := by linarith
    have hfilt : (Finset.univ.filter fun j : Fin 4 ↦ (ompRun Φ y 0 3).x j ≠ 0) = {1, 2, 3} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j
      · simp [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, hx0]
      · norm_num [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, hx1_v]
      · norm_num [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, hx2_v]
      · norm_num [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, hx3_v]
    rw [l0Count_def, hfilt]; decide
  · have hx1 : (ompRun Φ y 0 3).x 1 = 0 :=
      hx3 ▸ ompProvisionalSol_apply_of_notMem Φ y _ h1_not
    have hx2_v : (ompRun Φ y 0 3).x 2 = (1 : ℝ) / 4 := by linarith
    have hx0_v : (ompRun Φ y 0 3).x 0 = (1 : ℝ) / 4 := by linarith
    have hx3_v : (ompRun Φ y 0 3).x 3 = -(1 : ℝ) / 2 := by linarith
    have hfilt : (Finset.univ.filter fun j : Fin 4 ↦ (ompRun Φ y 0 3).x j ≠ 0) = {0, 2, 3} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j
      · norm_num [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, hx0_v]
      · simp [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, hx1]
      · norm_num [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, hx2_v]
      · norm_num [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, hx3_v]
    rw [l0Count_def, hfilt]; decide

/-! ### Column-norm diagonal weight matrix and Basis Pursuit objective convexity -/

/-- Diagonal weight matrix `W` whose `j`-th diagonal entry equals the Euclidean norm of the `j`-th
column of `D : Matrix (Fin K) (Fin N) ℝ`. -/
def columnNormDiag {K N : ℕ} (D : Matrix (Fin K) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun j : Fin N ↦ ‖D.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖

/-- Definitional unfolding of `columnNormDiag`. -/
theorem columnNormDiag_def {K N : ℕ} (D : Matrix (Fin K) (Fin N) ℝ) :
    columnNormDiag D =
      Matrix.diagonal fun j : Fin N ↦ ‖D.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ := rfl

/-- Diagonal entry of `columnNormDiag D` at `(j, j)`. -/
@[simp] theorem columnNormDiag_apply_self {K N : ℕ} (D : Matrix (Fin K) (Fin N) ℝ) (j : Fin N) :
    columnNormDiag D j j = ‖D.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ := by
  simp [columnNormDiag_def]

/-- Weighted `ℓ¹` Basis Pursuit objective `f(x) = ‖W x‖₁ = ∑ j, |(W x)_j|`. -/
def weightedL1Obj {K N : ℕ} (D : Matrix (Fin K) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ j : Fin N, |(columnNormDiag D).toEuclideanLin x j|

/-- Definitional unfolding of `weightedL1Obj`. -/
theorem weightedL1Obj_def {K N : ℕ} (D : Matrix (Fin K) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    weightedL1Obj D x = ∑ j : Fin N, |(columnNormDiag D).toEuclideanLin x j| := rfl

/-- Nonnegativity `0 ≤ weightedL1Obj D x`. -/
theorem weightedL1Obj_nonneg {K N : ℕ} (D : Matrix (Fin K) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ weightedL1Obj D x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Convexity of the weighted `ℓ¹` Basis Pursuit objective `weightedL1Obj D` on
`EuclideanSpace ℝ (Fin N)`. -/
theorem convexOn_weightedL1Obj {K N : ℕ} (D : Matrix (Fin K) (Fin N) ℝ) :
    ConvexOn ℝ Set.univ (weightedL1Obj D) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  have hsmul : ∀ (c : ℝ) (z : EuclideanSpace ℝ (Fin N)),
      weightedL1Obj D (c • z) = |c| * weightedL1Obj D z := fun c z ↦ by
    simp only [weightedL1Obj_def, map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  calc weightedL1Obj D (a • x + b • y)
      ≤ weightedL1Obj D (a • x) + weightedL1Obj D (b • y) := by
          rw [weightedL1Obj_def, weightedL1Obj_def, weightedL1Obj_def, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [map_add, PiLp.add_apply]; exact abs_add_le _ _
    _ = a * weightedL1Obj D x + b * weightedL1Obj D y := by
          rw [hsmul, hsmul, abs_of_nonneg ha, abs_of_nonneg hb]

end Papers.arxiv_2002_09765
