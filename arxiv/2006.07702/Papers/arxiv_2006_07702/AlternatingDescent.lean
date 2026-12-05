module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: April Sagan, John E. Mitchell, "Low-Rank
   Factorization for Rank Minimization with Nonconvex Regularizers", arXiv:2006.07702,
   https://arxiv.org/abs/2006.07702. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_07702.ConcaveRegularizers
public import Papers.arxiv_2006_07702.SpectralCalculus
import PaperLib.Optimization.FirstOrder.BlockCoordinateDescentExt
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Block Gradients, Quadratic Expansions, and Exact Steepest-Descent Steps

Block-coordinate gradients $\nabla_{P_m} F$ and $\nabla_{P_n} F$, Lipschitz bounds, exact
quadratic expansions, strong convexity, combined $C^1$ regularity, and exact steepest-descent
line-search step sizes $t_m, t_n$ (`\label{alg:GenASD}`) for `arXiv:2006.07702`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2006_07702.matrixAdjoint`, `Papers.arxiv_2006_07702.matOpNorm`,
  `Papers.arxiv_2006_07702.innerMatCLM`: Frobenius-adjoint map $\mathcal{A}^*$, Frobenius operator
  norm $\|\mathcal{A}\|$, and Frobenius inner-product functional.
* `Papers.arxiv_2006_07702.gradPm`, `Papers.arxiv_2006_07702.gradPn`,
  `Papers.arxiv_2006_07702.gradPm_lip_bound`, `Papers.arxiv_2006_07702.gradPn_lip_bound`,
  `Papers.arxiv_2006_07702.unrepaired_gradPm_counterexample`: block gradients, Lipschitz
  estimates, and factor-`2` counterexample for `manuscript.tex:1000, 1127`.
* `Papers.arxiv_2006_07702.rectNoiseObj_left_add`,
  `Papers.arxiv_2006_07702.rectNoiseObj_right_add`,
  `Papers.arxiv_2006_07702.hasFDerivAt_rectNoiseObj_left`,
  `Papers.arxiv_2006_07702.hasFDerivAt_rectNoiseObj_right`,
  `Papers.arxiv_2006_07702.contDiffAt_rectNoiseObj`,
  `Papers.arxiv_2006_07702.strongConvexOn_rectNoiseObj_left`,
  `Papers.arxiv_2006_07702.strongConvexOn_rectNoiseObj_right`,
  `Papers.arxiv_2006_07702.rectNoiseObj_left_lip_curv`,
  `Papers.arxiv_2006_07702.rectNoiseObj_right_lip_curv`: quadratic expansions, differentiability,
  block strong convexity, and curvature upper bounds.
* `Papers.arxiv_2006_07702.genASDStepLeft`, `Papers.arxiv_2006_07702.genASDStepRight`,
  `Papers.arxiv_2006_07702.genASDStepLeft_decrease`,
  `Papers.arxiv_2006_07702.genASDStepRight_decrease`: exact line-search step sizes $t_m, t_n$
  and sufficient-decrease / gradient-norm bounds.

## Source correspondence

* Sections 3.1 & 3.2 (`manuscript.tex:998-1004, 1106-1133`, `\label{Agorthim:NoiseAltMin}`,
  `\label{alg:GenASD}`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for `manuscript.tex:1000-1001, 1127, 1130` (`2 P_m W`
and `2 P_n W` vs. `P_m W` and `P_n W`), verified by `unrepaired_gradPm_counterexample`.
-/

public section

namespace Papers.arxiv_2006_07702

open Filter Matrix Optimization Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Section 0: Frobenius Adjoint, Operator Norm, and Inner-Product Helpers -/

private lemma mat_inner_smul_left {a b : Type*} [Fintype a] [Fintype b] (c : ℝ)
    (X Y : Matrix a b ℝ) : ⟪c • X, Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]

private lemma mat_inner_smul_right {a b : Type*} [Fintype a] [Fintype b] (c : ℝ)
    (X Y : Matrix a b ℝ) : ⟪X, c • Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, mat_inner_smul_left, real_inner_comm]

private lemma mat_inner_add_left {a b : Type*} [Fintype a] [Fintype b]
    (X₁ X₂ Y : Matrix a b ℝ) : ⟪X₁ + X₂, Y⟫_ℝ = ⟪X₁, Y⟫_ℝ + ⟪X₂, Y⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma mat_inner_sub_right {a b : Type*} [Fintype a] [Fintype b]
    (X Y₁ Y₂ : Matrix a b ℝ) : ⟪X, Y₁ - Y₂⟫_ℝ = ⟪X, Y₁⟫_ℝ - ⟪X, Y₂⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma mat_inner_neg_left {a b : Type*} [Fintype a] [Fintype b]
    (X Y : Matrix a b ℝ) : ⟪-X, Y⟫_ℝ = -⟪X, Y⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma abs_entry_le_frobenius {a b : Type*} [Fintype a] [Fintype b]
    (X : Matrix a b ℝ) (i : a) (j : b) : |X i j| ≤ ‖X‖ := by
  have hsq : |X i j| ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [sq_abs, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    have hi : X i j ^ 2 ≤ ∑ j' : b, X i j' * X i j' := by
      rw [sq]
      exact Finset.single_le_sum (fun j' _ ↦ mul_self_nonneg (X i j')) (Finset.mem_univ j)
    exact hi.trans (Finset.single_le_sum
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ mul_self_nonneg (X i' j')) (Finset.mem_univ i))
  exact le_of_sq_le_sq hsq (norm_nonneg X)

/-- Frobenius-adjoint continuous linear map $\mathcal{A}^* : E \to \mathbb{R}^{m \times n}$ of
`A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E`. -/
noncomputable def matrixAdjoint {m n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) :
    E →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ Matrix.of fun i j ↦ ⟪y, A (Matrix.single i j 1)⟫_ℝ
      map_add' := fun y₁ y₂ ↦ by ext i j; simp [inner_add_left]
      map_smul' := fun c y ↦ by ext i j; simp [real_inner_smul_left] }
    (Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖A (Matrix.single i j 1)‖ ^ 2))
    fun y ↦ by
      have hsq : ‖Matrix.of (fun i j ↦ ⟪y, A (Matrix.single i j 1)⟫_ℝ)‖ ^ 2 ≤
          (∑ i : Fin m, ∑ j : Fin n, ‖A (Matrix.single i j 1)‖ ^ 2) * ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hcs := abs_real_inner_le_norm y (A (Matrix.single i j 1))
        have hsq' : |⟪y, A (Matrix.single i j 1)⟫_ℝ| ^ 2 ≤
            (‖y‖ * ‖A (Matrix.single i j 1)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
        rw [sq_abs, mul_pow] at hsq'
        simpa [Matrix.of_apply, sq, mul_comm] using hsq'
      have hsum_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A (Matrix.single i j 1)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hle : ‖Matrix.of (fun i j ↦ ⟪y, A (Matrix.single i j 1)⟫_ℝ)‖ ^ 2 ≤
          (Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖A (Matrix.single i j 1)‖ ^ 2) * ‖y‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsum_nn]; exact hsq
      exact le_of_sq_le_sq hle (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y))

/-- Definitional unfolding of `matrixAdjoint`. -/
theorem matrixAdjoint_def {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) :
    ∀ y : E, matrixAdjoint A y = Matrix.of fun i j ↦ ⟪y, A (Matrix.single i j 1)⟫_ℝ :=
  fun _ ↦ rfl

/-- Evaluation formula for `matrixAdjoint`. -/
@[simp, grind =]
theorem matrixAdjoint_apply {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (y : E) (i : Fin m) (j : Fin n) :
    matrixAdjoint A y i j = ⟪y, A (Matrix.single i j 1)⟫_ℝ := by rfl

private lemma matrix_eq_sum_single {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    X = ∑ i : Fin m, ∑ j : Fin n, X i j • Matrix.single i j (1 : ℝ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  rw [Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ b) h)]
  simp

/-- Adjoint identity $\langle \mathcal{A}^*(y), X \rangle_F = \langle y, \mathcal{A}(X) \rangle$
for `matrixAdjoint`. -/
theorem inner_matrixAdjoint_left {m n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (y : E)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    ⟪matrixAdjoint A y, X⟫_ℝ = ⟪y, A X⟫_ℝ := by
  conv_rhs => rw [matrix_eq_sum_single X, map_sum]
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_right,
    frobenius_real_inner_eq_sum_mul, matrixAdjoint_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Operator norm of `A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E` with respect to the Frobenius norm. -/
noncomputable def matOpNorm {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix (Fin m) (Fin n) ℝ, ‖X‖ ≤ 1 ∧ r = ‖A X‖}

/-- Definitional unfolding of `matOpNorm`. -/
theorem matOpNorm_def {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) :
    matOpNorm A =
      sSup {r : ℝ | ∃ X : Matrix (Fin m) (Fin n) ℝ, ‖X‖ ≤ 1 ∧ r = ‖A X‖} := by rfl

private lemma bddAbove_matOpNorm_set {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) :
    BddAbove {r : ℝ | ∃ X : Matrix (Fin m) (Fin n) ℝ, ‖X‖ ≤ 1 ∧ r = ‖A X‖} := by
  refine ⟨∑ i : Fin m, ∑ j : Fin n, ‖A (Matrix.single i j 1)‖, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  conv_lhs => rw [matrix_eq_sum_single X, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) ((abs_entry_le_frobenius X i j).trans hX)

/-- Nonnegativity of `matOpNorm`. -/
theorem matOpNorm_nonneg {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) : 0 ≤ matOpNorm A := by
  rw [matOpNorm_def]
  exact (norm_nonneg (A 0)).trans (le_csSup (bddAbove_matOpNorm_set A) ⟨0, by simp, rfl⟩)

/-- Operator norm bound `‖A X‖ ≤ matOpNorm A * ‖X‖`. -/
theorem norm_apply_le_matOpNorm {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖A X‖ ≤ matOpNorm A * ‖X‖ := by
  by_cases hX : X = 0
  · subst hX; simp
  · have hpos : 0 < ‖X‖ := norm_pos_iff.mpr hX
    have hunit : ‖‖X‖⁻¹ • X‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle : ‖A (‖X‖⁻¹ • X)‖ ≤ matOpNorm A :=
      le_csSup (bddAbove_matOpNorm_set A) ⟨‖X‖⁻¹ • X, hunit, rfl⟩
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_le_iff₀ hpos] at hle
    exact hle.trans_eq (mul_comm _ _)

private lemma matOpNorm_le_bound {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ X : Matrix (Fin m) (Fin n) ℝ, ‖A X‖ ≤ C * ‖X‖) :
    matOpNorm A ≤ C := by
  rw [matOpNorm_def]
  refine csSup_le ⟨‖A 0‖, ⟨0, by simp, rfl⟩⟩ ?_
  rintro r ⟨X, hX, rfl⟩
  exact (hbound X).trans (mul_le_of_le_one_right hC hX)

private lemma norm_matrixAdjoint_apply_le {m n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (y : E) :
    ‖matrixAdjoint A y‖ ≤ matOpNorm A * ‖y‖ := by
  by_cases hy : matrixAdjoint A y = 0
  · rw [hy, norm_zero]; exact mul_nonneg (matOpNorm_nonneg A) (norm_nonneg y)
  · have hpos : 0 < ‖matrixAdjoint A y‖ := norm_pos_iff.mpr hy
    have hsq : ‖matrixAdjoint A y‖ ^ 2 ≤ (matOpNorm A * ‖y‖) * ‖matrixAdjoint A y‖ := by
      calc ‖matrixAdjoint A y‖ ^ 2 = ⟪matrixAdjoint A y, matrixAdjoint A y⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = ⟪y, A (matrixAdjoint A y)⟫_ℝ := inner_matrixAdjoint_left A y _
        _ ≤ ‖y‖ * ‖A (matrixAdjoint A y)‖ := real_inner_le_norm _ _
        _ ≤ ‖y‖ * (matOpNorm A * ‖matrixAdjoint A y‖) :=
            mul_le_mul_of_nonneg_left (norm_apply_le_matOpNorm A _) (norm_nonneg y)
        _ = (matOpNorm A * ‖y‖) * ‖matrixAdjoint A y‖ := by ring
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos

private noncomputable def frobLinearMapCLM {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (toFun : E →ₗ[ℝ] F) (C : ℝ)
    (hC : ∀ x, ‖toFun x‖ ≤ C * ‖x‖) : E →L[ℝ] F :=
  LinearMap.mkContinuous toFun C hC

/-- Continuous linear functional `H ↦ ⟪G, H⟫_ℝ` on real $a \times b$ matrices with the Frobenius
norm topology. -/
noncomputable def innerMatCLM {a b : ℕ} (G : Matrix (Fin a) (Fin b) ℝ) :=
  frobLinearMapCLM
    { toFun := fun H : Matrix (Fin a) (Fin b) ℝ ↦ ⟪G, H⟫_ℝ
      map_add' := fun H₁ H₂ ↦ by
        simp only [frobenius_real_inner_eq_sum_mul, Matrix.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c H ↦ by
        simp only [frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
    ‖G‖
    fun H ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm G H

/-- Definitional unfolding of `innerMatCLM`. -/
theorem innerMatCLM_def {a b : ℕ} (G : Matrix (Fin a) (Fin b) ℝ) :
    ∀ H : Matrix (Fin a) (Fin b) ℝ, innerMatCLM G H = ⟪G, H⟫_ℝ := fun _ ↦ rfl

/-- Evaluation formula for `innerMatCLM`. -/
@[simp, grind =]
theorem innerMatCLM_apply {a b : ℕ} (G H : Matrix (Fin a) (Fin b) ℝ) :
    innerMatCLM G H = ⟪G, H⟫_ℝ := by rfl

/-- Operator norm of `innerMatCLM G` equals the Frobenius norm `‖G‖`. -/
@[simp]
theorem norm_innerMatCLM {a b : ℕ} (G : Matrix (Fin a) (Fin b) ℝ) :
    ‖innerMatCLM G‖ = ‖G‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) fun H ↦ ?_
    rw [innerMatCLM_apply, Real.norm_eq_abs]
    exact abs_real_inner_le_norm G H
  · by_cases hG : G = 0
    · subst hG; simp
    · have hpos : 0 < ‖G‖ := norm_pos_iff.mpr hG
      have hle : ‖innerMatCLM G G‖ ≤ ‖innerMatCLM G‖ * ‖G‖ :=
        ContinuousLinearMap.le_opNorm (innerMatCLM G) G
      rw [innerMatCLM_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg
        (sq_nonneg _), sq] at hle
      exact le_of_mul_le_mul_right hle hpos

private noncomputable def transposeCLM {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
    1
    fun X ↦ by change ‖Xᵀ‖ ≤ 1 * ‖X‖; rw [one_mul, Matrix.frobenius_norm_transpose]

private lemma comp_transposeCLM_apply {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (X : Matrix (Fin n) (Fin r) ℝ)
    (Y : Matrix (Fin m) (Fin r) ℝ) :
    (A.comp transposeCLM) (X * Yᵀ) = A (Y * Xᵀ) := by
  change A (X * Yᵀ)ᵀ = A (Y * Xᵀ)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma matrixAdjoint_comp_transpose {m n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (y : E) :
    matrixAdjoint (A.comp transposeCLM) y = (matrixAdjoint A y)ᵀ := by
  ext i j
  rw [matrixAdjoint_apply, Matrix.transpose_apply, matrixAdjoint_apply]
  change ⟪y, A (Matrix.single i j (1 : ℝ))ᵀ⟫_ℝ = ⟪y, A (Matrix.single j i (1 : ℝ))⟫_ℝ
  rw [Matrix.transpose_single]

private lemma matOpNorm_comp_transpose {m n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) :
    matOpNorm (A.comp transposeCLM) = matOpNorm A := by
  refine le_antisymm ?_ ?_
  · refine matOpNorm_le_bound _ (matOpNorm_nonneg A) fun X ↦ ?_
    change ‖A Xᵀ‖ ≤ matOpNorm A * ‖X‖
    simpa only [Matrix.frobenius_norm_transpose] using norm_apply_le_matOpNorm A Xᵀ
  · refine matOpNorm_le_bound _ (matOpNorm_nonneg (A.comp transposeCLM)) fun X ↦ ?_
    have h := norm_apply_le_matOpNorm (A.comp transposeCLM) Xᵀ
    change ‖A Xᵀᵀ‖ ≤ matOpNorm (A.comp transposeCLM) * ‖Xᵀ‖ at h
    simpa only [Matrix.transpose_transpose, Matrix.frobenius_norm_transpose] using h

private lemma inner_transpose_mul_self_left {a b : Type*} [Fintype a] [Fintype b]
    {W : Matrix b b ℝ} (hW : W.IsHermitian) (P H : Matrix a b ℝ) :
    ⟪Pᵀ * H, W⟫_ℝ = ⟪P * W, H⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_mul, transpose_transpose, (isHermitian_iff_isSymm.mp hW).eq, Matrix.mul_assoc,
    ← trace_transpose (Hᵀ * (P * W)), transpose_mul, transpose_mul, transpose_transpose,
    (isHermitian_iff_isSymm.mp hW).eq, Matrix.mul_assoc]

private lemma inner_transpose_mul_self_right {a b : Type*} [Fintype a] [Fintype b]
    {W : Matrix b b ℝ} (hW : W.IsHermitian) (P H : Matrix a b ℝ) :
    ⟪Hᵀ * P, W⟫_ℝ = ⟪P * W, H⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_mul, transpose_transpose, (isHermitian_iff_isSymm.mp hW).eq, trace_mul_comm,
    Matrix.mul_assoc]

private lemma inner_mul_transpose_right {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (G : Matrix m n ℝ) (H : Matrix m r ℝ) (P : Matrix n r ℝ) :
    ⟪G, H * Pᵀ⟫_ℝ = ⟪G * P, H⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    ← Matrix.mul_assoc, trace_mul_comm (Gᵀ * H), Matrix.mul_assoc]

private lemma posSemidef_trace_nonneg {a : Type*} [Fintype a] {M : Matrix a a ℝ}
    (hM : M.PosSemidef) : 0 ≤ M.trace := by
  classical
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simpa [dotProduct, mulVec, Pi.single_apply] using
    (posSemidef_iff_dotProduct_mulVec.mp hM).2 (Pi.single i (1 : ℝ))

private lemma inner_transpose_mul_self_ge {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    {W : Matrix b b ℝ} {c : ℝ} (hc : (W - c • (1 : Matrix b b ℝ)).PosSemidef)
    (H : Matrix a b ℝ) : c * ‖H‖ ^ 2 ≤ ⟪Hᵀ * H, W⟫_ℝ := by
  have htr : ⟪Hᵀ * H, W - c • (1 : Matrix b b ℝ)⟫_ℝ =
      (H * (W - c • (1 : Matrix b b ℝ)) * Hᵀ).trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm Hᵀ, Matrix.mul_assoc]
  have hpsd : (H * (W - c • (1 : Matrix b b ℝ)) * Hᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hc.mul_mul_conjTranspose_same H
  have h0 : 0 ≤ ⟪Hᵀ * H, W - c • (1 : Matrix b b ℝ)⟫_ℝ := htr ▸ posSemidef_trace_nonneg hpsd
  have h1 : ⟪Hᵀ * H, c • (1 : Matrix b b ℝ)⟫_ℝ = c * ‖H‖ ^ 2 := by
    rw [mat_inner_smul_right, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, Matrix.mul_one,
      ← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
  rw [mat_inner_sub_right] at h0; linarith

private lemma abs_inner_transpose_mul_self_le {a b : Type*} [Fintype a] [Fintype b]
    (H : Matrix a b ℝ) (W : Matrix b b ℝ) : |⟪Hᵀ * H, W⟫_ℝ| ≤ ‖W‖ * ‖H‖ ^ 2 := by
  calc |⟪Hᵀ * H, W⟫_ℝ| ≤ ‖Hᵀ * H‖ * ‖W‖ := abs_real_inner_le_norm (Hᵀ * H) W
    _ ≤ (‖Hᵀ‖ * ‖H‖) * ‖W‖ :=
        mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul Hᵀ H) (norm_nonneg W)
    _ = ‖W‖ * ‖H‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose, ← sq, mul_comm]

/-! ### Section 1: Block Gradients, Quadratic Expansion, Strong Convexity, and Lipschitz Bounds -/

/-- Left-factor gradient $\nabla_{P_m} F(P_m, P_n, W) = 2 P_m W +
\beta \mathcal{A}^*(\mathcal{A}(P_m P_n^\top) - b) P_n$ (matching `manuscript.tex:1109`). -/
noncomputable def gradPm {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E)
    (b : E) (β : ℝ) (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  (2 : ℝ) • (P_m * W) + β • (matrixAdjoint A (A (P_m * P_nᵀ) - b) * P_n)

/-- Definitional unfolding of `gradPm`. -/
theorem gradPm_def {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ) :
    gradPm (r := r) A b β = fun P_m P_n W ↦
      (2 : ℝ) • (P_m * W) + β • (matrixAdjoint A (A (P_m * P_nᵀ) - b) * P_n) := by rfl

/-- Evaluation formula for `gradPm`. -/
@[simp, grind =]
theorem gradPm_apply {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) :
    gradPm A b β P_m P_n W =
      (2 : ℝ) • (P_m * W) + β • (matrixAdjoint A (A (P_m * P_nᵀ) - b) * P_n) := by rfl

/-- Right-factor gradient $\nabla_{P_n} F(P_m, P_n, W) = 2 P_n W +
\beta \mathcal{A}^*(\mathcal{A}(P_m P_n^\top) - b)^\top P_m$ (matching `manuscript.tex:1110`). -/
noncomputable def gradPn {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E)
    (b : E) (β : ℝ) (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  (2 : ℝ) • (P_n * W) + β • ((matrixAdjoint A (A (P_m * P_nᵀ) - b))ᵀ * P_m)

/-- Definitional unfolding of `gradPn`. -/
theorem gradPn_def {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ) :
    gradPn (r := r) A b β = fun P_m P_n W ↦
      (2 : ℝ) • (P_n * W) + β • ((matrixAdjoint A (A (P_m * P_nᵀ) - b))ᵀ * P_m) := by rfl

/-- Evaluation formula for `gradPn`. -/
@[simp, grind =]
theorem gradPn_apply {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) :
    gradPn A b β P_m P_n W =
      (2 : ℝ) • (P_n * W) + β • ((matrixAdjoint A (A (P_m * P_nᵀ) - b))ᵀ * P_m) := by rfl

private lemma gradPn_eq_gradPm_transpose {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) :
    gradPn A b β P_m P_n W = gradPm (A.comp transposeCLM) b β P_n P_m W := by
  rw [gradPn_apply, gradPm_apply, matrixAdjoint_comp_transpose, comp_transposeCLM_apply]

private lemma rectNoiseObj_comm_transpose {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) :
    rectNoiseObj g A b β P_m P_n W = rectNoiseObj g (A.comp transposeCLM) b β P_n P_m W := by
  rw [rectNoiseObj_def, rectNoiseObj_def, add_comm (P_mᵀ * P_m) (P_nᵀ * P_n),
    comp_transposeCLM_apply]

private lemma norm_two_smul_mul_sub_le {a r : ℕ} {M_a M_W : ℝ}
    {P P' : Matrix (Fin a) (Fin r) ℝ} {W W' : Matrix (Fin r) (Fin r) ℝ}
    (hp : ‖P'‖ ≤ M_a) (hw : ‖W‖ ≤ M_W) :
    ‖(2 : ℝ) • (P * W) - (2 : ℝ) • (P' * W')‖ ≤ 2 * M_W * ‖P - P'‖ + 2 * M_a * ‖W - W'‖ := by
  have heq : (2 : ℝ) • (P * W) - (2 : ℝ) • (P' * W') =
      (2 : ℝ) • ((P - P') * W) + (2 : ℝ) • (P' * (W - W')) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, smul_sub, smul_sub]; abel
  have h1 : ‖(2 : ℝ) • ((P - P') * W)‖ ≤ 2 * M_W * ‖P - P'‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc 2 * ‖(P - P') * W‖ ≤ 2 * (‖P - P'‖ * ‖W‖) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (by norm_num)
      _ ≤ 2 * (‖P - P'‖ * M_W) := by gcongr
      _ = 2 * M_W * ‖P - P'‖ := by ring
  have h2 : ‖(2 : ℝ) • (P' * (W - W'))‖ ≤ 2 * M_a * ‖W - W'‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc 2 * ‖P' * (W - W')‖ ≤ 2 * (‖P'‖ * ‖W - W'‖) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (by norm_num)
      _ ≤ 2 * (M_a * ‖W - W'‖) := by gcongr
      _ = 2 * M_a * ‖W - W'‖ := by ring
  exact heq ▸ (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Quantitative Lipschitz bound for `gradPm` on norm-bounded sets. -/
theorem gradPm_lip_bound {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E)
    (b : E) {β M_m M_n M_W : ℝ} (hβ : 0 ≤ β)
    {P_m P_m' : Matrix (Fin m) (Fin r) ℝ} {P_n P_n' : Matrix (Fin n) (Fin r) ℝ}
    {W W' : Matrix (Fin r) (Fin r) ℝ}
    (hm : ‖P_m‖ ≤ M_m) (_hm' : ‖P_m'‖ ≤ M_m) (hn : ‖P_n‖ ≤ M_n) (hn' : ‖P_n'‖ ≤ M_n)
    (hw : ‖W‖ ≤ M_W) :
    ‖gradPm A b β P_m P_n W - gradPm A b β P_m' P_n' W'‖ ≤
      (2 * M_W + β * matOpNorm A ^ 2 * M_n ^ 2) * ‖P_m - P_m'‖ +
      (β * matOpNorm A * (matOpNorm A * (M_m * M_n) + ‖b‖) +
        β * matOpNorm A ^ 2 * (M_m * M_n)) * ‖P_n - P_n'‖ +
      (2 * M_m) * ‖W - W'‖ := by
  have hm0 : 0 ≤ M_m := (norm_nonneg _).trans hm
  have hn0 : 0 ≤ M_n := (norm_nonneg _).trans hn
  have hA0 : 0 ≤ matOpNorm A := matOpNorm_nonneg A
  have hprod : A (P_m * P_nᵀ) - b - (A (P_m' * P_n'ᵀ) - b) =
      A ((P_m - P_m') * P_n'ᵀ) + A (P_m * (P_n - P_n')ᵀ) := by
    rw [sub_sub_sub_cancel_right, ← map_sub, ← map_add]
    congr 1
    rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub, add_comm, sub_add_sub_cancel]
  have hquad : β • (matrixAdjoint A (A (P_m * P_nᵀ) - b) * P_n) -
      β • (matrixAdjoint A (A (P_m' * P_n'ᵀ) - b) * P_n') =
      β • (matrixAdjoint A (A (P_m * P_nᵀ) - b) * (P_n - P_n')) +
      β • (matrixAdjoint A (A ((P_m - P_m') * P_n'ᵀ)) * P_n') +
      β • (matrixAdjoint A (A (P_m * (P_n - P_n')ᵀ)) * P_n') := by
    rw [← smul_sub, ← smul_add, ← smul_add]
    congr 1
    have h1 : matrixAdjoint A (A (P_m * P_nᵀ) - b) * P_n -
        matrixAdjoint A (A (P_m' * P_n'ᵀ) - b) * P_n' =
        matrixAdjoint A (A (P_m * P_nᵀ) - b) * (P_n - P_n') +
        (matrixAdjoint A (A (P_m * P_nᵀ) - b) - matrixAdjoint A (A (P_m' * P_n'ᵀ) - b)) * P_n' := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← add_sub_assoc, sub_add_cancel]
    rw [h1, ← map_sub, hprod, map_add, Matrix.add_mul, add_assoc]
  have hterm (y : E) (P : Matrix (Fin n) (Fin r) ℝ) :
      ‖β • (matrixAdjoint A y * P)‖ ≤ β * matOpNorm A * ‖y‖ * ‖P‖ := by
    rw [norm_smul, Real.norm_of_nonneg hβ]
    calc β * ‖matrixAdjoint A y * P‖ ≤ β * (‖matrixAdjoint A y‖ * ‖P‖) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) hβ
      _ ≤ β * (matOpNorm A * ‖y‖ * ‖P‖) := by gcongr; exact norm_matrixAdjoint_apply_le A y
      _ = β * matOpNorm A * ‖y‖ * ‖P‖ := by ring
  have hmul (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin r) ℝ) :
      ‖A (X * Yᵀ)‖ ≤ matOpNorm A * (‖X‖ * ‖Y‖) := by
    calc ‖A (X * Yᵀ)‖ ≤ matOpNorm A * ‖X * Yᵀ‖ := norm_apply_le_matOpNorm A _
      _ ≤ matOpNorm A * (‖X‖ * ‖Yᵀ‖) := by gcongr; exact Matrix.frobenius_norm_mul _ _
      _ = matOpNorm A * (‖X‖ * ‖Y‖) := by rw [Matrix.frobenius_norm_transpose]
  have hres : ‖A (P_m * P_nᵀ) - b‖ ≤ matOpNorm A * (M_m * M_n) + ‖b‖ := by
    have h1 : ‖A (P_m * P_nᵀ)‖ ≤ matOpNorm A * (M_m * M_n) :=
      (hmul P_m P_n).trans (mul_le_mul_of_nonneg_left (mul_le_mul hm hn (norm_nonneg _) hm0) hA0)
    exact (norm_sub_le _ _).trans (add_le_add_left h1 ‖b‖)
  have h3 : ‖β • (matrixAdjoint A (A (P_m * P_nᵀ) - b) * (P_n - P_n'))‖ ≤
      β * matOpNorm A * (matOpNorm A * (M_m * M_n) + ‖b‖) * ‖P_n - P_n'‖ :=
    (hterm _ _).trans (by gcongr)
  have h4 : ‖β • (matrixAdjoint A (A ((P_m - P_m') * P_n'ᵀ)) * P_n')‖ ≤
      β * matOpNorm A ^ 2 * M_n ^ 2 * ‖P_m - P_m'‖ := by
    refine (hterm _ _).trans ?_
    have hA1 : ‖A ((P_m - P_m') * P_n'ᵀ)‖ ≤ matOpNorm A * (‖P_m - P_m'‖ * M_n) :=
      (hmul _ _).trans (by gcongr)
    calc β * matOpNorm A * ‖A ((P_m - P_m') * P_n'ᵀ)‖ * ‖P_n'‖
        ≤ β * matOpNorm A * (matOpNorm A * (‖P_m - P_m'‖ * M_n)) * M_n := by gcongr
      _ = _ := by ring
  have h5 : ‖β • (matrixAdjoint A (A (P_m * (P_n - P_n')ᵀ)) * P_n')‖ ≤
      β * matOpNorm A ^ 2 * (M_m * M_n) * ‖P_n - P_n'‖ := by
    refine (hterm _ _).trans ?_
    have hA2 : ‖A (P_m * (P_n - P_n')ᵀ)‖ ≤ matOpNorm A * (M_m * ‖P_n - P_n'‖) :=
      (hmul _ _).trans (by gcongr)
    calc β * matOpNorm A * ‖A (P_m * (P_n - P_n')ᵀ)‖ * ‖P_n'‖
        ≤ β * matOpNorm A * (matOpNorm A * (M_m * ‖P_n - P_n'‖)) * M_n := by gcongr
      _ = _ := by ring
  have hsplit : gradPm A b β P_m P_n W - gradPm A b β P_m' P_n' W' =
      ((2 : ℝ) • (P_m * W) - (2 : ℝ) • (P_m' * W')) +
        (β • (matrixAdjoint A (A (P_m * P_nᵀ) - b) * P_n) -
          β • (matrixAdjoint A (A (P_m' * P_n'ᵀ) - b) * P_n')) := by
    rw [gradPm_apply, gradPm_apply]; abel
  have htri : ‖gradPm A b β P_m P_n W - gradPm A b β P_m' P_n' W'‖ ≤
      ‖(2 : ℝ) • (P_m * W) - (2 : ℝ) • (P_m' * W')‖ +
        (‖β • (matrixAdjoint A (A (P_m * P_nᵀ) - b) * (P_n - P_n'))‖ +
         ‖β • (matrixAdjoint A (A ((P_m - P_m') * P_n'ᵀ)) * P_n')‖ +
         ‖β • (matrixAdjoint A (A (P_m * (P_n - P_n')ᵀ)) * P_n')‖) := by
    rw [hsplit, hquad]
    calc ‖_‖ ≤ ‖_‖ + ‖(_ + _) + _‖ := norm_add_le _ _
      _ ≤ ‖_‖ + (‖_ + _‖ + ‖_‖) := add_le_add_right (norm_add_le _ _) _
      _ ≤ _ := add_le_add_right (add_le_add_left (norm_add_le _ _) _) _
  linarith [norm_two_smul_mul_sub_le (P := P_m) (W' := W') _hm' hw]

/-- Quantitative Lipschitz bound for `gradPn` on norm-bounded sets. -/
theorem gradPn_lip_bound {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E)
    (b : E) {β M_m M_n M_W : ℝ} (hβ : 0 ≤ β)
    {P_m P_m' : Matrix (Fin m) (Fin r) ℝ} {P_n P_n' : Matrix (Fin n) (Fin r) ℝ}
    {W W' : Matrix (Fin r) (Fin r) ℝ}
    (hm : ‖P_m‖ ≤ M_m) (hm' : ‖P_m'‖ ≤ M_m) (hn : ‖P_n‖ ≤ M_n) (hn' : ‖P_n'‖ ≤ M_n)
    (hw : ‖W‖ ≤ M_W) :
    ‖gradPn A b β P_m P_n W - gradPn A b β P_m' P_n' W'‖ ≤
      (2 * M_W + β * matOpNorm A ^ 2 * M_m ^ 2) * ‖P_n - P_n'‖ +
      (β * matOpNorm A * (matOpNorm A * (M_m * M_n) + ‖b‖) +
        β * matOpNorm A ^ 2 * (M_m * M_n)) * ‖P_m - P_m'‖ +
      (2 * M_n) * ‖W - W'‖ := by
  rw [gradPn_eq_gradPm_transpose, gradPn_eq_gradPm_transpose]
  simpa only [matOpNorm_comp_transpose A, mul_comm M_n M_m] using
    gradPm_lip_bound (A.comp transposeCLM) b hβ hn hn' hm hm' hw

/-- Counterexample showing `manuscript.tex:1000, 1127`'s missing factor `2` on $P_m W$: at
$m = n = r = 1$, $E = \mathbb{R}$, $A = 0$, $b = 0$, $\beta = 0$, $P_m = 1$, $P_n = 0$, $W = 1$,
the printed formula gives `(1 * 1) 0 0 = 1 ≠ 2`, whereas the directional derivative along
`t ↦ t • 1` at `t = 1` equals `2 = (gradPm 0 0 0 1 0 1) 0 0`. -/
theorem unrepaired_gradPm_counterexample (g : ℝ → ℝ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ := 0
    let P_m : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P_n : Matrix (Fin 1) (Fin 1) ℝ := 0
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let unrepaired := P_m * W + (0 : ℝ) • (matrixAdjoint A (A (P_m * P_nᵀ) - 0) * P_n)
    deriv (fun t : ℝ ↦ rectNoiseObj g A (0 : ℝ) 0 (t • P_m) P_n W) 1 = 2 ∧
      (gradPm A (0 : ℝ) 0 P_m P_n W) 0 0 = 2 ∧
      unrepaired 0 0 = 1 ∧
      unrepaired ≠ gradPm A (0 : ℝ) 0 P_m P_n W := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ := 0
  let P_m : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P_n : Matrix (Fin 1) (Fin 1) ℝ := 0
  let W : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hobj : ∀ t : ℝ, rectNoiseObj g A (0 : ℝ) 0 (t • P_m) P_n W = t ^ 2 + spectralSum g W := by
    intro t; rw [rectNoiseObj_def]
    have htr : ⟪(t • P_m)ᵀ * (t • P_m) + P_nᵀ * P_n, W⟫_ℝ = t ^ 2 := by
      rw [frobenius_real_inner_eq_sum_mul]; simp [P_m, P_n, W, sq]
    rw [htr]; simp [A]
  have hd : HasDerivAt (fun t : ℝ ↦ rectNoiseObj g A (0 : ℝ) 0 (t • P_m) P_n W) 2 1 :=
    ((hasDerivAt_pow 2 (1 : ℝ)).add_const (spectralSum g W)).congr_of_eventuallyEq
      (Eventually.of_forall hobj) |>.congr_deriv (by norm_num)
  have hgrad : (gradPm A (0 : ℝ) 0 P_m P_n W) 0 0 = 2 := by simp [gradPm_apply, P_m, W]
  have hunrep : (P_m * W + (0 : ℝ) • (matrixAdjoint A (A (P_m * P_nᵀ) - 0) * P_n)) 0 0 = 1 := by
    simp [P_m, W]
  refine ⟨hd.deriv, hgrad, hunrep, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0; linarith

/-- Exact quadratic expansion of `rectNoiseObj` in the left factor $P_m$. -/
theorem rectNoiseObj_left_add {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m H : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : W.IsHermitian) :
    rectNoiseObj g A b β (P_m + H) P_n W =
      rectNoiseObj g A b β P_m P_n W + ⟪gradPm A b β P_m P_n W, H⟫_ℝ +
        ⟪Hᵀ * H, W⟫_ℝ + (β / 2) * ‖A (H * P_nᵀ)‖ ^ 2 := by
  rw [rectNoiseObj_def, rectNoiseObj_def, gradPm_apply]
  have hgram : (P_m + H)ᵀ * (P_m + H) + P_nᵀ * P_n =
      (P_mᵀ * P_m + P_nᵀ * P_n) + P_mᵀ * H + Hᵀ * P_m + Hᵀ * H := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  have hlin1 : ⟪(P_m + H)ᵀ * (P_m + H) + P_nᵀ * P_n, W⟫_ℝ =
      ⟪P_mᵀ * P_m + P_nᵀ * P_n, W⟫_ℝ + ⟪(2 : ℝ) • (P_m * W), H⟫_ℝ + ⟪Hᵀ * H, W⟫_ℝ := by
    rw [hgram, mat_inner_add_left, mat_inner_add_left, mat_inner_add_left,
      inner_transpose_mul_self_left hW, inner_transpose_mul_self_right hW, mat_inner_smul_left]
    ring
  have hres : A ((P_m + H) * P_nᵀ) - b = (A (P_m * P_nᵀ) - b) + A (H * P_nᵀ) := by
    rw [Matrix.add_mul, map_add]; abel
  have hnorm : ‖A ((P_m + H) * P_nᵀ) - b‖ ^ 2 =
      ‖A (P_m * P_nᵀ) - b‖ ^ 2 + 2 * ⟪matrixAdjoint A (A (P_m * P_nᵀ) - b) * P_n, H⟫_ℝ +
        ‖A (H * P_nᵀ)‖ ^ 2 := by
    rw [hres, norm_add_sq_real, ← inner_matrixAdjoint_left A, inner_mul_transpose_right]
  rw [hlin1, hnorm]; simp only [mat_inner_add_left, mat_inner_smul_left]; ring

/-- Exact quadratic expansion of `rectNoiseObj` in the right factor $P_n$. -/
theorem rectNoiseObj_right_add {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n H : Matrix (Fin n) (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : W.IsHermitian) :
    rectNoiseObj g A b β P_m (P_n + H) W =
      rectNoiseObj g A b β P_m P_n W + ⟪gradPn A b β P_m P_n W, H⟫_ℝ +
        ⟪Hᵀ * H, W⟫_ℝ + (β / 2) * ‖A (P_m * Hᵀ)‖ ^ 2 := by
  rw [rectNoiseObj_comm_transpose g A b β P_m (P_n + H) W,
    rectNoiseObj_comm_transpose g A b β P_m P_n W,
    gradPn_eq_gradPm_transpose, ← comp_transposeCLM_apply A H P_m]
  exact rectNoiseObj_left_add g (A.comp transposeCLM) b β P_n H P_m hW

/-- Fréchet derivative of `P_m ↦ rectNoiseObj g A b β P_m P_n W` when `W` is Hermitian. -/
theorem hasFDerivAt_rectNoiseObj_left {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : W.IsHermitian) :
    HasFDerivAt (fun P ↦ rectNoiseObj g A b β P P_n W)
      (innerMatCLM (gradPm A b β P_m P_n W)) P_m := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
  let C : ℝ := ‖W‖ + (|β| / 2) * (matOpNorm A * ‖P_n‖) ^ 2 + 1
  have hC : 0 < C := by positivity
  filter_upwards [Metric.closedBall_mem_nhds (0 : Matrix (Fin m) (Fin r) ℝ)
    (div_pos hε hC)] with H hH
  rw [Metric.mem_closedBall, dist_zero_right] at hH
  rw [rectNoiseObj_left_add g A b β P_m H P_n hW, innerMatCLM_apply,
    show rectNoiseObj g A b β P_m P_n W + ⟪gradPm A b β P_m P_n W, H⟫_ℝ +
      ⟪Hᵀ * H, W⟫_ℝ + (β / 2) * ‖A (H * P_nᵀ)‖ ^ 2 - rectNoiseObj g A b β P_m P_n W -
      ⟪gradPm A b β P_m P_n W, H⟫_ℝ = ⟪Hᵀ * H, W⟫_ℝ + (β / 2) * ‖A (H * P_nᵀ)‖ ^ 2 by ring]
  have hA : ‖A (H * P_nᵀ)‖ ≤ matOpNorm A * ‖P_n‖ * ‖H‖ := by
    calc ‖A (H * P_nᵀ)‖ ≤ matOpNorm A * ‖H * P_nᵀ‖ := norm_apply_le_matOpNorm A _
      _ ≤ matOpNorm A * (‖H‖ * ‖P_nᵀ‖) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (matOpNorm_nonneg A)
      _ = matOpNorm A * ‖P_n‖ * ‖H‖ := by rw [Matrix.frobenius_norm_transpose]; ring
  have hquad : ‖⟪Hᵀ * H, W⟫_ℝ + (β / 2) * ‖A (H * P_nᵀ)‖ ^ 2‖ ≤ C * ‖H‖ ^ 2 := by
    calc ‖⟪Hᵀ * H, W⟫_ℝ + (β / 2) * ‖A (H * P_nᵀ)‖ ^ 2‖
        ≤ ‖⟪Hᵀ * H, W⟫_ℝ‖ + ‖(β / 2) * ‖A (H * P_nᵀ)‖ ^ 2‖ := norm_add_le _ _
      _ ≤ ‖W‖ * ‖H‖ ^ 2 + (|β| / 2) * (matOpNorm A * ‖P_n‖ * ‖H‖) ^ 2 := by
          refine add_le_add
            (by simpa [Real.norm_eq_abs] using abs_inner_transpose_mul_self_le H W) ?_
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
            abs_of_nonneg (sq_nonneg ‖A (H * P_nᵀ)‖)]
          gcongr
      _ = (‖W‖ + (|β| / 2) * (matOpNorm A * ‖P_n‖) ^ 2) * ‖H‖ ^ 2 := by ring
      _ ≤ C * ‖H‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _)
  calc ‖⟪Hᵀ * H, W⟫_ℝ + (β / 2) * ‖A (H * P_nᵀ)‖ ^ 2‖ ≤ C * ‖H‖ ^ 2 := hquad
    _ = C * ‖H‖ * ‖H‖ := by ring
    _ ≤ C * (ε / C) * ‖H‖ := by gcongr
    _ = ε * ‖H‖ := by field_simp [hC.ne']

/-- Fréchet derivative of `P_n ↦ rectNoiseObj g A b β P_m P_n W` when `W` is Hermitian. -/
theorem hasFDerivAt_rectNoiseObj_right {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : W.IsHermitian) :
    HasFDerivAt (fun P ↦ rectNoiseObj g A b β P_m P W)
      (innerMatCLM (gradPn A b β P_m P_n W)) P_n := by
  have h := hasFDerivAt_rectNoiseObj_left g (A.comp transposeCLM) b β P_n P_m hW
  rw [← gradPn_eq_gradPm_transpose] at h
  exact h.congr_of_eventuallyEq
    (Eventually.of_forall fun P ↦ rectNoiseObj_comm_transpose g A b β P_m P W)

private lemma contDiff_matrixMul {a b c : ℕ} :
    ContDiff ℝ 1 (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦ p.1 * p.2) :=
  IsBoundedBilinearMap.contDiff
    { add_left := fun x₁ x₂ y ↦ Matrix.add_mul x₁ x₂ y
      smul_left := fun k x y ↦ Matrix.smul_mul k x y
      add_right := fun x y₁ y₂ ↦ Matrix.mul_add x y₁ y₂
      smul_right := fun k x y ↦ Matrix.mul_smul x k y
      bound := ⟨1, one_pos, fun x y ↦ (Matrix.frobenius_norm_mul x y).trans_eq (by ring)⟩ }

/-- Combined $C^1$ regularity of `(P_m, P_n, W) ↦ rectNoiseObj g A b β P_m P_n W.1` on
$\mathbb{R}^{m \times r} \times \mathbb{R}^{n \times r} \times \mathcal{S}^r$ whenever `g` is
$C^1$ on an open convex set `s` containing all eigenvalues of `W.1`. -/
theorem contDiffAt_rectNoiseObj {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    {g : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hg : ContDiffOn ℝ 1 g s)
    {p : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hpW : HasEigenvaluesIn s p.2.2.1) :
    ContDiffAt ℝ 1 (fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
      rectNoiseObj g A b β q.1 q.2.1 q.2.2.1) p := by
  let Q := Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
    selfAdjoint (Matrix (Fin r) (Fin r) ℝ)
  let saCLM : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    LinearMap.mkContinuous
      { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1
      fun U ↦ by rw [one_mul]; rfl
  have h1 : ContDiff ℝ 1 (fun q : Q ↦ q.1) := contDiff_fst
  have h2 : ContDiff ℝ 1 (fun q : Q ↦ q.2.1) := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ 1 (fun q : Q ↦ (q.2.2 : Matrix (Fin r) (Fin r) ℝ)) :=
    saCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hm_gram : ContDiff ℝ 1 (fun q : Q ↦ q.1ᵀ * q.1) :=
    contDiff_matrixMul.comp ((transposeCLM.contDiff.comp h1).prodMk h1)
  have hn_gram : ContDiff ℝ 1 (fun q : Q ↦ q.2.1ᵀ * q.2.1) :=
    contDiff_matrixMul.comp ((transposeCLM.contDiff.comp h2).prodMk h2)
  have hinner : ContDiff ℝ 1 (fun p : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ↦
      ⟪p.1, p.2⟫_ℝ) :=
    IsBoundedBilinearMap.contDiff
      { add_left := mat_inner_add_left
        smul_left := fun k x y ↦ mat_inner_smul_left k x y
        add_right := fun x y₁ y₂ ↦ by
          rw [real_inner_comm, mat_inner_add_left, real_inner_comm, real_inner_comm y₂]
        smul_right := fun k x y ↦ mat_inner_smul_right k x y
        bound := ⟨1, one_pos, fun x y ↦ (abs_real_inner_le_norm x y).trans_eq (by ring)⟩ }
  have hterm1 : ContDiff ℝ 1 (fun q : Q ↦ ⟪q.1ᵀ * q.1 + q.2.1ᵀ * q.2.1, q.2.2.1⟫_ℝ) :=
    hinner.comp ((hm_gram.add hn_gram).prodMk h3)
  have hterm2 : ContDiffAt ℝ 1 (fun q : Q ↦ spectralSum g q.2.2.1) p :=
    (contDiffAt_spectralSum_of_contDiffOn hs_open hs_conv hg hpW).comp
      (f := fun q : Q ↦ q.2.2) p (contDiff_snd.comp contDiff_snd).contDiffAt
  have hA_cd : ContDiff ℝ 1 A := A.contDiff
  have hres : ContDiff ℝ 1 (fun q : Q ↦ A (q.1 * q.2.1ᵀ) - b) :=
    (hA_cd.comp (contDiff_matrixMul.comp (h1.prodMk (transposeCLM.contDiff.comp h2)))).sub
      contDiff_const
  have hterm3 :
      ContDiff ℝ 1 (fun q : Q ↦ (β / 2) * ⟪A (q.1 * q.2.1ᵀ) - b, A (q.1 * q.2.1ᵀ) - b⟫_ℝ) :=
    contDiff_const.mul (ContDiff.inner ℝ hres hres)
  exact ((hterm1.contDiffAt.add hterm2).add hterm3.contDiffAt).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ by dsimp only; rw [rectNoiseObj_def, real_inner_self_eq_norm_sq])

/-- When `0 ≤ β` and $W \succeq w_{\min} I$, $P_m \mapsto \text{rectNoiseObj}(g, A, b, \beta, P_m,
P_n, W)$ is $(2 w_{\min})$-strongly convex on all of $\mathbb{R}^{m \times r}$. -/
theorem strongConvexOn_rectNoiseObj_left {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β w_min : ℝ} (hβ : 0 ≤ β)
    (P_n : Matrix (Fin n) (Fin r) ℝ) {W : Matrix (Fin r) (Fin r) ℝ}
    (hW : W.IsHermitian) (hw_psd : (W - w_min • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef) :
    StrongConvexOn Set.univ (2 * w_min) (fun P_m ↦ rectNoiseObj g A b β P_m P_n W) := by
  refine ⟨convex_univ, fun P₁ _ P₂ _ a b' ha hb' hab ↦ ?_⟩
  let P := a • P₁ + b' • P₂
  let D := P₁ - P₂
  have hP1 : P₁ = P + b' • D := by
    dsimp [P, D]; ext i j; simp; linear_combination -P₁ i j * hab
  have hP2 : P₂ = P + (-a) • D := by
    dsimp [P, D]; ext i j; simp; linear_combination -P₂ i j * hab
  have h1 := rectNoiseObj_left_add g A b β P (b' • D) P_n hW
  have h2 := rectNoiseObj_left_add g A b β P ((-a) • D) P_n hW
  have hquad_nn : w_min * ‖D‖ ^ 2 ≤ ⟪Dᵀ * D, W⟫_ℝ + (β / 2) * ‖A (D * P_nᵀ)‖ ^ 2 := by
    linarith [inner_transpose_mul_self_ge hw_psd D,
      mul_nonneg (div_nonneg hβ (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg ‖A (D * P_nᵀ)‖)]
  have hexp (c : ℝ) : ⟪(c • D)ᵀ * (c • D), W⟫_ℝ + (β / 2) * ‖A ((c • D) * P_nᵀ)‖ ^ 2 =
      c ^ 2 * (⟪Dᵀ * D, W⟫_ℝ + (β / 2) * ‖A (D * P_nᵀ)‖ ^ 2) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mat_inner_smul_left,
      Matrix.smul_mul, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [← hP1, mat_inner_smul_right, add_assoc _ ⟪(b' • D)ᵀ * (b' • D), W⟫_ℝ, hexp b'] at h1
  rw [← hP2, mat_inner_smul_right, add_assoc _ ⟪((-a) • D)ᵀ * ((-a) • D), W⟫_ℝ, hexp (-a)] at h2
  have hab_sq : a * b' ^ 2 + a ^ 2 * b' = a * b' := by linear_combination a * b' * hab
  have hF : a * rectNoiseObj g A b β P₁ P_n W + b' * rectNoiseObj g A b β P₂ P_n W =
      rectNoiseObj g A b β P P_n W +
        a * b' * (⟪Dᵀ * D, W⟫_ℝ + (β / 2) * ‖A (D * P_nᵀ)‖ ^ 2) := by
    rw [h1, h2]
    linear_combination (⟪Dᵀ * D, W⟫_ℝ + (β / 2) * ‖A (D * P_nᵀ)‖ ^ 2) * hab_sq +
      rectNoiseObj g A b β P P_n W * hab
  simp only [smul_eq_mul]; rw [hF]
  have hab_nn : 0 ≤ a * b' := mul_nonneg ha hb'
  nlinarith

/-- When `0 ≤ β` and $W \succeq w_{\min} I$, $P_n \mapsto \text{rectNoiseObj}(g, A, b, \beta, P_m,
P_n, W)$ is $(2 w_{\min})$-strongly convex on all of $\mathbb{R}^{n \times r}$. -/
theorem strongConvexOn_rectNoiseObj_right {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β w_min : ℝ} (hβ : 0 ≤ β)
    (P_m : Matrix (Fin m) (Fin r) ℝ) {W : Matrix (Fin r) (Fin r) ℝ}
    (hW : W.IsHermitian) (hw_psd : (W - w_min • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef) :
    StrongConvexOn Set.univ (2 * w_min) (fun P_n ↦ rectNoiseObj g A b β P_m P_n W) := by
  have h := strongConvexOn_rectNoiseObj_left g (A.comp transposeCLM) b hβ P_m hW hw_psd
  refine ⟨convex_univ, fun P₁ hP₁ P₂ hP₂ a b' ha hb' hab ↦ ?_⟩
  have hsc := h.2 hP₁ hP₂ ha hb' hab
  dsimp only at hsc ⊢
  rw [← rectNoiseObj_comm_transpose, ← rectNoiseObj_comm_transpose,
    ← rectNoiseObj_comm_transpose] at hsc
  exact hsc

/-- Quadratic curvature upper bound for left-factor perturbations. -/
theorem rectNoiseObj_left_lip_curv {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) {β : ℝ} (hβ : 0 ≤ β)
    (H : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) :
    2 * ⟪Hᵀ * H, W⟫_ℝ + β * ‖A (H * P_nᵀ)‖ ^ 2 ≤
      (2 * ‖W‖ + β * matOpNorm A ^ 2 * ‖P_n‖ ^ 2) * ‖H‖ ^ 2 := by
  have h1 : ⟪Hᵀ * H, W⟫_ℝ ≤ ‖W‖ * ‖H‖ ^ 2 :=
    (le_abs_self _).trans (abs_inner_transpose_mul_self_le H W)
  have h2 : ‖A (H * P_nᵀ)‖ ≤ matOpNorm A * ‖H‖ * ‖P_n‖ := by
    calc ‖A (H * P_nᵀ)‖ ≤ matOpNorm A * ‖H * P_nᵀ‖ := norm_apply_le_matOpNorm A _
      _ ≤ matOpNorm A * (‖H‖ * ‖P_nᵀ‖) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (matOpNorm_nonneg A)
      _ = matOpNorm A * ‖H‖ * ‖P_n‖ := by rw [Matrix.frobenius_norm_transpose, mul_assoc]
  have h3 : ‖A (H * P_nᵀ)‖ ^ 2 ≤ (matOpNorm A * ‖H‖ * ‖P_n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith [mul_le_mul_of_nonneg_left h3 hβ]

/-- Quadratic curvature upper bound for right-factor perturbations. -/
theorem rectNoiseObj_right_lip_curv {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) {β : ℝ} (hβ : 0 ≤ β)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) :
    2 * ⟪Hᵀ * H, W⟫_ℝ + β * ‖A (P_m * Hᵀ)‖ ^ 2 ≤
      (2 * ‖W‖ + β * matOpNorm A ^ 2 * ‖P_m‖ ^ 2) * ‖H‖ ^ 2 := by
  rw [← comp_transposeCLM_apply A H P_m, ← matOpNorm_comp_transpose A]
  exact rectNoiseObj_left_lip_curv (A.comp transposeCLM) hβ H P_m W

/-! ### Section 2: GenASD Exact Line-Search Step Sizes (`\label{alg:GenASD}`) -/

/-- Exact quadratic line-search step size $t_m$ for the $P_m$ update (`manuscript.tex:1109, 1128`).
-/
noncomputable def genASDStepLeft {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) (d_m : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  (β * ⟪A (d_m * P_nᵀ), A (P_m * P_nᵀ) - b⟫_ℝ + 2 * ⟪P_mᵀ * d_m, W⟫_ℝ) /
    (β * ‖A (d_m * P_nᵀ)‖ ^ 2 + 2 * ⟪d_mᵀ * d_m, W⟫_ℝ)

/-- Definitional unfolding of `genASDStepLeft`. -/
theorem genASDStepLeft_def {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ) :
    genASDStepLeft (r := r) A b β = fun P_m P_n W d_m ↦
      (β * ⟪A (d_m * P_nᵀ), A (P_m * P_nᵀ) - b⟫_ℝ + 2 * ⟪P_mᵀ * d_m, W⟫_ℝ) /
        (β * ‖A (d_m * P_nᵀ)‖ ^ 2 + 2 * ⟪d_mᵀ * d_m, W⟫_ℝ) := by rfl

/-- Evaluation formula for `genASDStepLeft`. -/
@[simp, grind =]
theorem genASDStepLeft_apply {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) (d_m : Matrix (Fin m) (Fin r) ℝ) :
    genASDStepLeft A b β P_m P_n W d_m =
      (β * ⟪A (d_m * P_nᵀ), A (P_m * P_nᵀ) - b⟫_ℝ + 2 * ⟪P_mᵀ * d_m, W⟫_ℝ) /
        (β * ‖A (d_m * P_nᵀ)‖ ^ 2 + 2 * ⟪d_mᵀ * d_m, W⟫_ℝ) := by rfl

/-- Exact quadratic line-search step size $t_n$ for the $P_n$ update (`manuscript.tex:1110, 1131`).
-/
noncomputable def genASDStepRight {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) (d_n : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  (β * ⟪A (P_m * d_nᵀ), A (P_m * P_nᵀ) - b⟫_ℝ + 2 * ⟪P_nᵀ * d_n, W⟫_ℝ) /
    (β * ‖A (P_m * d_nᵀ)‖ ^ 2 + 2 * ⟪d_nᵀ * d_n, W⟫_ℝ)

/-- Definitional unfolding of `genASDStepRight`. -/
theorem genASDStepRight_def {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ) :
    genASDStepRight (r := r) A b β = fun P_m P_n W d_n ↦
      (β * ⟪A (P_m * d_nᵀ), A (P_m * P_nᵀ) - b⟫_ℝ + 2 * ⟪P_nᵀ * d_n, W⟫_ℝ) /
        (β * ‖A (P_m * d_nᵀ)‖ ^ 2 + 2 * ⟪d_nᵀ * d_n, W⟫_ℝ) := by rfl

/-- Evaluation formula for `genASDStepRight`. -/
@[simp, grind =]
theorem genASDStepRight_apply {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) (d_n : Matrix (Fin n) (Fin r) ℝ) :
    genASDStepRight A b β P_m P_n W d_n =
      (β * ⟪A (P_m * d_nᵀ), A (P_m * P_nᵀ) - b⟫_ℝ + 2 * ⟪P_nᵀ * d_n, W⟫_ℝ) /
        (β * ‖A (P_m * d_nᵀ)‖ ^ 2 + 2 * ⟪d_nᵀ * d_n, W⟫_ℝ) := by rfl

private lemma genASDStepRight_eq_left_transpose {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) (d_n : Matrix (Fin n) (Fin r) ℝ) :
    genASDStepRight A b β P_m P_n W d_n =
      genASDStepLeft (A.comp transposeCLM) b β P_n P_m W d_n := by
  rw [genASDStepRight_apply, genASDStepLeft_apply, comp_transposeCLM_apply,
    comp_transposeCLM_apply]

/-- Exact line-search sufficient decrease and gradient bound for the `GenASD` $P_m$ step. -/
theorem genASDStepLeft_decrease {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β w_min : ℝ} (hβ : 0 ≤ β)
    (hw_pos : 0 < w_min) (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : W.IsHermitian)
    (hw_psd : (W - w_min • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef) :
    let d_m := gradPm A b β P_m P_n W
    let t_m := genASDStepLeft A b β P_m P_n W d_m
    let P_m' := P_m - t_m • d_m
    let L_m := 2 * ‖W‖ + β * matOpNorm A ^ 2 * ‖P_n‖ ^ 2
    w_min * ‖P_m' - P_m‖ ^ 2 ≤
      rectNoiseObj g A b β P_m P_n W - rectNoiseObj g A b β P_m' P_n W ∧
      ‖d_m‖ ≤ L_m * ‖P_m' - P_m‖ := by
  dsimp only
  set d_m := gradPm A b β P_m P_n W
  set t_m := genASDStepLeft A b β P_m P_n W d_m
  set P_m' := P_m - t_m • d_m
  set L_m := 2 * ‖W‖ + β * matOpNorm A ^ 2 * ‖P_n‖ ^ 2
  by_cases hd : d_m = 0
  · have hP : P_m' = P_m := by simp [P_m', hd]
    rw [hP, hd, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_self, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · set q := β * ‖A (d_m * P_nᵀ)‖ ^ 2 + 2 * ⟪d_mᵀ * d_m, W⟫_ℝ
    have hnum : β * ⟪A (d_m * P_nᵀ), A (P_m * P_nᵀ) - b⟫_ℝ + 2 * ⟪P_mᵀ * d_m, W⟫_ℝ =
        ‖d_m‖ ^ 2 := by
      have h1 : ⟪A (d_m * P_nᵀ), A (P_m * P_nᵀ) - b⟫_ℝ =
          ⟪matrixAdjoint A (A (P_m * P_nᵀ) - b) * P_n, d_m⟫_ℝ := by
        rw [real_inner_comm, ← inner_matrixAdjoint_left A, inner_mul_transpose_right]
      have h2 : ⟪P_mᵀ * d_m, W⟫_ℝ = ⟪P_m * W, d_m⟫_ℝ := inner_transpose_mul_self_left hW P_m d_m
      calc β * ⟪A (d_m * P_nᵀ), A (P_m * P_nᵀ) - b⟫_ℝ + 2 * ⟪P_mᵀ * d_m, W⟫_ℝ
          = ⟪(2 : ℝ) • (P_m * W) + β • (matrixAdjoint A (A (P_m * P_nᵀ) - b) * P_n),
              d_m⟫_ℝ := by
            rw [h1, h2, mat_inner_add_left, mat_inner_smul_left, mat_inner_smul_left]; ring
        _ = ⟪d_m, d_m⟫_ℝ := by rw [← gradPm_apply]
        _ = ‖d_m‖ ^ 2 := real_inner_self_eq_norm_sq d_m
    have hq_lo : (2 * w_min) * ‖d_m‖ ^ 2 ≤ q := by
      have := inner_transpose_mul_self_ge hw_psd d_m
      have := mul_nonneg hβ (sq_nonneg ‖A (d_m * P_nᵀ)‖)
      dsimp [q]; linarith
    have hq_hi : q ≤ L_m * ‖d_m‖ ^ 2 := by
      simpa [q, L_m, add_comm] using rectNoiseObj_left_lip_curv A hβ d_m P_n W
    have ht_eq : t_m = exactQuadLineSearchStep (‖d_m‖ ^ 2) q := by
      rw [exactQuadLineSearchStep_apply]; dsimp [t_m]; rw [genASDStepLeft_apply, hnum]
    obtain ⟨hq_pos, _, _, _, hdec, _⟩ :=
      exactQuadLineSearch_decrease (x := P_m) (by positivity : 0 < 2 * w_min) hd hq_lo hq_hi
    have hexp : rectNoiseObj g A b β P_m P_n W - rectNoiseObj g A b β P_m' P_n W =
        ‖d_m‖ ^ 2 * t_m - (t_m ^ 2 / 2) * q := by
      have hadd := rectNoiseObj_left_add g A b β P_m ((-t_m) • d_m) P_n hW
      have hP : P_m + (-t_m) • d_m = P_m' := by dsimp [P_m']; rw [neg_smul, sub_eq_add_neg]
      rw [hP, mat_inner_smul_right, show ⟪gradPm A b β P_m P_n W, d_m⟫_ℝ = ‖d_m‖ ^ 2 from
          real_inner_self_eq_norm_sq _, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, mat_inner_smul_left, Matrix.smul_mul, map_smul, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs] at hadd
      dsimp [q]; linarith
    have hnorm_step : ‖P_m' - P_m‖ = t_m * ‖d_m‖ := by
      rw [show P_m' - P_m = (-t_m) • d_m by dsimp [P_m']; rw [neg_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (ht_eq ▸ exactQuadLineSearchStep_apply _ _ ▸ div_nonneg (sq_nonneg _)
          hq_pos.le)]
    have hgrad_le : ‖d_m‖ ≤ L_m * ‖P_m' - P_m‖ := by
      rw [hnorm_step, ht_eq, exactQuadLineSearchStep_apply,
        show L_m * (‖d_m‖ ^ 2 / q * ‖d_m‖) = ‖d_m‖ * (L_m * ‖d_m‖ ^ 2 / q) by ring]
      exact le_mul_of_one_le_right (norm_nonneg _) ((one_le_div hq_pos).mpr hq_hi)
    refine ⟨?_, hgrad_le⟩
    rw [hexp, ht_eq]
    simpa only [P_m', t_m, ht_eq, show 2 * w_min / 2 = w_min by ring] using hdec

/-- Exact line-search sufficient decrease and gradient bound for the `GenASD` $P_n$ step. -/
theorem genASDStepRight_decrease {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β w_min : ℝ} (hβ : 0 ≤ β)
    (hw_pos : 0 < w_min) (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : W.IsHermitian)
    (hw_psd : (W - w_min • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef) :
    let d_n := gradPn A b β P_m P_n W
    let t_n := genASDStepRight A b β P_m P_n W d_n
    let P_n' := P_n - t_n • d_n
    let L_n := 2 * ‖W‖ + β * matOpNorm A ^ 2 * ‖P_m‖ ^ 2
    w_min * ‖P_n' - P_n‖ ^ 2 ≤
      rectNoiseObj g A b β P_m P_n W - rectNoiseObj g A b β P_m P_n' W ∧
      ‖d_n‖ ≤ L_n * ‖P_n' - P_n‖ := by
  have h := genASDStepLeft_decrease g (A.comp transposeCLM) b hβ hw_pos P_n P_m hW hw_psd
  dsimp only at h ⊢
  rw [← gradPn_eq_gradPm_transpose, ← genASDStepRight_eq_left_transpose,
    ← rectNoiseObj_comm_transpose, ← rectNoiseObj_comm_transpose,
    matOpNorm_comp_transpose A] at h
  exact h

end Papers.arxiv_2006_07702
