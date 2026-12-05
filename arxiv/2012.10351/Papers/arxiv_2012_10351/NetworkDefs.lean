module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oxana A. Manita, Mark A. Peletier, Jacobus
   W. Portegies, Jaron Sanders, Albert Senen-Cerda, "Universal Approximation in Dropout Neural
   Networks", arXiv:2012.10351 (v1), https://arxiv.org/abs/2012.10351. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Feedforward Neural Networks and Dropout Network Classes

Core definitions for feedforward neural networks, elementwise Hadamard operations, Frobenius
matrix bounds, bridges to `ShallowNetwork.Params`, and the abstract dropout neural network classes
$\mathsf{DDNN}$ closed under linear, independent combinations.

## Main declarations

* `vecHadamard`, `indicatorVec`, `IsBinaryVec`: elementwise vector multiplication and $\{0,1\}^n$
  indicator vectors.
* `applyActivation`, `matVecMul`, `matDiv`, `relu`: elementwise activation application, Euclidean
  matrix-vector multiplication with Frobenius norm bound, entrywise matrix division, and ReLU.
* `FeedforwardNet`, `FeedforwardNet.evalLayer`, `FeedforwardNet.evalPrefix`, `FeedforwardNet.eval`,
  `FeedforwardNet.ofShallowParams`: multi-layer feedforward neural networks with continuous
  activations and bridge to `ShallowNetwork.eval`.
* `DropoutNet`, `DropoutNet.indepLinearComb`, `DDNNClass`: random dropout neural networks and
  classes closed under linear, independent combinations.

## Source correspondence

* `UADNNs.tex`:
  - Section 1.3 (`\label{sec:intro:Rand-Approx}`): `DropoutNet`, `DDNNClass`, `indepLinearComb`.
  - Section 2.1 (`\label{sec:neural-networks}`): `FeedforwardNet`, `evalLayer`, `eval`.
  - Section 2.2 (`\label{sec:dropout_neural_networks}`): Hadamard filtering `vecHadamard`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2012_10351

/-! ### Elementwise Vector and Matrix Operations -/

section HadamardOps

/-- Elementwise (Hadamard) product of two vectors in `Fin n → ℝ`. -/
def vecHadamard {n : ℕ} (w f : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ w i * f i

/-- Definitional equation for `vecHadamard`. -/
theorem vecHadamard_def {n : ℕ} (w f : Fin n → ℝ) :
    vecHadamard w f = fun i ↦ w i * f i := rfl

@[simp]
theorem vecHadamard_apply {n : ℕ} (w f : Fin n → ℝ) (i : Fin n) :
    vecHadamard w f i = w i * f i := rfl

@[simp]
theorem vecHadamard_one_right {n : ℕ} (w : Fin n → ℝ) : vecHadamard w 1 = w := by
  ext i; simp [vecHadamard_apply]

@[simp]
theorem vecHadamard_one_left {n : ℕ} (f : Fin n → ℝ) : vecHadamard 1 f = f := by
  ext i; simp [vecHadamard_apply]

@[simp]
theorem vecHadamard_zero_right {n : ℕ} (w : Fin n → ℝ) : vecHadamard w 0 = 0 := by
  ext i; simp [vecHadamard_apply]

@[simp]
theorem vecHadamard_zero_left {n : ℕ} (f : Fin n → ℝ) : vecHadamard 0 f = 0 := by
  ext i; simp [vecHadamard_apply]

theorem vecHadamard_comm {n : ℕ} (w f : Fin n → ℝ) :
    vecHadamard w f = vecHadamard f w := by
  ext i; exact mul_comm (w i) (f i)

theorem vecHadamard_assoc {n : ℕ} (u v w : Fin n → ℝ) :
    vecHadamard (vecHadamard u v) w = vecHadamard u (vecHadamard v w) := by
  ext i; exact mul_assoc (u i) (v i) (w i)

/-- Indicator vector `1_U ∈ {0,1}^n` associated to `U : Finset (Fin n)`. -/
def indicatorVec {n : ℕ} (U : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ U then 1 else 0

/-- Definitional equation for `indicatorVec`. -/
theorem indicatorVec_def {n : ℕ} (U : Finset (Fin n)) :
    indicatorVec U = fun i ↦ if i ∈ U then (1 : ℝ) else 0 := rfl

@[simp]
theorem indicatorVec_apply {n : ℕ} (U : Finset (Fin n)) (i : Fin n) :
    indicatorVec U i = if i ∈ U then 1 else 0 := rfl

@[simp]
theorem indicatorVec_univ (n : ℕ) :
    indicatorVec (Finset.univ : Finset (Fin n)) = 1 := by
  ext i; simp [indicatorVec_apply]

@[simp]
theorem indicatorVec_empty (n : ℕ) :
    indicatorVec (∅ : Finset (Fin n)) = 0 := by
  ext i; simp [indicatorVec_apply]

@[simp]
theorem vecHadamard_indicatorVec_inter {n : ℕ} (U V : Finset (Fin n)) :
    vecHadamard (indicatorVec U) (indicatorVec V) = indicatorVec (U ∩ V) := by
  ext i
  by_cases hU : i ∈ U <;> by_cases hV : i ∈ V <;> simp [hU, hV]

/-- Predicate expressing that `f : Fin n → ℝ` takes values in `{0, 1}`. -/
def IsBinaryVec {n : ℕ} (f : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, f i = 0 ∨ f i = 1

/-- Definitional characterization of `IsBinaryVec`. -/
theorem isBinaryVec_iff {n : ℕ} (f : Fin n → ℝ) :
    IsBinaryVec f ↔ ∀ i : Fin n, f i = 0 ∨ f i = 1 := Iff.rfl

theorem isBinaryVec_indicatorVec {n : ℕ} (U : Finset (Fin n)) :
    IsBinaryVec (indicatorVec U) := by
  intro i; by_cases hi : i ∈ U <;> simp [hi]

theorem isBinaryVec_one (n : ℕ) : IsBinaryVec (1 : Fin n → ℝ) :=
  fun _ ↦ Or.inr rfl

theorem isBinaryVec_append {m n : ℕ} {f : Fin m → ℝ} {g : Fin n → ℝ}
    (hf : IsBinaryVec f) (hg : IsBinaryVec g) : IsBinaryVec (Fin.append f g) := by
  intro k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simpa [Fin.append_left] using hf i
  · simpa [Fin.append_right] using hg j

/-- Support subset corresponding to a `{0, 1}`-valued vector `f : Fin n → ℝ`. -/
noncomputable def binarySupport {n : ℕ} (f : Fin n → ℝ) : Finset (Fin n) :=
  let _ := Classical.decEq ℝ
  Finset.univ.filter fun i ↦ f i = 1

@[simp]
theorem indicatorVec_binarySupport {n : ℕ} {f : Fin n → ℝ} (hf : IsBinaryVec f) :
    indicatorVec (binarySupport f) = f := by
  let _ := Classical.decEq ℝ
  ext i
  rcases hf i with hi | hi <;> simp [binarySupport, hi]

theorem indicatorVec_injective (n : ℕ) :
    Function.Injective (indicatorVec : Finset (Fin n) → (Fin n → ℝ)) := by
  intro U V h
  ext i
  have hi := congrFun h i
  by_cases hU : i ∈ U <;> by_cases hV : i ∈ V <;> simp_all [indicatorVec_apply]

end HadamardOps

/-! ### Euclidean Activation, Matrix-Vector Product, Entrywise Division, and ReLU -/

section EuclideanMatrixOps

/-- Apply scalar activation `σ : ℝ → ℝ` elementwise on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def applyActivation (σ : ℝ → ℝ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ σ (x.ofLp i))

/-- Definitional equation for `applyActivation`. -/
theorem applyActivation_def (σ : ℝ → ℝ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    applyActivation σ x = WithLp.toLp 2 (fun i ↦ σ (x.ofLp i)) := rfl

@[simp]
theorem applyActivation_apply (σ : ℝ → ℝ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (applyActivation σ x).ofLp i = σ (x.ofLp i) := rfl

@[simp]
theorem applyActivation_id {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    applyActivation id x = x := by
  ext i; rfl

theorem continuous_applyActivation {σ : ℝ → ℝ} (hσ : Continuous σ) (m : ℕ) :
    Continuous (applyActivation σ (m := m)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ hσ.comp ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i))

/-- Matrix-vector multiplication on `EuclideanSpace`. -/
noncomputable def matVecMul {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (W *ᵥ x.ofLp)

/-- Definitional equation for `matVecMul`. -/
theorem matVecMul_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matVecMul W x = WithLp.toLp 2 (W *ᵥ x.ofLp) := rfl

@[simp]
theorem matVecMul_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (r : Fin m) :
    (matVecMul W x).ofLp r = ∑ c : Fin n, W r c * x.ofLp c := by
  simp [matVecMul_def, Matrix.mulVec, dotProduct]

@[simp]
theorem matVecMul_one {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    matVecMul (1 : Matrix (Fin m) (Fin m) ℝ) x = x := by
  ext r; simp [matVecMul_def]

@[simp]
theorem matVecMul_zero_matrix {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matVecMul (0 : Matrix (Fin m) (Fin n) ℝ) x = 0 := by
  ext r; simp [matVecMul_def]

@[simp]
theorem matVecMul_zero_vec {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matVecMul W 0 = 0 := by
  ext r; simp [matVecMul_def]

theorem matVecMul_add {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matVecMul W (x + y) = matVecMul W x + matVecMul W y := by
  ext r; simp [matVecMul_apply, mul_add, Finset.sum_add_distrib]

theorem matVecMul_sub {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matVecMul W (x - y) = matVecMul W x - matVecMul W y := by
  ext r; simp [matVecMul_apply, mul_sub, Finset.sum_sub_distrib]

theorem matVecMul_smul {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matVecMul W (a • x) = a • matVecMul W x := by
  ext r; simp [matVecMul_apply, mul_left_comm, Finset.mul_sum]

theorem add_matVecMul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matVecMul (A + B) x = matVecMul A x + matVecMul B x := by
  ext r; simp [matVecMul_apply, add_mul, Finset.sum_add_distrib]

theorem sub_matVecMul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matVecMul (A - B) x = matVecMul A x - matVecMul B x := by
  ext r; simp [matVecMul_apply, sub_mul, Finset.sum_sub_distrib]

theorem smul_matVecMul {m n : ℕ} (a : ℝ) (W : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matVecMul (a • W) x = a • matVecMul W x := by
  ext r; simp [matVecMul_apply, mul_assoc, Finset.mul_sum]

theorem continuous_matVecMul {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (matVecMul W) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp ?_
  refine continuous_pi fun r ↦ ?_
  change Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ c : Fin n, W r c * x.ofLp c)
  fun_prop

theorem continuous_matVecMul_uncurry (m n : ℕ) :
    Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      matVecMul p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp ?_
  refine continuous_pi fun r ↦ ?_
  change Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
    ∑ c : Fin n, p.1 r c * p.2.ofLp c)
  fun_prop

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius

/-- Cauchy–Schwarz bound for Euclidean matrix-vector multiplication using the Frobenius
(Hilbert–Schmidt) norm. -/
theorem norm_matVecMul_le_frobenius {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖matVecMul W x‖ ≤ ‖W‖ * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [mul_pow]
  have hL : ‖matVecMul W x‖ ^ 2 = ∑ r : Fin m, (∑ c : Fin n, W r c * x.ofLp c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hW : ‖W‖ ^ 2 = ∑ r : Fin m, ∑ c : Fin n, (W r c) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    · simp [Real.norm_eq_abs, sq_abs]
    · exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
  have hx : ‖x‖ ^ 2 = ∑ c : Fin n, (x.ofLp c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun c _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hL, hW, hx, Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W r) x.ofLp

/-- Bound on the Frobenius norm of a Hadamard product `W ⊙ F` when `|F r c| ≤ M`. -/
theorem frobenius_norm_hadamard_le {m n : ℕ} (W F : Matrix (Fin m) (Fin n) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hF : ∀ r c, |F r c| ≤ M) :
    ‖W ⊙ F‖ ≤ M * ‖W‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)), mul_pow]
  have h1 : ‖W ⊙ F‖ ^ 2 = ∑ r : Fin m, ∑ c : Fin n, (W r c * F r c) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    · simp [Real.norm_eq_abs, mul_pow, sq_abs]
    · exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
  have h2 : ‖W‖ ^ 2 = ∑ r : Fin m, ∑ c : Fin n, (W r c) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    · simp [Real.norm_eq_abs, sq_abs]
    · exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [mul_pow, mul_comm (M ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← sq_abs (F r c)]
  exact sq_le_sq' (by linarith [abs_nonneg (F r c), hF r c]) (hF r c)

end FrobeniusBounds

/-- Entrywise (Hadamard) matrix division `W ÷ E`. -/
noncomputable def matDiv {m n : ℕ} (W E : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r c ↦ W r c / E r c

/-- Definitional equation for `matDiv`. -/
theorem matDiv_def {m n : ℕ} (W E : Matrix (Fin m) (Fin n) ℝ) :
    matDiv W E = Matrix.of fun r c ↦ W r c / E r c := rfl

@[simp]
theorem matDiv_apply {m n : ℕ} (W E : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) (c : Fin n) :
    matDiv W E r c = W r c / E r c := rfl

@[simp]
theorem matDiv_hadamard_cancel {m n : ℕ} (W E : Matrix (Fin m) (Fin n) ℝ)
    (hE : ∀ r c, E r c ≠ 0) :
    matDiv W E ⊙ E = W := by
  ext r c
  simp [matDiv_apply, div_mul_cancel₀ _ (hE r c)]

/-- Standard Rectified Linear Unit activation `ReLU(t) = max 0 t`. -/
def relu (t : ℝ) : ℝ := max 0 t

/-- Definitional equation for `relu`. -/
theorem relu_def (t : ℝ) : relu t = max 0 t := rfl

@[simp]
theorem relu_zero : relu 0 = 0 := max_self 0

theorem relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_left 0 t

theorem relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t := max_eq_right ht

theorem relu_of_nonpos {t : ℝ} (ht : t ≤ 0) : relu t = 0 := max_eq_left ht

theorem continuous_relu : Continuous relu := continuous_const.max continuous_id

theorem relu_not_polynomial (p : Polynomial ℝ) : relu ≠ p.eval := by
  intro heq
  by_cases hne : p - Polynomial.X = 0
  · have hp : p = Polynomial.X := sub_eq_zero.mp hne
    have hneg := congrFun heq (-1)
    rw [hp, Polynomial.eval_X, relu_of_nonpos (by norm_num)] at hneg
    norm_num at hneg
  · have hsub : Set.Ioo (0 : ℝ) 1 ⊆ ((p - Polynomial.X).roots.toFinset : Set ℝ) := by
      intro t ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X,
        ← congrFun heq t, relu_of_nonneg ht.1.le, sub_self]
    exact (Set.Ioo_infinite zero_lt_one).mono hsub (Finset.finite_toSet _)

end EuclideanMatrixOps

/-! ### Feedforward Neural Networks and Shallow Network Bridge -/

section FeedforwardNetworks

/-- A feedforward neural network $\Psi : \mathbb{R}^d \times \mathbb{R}^n \to \mathbb{R}$
with $L \ge 1$ layers, layer widths `dims`, continuous activation functions `σ`, weight matrices
`W`, and bias vectors `b`. -/
structure FeedforwardNet (d : ℕ) where
  /-- Number of layers `L ≥ 1` (so there are `L - 1` hidden layers). -/
  L : ℕ
  /-- Positivity of the number of layers. -/
  hL : 0 < L
  /-- Dimension of each layer from `0` (input) to `L` (output). -/
  dims : Fin (L + 1) → ℕ
  /-- Input dimension equals `d`. -/
  h_in : dims 0 = d
  /-- Output dimension equals `1`. -/
  h_out : dims ⟨L, Nat.lt_succ_self L⟩ = 1
  /-- Activation functions for layers `j = 1, ..., L`. -/
  σ : (j : Fin L) → ℝ → ℝ
  /-- Continuity of every layer activation function. -/
  hσ : ∀ j : Fin L, Continuous (σ j)
  /-- Weight matrix `W^{(j+1)}` of size `d_{j+1} × d_j`. -/
  W : (j : Fin L) → Matrix (Fin (dims j.succ)) (Fin (dims j.castSucc)) ℝ
  /-- Bias vector `b^{(j+1)}` in `ℝ^{d_{j+1}}`. -/
  b : (j : Fin L) → EuclideanSpace ℝ (Fin (dims j.succ))

namespace FeedforwardNet

/-- Single-layer evaluation map $\Psi_{j+1}(x, (W^{(j+1)}, b^{(j+1)})) =
\sigma_{j+1}(W^{(j+1)} x + b^{(j+1)})$. -/
noncomputable def evalLayer {d : ℕ} (net : FeedforwardNet d) (j : Fin net.L)
    (x : EuclideanSpace ℝ (Fin (net.dims j.castSucc))) :
    EuclideanSpace ℝ (Fin (net.dims j.succ)) :=
  applyActivation (net.σ j) (matVecMul (net.W j) x + net.b j)

/-- Definitional equation for `FeedforwardNet.evalLayer`. -/
theorem evalLayer_def {d : ℕ} (net : FeedforwardNet d) (j : Fin net.L)
    (x : EuclideanSpace ℝ (Fin (net.dims j.castSucc))) :
    net.evalLayer j x = applyActivation (net.σ j) (matVecMul (net.W j) x + net.b j) := rfl

theorem continuous_evalLayer {d : ℕ} (net : FeedforwardNet d) (j : Fin net.L) :
    Continuous (net.evalLayer j) :=
  (continuous_applyActivation (net.hσ j) _).comp
    ((continuous_matVecMul _).add continuous_const)

/-- Composition of the first `k` layers of `net` (`0 ≤ k ≤ net.L`), taking inputs in
`EuclideanSpace ℝ (Fin d)` to `EuclideanSpace ℝ (Fin (net.dims ⟨k, _⟩))`. -/
noncomputable def evalPrefix {d : ℕ} (net : FeedforwardNet d) :
    (k : ℕ) → (hk : k ≤ net.L) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin (net.dims ⟨k, Nat.lt_succ_of_le hk⟩))
  | 0, _, x => WithLp.toLp 2 (fun i : Fin (net.dims 0) ↦ x.ofLp (Fin.cast net.h_in i))
  | k + 1, hk, x =>
    let prev := evalPrefix net k (Nat.le_of_succ_le hk) x
    net.evalLayer ⟨k, hk⟩ prev

@[simp]
theorem evalPrefix_zero {d : ℕ} (net : FeedforwardNet d) (x : EuclideanSpace ℝ (Fin d)) :
    net.evalPrefix 0 (Nat.zero_le net.L) x =
      WithLp.toLp 2 (fun i : Fin (net.dims 0) ↦ x.ofLp (Fin.cast net.h_in i)) := rfl

theorem evalPrefix_succ {d : ℕ} (net : FeedforwardNet d) (k : ℕ) (hk : k + 1 ≤ net.L)
    (x : EuclideanSpace ℝ (Fin d)) :
    net.evalPrefix (k + 1) hk x =
      net.evalLayer ⟨k, hk⟩ (net.evalPrefix k (Nat.le_of_succ_le hk) x) := rfl

theorem continuous_evalPrefix {d : ℕ} (net : FeedforwardNet d) :
    ∀ (k : ℕ) (hk : k ≤ net.L), Continuous (net.evalPrefix k hk)
  | 0, _ => by
    have heq : net.evalPrefix 0 (Nat.zero_le net.L) =
        fun x ↦ WithLp.toLp 2 (fun i : Fin (net.dims 0) ↦ x.ofLp (Fin.cast net.h_in i)) := rfl
    rw [heq]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (Fin.cast net.h_in i)
  | k + 1, hk =>
    (net.continuous_evalLayer ⟨k, hk⟩).comp
      (continuous_evalPrefix net k (Nat.le_of_succ_le hk))

/-- Real-valued scalar output of `net` on `x ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def eval {d : ℕ} (net : FeedforwardNet d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (net.evalPrefix net.L le_rfl x).ofLp ⟨0, by rw [net.h_out]; exact zero_lt_one⟩

/-- Definitional equation for `FeedforwardNet.eval`. -/
theorem eval_def {d : ℕ} (net : FeedforwardNet d) (x : EuclideanSpace ℝ (Fin d)) :
    net.eval x =
      (net.evalPrefix net.L le_rfl x).ofLp ⟨0, by rw [net.h_out]; exact zero_lt_one⟩ := rfl

theorem continuous_eval {d : ℕ} (net : FeedforwardNet d) : Continuous net.eval :=
  (PiLp.continuous_apply 2 _ _).comp (net.continuous_evalPrefix net.L le_rfl)

/-- Realize a width-`N` shallow network `ShallowNetwork.Params d N` with continuous activation `σ`
as a 2-layer (`L = 2`, 1 hidden layer) `FeedforwardNet d` with hidden activation `σ` and linear
output activation `id`. -/
noncomputable def ofShallowParams {d N : ℕ} (σ : ℝ → ℝ) (hσ : Continuous σ)
    (P : ShallowNetwork.Params d N) : FeedforwardNet d where
  L := 2
  hL := by decide
  dims j := match j.1 with
    | 0 => d
    | 1 => N
    | _ => 1
  h_in := rfl
  h_out := rfl
  σ
    | ⟨0, _⟩ => σ
    | ⟨1, _⟩ => id
  hσ j := by
    rcases j with ⟨_ | _ | j, hj⟩
    · exact hσ
    · exact continuous_id
    · omega
  W
    | ⟨0, _⟩ => Matrix.of fun i k ↦ (P.dirs i).ofLp k
    | ⟨1, _⟩ => Matrix.of fun _ i ↦ P.weights i
  b
    | ⟨0, _⟩ => WithLp.toLp 2 P.biases
    | ⟨1, _⟩ => 0

/-- Evaluation of `FeedforwardNet.ofShallowParams σ hσ P` coincides with
`ShallowNetwork.eval σ P`. -/
theorem eval_ofShallowParams {d N : ℕ} (σ : ℝ → ℝ) (hσ : Continuous σ)
    (P : ShallowNetwork.Params d N) (x : EuclideanSpace ℝ (Fin d)) :
    (ofShallowParams σ hσ P).eval x = ShallowNetwork.eval σ P x := by
  have h_unfold : (ofShallowParams σ hσ P).eval x =
      (applyActivation id
        (matVecMul (Matrix.of fun (_ : Fin 1) (i : Fin N) ↦ P.weights i)
          (applyActivation σ
            (matVecMul (Matrix.of fun (i : Fin N) (k : Fin d) ↦ (P.dirs i).ofLp k)
              (WithLp.toLp 2 (fun i : Fin d ↦ x.ofLp (Fin.cast rfl i))) +
              WithLp.toLp 2 P.biases)) + 0)).ofLp ⟨0, Nat.zero_lt_one⟩ := rfl
  rw [h_unfold]
  simp only [applyActivation_apply, id_eq, PiLp.add_apply, add_zero,
    matVecMul_apply, Matrix.of_apply]
  rw [ShallowNetwork.eval_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ShallowNetwork.ridgeAtom_def]
  have hdot : (∑ k : Fin d, (P.dirs i).ofLp k * x.ofLp (Fin.cast rfl k)) = ⟪P.dirs i, x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  rw [hdot]

end FeedforwardNet

end FeedforwardNetworks

/-! ### Abstract Dropout Neural Networks and Classes `DDNN` -/

section DropoutClasses

/-- A random dropout neural network `(n, Ψ, f)` over a seminormed function space `F` of maps
`EuclideanSpace ℝ (Fin d) → ℝ`: a parameterized function `Ψ : ℝ^d × ℝ^n → ℝ` taking values in `F`,
together with a `{0,1}^n`-valued random vector `f` on a probability space `(Ω, P)` satisfying
`P[f = 1] > 0`. -/
structure DropoutNet (d : ℕ) (F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) where
  /-- Parameter dimension `n`. -/
  n : ℕ
  /-- Parameterized network function `Ψ(x, w)`. -/
  Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ
  /-- Every parameter choice yields a function in `F`. -/
  mem_F : ∀ w : Fin n → ℝ, (fun x ↦ Ψ x w) ∈ F
  /-- Underlying probability space `Ω`. -/
  Ω : Type
  /-- Measurable space structure on `Ω`. -/
  [mΩ : MeasurableSpace Ω]
  /-- Probability measure on `Ω`. -/
  P : Measure Ω
  /-- Proof that `P` is a probability measure. -/
  [hP : IsProbabilityMeasure P]
  /-- Filter random vector `f : Ω → (Fin n → ℝ)`. -/
  f : Ω → (Fin n → ℝ)
  /-- Measurability of `f`. -/
  hf_meas : Measurable f
  /-- `f` takes values in `{0, 1}^n`. -/
  hf_val : ∀ ω, IsBinaryVec (f ω)
  /-- Positive probability that all filter variables equal `1`. -/
  hf_pos : 0 < P {ω | f ω = 1}

scoped[Papers.arxiv_2012_10351] attribute [instance] DropoutNet.mΩ DropoutNet.hP

namespace DropoutNet

/-- Element of `F` obtained by evaluating `net.Ψ` at parameters `w`. -/
def toFunF {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (net : DropoutNet d F) (w : Fin net.n → ℝ) : F :=
  ⟨fun x ↦ net.Ψ x w, net.mem_F w⟩

@[simp]
theorem toFunF_apply {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (net : DropoutNet d F) (w : Fin net.n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (net.toFunF w : EuclideanSpace ℝ (Fin d) → ℝ) x = net.Ψ x w := rfl

/-- Random filtered evaluation `ω ↦ net.toFunF (vecHadamard w (net.f ω))` in `F`. -/
def evalRandom {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (net : DropoutNet d F) (w : Fin net.n → ℝ) (ω : net.Ω) : F :=
  net.toFunF (vecHadamard w (net.f ω))

@[simp]
theorem evalRandom_apply {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (net : DropoutNet d F) (w : Fin net.n → ℝ) (ω : net.Ω) (x : EuclideanSpace ℝ (Fin d)) :
    (net.evalRandom w ω : EuclideanSpace ℝ (Fin d) → ℝ) x =
      net.Ψ x (vecHadamard w (net.f ω)) := rfl

/-- Linear, independent combination `a Φ + b Ψ` of two dropout neural networks on the product
probability space `net₁.Ω × net₂.Ω`. -/
noncomputable def indepLinearComb {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (a b : ℝ) (net₁ net₂ : DropoutNet d F) : DropoutNet d F where
  n := net₁.n + net₂.n
  Ψ x w := a * net₁.Ψ x (fun i ↦ w (Fin.castAdd net₂.n i)) +
    b * net₂.Ψ x (fun j ↦ w (Fin.natAdd net₁.n j))
  mem_F w :=
    F.add_mem (F.smul_mem a (net₁.mem_F _)) (F.smul_mem b (net₂.mem_F _))
  Ω := net₁.Ω × net₂.Ω
  P := net₁.P.prod net₂.P
  f ω := Fin.append (net₁.f ω.1) (net₂.f ω.2)
  hf_meas := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Fin.append_left]
      exact (measurable_pi_apply i).comp (net₁.hf_meas.comp measurable_fst)
    · simp only [Fin.append_right]
      exact (measurable_pi_apply j).comp (net₂.hf_meas.comp measurable_snd)
  hf_val ω := isBinaryVec_append (net₁.hf_val ω.1) (net₂.hf_val ω.2)
  hf_pos := by
    have heq : {ω : net₁.Ω × net₂.Ω | Fin.append (net₁.f ω.1) (net₂.f ω.2) = 1} =
        {ω₁ | net₁.f ω₁ = 1} ×ˢ {ω₂ | net₂.f ω₂ = 1} := by
      ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_prod]
      constructor
      · intro h
        refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
        · have := congrFun h (Fin.castAdd net₂.n i)
          simpa [Fin.append_left] using this
        · have := congrFun h (Fin.natAdd net₁.n j)
          simpa [Fin.append_right] using this
      · rintro ⟨h1, h2⟩
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · simpa [Fin.append_left] using congrFun h1 i
        · simpa [Fin.append_right] using congrFun h2 j
    rw [heq, Measure.prod_prod]
    exact ENNReal.mul_pos net₁.hf_pos.ne' net₂.hf_pos.ne'

@[simp]
theorem indepLinearComb_n {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (a b : ℝ) (net₁ net₂ : DropoutNet d F) :
    (indepLinearComb a b net₁ net₂).n = net₁.n + net₂.n := rfl

@[simp]
theorem indepLinearComb_eval {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (a b : ℝ) (net₁ net₂ : DropoutNet d F) (x : EuclideanSpace ℝ (Fin d))
    (w : Fin (net₁.n + net₂.n) → ℝ) :
    (indepLinearComb a b net₁ net₂).Ψ x w =
      a * net₁.Ψ x (fun i ↦ w (Fin.castAdd net₂.n i)) +
        b * net₂.Ψ x (fun j ↦ w (Fin.natAdd net₁.n j)) := rfl

@[simp]
theorem indepLinearComb_f {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (a b : ℝ) (net₁ net₂ : DropoutNet d F) (ω : net₁.Ω × net₂.Ω) :
    (indepLinearComb a b net₁ net₂).f ω = Fin.append (net₁.f ω.1) (net₂.f ω.2) := rfl

end DropoutNet

/-- A class $\mathsf{DDNN}$ of random dropout neural networks closed under linear, independent
combinations. -/
structure DDNNClass (d : ℕ) (F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) where
  /-- Membership predicate for dropout networks in the class. -/
  mem : DropoutNet d F → Prop
  /-- Closure under linear, independent combinations `a Φ + b Ψ`. -/
  indepLinearComb_mem :
    ∀ {a b : ℝ} {net₁ net₂ : DropoutNet d F},
      mem net₁ → mem net₂ → mem (DropoutNet.indepLinearComb a b net₁ net₂)

end DropoutClasses

end Papers.arxiv_2012_10351
