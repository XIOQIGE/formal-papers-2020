module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Jiani Wang, Liwei Zhang,
   "Majorized Semi-proximal Alternating Coordinate Method for Nonsmooth Convex-Concave Minimax
   Optimization", arXiv:2012.11502 (v1), https://arxiv.org/abs/2012.11502. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Hessian

/-!
# Quadratic Semi-Proximal Regularization and Composite Convex Minimization

Operator quadratic forms, positive-definite continuous linear endomorphisms, Rayleigh spectral
bounds, convexity of second-order lower-minorized Taylor remainders, and unique attainment together
with strong quadratic descent inequalities for smooth and nonsmooth composite semi-proximal
subproblems on real Hilbert spaces.

## Main declarations

* Operator quadratic forms and positive-definite operators: `opQuadForm`,
  `inner_op_three_point_of_isSymmetric`, `metricNorm_sq_eq_opQuadForm`, `IsPosDefOp`,
  `IsPosDefOp.smul_add_of_isPositive`, `IsPosDefOp.add_smul_of_isPositive`,
  `isPosDefOp_iff_exists_pos_le`, `IsPosDefOp.toContinuousLinearEquiv`,
  `exists_semiProximal_witness`.
* Rayleigh quotient bounds: `rayleighMin`, `rayleighMax`, `rayleighMin_mul_norm_sq_le`,
  `opQuadForm_le_rayleighMax_mul_norm_sq`, `IsPosDefOp.rayleighMin_pos`,
  `IsPosDefOp.isMetricOperator`.
* Second-order Taylor remainder convexity: `majorizedRemainder`, `convexOn_majorizedRemainder`,
  `majorizedRemainder_nonneg`.
* Smooth semi-proximal minimization: `smoothProxObj`, `smoothProxMin`,
  `existsUnique_isMinOn_smoothProxObj`, `gradient_eq_zero_of_eq_smoothProxMin`,
  `smoothProxMin_ineq`.
* Composite semi-proximal minimization and linear-quadratic specialization: `compositeProxObj`,
  `compositeProxMin`, `existsUnique_isMinOn_compositeProxObj`,
  `neg_gradient_add_mem_subdifferential_iff_eq_compositeProxMin`, `compositeProxMin_ineq`,
  `compositeProxMin_toReal_ineq`, `linearQuadFun`, `linearQuadProxMin`, `linearQuadProxMin_ineq`,
  `linearQuadProxMin_toReal_ineq`.

## Source correspondence

Read against `Majorized-spADM-minmax-Dec22.tex`
(`arXiv:2012.11502v1`, `\label{Sec2}`):

* Weighted operator quadratic notation and positive-definite spectral comparison (`\label{Sec2}`,
  `\label{cond-2}`): `opQuadForm`, `IsPosDefOp`, `rayleighMin`, `rayleighMax`,
  `IsPosDefOp.isMetricOperator`.
* `\label{d-convex}`, `\label{eq:2.1}`: `majorizedRemainder`, `convexOn_majorizedRemainder`.
* `\label{prox-lem}`, `\label{eq:2.2}`: `smoothProxObj`, `existsUnique_isMinOn_smoothProxObj`,
  `smoothProxMin`, `gradient_eq_zero_of_eq_smoothProxMin`, `smoothProxMin_ineq`.
* `\label{prox-lem2}`, `\label{eq:composite}`, `\label{eq:2.4}`: `compositeProxObj`,
  `existsUnique_isMinOn_compositeProxObj`, `compositeProxMin`,
  `neg_gradient_add_mem_subdifferential_iff_eq_compositeProxMin`, `compositeProxMin_ineq`,
  `compositeProxMin_toReal_ineq`, `linearQuadFun`, `linearQuadProxMin`.

## Formalization notes

None (`convexOn_majorizedRemainder` generalizes `\label{d-convex}` to positive semidefinite Hessian
lower bounds `⟪S_f v, v⟫_ℝ ≤ ⟪fderiv ℝ (∇ f) z v, v⟫_ℝ` on arbitrary real Hilbert spaces).
-/

public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2012_11502

/-! ### Operator Quadratic Forms -/

section OpQuadForm
variable {Z W : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The quadratic form `z ↦ ⟪M z, z⟫_ℝ` of a continuous linear operator `M : Z →L[ℝ] Z`, modeling
`‖z‖²_M` without requiring `M` to be positive semidefinite. -/
@[expose] def opQuadForm (M : Z →L[ℝ] Z) (z : Z) : ℝ := ⟪M z, z⟫_ℝ
theorem opQuadForm_def (M : Z →L[ℝ] Z) (z : Z) : opQuadForm M z = ⟪M z, z⟫_ℝ := rfl
@[grind =] theorem opQuadForm_apply (M : Z →L[ℝ] Z) (z : Z) :
    opQuadForm M z = ⟪M z, z⟫_ℝ := rfl
/-- Evaluating `opQuadForm M` at `0` yields `0`. -/
theorem opQuadForm_zero_right (M : Z →L[ℝ] Z) : opQuadForm M 0 = 0 := by simp [opQuadForm_apply]
/-- The quadratic form of the zero operator vanishes identically. -/
theorem opQuadForm_zero_left (z : Z) : opQuadForm (0 : Z →L[ℝ] Z) z = 0 := by
  simp [opQuadForm_apply]
/-- Any operator quadratic form is even: `opQuadForm M (-z) = opQuadForm M z`. -/
theorem opQuadForm_neg_right (M : Z →L[ℝ] Z) (z : Z) : opQuadForm M (-z) = opQuadForm M z := by
  simp [opQuadForm_apply]
/-- Negating the operator negates its quadratic form. -/
theorem opQuadForm_neg_left (M : Z →L[ℝ] Z) (z : Z) : opQuadForm (-M) z = -opQuadForm M z := by
  simp [opQuadForm_apply]
/-- Operator addition distributes over `opQuadForm`. -/
theorem opQuadForm_add_left (M N : Z →L[ℝ] Z) (z : Z) :
    opQuadForm (M + N) z = opQuadForm M z + opQuadForm N z := by
  simp [opQuadForm_apply, inner_add_left]
/-- Operator subtraction distributes over `opQuadForm`. -/
theorem opQuadForm_sub_left (M N : Z →L[ℝ] Z) (z : Z) :
    opQuadForm (M - N) z = opQuadForm M z - opQuadForm N z := by
  simp [opQuadForm_apply, inner_sub_left]
/-- Scalar multiplication of the operator scales `opQuadForm` linearly. -/
theorem opQuadForm_smul_left (c : ℝ) (M : Z →L[ℝ] Z) (z : Z) :
    opQuadForm (c • M) z = c * opQuadForm M z := by
  simp [opQuadForm_apply, real_inner_smul_left]
/-- Scalar multiplication of the vector scales `opQuadForm` quadratically. -/
theorem opQuadForm_smul_right (M : Z →L[ℝ] Z) (c : ℝ) (z : Z) :
    opQuadForm M (c • z) = c ^ 2 * opQuadForm M z := by
  rw [opQuadForm_apply, opQuadForm_apply, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring
/-- The quadratic form of the identity operator is the squared norm. -/
theorem opQuadForm_id (z : Z) : opQuadForm (ContinuousLinearMap.id ℝ Z) z = ‖z‖ ^ 2 := by
  simp [opQuadForm_apply]
/-- On Hilbert spaces, the quadratic form of `M.adjoint.comp M` equals `‖M z‖ ^ 2`. -/
theorem opQuadForm_adjoint_comp_self [CompleteSpace Z] [CompleteSpace W]
    (M : Z →L[ℝ] W) (z : Z) : opQuadForm (M.adjoint.comp M) z = ‖M z‖ ^ 2 := by
  rw [opQuadForm_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]
/-- Operator-norm bound `|opQuadForm M z| ≤ ‖M‖ * ‖z‖ ^ 2`. -/
theorem abs_opQuadForm_le (M : Z →L[ℝ] Z) (z : Z) : |opQuadForm M z| ≤ ‖M‖ * ‖z‖ ^ 2 := by
  rw [opQuadForm_apply, sq, ← mul_assoc]
  exact (abs_real_inner_le_norm (M z) z).trans
    (mul_le_mul_of_nonneg_right (M.le_opNorm z) (norm_nonneg z))
/-- Polarization identity for `opQuadForm M (a + b)` when `M` is symmetric. -/
theorem opQuadForm_add_of_isSymmetric {M : Z →L[ℝ] Z} (hM : M.toLinearMap.IsSymmetric)
    (a b : Z) : opQuadForm M (a + b) = opQuadForm M a + 2 * ⟪M a, b⟫_ℝ + opQuadForm M b := by
  have hsym : ⟪M b, a⟫_ℝ = ⟪M a, b⟫_ℝ := (hM b a).trans (real_inner_comm (M a) b)
  rw [opQuadForm_apply, opQuadForm_apply, opQuadForm_apply, map_add, inner_add_left,
    inner_add_right, inner_add_right, hsym]; ring
/-- Polarization identity for `opQuadForm M (a - b)` when `M` is symmetric. -/
theorem opQuadForm_sub_of_isSymmetric {M : Z →L[ℝ] Z} (hM : M.toLinearMap.IsSymmetric)
    (a b : Z) : opQuadForm M (a - b) = opQuadForm M a - 2 * ⟪M a, b⟫_ℝ + opQuadForm M b := by
  simpa [sub_eq_add_neg, opQuadForm_neg_right] using opQuadForm_add_of_isSymmetric hM a (-b)
/-- Three-point identity for a symmetric operator `M`:
`2 * ⟪M (a - b), c - a⟫_ℝ = opQuadForm M (b - c) - opQuadForm M (a - c) - opQuadForm M (a - b)`. -/
theorem inner_op_three_point_of_isSymmetric {M : Z →L[ℝ] Z} (hM : M.toLinearMap.IsSymmetric)
    (a b c : Z) :
    2 * ⟪M (a - b), c - a⟫_ℝ =
      opQuadForm M (b - c) - opQuadForm M (a - c) - opQuadForm M (a - b) := by
  have hpol := opQuadForm_sub_of_isSymmetric hM (a - c) (a - b)
  rw [show (a - c) - (a - b) = b - c by abel] at hpol
  have hsym : ⟪M (a - c), a - b⟫_ℝ = -⟪M (a - b), c - a⟫_ℝ :=
    ((hM (a - c) (a - b)).trans (real_inner_comm (M (a - b)) (a - c))).trans
      (by rw [← neg_sub c a, inner_neg_right])
  linarith
/-- A positive continuous linear operator has nonnegative quadratic form everywhere. -/
theorem opQuadForm_nonneg_of_isPositive {M : Z →L[ℝ] Z} (hM : M.IsPositive) (z : Z) :
    0 ≤ opQuadForm M z := hM.inner_nonneg_left z
/-- For a positive operator `M`, the squared `M`-weighted norm coincides with `opQuadForm M z`. -/
theorem metricNorm_sq_eq_opQuadForm {M : Z →L[ℝ] Z} (hM : M.IsPositive) (z : Z) :
    MonotoneOperator.metricNorm M z ^ 2 = opQuadForm M z := by
  rw [MonotoneOperator.metricNorm_def, real_inner_comm, Real.sq_sqrt (hM.inner_nonneg_left z),
    opQuadForm_apply]
/-- Quadratic form of a block-diagonal product operator on `WithLp 2 (Z × W)`. -/
theorem opQuadForm_prodMetricOp (M₁ : Z →L[ℝ] Z) (M₂ : W →L[ℝ] W) (x : WithLp 2 (Z × W)) :
    opQuadForm (MonotoneOperator.prodMetricOp M₁ M₂) x =
      opQuadForm M₁ x.ofLp.1 + opQuadForm M₂ x.ofLp.2 := by
  simp [opQuadForm_apply, WithLp.prod_inner_apply]
end OpQuadForm

/-! ### Positive-Definite Operators and Rayleigh Quotients -/

section PosDefOp
variable {Z W : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A continuous linear operator `M : Z →L[ℝ] Z` is *positive definite* (`M ≻ 0`) if it is symmetric
and `0 < ⟪M z, z⟫_ℝ` for every nonzero `z : Z`. -/
@[expose] def IsPosDefOp (M : Z →L[ℝ] Z) : Prop :=
  M.toLinearMap.IsSymmetric ∧ ∀ z : Z, z ≠ 0 → 0 < ⟪M z, z⟫_ℝ
theorem isPosDefOp_def (M : Z →L[ℝ] Z) :
    IsPosDefOp M = (M.toLinearMap.IsSymmetric ∧ ∀ z : Z, z ≠ 0 → 0 < ⟪M z, z⟫_ℝ) := rfl
@[grind =] theorem isPosDefOp_iff {M : Z →L[ℝ] Z} :
    IsPosDefOp M ↔ M.toLinearMap.IsSymmetric ∧ ∀ z : Z, z ≠ 0 → 0 < ⟪M z, z⟫_ℝ := Iff.rfl
/-- Symmetry projection of `IsPosDefOp`. -/
theorem IsPosDefOp.isSymmetric {M : Z →L[ℝ] Z} (hM : IsPosDefOp M) : M.toLinearMap.IsSymmetric :=
  hM.1
/-- Strict positivity of `opQuadForm M z` at nonzero vectors. -/
theorem IsPosDefOp.opQuadForm_pos {M : Z →L[ℝ] Z} (hM : IsPosDefOp M) {z : Z} (hz : z ≠ 0) :
    0 < opQuadForm M z := hM.2 z hz
/-- Every positive-definite operator is positive semidefinite (`ContinuousLinearMap.IsPositive`). -/
theorem IsPosDefOp.isPositive {M : Z →L[ℝ] Z} (hM : IsPosDefOp M) : M.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]; refine ⟨hM.1, fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz; · simp
  exact (hM.2 z hz).le
/-- Nonnegativity of `opQuadForm M z` for positive-definite `M`. -/
theorem IsPosDefOp.opQuadForm_nonneg {M : Z →L[ℝ] Z} (hM : IsPosDefOp M) (z : Z) :
    0 ≤ opQuadForm M z := hM.isPositive.inner_nonneg_left z
/-- For positive-definite `M`, `opQuadForm M z = 0` if and only if `z = 0`. -/
theorem IsPosDefOp.opQuadForm_eq_zero_iff {M : Z →L[ℝ] Z} (hM : IsPosDefOp M) {z : Z} :
    opQuadForm M z = 0 ↔ z = 0 :=
  ⟨fun h0 ↦ by_contra fun hz ↦ (hM.opQuadForm_pos hz).ne' h0, fun h ↦ h ▸ opQuadForm_zero_right M⟩
/-- Every positive-definite operator has trivial kernel. -/
theorem IsPosDefOp.ker_eq_bot {M : Z →L[ℝ] Z} (hM : IsPosDefOp M) :
    LinearMap.ker M.toLinearMap = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun z hz ↦ by_contra fun hne ↦ ?_
  have hpos := hM.2 z hne; change M z = 0 at hz; rw [hz, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos
/-- The identity operator on any real inner product space is positive definite. -/
theorem isPosDefOp_id : IsPosDefOp (ContinuousLinearMap.id ℝ Z) :=
  ⟨fun _ _ ↦ rfl, fun _ hz ↦ by
    simpa [real_inner_self_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.mpr hz)⟩
/-- On a nontrivial real inner product space, the zero operator is not positive definite. -/
theorem not_isPosDefOp_zero [Nontrivial Z] : ¬ IsPosDefOp (0 : Z →L[ℝ] Z) := by
  rintro ⟨-, hpos⟩; obtain ⟨v, hv⟩ := exists_ne (0 : Z); simpa using hpos v hv
/-- Adding a positive semidefinite operator on the left preserves positive definiteness. -/
theorem IsPosDefOp.add_of_isPositive_left {S M : Z →L[ℝ] Z} (hS : S.IsPositive)
    (hM : IsPosDefOp M) : IsPosDefOp (S + M) :=
  ⟨hS.isSymmetric.add hM.isSymmetric, fun z hz ↦ by
    rw [add_apply, inner_add_left]
    exact add_pos_of_nonneg_of_pos (hS.inner_nonneg_left z) (hM.2 z hz)⟩
/-- Adding a positive semidefinite operator on the right preserves positive definiteness. -/
theorem IsPosDefOp.add_of_isPositive_right {M S : Z →L[ℝ] Z} (hM : IsPosDefOp M)
    (hS : S.IsPositive) : IsPosDefOp (M + S) :=
  ⟨hM.isSymmetric.add hS.isSymmetric, fun z hz ↦ by
    rw [add_apply, inner_add_left]
    exact add_pos_of_pos_of_nonneg (hM.2 z hz) (hS.inner_nonneg_left z)⟩
/-- Positive scalar multiplication preserves positive definiteness. -/
theorem IsPosDefOp.smul_of_pos {M : Z →L[ℝ] Z} (hM : IsPosDefOp M) {c : ℝ} (hc : 0 < c) :
    IsPosDefOp (c • M) :=
  ⟨(hM.isPositive.smul_of_nonneg hc.le).isSymmetric, fun z hz ↦ by
    rw [smul_apply, real_inner_smul_left]; exact mul_pos hc (hM.2 z hz)⟩
/-- Semi-proximal positive scaling (left): if `S ⪰ 0`, `T ⪰ 0`, `S + T ≻ 0`, and `0 < σ`, then
`σ • S + T ≻ 0`. -/
theorem IsPosDefOp.smul_add_of_isPositive {S T : Z →L[ℝ] Z} (hS : S.IsPositive)
    (hT : T.IsPositive) (hST : IsPosDefOp (S + T)) {σ : ℝ} (hσ : 0 < σ) :
    IsPosDefOp (σ • S + T) := by
  refine ⟨(hS.smul_of_nonneg hσ.le).isSymmetric.add hT.isSymmetric, fun z hz ↦ ?_⟩
  have hsum : 0 < ⟪S z, z⟫_ℝ + ⟪T z, z⟫_ℝ := by simpa [inner_add_left] using hST.2 z hz
  have hle : min σ 1 * (⟪S z, z⟫_ℝ + ⟪T z, z⟫_ℝ) ≤ σ * ⟪S z, z⟫_ℝ + ⟪T z, z⟫_ℝ := by
    nlinarith [min_le_left σ 1, min_le_right σ 1, hS.inner_nonneg_left z, hT.inner_nonneg_left z]
  rw [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
  exact (mul_pos (lt_min hσ zero_lt_one) hsum).trans_le hle
/-- Semi-proximal positive scaling (right): if `S ⪰ 0`, `T ⪰ 0`, `S + T ≻ 0`, and `0 < σ`, then
`T + σ • S ≻ 0`. -/
theorem IsPosDefOp.add_smul_of_isPositive {S T : Z →L[ℝ] Z} (hS : S.IsPositive)
    (hT : T.IsPositive) (hST : IsPosDefOp (S + T)) {σ : ℝ} (hσ : 0 < σ) :
    IsPosDefOp (T + σ • S) := add_comm (σ • S) T ▸ hST.smul_add_of_isPositive hS hT hσ
/-- Block-diagonal product of two positive-definite operators on `WithLp 2 (Z × W)`. -/
theorem IsPosDefOp.prodMetricOp {M₁ : Z →L[ℝ] Z} {M₂ : W →L[ℝ] W}
    (h₁ : IsPosDefOp M₁) (h₂ : IsPosDefOp M₂) :
    IsPosDefOp (MonotoneOperator.prodMetricOp M₁ M₂) := by
  refine ⟨fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · change ⟪MonotoneOperator.prodMetricOp M₁ M₂ x, y⟫_ℝ =
      ⟪x, MonotoneOperator.prodMetricOp M₁ M₂ y⟫_ℝ
    rw [MonotoneOperator.prodMetricOp_apply, MonotoneOperator.prodMetricOp_apply,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) (h₁.isSymmetric _ _) (h₂.isSymmetric _ _)
  · simp only [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply]
    have hne : x.ofLp.1 ≠ 0 ∨ x.ofLp.2 ≠ 0 := by
      by_contra! h0; exact hx ((WithLp.ofLp_injective 2) (Prod.ext h0.1 h0.2))
    rcases hne with h1 | h2
    · exact add_pos_of_pos_of_nonneg (h₁.2 _ h1) (h₂.opQuadForm_nonneg _)
    · exact add_pos_of_nonneg_of_pos (h₁.opQuadForm_nonneg _) (h₂.2 _ h2)
end PosDefOp

/-- Genuine semi-proximal witness on `WithLp 2 (Z × W)` for nontrivial `Z` and `W`: complementary
coordinate projections `T` and `S` are positive semidefinite and individually singular, while
`T + S` is positive definite. -/
theorem exists_semiProximal_witness (Z W : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [Nontrivial Z] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Nontrivial W] :
    ∃ T S : WithLp 2 (Z × W) →L[ℝ] WithLp 2 (Z × W),
      T.IsPositive ∧ ¬ IsPosDefOp T ∧ S.IsPositive ∧ ¬ IsPosDefOp S ∧ IsPosDefOp (T + S) := by
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : Z); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  let T := MonotoneOperator.prodMetricOp (.id ℝ Z) (0 : W →L[ℝ] W)
  let S := MonotoneOperator.prodMetricOp (0 : Z →L[ℝ] Z) (.id ℝ W)
  have hT_pos : T.IsPositive := (ContinuousLinearMap.isPositive_iff T).mpr
    ⟨fun x y ↦ by simp [T, WithLp.prod_inner_apply], fun x ↦ by simp [T, WithLp.prod_inner_apply]⟩
  have hS_pos : S.IsPositive := (ContinuousLinearMap.isPositive_iff S).mpr
    ⟨fun x y ↦ by simp [S, WithLp.prod_inner_apply], fun x ↦ by simp [S, WithLp.prod_inner_apply]⟩
  have hsum : T + S = MonotoneOperator.prodMetricOp (.id ℝ Z) (.id ℝ W) := by
    ext x; apply WithLp.ofLp_injective 2; simp [T, S]
  refine ⟨T, S, hT_pos, fun h ↦ ?_, hS_pos, fun h ↦ ?_, hsum ▸ isPosDefOp_id.prodMetricOp
    isPosDefOp_id⟩
  · have hne : WithLp.toLp 2 ((0 : Z), w₀) ≠ 0 := fun h0 ↦
      hw₀ (congrArg (fun p : WithLp 2 (Z × W) ↦ p.ofLp.2) h0)
    simpa [T, WithLp.prod_inner_apply] using h.2 _ hne
  · have hne : WithLp.toLp 2 (z₀, (0 : W)) ≠ 0 := fun h0 ↦
      hz₀ (congrArg (fun p : WithLp 2 (Z × W) ↦ p.ofLp.1) h0)
    simpa [S, WithLp.prod_inner_apply] using h.2 _ hne

section FiniteDimensionalPosDef
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- On a finite-dimensional real inner product space, `M` is positive definite if and only if `M`
is symmetric and coercive (`∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ opQuadForm M z`). -/
theorem isPosDefOp_iff_exists_pos_le {M : Z →L[ℝ] Z} :
    IsPosDefOp M ↔ M.toLinearMap.IsSymmetric ∧ ∃ c > 0, ∀ z : Z, c * ‖z‖ ^ 2 ≤ opQuadForm M z := by
  refine ⟨fun hM ↦ ?_, fun ⟨hsym, c, hc, hle⟩ ↦ ⟨hsym, fun z hz ↦
    (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hz))).trans_le (hle z)⟩⟩
  obtain ⟨c, hc, hle⟩ := hM.isPositive.toLinearMap.exists_pos_mul_norm_sq_le_re_inner hM.ker_eq_bot
  exact ⟨hM.isSymmetric, c, hc, fun z ↦ hle z⟩
/-- A positive-definite operator on a finite-dimensional real inner product space packaged as a
continuous linear equivalence `Z ≃L[ℝ] Z`. -/
@[expose] def IsPosDefOp.toContinuousLinearEquiv {M : Z →L[ℝ] Z} (hM : IsPosDefOp M) : Z ≃L[ℝ] Z :=
  ContinuousLinearEquiv.ofBijective M hM.ker_eq_bot
    (LinearMap.ker_eq_bot_iff_range_eq_top.mp hM.ker_eq_bot)
@[simp, grind =] theorem IsPosDefOp.toContinuousLinearEquiv_apply {M : Z →L[ℝ] Z}
    (hM : IsPosDefOp M) (z : Z) : hM.toContinuousLinearEquiv z = M z := rfl
@[simp] theorem IsPosDefOp.toContinuousLinearEquiv_symm_apply {M : Z →L[ℝ] Z} (hM : IsPosDefOp M)
    (z : Z) : hM.toContinuousLinearEquiv.symm (M z) = z :=
  hM.toContinuousLinearEquiv.symm_apply_apply z
@[simp] theorem IsPosDefOp.apply_toContinuousLinearEquiv_symm {M : Z →L[ℝ] Z} (hM : IsPosDefOp M)
    (z : Z) : M (hM.toContinuousLinearEquiv.symm z) = z :=
  hM.toContinuousLinearEquiv.apply_symm_apply z
end FiniteDimensionalPosDef

section RayleighBounds
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Infimum of the Rayleigh quotient `⟪M z, z⟫_ℝ / ‖z‖ ^ 2` over nonzero vectors `z : Z`. -/
@[expose] def rayleighMin (M : Z →L[ℝ] Z) : ℝ :=
  sInf ((fun z : Z ↦ ⟪M z, z⟫_ℝ / ‖z‖ ^ 2) '' {z : Z | z ≠ 0})
theorem rayleighMin_def (M : Z →L[ℝ] Z) :
    rayleighMin M = sInf ((fun z : Z ↦ ⟪M z, z⟫_ℝ / ‖z‖ ^ 2) '' {z : Z | z ≠ 0}) := rfl
/-- Supremum of the Rayleigh quotient `⟪M z, z⟫_ℝ / ‖z‖ ^ 2` over nonzero vectors `z : Z`. -/
@[expose] def rayleighMax (M : Z →L[ℝ] Z) : ℝ :=
  sSup ((fun z : Z ↦ ⟪M z, z⟫_ℝ / ‖z‖ ^ 2) '' {z : Z | z ≠ 0})
theorem rayleighMax_def (M : Z →L[ℝ] Z) :
    rayleighMax M = sSup ((fun z : Z ↦ ⟪M z, z⟫_ℝ / ‖z‖ ^ 2) '' {z : Z | z ≠ 0}) := rfl
private lemma bddBelow_rayleighImage (M : Z →L[ℝ] Z) :
    BddBelow ((fun z : Z ↦ ⟪M z, z⟫_ℝ / ‖z‖ ^ 2) '' {z : Z | z ≠ 0}) := by
  refine ⟨-‖M‖, ?_⟩; rintro _ ⟨z, hz, rfl⟩
  rw [le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]
  have h := neg_le_of_abs_le (abs_opQuadForm_le M z); rw [opQuadForm_apply, ← neg_mul] at h; exact h
private lemma bddAbove_rayleighImage (M : Z →L[ℝ] Z) :
    BddAbove ((fun z : Z ↦ ⟪M z, z⟫_ℝ / ‖z‖ ^ 2) '' {z : Z | z ≠ 0}) := by
  refine ⟨‖M‖, ?_⟩; rintro _ ⟨z, hz, rfl⟩
  rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]
  exact (le_abs_self _).trans (abs_opQuadForm_le M z)
/-- Lower Rayleigh inequality `rayleighMin M * ‖z‖ ^ 2 ≤ opQuadForm M z` for all `z : Z`. -/
theorem rayleighMin_mul_norm_sq_le (M : Z →L[ℝ] Z) (z : Z) :
    rayleighMin M * ‖z‖ ^ 2 ≤ opQuadForm M z := by
  rcases eq_or_ne z 0 with rfl | hz; · simp [opQuadForm_apply]
  rw [opQuadForm_apply, ← le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]
  exact csInf_le (bddBelow_rayleighImage M) ⟨z, hz, rfl⟩
/-- Upper Rayleigh inequality `opQuadForm M z ≤ rayleighMax M * ‖z‖ ^ 2` for all `z : Z`. -/
theorem opQuadForm_le_rayleighMax_mul_norm_sq (M : Z →L[ℝ] Z) (z : Z) :
    opQuadForm M z ≤ rayleighMax M * ‖z‖ ^ 2 := by
  rcases eq_or_ne z 0 with rfl | hz; · simp [opQuadForm_apply]
  rw [opQuadForm_apply, ← div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]
  exact le_csSup (bddAbove_rayleighImage M) ⟨z, hz, rfl⟩

section NontrivialRayleigh
variable [Nontrivial Z]
private lemma nonempty_rayleighImage (M : Z →L[ℝ] Z) :
    ((fun z : Z ↦ ⟪M z, z⟫_ℝ / ‖z‖ ^ 2) '' {z : Z | z ≠ 0}).Nonempty :=
  let ⟨z, hz⟩ := exists_ne (0 : Z); ⟨⟪M z, z⟫_ℝ / ‖z‖ ^ 2, z, hz, rfl⟩
/-- On a nontrivial real inner product space, `rayleighMin M ≤ rayleighMax M`. -/
theorem rayleighMin_le_rayleighMax (M : Z →L[ℝ] Z) : rayleighMin M ≤ rayleighMax M :=
  let ⟨_, hr⟩ := nonempty_rayleighImage M
  (csInf_le (bddBelow_rayleighImage M) hr).trans (le_csSup (bddAbove_rayleighImage M) hr)
/-- On a nontrivial real inner product space, `rayleighMax M ≤ ‖M‖`. -/
theorem rayleighMax_le_opNorm (M : Z →L[ℝ] Z) : rayleighMax M ≤ ‖M‖ := by
  refine csSup_le (nonempty_rayleighImage M) ?_; rintro _ ⟨z, hz, rfl⟩
  rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]
  exact (le_abs_self _).trans (abs_opQuadForm_le M z)
end NontrivialRayleigh

section FiniteDimNontrivialRayleigh
variable [FiniteDimensional ℝ Z] [Nontrivial Z]
/-- On a nontrivial finite-dimensional real inner product space, any positive-definite operator `M`
has strictly positive minimum Rayleigh quotient `0 < rayleighMin M`. -/
theorem IsPosDefOp.rayleighMin_pos {M : Z →L[ℝ] Z} (hM : IsPosDefOp M) : 0 < rayleighMin M := by
  obtain ⟨c, hc, hle⟩ := (isPosDefOp_iff_exists_pos_le.mp hM).2
  refine hc.trans_le (le_csInf (nonempty_rayleighImage M) ?_); rintro _ ⟨z, hz, rfl⟩
  exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))).mpr (hle z)
/-- On a nontrivial finite-dimensional real inner product space, any positive-definite operator `M`
has strictly positive maximum Rayleigh quotient `0 < rayleighMax M`. -/
theorem IsPosDefOp.rayleighMax_pos {M : Z →L[ℝ] Z} (hM : IsPosDefOp M) : 0 < rayleighMax M :=
  hM.rayleighMin_pos.trans_le (rayleighMin_le_rayleighMax M)
/-- Every positive-definite operator `M` on a nontrivial finite-dimensional real inner product space
is a `MonotoneOperator.IsMetricOperator` with spectral bounds `(rayleighMin M, rayleighMax M)`. -/
theorem IsPosDefOp.isMetricOperator {M : Z →L[ℝ] Z} (hM : IsPosDefOp M) :
    MonotoneOperator.IsMetricOperator M (rayleighMin M) (rayleighMax M) :=
  ⟨hM.isSymmetric, hM.rayleighMin_pos,
    fun z ↦ by simpa [opQuadForm_apply, real_inner_comm] using rayleighMin_mul_norm_sq_le M z,
    fun z ↦ by
      simpa [opQuadForm_apply, real_inner_comm] using opQuadForm_le_rayleighMax_mul_norm_sq M z⟩
/-- Lower norm comparison `√(rayleighMin M) * ‖z‖ ≤ metricNorm M z` for positive-definite `M`. -/
theorem IsPosDefOp.sqrt_rayleighMin_mul_norm_le_metricNorm {M : Z →L[ℝ] Z} (hM : IsPosDefOp M)
    (z : Z) : Real.sqrt (rayleighMin M) * ‖z‖ ≤ MonotoneOperator.metricNorm M z :=
  MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM.isMetricOperator z
/-- Upper norm comparison `metricNorm M z ≤ √(rayleighMax M) * ‖z‖` for positive-definite `M`. -/
theorem IsPosDefOp.metricNorm_le_sqrt_rayleighMax_mul_norm {M : Z →L[ℝ] Z} (hM : IsPosDefOp M)
    (z : Z) : MonotoneOperator.metricNorm M z ≤ Real.sqrt (rayleighMax M) * ‖z‖ :=
  MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM.isMetricOperator z
end FiniteDimNontrivialRayleigh
end RayleighBounds

/-! ### Second-Order Lower-Minorized Taylor Remainder -/

section MajorizedRemainder
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The second-order Taylor remainder
`q(z', z) = f z - (f z' + fderiv ℝ f z' (z - z') + (1 / 2) * opQuadForm S_f (z - z'))`. -/
@[expose] def majorizedRemainder (f : Z → ℝ) (S_f : Z →L[ℝ] Z) (z' z : Z) : ℝ :=
  f z - (f z' + fderiv ℝ f z' (z - z') + (1 / 2 : ℝ) * opQuadForm S_f (z - z'))
theorem majorizedRemainder_def (f : Z → ℝ) (S_f : Z →L[ℝ] Z) (z' z : Z) :
    majorizedRemainder f S_f z' z =
      f z - (f z' + fderiv ℝ f z' (z - z') + (1 / 2 : ℝ) * opQuadForm S_f (z - z')) := rfl
@[grind =] theorem majorizedRemainder_apply (f : Z → ℝ) (S_f : Z →L[ℝ] Z) (z' z : Z) :
    majorizedRemainder f S_f z' z =
      f z - (f z' + fderiv ℝ f z' (z - z') + (1 / 2 : ℝ) * opQuadForm S_f (z - z')) := rfl
/-- At the expansion center `z = z'`, `majorizedRemainder f S_f z' z'` vanishes. -/
theorem majorizedRemainder_self (f : Z → ℝ) (S_f : Z →L[ℝ] Z) (z' : Z) :
    majorizedRemainder f S_f z' z' = 0 := by simp [majorizedRemainder_apply, opQuadForm_apply]

section HilbertCalculus
variable [CompleteSpace Z]
private lemma hasGradientAt_fun_add {f₁ f₂ : Z → ℝ} {g₁ g₂ z : Z}
    (h₁ : HasGradientAt f₁ g₁ z) (h₂ : HasGradientAt f₂ g₂ z) :
    HasGradientAt (fun w ↦ f₁ w + f₂ w) (g₁ + g₂) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact h₁.hasFDerivAt.add h₂.hasFDerivAt
private lemma hasGradientAt_fun_sub {f₁ f₂ : Z → ℝ} {g₁ g₂ z : Z}
    (h₁ : HasGradientAt f₁ g₁ z) (h₂ : HasGradientAt f₂ g₂ z) :
    HasGradientAt (fun w ↦ f₁ w - f₂ w) (g₁ - g₂) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact h₁.hasFDerivAt.sub h₂.hasFDerivAt

/-- Gradient of `z ↦ (1 / 2) * opQuadForm M (z - z')` for a symmetric operator `M`. -/
theorem hasGradientAt_half_opQuadForm_sub {M : Z →L[ℝ] Z} (hM : M.toLinearMap.IsSymmetric)
    (z' z : Z) :
    HasGradientAt (fun w : Z ↦ (1 / 2 : ℝ) * opQuadForm M (w - z')) (M (z - z')) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun w : Z ↦ w - z') (ContinuousLinearMap.id ℝ Z) z :=
    (hasFDerivAt_id z).sub_const z'
  have hinner : HasFDerivAt (fun w : Z ↦ ⟪M (w - z'), w - z'⟫_ℝ)
      ((fderivInnerCLM ℝ (M (z - z'), z - z')).comp ((M.comp (.id ℝ Z)).prod (.id ℝ Z))) z :=
    (M.hasFDerivAt.comp z hsub).inner ℝ hsub
  refine (hinner.const_mul (1 / 2 : ℝ)).congr_fderiv ?_; ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, toDual_apply_apply, smul_eq_mul]
  have hsym : ⟪M v, z - z'⟫_ℝ = ⟪M (z - z'), v⟫_ℝ :=
    (hM v (z - z')).trans (real_inner_comm (M (z - z')) v)
  linarith

private lemma hasGradientAt_majorizedRemainder {f : Z → ℝ} {S_f : Z →L[ℝ] Z}
    (hf : Differentiable ℝ f) (hS : S_f.toLinearMap.IsSymmetric) (z' z : Z) :
    HasGradientAt (majorizedRemainder f S_f z') (∇ f z - (∇ f z' + S_f (z - z'))) z := by
  have hlin : HasGradientAt (fun w : Z ↦ f z' + fderiv ℝ f z' (w - z')) (∇ f z') z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((fderiv ℝ f z').hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z')).const_add
      (f z')).congr_fderiv ?_
    ext v; simp [toDual_gradient]
  exact hasGradientAt_fun_sub (hf z).hasGradientAt
    (hasGradientAt_fun_add hlin (hasGradientAt_half_opQuadForm_sub hS z' z))

/-- If `f : Z → ℝ` is twice differentiable on a real Hilbert space `Z` (`Differentiable ℝ f` and
`Differentiable ℝ (∇ f)`) and `S_f : Z →L[ℝ] Z` is symmetric with
`⟪S_f v, v⟫_ℝ ≤ ⟪fderiv ℝ (∇ f) z v, v⟫_ℝ` everywhere, then `majorizedRemainder f S_f z'` is
convex on `Set.univ` for every `z' : Z`. -/
theorem convexOn_majorizedRemainder {f : Z → ℝ} {S_f : Z →L[ℝ] Z} (hf : Differentiable ℝ f)
    (hgrad : Differentiable ℝ (∇ f)) (hS : S_f.toLinearMap.IsSymmetric)
    (hD2 : ∀ z v : Z, ⟪S_f v, v⟫_ℝ ≤ ⟪fderiv ℝ (∇ f) z v, v⟫_ℝ) (z' : Z) :
    ConvexOn ℝ Set.univ (majorizedRemainder f S_f z') := by
  have hgrad_eq : ∇ (majorizedRemainder f S_f z') = fun z ↦ ∇ f z - (∇ f z' + S_f (z - z')) :=
    funext fun z ↦ (hasGradientAt_majorizedRemainder hf hS z' z).gradient
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (H := fun z ↦ fderiv ℝ (∇ f) z - S_f)
    (fun z _ ↦ (hasGradientAt_majorizedRemainder hf hS z' z).differentiableAt)
    (fun z _ ↦ ?_) (fun z _ v ↦ ?_)
  · rw [hgrad_eq]
    have hsub : HasFDerivAt (fun w : Z ↦ ∇ f z' + S_f (w - z')) S_f z := by
      simpa using (S_f.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z')).const_add (∇ f z')
    exact (hgrad z).hasFDerivAt.sub hsub
  · rw [sub_apply, inner_sub_left, sub_nonneg]; exact hD2 z v

/-- Under `⟪S_f v, v⟫_ℝ ≤ ⟪fderiv ℝ (∇ f) z v, v⟫_ℝ`, `majorizedRemainder f S_f z' z ≥ 0`. -/
theorem majorizedRemainder_nonneg {f : Z → ℝ} {S_f : Z →L[ℝ] Z} (hf : Differentiable ℝ f)
    (hgrad : Differentiable ℝ (∇ f)) (hS : S_f.toLinearMap.IsSymmetric)
    (hD2 : ∀ z v : Z, ⟪S_f v, v⟫_ℝ ≤ ⟪fderiv ℝ (∇ f) z v, v⟫_ℝ) (z' z : Z) :
    0 ≤ majorizedRemainder f S_f z' z := by
  have hAt := hasGradientAt_majorizedRemainder hf hS z' z'
  have htan := (convexOn_majorizedRemainder hf hgrad hS hD2 z').inner_gradient_sub_le
    hAt.differentiableAt z
  rw [hAt.gradient] at htan; simpa [sub_self, majorizedRemainder_self] using htan
end HilbertCalculus
end MajorizedRemainder

/-! ### Smooth Semi-Proximal Minimization -/

section SmoothProx
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The smooth semi-proximal objective `f z + (1 / 2) * opQuadForm T (z - zc)`. -/
@[expose] def smoothProxObj (f : Z → ℝ) (T : Z →L[ℝ] Z) (zc z : Z) : ℝ :=
  f z + (1 / 2 : ℝ) * opQuadForm T (z - zc)
theorem smoothProxObj_def (f : Z → ℝ) (T : Z →L[ℝ] Z) (zc z : Z) :
    smoothProxObj f T zc z = f z + (1 / 2 : ℝ) * opQuadForm T (z - zc) := rfl
@[grind =] theorem smoothProxObj_apply (f : Z → ℝ) (T : Z →L[ℝ] Z) (zc z : Z) :
    smoothProxObj f T zc z = f z + (1 / 2 : ℝ) * opQuadForm T (z - zc) := rfl
/-- Minimizer selection for `smoothProxObj f T zc`, choosing a global minimizer on `Set.univ` when
one exists and returning `zc` otherwise. -/
@[expose] def smoothProxMin (f : Z → ℝ) (T : Z →L[ℝ] Z) (zc : Z) : Z := by
  classical
  exact if h : ∃ z_plus : Z, IsMinOn (smoothProxObj f T zc) Set.univ z_plus then
    Classical.choose h else zc
theorem smoothProxMin_def (f : Z → ℝ) (T : Z →L[ℝ] Z) (zc : Z) :
    smoothProxMin f T zc =
      (by
        classical
        exact if h : ∃ z_plus : Z, IsMinOn (smoothProxObj f T zc) Set.univ z_plus then
          Classical.choose h else zc) := rfl

section HilbertSmoothProxHelpers
variable [CompleteSpace Z]
private lemma hasGradientAt_smoothProxObj {f : Z → ℝ} {T : Z →L[ℝ] Z} (hf : Differentiable ℝ f)
    (hT : T.IsPositive) (zc z : Z) :
    HasGradientAt (smoothProxObj f T zc) (∇ f z + T (z - zc)) z :=
  hasGradientAt_fun_add (hf z).hasGradientAt
    (hasGradientAt_half_opQuadForm_sub hT.isSymmetric zc z)

private lemma smoothProxObj_eq_expansion {f : Z → ℝ} {S_f T : Z →L[ℝ] Z}
    (hT : T.IsPositive) (zc z₀ z : Z) :
    smoothProxObj f T zc z =
      smoothProxObj f T zc z₀ + ⟪∇ f z₀ + T (z₀ - zc), z - z₀⟫_ℝ +
        majorizedRemainder f S_f z₀ z + (1 / 2 : ℝ) * opQuadForm (T + S_f) (z - z₀) := by
  have hpol := opQuadForm_add_of_isSymmetric hT.isSymmetric (z - z₀) (z₀ - zc)
  rw [show (z - z₀) + (z₀ - zc) = z - zc by abel] at hpol
  have hTsym : ⟪T (z - z₀), z₀ - zc⟫_ℝ = ⟪T (z₀ - zc), z - z₀⟫_ℝ :=
    (hT.isSymmetric (z - z₀) (z₀ - zc)).trans (real_inner_comm (T (z₀ - zc)) (z - z₀))
  have hdf : fderiv ℝ f z₀ (z - z₀) = ⟪∇ f z₀, z - z₀⟫_ℝ := by
    rw [← toDual_gradient (f := f) (x := z₀), toDual_apply_apply]
  rw [smoothProxObj_apply, smoothProxObj_apply, majorizedRemainder_apply, opQuadForm_add_left,
    inner_add_left, hpol, hTsym, hdf]; ring

private lemma smoothProxObj_ge_quad {f : Z → ℝ} {S_f T : Z →L[ℝ] Z} (hf : Differentiable ℝ f)
    (hgrad : Differentiable ℝ (∇ f)) (hS_symm : S_f.toLinearMap.IsSymmetric)
    (hD2 : ∀ z v : Z, ⟪S_f v, v⟫_ℝ ≤ ⟪fderiv ℝ (∇ f) z v, v⟫_ℝ) (hT : T.IsPositive)
    (zc z₀ z : Z) :
    smoothProxObj f T zc z₀ + ⟪∇ f z₀ + T (z₀ - zc), z - z₀⟫_ℝ +
        (1 / 2 : ℝ) * opQuadForm (T + S_f) (z - z₀) ≤ smoothProxObj f T zc z := by
  rw [smoothProxObj_eq_expansion (S_f := S_f) hT zc z₀ z]
  linarith [majorizedRemainder_nonneg hf hgrad hS_symm hD2 z₀ z]
end HilbertSmoothProxHelpers

section FiniteDimSmoothProx
variable [FiniteDimensional ℝ Z] {f : Z → ℝ} {S_f T : Z →L[ℝ] Z}
  (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (∇ f))
  (hS_symm : S_f.toLinearMap.IsSymmetric)
  (hD2 : ∀ z v : Z, ⟪S_f v, v⟫_ℝ ≤ ⟪fderiv ℝ (∇ f) z v, v⟫_ℝ)
  (hT : T.IsPositive) (hpos : IsPosDefOp (T + S_f))
include hf hgrad hS_symm hD2 hT hpos

/-- Under `Differentiable ℝ f`, `Differentiable ℝ (∇ f)`, symmetric `S_f` minorizing `D²f`,
`T.IsPositive`, and `IsPosDefOp (T + S_f)` on a finite-dimensional real Hilbert space,
`smoothProxObj f T zc` admits a unique global minimizer for every `zc`. -/
theorem existsUnique_isMinOn_smoothProxObj (zc : Z) :
    ∃! z_plus : Z, IsMinOn (smoothProxObj f T zc) Set.univ z_plus := by
  obtain ⟨c, hc, hcoer⟩ := (isPosDefOp_iff_exists_pos_le.mp hpos).2
  set g₀ := ∇ f 0 + T (0 - zc); set R : ℝ := (2 * ‖g₀‖ + 1) / c; have hR_nn : 0 ≤ R := by positivity
  have hcont : Continuous (smoothProxObj f T zc) := continuous_iff_continuousAt.mpr fun z ↦
    (hasGradientAt_smoothProxObj hf hT zc z).differentiableAt.continuousAt
  obtain ⟨z_plus, _, hball_min⟩ := (isCompact_closedBall (0 : Z) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_nn⟩ hcont.continuousOn
  have hmin : IsMinOn (smoothProxObj f T zc) Set.univ z_plus := fun z _ ↦ by
    change smoothProxObj f T zc z_plus ≤ smoothProxObj f T zc z
    by_cases hz : z ∈ Metric.closedBall (0 : Z) R; · exact hball_min hz
    have hgt : R < ‖z‖ := not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    have h0 : smoothProxObj f T zc z_plus ≤ smoothProxObj f T zc 0 :=
      hball_min (Metric.mem_closedBall_self hR_nn)
    have hlb := smoothProxObj_ge_quad hf hgrad hS_symm hD2 hT zc 0 z; rw [sub_zero] at hlb
    change smoothProxObj f T zc 0 + ⟪g₀, z⟫_ℝ +
        (1 / 2 : ℝ) * opQuadForm (T + S_f) z ≤ smoothProxObj f T zc z at hlb
    have hcs : -‖g₀‖ * ‖z‖ ≤ ⟪g₀, z⟫_ℝ := by
      linarith [neg_le_of_abs_le (abs_real_inner_le_norm g₀ z)]
    nlinarith [hR_nn.trans_lt hgt, (div_lt_iff₀' hc).mp hgt, hcoer z]
  refine ⟨z_plus, hmin, fun y hy ↦ ?_⟩
  have hy_loc : IsLocalMin (smoothProxObj f T zc) y := IsMinOn.isLocalMin hy Filter.univ_mem
  have hy_grad : ∇ f y + T (y - zc) = 0 := (toDual ℝ Z).injective <| by
    simpa using hy_loc.hasFDerivAt_eq_zero (hasGradientAt_smoothProxObj hf hT zc y).hasFDerivAt
  have hineq := smoothProxObj_ge_quad hf hgrad hS_symm hD2 hT zc y z_plus
  rw [hy_grad, inner_zero_left, add_zero] at hineq
  have hle_y : smoothProxObj f T zc z_plus ≤ smoothProxObj f T zc y := hmin (mem_univ y)
  have hq0 : opQuadForm (T + S_f) (z_plus - y) = 0 :=
    le_antisymm (by linarith) (hpos.opQuadForm_nonneg _)
  exact (sub_eq_zero.mp (hpos.opQuadForm_eq_zero_iff.mp hq0)).symm
/-- Global minimality of `smoothProxMin f T zc` under the smooth semi-proximal hypotheses. -/
theorem smoothProxMin_spec (zc : Z) :
    IsMinOn (smoothProxObj f T zc) Set.univ (smoothProxMin f T zc) := by
  classical
  have hex := (existsUnique_isMinOn_smoothProxObj hf hgrad hS_symm hD2 hT hpos zc).exists
  rw [smoothProxMin_def, dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex
/-- Characterization of `smoothProxMin f T zc` as the unique global minimizer. -/
theorem eq_smoothProxMin_iff_isMinOn {zc z_plus : Z} :
    z_plus = smoothProxMin f T zc ↔ IsMinOn (smoothProxObj f T zc) Set.univ z_plus := by
  refine ⟨fun h ↦ h ▸ smoothProxMin_spec hf hgrad hS_symm hD2 hT hpos zc, fun hz ↦ ?_⟩
  obtain ⟨_, _, hu⟩ := existsUnique_isMinOn_smoothProxObj hf hgrad hS_symm hD2 hT hpos zc
  exact (hu z_plus hz).trans (hu _ (smoothProxMin_spec hf hgrad hS_symm hD2 hT hpos zc)).symm
/-- First-order stationarity equation `∇ f z_plus + T (z_plus - zc) = 0` at `smoothProxMin`. -/
theorem gradient_eq_zero_of_eq_smoothProxMin {zc z_plus : Z} (hz : z_plus = smoothProxMin f T zc) :
    ∇ f z_plus + T (z_plus - zc) = 0 := by
  have hmin := (eq_smoothProxMin_iff_isMinOn hf hgrad hS_symm hD2 hT hpos).mp hz
  have hloc : IsLocalMin (smoothProxObj f T zc) z_plus := IsMinOn.isLocalMin hmin Filter.univ_mem
  exact (toDual ℝ Z).injective <| by
    simpa using hloc.hasFDerivAt_eq_zero (hasGradientAt_smoothProxObj hf hT zc z_plus).hasFDerivAt
/-- Necessary and sufficient first-order stationarity characterization of `smoothProxMin`. -/
theorem gradient_add_eq_zero_iff_eq_smoothProxMin {zc z_plus : Z} :
    ∇ f z_plus + T (z_plus - zc) = 0 ↔ z_plus = smoothProxMin f T zc := by
  refine ⟨fun h0 ↦ (eq_smoothProxMin_iff_isMinOn hf hgrad hS_symm hD2 hT hpos).mpr fun z _ ↦ ?_,
    gradient_eq_zero_of_eq_smoothProxMin hf hgrad hS_symm hD2 hT hpos⟩
  change smoothProxObj f T zc z_plus ≤ smoothProxObj f T zc z
  have hlb := smoothProxObj_ge_quad hf hgrad hS_symm hD2 hT zc z_plus z
  rw [h0, inner_zero_left, add_zero] at hlb; linarith [hpos.opQuadForm_nonneg (z - z_plus)]
/-- Strong quadratic descent inequality at `z_plus = smoothProxMin f T zc`. -/
theorem smoothProxMin_ineq (zc z : Z) :
    f (smoothProxMin f T zc) + (1 / 2 : ℝ) * opQuadForm T (smoothProxMin f T zc - zc) ≤
      f z + (1 / 2 : ℝ) * opQuadForm T (z - zc) -
        (1 / 2 : ℝ) * opQuadForm (T + S_f) (z - smoothProxMin f T zc) := by
  have h0 := gradient_eq_zero_of_eq_smoothProxMin hf hgrad hS_symm hD2 hT hpos
    (rfl : smoothProxMin f T zc = smoothProxMin f T zc)
  have hlb := smoothProxObj_ge_quad hf hgrad hS_symm hD2 hT zc (smoothProxMin f T zc) z
  rw [h0, inner_zero_left, add_zero, smoothProxObj_apply, smoothProxObj_apply] at hlb; linarith
end FiniteDimSmoothProx
end SmoothProx

/-! ### Nonsmooth Composite Semi-Proximal Minimization -/

section CompositeProx
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The extended-real composite semi-proximal objective
`ψ z + ((f z + (1 / 2) * opQuadForm T (z - zc) : ℝ) : EReal)`. -/
@[expose] def compositeProxObj (ψ : Z → EReal) (f : Z → ℝ) (T : Z →L[ℝ] Z) (zc z : Z) : EReal :=
  ψ z + ((f z + (1 / 2 : ℝ) * opQuadForm T (z - zc) : ℝ) : EReal)
theorem compositeProxObj_def (ψ : Z → EReal) (f : Z → ℝ) (T : Z →L[ℝ] Z) (zc z : Z) :
    compositeProxObj ψ f T zc z =
      ψ z + ((f z + (1 / 2 : ℝ) * opQuadForm T (z - zc) : ℝ) : EReal) := rfl
@[grind =] theorem compositeProxObj_apply (ψ : Z → EReal) (f : Z → ℝ) (T : Z →L[ℝ] Z)
    (zc z : Z) : compositeProxObj ψ f T zc z =
      ψ z + ((f z + (1 / 2 : ℝ) * opQuadForm T (z - zc) : ℝ) : EReal) := rfl
/-- Minimizer selection for `compositeProxObj ψ f T zc`, choosing a global minimizer on `Set.univ`
when one exists and returning `zc` otherwise. -/
@[expose] def compositeProxMin (ψ : Z → EReal) (f : Z → ℝ) (T : Z →L[ℝ] Z) (zc : Z) : Z := by
  classical
  exact if h : ∃ z_plus : Z, IsMinOn (compositeProxObj ψ f T zc) Set.univ z_plus then
    Classical.choose h else zc
theorem compositeProxMin_def (ψ : Z → EReal) (f : Z → ℝ) (T : Z →L[ℝ] Z) (zc : Z) :
    compositeProxMin ψ f T zc =
      (by
        classical
        exact if h : ∃ z_plus : Z, IsMinOn (compositeProxObj ψ f T zc) Set.univ z_plus then
          Classical.choose h else zc) := rfl

section HilbertCompositeHelpers
variable [CompleteSpace Z]
private lemma composite_toReal_ineq_of_mem_subdifferential {ψ : Z → EReal} {f : Z → ℝ}
    {S_f T : Z →L[ℝ] Z} (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (∇ f))
    (hS_symm : S_f.toLinearMap.IsSymmetric)
    (hD2 : ∀ z v : Z, ⟪S_f v, v⟫_ℝ ≤ ⟪fderiv ℝ (∇ f) z v, v⟫_ℝ) (hT : T.IsPositive)
    {zc z_plus z : Z}
    (hsub : -(∇ f z_plus + T (z_plus - zc)) ∈ TauCeti.subdifferential (innerₗ Z) ψ z_plus)
    (hz : ψ z ≠ ⊤) :
    (ψ z_plus).toReal + f z_plus + (1 / 2 : ℝ) * opQuadForm T (z_plus - zc) ≤
      (ψ z).toReal + f z + (1 / 2 : ℝ) * opQuadForm T (z - zc) -
        (1 / 2 : ℝ) * opQuadForm (T + S_f) (z - z_plus) := by
  have hψ_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Z) hsub hz
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hψ_ineq
  have hlb := smoothProxObj_ge_quad hf hgrad hS_symm hD2 hT zc z_plus z
  rw [smoothProxObj_apply, smoothProxObj_apply] at hlb; linarith

private lemma composite_ereal_ineq_of_mem_subdifferential {ψ : Z → EReal} {f : Z → ℝ}
    {S_f T : Z →L[ℝ] Z} (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (∇ f))
    (hS_symm : S_f.toLinearMap.IsSymmetric)
    (hD2 : ∀ z v : Z, ⟪S_f v, v⟫_ℝ ≤ ⟪fderiv ℝ (∇ f) z v, v⟫_ℝ) (hT : T.IsPositive) {zc z_plus : Z}
    (hsub : -(∇ f z_plus + T (z_plus - zc)) ∈ TauCeti.subdifferential (innerₗ Z) ψ z_plus)
    (z : Z) :
    compositeProxObj ψ f T zc z_plus ≤
      compositeProxObj ψ f T zc z -
        (((1 / 2 : ℝ) * opQuadForm (T + S_f) (z - z_plus) : ℝ) : EReal) := by
  rcases eq_or_ne (ψ z) ⊤ with hz_top | hz_top
  · rw [compositeProxObj_apply ψ f T zc z, hz_top, EReal.top_add_coe, sub_eq_add_neg,
      ← EReal.coe_neg, EReal.top_add_coe]; exact le_top
  · have hreal := composite_toReal_ineq_of_mem_subdifferential hf hgrad hS_symm hD2 hT hsub hz_top
    have hp_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ Z) hsub
    have hp_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Z) hsub
    have hz_bot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ Z) hsub z
    rw [compositeProxObj_apply, compositeProxObj_apply, ← EReal.coe_toReal hp_top hp_bot,
      ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]; linarith

private lemma neg_gradient_mem_subdifferential_of_isMinOn {ψ : Z → EReal} {g : Z → ℝ}
    {z_plus v : Z} (hψ : VariationalAnalysis.InGamma0 ψ) (hg : HasGradientAt g v z_plus)
    (hmin : IsMinOn (fun z ↦ ψ z + (g z : EReal)) Set.univ z_plus) :
    -v ∈ TauCeti.subdifferential (innerₗ Z) ψ z_plus := by
  obtain ⟨z₁, hz₁⟩ := hψ.exists_ne_top
  have hp_top : ψ z_plus ≠ ⊤ := fun htop ↦ by
    have hle : ψ z_plus + (g z_plus : EReal) ≤ ψ z₁ + (g z₁ : EReal) := hmin (mem_univ z₁)
    rw [htop, EReal.top_add_coe] at hle
    exact EReal.add_ne_top hz₁ (EReal.coe_ne_top _) (top_le_iff.mp hle)
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ Z) hψ.ne_bot hp_top).mpr
    fun z hz ↦ ?_
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  have hline : HasDerivAt (fun t : ℝ ↦ z_plus + t • (z - z_plus)) (z - z_plus) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - z_plus)).const_add z_plus
  have hderiv : HasDerivAt (fun t : ℝ ↦ g (z_plus + t • (z - z_plus))) ⟪v, z - z_plus⟫_ℝ 0 := by
    simpa [Function.comp_def, toDual_apply_apply] using
      hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (ψ z_plus).toReal - (ψ z).toReal ≤
        t⁻¹ • (g (z_plus + (0 + t) • (z - z_plus)) - g (z_plus + (0 : ℝ) • (z - z_plus))) := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with t (ht0 : 0 < t) htI
    have h1t : 0 ≤ 1 - t := by linarith [htI.2]
    set w := (1 - t) • z_plus + t • z
    have hw_eq : z_plus + (0 + t) • (z - z_plus) = w := by simp only [w, zero_add]; module
    have hw_epi := TauCeti.le_coe_of_convex_epigraph hψ.convex_epigraph hp_top hz h1t ht0.le
      (by ring)
    have hmw : ψ z_plus + (g z_plus : EReal) ≤ ψ w + (g w : EReal) := hmin (mem_univ w)
    have hle : (((ψ z_plus).toReal + g z_plus : ℝ) : EReal) ≤
        (((1 - t) * (ψ z_plus).toReal + t * (ψ z).toReal + g w : ℝ) : EReal) := by
      rw [EReal.coe_add, EReal.coe_toReal hp_top (hψ.ne_bot z_plus), EReal.coe_add]
      exact hmw.trans (add_le_add_left hw_epi (g w : EReal))
    rw [EReal.coe_le_coe_iff] at hle
    simpa only [zero_smul, add_zero, hw_eq, smul_eq_mul, div_eq_inv_mul] using
      (le_div_iff₀' ht0).mpr (show t * ((ψ z_plus).toReal - (ψ z).toReal) ≤ g w - g z_plus by
        linarith)
  linarith [ge_of_tendsto hderiv.tendsto_slope_zero_right hslope]
end HilbertCompositeHelpers

section FiniteDimCompositeProx
variable [FiniteDimensional ℝ Z] {ψ : Z → EReal} {f : Z → ℝ} {S_f T : Z →L[ℝ] Z}
  (hψ : VariationalAnalysis.InGamma0 ψ) (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (∇ f))
  (hS_symm : S_f.toLinearMap.IsSymmetric)
  (hD2 : ∀ z v : Z, ⟪S_f v, v⟫_ℝ ≤ ⟪fderiv ℝ (∇ f) z v, v⟫_ℝ)
  (hT : T.IsPositive) (hpos : IsPosDefOp (T + S_f))
include hψ hf hgrad hS_symm hD2 hT hpos

/-- Under `VariationalAnalysis.InGamma0 ψ`, `Differentiable ℝ f`, `Differentiable ℝ (∇ f)`,
symmetric `S_f` minorizing `D²f`, `T.IsPositive`, and `IsPosDefOp (T + S_f)` on a finite-dimensional
real Hilbert space, `compositeProxObj ψ f T zc` has a unique global minimizer for every `zc`. -/
theorem existsUnique_isMinOn_compositeProxObj (zc : Z) :
    ∃! z_plus : Z, IsMinOn (compositeProxObj ψ f T zc) Set.univ z_plus := by
  obtain ⟨z₁, hz₁⟩ := hψ.exists_ne_top
  obtain ⟨ℓ, c₀, haff, -⟩ := TauCeti.exists_affine_le_of_lt hψ.convex_epigraph
    hψ.lowerSemicontinuous hψ.ne_bot ((EReal.coe_lt_coe_iff.mpr (sub_one_lt (ψ z₁).toReal)).trans_eq
      (EReal.coe_toReal hz₁ (hψ.ne_bot z₁)))
  obtain ⟨c, hc, hcoer⟩ := (isPosDefOp_iff_exists_pos_le.mp hpos).2
  set g₀ := ∇ f 0 + T (0 - zc); set m₁ : ℝ := (ψ z₁).toReal + smoothProxObj f T zc z₁
  set B : ℝ := ‖ℓ‖ + ‖g₀‖; set C₀ : ℝ := c₀ + smoothProxObj f T zc 0
  set R : ℝ := max ‖z₁‖ (max 1 ((2 * (|m₁ - C₀| + B) + 1) / c))
  have hcont_g : Continuous (smoothProxObj f T zc) := continuous_iff_continuousAt.mpr fun z ↦
    (hasGradientAt_smoothProxObj hf hT zc z).differentiableAt.continuousAt
  have hlsc : LowerSemicontinuous (compositeProxObj ψ f T zc) :=
    hψ.lowerSemicontinuous.add' (continuous_coe_real_ereal.comp hcont_g).lowerSemicontinuous
      fun z ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inl (hψ.ne_bot z))
  have hR1 : ‖z₁‖ ≤ R := le_max_left _ _
  have hz₁_ball : z₁ ∈ Metric.closedBall (0 : Z) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR1
  obtain ⟨z_plus, _, hball_min⟩ := (hlsc.lowerSemicontinuousOn _).exists_isMinOn ⟨z₁, hz₁_ball⟩
    (isCompact_closedBall (0 : Z) R)
  have hmin : IsMinOn (compositeProxObj ψ f T zc) Set.univ z_plus := fun z _ ↦ by
    change compositeProxObj ψ f T zc z_plus ≤ compositeProxObj ψ f T zc z
    by_cases hz : z ∈ Metric.closedBall (0 : Z) R; · exact hball_min hz
    have hgt : R < ‖z‖ := not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    have hz_one : (1 : ℝ) < ‖z‖ :=
      (le_max_left 1 ((2 * (|m₁ - C₀| + B) + 1) / c)).trans (le_max_right _ _) |>.trans_lt hgt
    have hz_c : 2 * (|m₁ - C₀| + B) + 1 < c * ‖z‖ := (div_lt_iff₀' hc).mp <|
      (le_max_right 1 ((2 * (|m₁ - C₀| + B) + 1) / c)).trans (le_max_right _ _) |>.trans_lt hgt
    have hle_z₁ : compositeProxObj ψ f T zc z_plus ≤ (m₁ : EReal) :=
      (hball_min hz₁_ball).trans_eq <| by
        simp only [compositeProxObj_apply, ← smoothProxObj_apply, m₁]
        conv_lhs => rw [← EReal.coe_toReal hz₁ (hψ.ne_bot z₁), ← EReal.coe_add]
    have hlb_g := smoothProxObj_ge_quad hf hgrad hS_symm hD2 hT zc 0 z; rw [sub_zero] at hlb_g
    change smoothProxObj f T zc 0 + ⟪g₀, z⟫_ℝ +
        (1 / 2 : ℝ) * opQuadForm (T + S_f) z ≤ smoothProxObj f T zc z at hlb_g
    have hℓ_lb : -‖ℓ‖ * ‖z‖ ≤ ℓ z := by linarith [neg_le_of_abs_le (ℓ.le_opNorm z)]
    have hg₀_lb : -‖g₀‖ * ‖z‖ ≤ ⟪g₀, z⟫_ℝ := by
      linarith [neg_le_of_abs_le (abs_real_inner_le_norm g₀ z)]
    have hreal_lb : m₁ ≤ (ℓ z + c₀) + smoothProxObj f T zc z := by
      have h1 : m₁ - C₀ ≤ |m₁ - C₀| * ‖z‖ := by
        nlinarith [le_abs_self (m₁ - C₀), abs_nonneg (m₁ - C₀)]
      have h2 : 2 * (|m₁ - C₀| + B) * ‖z‖ < c * ‖z‖ ^ 2 := by nlinarith
      dsimp only [B, C₀] at h1 h2; linarith [hcoer z]
    refine hle_z₁.trans ((EReal.coe_le_coe_iff.mpr hreal_lb).trans ?_)
    rw [EReal.coe_add, compositeProxObj_apply, ← smoothProxObj_apply]
    exact add_le_add_left (haff z) _
  refine ⟨z_plus, hmin, fun y hy ↦ ?_⟩
  have hy_sub := neg_gradient_mem_subdifferential_of_isMinOn hψ
    (hasGradientAt_smoothProxObj hf hT zc y) hy
  have hp_sub := neg_gradient_mem_subdifferential_of_isMinOn hψ
    (hasGradientAt_smoothProxObj hf hT zc z_plus) hmin
  have h1 := composite_toReal_ineq_of_mem_subdifferential hf hgrad hS_symm hD2 hT hy_sub
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ Z) hp_sub)
  have h2 := composite_toReal_ineq_of_mem_subdifferential hf hgrad hS_symm hD2 hT hp_sub
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ Z) hy_sub)
  rw [show y - z_plus = -(z_plus - y) by abel, opQuadForm_neg_right] at h2
  have hq0 : opQuadForm (T + S_f) (z_plus - y) = 0 :=
    le_antisymm (by linarith) (hpos.opQuadForm_nonneg _)
  exact (sub_eq_zero.mp (hpos.opQuadForm_eq_zero_iff.mp hq0)).symm
/-- Global minimality of `compositeProxMin ψ f T zc` under the composite semi-proximal
hypotheses. -/
theorem compositeProxMin_spec (zc : Z) :
    IsMinOn (compositeProxObj ψ f T zc) Set.univ (compositeProxMin ψ f T zc) := by
  classical
  have hex := (existsUnique_isMinOn_compositeProxObj hψ hf hgrad hS_symm hD2 hT hpos zc).exists
  rw [compositeProxMin_def, dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex
/-- Characterization of `compositeProxMin ψ f T zc` as the unique global minimizer. -/
theorem eq_compositeProxMin_iff_isMinOn {zc z_plus : Z} :
    z_plus = compositeProxMin ψ f T zc ↔ IsMinOn (compositeProxObj ψ f T zc) Set.univ z_plus := by
  refine ⟨fun h ↦ h ▸ compositeProxMin_spec hψ hf hgrad hS_symm hD2 hT hpos zc, fun hz ↦ ?_⟩
  obtain ⟨_, _, hu⟩ := existsUnique_isMinOn_compositeProxObj hψ hf hgrad hS_symm hD2 hT hpos zc
  exact (hu z_plus hz).trans (hu _ (compositeProxMin_spec hψ hf hgrad hS_symm hD2 hT hpos zc)).symm
/-- Subdifferential optimality characterization:
`-(∇ f z_plus + T (z_plus - zc)) ∈ ∂ψ(z_plus) ↔ z_plus = compositeProxMin ψ f T zc`. -/
theorem neg_gradient_add_mem_subdifferential_iff_eq_compositeProxMin {zc z_plus : Z} :
    -(∇ f z_plus + T (z_plus - zc)) ∈ TauCeti.subdifferential (innerₗ Z) ψ z_plus ↔
      z_plus = compositeProxMin ψ f T zc := by
  rw [eq_compositeProxMin_iff_isMinOn hψ hf hgrad hS_symm hD2 hT hpos]
  refine ⟨fun hsub z _ ↦ ?_, fun hmin ↦ neg_gradient_mem_subdifferential_of_isMinOn hψ
    (hasGradientAt_smoothProxObj hf hT zc z_plus) hmin⟩
  have hineq := composite_ereal_ineq_of_mem_subdifferential hf hgrad hS_symm hD2 hT hsub z
  have hle0 : ((-(1 / 2 * opQuadForm (T + S_f) (z - z_plus)) : ℝ) : EReal) ≤ (0 : EReal) :=
    EReal.coe_le_coe_iff.mpr (by linarith [hpos.opQuadForm_nonneg (z - z_plus)])
  refine hineq.trans ?_; rw [sub_eq_add_neg, ← EReal.coe_neg]
  simpa using add_le_add_right hle0 (compositeProxObj ψ f T zc z)
/-- The nonsmooth potential `ψ` is finite (not `⊤`) at `compositeProxMin ψ f T zc`. -/
theorem compositeProxMin_ne_top (zc : Z) : ψ (compositeProxMin ψ f T zc) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ Z) <|
    (neg_gradient_add_mem_subdifferential_iff_eq_compositeProxMin hψ hf hgrad hS_symm hD2 hT
      hpos).mpr rfl
/-- Extended-real strong quadratic descent inequality at `compositeProxMin ψ f T zc`. -/
theorem compositeProxMin_ineq (zc z : Z) :
    compositeProxObj ψ f T zc (compositeProxMin ψ f T zc) ≤
      compositeProxObj ψ f T zc z -
        (((1 / 2 : ℝ) * opQuadForm (T + S_f) (z - compositeProxMin ψ f T zc) : ℝ) : EReal) :=
  composite_ereal_ineq_of_mem_subdifferential hf hgrad hS_symm hD2 hT
    ((neg_gradient_add_mem_subdifferential_iff_eq_compositeProxMin hψ hf hgrad hS_symm hD2 hT
      hpos).mpr rfl) z
/-- Real-valued strong quadratic descent inequality at `compositeProxMin ψ f T zc` for `ψ z ≠ ⊤`. -/
theorem compositeProxMin_toReal_ineq (zc : Z) {z : Z} (hz : ψ z ≠ ⊤) :
    (ψ (compositeProxMin ψ f T zc)).toReal + f (compositeProxMin ψ f T zc) +
        (1 / 2 : ℝ) * opQuadForm T (compositeProxMin ψ f T zc - zc) ≤
      (ψ z).toReal + f z + (1 / 2 : ℝ) * opQuadForm T (z - zc) -
        (1 / 2 : ℝ) * opQuadForm (T + S_f) (z - compositeProxMin ψ f T zc) :=
  composite_toReal_ineq_of_mem_subdifferential hf hgrad hS_symm hD2 hT
    ((neg_gradient_add_mem_subdifferential_iff_eq_compositeProxMin hψ hf hgrad hS_symm hD2 hT
      hpos).mpr rfl) hz
end FiniteDimCompositeProx
end CompositeProx

/-! ### Linear-Plus-Quadratic Composite Subproblem Specialization -/

section LinearQuadProx
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The quadratic model `z ↦ c + ⟪g, z - z'⟫_ℝ + (1 / 2) * opQuadForm S_f (z - z')` at `z' : Z`. -/
@[expose] def linearQuadFun (c : ℝ) (g : Z) (S_f : Z →L[ℝ] Z) (z' z : Z) : ℝ :=
  c + ⟪g, z - z'⟫_ℝ + (1 / 2 : ℝ) * opQuadForm S_f (z - z')
theorem linearQuadFun_def (c : ℝ) (g : Z) (S_f : Z →L[ℝ] Z) (z' z : Z) :
    linearQuadFun c g S_f z' z = c + ⟪g, z - z'⟫_ℝ + (1 / 2 : ℝ) * opQuadForm S_f (z - z') := rfl
@[grind =] theorem linearQuadFun_apply (c : ℝ) (g : Z) (S_f : Z →L[ℝ] Z) (z' z : Z) :
    linearQuadFun c g S_f z' z = c + ⟪g, z - z'⟫_ℝ + (1 / 2 : ℝ) * opQuadForm S_f (z - z') := rfl
/-- Composite semi-proximal minimizer for `linearQuadFun c g S_f z'`. -/
@[expose] def linearQuadProxMin (ψ : Z → EReal) (c : ℝ) (g : Z) (S_f : Z →L[ℝ] Z) (z' : Z)
    (T : Z →L[ℝ] Z) (zc : Z) : Z :=
  compositeProxMin ψ (linearQuadFun c g S_f z') T zc
theorem linearQuadProxMin_def (ψ : Z → EReal) (c : ℝ) (g : Z) (S_f : Z →L[ℝ] Z) (z' : Z)
    (T : Z →L[ℝ] Z) (zc : Z) :
    linearQuadProxMin ψ c g S_f z' T zc = compositeProxMin ψ (linearQuadFun c g S_f z') T zc := rfl

section HilbertLinearQuad
variable [CompleteSpace Z] {S_f : Z →L[ℝ] Z} (hS : S_f.toLinearMap.IsSymmetric)
include hS
/-- Gradient of `linearQuadFun c g S_f z'` for a symmetric operator `S_f`. -/
theorem hasGradientAt_linearQuadFun (c : ℝ) (g z' z : Z) :
    HasGradientAt (linearQuadFun c g S_f z') (g + S_f (z - z')) z := by
  have hlin : HasGradientAt (fun w : Z ↦ c + ⟪g, w - z'⟫_ℝ) g z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((innerSL ℝ g).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z')).const_add
      c).congr_fderiv ?_
    ext v; simp [toDual_apply_apply]
  exact hasGradientAt_fun_add hlin (hasGradientAt_half_opQuadForm_sub hS z' z)
/-- Differentiability of `linearQuadFun c g S_f z'` when `S_f` is symmetric. -/
theorem differentiable_linearQuadFun (c : ℝ) (g z' : Z) :
    Differentiable ℝ (linearQuadFun c g S_f z') :=
  fun z ↦ (hasGradientAt_linearQuadFun hS c g z' z).differentiableAt
/-- Explicit gradient formula `∇ (linearQuadFun c g S_f z') z = g + S_f (z - z')`. -/
theorem gradient_linearQuadFun (c : ℝ) (g z' z : Z) :
    ∇ (linearQuadFun c g S_f z') z = g + S_f (z - z') :=
  (hasGradientAt_linearQuadFun hS c g z' z).gradient
/-- The gradient of `linearQuadFun c g S_f z'` has constant Fréchet derivative `S_f`. -/
theorem hasFDerivAt_gradient_linearQuadFun (c : ℝ) (g z' z : Z) :
    HasFDerivAt (∇ (linearQuadFun c g S_f z')) S_f z := by
  have heq : ∇ (linearQuadFun c g S_f z') = fun w ↦ g + S_f (w - z') :=
    funext fun w ↦ gradient_linearQuadFun hS c g z' w
  rw [heq]; simpa using (S_f.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z')).const_add g
/-- Differentiability of `∇ (linearQuadFun c g S_f z')` when `S_f` is symmetric. -/
theorem differentiable_gradient_linearQuadFun (c : ℝ) (g z' : Z) :
    Differentiable ℝ (∇ (linearQuadFun c g S_f z')) :=
  fun z ↦ (hasFDerivAt_gradient_linearQuadFun hS c g z' z).differentiableAt
private lemma linearQuad_hessian_ge (c : ℝ) (g z' z v : Z) :
    ⟪S_f v, v⟫_ℝ ≤ ⟪fderiv ℝ (∇ (linearQuadFun c g S_f z')) z v, v⟫_ℝ := by
  rw [(hasFDerivAt_gradient_linearQuadFun hS c g z' z).fderiv]
end HilbertLinearQuad

section FiniteDimLinearQuad
variable [FiniteDimensional ℝ Z] {ψ : Z → EReal} {S_f T : Z →L[ℝ] Z}
  (hψ : VariationalAnalysis.InGamma0 ψ) (hS : S_f.toLinearMap.IsSymmetric)
  (hT : T.IsPositive) (hpos : IsPosDefOp (T + S_f))
include hψ hS hT hpos
/-- Unique existence of the composite semi-proximal minimizer for `linearQuadFun c g S_f z'`. -/
theorem existsUnique_isMinOn_linearQuadProxObj (c : ℝ) (g z' zc : Z) :
    ∃! z_plus : Z, IsMinOn (compositeProxObj ψ (linearQuadFun c g S_f z') T zc) Set.univ z_plus :=
  existsUnique_isMinOn_compositeProxObj hψ (differentiable_linearQuadFun hS c g z')
    (differentiable_gradient_linearQuadFun hS c g z') hS (linearQuad_hessian_ge hS c g z') hT hpos
    zc
/-- Global minimality of `linearQuadProxMin ψ c g S_f z' T zc`. -/
theorem linearQuadProxMin_spec (c : ℝ) (g z' zc : Z) :
    IsMinOn (compositeProxObj ψ (linearQuadFun c g S_f z') T zc) Set.univ
      (linearQuadProxMin ψ c g S_f z' T zc) :=
  compositeProxMin_spec hψ (differentiable_linearQuadFun hS c g z')
    (differentiable_gradient_linearQuadFun hS c g z') hS (linearQuad_hessian_ge hS c g z') hT hpos
    zc
/-- Finiteness of `ψ` at `linearQuadProxMin ψ c g S_f z' T zc`. -/
theorem linearQuadProxMin_ne_top (c : ℝ) (g z' zc : Z) :
    ψ (linearQuadProxMin ψ c g S_f z' T zc) ≠ ⊤ :=
  compositeProxMin_ne_top hψ (differentiable_linearQuadFun hS c g z')
    (differentiable_gradient_linearQuadFun hS c g z') hS (linearQuad_hessian_ge hS c g z') hT hpos
    zc
/-- Minimizer characterization for `linearQuadProxMin ψ c g S_f z' T zc`. -/
theorem eq_linearQuadProxMin_iff_isMinOn {c : ℝ} {g z' zc z_plus : Z} :
    z_plus = linearQuadProxMin ψ c g S_f z' T zc ↔
      IsMinOn (compositeProxObj ψ (linearQuadFun c g S_f z') T zc) Set.univ z_plus :=
  eq_compositeProxMin_iff_isMinOn hψ (differentiable_linearQuadFun hS c g z')
    (differentiable_gradient_linearQuadFun hS c g z') hS (linearQuad_hessian_ge hS c g z') hT hpos
/-- Subdifferential optimality characterization for `linearQuadProxMin`. -/
theorem neg_add_mem_subdifferential_iff_eq_linearQuadProxMin {c : ℝ} {g z' zc z_plus : Z} :
    -(g + S_f (z_plus - z') + T (z_plus - zc)) ∈ TauCeti.subdifferential (innerₗ Z) ψ z_plus ↔
      z_plus = linearQuadProxMin ψ c g S_f z' T zc := by
  rw [linearQuadProxMin_def, ← neg_gradient_add_mem_subdifferential_iff_eq_compositeProxMin hψ
    (differentiable_linearQuadFun hS c g z') (differentiable_gradient_linearQuadFun hS c g z')
    hS (linearQuad_hessian_ge hS c g z') hT hpos, gradient_linearQuadFun hS c g z' z_plus]
/-- Changing the additive constant `c` leaves `linearQuadProxMin ψ c g S_f z' T zc` unchanged. -/
theorem linearQuadProxMin_eq_of_const (c₁ c₂ : ℝ) (g z' zc : Z) :
    linearQuadProxMin ψ c₁ g S_f z' T zc = linearQuadProxMin ψ c₂ g S_f z' T zc := by
  rw [← neg_add_mem_subdifferential_iff_eq_linearQuadProxMin hψ hS hT hpos (c := c₂)]
  exact (neg_add_mem_subdifferential_iff_eq_linearQuadProxMin hψ hS hT hpos (c := c₁)).mpr rfl
/-- Extended-real strong quadratic descent inequality for `linearQuadProxMin`. -/
theorem linearQuadProxMin_ineq (c : ℝ) (g z' zc z : Z) :
    compositeProxObj ψ (linearQuadFun c g S_f z') T zc (linearQuadProxMin ψ c g S_f z' T zc) ≤
      compositeProxObj ψ (linearQuadFun c g S_f z') T zc z -
        (((1 / 2 : ℝ) *
          opQuadForm (T + S_f) (z - linearQuadProxMin ψ c g S_f z' T zc) : ℝ) : EReal) :=
  compositeProxMin_ineq hψ (differentiable_linearQuadFun hS c g z')
    (differentiable_gradient_linearQuadFun hS c g z') hS (linearQuad_hessian_ge hS c g z') hT hpos
    zc z
/-- Real-valued strong quadratic descent inequality for `linearQuadProxMin` at any `z` with
`ψ z ≠ ⊤`. -/
theorem linearQuadProxMin_toReal_ineq (c : ℝ) (g z' zc : Z) {z : Z} (hz : ψ z ≠ ⊤) :
    (ψ (linearQuadProxMin ψ c g S_f z' T zc)).toReal +
        linearQuadFun c g S_f z' (linearQuadProxMin ψ c g S_f z' T zc) +
        (1 / 2 : ℝ) * opQuadForm T (linearQuadProxMin ψ c g S_f z' T zc - zc) ≤
      (ψ z).toReal + linearQuadFun c g S_f z' z + (1 / 2 : ℝ) * opQuadForm T (z - zc) -
        (1 / 2 : ℝ) * opQuadForm (T + S_f) (z - linearQuadProxMin ψ c g S_f z' T zc) :=
  compositeProxMin_toReal_ineq hψ (differentiable_linearQuadFun hS c g z')
    (differentiable_gradient_linearQuadFun hS c g z') hS (linearQuad_hessian_ge hS c g z') hT hpos
    zc hz
end FiniteDimLinearQuad
end LinearQuadProx

end Papers.arxiv_2012_11502

end
