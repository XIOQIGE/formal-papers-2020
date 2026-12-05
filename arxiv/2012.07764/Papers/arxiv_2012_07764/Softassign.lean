module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Guigues, "Concerning Iterative
   Graph Normalization and Maximum Weight Independent Sets", arXiv:2012.07764 (v1),
   https://arxiv.org/abs/2012.07764. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SinkhornScaling.Operator
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2012_07764.CrossNorm
public import TauCeti.Data.Matrix.Scaling.Basic
public import TauCeti.Data.Matrix.Sinkhorn.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Sinkhorn–Knopp, Softassign, and Entropy Regularization

Formalization of Sinkhorn–Knopp alternating row/column normalization equivalence and convergence,
the Softassign operator $\mathcal{S}_\tau(X) = \mathrm{SK}(\exp(X / \tau))$, entropy and
quadratic binary regularizers, the entropy-regularized variational characterization and its sign
erratum, the $O(\tau)$ zero-temperature optimality gap, almost-sure convergence under independent
Lebesgue-absolutely-continuous weights, and the invalid row-argmax clean-up counterexample for
`arXiv:2012.07764v1`.

## Main declarations
* `skStep`, `skStepAlt`, `skStepAlt_iterate_eq_sinkhornPlan`, `skStep_iterate_eq_transpose`,
  `tendsto_skStepAlt_sinkhorn`, `tendsto_skStep_sinkhorn`, `tendsto_skStepAlt_exp_softassign`,
  `tendsto_skStep_exp_softassign`: Sinkhorn–Knopp operator equivalence and convergence.
* `softassign`, `matrixEntropy`, `quadPenalty`, `matrixEntropy_nonneg_of_mem_doublyStochastic`,
  `matrixEntropy_eq_zero_iff_binary`, `matrixEntropy_eq_zero_iff_permMatrix`,
  `matrixEntropy_pos_of_mem_doublyStochastic_not_perm`, `matrixEntropy_le_card_sq`,
  `quadPenalty_nonpos_of_mem_doublyStochastic`, `quadPenalty_eq_zero_iff_permMatrix`:
  Softassign, entropy, and quadratic penalty properties.
* `trace_transpose_mul_eq_sum_sum`, `permMatrix_apply`, `sum_sum_permMatrix_mul`,
  `trace_transpose_permMatrix_mul`, `softassign_wrong_entropy_sign_counterexample`,
  `softassign_objective_gap_eq_relEntropy`, `softassign_eq_unique_maximizer`,
  `softassign_eq_unique_maximizer_trace`: trace bridge, sign erratum, and variational uniqueness.
* `permMatrixWeight`, `maxPermWeight`, `assignmentValue_eq_maxPermWeight`,
  `sum_sum_mul_le_maxPermWeight`, `softassign_optimality_gap_le`,
  `tendsto_softassign_zero_of_unique_opt`, `ae_unique_maxPermWeight_and_tendsto_softassign_zero`,
  `row_argmax_invalid_cleanup_counterexample`: $O(\tau)$ optimality gap, deterministic and
  almost-sure zero-temperature convergence, and invalid clean-up witness.

## Source correspondence
* `IterativeGraphNormalization.tex` §7 L1341, L1387--1468.

## Formalization Notes
* §7 L1406: the variational formula for Softassign is written with `- h(D) / \tau` instead of
  `+ \tau h(D)`, which reverses the sign of the entropy regularizer (`h(D) \ge 0` on the
  Birkhoff polytope, vanishing only at permutation matrices);
  `softassign_wrong_entropy_sign_counterexample` refutes maximizing `Tr(D^T X) - h(D) / \tau` at
  `n = 2`, `X = 1`, `τ = 1`, while `softassign_eq_unique_maximizer` and
  `softassign_eq_unique_maximizer_trace` prove the corrected characterization for `+ \tau h(D)`.
-/

namespace Papers.arxiv_2012_07764

public section

open SimpleGraph Matrix Filter MeasureTheory

section SinkhornKnopp

/-- One Sinkhorn–Knopp step applying row normalization then column normalization: `𝒞(ℛ(A))`. -/
noncomputable def skStep {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  colNorm (rowNorm A)

theorem skStep_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    skStep A = colNorm (rowNorm A) := (rfl)

@[simp]
theorem skStep_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i j : ι) :
    skStep A i j = colNorm (rowNorm A) i j := (rfl)

/-- Alternate Sinkhorn–Knopp step applying column normalization then row normalization:
`ℛ(𝒞(A))`. -/
noncomputable def skStepAlt {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  rowNorm (colNorm A)

theorem skStepAlt_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    skStepAlt A = rowNorm (colNorm A) := (rfl)

@[simp]
theorem skStepAlt_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i j : ι) :
    skStepAlt A i j = rowNorm (colNorm A) i j := (rfl)

/-- Row normalization of a transpose equals the transpose of column normalization. -/
theorem rowNorm_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    rowNorm Aᵀ = (colNorm A)ᵀ := by
  ext j i; simp [rowNorm_apply, colNorm_apply, transpose_apply]

/-- Column normalization of a transpose equals the transpose of row normalization. -/
theorem colNorm_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    colNorm Aᵀ = (rowNorm A)ᵀ := by
  ext j i; simp [colNorm_apply, rowNorm_apply, transpose_apply]

/-- `skStep` on `A` equals the transpose of `skStepAlt` on `Aᵀ`. -/
theorem skStep_eq_transpose_skStepAlt {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    skStep A = (skStepAlt Aᵀ)ᵀ := by
  rw [skStep_def, skStepAlt_def, colNorm_transpose, rowNorm_transpose, transpose_transpose]

/-- Iterating `skStep` on `A` equals the transpose of iterating `skStepAlt` on `Aᵀ`. -/
theorem skStep_iterate_eq_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (k : ℕ) :
    skStep^[k] A = (skStepAlt^[k] Aᵀ)ᵀ := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      skStep_eq_transpose_skStepAlt, transpose_transpose]

private lemma skStepAlt_of_isDiagonalScaling {ι : Type*} [Fintype ι]
    {A P : Matrix ι ι ℝ} {r c : ι → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hP : Matrix.IsDiagonalScaling P A r c) :
    skStepAlt P = A.sinkhornPlan (fun _ ↦ 1) (fun _ ↦ 1) r := by
  have hP_eq := (Matrix.isDiagonalScaling_def _ _ _ _).1 hP
  let one : ι → ℝ := fun _ ↦ 1
  let v : ι → ℝ := Aᵀ.sinkhornUpdate one r
  have hcol : ∀ i j, colNorm P i j = r i * A i j * v j := fun i j ↦ by
    have hsum : ∑ i', P i' j = (Aᵀ *ᵥ r) j * c j := by
      simp_rw [hP_eq, ← Finset.sum_mul, Matrix.mulVec_apply_eq_sum]
      congr 1; exact Finset.sum_congr rfl fun i' _ ↦ by rw [Matrix.transpose_apply, mul_comm]
    have hvj : v j = 1 / (Aᵀ *ᵥ r) j := Matrix.sinkhornUpdate_apply Aᵀ one r j
    rw [colNorm_apply, hP_eq i j, hsum, mul_div_mul_right _ _ (hc j).ne', hvj, one_div,
      div_eq_mul_inv]
  ext i j
  have hrow_sum : ∑ j', colNorm P i j' = r i * (A *ᵥ v) i := by
    simp_rw [hcol, mul_assoc, ← Finset.mul_sum, Matrix.mulVec_apply_eq_sum]
  rw [skStepAlt_apply, rowNorm_apply, hcol i j, hrow_sum, Matrix.sinkhornPlan_apply,
    Matrix.sinkhornStep_def, mul_assoc (r i) (A i j) (v j), mul_div_mul_left _ _ (hr i).ne',
    Matrix.sinkhornUpdate_apply]
  change (A i j * v j) / (A *ᵥ v) i = (1 / (A *ᵥ v) i) * A i j * v j
  ring

/-- The `(k + 1)`-st iterate of `skStepAlt` on a strictly positive matrix `A` equals the `k`-th
multiplicative Sinkhorn plan `A.sinkhornPlan 1 1 ((A.sinkhornStep 1 1)^[k] 1)`. -/
theorem skStepAlt_iterate_eq_sinkhornPlan {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) (k : ℕ) :
    skStepAlt^[k + 1] A =
      A.sinkhornPlan (fun _ ↦ 1) (fun _ ↦ 1)
        ((A.sinkhornStep (fun _ ↦ 1) (fun _ ↦ 1))^[k] (fun _ ↦ 1)) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply]
    exact skStepAlt_of_isDiagonalScaling (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
      ((Matrix.isDiagonalScaling_def _ _ _ _).2 fun i j ↦ by simp)
  | succ k ih =>
    let one : ι → ℝ := fun _ ↦ 1
    let u : ι → ℝ := (A.sinkhornStep one one)^[k] one
    have hu : ∀ i, 0 < u i := Matrix.sinkhornStep_iterate_pos hA (fun _ ↦ zero_lt_one)
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) k
    have hstep : ∀ i, 0 < A.sinkhornStep one one u i :=
      Matrix.sinkhornStep_pos hA (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hu
    have hupd : ∀ j, 0 < Aᵀ.sinkhornUpdate one u j :=
      Matrix.sinkhornUpdate_pos (fun j i ↦ by simpa using hA i j) (fun _ ↦ zero_lt_one) hu
    rw [Function.iterate_succ_apply' skStepAlt (k + 1), ih,
      Function.iterate_succ_apply' (A.sinkhornStep one one) k]
    exact skStepAlt_of_isDiagonalScaling hstep hupd
      (Matrix.isDiagonalScaling_sinkhornPlan A one one u)

/-- For every entrywise strictly positive matrix `A`, `skStepAlt^[k] A` converges to
`(A.map Real.log).sinkhorn` as `k → ∞`. -/
theorem tendsto_skStepAlt_sinkhorn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) :
    Filter.Tendsto (fun k ↦ skStepAlt^[k] A)
      Filter.atTop (nhds ((A.map Real.log).sinkhorn)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hlim := Matrix.tendsto_sinkhornPlan_iterate_sinkhorn (A.map Real.log)
      (u₀ := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    rw [show (A.map Real.log).map Real.exp = A from by ext i j; exact Real.exp_log (hA i j)]
      at hlim
    exact hlim.congr fun k ↦ (skStepAlt_iterate_eq_sinkhornPlan hA k).symm

/-- For every entrywise strictly positive matrix `A`, `skStep^[k] A` converges to
`(A.map Real.log).sinkhorn` as `k → ∞`. -/
theorem tendsto_skStep_sinkhorn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) :
    Filter.Tendsto (fun k ↦ skStep^[k] A)
      Filter.atTop (nhds ((A.map Real.log).sinkhorn)) := by
  have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ Mᵀ) :=
    continuous_matrix fun i j ↦ continuous_apply_apply j i
  have ht' := hcont.continuousAt.tendsto.comp
    (tendsto_skStepAlt_sinkhorn (A := Aᵀ) fun j i ↦ hA i j)
  have hlog : (Aᵀ.map Real.log).sinkhorn = (A.map Real.log).sinkhornᵀ := by
    rw [show Aᵀ.map Real.log = (A.map Real.log)ᵀ from rfl, Matrix.sinkhorn_transpose]
  rw [hlog, Matrix.transpose_transpose] at ht'
  exact ht'.congr fun k ↦ (skStep_iterate_eq_transpose A k).symm

end SinkhornKnopp

section SoftassignAndRegularizers

/-- The Softassign operator `𝒮_τ(X) = sinkhorn ((1 / τ) • X)` at temperature `τ`. -/
noncomputable def softassign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.sinkhorn ((1 / τ) • X)

theorem softassign_def {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ℝ) (X : Matrix ι ι ℝ) :
    softassign τ X = Matrix.sinkhorn ((1 / τ) • X) := (rfl)

@[simp]
theorem softassign_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) (X : Matrix ι ι ℝ) (i j : ι) :
    softassign τ X i j = Matrix.sinkhorn (τ⁻¹ • X) i j := by
  rw [softassign_def, one_div]

/-- `softassign τ X` lies in the Birkhoff polytope `doublyStochastic ℝ ι`. -/
theorem softassign_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) (X : Matrix ι ι ℝ) : softassign τ X ∈ doublyStochastic ℝ ι :=
  softassign_def τ X ▸ Matrix.sinkhorn_mem_doublyStochastic ((1 / τ) • X)

/-- Every entry of `softassign τ X` is strictly positive. -/
theorem softassign_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) (X : Matrix ι ι ℝ) (i j : ι) : 0 < softassign τ X i j :=
  softassign_def τ X ▸ Matrix.sinkhorn_pos ((1 / τ) • X) i j

/-- Every entry of `softassign τ X` is nonnegative. -/
theorem softassign_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) (X : Matrix ι ι ℝ) (i j : ι) : 0 ≤ softassign τ X i j :=
  (softassign_pos τ X i j).le

/-- Every entry of `softassign τ X` is at most `1`. -/
theorem softassign_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) (X : Matrix ι ι ℝ) (i j : ι) : softassign τ X i j ≤ 1 :=
  softassign_def τ X ▸ Matrix.sinkhorn_le_one ((1 / τ) • X) i j

/-- Applying `skStepAlt` to the elementwise exponential `(X / τ).map Real.exp` converges to
`softassign τ X`. -/
theorem tendsto_skStepAlt_exp_softassign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) (X : Matrix ι ι ℝ) :
    Filter.Tendsto (fun k ↦ skStepAlt^[k] (((1 / τ) • X).map Real.exp))
      Filter.atTop (nhds (softassign τ X)) := by
  have hlog : (((1 / τ) • X).map Real.exp).map Real.log = (1 / τ) • X := by ext; simp
  simpa only [hlog, ← softassign_def] using
    tendsto_skStepAlt_sinkhorn (A := ((1 / τ) • X).map Real.exp) fun _ _ ↦ Real.exp_pos _

/-- Applying `skStep` to the elementwise exponential `(X / τ).map Real.exp` converges to
`softassign τ X`. -/
theorem tendsto_skStep_exp_softassign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) (X : Matrix ι ι ℝ) :
    Filter.Tendsto (fun k ↦ skStep^[k] (((1 / τ) • X).map Real.exp))
      Filter.atTop (nhds (softassign τ X)) := by
  have hlog : (((1 / τ) • X).map Real.exp).map Real.log = (1 / τ) • X := by ext; simp
  simpa only [hlog, ← softassign_def] using
    tendsto_skStep_sinkhorn (A := ((1 / τ) • X).map Real.exp) fun _ _ ↦ Real.exp_pos _

/-- Entry formula for a permutation matrix: `σ.permMatrix ℝ i j = if σ i = j then 1 else 0`. -/
theorem permMatrix_apply {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- Matrix Shannon entropy `h(D) = - ∑ i, ∑ j, D i j * Real.log (D i j)`. -/
noncomputable def matrixEntropy {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, Real.negMulLog (D i j)

theorem matrixEntropy_def {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) :
    matrixEntropy D = ∑ i : ι, ∑ j : ι, Real.negMulLog (D i j) := (rfl)

/-- Quadratic binary-enforcement penalty `q(D) = - ∑ i, ∑ j, D i j * (1 - D i j)`. -/
noncomputable def quadPenalty {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) : ℝ :=
  - ∑ i : ι, ∑ j : ι, D i j * (1 - D i j)

theorem quadPenalty_def {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) :
    quadPenalty D = - ∑ i : ι, ∑ j : ι, D i j * (1 - D i j) := (rfl)

/-- The matrix entropy of a doubly stochastic matrix is nonnegative. -/
theorem matrixEntropy_nonneg_of_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D ∈ doublyStochastic ℝ ι) : 0 ≤ matrixEntropy D := by
  rw [matrixEntropy_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Real.negMulLog_nonneg (nonneg_of_mem_doublyStochastic hD) (le_one_of_mem_doublyStochastic hD)

/-- For a matrix with entries in `[0, 1]`, `matrixEntropy D = 0` iff `D` is `{0, 1}`-valued. -/
theorem matrixEntropy_eq_zero_iff_binary {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) :
    matrixEntropy D = 0 ↔ ∀ i j, D i j = 0 ∨ D i j = 1 := by
  have hnn : ∀ i j, 0 ≤ Real.negMulLog (D i j) := fun i j ↦
    Real.negMulLog_nonneg (hD i j).1 (hD i j).2
  refine ⟨fun hzero i j ↦ ?_, fun hbin ↦ ?_⟩
  · rw [matrixEntropy_def, Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ hnn i' j'] at hzero
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hnn i j').mp
      (hzero i (Finset.mem_univ i))
    by_contra hne; rw [not_or] at hne
    have hpos : 0 < Real.negMulLog (D i j) := (congrFun Real.negMulLog_eq_neg (D i j)) ▸
      neg_pos.mpr (Real.mul_log_neg (lt_of_le_of_ne (hD i j).1 (Ne.symm hne.1))
        (lt_of_le_of_ne (hD i j).2 hne.2))
    exact hpos.ne' (hrow j (Finset.mem_univ j))
  · rw [matrixEntropy_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rcases hbin i j with h | h <;> simp [h]

/-- For a doubly stochastic matrix `D`, `matrixEntropy D = 0` iff `D` is a permutation matrix. -/
theorem matrixEntropy_eq_zero_iff_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D ∈ doublyStochastic ℝ ι) :
    matrixEntropy D = 0 ↔ ∃ σ : Equiv.Perm ι, D = σ.permMatrix ℝ := by
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · exact (isPerfectMatching_iff_permMatrix ((matrixEntropy_eq_zero_iff_binary fun _ _ ↦
      ⟨nonneg_of_mem_doublyStochastic hD, le_one_of_mem_doublyStochastic hD⟩).mp hzero)).mp hD
  · rintro ⟨σ, rfl⟩
    refine (matrixEntropy_eq_zero_iff_binary fun _ _ ↦
      ⟨nonneg_of_mem_doublyStochastic permMatrix_mem_doublyStochastic,
        le_one_of_mem_doublyStochastic permMatrix_mem_doublyStochastic⟩).mpr fun i j ↦ ?_
    simp only [permMatrix_apply]; split_ifs <;> simp

/-- A doubly stochastic matrix that is not a permutation matrix has strictly positive entropy. -/
theorem matrixEntropy_pos_of_mem_doublyStochastic_not_perm {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D ∈ doublyStochastic ℝ ι)
    (hnot : ∀ σ : Equiv.Perm ι, D ≠ σ.permMatrix ℝ) : 0 < matrixEntropy D :=
  lt_of_le_of_ne (matrixEntropy_nonneg_of_mem_doublyStochastic hD) fun hzero ↦
    let ⟨σ, hσ⟩ := (matrixEntropy_eq_zero_iff_permMatrix hD).mp hzero.symm; hnot σ hσ

/-- For any entrywise nonnegative matrix `D`, `matrixEntropy D ≤ (Fintype.card ι : ℝ) ^ 2`. -/
theorem matrixEntropy_le_card_sq {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    (hD : ∀ i j, 0 ≤ D i j) : matrixEntropy D ≤ (Fintype.card ι : ℝ) ^ 2 := by
  rw [matrixEntropy_def]
  exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
    linarith [Real.negMulLog_le_one_sub_self (hD i j), hD i j]).trans_eq
    (by simp [sq] : ∑ _i : ι, ∑ _j : ι, (1 : ℝ) = (Fintype.card ι : ℝ) ^ 2)

/-- The quadratic penalty of a doubly stochastic matrix is nonpositive. -/
theorem quadPenalty_nonpos_of_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D ∈ doublyStochastic ℝ ι) : quadPenalty D ≤ 0 := by
  rw [quadPenalty_def, neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (nonneg_of_mem_doublyStochastic hD) (sub_nonneg.mpr (le_one_of_mem_doublyStochastic hD))

/-- For a doubly stochastic matrix `D`, `quadPenalty D = 0` iff `D` is a permutation matrix. -/
theorem quadPenalty_eq_zero_iff_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D ∈ doublyStochastic ℝ ι) :
    quadPenalty D = 0 ↔ ∃ σ : Equiv.Perm ι, D = σ.permMatrix ℝ := by
  have hnn : ∀ i j, 0 ≤ D i j * (1 - D i j) := fun _ _ ↦
    mul_nonneg (nonneg_of_mem_doublyStochastic hD)
      (sub_nonneg.mpr (le_one_of_mem_doublyStochastic hD))
  refine ⟨fun hzero ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · rw [quadPenalty_def, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hnn i j] at hzero
    refine (isPerfectMatching_iff_permMatrix fun i j ↦ ?_).mp hD
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hnn i j').mp
      (hzero i (Finset.mem_univ i))
    exact (mul_eq_zero.mp (hrow j (Finset.mem_univ j))).imp_right
      fun h1 ↦ (sub_eq_zero.mp h1).symm
  · rw [hσ, quadPenalty_def, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [permMatrix_apply]; split_ifs <;> simp

end SoftassignAndRegularizers

section VariationalCharacterization

/-- Frobenius inner product written via matrix trace:
`Matrix.trace (Dᵀ * X) = ∑ i, ∑ j, D i j * X i j`. -/
theorem trace_transpose_mul_eq_sum_sum {ι : Type*} [Fintype ι] (D X : Matrix ι ι ℝ) :
    Matrix.trace (Dᵀ * X) = ∑ i : ι, ∑ j : ι, D i j * X i j := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Sum of `X` against a permutation matrix equals the permutation trace `∑ i, X i (σ i)`. -/
theorem sum_sum_permMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    ∑ i : ι, ∑ j : ι, σ.permMatrix ℝ i j * X i j = ∑ i : ι, X i (σ i) :=
  Finset.sum_congr rfl fun i _ ↦ by simp

/-- Trace of `(σ.permMatrix ℝ)ᵀ * X` equals the permutation weight `∑ i, X i (σ i)`. -/
theorem trace_transpose_permMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    Matrix.trace ((σ.permMatrix ℝ)ᵀ * X) = ∑ i : ι, X i (σ i) := by
  rw [trace_transpose_mul_eq_sum_sum, sum_sum_permMatrix_mul]

/-- Sign erratum counterexample: subtracting the entropy (`Tr(D^T X) - h(D) / τ`) strictly
favors the identity matrix over `softassign 1 X` for `X = 1 : Matrix (Fin 2) (Fin 2) ℝ` and
`τ = 1`. -/
theorem softassign_wrong_entropy_sign_counterexample :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∑ i : Fin 2, ∑ j : Fin 2, softassign 1 X i j * X i j - matrixEntropy (softassign 1 X) / 1 <
      ∑ i : Fin 2, ∑ j : Fin 2,
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * X i j -
        matrixEntropy (1 : Matrix (Fin 2) (Fin 2) ℝ) / 1 := by
  intro X
  have hS_ds := softassign_mem_doublyStochastic 1 X
  have hS_ent := matrixEntropy_nonneg_of_mem_doublyStochastic hS_ds
  have hrow : ∀ i : Fin 2, softassign 1 X i 0 + softassign 1 X i 1 = 1 := fun i ↦ by
    rw [← Fin.sum_univ_two]; exact sum_row_of_mem_doublyStochastic hS_ds i
  have hS00 : softassign 1 X 0 0 < 1 := by linarith [hrow 0, softassign_pos 1 X 0 1]
  have hS11 : softassign 1 X 1 1 < 1 := by linarith [hrow 1, softassign_pos 1 X 1 0]
  have hlhs : ∑ i : Fin 2, ∑ j : Fin 2, softassign 1 X i j * X i j =
      softassign 1 X 0 0 + softassign 1 X 1 1 := by simp [X, Fin.sum_univ_two, Matrix.one_apply]
  have hrhs : ∑ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * X i j = 2 := by
    simp [X, Matrix.one_apply]
  have hent1 : matrixEntropy (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 :=
    (matrixEntropy_eq_zero_iff_permMatrix (Submonoid.one_mem _)).mpr
      ⟨1, Matrix.permMatrix_one.symm⟩
  rw [hlhs, hrhs, hent1]; linarith

/-- Exact Pythagorean identity for the entropy-regularized objective: for `τ > 0` and any doubly
stochastic `D`, the objective gap at `softassign τ X` equals `τ * Matrix.relEntropy D
(softassign τ X)`. -/
theorem softassign_objective_gap_eq_relEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ℝ} (hτ : 0 < τ) (X : Matrix ι ι ℝ) {D : Matrix ι ι ℝ} (hD : D ∈ doublyStochastic ℝ ι) :
    (∑ i : ι, ∑ j : ι, softassign τ X i j * X i j + τ * matrixEntropy (softassign τ X)) -
        (∑ i : ι, ∑ j : ι, D i j * X i j + τ * matrixEntropy D) =
      τ * Matrix.relEntropy D (softassign τ X) := by
  let S : Matrix ι ι ℝ := softassign τ X
  let K : Matrix ι ι ℝ := ((1 / τ) • X).map Real.exp
  have hrel_eval : ∀ Q : Matrix ι ι ℝ,
      τ * Matrix.relEntropy Q K =
        -(∑ i : ι, ∑ j : ι, Q i j * X i j + τ * matrixEntropy Q) := fun Q ↦ by
    rw [Matrix.relEntropy_def, matrixEntropy_def, Finset.mul_sum]
    have hterm : ∀ i, τ * ∑ j : ι, (Q i j * Real.log (Q i j) - Q i j * Real.log (K i j)) =
        -((∑ j : ι, Q i j * X i j) + τ * ∑ j : ι, Real.negMulLog (Q i j)) := fun i ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, neg_add, ← Finset.sum_neg_distrib,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlogK : Real.log (K i j) = (1 / τ) * X i j := by simp [K]
      have hτ_ne : τ ≠ 0 := hτ.ne'
      rw [hlogK, Real.negMulLog_eq_neg]; field_simp; ring
    simp_rw [hterm, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_add_distrib]
  obtain ⟨u, v, hu, hv, hscal⟩ := Matrix.isDiagonalScaling_sinkhorn ((1 / τ) • X)
  have hS_scal : Matrix.IsDiagonalScaling S K u v := by simpa [S, K, softassign_def] using hscal
  have hm : ∀ {Q : Matrix ι ι ℝ}, Q ∈ doublyStochastic ℝ ι →
      Matrix.HasMarginals Q (fun _ ↦ 1) (fun _ ↦ 1) := fun hQ ↦
    (Matrix.hasMarginals_def _ _ _).2
      ⟨sum_row_of_mem_doublyStochastic hQ, sum_col_of_mem_doublyStochastic hQ⟩
  have hpyth := hS_scal.relEntropy_eq_relEntropy_add (fun _ _ ↦ Real.exp_ne_zero _)
    (fun i ↦ (hu i).ne') (fun j ↦ (hv j).ne') (hm (softassign_mem_doublyStochastic τ X)) (hm hD)
  have hpyth_τ : τ * Matrix.relEntropy D K =
      τ * Matrix.relEntropy D (softassign τ X) + τ * Matrix.relEntropy (softassign τ X) K := by
    dsimp only [S] at hpyth; rw [hpyth, mul_add]
  have h1 := hrel_eval S; have h2 := hrel_eval D
  dsimp only [S] at h1; linarith

/-- Variational characterization of Softassign: for `τ > 0`, `softassign τ X` is the unique
maximizer of `∑ i, ∑ j, D i j * X i j + τ * matrixEntropy D` over the Birkhoff polytope
`doublyStochastic ℝ ι`. -/
theorem softassign_eq_unique_maximizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ℝ} (hτ : 0 < τ) (X : Matrix ι ι ℝ) {D : Matrix ι ι ℝ} (hD : D ∈ doublyStochastic ℝ ι) :
    (∑ i : ι, ∑ j : ι, D i j * X i j + τ * matrixEntropy D ≤
        ∑ i : ι, ∑ j : ι, softassign τ X i j * X i j + τ * matrixEntropy (softassign τ X)) ∧
      (∑ i : ι, ∑ j : ι, D i j * X i j + τ * matrixEntropy D =
          ∑ i : ι, ∑ j : ι, softassign τ X i j * X i j + τ * matrixEntropy (softassign τ X) ↔
        D = softassign τ X) := by
  let S : Matrix ι ι ℝ := softassign τ X
  have hD_nn : ∀ i j, 0 ≤ D i j := fun _ _ ↦ nonneg_of_mem_doublyStochastic hD
  have hS_pos : ∀ i j, 0 < S i j := fun i j ↦ softassign_pos τ X i j
  have hmass : ∑ i : ι, ∑ j : ι, D i j = ∑ i : ι, ∑ j : ι, S i j := by
    dsimp only [S]; simp only [sum_row_of_mem_doublyStochastic hD,
      sum_row_of_mem_doublyStochastic (softassign_mem_doublyStochastic τ X)]
  have hgap := softassign_objective_gap_eq_relEntropy hτ X hD
  refine ⟨by linarith [mul_nonneg hτ.le (Matrix.relEntropy_nonneg hD_nn hS_pos hmass)],
    ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩⟩
  exact (Matrix.relEntropy_eq_zero_iff hD_nn hS_pos hmass).mp
    ((mul_eq_zero.mp (by linarith : τ * Matrix.relEntropy D S = 0)).resolve_left hτ.ne')

/-- Trace form of `softassign_eq_unique_maximizer`: for `τ > 0`, `softassign τ X` is the unique
maximizer of `Matrix.trace (Dᵀ * X) + τ * matrixEntropy D` on `doublyStochastic ℝ ι`. -/
theorem softassign_eq_unique_maximizer_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ℝ} (hτ : 0 < τ) (X : Matrix ι ι ℝ) {D : Matrix ι ι ℝ}
    (hD : D ∈ doublyStochastic ℝ ι) :
    (Matrix.trace (Dᵀ * X) + τ * matrixEntropy D ≤
        Matrix.trace ((softassign τ X)ᵀ * X) + τ * matrixEntropy (softassign τ X)) ∧
      (Matrix.trace (Dᵀ * X) + τ * matrixEntropy D =
          Matrix.trace ((softassign τ X)ᵀ * X) + τ * matrixEntropy (softassign τ X) ↔
        D = softassign τ X) := by
  simpa only [trace_transpose_mul_eq_sum_sum] using softassign_eq_unique_maximizer hτ X hD

end VariationalCharacterization

section ZeroTemperatureLimit

/-- Total weight of permutation `σ` under weight matrix `X`: `∑ i, X i (σ i)`. -/
noncomputable def permMatrixWeight {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ)
    (σ : Equiv.Perm ι) : ℝ :=
  ∑ i : ι, X i (σ i)

theorem permMatrixWeight_def {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    permMatrixWeight X σ = ∑ i : ι, X i (σ i) := (rfl)

/-- Bridge between `permMatrixWeight` and `Matrix.trace ((σ.permMatrix ℝ)ᵀ * X)`. -/
theorem permMatrixWeight_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    permMatrixWeight X σ = Matrix.trace ((σ.permMatrix ℝ)ᵀ * X) := by
  rw [permMatrixWeight_def, trace_transpose_permMatrix_mul]

/-- Maximum permutation assignment weight `max_{σ ∈ S_ι} ∑ i, X i (σ i)`. -/
noncomputable def maxPermWeight {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty (permMatrixWeight X)

/-- `maxPermWeight X` equals the `sup'` over any `Fintype (Equiv.Perm ι)` instance. -/
theorem maxPermWeight_eq_sup' {ι : Type*} [Fintype ι] [Fintype (Equiv.Perm ι)]
    (X : Matrix ι ι ℝ) :
    maxPermWeight X = Finset.univ.sup' Finset.univ_nonempty (permMatrixWeight X) := by
  rw [maxPermWeight]; convert rfl

/-- Every permutation weight is bounded above by `maxPermWeight X`. -/
theorem permMatrixWeight_le_maxPermWeight {ι : Type*} [Fintype ι]
    (X : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    permMatrixWeight X σ ≤ maxPermWeight X := by
  classical exact (maxPermWeight_eq_sup' X).symm ▸
    Finset.le_sup' (permMatrixWeight X) (Finset.mem_univ σ)

/-- There exists a permutation attaining `maxPermWeight X`. -/
theorem exists_perm_eq_maxPermWeight {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) :
    ∃ σ : Equiv.Perm ι, permMatrixWeight X σ = maxPermWeight X := by
  classical
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (permMatrixWeight X)
  exact ⟨σ, by rw [maxPermWeight_eq_sup', hσ]⟩

/-- For an entrywise nonnegative weight matrix `X`, `assignmentValue X = maxPermWeight X`. -/
theorem assignmentValue_eq_maxPermWeight {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : ∀ i j, 0 ≤ X i j) :
    assignmentValue X = maxPermWeight X := by
  classical exact (assignmentValue_eq_sup_perm hX).trans (maxPermWeight_eq_sup' X).symm

private lemma sum_sum_conv_perm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : Equiv.Perm ι → ℝ} {D X : Matrix ι ι ℝ}
    (hw : ∑ σ : Equiv.Perm ι, w σ • σ.permMatrix ℝ = D) :
    ∑ i : ι, ∑ j : ι, D i j * X i j = ∑ σ : Equiv.Perm ι, w σ * permMatrixWeight X σ := by
  have hD : ∀ i j, D i j = ∑ σ : Equiv.Perm ι, w σ * σ.permMatrix ℝ i j := fun i j ↦ by
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      (congrFun (congrFun hw i) j).symm
  calc ∑ i : ι, ∑ j : ι, D i j * X i j
      = ∑ i : ι, ∑ σ : Equiv.Perm ι, ∑ j : ι, w σ * (σ.permMatrix ℝ i j * X i j) :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp_rw [hD, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    _ = ∑ σ : Equiv.Perm ι, ∑ i : ι, ∑ j : ι, w σ * (σ.permMatrix ℝ i j * X i j) :=
        Finset.sum_comm
    _ = ∑ σ : Equiv.Perm ι, w σ * permMatrixWeight X σ := Finset.sum_congr rfl fun σ _ ↦ by
        simp_rw [← Finset.mul_sum, sum_sum_permMatrix_mul, permMatrixWeight_def]

/-- Every doubly stochastic matrix `D` satisfies `∑ i, ∑ j, D i j * X i j ≤ maxPermWeight X`. -/
theorem sum_sum_mul_le_maxPermWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D ∈ doublyStochastic ℝ ι) (X : Matrix ι ι ℝ) :
    ∑ i : ι, ∑ j : ι, D i j * X i j ≤ maxPermWeight X := by
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  rw [sum_sum_conv_perm_eq hw_eq]
  exact (Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
    (permMatrixWeight_le_maxPermWeight X σ) (hw_nn σ)).trans_eq
    (by rw [← Finset.sum_mul, hw_sum, one_mul])

/-- Zero-temperature `O(τ)` optimality gap bound: for `τ > 0`,
`0 ≤ maxPermWeight X - Tr(softassign τ X ^ T * X) ≤ τ * h(softassign τ X) ≤ τ * card ι ^ 2`. -/
theorem softassign_optimality_gap_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ℝ} (hτ : 0 < τ) (X : Matrix ι ι ℝ) :
    0 ≤ maxPermWeight X - ∑ i : ι, ∑ j : ι, softassign τ X i j * X i j ∧
      maxPermWeight X - ∑ i : ι, ∑ j : ι, softassign τ X i j * X i j ≤
        τ * matrixEntropy (softassign τ X) ∧
      maxPermWeight X - ∑ i : ι, ∑ j : ι, softassign τ X i j * X i j ≤
        τ * ((Fintype.card ι : ℝ) ^ 2) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_eq_maxPermWeight X
  have hmax := (softassign_eq_unique_maximizer hτ X (D := σ₀.permMatrix ℝ)
    permMatrix_mem_doublyStochastic).1
  rw [sum_sum_permMatrix_mul, ← permMatrixWeight_def, hσ₀,
    (matrixEntropy_eq_zero_iff_permMatrix permMatrix_mem_doublyStochastic).mpr ⟨σ₀, rfl⟩,
    mul_zero, add_zero] at hmax
  have hmid : maxPermWeight X - ∑ i : ι, ∑ j : ι, softassign τ X i j * X i j ≤
      τ * matrixEntropy (softassign τ X) := by linarith
  exact ⟨sub_nonneg.mpr (sum_sum_mul_le_maxPermWeight (softassign_mem_doublyStochastic τ X) X),
    hmid, hmid.trans (mul_le_mul_of_nonneg_left
      (matrixEntropy_le_card_sq (softassign_nonneg τ X)) hτ.le)⟩

private lemma sum_mul_sub_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ₀ : Equiv.Perm ι) (w f : Equiv.Perm ι → ℝ) (hw : ∑ σ, w σ = 1) :
    ∑ σ : Equiv.Perm ι, w σ * f σ - f σ₀ =
      ∑ σ ∈ Finset.univ.erase σ₀, w σ * (f σ - f σ₀) := by
  calc ∑ σ, w σ * f σ - f σ₀
      = ∑ σ, w σ * f σ - ∑ σ, w σ * f σ₀ := by rw [← Finset.sum_mul, hw, one_mul]
    _ = ∑ σ ∈ Finset.univ.erase σ₀, w σ * (f σ - f σ₀) := by
        rw [← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ₀), sub_self, zero_add]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Deterministic zero-temperature convergence: if `σ₀` strictly maximizes `permMatrixWeight X`,
then `softassign τ X → σ₀.permMatrix ℝ` as `τ → 0⁺`. -/
theorem tendsto_softassign_zero_of_unique_opt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} {σ₀ : Equiv.Perm ι}
    (hmax : ∀ σ : Equiv.Perm ι, σ ≠ σ₀ → permMatrixWeight X σ < permMatrixWeight X σ₀) :
    Filter.Tendsto (fun τ ↦ softassign τ X)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ₀.permMatrix ℝ)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact tendsto_pi_nhds.2 fun i ↦ isEmptyElim i
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  let T : Finset (Equiv.Perm ι) := Finset.univ.erase σ₀
  by_cases hT : T.Nonempty
  · let δ : ℝ := T.inf' hT fun σ ↦ permMatrixWeight X σ₀ - permMatrixWeight X σ
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hT).mpr fun σ hσ ↦
      sub_pos.mpr (hmax σ (Finset.ne_of_mem_erase hσ))
    have hmax_eq : maxPermWeight X = permMatrixWeight X σ₀ := by
      rw [maxPermWeight_eq_sup']
      exact le_antisymm (Finset.sup'_le _ _ fun σ _ ↦ if hσ : σ = σ₀ then hσ ▸ le_rfl
        else (hmax σ hσ).le) (Finset.le_sup' (permMatrixWeight X) (Finset.mem_univ σ₀))
    let C : ℝ := (Fintype.card ι : ℝ) ^ 2 / δ
    have hbound : ∀ τ : ℝ, 0 < τ → |softassign τ X i j - σ₀.permMatrix ℝ i j| ≤ C * τ := by
      intro τ hτ
      obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ :=
        exists_eq_sum_perm_of_mem_doublyStochastic (softassign_mem_doublyStochastic τ X)
      have hS_entry : softassign τ X i j = ∑ σ : Equiv.Perm ι, w σ * σ.permMatrix ℝ i j := by
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
          (congrFun (congrFun hw_eq i) j).symm
      have habs_le : |softassign τ X i j - σ₀.permMatrix ℝ i j| ≤ ∑ σ ∈ T, w σ := by
        rw [hS_entry, sum_mul_sub_erase σ₀ w (fun σ ↦ σ.permMatrix ℝ i j) hw_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hw_nn σ)]
        exact mul_le_of_le_one_right (hw_nn σ)
          (by simp only [permMatrix_apply]; split_ifs <;> norm_num)
      have hgap_eq : maxPermWeight X - ∑ r : ι, ∑ c : ι, softassign τ X r c * X r c =
          ∑ σ ∈ T, w σ * (permMatrixWeight X σ₀ - permMatrixWeight X σ) := by
        rw [hmax_eq, sum_sum_conv_perm_eq hw_eq, ← neg_sub (∑ σ, w σ * permMatrixWeight X σ),
          sum_mul_sub_erase σ₀ w (permMatrixWeight X) hw_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hgap_lower : (∑ σ ∈ T, w σ) * δ ≤
          maxPermWeight X - ∑ r : ι, ∑ c : ι, softassign τ X r c * X r c := by
        rw [hgap_eq, Finset.sum_mul]
        exact Finset.sum_le_sum fun σ hσ ↦ mul_le_mul_of_nonneg_left
          (Finset.inf'_le (fun s ↦ permMatrixWeight X σ₀ - permMatrixWeight X s) hσ) (hw_nn σ)
      exact habs_le.trans (((le_div_iff₀ hδ_pos).mpr
        (hgap_lower.trans (softassign_optimality_gap_le hτ X).2.2)).trans_eq (by dsimp [C]; ring))
    have hupper : Filter.Tendsto (fun τ : ℝ ↦ C * τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [mul_zero, id_eq] using
        ((tendsto_id : Filter.Tendsto id (nhds (0 : ℝ)) (nhds 0)).const_mul C).mono_left
          nhdsWithin_le_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (eventually_nhdsWithin_of_forall hbound)
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    refine Filter.Tendsto.congr (fun τ ↦ ?_) tendsto_const_nhds
    obtain ⟨w, _, hw_sum, hw_eq⟩ :=
      exists_eq_sum_perm_of_mem_doublyStochastic (softassign_mem_doublyStochastic τ X)
    have hw0 : w σ₀ = 1 := by
      have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ σ₀)
      change w σ₀ + ∑ σ ∈ T, w σ = ∑ σ, w σ at hadd
      rwa [hT, Finset.sum_empty, add_zero, hw_sum] at hadd
    rw [← hw_eq, ← Finset.add_sum_erase Finset.univ
      (fun σ : Equiv.Perm ι ↦ w σ • σ.permMatrix ℝ) (Finset.mem_univ σ₀)]
    change σ₀.permMatrix ℝ i j = (w σ₀ • σ₀.permMatrix ℝ + ∑ σ ∈ T, w σ • σ.permMatrix ℝ) i j
    rw [hT, Finset.sum_empty, add_zero, hw0, one_smul]

private lemma ae_permMatrixWeight_ne_of_ne {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    (X : ι → ι → Ω → ℝ) (hindep : ProbabilityTheory.iIndepFun (Function.uncurry X) ℙ)
    (hmeas : ∀ i j, AEMeasurable (X i j) ℙ)
    (hac : ∀ i j, ℙ.map (X i j) ≪ MeasureTheory.volume)
    {σ τ : Equiv.Perm ι} (hστ : σ ≠ τ) :
    ∀ᵐ ω ∂ℙ, permMatrixWeight (fun i j ↦ X i j ω) σ ≠
      permMatrixWeight (fun i j ↦ X i j ω) τ := by
  let Y : Ω → (ι × ι → ℝ) := fun ω p ↦ X p.1 p.2 ω
  have hY_aem : AEMeasurable Y ℙ := aemeasurable_pi_iff.mpr fun p ↦ hmeas p.1 p.2
  have hmap_ac : ℙ.map Y ≪ (MeasureTheory.volume : MeasureTheory.Measure (ι × ι → ℝ)) := by
    rw [show ℙ.map Y = MeasureTheory.Measure.pi (fun p : ι × ι ↦ ℙ.map (X p.1 p.2)) from
      hindep.map_fun_eq_pi_map fun p ↦ hmeas p.1 p.2, MeasureTheory.volume_pi]
    exact MeasureTheory.Measure.AbsolutelyContinuous.pi fun p ↦ hac p.1 p.2
  let L : (ι × ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (∑ i : ι, v (i, σ i)) - ∑ i : ι, v (i, τ i)
      map_add' := fun u v ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring }
  have hker : LinearMap.ker L ≠ ⊤ := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, σ i₀ ≠ τ i₀ := not_forall.mp fun h ↦ hστ (Equiv.ext h)
    classical
    let v₀ : ι × ι → ℝ := Pi.single (i₀, σ i₀) 1
    have hL1 : ∑ i : ι, v₀ (i, σ i) = 1 :=
      (Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀) fun i _ hi ↦
        Pi.single_eq_of_ne (by simp [hi]) _).trans (Pi.single_eq_same _ _)
    have hL2 : ∑ i : ι, v₀ (i, τ i) = 0 := Finset.sum_eq_zero fun i _ ↦
      Pi.single_eq_of_ne (fun h ↦ by
        have ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1] at h2; exact hi₀ h2.symm) _
    intro htop
    have hv₀ : L v₀ = 0 := (LinearMap.mem_ker).mp (htop ▸ Submodule.mem_top)
    have hL : L v₀ = 1 := by
      change (∑ i : ι, v₀ (i, σ i)) - ∑ i : ι, v₀ (i, τ i) = 1; linarith
    linarith
  rw [MeasureTheory.ae_iff]
  convert MeasureTheory.Measure.preimage_null_of_map_null hY_aem
    (hmap_ac (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hker)) using 2
  ext ω; simp only [Set.mem_ofPred_eq, Classical.not_not, Set.mem_preimage, SetLike.mem_coe,
    LinearMap.mem_ker]; exact sub_eq_zero.symm

/-- Almost-sure convergence of Softassign at zero temperature: if the entries `X i j` are
independent and their laws are absolutely continuous with respect to Lebesgue measure on `ℝ`, then
almost surely there is a unique optimal permutation `σ₀` and `softassign t X → σ₀.permMatrix ℝ`
as `t → 0⁺`. -/
theorem ae_unique_maxPermWeight_and_tendsto_softassign_zero {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] (X : ι → ι → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (Function.uncurry X) ℙ)
    (hmeas : ∀ i j, AEMeasurable (X i j) ℙ)
    (hac : ∀ i j, ℙ.map (X i j) ≪ MeasureTheory.volume) :
    ∀ᵐ ω ∂ℙ, ∃ σ₀ : Equiv.Perm ι,
      (∀ τ : Equiv.Perm ι, τ ≠ σ₀ →
        permMatrixWeight (fun i j ↦ X i j ω) τ <
          permMatrixWeight (fun i j ↦ X i j ω) σ₀) ∧
      Filter.Tendsto (fun t ↦ softassign t (fun i j ↦ X i j ω))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ₀.permMatrix ℝ)) := by
  have hall : ∀ᵐ ω ∂ℙ, ∀ σ τ : Equiv.Perm ι, σ ≠ τ →
      permMatrixWeight (fun i j ↦ X i j ω) σ ≠ permMatrixWeight (fun i j ↦ X i j ω) τ := by
    rw [MeasureTheory.ae_all_iff]; intro σ; rw [MeasureTheory.ae_all_iff]; intro τ
    by_cases hστ : σ = τ
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hστ hne
    · exact (ae_permMatrixWeight_ne_of_ne X hindep hmeas hac hστ).mono fun _ h _ ↦ h
  filter_upwards [hall] with ω hdistinct
  obtain ⟨σ₀, _, hσ₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (permMatrixWeight (fun i j ↦ X i j ω))
  have hmax : ∀ τ ≠ σ₀, permMatrixWeight (fun i j ↦ X i j ω) τ <
      permMatrixWeight (fun i j ↦ X i j ω) σ₀ := fun τ hτ ↦ lt_of_le_of_ne
    (hσ₀ ▸ Finset.le_sup' (permMatrixWeight (fun i j ↦ X i j ω)) (Finset.mem_univ τ))
    (hdistinct τ σ₀ hτ)
  exact ⟨σ₀, hmax, tendsto_softassign_zero_of_unique_opt hmax⟩

/-- Counterexample showing that row-wise argmax clean-up is invalid: for `A = !![2, 0; 1, 0]`,
picking each row's unique maximum selects column `0` twice, failing injectivity and yielding
weight `3 > assignmentValue A = 2`. -/
theorem row_argmax_invalid_cleanup_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 1, 0]
    let f : Fin 2 → Fin 2 := fun _ ↦ 0
    (∀ i j, 0 ≤ A i j) ∧ assignmentValue A = 2 ∧
      (∀ i j, j ≠ f i → A i j < A i (f i)) ∧ ¬ Function.Injective f ∧
      ∑ i : Fin 2, A i (f i) = 3 ∧ assignmentValue A < ∑ i : Fin 2, A i (f i) := by
  intro A f
  have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  have hval : assignmentValue A = 2 := by
    rw [assignmentValue_eq_sup_perm hnn]
    refine le_antisymm (Finset.sup'_le _ _ fun σ _ ↦ ?_) ?_
    · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0 | h0 <;>
        rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with h1 | h1 <;> simp_all [A, Fin.sum_univ_two]
    · exact (Finset.le_sup' (fun σ : Equiv.Perm (Fin 2) ↦ ∑ i, A i (σ i))
        (Finset.mem_univ 1)).trans_eq' (by simp [A, Fin.sum_univ_two])
  have hsum_f : ∑ i : Fin 2, A i (f i) = 3 := by simp [A, f, Fin.sum_univ_two]; norm_num
  exact ⟨hnn, hval, fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [A, f],
    fun hinj ↦ absurd (hinj rfl : (0 : Fin 2) = 1) (by decide), hsum_f, by linarith⟩

end ZeroTemperatureLimit

end

end Papers.arxiv_2012_07764
