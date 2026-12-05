module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Aldaghri, Hessam Mahdavifar, Ahmad
   Beirami, "Coded Machine Unlearning", arXiv:2012.15721 (v1), https://arxiv.org/abs/2012.15721,
   DOI: https://doi.org/10.1109/ACCESS.2021.3090019. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15721.UnlearningProtocol

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Unlearning Efficiency, Row-Deletion Equivalence, Warm-Start Analysis, and Witnesses

This module formalizes the remaining theoretical analyses of Section 2.2.2 of `arXiv:2012.15721v1`
and provides non-degenerate intended-domain witnesses instantiating
`lemma1_perfect_machine_unlearning` in both the ridge ($\alpha > 0$) and full-column-rank ordinary
least-squares ($\alpha = 0$) regimes under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_15721.zeroRowX`, `Papers.arxiv_2012_15721.zeroRowY`,
  `Papers.arxiv_2012_15721.deleteRowX`, `Papers.arxiv_2012_15721.deleteRowY`,
  `Papers.arxiv_2012_15721.ridgeObjective_zeroRow_eq_deleteRow`,
  `Papers.arxiv_2012_15721.ridgeMatrix_zeroRow_eq_deleteRow`,
  `Papers.arxiv_2012_15721.ridgeEstimate_zeroRow_eq_deleteRow`:
  exact equivalence between zeroing out a removed sample row and physical row deletion in
  `ProbabilityTheory.ridgeObjective` and `ProbabilityTheory.ridgeEstimate`.
* `Papers.arxiv_2012_15721.sum_card_affectedCodedShards_singleton`,
  `Papers.arxiv_2012_15721.avg_affectedCodedShards_eq_mul_matrixDensity`,
  `Papers.arxiv_2012_15721.card_affectedCodedShards_assignmentGeneratorMatrix_singleton`:
  average number of retrained weak learners $r \rho$ and single-learner retraining at minimum
  density $\rho = 1/r$ (Section 2.2.2, line 609).
* `Papers.arxiv_2012_15721.warmStart_eq_ridgeEstimate_of_isStrictlyConvexRidge`,
  `Papers.arxiv_2012_15721.isMinOn_zeroRow_of_zero_olsObjective`,
  `Papers.arxiv_2012_15721.exists_overparameterized_warmStart_unlearning_failure`:
  warm-start initialization invariance on strictly convex ridge/OLS objectives versus warm-start
  unlearning failure on over-parameterized zero-training-loss models (Section 2.2.2, line 607).
* `Papers.arxiv_2012_15721.intendedDomain_coded_unlearning_witness`,
  `Papers.arxiv_2012_15721.intendedDomain_ols_coded_unlearning_witness`:
  concrete non-degenerate intended-domain witnesses instantiating
  `lemma1_perfect_machine_unlearning` and `IsPerfectUnlearningProtocol` with concrete probability
  measures and multi-shard designs in both the ridge ($\alpha = 1 > 0$) and full-column-rank OLS
  ($\alpha = 0$) regimes.

## Source correspondence

* `Unlearning.tex`, Section 2.2.2 (lines 600–610): zero-row vs physical row-deletion equivalence,
  warm-start iterative optimization versus over-parameterized zero-loss failure (line 607), and
  generator matrix density $\rho$ versus unlearning cost analysis (line 609).
-/

public section

namespace Papers.arxiv_2012_15721

open Matrix BigOperators ProbabilityTheory

/-! ### 1. Zero-Row vs Physical Row-Deletion Equivalence -/

/-- Feature matrix obtained by replacing row `i₀` of `X` with zeros. -/
def zeroRowX {ι κ : Type*} [DecidableEq ι] (X : Matrix ι κ ℝ) (i₀ : ι) : Matrix ι κ ℝ :=
  Matrix.of fun i k ↦ if i = i₀ then 0 else X i k

theorem zeroRowX_def {ι κ : Type*} [DecidableEq ι] (X : Matrix ι κ ℝ) (i₀ : ι) :
    zeroRowX X i₀ = Matrix.of fun i k ↦ if i = i₀ then 0 else X i k := by rfl

@[simp, grind =]
theorem zeroRowX_apply {ι κ : Type*} [DecidableEq ι] (X : Matrix ι κ ℝ) (i₀ i : ι) (k : κ) :
    zeroRowX X i₀ i k = if i = i₀ then 0 else X i k := by rfl

/-- Response vector obtained by replacing entry `i₀` of `y` with zero. -/
def zeroRowY {ι : Type*} [DecidableEq ι] (y : ι → ℝ) (i₀ : ι) : ι → ℝ :=
  fun i ↦ if i = i₀ then 0 else y i

theorem zeroRowY_def {ι : Type*} [DecidableEq ι] (y : ι → ℝ) (i₀ : ι) :
    zeroRowY y i₀ = fun i ↦ if i = i₀ then 0 else y i := by rfl

@[simp, grind =]
theorem zeroRowY_apply {ι : Type*} [DecidableEq ι] (y : ι → ℝ) (i₀ i : ι) :
    zeroRowY y i₀ i = if i = i₀ then 0 else y i := by rfl

/-- Feature matrix obtained by physically deleting row `i₀` (restricting rows to
`{i : ι // i ≠ i₀}`). -/
def deleteRowX {ι κ : Type*} (X : Matrix ι κ ℝ) (i₀ : ι) :
    Matrix {i : ι // i ≠ i₀} κ ℝ :=
  Matrix.of fun i k ↦ X i.1 k

theorem deleteRowX_def {ι κ : Type*} (X : Matrix ι κ ℝ) (i₀ : ι) :
    deleteRowX X i₀ = Matrix.of fun i k ↦ X i.1 k := by rfl

@[simp, grind =]
theorem deleteRowX_apply {ι κ : Type*} (X : Matrix ι κ ℝ) (i₀ : ι)
    (i : {i : ι // i ≠ i₀}) (k : κ) :
    deleteRowX X i₀ i k = X i.1 k := by rfl

/-- Response vector obtained by physically deleting entry `i₀` (restricting indices to
`{i : ι // i ≠ i₀}`). -/
def deleteRowY {ι : Type*} (y : ι → ℝ) (i₀ : ι) : {i : ι // i ≠ i₀} → ℝ :=
  fun i ↦ y i.1

theorem deleteRowY_def {ι : Type*} (y : ι → ℝ) (i₀ : ι) :
    deleteRowY y i₀ = fun i ↦ y i.1 := by rfl

@[simp, grind =]
theorem deleteRowY_apply {ι : Type*} (y : ι → ℝ) (i₀ : ι) (i : {i : ι // i ≠ i₀}) :
    deleteRowY y i₀ i = y i.1 := by rfl

/-- Zeroing out a removed sample row `(zeroRowX X i₀, zeroRowY y i₀)` yields the exact same
canonical `ProbabilityTheory.ridgeObjective` as physically deleting that row. -/
theorem ridgeObjective_zeroRow_eq_deleteRow {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (i₀ : ι) (α : ℝ) (w : κ → ℝ) :
    ridgeObjective (zeroRowX X i₀) (zeroRowY y i₀) α w =
      ridgeObjective (deleteRowX X i₀) (deleteRowY y i₀) α w := by
  simp only [ridgeObjective_apply]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hzero : (zeroRowY y i₀ i₀ - (zeroRowX X i₀ *ᵥ w) i₀) ^ 2 = 0 := by
    simp [mulVec, dotProduct]
  rw [hzero, zero_add,
    Finset.sum_subtype (p := fun i ↦ i ≠ i₀) (Finset.univ.erase i₀) (fun i ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 ≠ i₀ := i.2
  simp [mulVec, dotProduct, hi]

/-- Zeroing out row `i₀` yields the exact same canonical `ProbabilityTheory.ridgeMatrix` as
physically deleting row `i₀`. -/
theorem ridgeMatrix_zeroRow_eq_deleteRow {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (i₀ : ι) (α : ℝ) :
    ridgeMatrix (zeroRowX X i₀) α = ridgeMatrix (deleteRowX X i₀) α := by
  ext k₁ k₂
  simp only [ridgeMatrix_apply, zeroRowX_apply, deleteRowX_apply]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte, zero_mul, zero_add]
  rw [Finset.sum_subtype (p := fun i ↦ i ≠ i₀) (Finset.univ.erase i₀) (fun i ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.2]

/-- Zeroing out row `i₀` yields the exact same cross-correlation vector $X^\top y$ as physically
deleting row `i₀`. -/
theorem transpose_mulVec_zeroRow_eq_deleteRow {ι κ : Type*}
    [Fintype ι] [DecidableEq ι]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (i₀ : ι) :
    (zeroRowX X i₀)ᵀ *ᵥ zeroRowY y i₀ = (deleteRowX X i₀)ᵀ *ᵥ deleteRowY y i₀ := by
  ext k
  simp only [mulVec, dotProduct, Matrix.transpose_apply, zeroRowX_apply, zeroRowY_apply,
    deleteRowX_apply, deleteRowY_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte, zero_mul, zero_add]
  rw [Finset.sum_subtype (p := fun i ↦ i ≠ i₀) (Finset.univ.erase i₀) (fun i ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.2]

/-- Zeroing out a removed sample row yields the exact same canonical
`ProbabilityTheory.ridgeEstimate` as physically deleting that row. -/
theorem ridgeEstimate_zeroRow_eq_deleteRow {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (i₀ : ι) (α : ℝ) :
    ridgeEstimate (zeroRowX X i₀) (zeroRowY y i₀) α =
      ridgeEstimate (deleteRowX X i₀) (deleteRowY y i₀) α := by
  simp only [ridgeEstimate_def, ridgeMatrix_zeroRow_eq_deleteRow,
    transpose_mulVec_zeroRow_eq_deleteRow]

/-! ### 2. Retraining Cost Bounds and Minimum-Density Efficiency -/

/-- Sum of the number of affected coded shards across all $s$ uncoded shards for a single removed
sample equals `matrixNnz G`. -/
theorem sum_card_affectedCodedShards_singleton {s r : ℕ} {ι : Type*}
    (G : Matrix (Fin s) (Fin r) ℝ) (m : ι) :
    (∑ i : Fin s, (affectedCodedShards G {(i, m)}).card) = matrixNnz G := by
  simp [matrixNnz_def]

/-- Expected number of affected weak learners retrained upon a uniform single-sample unlearning
request equals $r \rho$, where $\rho = \mathrm{matrixDensity}(G)$ (Section 2.2.2, line 609). -/
theorem avg_affectedCodedShards_eq_mul_matrixDensity {s r : ℕ} {ι : Type*}
    (hs : 0 < s) (G : Matrix (Fin s) (Fin r) ℝ) (m : ι) :
    (1 / (s : ℝ)) * (∑ i : Fin s, ((affectedCodedShards G {(i, m)}).card : ℝ)) =
      (r : ℝ) * matrixDensity G := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hs)
  have hsum :
      (∑ i : Fin s, ((affectedCodedShards G {(i, m)}).card : ℝ)) = (matrixNnz G : ℝ) := by
    rw [← Nat.cast_sum, sum_card_affectedCodedShards_singleton]
  rw [hsum, matrixDensity_def]
  by_cases hr : r = 0
  · subst hr
    have hnnz : matrixNnz G = 0 := by
      rw [matrixNnz_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.card_eq_zero]
      exact Finset.eq_empty_of_isEmpty (rowSupport G i)
    simp [hnnz]
  · have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    field_simp [hs_ne, hr_ne]

/-- Under a minimum-density assignment generator matrix ($\rho = 1/r$), every single-sample
unlearning request affects and retrains exactly one weak learner. -/
theorem card_affectedCodedShards_assignmentGeneratorMatrix_singleton
    {s r : ℕ} {ι : Type*} (π : Fin s → Fin r) (u : Fin s × ι) :
    (affectedCodedShards (assignmentGeneratorMatrix π) {u}).card = 1 := by simp

/-! ### 3. Warm-Start Invariance vs Over-Parameterized Zero-Loss Failure (Line 607) -/

/-- Warm-start invariance under strict convexity: any iterative solver converging to a global
minimizer of `ProbabilityTheory.ridgeObjective X_tilde y_tilde α` returns the exact same weights
from a warm start `w_prev` as from scratch `w_scratch`. -/
theorem warmStart_eq_ridgeEstimate_of_isStrictlyConvexRidge {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (warmSolver : (κ → ℝ) → Matrix ι κ ℝ → (ι → ℝ) → (κ → ℝ))
    (X_tilde : Matrix ι κ ℝ) (y_tilde : ι → ℝ) {α : ℝ}
    (hConv : IsStrictlyConvexRidge X_tilde α)
    (hMin : ∀ w_init : κ → ℝ,
      IsMinOn (ridgeObjective X_tilde y_tilde α) Set.univ
        (warmSolver w_init X_tilde y_tilde))
    (w_prev w_scratch : κ → ℝ) :
    warmSolver w_prev X_tilde y_tilde = ridgeEstimate X_tilde y_tilde α ∧
      warmSolver w_prev X_tilde y_tilde = warmSolver w_scratch X_tilde y_tilde := by
  have h1 : warmSolver w_prev X_tilde y_tilde = ridgeEstimate X_tilde y_tilde α :=
    (isMinOn_ridgeObjective_iff_eq_ridgeEstimate_of_strictlyConvex hConv y_tilde _).mp
      (hMin w_prev)
  have h2 : warmSolver w_scratch X_tilde y_tilde = ridgeEstimate X_tilde y_tilde α :=
    (isMinOn_ridgeObjective_iff_eq_ridgeEstimate_of_strictlyConvex hConv y_tilde _).mp
      (hMin w_scratch)
  exact ⟨h1, h1.trans h2.symm⟩

/-- In an unregularized model (`olsObjective`), any zero-training-loss interpolant `w₀` on `(X, y)`
remains a zero-loss global minimizer after removing sample `i₀`. -/
theorem isMinOn_zeroRow_of_zero_olsObjective {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (i₀ : ι) {w₀ : κ → ℝ}
    (hzero : olsObjective X y w₀ = 0) :
    olsObjective (zeroRowX X i₀) (zeroRowY y i₀) w₀ = 0 ∧
      IsMinOn (olsObjective (zeroRowX X i₀) (zeroRowY y i₀)) Set.univ w₀ := by
  simp only [olsObjective_apply] at hzero ⊢
  have hall : ∀ i ∈ (Finset.univ : Finset ι), (y i - (X *ᵥ w₀) i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hzero
  have hzero_rem :
      (∑ i : ι, (zeroRowY y i₀ i - (zeroRowX X i₀ *ᵥ w₀) i) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simp [mulVec, dotProduct]
    · have hrow : (zeroRowX X i₀ *ᵥ w₀) i = (X *ᵥ w₀) i := by simp [mulVec, dotProduct, hi]
      have hy : zeroRowY y i₀ i = y i := by simp [hi]
      rw [hy, hrow]
      exact hall i (Finset.mem_univ i)
  refine ⟨hzero_rem, fun w _ ↦ ?_⟩
  change olsObjective (zeroRowX X i₀) (zeroRowY y i₀) w₀ ≤
    olsObjective (zeroRowX X i₀) (zeroRowY y i₀) w
  rw [olsObjective_apply, olsObjective_apply, hzero_rem]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Over-parameterized warm-start unlearning failure witness (Section 2.2.2, line 607): in a
2-feature unregularized regression model where $w_0$ interpolates both samples with zero loss,
removing sample $i_0 = 0$ leaves $w_0$ at zero training loss, so warm-start optimization terminates
at $w_0$ retaining $(X w_0)_{i_0} = y_{i_0} = 1$, whereas training from scratch yields a distinct
minimizer $w_1 \ne w_0$ with $(X w_1)_{i_0} = 0$. -/
theorem exists_overparameterized_warmStart_unlearning_failure :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) (i₀ : Fin 2)
      (w₀ w₁ : Fin 2 → ℝ),
      olsObjective X y w₀ = 0 ∧
      olsObjective (zeroRowX X i₀) (zeroRowY y i₀) w₀ = 0 ∧
      IsMinOn (olsObjective (zeroRowX X i₀) (zeroRowY y i₀)) Set.univ w₀ ∧
      olsObjective (zeroRowX X i₀) (zeroRowY y i₀) w₁ = 0 ∧
      IsMinOn (olsObjective (zeroRowX X i₀) (zeroRowY y i₀)) Set.univ w₁ ∧
      (X *ᵥ w₀) i₀ = y i₀ ∧ y i₀ ≠ 0 ∧ (X *ᵥ w₁) i₀ = 0 ∧ w₀ ≠ w₁ := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let y : Fin 2 → ℝ := ![1, 1]
  let i₀ : Fin 2 := 0
  let w₀ : Fin 2 → ℝ := ![1, 1]
  let w₁ : Fin 2 → ℝ := ![0, 1]
  have hw₀_loss : olsObjective X y w₀ = 0 := by
    simp [olsObjective_apply, X, y, w₀]
  have hw₀_rem := isMinOn_zeroRow_of_zero_olsObjective X y i₀ hw₀_loss
  have hw₁_loss : olsObjective (zeroRowX X i₀) (zeroRowY y i₀) w₁ = 0 := by
    simp [olsObjective_apply, zeroRowX, zeroRowY, X, y, i₀, w₁, mulVec, dotProduct,
      Fin.sum_univ_two]
  have hw₁_min : IsMinOn (olsObjective (zeroRowX X i₀) (zeroRowY y i₀)) Set.univ w₁ := by
    intro w _
    change olsObjective (zeroRowX X i₀) (zeroRowY y i₀) w₁ ≤
      olsObjective (zeroRowX X i₀) (zeroRowY y i₀) w
    rw [hw₁_loss]
    exact olsObjective_nonneg _ _ w
  refine ⟨X, y, i₀, w₀, w₁, hw₀_loss, hw₀_rem.1, hw₀_rem.2, hw₁_loss, hw₁_min, ?_, ?_, ?_, ?_⟩
  · simp [X, y, i₀, w₀]
  · simp [y, i₀]
  · simp [X, i₀, w₁]
  · intro h
    have h0 : w₀ 0 = w₁ 0 := congr_fun h 0
    norm_num [w₀, w₁] at h0

/-! ### 4. Concrete Non-Degenerate Intended-Domain End-to-End Witnesses -/

/-- Concrete non-degenerate intended-domain witness in the ridge regime ($\alpha > 0$) with
$s = 4$ uncoded shards, $r = 2$ coded shards (rate $\tau = 2$, minimum density $\rho = 1/2$),
shard size $\overline{n} = 3$, feature dimension $d = 2$, concrete probability measure `μ`, and
ridge-optimal weak learners `M`: genuinely instantiates
`lemma1_single_sample_perfect_machine_unlearning` and `IsPerfectUnlearningProtocol`, and proves
that unlearning genuinely changes the model weights. -/
theorem intendedDomain_coded_unlearning_witness :
    ∃ (α : ℝ)
      (μ : MeasureTheory.Measure (Fin 2 → Bool))
      (M : Fin 2 → Bool → Matrix (Fin 3) (Fin 2) ℝ → (Fin 3 → ℝ) → (Fin 2 → ℝ))
      (G : Matrix (Fin 4) (Fin 2) ℝ)
      (X : Fin 4 → Matrix (Fin 3) (Fin 2) ℝ)
      (y : Fin 4 → Fin 3 → ℝ)
      (u : Fin 4 × Fin 3),
      0 < α ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      IsValidGeneratorMatrix G ∧
      matrixDensity G = 1 / 2 ∧
      encoderRate (4 * 3) (2 * 3) = 2 ∧
      (affectedCodedShards G {u}).card = 1 ∧
      (∀ (j : Fin 2) (h : Bool) (X_j : Matrix (Fin 3) (Fin 2) ℝ) (y_j : Fin 3 → ℝ),
        IsMinOn (ridgeObjective X_j y_j α) Set.univ (M j h X_j y_j)) ∧
      (∀ h₀ h' : Fin 2 → Bool,
        codedMasterUnlearn M G h₀ h' (X, y) {u} ≠ codedMasterLearn M G h₀ (X, y)) ∧
      IsPerfectUnlearningProtocol μ (codedMasterLearn M G)
        (fun D' u' ↦ (removeUncodedSampleX D'.1 u', removeUncodedSampleY D'.2 u'))
        (fun h₀ h' D' u' ↦ codedMasterUnlearn M G h₀ h' D' {u'}) (X, y) u := by
  let μ : MeasureTheory.Measure (Fin 2 → Bool) := MeasureTheory.Measure.dirac (fun _ ↦ true)
  let M : Fin 2 → Bool → Matrix (Fin 3) (Fin 2) ℝ → (Fin 3 → ℝ) → (Fin 2 → ℝ) :=
    fun _ _ X_j y_j ↦ ridgeEstimate X_j y_j 1
  let π : Fin 4 → Fin 2 := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  have hπ : Function.Surjective π := by
    intro j; fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  let G : Matrix (Fin 4) (Fin 2) ℝ := assignmentGeneratorMatrix π
  let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]
  let X : Fin 4 → Matrix (Fin 3) (Fin 2) ℝ := fun i ↦ ((i.val + 1 : ℕ) : ℝ) • A
  let y : Fin 4 → Fin 3 → ℝ := fun _ _ ↦ 1
  let u : Fin 4 × Fin 3 := (0, 0)
  have hMinAll : ∀ (j : Fin 2) (h : Bool) (X_j : Matrix (Fin 3) (Fin 2) ℝ) (y_j : Fin 3 → ℝ),
      IsMinOn (ridgeObjective X_j y_j 1) Set.univ (M j h X_j y_j) := by
    intro j h X_j y_j
    exact (isMinOn_ridgeObjective_iff_eq_ridgeEstimate_of_strictlyConvex
      (isStrictlyConvexRidge_of_pos X_j zero_lt_one) y_j _).mpr rfl
  have hChange : ∀ h₀ h' : Fin 2 → Bool,
      codedMasterUnlearn M G h₀ h' (X, y) {u} ≠ codedMasterLearn M G h₀ (X, y) := by
    intro h₀ h' heq
    have hUnlearn :
        codedMasterUnlearn M G h₀ h' (X, y) {u} =
          codedLearnAggWeights G (removeUncodedBatchX X {u}) (removeUncodedBatchY y {u}) 1 :=
      (codedMasterUnlearn_eq_codedMasterLearn_removeBatch M G
        (fun j h X_j y_j _ ↦ hMinAll j h X_j y_j) (X, y) {u}
        (fun j ↦ isStrictlyConvexRidge_of_pos _ zero_lt_one) h₀ h' h').1
    have hLearn : codedMasterLearn M G h₀ (X, y) = codedLearnAggWeights G X y 1 := by
      rw [codedMasterLearn_def, codedLearnAggWeights_def]
      congr 1; ext j k; simp [M, codedWeakWeights_def]
    have hAgg :
        codedLearnAggWeights G (removeUncodedBatchX X {u}) (removeUncodedBatchY y {u}) 1 =
          codedLearnAggWeights G X y 1 :=
      hUnlearn.symm.trans (heq.trans hLearn)
    have h1not : (1 : Fin 2) ∉ affectedCodedShards G {u} := by
      simp [G, π, u]
    have hw1 :
        codedWeakWeights G (removeUncodedBatchX X {u}) (removeUncodedBatchY y {u}) 1 1 =
          codedWeakWeights G X y 1 1 :=
      codedWeakWeights_removeUncodedBatch_eq_of_not_mem_affected G X y 1 {u} h1not
    have hw0 :
        codedWeakWeights G (removeUncodedBatchX X {u}) (removeUncodedBatchY y {u}) 1 0 =
          codedWeakWeights G X y 1 0 := by
      ext k
      have hk := congr_fun hAgg k
      simp only [codedLearnAggWeights_def, aggregateWeights_apply, Fin.sum_univ_two, hw1] at hk
      linarith
    set w := codedWeakWeights G X y 1 0
    have hNormOrig :
        ridgeMatrix (linearEncodeX G X 0) 1 *ᵥ w =
          (linearEncodeX G X 0)ᵀ *ᵥ linearEncodeY G y 0 :=
      (isMinOn_ridgeObjective_iff_normalEq _ _ (le_of_lt zero_lt_one) w).mp
        (by dsimp only [w]; rw [codedWeakWeights_def]; exact hMinAll 0 true _ _)
    have hNormRem :
        ridgeMatrix (linearEncodeX G (removeUncodedBatchX X {u}) 0) 1 *ᵥ w =
          (linearEncodeX G (removeUncodedBatchX X {u}) 0)ᵀ *ᵥ
            linearEncodeY G (removeUncodedBatchY y {u}) 0 := by
      rw [← hw0]
      exact (isMinOn_ridgeObjective_iff_normalEq _ _ (le_of_lt zero_lt_one) _).mp
        (by rw [codedWeakWeights_def]; exact hMinAll 0 true _ _)
    have ho0 := congr_fun hNormOrig 0
    have ho1 := congr_fun hNormOrig 1
    have hr0 := congr_fun hNormRem 0
    have hr1 := congr_fun hNormRem 1
    simp only [mulVec, dotProduct, ridgeMatrix_apply, transpose_apply, linearEncodeX_apply,
      linearEncodeY_apply, removeUncodedBatchX_apply, removeUncodedBatchY_apply, G, π, X, A, y, u,
      assignmentGeneratorMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two] at ho0 ho1 hr0 hr1
    norm_num at ho0 ho1 hr0 hr1
    linarith
  refine ⟨1, μ, M, G, X, y, u, zero_lt_one, MeasureTheory.Measure.dirac.isProbabilityMeasure,
    isValidGeneratorMatrix_assignmentGeneratorMatrix_of_surjective hπ,
    ?_, ?_, ?_, hMinAll, hChange, ?_⟩
  · simpa using matrixDensity_assignmentGeneratorMatrix (by decide) (by decide) π
  · rw [encoderRate_mul_shardSize (by decide) (by decide)]; norm_num
  · exact card_affectedCodedShards_assignmentGeneratorMatrix_singleton π u
  · exact lemma1_single_sample_perfect_machine_unlearning μ M G
      (fun j h X_j y_j _ ↦ hMinAll j h X_j y_j) (X, y) u
      (fun j ↦ isStrictlyConvexRidge_of_pos _ zero_lt_one)

/-- Concrete non-degenerate intended-domain witness in the unregularized full-column-rank OLS
regime ($\alpha = 0$) with $s = 4$ uncoded shards, $r = 2$ coded shards, shard size
$\overline{n} = 3 > d = 2$: after removing sample `(0, 0)`, both coded shards remain full column
rank, instantiating `lemma1_single_sample_perfect_machine_unlearning` at $\alpha = 0$ with
OLS-optimal weak learners `M` and a strictly changed aggregate model. -/
theorem intendedDomain_ols_coded_unlearning_witness :
    ∃ (μ : MeasureTheory.Measure (Fin 2 → Bool))
      (M : Fin 2 → Bool → Matrix (Fin 3) (Fin 2) ℝ → (Fin 3 → ℝ) → (Fin 2 → ℝ))
      (G : Matrix (Fin 4) (Fin 2) ℝ)
      (X : Fin 4 → Matrix (Fin 3) (Fin 2) ℝ)
      (y : Fin 4 → Fin 3 → ℝ)
      (u : Fin 4 × Fin 3),
      MeasureTheory.IsProbabilityMeasure μ ∧
      IsValidGeneratorMatrix G ∧
      (∀ j : Fin 2, IsStrictlyConvexRidge (linearEncodeX G (removeUncodedSampleX X u) j) 0) ∧
      (∀ (j : Fin 2) (h : Bool) (X_j : Matrix (Fin 3) (Fin 2) ℝ) (y_j : Fin 3 → ℝ),
        IsStrictlyConvexRidge X_j 0 →
          IsMinOn (ridgeObjective X_j y_j 0) Set.univ (M j h X_j y_j)) ∧
      (∀ h₀ h' : Fin 2 → Bool,
        codedMasterUnlearn M G h₀ h' (X, y) {u} ≠ codedMasterLearn M G h₀ (X, y)) ∧
      IsPerfectUnlearningProtocol μ (codedMasterLearn M G)
        (fun D' u' ↦ (removeUncodedSampleX D'.1 u', removeUncodedSampleY D'.2 u'))
        (fun h₀ h' D' u' ↦ codedMasterUnlearn M G h₀ h' D' {u'}) (X, y) u := by
  let μ : MeasureTheory.Measure (Fin 2 → Bool) := MeasureTheory.Measure.dirac (fun _ ↦ true)
  let M : Fin 2 → Bool → Matrix (Fin 3) (Fin 2) ℝ → (Fin 3 → ℝ) → (Fin 2 → ℝ) :=
    fun _ _ X_j y_j ↦ ridgeEstimate X_j y_j 0
  let π : Fin 4 → Fin 2 := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  have hπ : Function.Surjective π := by
    intro j; fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  let G : Matrix (Fin 4) (Fin 2) ℝ := assignmentGeneratorMatrix π
  let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]
  let X : Fin 4 → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦ A
  let y : Fin 4 → Fin 3 → ℝ := fun _ _ ↦ 1
  let u : Fin 4 × Fin 3 := (0, 0)
  have hConvOrig : ∀ j : Fin 2, IsStrictlyConvexRidge (linearEncodeX G X j) 0 := by
    intro j
    apply isStrictlyConvexRidge_zero_of_injective
    intro v₁ v₂ hmul
    have h0 := congr_fun hmul 0
    have h1 := congr_fun hmul 1
    fin_cases j <;>
    · simp only [mulVec, dotProduct, linearEncodeX_apply, G, π, X, A,
        assignmentGeneratorMatrix_apply, Fin.sum_univ_four, Fin.sum_univ_two] at h0 h1
      norm_num at h0 h1
      ext k
      fin_cases k
      · change v₁ 0 = v₂ 0; linarith
      · change v₁ 1 = v₂ 1; linarith
  have hConvRem : ∀ j : Fin 2,
      IsStrictlyConvexRidge (linearEncodeX G (removeUncodedSampleX X u) j) 0 := by
    intro j
    apply isStrictlyConvexRidge_zero_of_injective
    intro v₁ v₂ hmul
    have h1 := congr_fun hmul 1
    have h2 := congr_fun hmul 2
    fin_cases j <;>
    · simp only [mulVec, dotProduct, linearEncodeX_apply, removeUncodedSampleX_apply, G, π, X, A, u,
        assignmentGeneratorMatrix_apply, Fin.sum_univ_four, Fin.sum_univ_two] at h1 h2
      norm_num at h1 h2
      ext k
      fin_cases k
      · change v₁ 0 = v₂ 0; linarith
      · change v₁ 1 = v₂ 1; linarith
  have hMin : ∀ (j : Fin 2) (h : Bool) (X_j : Matrix (Fin 3) (Fin 2) ℝ) (y_j : Fin 3 → ℝ),
      IsStrictlyConvexRidge X_j 0 →
        IsMinOn (ridgeObjective X_j y_j 0) Set.univ (M j h X_j y_j) := by
    intro j h X_j y_j hConv
    exact (isMinOn_ridgeObjective_iff_eq_ridgeEstimate_of_strictlyConvex hConv y_j _).mpr rfl
  have hChange : ∀ h₀ h' : Fin 2 → Bool,
      codedMasterUnlearn M G h₀ h' (X, y) {u} ≠ codedMasterLearn M G h₀ (X, y) := by
    intro h₀ h' heq
    have hConvRemBatch : ∀ j : Fin 2,
        IsStrictlyConvexRidge (linearEncodeX G (removeUncodedBatchX X {u}) j) 0 := by
      simpa only [removeUncodedBatchX_singleton] using hConvRem
    have hUnlearn :
        codedMasterUnlearn M G h₀ h' (X, y) {u} =
          codedLearnAggWeights G (removeUncodedBatchX X {u}) (removeUncodedBatchY y {u}) 0 :=
      (codedMasterUnlearn_eq_codedMasterLearn_removeBatch M G hMin (X, y) {u}
        hConvRemBatch h₀ h' h').1
    have hLearn : codedMasterLearn M G h₀ (X, y) = codedLearnAggWeights G X y 0 := by
      rw [codedMasterLearn_def, codedLearnAggWeights_def]
      congr 1; ext j k; simp [M, codedWeakWeights_def]
    have hAgg :
        codedLearnAggWeights G (removeUncodedBatchX X {u}) (removeUncodedBatchY y {u}) 0 =
          codedLearnAggWeights G X y 0 :=
      hUnlearn.symm.trans (heq.trans hLearn)
    have h1not : (1 : Fin 2) ∉ affectedCodedShards G {u} := by
      simp [G, π, u]
    have hw1 :
        codedWeakWeights G (removeUncodedBatchX X {u}) (removeUncodedBatchY y {u}) 0 1 =
          codedWeakWeights G X y 0 1 :=
      codedWeakWeights_removeUncodedBatch_eq_of_not_mem_affected G X y 0 {u} h1not
    have hw0 :
        codedWeakWeights G (removeUncodedBatchX X {u}) (removeUncodedBatchY y {u}) 0 0 =
          codedWeakWeights G X y 0 0 := by
      ext k
      have hk := congr_fun hAgg k
      simp only [codedLearnAggWeights_def, aggregateWeights_apply, Fin.sum_univ_two, hw1] at hk
      linarith
    set w := codedWeakWeights G X y 0 0
    have hNormOrig :
        ridgeMatrix (linearEncodeX G X 0) 0 *ᵥ w =
          (linearEncodeX G X 0)ᵀ *ᵥ linearEncodeY G y 0 :=
      (isMinOn_ridgeObjective_iff_normalEq _ _ le_rfl w).mp
        (by dsimp only [w]; rw [codedWeakWeights_def]; exact hMin 0 true _ _ (hConvOrig 0))
    have hNormRem :
        ridgeMatrix (linearEncodeX G (removeUncodedBatchX X {u}) 0) 0 *ᵥ w =
          (linearEncodeX G (removeUncodedBatchX X {u}) 0)ᵀ *ᵥ
            linearEncodeY G (removeUncodedBatchY y {u}) 0 := by
      rw [← hw0]
      exact (isMinOn_ridgeObjective_iff_normalEq _ _ le_rfl _).mp
        (by rw [codedWeakWeights_def]; exact hMin 0 true _ _ (hConvRemBatch 0))
    have ho0 := congr_fun hNormOrig 0
    have ho1 := congr_fun hNormOrig 1
    have hr0 := congr_fun hNormRem 0
    have hr1 := congr_fun hNormRem 1
    simp only [mulVec, dotProduct, ridgeMatrix_apply, transpose_apply, linearEncodeX_apply,
      linearEncodeY_apply, removeUncodedBatchX_apply, removeUncodedBatchY_apply, G, π, X, A, y, u,
      assignmentGeneratorMatrix_apply,
      Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two] at ho0 ho1 hr0 hr1
    norm_num at ho0 ho1 hr0 hr1
    linarith
  refine ⟨μ, M, G, X, y, u, MeasureTheory.Measure.dirac.isProbabilityMeasure,
    isValidGeneratorMatrix_assignmentGeneratorMatrix_of_surjective hπ, hConvRem, hMin, hChange, ?_⟩
  exact lemma1_single_sample_perfect_machine_unlearning μ M G hMin (X, y) u hConvRem

end Papers.arxiv_2012_15721
