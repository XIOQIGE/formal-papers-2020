module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Amirhossein Taghvaei, Tryphon T.
   Georgiou, "Lasso formulation of the shortest path problem", arXiv:2005.09152v1 (2020-05-18),
   https://arxiv.org/abs/2005.09152. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.AdmmSplitting
public import Papers.arxiv_2005_09152.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Statistics.HighDimensional.SoftThresholding
import Mathlib.Analysis.RCLike.Basic

/-!
# Lasso Formulation of the Shortest Path Problem: Proximal ADMM and InADMM

This module formalizes Section 6 of Dong, Taghvaei, and Georgiou (*Lasso formulation of the
shortest path problem*, `arXiv:2005.09152v1`), establishing the variable-splitting reformulation,
the Augmented Lagrangian and its exact identification with `Optimization.augLagrangian`, the
Woodbury matrix identity and InADMM linear-system rewrite, the `2|E|` sparsity count of the
scaled incidence matrix `Q`, scaled-dual ADMM fixed-point optimality and residual convergence
via `PaperLib.Optimization.ADMM.AdmmSplitting`, and a counterexample for the literal mixed-scaling
ADMM equations printed in the source.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_09152.lassoSplitObj`, `isMin_lassoSplit_iff`: constrained variable-splitting
  reformulation of the shortest-path Lasso problem.
* `Papers.arxiv_2005_09152.lassoAugLag`, `lassoL1Reg`,
  `lassoAugLag_coe_eq_optimization_augLagrangian`, `isProper_lassoL1Reg`,
  `convex_epigraph_lassoL1Reg`, `lowerSemicontinuous_lassoL1Reg`: Augmented Lagrangian and exact
  bridge to `Optimization.augLagrangian`.
* `Papers.arxiv_2005_09152.posDef_transpose_mul_add_smul_one`,
  `posDef_mul_transpose_add_smul_one`, `isUnit_transpose_mul_add_smul_one`,
  `isUnit_mul_transpose_add_smul_one`, `woodbury_lasso_identity`, `inadmm_beta_update_eq`:
  positive-definiteness, Woodbury matrix inversion identity, and InADMM `β`-update rewrite.
* `Papers.arxiv_2005_09152.card_nonzero_scaledIncidence`: exact sparsity count `2 |E|` for `Q`.
* `Papers.arxiv_2005_09152.lassoAdmmStep`, `admmStepT_lassoL1Reg`,
  `lassoAdmmStep_conj_optimization_admmStep`, `lassoAdmmStep_fixedPoint_implies_isLassoMinimizer`,
  `exists_lassoAdmmStep_fixedPoint_of_isLassoMinimizer`, `tendsto_lassoAdmmStep_primal_residual`,
  `tendsto_lassoAdmmStep_dual_step`, `tendsto_lassoAdmmStep_fit_diff`: scaled-dual ADMM operator,
  conjugacy with `Optimization.admmStep`, fixed-point characterization, and convergence.
* `Papers.arxiv_2005_09152.literalMixedAdmmStep`,
  `exists_literalMixedAdmmStep_fixedPoint_not_minimizer`: counterexample showing that the literal
  mixed-scaling update in the source admits non-minimizing fixed points.

## Source correspondence

* Section 6, Eq. (19) (`main-ArXiv.tex:1482-1487`):
  `lassoSplitObj`, `isMin_lassoSplit_iff`.
* Section 6 (`main-ArXiv.tex:1488-1492`): `lassoAugLag`, `lassoL1Reg`,
  `lassoAugLag_coe_eq_optimization_augLagrangian`.
* Section 6, Eq. (20) (`main-ArXiv.tex:1492-1499`): `lassoAdmmStep`,
  `admmStepT_lassoL1Reg`, `lassoAdmmStep_conj_optimization_admmStep`,
  `lassoAdmmStep_fixedPoint_implies_isLassoMinimizer`,
  `exists_lassoAdmmStep_fixedPoint_of_isLassoMinimizer`,
  `tendsto_lassoAdmmStep_primal_residual`, `tendsto_lassoAdmmStep_dual_step`,
  `tendsto_lassoAdmmStep_fit_diff`.
* Section 6, Eq. (21) (`main-ArXiv.tex:1501-1514`): `woodbury_lasso_identity`,
  `inadmm_beta_update_eq`, `lassoAdmmStep_fst_eq_inadmm`.
* Section 6 (`main-ArXiv.tex:1516`): `card_nonzero_scaledIncidence`.

## Formalization notes

* Section 6, Equation (20) (`main-ArXiv.tex:1492-1498`): the paper defines the scaled dual
  variable `v := u / ρ` and writes the `β`-update in scaled form
  `(Qᵀ Q + ρ I)⁻¹ (Qᵀ y + ρ (α - v))`, but then prints unscaled-style `α`- and `v`-updates
  `α' = S_{λ/ρ}(β' + (1/ρ) v)` and `v' = v + ρ (β' - α')` instead of `α' = S_{λ/ρ}(β' + v)` and
  `v' = v + (β' - α')`. The consistent scaled-dual iteration is formalized as `lassoAdmmStep`,
  while `literalMixedAdmmStep` and `exists_literalMixedAdmmStep_fixedPoint_not_minimizer` exhibit
  a concrete counterexample on the complete graph on `Fin 2` where the literal mixed-scaling update
  fixes `(0, 0, 1)` even though `β = 0` is not a Lasso minimizer.
-/

public section

namespace Papers.arxiv_2005_09152

open Filter Matrix PaperLib SimpleGraph Topology

section SplittingAndAugLag

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- The constrained variable-splitting Lasso objective augmenting the fidelity and `ℓ₁` terms with
the quadratic penalty `(ρ / 2) ‖β - α‖₂²`. -/
noncomputable def lassoSplitObj (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V)
    (lam ρ : ℝ) (β α : G.edgeSet → ℝ) : ℝ :=
  (1 / 2 : ℝ) * PaperLib.Matrix.vecL2NormSq (demandVec s t - scaledIncidence o w *ᵥ β) +
    lam * ∑ e : G.edgeSet, |α e| + (ρ / 2) * PaperLib.Matrix.vecL2NormSq (β - α)

/-- Definitional unfolding of `lassoSplitObj`. -/
lemma lassoSplitObj_def (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V)
    (lam ρ : ℝ) (β α : G.edgeSet → ℝ) :
    lassoSplitObj o w s t lam ρ β α =
      (1 / 2 : ℝ) * PaperLib.Matrix.vecL2NormSq (demandVec s t - scaledIncidence o w *ᵥ β) +
        lam * ∑ e : G.edgeSet, |α e| + (ρ / 2) * PaperLib.Matrix.vecL2NormSq (β - α) := by
  rfl

/-- Evaluating `lassoSplitObj` along the feasibility constraint `α = β` recovers `lassoObj`. -/
@[simp]
lemma lassoSplitObj_self (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V)
    (lam ρ : ℝ) (β : G.edgeSet → ℝ) :
    lassoSplitObj o w s t lam ρ β β = lassoObj o w s t lam β := by
  rw [lassoSplitObj_def, lassoObj_eq, sub_self, PaperLib.Matrix.vecL2NormSq_zero, mul_zero,
    add_zero]

/-- Minimizing the constrained variable-splitting objective subject to `α = β` is equivalent to
satisfying `α = β` and minimizing the original shortest-path Lasso objective. -/
theorem isMin_lassoSplit_iff (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V)
    (lam ρ : ℝ) (β α : G.edgeSet → ℝ) :
    (α = β ∧ ∀ β' α', α' = β' →
        lassoSplitObj o w s t lam ρ β α ≤ lassoSplitObj o w s t lam ρ β' α') ↔
      α = β ∧ IsLassoMinimizer o w s t lam β := by
  rw [isLassoMinimizer_iff]
  constructor
  · rintro ⟨rfl, hmin⟩
    refine ⟨rfl, fun β' ↦ ?_⟩
    simpa only [lassoSplitObj_self] using hmin β' β' rfl
  · rintro ⟨rfl, hmin⟩
    refine ⟨rfl, fun β' α' hEq ↦ ?_⟩
    rw [hEq]
    simpa only [lassoSplitObj_self] using hmin β'

/-- The Augmented Lagrangian associated with the shortest-path Lasso splitting problem, with
unscaled dual multiplier `u` and penalty parameter `ρ`. -/
noncomputable def lassoAugLag (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V)
    (lam ρ : ℝ) (β α u : G.edgeSet → ℝ) : ℝ :=
  (1 / 2 : ℝ) * PaperLib.Matrix.vecL2NormSq (demandVec s t - scaledIncidence o w *ᵥ β) +
    lam * ∑ e : G.edgeSet, |α e| + dotProduct u (β - α) +
    (ρ / 2) * PaperLib.Matrix.vecL2NormSq (β - α)

/-- Definitional unfolding of `lassoAugLag`. -/
lemma lassoAugLag_def (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V)
    (lam ρ : ℝ) (β α u : G.edgeSet → ℝ) :
    lassoAugLag o w s t lam ρ β α u =
      (1 / 2 : ℝ) * Matrix.vecL2NormSq (demandVec s t - scaledIncidence o w *ᵥ β) +
        lam * ∑ e : G.edgeSet, |α e| + dotProduct u (β - α) +
        (ρ / 2) * Matrix.vecL2NormSq (β - α) := by
  rfl

/-- The scaled `ℓ₁` regularizer `α ↦ λ ‖α‖₁` viewed as an `EReal`-valued function on `E → ℝ`. -/
def lassoL1Reg {E : Type*} [Fintype E] (lam : ℝ) (α : E → ℝ) : EReal :=
  ((lam * ∑ e : E, |α e| : ℝ) : EReal)

/-- Definitional unfolding of `lassoL1Reg`. -/
lemma lassoL1Reg_def {E : Type*} [Fintype E] (lam : ℝ) (α : E → ℝ) :
    lassoL1Reg lam α = ((lam * ∑ e : E, |α e| : ℝ) : EReal) := by
  rfl

/-- Coercing `lassoAugLag` to `EReal` coincides identically with `Optimization.augLagrangian` for
`A = Q`, `L = 1`, `b = y`, `G = lassoL1Reg lam`, `μ = 1`, and penalty `ρ`. -/
theorem lassoAugLag_coe_eq_optimization_augLagrangian [DecidableEq G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (lam ρ : ℝ)
    (β α u : G.edgeSet → ℝ) :
    ((lassoAugLag o w s t lam ρ β α u : ℝ) : EReal) =
      Optimization.augLagrangian (scaledIncidence o w) 1 (demandVec s t)
        (lassoL1Reg lam) 1 ρ β α u := by
  rw [lassoAugLag_def, Optimization.augLagrangian_def, lassoL1Reg_def, ← EReal.coe_add]
  congr 1
  have hfid :
      Matrix.vecL2NormSq (scaledIncidence o w *ᵥ β - demandVec s t) =
        Matrix.vecL2NormSq (demandVec s t - scaledIncidence o w *ᵥ β) := by
    rw [← Matrix.vecL2NormSq_neg (demandVec s t - scaledIncidence o w *ᵥ β), neg_sub]
  have hpen : Matrix.vecL2NormSq (α - (1 : Matrix G.edgeSet G.edgeSet ℝ) *ᵥ β) =
      Matrix.vecL2NormSq (β - α) := by
    rw [Matrix.one_mulVec, ← Matrix.vecL2NormSq_neg (β - α), neg_sub]
  have hdot :
      -dotProduct u (α - (1 : Matrix G.edgeSet G.edgeSet ℝ) *ᵥ β) = dotProduct u (β - α) := by
    rw [Matrix.one_mulVec, ← dotProduct_neg, neg_sub]
  rw [hfid, hpen]
  linarith

/-- The composite ADMM objective specialized to `lassoL1Reg` coincides with the coercion of
`lassoObj` to `EReal`. -/
theorem admmCompositeObj_lassoL1Reg_eq [DecidableEq G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (lam : ℝ) (β : G.edgeSet → ℝ) :
    Optimization.admmCompositeObj (scaledIncidence o w) (1 : Matrix G.edgeSet G.edgeSet ℝ)
        (demandVec s t) (lassoL1Reg lam) 1 β =
      ((lassoObj o w s t lam β : ℝ) : EReal) := by
  rw [Optimization.admmCompositeObj_def, lassoL1Reg_def, lassoObj_eq, Matrix.one_mulVec,
    ← EReal.coe_add]
  congr 1
  rw [← Matrix.vecL2NormSq_neg (demandVec s t - scaledIncidence o w *ᵥ β), neg_sub]

/-- `lassoL1Reg lam` is proper (finite-valued everywhere). -/
theorem isProper_lassoL1Reg {E : Type*} [Fintype E] {lam : ℝ} (_hlam : 0 ≤ lam) :
    TauCeti.IsProper (lassoL1Reg (E := E) lam) :=
  TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

/-- The epigraph of `lassoL1Reg lam` is convex whenever `0 ≤ lam`. -/
theorem convex_epigraph_lassoL1Reg {E : Type*} [Fintype E] {lam : ℝ} (hlam : 0 ≤ lam) :
    Convex ℝ {p : (E → ℝ) × ℝ | lassoL1Reg lam p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, lassoL1Reg_def, EReal.coe_le_coe_iff] at hp hq ⊢
  change lam * ∑ e : E, |a * p.1 e + b * q.1 e| ≤ a * p.2 + b * q.2
  have hsum :
      ∑ e : E, |a * p.1 e + b * q.1 e| ≤
        a * (∑ e : E, |p.1 e|) + b * (∑ e : E, |q.1 e|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    calc
      |a * p.1 e + b * q.1 e| ≤ |a * p.1 e| + |b * q.1 e| := abs_add_le _ _
      _ = a * |p.1 e| + b * |q.1 e| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmul := mul_le_mul_of_nonneg_left hsum hlam
  nlinarith

/-- `lassoL1Reg lam` is lower semicontinuous on `E → ℝ`. -/
theorem lowerSemicontinuous_lassoL1Reg {E : Type*} [Fintype E] {lam : ℝ} (_hlam : 0 ≤ lam) :
    LowerSemicontinuous (lassoL1Reg (E := E) lam) := by
  classical
  have hsum : Continuous (fun α : E → ℝ ↦ ∑ e : E, |α e|) := by
    refine Finset.induction_on (Finset.univ : Finset E)
      (by simpa using (continuous_const : Continuous fun _ : E → ℝ ↦ (0 : ℝ))) ?_
    intro a s ha ih
    simp_rw [Finset.sum_insert ha]
    exact (continuous_abs.comp (continuous_apply a)).add ih
  exact (continuous_coe_real_ereal.comp (continuous_const.mul hsum)).lowerSemicontinuous

end SplittingAndAugLag

section WoodburyAndInADMM

variable {m n : Type*}

private lemma posDef_smul_one [Finite n] [DecidableEq n] {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ • (1 : Matrix n n ℝ)).PosDef := by
  have := Fintype.ofFinite n
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_one]
  · rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact mul_pos hρ (Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)

/-- For any real matrix `Q` and `ρ > 0`, the normal matrix `Qᵀ * Q + ρ • 1` is positive
definite. -/
theorem posDef_transpose_mul_add_smul_one [Fintype m] [Finite n] [DecidableEq n]
    (Q : Matrix m n ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (Qᵀ * Q + ρ • (1 : Matrix n n ℝ)).PosDef := by
  have hP := posDef_smul_one (n := n) hρ
  simpa only [RCLike.ofReal_real_eq_id, id_eq, div_self hρ.ne', one_smul,
    Matrix.conjTranspose_eq_transpose_of_trivial, add_comm] using
    hP.add_div_smul_conjTranspose_mul_self hρ hρ.le Q

/-- For any real matrix `Q` and `ρ > 0`, the dual normal matrix `Q * Qᵀ + ρ • 1` is positive
definite. -/
theorem posDef_mul_transpose_add_smul_one [Finite m] [DecidableEq m] [Fintype n]
    (Q : Matrix m n ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (Q * Qᵀ + ρ • (1 : Matrix m m ℝ)).PosDef := by
  simpa only [Matrix.transpose_transpose] using posDef_transpose_mul_add_smul_one Qᵀ hρ

/-- For any real matrix `Q` and `ρ > 0`, `Qᵀ * Q + ρ • 1` is invertible. -/
theorem isUnit_transpose_mul_add_smul_one [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsUnit (Qᵀ * Q + ρ • (1 : Matrix n n ℝ)) :=
  (posDef_transpose_mul_add_smul_one Q hρ).isUnit

/-- For any real matrix `Q` and `ρ > 0`, `Q * Qᵀ + ρ • 1` is invertible. -/
theorem isUnit_mul_transpose_add_smul_one [Fintype m] [DecidableEq m] [Fintype n]
    (Q : Matrix m n ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsUnit (Q * Qᵀ + ρ • (1 : Matrix m m ℝ)) :=
  (posDef_mul_transpose_add_smul_one Q hρ).isUnit

/-- Woodbury matrix identity for the ADMM normal system: for any real matrix `Q` and `ρ > 0`,
`(Qᵀ * Q + ρ • 1)⁻¹ = ρ⁻¹ • (1 - Qᵀ * (Q * Qᵀ + ρ • 1)⁻¹ * Q)`. -/
theorem woodbury_lasso_identity [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (Qᵀ * Q + ρ • (1 : Matrix n n ℝ))⁻¹ =
      ρ⁻¹ • (1 - Qᵀ * (Q * Qᵀ + ρ • (1 : Matrix m m ℝ))⁻¹ * Q) := by
  have hP := posDef_smul_one (n := n) hρ
  have hPinv : (ρ • (1 : Matrix n n ℝ))⁻¹ = ρ⁻¹ • (1 : Matrix n n ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul,
      Matrix.mul_one]
  have hW := hP.woodbury_inv_add_div_smul_conjTranspose_mul_self hρ hρ.le Q
  simp only [RCLike.ofReal_real_eq_id, id_eq, div_self hρ.ne', one_smul,
    Matrix.conjTranspose_eq_transpose_of_trivial, hPinv] at hW
  have hcap : ρ • (1 : Matrix m m ℝ) + ρ • (Q * (ρ⁻¹ • (1 : Matrix n n ℝ)) * Qᵀ) =
      Q * Qᵀ + ρ • (1 : Matrix m m ℝ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul,
      Matrix.mul_one, add_comm]
  rw [add_comm (Qᵀ * Q), hW, hcap]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, Matrix.one_mul, Matrix.mul_one]
  have hcoef : ρ * (ρ⁻¹ * ρ⁻¹) = ρ⁻¹ := by field_simp [hρ.ne']
  rw [hcoef]

/-- InADMM linear-system rewrite of the `β`-update: solving `(Q * Qᵀ + ρ • 1) η = Q h` and setting
`β = ρ⁻¹ • (h - Qᵀ η)` yields `(Qᵀ * Q + ρ • 1)⁻¹ h`. -/
theorem inadmm_beta_update_eq [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) {ρ : ℝ} (hρ : 0 < ρ) (h : n → ℝ) :
    ρ⁻¹ • (h - Qᵀ *ᵥ ((Q * Qᵀ + ρ • (1 : Matrix m m ℝ))⁻¹ *ᵥ (Q *ᵥ h))) =
      (Qᵀ * Q + ρ • (1 : Matrix n n ℝ))⁻¹ *ᵥ h := by
  rw [woodbury_lasso_identity Q hρ, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end WoodburyAndInADMM

section Sparsity

/-- The scaled incidence matrix `Q = D W⁻¹` of a positively weighted graph has exactly `2 |E|`
nonzero entries, two per edge column. -/
theorem card_nonzero_scaledIncidence {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) :
    (Finset.univ.filter fun p : V × G.edgeSet ↦ scaledIncidence o w p.1 p.2 ≠ 0).card =
      2 * Fintype.card G.edgeSet := by
  classical
  have hcard :
      (Finset.univ : Finset (Bool × G.edgeSet)).card =
        (Finset.univ.filter fun p : V × G.edgeSet ↦ scaledIncidence o w p.1 p.2 ≠ 0).card := by
    refine Finset.card_bij (fun (be : Bool × G.edgeSet) _ ↦
      (if be.1 then o.src be.2 else o.dst be.2, be.2)) ?_ ?_ ?_
    · rintro ⟨b, e⟩ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, scaledIncidence_apply,
          incidenceMatrix_apply_dst, neg_one_mul, neg_ne_zero]
        exact inv_ne_zero (edgeWeight_ne_zero o hw e)
      | true =>
        simp only [↓reduceIte, scaledIncidence_apply, incidenceMatrix_apply_src, one_mul]
        exact inv_ne_zero (edgeWeight_ne_zero o hw e)
    · rintro ⟨b₁, e₁⟩ _ ⟨b₂, e₂⟩ _ hEq
      have he : e₁ = e₂ := congrArg Prod.snd hEq
      subst he
      have hv : (if b₁ then o.src e₁ else o.dst e₁) =
          (if b₂ then o.src e₁ else o.dst e₁) := congrArg Prod.fst hEq
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd hv.symm (o.src_ne_dst e₁)
      · exact absurd hv (o.src_ne_dst e₁)
      · rfl
    · rintro ⟨v, e⟩ hmem
      rw [Finset.mem_filter] at hmem
      have hne : incidenceMatrix o v e ≠ 0 := by
        intro hz
        exact hmem.2 (by rw [scaledIncidence_apply, hz, zero_mul])
      by_cases ht : o.src e = v
      · exact ⟨(true, e), Finset.mem_univ _, by simp [ht]⟩
      · by_cases hh : o.dst e = v
        · exact ⟨(false, e), Finset.mem_univ _, by simp [hh]⟩
        · exact absurd (incidenceMatrix_apply_of_ne o ht hh) hne
  rw [← hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]

end Sparsity

section ScaledDualADMM

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- One iteration of the scaled-dual ADMM algorithm (`v = u / ρ`) for the shortest-path Lasso
problem. -/
noncomputable def lassoAdmmStep (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V)
    (lam ρ : ℝ) (st : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ) :=
  let β' : G.edgeSet → ℝ := by
    classical
    exact ((scaledIncidence o w)ᵀ * scaledIncidence o w +
      ρ • (1 : Matrix G.edgeSet G.edgeSet ℝ))⁻¹ *ᵥ
      ((scaledIncidence o w)ᵀ *ᵥ demandVec s t + ρ • (st.2.1 - st.2.2))
  let α' := Optimization.vecSoftThreshold (fun _ ↦ lam / ρ) (β' + st.2.2)
  (β', α', st.2.2 + (β' - α'))

/-- First component (`β`-update) of `lassoAdmmStep`. -/
lemma lassoAdmmStep_fst [DecidableEq G.edgeSet] (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) (lam ρ : ℝ) (st : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    (lassoAdmmStep o w s t lam ρ st).1 =
      ((scaledIncidence o w)ᵀ * scaledIncidence o w +
        ρ • (1 : Matrix G.edgeSet G.edgeSet ℝ))⁻¹ *ᵥ
        ((scaledIncidence o w)ᵀ *ᵥ demandVec s t + ρ • (st.2.1 - st.2.2)) := by
  unfold lassoAdmmStep
  dsimp only
  congr!

/-- Second component (`α`-update via soft thresholding) of `lassoAdmmStep`. -/
lemma lassoAdmmStep_snd_fst (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) (lam ρ : ℝ) (st : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    (lassoAdmmStep o w s t lam ρ st).2.1 =
      Optimization.vecSoftThreshold (fun _ ↦ lam / ρ)
        ((lassoAdmmStep o w s t lam ρ st).1 + st.2.2) := by
  rfl

/-- Third component (scaled dual `v`-update) of `lassoAdmmStep`. -/
lemma lassoAdmmStep_snd_snd (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) (lam ρ : ℝ) (st : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    (lassoAdmmStep o w s t lam ρ st).2.2 =
      st.2.2 + ((lassoAdmmStep o w s t lam ρ st).1 - (lassoAdmmStep o w s t lam ρ st).2.1) := by
  rfl

/-- Explicit formula for `lassoAdmmStep`. -/
lemma lassoAdmmStep_def [DecidableEq G.edgeSet] (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) (lam ρ : ℝ) (st : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    lassoAdmmStep o w s t lam ρ st =
      let Q := scaledIncidence o w
      let β' := (Qᵀ * Q + ρ • (1 : Matrix G.edgeSet G.edgeSet ℝ))⁻¹ *ᵥ
        (Qᵀ *ᵥ demandVec s t + ρ • (st.2.1 - st.2.2))
      let α' := Optimization.vecSoftThreshold (fun _ ↦ lam / ρ) (β' + st.2.2)
      (β', α', st.2.2 + (β' - α')) :=
  Prod.ext (lassoAdmmStep_fst o w s t lam ρ st) <|
    Prod.ext
      (by rw [lassoAdmmStep_snd_fst, lassoAdmmStep_fst])
      (by rw [lassoAdmmStep_snd_snd, lassoAdmmStep_snd_fst, lassoAdmmStep_fst])

/-- Rewriting the `β`-update of `lassoAdmmStep` in InADMM form via the Woodbury identity. -/
theorem lassoAdmmStep_fst_eq_inadmm [DecidableEq V] (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (st : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    let Q := scaledIncidence o w
    let h := Qᵀ *ᵥ demandVec s t + ρ • (st.2.1 - st.2.2)
    (lassoAdmmStep o w s t lam ρ st).1 =
      ρ⁻¹ • (h - Qᵀ *ᵥ ((Q * Qᵀ + ρ • (1 : Matrix V V ℝ))⁻¹ *ᵥ (Q *ᵥ h))) := by
  classical
  dsimp only
  rw [lassoAdmmStep_fst, inadmm_beta_update_eq (scaledIncidence o w) hρ]

/-- Closed-form identification of the ADMM proximal `t`-update for `lassoL1Reg` with
coordinatewise soft thresholding. -/
theorem admmStepT_lassoL1Reg {E : Type*} [Fintype E] [DecidableEq E]
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ) (β' u : E → ℝ) :
    Optimization.admmStepT (1 : Matrix E E ℝ) (lassoL1Reg lam) ρ β' u =
      Optimization.vecSoftThreshold (fun _ ↦ lam / ρ) (β' + ρ⁻¹ • u) := by
  symm
  let A : Matrix (Fin 0) E ℝ := 0
  let b : Fin 0 → ℝ := 0
  rw [← Optimization.isMin_augLagrangian_t_iff_eq_admmStepT A 1 b (isProper_lassoL1Reg hlam)
    (convex_epigraph_lassoL1Reg hlam) (lowerSemicontinuous_lassoL1Reg hlam) 0 hρ β' u]
  intro α
  let q := β' + ρ⁻¹ • u
  have hq : Optimization.admmAuxQ (1 : Matrix E E ℝ) ρ β' u = q := by
    rw [Optimization.admmAuxQ_def, Matrix.one_mulVec]
  rw [Optimization.augLagrangian_eq_t_prox_add A 1 b (lassoL1Reg lam) 0 hρ.ne',
    Optimization.augLagrangian_eq_t_prox_add A 1 b (lassoL1Reg lam) 0 hρ.ne', hq]
  refine add_le_add ?_ le_rfl
  rw [lassoL1Reg_def, lassoL1Reg_def, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hprox := (Optimization.proximal_le_forall_iff_eq_vecSoftThreshold
    (fun _ ↦ div_nonneg hlam hρ.le) q
    (Optimization.vecSoftThreshold (fun _ ↦ lam / ρ) q)).mpr rfl α
  have hscale := mul_le_mul_of_nonneg_left hprox hρ.le
  have hrewrite : ∀ z : E → ℝ,
      ρ * ((1 / 2 : ℝ) * Matrix.vecL2NormSq (q - z) + ∑ e : E, (lam / ρ) * |z e|) =
        lam * ∑ e : E, |z e| + (ρ / 2) * Matrix.vecL2NormSq (z - q) := by
    intro z
    rw [← Finset.mul_sum, ← Matrix.vecL2NormSq_neg (z - q), neg_sub]
    field_simp [hρ.ne']
    ring
  rwa [hrewrite, hrewrite] at hscale

/-- Exact conjugacy between the scaled-dual iteration `lassoAdmmStep` (`v = u / ρ`) and the
unscaled canonical `Optimization.admmStep` under `u = ρ • v`. -/
theorem lassoAdmmStep_conj_optimization_admmStep [DecidableEq G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) {lam ρ : ℝ}
    (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    (st : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    let st' := lassoAdmmStep o w s t lam ρ st
    (st'.1, st'.2.1, ρ • st'.2.2) =
      Optimization.admmStep (scaledIncidence o w) 1 (demandVec s t)
        (lassoL1Reg lam) 1 ρ (st.1, st.2.1, ρ • st.2.2) := by
  dsimp only
  have h1 : (lassoAdmmStep o w s t lam ρ st).1 =
      (Optimization.admmStep (scaledIncidence o w) 1 (demandVec s t)
        (lassoL1Reg lam) 1 ρ (st.1, st.2.1, ρ • st.2.2)).1 := by
    rw [lassoAdmmStep_fst, Optimization.admmStep_fst, Optimization.admmStepX_def,
      Optimization.admmXNormal_def, Optimization.admmAuxV_def, Matrix.transpose_one,
      Matrix.mul_one, Matrix.one_mulVec, one_smul, one_smul, inv_smul_smul₀ hρ.ne']
  have h2 : (lassoAdmmStep o w s t lam ρ st).2.1 =
      (Optimization.admmStep (scaledIncidence o w) 1 (demandVec s t)
        (lassoL1Reg lam) 1 ρ (st.1, st.2.1, ρ • st.2.2)).2.1 := by
    rw [lassoAdmmStep_snd_fst, Optimization.admmStep_snd_fst, ← h1,
      admmStepT_lassoL1Reg hlam hρ, inv_smul_smul₀ hρ.ne']
  have h3 : ρ • (lassoAdmmStep o w s t lam ρ st).2.2 =
      (Optimization.admmStep (scaledIncidence o w) 1 (demandVec s t)
        (lassoL1Reg lam) 1 ρ (st.1, st.2.1, ρ • st.2.2)).2.2 := by
    rw [lassoAdmmStep_snd_snd, Optimization.admmStep_snd_snd, Optimization.admmStepLam_def,
      Matrix.one_mulVec, ← h1, ← h2]
    ext e
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Iterate conjugacy between `(lassoAdmmStep ...)^[k]` and `(Optimization.admmStep ...)^[k]`
under `u = ρ • v`. -/
theorem iterate_lassoAdmmStep_conj_optimization_admmStep [DecidableEq G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) {lam ρ : ℝ}
    (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    (st₀ : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) (k : ℕ) :
    let stk := (lassoAdmmStep o w s t lam ρ)^[k] st₀
    (stk.1, stk.2.1, ρ • stk.2.2) =
      (Optimization.admmStep (scaledIncidence o w) 1 (demandVec s t)
        (lassoL1Reg lam) 1 ρ)^[k] (st₀.1, st₀.2.1, ρ • st₀.2.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact lassoAdmmStep_conj_optimization_admmStep o w s t hlam hρ _

omit [Fintype V] in
private lemma ker_scaledIncidence_one [DecidableEq G.edgeSet] (o : EdgeOrientation G)
    (w : V → V → ℝ) :
    ∀ x : G.edgeSet → ℝ, scaledIncidence o w *ᵥ x = 0 →
      (1 : Matrix G.edgeSet G.edgeSet ℝ) *ᵥ x = 0 → x = 0 :=
  fun _ _ hL ↦ by simpa only [Matrix.one_mulVec] using hL

private lemma exists_isAugLagSaddlePoint_of_isLassoMinimizer [DecidableEq G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ)
    {βStar : G.edgeSet → ℝ} (hmin : IsLassoMinimizer o w s t lam βStar) :
    ∃ uStar : G.edgeSet → ℝ, Optimization.IsAugLagSaddlePoint (scaledIncidence o w)
      (1 : Matrix G.edgeSet G.edgeSet ℝ) (demandVec s t) (lassoL1Reg lam) 1 ρ βStar
      ((1 : Matrix G.edgeSet G.edgeSet ℝ) *ᵥ βStar) uStar := by
  have hcomp : ∀ x : G.edgeSet → ℝ,
      Optimization.admmCompositeObj (scaledIncidence o w) (1 : Matrix G.edgeSet G.edgeSet ℝ)
          (demandVec s t) (lassoL1Reg lam) 1 βStar ≤
        Optimization.admmCompositeObj (scaledIncidence o w) (1 : Matrix G.edgeSet G.edgeSet ℝ)
          (demandVec s t) (lassoL1Reg lam) 1 x := by
    intro x
    rw [admmCompositeObj_lassoL1Reg_eq, admmCompositeObj_lassoL1Reg_eq, EReal.coe_le_coe_iff]
    exact (isLassoMinimizer_iff.mp hmin) x
  exact Optimization.exists_isAugLagSaddlePoint
    (G := lassoL1Reg lam) (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_top _)
    (convex_epigraph_lassoL1Reg hlam) zero_le_one hρ hcomp

/-- Any fixed point `(β, α, v)` of `lassoAdmmStep` (for `λ > 0`, `ρ > 0`) satisfies `α = β` and
yields a global minimizer `β` of the shortest-path Lasso problem. -/
theorem lassoAdmmStep_fixedPoint_implies_isLassoMinimizer (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) {β α v : G.edgeSet → ℝ}
    (hfp : lassoAdmmStep o w s t lam ρ (β, α, v) = (β, α, v)) :
    α = β ∧ IsLassoMinimizer o w s t lam β := by
  classical
  have hconj := lassoAdmmStep_conj_optimization_admmStep o w s t hlam.le hρ (β, α, v)
  dsimp only at hconj
  rw [hfp] at hconj
  have hsp : Optimization.IsAugLagSaddlePoint (scaledIncidence o w) 1 (demandVec s t)
      (lassoL1Reg lam) 1 ρ β α (ρ • v) :=
    (Optimization.admmStep_eq_self_iff_isAugLagSaddlePoint (ker_scaledIncidence_one o w)
      (isProper_lassoL1Reg hlam.le) (convex_epigraph_lassoL1Reg hlam.le)
      (lowerSemicontinuous_lassoL1Reg hlam.le) one_pos hρ (demandVec s t) (β, α, ρ • v)).mp
      hconj.symm
  refine ⟨by simpa only [Matrix.one_mulVec] using hsp.eq_mulVec, ?_⟩
  rw [isLassoMinimizer_iff]
  intro β'
  have hle := hsp.admmCompositeObj_le β'
  rwa [admmCompositeObj_lassoL1Reg_eq, admmCompositeObj_lassoL1Reg_eq,
    EReal.coe_le_coe_iff] at hle

/-- Conversely, every global minimizer `β` of the shortest-path Lasso problem (for `λ > 0`,
`ρ > 0`) extends to a fixed point `(β, β, v)` of `lassoAdmmStep`. -/
theorem exists_lassoAdmmStep_fixedPoint_of_isLassoMinimizer (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) {β : G.edgeSet → ℝ}
    (hmin : IsLassoMinimizer o w s t lam β) :
    ∃ v : G.edgeSet → ℝ, lassoAdmmStep o w s t lam ρ (β, β, v) = (β, β, v) := by
  classical
  obtain ⟨uStar, hsp⟩ := exists_isAugLagSaddlePoint_of_isLassoMinimizer o w s t hlam.le hρ.le hmin
  rw [Matrix.one_mulVec] at hsp
  have hfp_opt : Optimization.admmStep (scaledIncidence o w) 1 (demandVec s t)
      (lassoL1Reg lam) 1 ρ (β, β, uStar) = (β, β, uStar) :=
    (Optimization.admmStep_eq_self_iff_isAugLagSaddlePoint (ker_scaledIncidence_one o w)
      (isProper_lassoL1Reg hlam.le) (convex_epigraph_lassoL1Reg hlam.le)
      (lowerSemicontinuous_lassoL1Reg hlam.le) one_pos hρ (demandVec s t) (β, β, uStar)).mpr hsp
  refine ⟨ρ⁻¹ • uStar, ?_⟩
  have hconj := lassoAdmmStep_conj_optimization_admmStep o w s t hlam.le hρ (β, β, ρ⁻¹ • uStar)
  dsimp only at hconj
  rw [smul_inv_smul₀ hρ.ne', hfp_opt] at hconj
  have h1 : (lassoAdmmStep o w s t lam ρ (β, β, ρ⁻¹ • uStar)).1 = β :=
    congrArg (fun p ↦ p.1) hconj
  have h2 : (lassoAdmmStep o w s t lam ρ (β, β, ρ⁻¹ • uStar)).2.1 = β :=
    congrArg (fun p ↦ p.2.1) hconj
  have h3' : ρ • (lassoAdmmStep o w s t lam ρ (β, β, ρ⁻¹ • uStar)).2.2 = uStar :=
    congrArg (fun p ↦ p.2.2) hconj
  have h3 : (lassoAdmmStep o w s t lam ρ (β, β, ρ⁻¹ • uStar)).2.2 = ρ⁻¹ • uStar :=
    (inv_smul_smul₀ hρ.ne' _).symm.trans (congrArg (ρ⁻¹ • ·) h3')
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Convergence of the squared primal feasibility residual `‖α^{(k+1)} - β^{(k+1)}‖₂² → 0`
along scaled-dual ADMM iterates. -/
theorem tendsto_lassoAdmmStep_primal_residual (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    (st₀ : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    Tendsto (fun k : ℕ ↦ Matrix.vecL2NormSq
      (((lassoAdmmStep o w s t lam ρ)^[k + 1] st₀).2.1 -
        ((lassoAdmmStep o w s t lam ρ)^[k + 1] st₀).1)) atTop (𝓝 0) := by
  classical
  obtain ⟨βStar, hmin⟩ := exists_isLassoMinimizer o w s t hlam
  obtain ⟨uStar, hsp⟩ := exists_isAugLagSaddlePoint_of_isLassoMinimizer o w s t hlam.le hρ.le hmin
  have htend := Optimization.tendsto_admmStep_primal_residual_zero (ker_scaledIncidence_one o w)
    (isProper_lassoL1Reg hlam.le) (convex_epigraph_lassoL1Reg hlam.le)
    (lowerSemicontinuous_lassoL1Reg hlam.le) one_pos hρ hsp (st₀.1, st₀.2.1, ρ • st₀.2.2)
  refine htend.congr fun k ↦ ?_
  have hk := iterate_lassoAdmmStep_conj_optimization_admmStep o w s t hlam.le hρ st₀ (k + 1)
  dsimp only at hk
  have h1 : ((lassoAdmmStep o w s t lam ρ)^[k + 1] st₀).1 =
      ((Optimization.admmStep (scaledIncidence o w) 1 (demandVec s t)
        (lassoL1Reg lam) 1 ρ)^[k + 1] (st₀.1, st₀.2.1, ρ • st₀.2.2)).1 :=
    congrArg (fun p ↦ p.1) hk
  have h2 : ((lassoAdmmStep o w s t lam ρ)^[k + 1] st₀).2.1 =
      ((Optimization.admmStep (scaledIncidence o w) 1 (demandVec s t)
        (lassoL1Reg lam) 1 ρ)^[k + 1] (st₀.1, st₀.2.1, ρ • st₀.2.2)).2.1 :=
    congrArg (fun p ↦ p.2.1) hk
  rw [Matrix.one_mulVec, h1, h2]

/-- Convergence of the squared dual step residual `‖α^{(k+1)} - α^{(k)}‖₂² → 0` along
scaled-dual ADMM iterates. -/
theorem tendsto_lassoAdmmStep_dual_step (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    (st₀ : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    Tendsto (fun k : ℕ ↦ Matrix.vecL2NormSq
      (((lassoAdmmStep o w s t lam ρ)^[k + 1] st₀).2.1 -
        ((lassoAdmmStep o w s t lam ρ)^[k] st₀).2.1)) atTop (𝓝 0) := by
  classical
  obtain ⟨βStar, hmin⟩ := exists_isLassoMinimizer o w s t hlam
  obtain ⟨uStar, hsp⟩ := exists_isAugLagSaddlePoint_of_isLassoMinimizer o w s t hlam.le hρ.le hmin
  have htend := Optimization.tendsto_admmStep_dual_step_zero (ker_scaledIncidence_one o w)
    (isProper_lassoL1Reg hlam.le) (convex_epigraph_lassoL1Reg hlam.le)
    (lowerSemicontinuous_lassoL1Reg hlam.le) one_pos hρ hsp (st₀.1, st₀.2.1, ρ • st₀.2.2)
  refine htend.congr fun k ↦ ?_
  have hk1 := iterate_lassoAdmmStep_conj_optimization_admmStep o w s t hlam.le hρ st₀ (k + 1)
  have hk0 := iterate_lassoAdmmStep_conj_optimization_admmStep o w s t hlam.le hρ st₀ k
  dsimp only at hk1 hk0
  have h21 : ((lassoAdmmStep o w s t lam ρ)^[k + 1] st₀).2.1 =
      ((Optimization.admmStep (scaledIncidence o w) 1 (demandVec s t)
        (lassoL1Reg lam) 1 ρ)^[k + 1] (st₀.1, st₀.2.1, ρ • st₀.2.2)).2.1 :=
    congrArg (fun p ↦ p.2.1) hk1
  have h20 : ((lassoAdmmStep o w s t lam ρ)^[k] st₀).2.1 =
      ((Optimization.admmStep (scaledIncidence o w) 1 (demandVec s t)
        (lassoL1Reg lam) 1 ρ)^[k] (st₀.1, st₀.2.1, ρ • st₀.2.2)).2.1 :=
    congrArg (fun p ↦ p.2.1) hk0
  rw [h21, h20]

/-- Convergence of the squared fidelity discrepancy `‖Q (β^{(k+1)} - β*)‖₂² → 0` against any
Lasso minimizer `β*` along scaled-dual ADMM iterates. -/
theorem tendsto_lassoAdmmStep_fit_diff (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    (st₀ : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ))
    {βStar : G.edgeSet → ℝ} (hmin : IsLassoMinimizer o w s t lam βStar) :
    Tendsto (fun k : ℕ ↦ Matrix.vecL2NormSq
      (scaledIncidence o w *ᵥ (((lassoAdmmStep o w s t lam ρ)^[k + 1] st₀).1 - βStar)))
      atTop (𝓝 0) := by
  classical
  obtain ⟨uStar, hsp⟩ := exists_isAugLagSaddlePoint_of_isLassoMinimizer o w s t hlam.le hρ.le hmin
  have htend := Optimization.tendsto_admmStep_fidelity_diff_zero (ker_scaledIncidence_one o w)
    (isProper_lassoL1Reg hlam.le) (convex_epigraph_lassoL1Reg hlam.le)
    (lowerSemicontinuous_lassoL1Reg hlam.le) one_pos hρ hsp (st₀.1, st₀.2.1, ρ • st₀.2.2)
  refine htend.congr fun k ↦ ?_
  have hk := iterate_lassoAdmmStep_conj_optimization_admmStep o w s t hlam.le hρ st₀ (k + 1)
  dsimp only at hk
  have h1 : ((lassoAdmmStep o w s t lam ρ)^[k + 1] st₀).1 =
      ((Optimization.admmStep (scaledIncidence o w) 1 (demandVec s t)
        (lassoL1Reg lam) 1 ρ)^[k + 1] (st₀.1, st₀.2.1, ρ • st₀.2.2)).1 :=
    congrArg (fun p ↦ p.1) hk
  rw [h1]

end ScaledDualADMM

section LiteralMixedScalingCounterexample

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- The mixed-scaling ADMM update mixing the scaled `β`-update with the unscaled `α`- and
`v`-updates: `β' = (Qᵀ Q + ρ I)⁻¹ (Qᵀ y + ρ (α - v))`, `α' = S_{λ/ρ}(β' + ρ⁻¹ v)`, and
`v' = v + ρ (β' - α')`. -/
noncomputable def literalMixedAdmmStep (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V)
    (lam ρ : ℝ) (st : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ) :=
  let β' : G.edgeSet → ℝ := by
    classical
    exact ((scaledIncidence o w)ᵀ * scaledIncidence o w +
      ρ • (1 : Matrix G.edgeSet G.edgeSet ℝ))⁻¹ *ᵥ
      ((scaledIncidence o w)ᵀ *ᵥ demandVec s t + ρ • (st.2.1 - st.2.2))
  let α' := Optimization.vecSoftThreshold (fun _ ↦ lam / ρ) (β' + ρ⁻¹ • st.2.2)
  (β', α', st.2.2 + ρ • (β' - α'))

/-- First component of `literalMixedAdmmStep`. -/
lemma literalMixedAdmmStep_fst [DecidableEq G.edgeSet] (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) (lam ρ : ℝ) (st : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    (literalMixedAdmmStep o w s t lam ρ st).1 =
      ((scaledIncidence o w)ᵀ * scaledIncidence o w +
        ρ • (1 : Matrix G.edgeSet G.edgeSet ℝ))⁻¹ *ᵥ
        ((scaledIncidence o w)ᵀ *ᵥ demandVec s t + ρ • (st.2.1 - st.2.2)) := by
  unfold literalMixedAdmmStep
  dsimp only
  congr!

/-- Second component of `literalMixedAdmmStep`. -/
lemma literalMixedAdmmStep_snd_fst (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) (lam ρ : ℝ) (st : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    (literalMixedAdmmStep o w s t lam ρ st).2.1 =
      Optimization.vecSoftThreshold (fun _ ↦ lam / ρ)
        ((literalMixedAdmmStep o w s t lam ρ st).1 + ρ⁻¹ • st.2.2) := by
  rfl

/-- Third component of `literalMixedAdmmStep`. -/
lemma literalMixedAdmmStep_snd_snd (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) (lam ρ : ℝ) (st : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    (literalMixedAdmmStep o w s t lam ρ st).2.2 =
      st.2.2 + ρ • ((literalMixedAdmmStep o w s t lam ρ st).1 -
        (literalMixedAdmmStep o w s t lam ρ st).2.1) := by
  rfl

/-- Explicit formula for `literalMixedAdmmStep`. -/
lemma literalMixedAdmmStep_def [DecidableEq G.edgeSet] (o : EdgeOrientation G) (w : V → V → ℝ)
    (s t : V) (lam ρ : ℝ) (st : (G.edgeSet → ℝ) × (G.edgeSet → ℝ) × (G.edgeSet → ℝ)) :
    literalMixedAdmmStep o w s t lam ρ st =
      let Q := scaledIncidence o w
      let β' := (Qᵀ * Q + ρ • (1 : Matrix G.edgeSet G.edgeSet ℝ))⁻¹ *ᵥ
        (Qᵀ *ᵥ demandVec s t + ρ • (st.2.1 - st.2.2))
      let α' := Optimization.vecSoftThreshold (fun _ ↦ lam / ρ) (β' + ρ⁻¹ • st.2.2)
      (β', α', st.2.2 + ρ • (β' - α')) :=
  Prod.ext (literalMixedAdmmStep_fst o w s t lam ρ st) <|
    Prod.ext
      (by rw [literalMixedAdmmStep_snd_fst, literalMixedAdmmStep_fst])
      (by rw [literalMixedAdmmStep_snd_snd, literalMixedAdmmStep_snd_fst,
        literalMixedAdmmStep_fst])

/-- Counterexample showing that the literal mixed-scaling ADMM update admits a fixed point whose
primal iterate is not a Lasso minimizer: on the complete graph on `Fin 2` with unit edge weights,
`s = 0`, `t = 1`, `λ = 1`, and `ρ = 2`, the triple `(0, 0, 1)` is fixed by
`literalMixedAdmmStep`, whereas `β = 0` is strictly suboptimal relative to `β = 1 / 2`. -/
theorem exists_literalMixedAdmmStep_fixedPoint_not_minimizer :
    ∃ (o : EdgeOrientation (⊤ : SimpleGraph (Fin 2)))
      (β α v : (⊤ : SimpleGraph (Fin 2)).edgeSet → ℝ),
      (⊤ : SimpleGraph (Fin 2)).IsPosEdgeWeight (fun _ _ ↦ (1 : ℝ)) ∧
      literalMixedAdmmStep o (fun _ _ ↦ (1 : ℝ)) 0 1 1 2 (β, α, v) = (β, α, v) ∧
      ¬ IsLassoMinimizer o (fun _ _ ↦ (1 : ℝ)) 0 1 1 β := by
  let G : SimpleGraph (Fin 2) := ⊤
  let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hedge : ∀ e : G.edgeSet, s((0 : Fin 2), 1) = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.mem_edgeSet.mp he
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hab
  let e₀ : G.edgeSet := ⟨s(0, 1), by simp [G]⟩
  have he_eq : ∀ e : G.edgeSet, e = e₀ := fun e ↦ Subtype.ext (hedge e).symm
  let o : EdgeOrientation G := ⟨fun _ ↦ 0, fun _ ↦ 1, hedge⟩
  let v₀ : G.edgeSet → ℝ := fun _ ↦ 1
  refine ⟨o, 0, 0, v₀, G.isPosEdgeWeight_const one_pos, ?_, ?_⟩
  · have hrhs : (scaledIncidence o w)ᵀ *ᵥ demandVec (0 : Fin 2) 1 +
        (2 : ℝ) • ((0 : G.edgeSet → ℝ) - v₀) = 0 := by
      ext e
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
        transpose_scaledIncidence_mulVec, smul_eq_mul, edgeWeight_def, v₀, o, w]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      rw [demandVec_apply_left h01, demandVec_apply_right h01]
      norm_num
    have hβ : (literalMixedAdmmStep o w 0 1 1 2 (0, 0, v₀)).1 = 0 := by
      rw [literalMixedAdmmStep_fst, hrhs, Matrix.mulVec_zero]
    have hα : (literalMixedAdmmStep o w 0 1 1 2 (0, 0, v₀)).2.1 = 0 := by
      rw [literalMixedAdmmStep_snd_fst, hβ]
      ext e
      rw [Optimization.vecSoftThreshold_apply, Pi.zero_apply]
      apply Real.softThreshold_of_abs_le
      simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, v₀]
      norm_num
    have hv : (literalMixedAdmmStep o w 0 1 1 2 (0, 0, v₀)).2.2 = v₀ := by
      rw [literalMixedAdmmStep_snd_snd, hβ, hα, sub_self, smul_zero, add_zero]
    exact Prod.ext hβ (Prod.ext hα hv)
  · intro hmin
    let β₁ : G.edgeSet → ℝ := fun _ ↦ 1 / 2
    have hle := (isLassoMinimizer_iff.mp hmin) β₁
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hval0 : lassoObj o w 0 1 1 0 = 1 := by
      rw [lassoObj_eq, Matrix.mulVec_zero, sub_zero, Matrix.vecL2NormSq_def, Fin.sum_univ_two,
        demandVec_apply_left h01, demandVec_apply_right h01]
      simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, add_zero]
      norm_num
    have hmul : ∀ x : Fin 2, (scaledIncidence o w *ᵥ β₁) x =
        scaledIncidence o w x e₀ * (1 / 2) := by
      intro x
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single e₀]
      · intro e _ hne
        exact absurd (he_eq e) hne
      · intro hnot
        exact absurd (Finset.mem_univ e₀) hnot
    have hsum_abs : ∑ e : G.edgeSet, |β₁ e| = 1 / 2 := by
      rw [Finset.sum_eq_single e₀]
      · norm_num [β₁]
      · intro e _ hne
        exact absurd (he_eq e) hne
      · intro hnot
        exact absurd (Finset.mem_univ e₀) hnot
    have hQ0 : scaledIncidence o w 0 e₀ = 1 := by
      rw [scaledIncidence_apply, edgeWeight_def]
      change incidenceMatrix o (o.src e₀) e₀ * (w 0 1)⁻¹ = 1
      rw [incidenceMatrix_apply_src]
      norm_num [w]
    have hQ1 : scaledIncidence o w 1 e₀ = -1 := by
      rw [scaledIncidence_apply, edgeWeight_def]
      change incidenceMatrix o (o.dst e₀) e₀ * (w 0 1)⁻¹ = -1
      rw [incidenceMatrix_apply_dst]
      norm_num [w]
    have hval1 : lassoObj o w 0 1 1 β₁ = 3 / 4 := by
      rw [lassoObj_eq, Matrix.vecL2NormSq_def, Fin.sum_univ_two, hsum_abs]
      simp only [Pi.sub_apply, hmul, demandVec_apply_left h01, demandVec_apply_right h01,
        hQ0, hQ1]
      norm_num
    linarith

end LiteralMixedScalingCounterexample

end Papers.arxiv_2005_09152
