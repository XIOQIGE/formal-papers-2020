/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Schiela, Matthias Stöcklein, Martin
   Weiser, "A Primal-Dual Projection Algorithm for Efficient Constraint Preconditioning",
   arXiv:2012.01848, https://arxiv.org/abs/2012.01848, DOI: https://doi.org/10.1137/20m1380739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2012_01848.GeneralPDPBridge

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Quotient-Space Convergence Analysis for General Primal-Dual Projection

Infinite-dimensional real Hilbert-space formalization of the quotient-space convergence theory
and posterior error estimation in Section 4 ("Convergence analysis", lines 575–711 and 801–840) of
Schiela, Stöcklein, and Weiser, *A primal dual projection algorithm for efficient constraint
preconditioning* (`arXiv:2012.01848`). Companion examples and an infinite-dimensional `lp 2`
convergence witness live in `Papers.arxiv_2012_01848.QuotientConvergenceExamples`.

## Main declarations

- **Reduced and quotient functionals**: `Papers.arxiv_2012_01848.reducedObj`,
  `Papers.arxiv_2012_01848.projQuotLift`,
  `Papers.arxiv_2012_01848.quotLinear`, `Papers.arxiv_2012_01848.quotEnergyForm`,
  `Papers.arxiv_2012_01848.isCoercive_quotEnergyForm`, `Papers.arxiv_2012_01848.quotObj`,
  `Papers.arxiv_2012_01848.hasFDerivAt_reducedObj`,
  `Papers.arxiv_2012_01848.hasFDerivAt_quotObj`,
  `Papers.arxiv_2012_01848.isMinOn_quotObj_iff_isMinOn_range`,
  `Papers.arxiv_2012_01848.isMinOn_quotObj_iff`,
  `Papers.arxiv_2012_01848.directional_deriv_quotObj_eq_add_pdpMultiplier`.
- **Quotient inner product well-definedness**:
  `Papers.arxiv_2012_01848.eq_quotientRep_of_isMinOn_quotientSlice`,
  `Papers.arxiv_2012_01848.quotientSurrogateForm_wellDefined`.
- **Algorithm 3 and equivalence with General PDP**: `Papers.arxiv_2012_01848.quotOpt`,
  `Papers.arxiv_2012_01848.mkQ_pdpOpt_eq_quotOpt`, `Papers.arxiv_2012_01848.quotSteepestDir`,
  `Papers.arxiv_2012_01848.quotSteepestDir_isMinOn`, `Papers.arxiv_2012_01848.quotLineStep`,
  `Papers.arxiv_2012_01848.quotLineStep_eq_div`, `Papers.arxiv_2012_01848.quotSteepestStep`,
  `Papers.arxiv_2012_01848.quotSteepestSeq`,
  `Papers.arxiv_2012_01848.mkQ_pdpPrimalDir_eq_quotSteepestDir`,
  `Papers.arxiv_2012_01848.pdpLineStep_eq_quotLineStep`,
  `Papers.arxiv_2012_01848.pdpSeq_equiv_quotSteepestSeq`.
- **Linear convergence (`thm:speed`)**: `Papers.arxiv_2012_01848.quotEnergyNorm`,
  `Papers.arxiv_2012_01848.sqrt_bilin_pdpSeq_succ_sub_opt_le`,
  `Papers.arxiv_2012_01848.sqrt_bilin_pdpSeq_sub_opt_le`,
  `Papers.arxiv_2012_01848.sqrt_bilin_pdpSeq_stepDiff_succ_le`,
  `Papers.arxiv_2012_01848.quotEnergyNorm_pdpSeq_sub_opt_le`.
- **Error estimate and termination criteria**: `Papers.arxiv_2012_01848.pdpContractionEst`,
  `Papers.arxiv_2012_01848.pdpErrorEst`, `Papers.arxiv_2012_01848.pdpInitLowerEst`,
  `Papers.arxiv_2012_01848.pdpContractionEst_le`,
  `Papers.arxiv_2012_01848.hasSum_bilin_pdpSeq_stepDiff`,
  `Papers.arxiv_2012_01848.bilin_pdpSeq_init_error_two_sided_bounds`,
  `Papers.arxiv_2012_01848.sqrt_bilin_sub_pdpSeq_le_pdpErrorEst`,
  `Papers.arxiv_2012_01848.pdp_termination_criterion`.

## Source correspondence

Read against `paper_arxiv.tex`, Section 4 (lines 575–840):
- `\label{eq:problemQuot}`, `\eqref{eq:directional-derivative-XW}` (lines 581–615):
  `Papers.arxiv_2012_01848.reducedObj`, `Papers.arxiv_2012_01848.quotObj`,
  `Papers.arxiv_2012_01848.isMinOn_quotObj_iff`,
  `Papers.arxiv_2012_01848.directional_deriv_quotObj_eq_add_pdpMultiplier`.
- `\label{lem:scalar-product-welldefined}` (lines 620–635):
  `Papers.arxiv_2012_01848.quotientSurrogateForm_wellDefined`.
- `\label{alg:AbstractGM}`, `\eqref{eq:gradient-step}`, `\eqref{eq:stepsize-SDM-XW}`, equivalence
  Proposition (lines 650–694): `Papers.arxiv_2012_01848.quotSteepestDir_isMinOn`,
  `Papers.arxiv_2012_01848.quotLineStep_eq_div`, `Papers.arxiv_2012_01848.quotSteepestSeq`,
  `Papers.arxiv_2012_01848.pdpSeq_equiv_quotSteepestSeq`.
- `\label{thm:speed}` (lines 697–711):
  `Papers.arxiv_2012_01848.sqrt_bilin_pdpSeq_succ_sub_opt_le`,
  `Papers.arxiv_2012_01848.sqrt_bilin_pdpSeq_sub_opt_le`,
  `Papers.arxiv_2012_01848.sqrt_bilin_pdpSeq_stepDiff_succ_le`,
  `Papers.arxiv_2012_01848.quotEnergyNorm_pdpSeq_sub_opt_le`.
- `\label{terminationCriterion0}`, `\eqref{eq:gradientSum}`, `\label{terminationCriterion}`
  (lines 801–840): `Papers.arxiv_2012_01848.pdpContractionEst_le`,
  `Papers.arxiv_2012_01848.hasSum_bilin_pdpSeq_stepDiff`,
  `Papers.arxiv_2012_01848.bilin_pdpSeq_init_error_two_sided_bounds`,
  `Papers.arxiv_2012_01848.sqrt_bilin_sub_pdpSeq_le_pdpErrorEst`,
  `Papers.arxiv_2012_01848.pdp_termination_criterion`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2012_01848

open Optimization

/-! ### Section 1: Reduced and Quotient Functionals -/

section ReducedAndQuotientObj

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The reduced quadratic functional `f̂(x) := q(P x)` on `X`. -/
noncomputable def reducedObj (P : X →L[ℝ] X) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (x : X) : ℝ := bilinQuadratic q₀ ℓ₀ b (P x)

theorem reducedObj_def (P : X →L[ℝ] X) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ)
    (x : X) : reducedObj P q₀ ℓ₀ b x = bilinQuadratic q₀ ℓ₀ b (P x) := rfl
@[simp, grind =] theorem reducedObj_apply (P : X →L[ℝ] X) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (x : X) :
    reducedObj P q₀ ℓ₀ b x = q₀ + ℓ₀ (P x) + (1 / 2 : ℝ) * b (P x) (P x) := rfl

/-- Exact Fréchet derivative of `reducedObj`: `f̂'(x) = P^* (ℓ₀ + b (P x))`. -/
theorem hasFDerivAt_reducedObj (P : X →L[ℝ] X) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u) (x : X) :
    HasFDerivAt (reducedObj P q₀ ℓ₀ b) (P.precomp ℝ (ℓ₀ + b (P x))) x :=
  (hasFDerivAt_bilinQuadratic q₀ ℓ₀ hb (P x)).comp x P.hasFDerivAt
theorem fderiv_reducedObj (P : X →L[ℝ] X) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u) (x : X) :
    fderiv ℝ (reducedObj P q₀ ℓ₀ b) x = P.precomp ℝ (ℓ₀ + b (P x)) :=
  (hasFDerivAt_reducedObj P q₀ ℓ₀ hb x).fderiv

/-- The reduced derivative `P^* (ℓ₀ + b (P x))` annihilates `ker P` (`∈ W^∘`). -/
theorem fderiv_reducedObj_mem_annihilator (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (x : X) : P.precomp ℝ (ℓ₀ + b (P x)) ∈
      (LinearMap.ker P.toLinearMap).orthogonalBilin (topDualPairing ℝ X).flip := by
  rw [Submodule.mem_orthogonalBilin]; intro w hw
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
  simp [LinearMap.flip_apply, topDualPairing_apply, hw]

/-- Invariance of `reducedObj` along `W = ker P`. -/
theorem reducedObj_add_ker (P : X →L[ℝ] X) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) {v w : X} (hw : w ∈ LinearMap.ker P.toLinearMap) :
    reducedObj P q₀ ℓ₀ b (v + w) = reducedObj P q₀ ℓ₀ b v := by
  have hPw : P w = 0 := hw; simp only [reducedObj_def, map_add, hPw, add_zero]

/-- On `V = range P` for idempotent `P`, `reducedObj` agrees with `q`. -/
theorem reducedObj_eq_of_mem_range {P : X →L[ℝ] X} (hP : P.comp P = P) (q₀ : ℝ)
    (ℓ₀ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ) {x : X}
    (hx : x ∈ LinearMap.range P.toLinearMap) :
    reducedObj P q₀ ℓ₀ b x = bilinQuadratic q₀ ℓ₀ b x := by
  rcases hx with ⟨u, rfl⟩
  change bilinQuadratic q₀ ℓ₀ b (P (P u)) = bilinQuadratic q₀ ℓ₀ b (P u)
  rw [← ContinuousLinearMap.comp_apply, hP]

/-- Canonical continuous linear lift `(X ⧸ ker P) →L[ℝ] X` induced by `P`. -/
noncomputable def projQuotLift (P : X →L[ℝ] X) : (X ⧸ LinearMap.ker P.toLinearMap) →L[ℝ] X :=
  (LinearMap.ker P.toLinearMap).liftQL P le_rfl
theorem projQuotLift_def (P : X →L[ℝ] X) :
    projQuotLift P = (LinearMap.ker P.toLinearMap).liftQL P le_rfl := rfl
theorem projQuotLift_mkQ (P : X →L[ℝ] X) (x : X) :
    projQuotLift P ((LinearMap.ker P.toLinearMap).mkQ x) = P x := rfl
@[simp, grind =] theorem projQuotLift_mk (P : X →L[ℝ] X) (x : X) :
    projQuotLift P (Submodule.Quotient.mk x) = P x := rfl
theorem projQuotLift_mem_range (P : X →L[ℝ] X) (ξ : X ⧸ LinearMap.ker P.toLinearMap) :
    projQuotLift P ξ ∈ LinearMap.range P.toLinearMap := by
  obtain ⟨x, rfl⟩ := (LinearMap.ker P.toLinearMap).mkQ_surjective ξ; exact ⟨x, rfl⟩

/-- When `P.comp P = P`, `projQuotLift P` is a right inverse to `W.mkQ`. -/
theorem mkQ_projQuotLift {P : X →L[ℝ] X} (hP : P.comp P = P) (ξ : X ⧸ LinearMap.ker P.toLinearMap) :
    (LinearMap.ker P.toLinearMap).mkQ (projQuotLift P ξ) = ξ := by
  obtain ⟨x, rfl⟩ := (LinearMap.ker P.toLinearMap).mkQ_surjective ξ
  have h0 := (Submodule.Quotient.mk_eq_zero (LinearMap.ker P.toLinearMap)).mpr
    (show P x - x ∈ LinearMap.ker P.toLinearMap by rw [LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_sub, ← ContinuousLinearMap.comp_apply, hP, sub_self])
  rw [← Submodule.mkQ_apply, map_sub, sub_eq_zero] at h0; exact h0

/-- On `range P`, `projQuotLift P` recovers `x` from `ξ = W.mkQ x`. -/
theorem projQuotLift_eq_of_mem_range {P : X →L[ℝ] X} (hP : P.comp P = P) {x : X}
    {ξ : X ⧸ LinearMap.ker P.toLinearMap} (hx : x ∈ LinearMap.range P.toLinearMap)
    (hxξ : (LinearMap.ker P.toLinearMap).mkQ x = ξ) : projQuotLift P ξ = x := by
  rcases hx with ⟨u, rfl⟩; rw [← hxξ, projQuotLift_mkQ]; exact DFunLike.congr_fun hP u

/-- The quotient linear functional induced by `ℓ₀` and `P` on `X ⧸ ker P`. -/
noncomputable def quotLinear (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X) :
    StrongDual ℝ (X ⧸ LinearMap.ker P.toLinearMap) := ℓ₀.comp (projQuotLift P)
theorem quotLinear_def (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X) :
    quotLinear P ℓ₀ = ℓ₀.comp (projQuotLift P) := rfl
@[simp, grind =] theorem quotLinear_apply (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X)
    (ξ : X ⧸ LinearMap.ker P.toLinearMap) : quotLinear P ℓ₀ ξ = ℓ₀ (projQuotLift P ξ) := rfl
theorem quotLinear_mkQ (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X) (x : X) :
    quotLinear P ℓ₀ ((LinearMap.ker P.toLinearMap).mkQ x) = ℓ₀ (P x) := rfl

/-- The quotient energy bilinear form `(q₁, q₂) ↦ b (projQuotLift P q₁) (projQuotLift P q₂)`. -/
noncomputable def quotEnergyForm (P : X →L[ℝ] X) (b : X →L[ℝ] X →L[ℝ] ℝ) :
    (X ⧸ LinearMap.ker P.toLinearMap) →L[ℝ] (X ⧸ LinearMap.ker P.toLinearMap) →L[ℝ] ℝ :=
  b.bilinearComp (projQuotLift P) (projQuotLift P)
theorem quotEnergyForm_def (P : X →L[ℝ] X) (b : X →L[ℝ] X →L[ℝ] ℝ) :
    quotEnergyForm P b = b.bilinearComp (projQuotLift P) (projQuotLift P) := rfl
@[simp, grind =] theorem quotEnergyForm_apply (P : X →L[ℝ] X) (b : X →L[ℝ] X →L[ℝ] ℝ)
    (q₁ q₂ : X ⧸ LinearMap.ker P.toLinearMap) :
    quotEnergyForm P b q₁ q₂ = b (projQuotLift P q₁) (projQuotLift P q₂) := rfl
theorem quotEnergyForm_mkQ (P : X →L[ℝ] X) (b : X →L[ℝ] X →L[ℝ] ℝ) (x y : X) :
    quotEnergyForm P b ((LinearMap.ker P.toLinearMap).mkQ x)
      ((LinearMap.ker P.toLinearMap).mkQ y) = b (P x) (P y) := rfl
theorem quotEnergyForm_symm (P : X →L[ℝ] X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u) (q₁ q₂ : X ⧸ LinearMap.ker P.toLinearMap) :
    quotEnergyForm P b q₁ q₂ = quotEnergyForm P b q₂ q₁ := hb _ _

/-- Coercivity of `quotEnergyForm P b` on `X ⧸ ker P` under `P.comp P = P`. -/
theorem isCoercive_quotEnergyForm {P : X →L[ℝ] X} (hP : P.comp P = P) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL)) :
    IsCoercive (quotEnergyForm P b) := by
  refine ⟨hbV.choose, hbV.choose_spec.1, fun q ↦ ?_⟩
  have hnorm_le : ‖q‖ ≤ ‖projQuotLift P q‖ := by
    nth_rw 1 [← mkQ_projQuotLift hP q]
    exact Submodule.Quotient.norm_mk_le (LinearMap.ker P.toLinearMap) (projQuotLift P q)
  have hle := hbV.choose_spec.2 ⟨projQuotLift P q, projQuotLift_mem_range P q⟩
  change hbV.choose * ‖projQuotLift P q‖ * ‖projQuotLift P q‖ ≤
    b (projQuotLift P q) (projQuotLift P q) at hle
  have hC : 0 < hbV.choose := hbV.choose_spec.1
  exact (by gcongr : hbV.choose * ‖q‖ * ‖q‖ ≤
    hbV.choose * ‖projQuotLift P q‖ * ‖projQuotLift P q‖).trans hle

/-- The quotient quadratic objective `f([ξ]) := f̂(ξ)` on `X ⧸ ker P`. -/
noncomputable def quotObj (P : X →L[ℝ] X) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (ξ : X ⧸ LinearMap.ker P.toLinearMap) : ℝ :=
  bilinQuadratic q₀ ℓ₀ b (projQuotLift P ξ)
theorem quotObj_def (P : X →L[ℝ] X) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ)
    (ξ : X ⧸ LinearMap.ker P.toLinearMap) :
    quotObj P q₀ ℓ₀ b ξ = bilinQuadratic q₀ ℓ₀ b (projQuotLift P ξ) := rfl
@[simp, grind =] theorem quotObj_apply (P : X →L[ℝ] X) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (ξ : X ⧸ LinearMap.ker P.toLinearMap) :
    quotObj P q₀ ℓ₀ b ξ = q₀ + quotLinear P ℓ₀ ξ + (1 / 2 : ℝ) * quotEnergyForm P b ξ ξ := rfl
theorem quotObj_mkQ (P : X →L[ℝ] X) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ)
    (x : X) : quotObj P q₀ ℓ₀ b ((LinearMap.ker P.toLinearMap).mkQ x) =
      reducedObj P q₀ ℓ₀ b x := rfl

/-- Exact Fréchet derivative of `quotObj`. -/
theorem hasFDerivAt_quotObj (P : X →L[ℝ] X) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
    (ξ : X ⧸ LinearMap.ker P.toLinearMap) :
    HasFDerivAt (quotObj P q₀ ℓ₀ b) (quotLinear P ℓ₀ + quotEnergyForm P b ξ) ξ := by
  have hW := ContinuousLinearMap.isClosed_ker P
  have hcomp := (hasFDerivAt_bilinQuadratic q₀ ℓ₀ hb (projQuotLift P ξ)).comp ξ
    ((projQuotLift P).hasFDerivAt (x := ξ))
  rwa [show quotLinear P ℓ₀ + quotEnergyForm P b ξ =
    (ℓ₀ + b (projQuotLift P ξ)).comp (projQuotLift P) by ext q; rfl]

theorem fderiv_quotObj (P : X →L[ℝ] X) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
    (ξ : X ⧸ LinearMap.ker P.toLinearMap) :
    fderiv ℝ (quotObj P q₀ ℓ₀ b) ξ = quotLinear P ℓ₀ + quotEnergyForm P b ξ :=
  (hasFDerivAt_quotObj P q₀ ℓ₀ hb ξ).fderiv

/-- Equivalence between unconstrained minimization of `quotObj` and minimization on `range P`. -/
theorem isMinOn_quotObj_iff_isMinOn_range {P : X →L[ℝ] X} (hP : P.comp P = P) (q₀ : ℝ)
    (ℓ₀ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ) (ξStar : X ⧸ LinearMap.ker P.toLinearMap) :
    IsMinOn (quotObj P q₀ ℓ₀ b) Set.univ ξStar ↔
      IsMinOn (bilinQuadratic q₀ ℓ₀ b) (LinearMap.range P.toLinearMap : Set X)
        (projQuotLift P ξStar) := by
  refine ⟨fun hmin z hz ↦ ?_, fun hmin q hq ↦ hmin (projQuotLift_mem_range P q)⟩
  have hle : quotObj P q₀ ℓ₀ b ξStar ≤
      quotObj P q₀ ℓ₀ b ((LinearMap.ker P.toLinearMap).mkQ z) := hmin (Set.mem_univ _)
  rwa [quotObj_mkQ, reducedObj_eq_of_mem_range hP q₀ ℓ₀ b hz] at hle

/-- First-order optimality characterization for `quotObj` on `X ⧸ ker P`. -/
theorem isMinOn_quotObj_iff {P : X →L[ℝ] X} (hP : P.comp P = P) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
    (hpsd : ∀ v ∈ LinearMap.range P.toLinearMap, 0 ≤ b v v)
    (ξStar : X ⧸ LinearMap.ker P.toLinearMap) :
    IsMinOn (quotObj P q₀ ℓ₀ b) Set.univ ξStar ↔
      quotLinear P ℓ₀ + quotEnergyForm P b ξStar = 0 := by
  rw [isMinOn_quotObj_iff_isMinOn_range hP q₀ ℓ₀ b ξStar, show (LinearMap.range P.toLinearMap :
      Set X) = {z : X | z - 0 ∈ LinearMap.range P.toLinearMap} by ext z; simp,
    isMinOn_bilinQuadratic_affine_iff q₀ ℓ₀ hb hpsd (by simpa using projQuotLift_mem_range P ξStar)]
  refine ⟨fun hstat ↦ ContinuousLinearMap.ext fun q ↦ by
      simpa [add_apply] using hstat (projQuotLift P q) (projQuotLift_mem_range P q),
    fun h0 v ⟨u, hu⟩ ↦ by rw [← hu]; simpa [add_apply, quotLinear_apply, quotEnergyForm_apply,
      projQuotLift_mkQ] using DFunLike.congr_fun h0 ((LinearMap.ker P.toLinearMap).mkQ u)⟩

end ReducedAndQuotientObj

section QuotientDirectionalDerivative

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Quotient directional derivative identity `\eqref{eq:directional-derivative-XW}`. -/
theorem directional_deriv_quotObj_eq_add_pdpMultiplier {P : X →L[ℝ] X} (hP : P.comp P = P)
    (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
    {x ν : X} {ξ v : X ⧸ LinearMap.ker P.toLinearMap}
    (hx : x ∈ LinearMap.range P.toLinearMap) (hxξ : (LinearMap.ker P.toLinearMap).mkQ x = ξ)
    (hνv : (LinearMap.ker P.toLinearMap).mkQ ν = v) :
    fderiv ℝ (quotObj P q₀ ℓ₀ b) ξ v = P.precomp ℝ (ℓ₀ + b x) ν ∧
      P.precomp ℝ (ℓ₀ + b x) ν =
        (ℓ₀ + b x) ν - ((ContinuousLinearMap.id ℝ X - P).precomp ℝ (ℓ₀ + b x)) ν ∧
      (ℓ₀ + b x) ν - ((ContinuousLinearMap.id ℝ X - P).precomp ℝ (ℓ₀ + b x)) ν =
        (ℓ₀ + b x + pdpMultiplier P ℓ₀ b x) ν := by
  have hx_lift := projQuotLift_eq_of_mem_range hP hx hxξ
  have hv_lift : projQuotLift P v = P ν := by rw [← hνv, projQuotLift_mkQ]
  refine ⟨by rw [fderiv_quotObj P q₀ ℓ₀ hb ξ, add_apply, quotLinear_apply, quotEnergyForm_apply,
      hx_lift, hv_lift, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      add_apply], ?_, ?_⟩ <;>
    simp only [add_apply, pdpMultiplier_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub] <;> ring

end QuotientDirectionalDerivative

/-! ### Section 2: Quotient Inner Product and Well-Definedness -/

section QuotientInnerProduct

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Uniqueness of the minimizer of `w ↦ bt w w` on `quotientSlice W Vt v`. -/
theorem eq_quotientRep_of_isMinOn_quotientSlice (W Vt : Submodule ℝ X)
    {bt : X →L[ℝ] X →L[ℝ] ℝ} (hbt_symm : ∀ u v : X, bt u v = bt v u)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) {v w : X}
    (hw : w ∈ quotientSlice W Vt v) (hmin : IsMinOn (fun u : X ↦ bt u u) (quotientSlice W Vt v) w) :
    w = quotientRep W Vt bt hW hVt hspan hbt (W.mkQ v) := by
  set r := quotientRep W Vt bt hW hVt hspan hbt (W.mkQ v)
  have hr_slice : r ∈ quotientSlice W Vt v :=
    ⟨quotientRep_mem W Vt bt hW hVt hspan hbt (W.mkQ v),
      mkQ_quotientRep W Vt bt hW hVt hspan hbt (W.mkQ v)⟩
  have hdiff_mem : w - r ∈ W ⊓ Vt :=
    ⟨(Submodule.Quotient.mk_eq_zero W).mp
      (by rw [← W.mkQ_apply, map_sub, hw.2, hr_slice.2, sub_self]), Vt.sub_mem hw.1 hr_slice.1⟩
  have horth : bt r (w - r) = 0 := quotientRep_orth W Vt bt hW hVt hspan hbt (W.mkQ v) hdiff_mem
  have hexp : bt w w = bt r r + bt (w - r) (w - r) := by
    calc bt w w = bt (r + (w - r)) (r + (w - r)) := by rw [add_sub_cancel]
      _ = bt r r + 2 * bt r (w - r) + bt (w - r) (w - r) := by
          simp only [map_add, add_apply, hbt_symm (w - r) r]; ring
      _ = bt r r + bt (w - r) (w - r) := by rw [horth]; ring
  have hle : bt w w ≤ bt r r := hmin hr_slice; have hC := hbt.choose_spec.1
  have hsq : ‖w - r‖ ^ 2 ≤ 0 := by
    have hnorm : hbt.choose * ‖w - r‖ * ‖w - r‖ ≤ 0 :=
      (hbt.choose_spec.2 ⟨w - r, hdiff_mem.2⟩).trans (by linarith : bt (w - r) (w - r) ≤ 0)
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- **Well-definedness of the quotient inner product**.
Under `P.comp P = P`, closed `Vt`, `range P ≤ ker P ⊔ Vt`, and symmetric `Vt`-coercive `bt`,
every coset slice `quotientSlice (ker P) Vt v` is nonempty and has a unique `bt`-energy minimizer
`quotientRep`, and `quotientSurrogateForm` is a symmetric coercive bilinear form on `X ⧸ ker P`
satisfying the infimum characterization. -/
theorem quotientSurrogateForm_wellDefined {P : X →L[ℝ] X} (hP : P.comp P = P)
    {Vt : Submodule ℝ X} (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    {bt : X →L[ℝ] X →L[ℝ] ℝ} (hbt_symm : ∀ u v : X, bt u v = bt v u)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) :
    let W := LinearMap.ker P.toLinearMap
    let hW : IsClosed (W : Set X) := ContinuousLinearMap.isClosed_ker P
    let hspan : W ⊔ Vt = ⊤ := sup_eq_top_of_range_proj_le hP hsub
    let Bt := quotientSurrogateForm W Vt bt hW hVt hspan hbt
    let R := quotientRep W Vt bt hW hVt hspan hbt
    (∀ v : X, (quotientSlice W Vt v).Nonempty) ∧ (∀ v : X, ∃! ν : X,
        ν ∈ quotientSlice W Vt v ∧ IsMinOn (fun w : X ↦ bt w w) (quotientSlice W Vt v) ν) ∧
      (∀ v : X, R (W.mkQ v) ∈ quotientSlice W Vt v ∧
        IsMinOn (fun w : X ↦ bt w w) (quotientSlice W Vt v) (R (W.mkQ v))) ∧
      (∀ q₁ q₂ : X ⧸ W, Bt q₁ q₂ = Bt q₂ q₁) ∧ IsCoercive Bt ∧ (∀ v : X,
        Bt (W.mkQ v) (W.mkQ v) = sInf ((fun w : X ↦ bt w w) '' quotientSlice W Vt v)) := by
  dsimp only; set W := LinearMap.ker P.toLinearMap
  have hW := ContinuousLinearMap.isClosed_ker P; have hspan := sup_eq_top_of_range_proj_le hP hsub
  refine ⟨fun v ↦ quotientSlice_nonempty hspan v, fun v ↦ ⟨quotientRep W Vt bt hW hVt hspan hbt
      (W.mkQ v), ⟨⟨quotientRep_mem W Vt bt hW hVt hspan hbt (W.mkQ v),
        mkQ_quotientRep W Vt bt hW hVt hspan hbt (W.mkQ v)⟩,
      isMinOn_quotientRep W Vt hbt_symm hW hVt hspan hbt v⟩, fun w ⟨hw, hmin⟩ ↦
      eq_quotientRep_of_isMinOn_quotientSlice W Vt hbt_symm hW hVt hspan hbt hw hmin⟩,
    fun v ↦ ⟨⟨quotientRep_mem W Vt bt hW hVt hspan hbt (W.mkQ v),
        mkQ_quotientRep W Vt bt hW hVt hspan hbt (W.mkQ v)⟩,
      isMinOn_quotientRep W Vt hbt_symm hW hVt hspan hbt v⟩,
    quotientSurrogateForm_symm W Vt hbt_symm hW hVt hspan hbt,
    isCoercive_quotientSurrogateForm W Vt bt hW hVt hspan hbt,
    quotientSurrogateForm_self_eq_sInf W Vt hbt_symm hW hVt hspan hbt⟩

end QuotientInnerProduct

/-! ### Section 3: Algorithm 3 and Equivalence with General PDP -/

section QuotientAlgorithm

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma completeQuotKer (P : X →L[ℝ] X) : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) :=
  have : CompleteSpace (LinearMap.ker P.toLinearMap) :=
    (ContinuousLinearMap.isClosed_ker P).completeSpace_coe
  (LinearMap.ker P.toLinearMap).quotientEquivOrthogonal.toIsometryEquiv.completeSpace_iff.mpr
    inferInstance

private noncomputable def quotBt (P : X →L[ℝ] X) (Vt : Submodule ℝ X) (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hP : P.comp P = P) (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) :
    (X ⧸ LinearMap.ker P.toLinearMap) →L[ℝ] (X ⧸ LinearMap.ker P.toLinearMap) →L[ℝ] ℝ :=
  quotientSurrogateForm (LinearMap.ker P.toLinearMap) Vt bt (ContinuousLinearMap.isClosed_ker P) hVt
    (sup_eq_top_of_range_proj_le hP hsub) hbt

private lemma isCoercive_quotBt (P : X →L[ℝ] X) (Vt : Submodule ℝ X) (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hP : P.comp P = P) (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) :
    IsCoercive (quotBt P Vt bt hP hVt hsub hbt) :=
  isCoercive_quotientSurrogateForm (LinearMap.ker P.toLinearMap) Vt bt
    (ContinuousLinearMap.isClosed_ker P) hVt (sup_eq_top_of_range_proj_le hP hsub) hbt

/-- The unique minimizer `ξ_* ∈ X ⧸ ker P` of the quotient quadratic problem. -/
noncomputable def quotOpt (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ)
    (hP : P.comp P = P) (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL)) :
    X ⧸ LinearMap.ker P.toLinearMap :=
  have hW := ContinuousLinearMap.isClosed_ker P
  have : CompleteSpace (LinearMap.ker P.toLinearMap) := hW.completeSpace_coe
  have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) := (LinearMap.ker
    P.toLinearMap).quotientEquivOrthogonal.toIsometryEquiv.completeSpace_iff.mpr inferInstance
  (isCoercive_quotEnergyForm hP hbV).solutionOfFunctional (-quotLinear P ℓ₀)

theorem quotOpt_def (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ)
    (hP : P.comp P = P) (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL)) :
    quotOpt P ℓ₀ b hP hbV = (have hW := ContinuousLinearMap.isClosed_ker P
      have : CompleteSpace (LinearMap.ker P.toLinearMap) := hW.completeSpace_coe
      have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) := (LinearMap.ker
        P.toLinearMap).quotientEquivOrthogonal.toIsometryEquiv.completeSpace_iff.mpr inferInstance
      (isCoercive_quotEnergyForm hP hbV).solutionOfFunctional (-quotLinear P ℓ₀)) := rfl

theorem apply_quotEnergyForm_quotOpt (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (hP : P.comp P = P) (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (q : X ⧸ LinearMap.ker P.toLinearMap) :
    quotEnergyForm P b (quotOpt P ℓ₀ b hP hbV) q = -quotLinear P ℓ₀ q := by
  have hW := ContinuousLinearMap.isClosed_ker P
  have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) := completeQuotKer P
  rw [quotOpt_def]; exact (isCoercive_quotEnergyForm hP hbV).apply_solutionOfFunctional_eq _ q

/-- When `x₀ ∈ range P`, the quotient class of `pdpOpt` equals `quotOpt`. -/
theorem mkQ_pdpOpt_eq_quotOpt {P : X →L[ℝ] X} (hP : P.comp P = P) (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    {x₀ : X} (hx₀ : x₀ ∈ LinearMap.range P.toLinearMap) :
    (LinearMap.ker P.toLinearMap).mkQ
        (pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀) =
      quotOpt P ℓ₀ b hP hbV := by
  have hW := ContinuousLinearMap.isClosed_ker P
  have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) := completeQuotKer P
  let V := LinearMap.range P.toLinearMap
  have hPxStar : P (pdpOpt V ℓ₀ b (isClosed_range_of_proj hP) hbV x₀) =
      pdpOpt V ℓ₀ b (isClosed_range_of_proj hP) hbV x₀ := by
    obtain ⟨u, hu⟩ := show pdpOpt V ℓ₀ b (isClosed_range_of_proj hP) hbV x₀ ∈ V by
      simpa [sub_add_cancel] using V.add_mem (pdpOpt_sub_mem V ℓ₀ b _ hbV x₀) hx₀
    rw [← hu]; exact DFunLike.congr_fun hP u
  rw [quotOpt_def]; refine (isCoercive_quotEnergyForm hP hbV).eq_solutionOfFunctional fun q ↦ ?_
  obtain ⟨z, rfl⟩ := (LinearMap.ker P.toLinearMap).mkQ_surjective q
  have hgrad := apply_grad_pdpOpt_eq_zero V ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
    (⟨z, rfl⟩ : P z ∈ V)
  rw [add_apply] at hgrad; rw [quotEnergyForm_mkQ, hPxStar, neg_apply, quotLinear_mkQ]; linarith

/-- Translation invariance of `pdpOpt`. -/
theorem pdpOpt_sub_eq_pdpOpt_zero (V : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (hV : IsClosed (V : Set X))
    (hbV : IsCoercive (b.bilinearComp V.subtypeL V.subtypeL)) (x₀ : X) :
    pdpOpt V ℓ₀ b hV hbV x₀ - x₀ = pdpOpt V (ℓ₀ + b x₀) b hV hbV 0 := by
  rw [pdpOpt_def, pdpOpt_def, add_sub_cancel_left, zero_add]; congr 2; ext ⟨v, hv⟩
  simp only [neg_apply, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, add_apply, map_zero, add_zero]

/-- Translation invariance of `pdpSeq`. -/
theorem pdpSeq_sub_eq_pdpSeq_zero (P : X →L[ℝ] X) (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X)
    (b bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (k : ℕ) :
    pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k - x₀ = pdpSeq P Vt (ℓ₀ + b x₀) b bt hVt hbt 0 k := by
  have hstep : ∀ y : X, pdpStep P Vt ℓ₀ b bt hVt hbt (x₀ + y) =
      x₀ + pdpStep P Vt (ℓ₀ + b x₀) b bt hVt hbt y := fun y ↦ by
    rw [pdpStep_def, pdpStep_def, pdpLineStep_def, pdpLineStep_def, pdpPrimalDir_def,
      pdpPrimalDir_def, pdpSurrogateDir_def, pdpSurrogateDir_def,
      show ℓ₀ + b (x₀ + y) = (ℓ₀ + b x₀) + b y from by ext v; simp [add_assoc]]; abel
  have hseq : ∀ j : ℕ, pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ j =
      x₀ + pdpSeq P Vt (ℓ₀ + b x₀) b bt hVt hbt 0 j := fun j ↦ by
    induction j with | zero => simp | succ j ih => rw [pdpSeq_succ, pdpSeq_succ, ih, hstep]
  rw [hseq k, add_sub_cancel_left]

section AlgorithmDefs

variable (P : X →L[ℝ] X) (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
  (hP : P.comp P = P) (hVt : IsClosed (Vt : Set X))
  (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
  (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL))
include P Vt ℓ₀ b bt hP hVt hsub hbt

/-- Steepest descent search direction `[\delta\xi]` in `X ⧸ ker P` (`\eqref{eq:gradient-step}`). -/
noncomputable def quotSteepestDir (ξ : X ⧸ LinearMap.ker P.toLinearMap) :
    X ⧸ LinearMap.ker P.toLinearMap :=
  have hW := ContinuousLinearMap.isClosed_ker P
  have : CompleteSpace (LinearMap.ker P.toLinearMap) := hW.completeSpace_coe
  have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) :=
    (LinearMap.ker P.toLinearMap).quotientEquivOrthogonal.toIsometryEquiv.completeSpace_iff.mpr
      inferInstance
  (isCoercive_quotientSurrogateForm (LinearMap.ker P.toLinearMap) Vt bt hW hVt
      (sup_eq_top_of_range_proj_le hP hsub) hbt).solutionOfFunctional
    (-(quotLinear P ℓ₀ + quotEnergyForm P b ξ))

theorem quotSteepestDir_def (ξ : X ⧸ LinearMap.ker P.toLinearMap) :
    quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ =
      (have hW := ContinuousLinearMap.isClosed_ker P
      have : CompleteSpace (LinearMap.ker P.toLinearMap) := hW.completeSpace_coe
      have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) :=
        (LinearMap.ker P.toLinearMap).quotientEquivOrthogonal.toIsometryEquiv.completeSpace_iff.mpr
          inferInstance
      (isCoercive_quotientSurrogateForm (LinearMap.ker P.toLinearMap) Vt bt hW hVt
          (sup_eq_top_of_range_proj_le hP hsub) hbt).solutionOfFunctional
        (-(quotLinear P ℓ₀ + quotEnergyForm P b ξ))) := rfl

private lemma apply_quotBt_quotSteepestDir (ξ v : X ⧸ LinearMap.ker P.toLinearMap) :
    quotBt P Vt bt hP hVt hsub hbt (quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ) v =
      -((quotLinear P ℓ₀ + quotEnergyForm P b ξ) v) := by
  have hW := ContinuousLinearMap.isClosed_ker P
  have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) := completeQuotKer P
  rw [quotSteepestDir_def]
  exact (isCoercive_quotBt P Vt bt hP hVt hsub hbt).apply_solutionOfFunctional_eq _ v

/-- Exact variational optimality `\eqref{eq:gradient-step}`. -/
theorem quotSteepestDir_isMinOn (q₀ : ℝ) (hb : ∀ u v : X, b u v = b v u)
    (hbt_symm : ∀ u v : X, bt u v = bt v u) (ξ : X ⧸ LinearMap.ker P.toLinearMap) :
    let Bt := quotientSurrogateForm (LinearMap.ker P.toLinearMap) Vt bt
      (ContinuousLinearMap.isClosed_ker P) hVt (sup_eq_top_of_range_proj_le hP hsub) hbt
    IsMinOn (fun v : X ⧸ LinearMap.ker P.toLinearMap ↦
        (1 / 2 : ℝ) * Bt v v + fderiv ℝ (quotObj P q₀ ℓ₀ b) ξ v)
      Set.univ (quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ) := by
  dsimp only; have hW := ContinuousLinearMap.isClosed_ker P
  have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) := completeQuotKer P
  let Bt := quotientSurrogateForm (LinearMap.ker P.toLinearMap) Vt bt hW hVt
    (sup_eq_top_of_range_proj_le hP hsub) hbt
  rw [show (Set.univ : Set (X ⧸ LinearMap.ker P.toLinearMap)) =
      {v | v - 0 ∈ (⊤ : Submodule ℝ (X ⧸ LinearMap.ker P.toLinearMap))} by ext v; simp,
    show (fun v : X ⧸ LinearMap.ker P.toLinearMap ↦
        (1 / 2 : ℝ) * Bt v v + fderiv ℝ (quotObj P q₀ ℓ₀ b) ξ v) =
      bilinQuadratic 0 (fderiv ℝ (quotObj P q₀ ℓ₀ b) ξ) Bt by
      ext v; simp only [bilinQuadratic_def, zero_add]; ring]
  refine (isMinOn_bilinQuadratic_affine_iff 0 (fderiv ℝ (quotObj P q₀ ℓ₀ b) ξ)
    (quotientSurrogateForm_symm _ Vt hbt_symm hW hVt (sup_eq_top_of_range_proj_le hP hsub) hbt)
    (fun v _ ↦ (isCoercive_quotBt P Vt bt hP hVt hsub hbt).apply_self_nonneg v)
    Submodule.mem_top).mpr fun v _ ↦ ?_
  rw [fderiv_quotObj P q₀ ℓ₀ hb ξ,
    show Bt (quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ) v =
      -((quotLinear P ℓ₀ + quotEnergyForm P b ξ) v) from
      apply_quotBt_quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ v]
  ring

/-- Exact line-search step size `ω_k` on `X ⧸ ker P` (`\eqref{eq:stepsize-SDM-XW}`). -/
noncomputable def quotLineStep (ξ : X ⧸ LinearMap.ker P.toLinearMap) : ℝ := by
  classical
  exact
    let d := quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ
    if (quotLinear P ℓ₀ + quotEnergyForm P b ξ) d = 0 ∨ quotEnergyForm P b d d = 0 then 0
    else -((quotLinear P ℓ₀ + quotEnergyForm P b ξ) d) / quotEnergyForm P b d d

theorem quotLineStep_def (ξ : X ⧸ LinearMap.ker P.toLinearMap) :
    quotLineStep P Vt ℓ₀ b bt hP hVt hsub hbt ξ = by
      classical
      exact
        let d := quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ
        if (quotLinear P ℓ₀ + quotEnergyForm P b ξ) d = 0 ∨ quotEnergyForm P b d d = 0 then 0
        else -((quotLinear P ℓ₀ + quotEnergyForm P b ξ) d) / quotEnergyForm P b d d := rfl

theorem quotLineStep_eq_zero_of_quotSteepestDir_eq_zero {ξ : X ⧸ LinearMap.ker P.toLinearMap}
    (hd : quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ = 0) :
    quotLineStep P Vt ℓ₀ b bt hP hVt hsub hbt ξ = 0 := by
  rw [quotLineStep_def]; simp [hd]

/-- Exact quotient line-search formula `\eqref{eq:stepsize-SDM-XW}` whenever the quadratic
denominator `quotEnergyForm P b d d` is nonzero. -/
theorem quotLineStep_eq_div (q₀ : ℝ) (hb : ∀ u v : X, b u v = b v u)
    {ξ : X ⧸ LinearMap.ker P.toLinearMap}
    (hden : quotEnergyForm P b (quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ)
      (quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ) ≠ 0) :
    let d := quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ
    quotLineStep P Vt ℓ₀ b bt hP hVt hsub hbt ξ =
      -(fderiv ℝ (quotObj P q₀ ℓ₀ b) ξ d) / quotEnergyForm P b d d := by
  dsimp only; have hW := ContinuousLinearMap.isClosed_ker P
  set d := quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ
  have hd_ne : d ≠ 0 := fun h0 ↦ hden (by simp [h0])
  have hBt := isCoercive_quotBt P Vt bt hP hVt hsub hbt
  have hBt_pos : 0 < quotBt P Vt bt hP hVt hsub hbt d d := by
    have hC := hBt.choose_spec.1
    have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    exact lt_of_lt_of_le (by positivity) (hBt.choose_spec.2 d)
  have hnum_ne : (quotLinear P ℓ₀ + quotEnergyForm P b ξ) d ≠ 0 := by
    have heq := apply_quotBt_quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ d
    intro h0; rw [h0, neg_zero] at heq; exact hBt_pos.ne' heq
  rw [quotLineStep_def, fderiv_quotObj P q₀ ℓ₀ hb ξ]
  dsimp only
  split_ifs with hcond
  · exact absurd hcond (not_or.mpr ⟨hnum_ne, hden⟩)
  · rfl

/-- One step of Algorithm 3 on `X ⧸ ker P`. -/
noncomputable def quotSteepestStep (ξ : X ⧸ LinearMap.ker P.toLinearMap) :
    X ⧸ LinearMap.ker P.toLinearMap :=
  ξ + quotLineStep P Vt ℓ₀ b bt hP hVt hsub hbt ξ •
    quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ

theorem quotSteepestStep_def (ξ : X ⧸ LinearMap.ker P.toLinearMap) :
    quotSteepestStep P Vt ℓ₀ b bt hP hVt hsub hbt ξ =
      ξ + quotLineStep P Vt ℓ₀ b bt hP hVt hsub hbt ξ •
        quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ := rfl

theorem quotSteepestStep_eq_add_smul (ξ : X ⧸ LinearMap.ker P.toLinearMap) :
    quotSteepestStep P Vt ℓ₀ b bt hP hVt hsub hbt ξ =
      ξ + quotLineStep P Vt ℓ₀ b bt hP hVt hsub hbt ξ •
        quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ := rfl

/-- Iterated Algorithm 3 sequence (`0`-indexed) on `X ⧸ ker P`. -/
noncomputable def quotSteepestSeq (ξ₀ : X ⧸ LinearMap.ker P.toLinearMap) :
    ℕ → X ⧸ LinearMap.ker P.toLinearMap
  | 0 => ξ₀
  | k + 1 => quotSteepestStep P Vt ℓ₀ b bt hP hVt hsub hbt (quotSteepestSeq ξ₀ k)

@[simp, grind =] theorem quotSteepestSeq_zero (ξ₀ : X ⧸ LinearMap.ker P.toLinearMap) :
    quotSteepestSeq P Vt ℓ₀ b bt hP hVt hsub hbt ξ₀ 0 = ξ₀ := rfl

@[simp, grind =] theorem quotSteepestSeq_succ (ξ₀ : X ⧸ LinearMap.ker P.toLinearMap) (k : ℕ) :
    quotSteepestSeq P Vt ℓ₀ b bt hP hVt hsub hbt ξ₀ (k + 1) =
      quotSteepestStep P Vt ℓ₀ b bt hP hVt hsub hbt
        (quotSteepestSeq P Vt ℓ₀ b bt hP hVt hsub hbt ξ₀ k) := rfl

/-- Equivalence of search directions: `W.mkQ (pdpPrimalDir ... x) = quotSteepestDir ... ξ`. -/
theorem mkQ_pdpPrimalDir_eq_quotSteepestDir {x : X} {ξ : X ⧸ LinearMap.ker P.toLinearMap}
    (hx : x ∈ LinearMap.range P.toLinearMap) (hxξ : (LinearMap.ker P.toLinearMap).mkQ x = ξ) :
    (LinearMap.ker P.toLinearMap).mkQ (pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x) =
      quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ := by
  have hW := ContinuousLinearMap.isClosed_ker P
  have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) := completeQuotKer P
  let hBt := isCoercive_quotBt P Vt bt hP hVt hsub hbt
  have hx_lift := projQuotLift_eq_of_mem_range hP hx hxξ
  have hsol : (LinearMap.ker P.toLinearMap).mkQ (pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x) =
      hBt.solutionOfFunctional (-(quotLinear P ℓ₀ + quotEnergyForm P b ξ)) := by
    refine hBt.eq_solutionOfFunctional fun q ↦ ?_
    obtain ⟨z, rfl⟩ := (LinearMap.ker P.toLinearMap).mkQ_surjective q; dsimp only [quotBt]
    rw [apply_quotientSurrogateForm_mkQ_pdpSurrogateDir hP hVt hsub ℓ₀ b bt hbt x z]
    simp only [neg_apply, add_apply, quotLinear_mkQ, quotEnergyForm_apply, hx_lift,
      projQuotLift_mkQ]
  rw [mkQ_pdpPrimalDir hP Vt ℓ₀ b bt hVt hbt x, hsol, quotSteepestDir_def]; rfl

/-- Equivalence of exact line-search step sizes: `pdpLineStep ... x = quotLineStep ... ξ`. -/
theorem pdpLineStep_eq_quotLineStep {x : X} {ξ : X ⧸ LinearMap.ker P.toLinearMap}
    (hx : x ∈ LinearMap.range P.toLinearMap) (hxξ : (LinearMap.ker P.toLinearMap).mkQ x = ξ) :
    pdpLineStep P Vt ℓ₀ b bt hVt hbt x = quotLineStep P Vt ℓ₀ b bt hP hVt hsub hbt ξ := by
  let dx := pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x
  let d := quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ
  have hdx_mk : (LinearMap.ker P.toLinearMap).mkQ dx = d :=
    mkQ_pdpPrimalDir_eq_quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt hx hxξ
  have hx_lift : projQuotLift P ξ = x := projQuotLift_eq_of_mem_range hP hx hxξ
  have hdx_lift : projQuotLift P d = dx :=
    projQuotLift_eq_of_mem_range hP (pdpPrimalDir_mem_range P Vt ℓ₀ b bt hVt hbt x) hdx_mk
  have hnum_eq : (quotLinear P ℓ₀ + quotEnergyForm P b ξ) d = (ℓ₀ + b x) dx := by
    rw [add_apply, quotLinear_apply, quotEnergyForm_apply, hx_lift, hdx_lift, add_apply]
  have hden_eq : quotEnergyForm P b d d = b dx dx := by
    rw [quotEnergyForm_apply, hdx_lift]
  rw [pdpLineStep_def, quotLineStep_def]
  dsimp only
  simp only [show pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x = dx from rfl,
    show quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ = d from rfl, hnum_eq, hden_eq]

/-- **Equivalence Proposition (Algorithm 2 vs. Algorithm 3)**. Starting from `x₀ ∈ range P` with
`W.mkQ x₀ = ξ₀`, Algorithm 2 (`pdpSeq`) and Algorithm 3 (`quotSteepestSeq`) satisfy
`W.mkQ (x_k) = ξ_k` and `projQuotLift P ξ_k = x_k` for every `k : ℕ`. -/
theorem pdpSeq_equiv_quotSteepestSeq {x₀ : X} {ξ₀ : X ⧸ LinearMap.ker P.toLinearMap}
    (hx₀ : x₀ ∈ LinearMap.range P.toLinearMap)
    (hmk₀ : (LinearMap.ker P.toLinearMap).mkQ x₀ = ξ₀) (k : ℕ) :
    (LinearMap.ker P.toLinearMap).mkQ (pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k) =
        quotSteepestSeq P Vt ℓ₀ b bt hP hVt hsub hbt ξ₀ k ∧
      projQuotLift P (quotSteepestSeq P Vt ℓ₀ b bt hP hVt hsub hbt ξ₀ k) =
        pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k := by
  have hmk : ∀ j : ℕ, (LinearMap.ker P.toLinearMap).mkQ (pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ j) =
      quotSteepestSeq P Vt ℓ₀ b bt hP hVt hsub hbt ξ₀ j := fun j ↦ by
    induction j with
    | zero => simpa using hmk₀
    | succ j ih =>
        have hxj : pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ j ∈ LinearMap.range P.toLinearMap := by
          simpa [sub_add_cancel] using (LinearMap.range P.toLinearMap).add_mem
            (pdpSeq_sub_mem_range P Vt ℓ₀ b bt hVt hbt x₀ j) hx₀
        rw [pdpSeq_succ, quotSteepestSeq_succ, pdpStep_def, map_add, map_smul, ih,
          mkQ_pdpPrimalDir_eq_quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt hxj ih,
          pdpLineStep_eq_quotLineStep P Vt ℓ₀ b bt hP hVt hsub hbt hxj ih,
          ← quotSteepestStep_eq_add_smul]
  have hxk : pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k ∈ LinearMap.range P.toLinearMap := by
    simpa [sub_add_cancel] using (LinearMap.range P.toLinearMap).add_mem
      (pdpSeq_sub_mem_range P Vt ℓ₀ b bt hVt hbt x₀ k) hx₀
  exact ⟨hmk k, projQuotLift_eq_of_mem_range hP hxk (hmk k)⟩

end AlgorithmDefs

end QuotientAlgorithm

/-! ### Section 4: Linear Convergence Theorem (`thm:speed`) -/

section LinearConvergenceSpeed

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Quotient energy norm `‖[v]‖_b := b(P v, P v)^{1/2}` on `X ⧸ ker P`. -/
noncomputable def quotEnergyNorm (P : X →L[ℝ] X) (b : X →L[ℝ] X →L[ℝ] ℝ)
    (q : X ⧸ LinearMap.ker P.toLinearMap) : ℝ := Real.sqrt (quotEnergyForm P b q q)

theorem quotEnergyNorm_def (P : X →L[ℝ] X) (b : X →L[ℝ] X →L[ℝ] ℝ)
    (q : X ⧸ LinearMap.ker P.toLinearMap) :
    quotEnergyNorm P b q = Real.sqrt (quotEnergyForm P b q q) := rfl
theorem quotEnergyNorm_nonneg (P : X →L[ℝ] X) (b : X →L[ℝ] X →L[ℝ] ℝ)
    (q : X ⧸ LinearMap.ker P.toLinearMap) : 0 ≤ quotEnergyNorm P b q := Real.sqrt_nonneg _
theorem quotEnergyNorm_mkQ (P : X →L[ℝ] X) (b : X →L[ℝ] X →L[ℝ] ℝ) (v : X) :
    quotEnergyNorm P b ((LinearMap.ker P.toLinearMap).mkQ v) = Real.sqrt (b (P v) (P v)) := rfl
theorem quotEnergyNorm_mkQ_of_mem_range {P : X →L[ℝ] X} (hP : P.comp P = P)
    (b : X →L[ℝ] X →L[ℝ] ℝ) {v : X} (hv : v ∈ LinearMap.range P.toLinearMap) :
    quotEnergyNorm P b ((LinearMap.ker P.toLinearMap).mkQ v) = Real.sqrt (b v v) := by
  rcases hv with ⟨u, rfl⟩
  have hPu : P (P u) = P u := DFunLike.congr_fun hP u
  rw [quotEnergyNorm_mkQ, ContinuousLinearMap.coe_coe, hPu]

variable [CompleteSpace X]

private lemma kantorovich_rate_eq_kappa {γ Γ : ℝ} (hγ : 0 < γ) :
    (Γ / γ - 1) / (Γ / γ + 1) = (Γ - γ) / (Γ + γ) := by field_simp [hγ.ne']

/-- Under `0 < γ` and the lower norm-equivalence bound of `\eqref{eq:condition}`, `b` is
automatically coercive on `V = range P`. -/
theorem isCoercive_range_of_quotientSlice_lower {P : X →L[ℝ] X} (hP : P.comp P = P)
    {Vt : Submodule ℝ X} (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    {b bt : X →L[ℝ] X →L[ℝ] ℝ} (hbt_symm : ∀ u v : X, bt u v = bt v u)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) {γ : ℝ} (hγ : 0 < γ)
    (hlow : ∀ v ∈ LinearMap.range P.toLinearMap,
      γ * sInf ((fun w : X ↦ bt w w) '' quotientSlice (LinearMap.ker P.toLinearMap) Vt v) ≤ b v v) :
    IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL) := by
  have hW := ContinuousLinearMap.isClosed_ker P
  have hspan := sup_eq_top_of_range_proj_le hP hsub
  have hBt := isCoercive_quotBt P Vt bt hP hVt hsub hbt
  set c := hBt.choose
  have hc : 0 < c := hBt.choose_spec.1
  set M := ‖projQuotLift P‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨γ * c / M ^ 2, by positivity, fun u ↦ ?_⟩
  let v : X := u
  let q := (LinearMap.ker P.toLinearMap).mkQ v
  have hv_lift : projQuotLift P q = v := projQuotLift_eq_of_mem_range hP u.2 rfl
  have hv_le : ‖v‖ ≤ M * ‖q‖ := by
    calc ‖v‖ = ‖projQuotLift P q‖ := by rw [hv_lift]
      _ ≤ ‖projQuotLift P‖ * ‖q‖ := (projQuotLift P).le_opNorm q
      _ ≤ M * ‖q‖ := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg q)
  have hsq_le : ‖v‖ * ‖v‖ ≤ M ^ 2 * (‖q‖ * ‖q‖) := by
    have hmul := mul_le_mul hv_le hv_le (norm_nonneg v) (by positivity)
    nlinarith
  have hdiv_le : (γ * c / M ^ 2) * ‖u‖ * ‖u‖ ≤ γ * (c * ‖q‖ * ‖q‖) := by
    change (γ * c / M ^ 2) * ‖v‖ * ‖v‖ ≤ γ * (c * ‖q‖ * ‖q‖)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hM)]
    have h1 := mul_le_mul_of_nonneg_left hsq_le (mul_pos hγ hc).le
    nlinarith
  have hBt_q : c * ‖q‖ * ‖q‖ ≤ quotBt P Vt bt hP hVt hsub hbt q q := hBt.choose_spec.2 q
  have hBt_inf : quotBt P Vt bt hP hVt hsub hbt q q =
      sInf ((fun w : X ↦ bt w w) '' quotientSlice (LinearMap.ker P.toLinearMap) Vt v) :=
    quotientSurrogateForm_self_eq_sInf _ Vt hbt_symm hW hVt hspan hbt v
  calc (γ * c / M ^ 2) * ‖u‖ * ‖u‖
      ≤ γ * (c * ‖q‖ * ‖q‖) := hdiv_le
    _ ≤ γ * quotBt P Vt bt hP hVt hsub hbt q q := mul_le_mul_of_nonneg_left hBt_q hγ.le
    _ = γ * sInf ((fun w : X ↦ bt w w) '' quotientSlice (LinearMap.ker P.toLinearMap) Vt v) := by
        rw [hBt_inf]
    _ ≤ b v v := hlow v u.2

private lemma quotEnergyForm_bounds_of_range {P : X →L[ℝ] X} (hP : P.comp P = P)
    {Vt : Submodule ℝ X} (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    {b bt : X →L[ℝ] X →L[ℝ] ℝ} (hbt_symm : ∀ u v : X, bt u v = bt v u)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) {γ Γ : ℝ}
    (hbound : ∀ v ∈ LinearMap.range P.toLinearMap,
      γ * sInf ((fun w : X ↦ bt w w) '' quotientSlice (LinearMap.ker P.toLinearMap) Vt v) ≤ b v v ∧
        b v v ≤ Γ * sInf ((fun w : X ↦ bt w w) ''
          quotientSlice (LinearMap.ker P.toLinearMap) Vt v))
    (q : X ⧸ LinearMap.ker P.toLinearMap) :
    let Bt := quotBt P Vt bt hP hVt hsub hbt
    γ * Bt q q ≤ quotEnergyForm P b q q ∧ quotEnergyForm P b q q ≤ Γ * Bt q q := by
  dsimp only; let v := projQuotLift P q
  have hBt_eq : quotBt P Vt bt hP hVt hsub hbt q q =
      sInf ((fun w : X ↦ bt w w) '' quotientSlice (LinearMap.ker P.toLinearMap) Vt v) := by
    conv_lhs => rw [← mkQ_projQuotLift hP q]
    exact quotientSurrogateForm_self_eq_sInf (LinearMap.ker P.toLinearMap) Vt hbt_symm
      (ContinuousLinearMap.isClosed_ker P) hVt (sup_eq_top_of_range_proj_le hP hsub) hbt v
  rw [hBt_eq]; exact hbound v (projQuotLift_mem_range P q)

private lemma quotSteepestSeq_eq_quotOpt_add_bilinSteepestSeq {P : X →L[ℝ] X} (hP : P.comp P = P)
    (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL))
    (ξ₀ : X ⧸ LinearMap.ker P.toLinearMap) (k : ℕ) :
    have : IsClosed ((LinearMap.ker P.toLinearMap : Submodule ℝ X) : Set X) :=
      ContinuousLinearMap.isClosed_ker P
    have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) := completeQuotKer P
    quotSteepestSeq P Vt ℓ₀ b bt hP hVt hsub hbt ξ₀ k =
      quotOpt P ℓ₀ b hP hbV +
        bilinSteepestSeq (quotEnergyForm P b) (quotBt P Vt bt hP hVt hsub hbt)
          (isCoercive_quotBt P Vt bt hP hVt hsub hbt) (ξ₀ - quotOpt P ℓ₀ b hP hbV) k := by
  dsimp only; have hW := ContinuousLinearMap.isClosed_ker P
  have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) := completeQuotKer P
  let Bt := quotBt P Vt bt hP hVt hsub hbt
  let hBt := isCoercive_quotBt P Vt bt hP hVt hsub hbt
  let ξStar := quotOpt P ℓ₀ b hP hbV
  have hstep : ∀ ξ : X ⧸ LinearMap.ker P.toLinearMap,
      quotSteepestStep P Vt ℓ₀ b bt hP hVt hsub hbt ξ =
        ξStar + bilinSteepestNext (quotEnergyForm P b) Bt hBt (ξ - ξStar) := fun ξ ↦ by
    let e := ξ - ξStar
    let g := bilinGrad (quotEnergyForm P b) Bt hBt e
    have hgrad_eq : quotLinear P ℓ₀ + quotEnergyForm P b ξ = quotEnergyForm P b e := by
      ext q
      rw [add_apply, show quotLinear P ℓ₀ q = -quotEnergyForm P b ξStar q by
          linarith [apply_quotEnergyForm_quotOpt P ℓ₀ b hP hbV q],
        show quotEnergyForm P b e q = quotEnergyForm P b ξ q - quotEnergyForm P b ξStar q by
          rw [map_sub, sub_apply]]
      ring
    have hd_eq : quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ = -g := by
      rw [quotSteepestDir_def]; dsimp only
      change hBt.solutionOfFunctional (-(quotLinear P ℓ₀ + quotEnergyForm P b ξ)) = -g
      rw [hgrad_eq, map_neg]; rfl
    have hline_eq : quotLineStep P Vt ℓ₀ b bt hP hVt hsub hbt ξ =
        bilinLineStep (quotEnergyForm P b) Bt hBt e := by
      by_cases hg : g = 0
      · have hd0 : quotSteepestDir P Vt ℓ₀ b bt hP hVt hsub hbt ξ = 0 := by rw [hd_eq, hg, neg_zero]
        rw [quotLineStep_eq_zero_of_quotSteepestDir_eq_zero P Vt ℓ₀ b bt hP hVt hsub hbt hd0,
          bilinLineStep_def]
        split_ifs with hgt
        · rfl
        · exact absurd hg hgt
      · have hnorm_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
        have hBt_pos : 0 < Bt g g :=
          lt_of_lt_of_le (by have := hBt.choose_spec.1; positivity) (hBt.choose_spec.2 g)
        have hB_pos : 0 < quotEnergyForm P b g g := by
          have hQE := isCoercive_quotEnergyForm hP hbV
          exact lt_of_lt_of_le (by have := hQE.choose_spec.1; positivity) (hQE.choose_spec.2 g)
        have hnum_val : (quotLinear P ℓ₀ + quotEnergyForm P b ξ) (-g) = -Bt g g := by
          rw [hgrad_eq, map_neg, apply_bilinGrad (quotEnergyForm P b) Bt hBt e g]
        have hden_val : quotEnergyForm P b (-g) (-g) = quotEnergyForm P b g g := by
          simp only [map_neg, neg_apply, neg_neg]
        have hL : quotLineStep P Vt ℓ₀ b bt hP hVt hsub hbt ξ =
            Bt g g / quotEnergyForm P b g g := by
          rw [quotLineStep_def]; dsimp only; rw [hd_eq, hnum_val, hden_val]
          split_ifs with hcond
          · exact absurd hcond (not_or.mpr ⟨neg_ne_zero.mpr hBt_pos.ne', hB_pos.ne'⟩)
          · rw [neg_neg]
        have hR : bilinLineStep (quotEnergyForm P b) Bt hBt e =
            Bt g g / quotEnergyForm P b g g := by
          rw [bilinLineStep_def]
          split_ifs with hgt
          · exact absurd hgt hg
          · rfl
        rw [hL, hR]
    rw [quotSteepestStep_def, hd_eq, hline_eq, bilinSteepestNext_def, smul_neg]
    dsimp only [e, g]; abel
  induction k with
  | zero => rw [quotSteepestSeq_zero, bilinSteepestSeq_zero, add_sub_cancel]
  | succ k ih =>
      rw [quotSteepestSeq_succ, ih, hstep, bilinSteepestSeq_succ, add_sub_cancel_left]

private lemma pdpSeq_sub_opt_quot_eq {P : X →L[ℝ] X} (hP : P.comp P = P)
    (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (k : ℕ) :
    let V := LinearMap.range P.toLinearMap
    let xStar := pdpOpt V ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
    have : IsClosed ((LinearMap.ker P.toLinearMap : Submodule ℝ X) : Set X) :=
      ContinuousLinearMap.isClosed_ker P
    have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) := completeQuotKer P
    let s := bilinSteepestSeq (quotEnergyForm P b) (quotBt P Vt bt hP hVt hsub hbt)
      (isCoercive_quotBt P Vt bt hP hVt hsub hbt) (-quotOpt P (ℓ₀ + b x₀) b hP hbV)
    x k - xStar ∈ V ∧ b (x k - xStar) (x k - xStar) = quotEnergyForm P b (s k) (s k) ∧
      b (x (k + 1) - x k) (x (k + 1) - x k) =
        quotEnergyForm P b (s (k + 1) - s k) (s (k + 1) - s k) := by
  dsimp only; have hW := ContinuousLinearMap.isClosed_ker P
  have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) := completeQuotKer P
  let V := LinearMap.range P.toLinearMap
  let xStar := pdpOpt V ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
  let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀; let ℓ₁ := ℓ₀ + b x₀
  let Bt := quotBt P Vt bt hP hVt hsub hbt; let hBt := isCoercive_quotBt P Vt bt hP hVt hsub hbt
  let s := bilinSteepestSeq (quotEnergyForm P b) Bt hBt (-quotOpt P ℓ₁ b hP hbV)
  have hmem : ∀ j : ℕ, x j - xStar ∈ V := fun j ↦ by
    rw [show x j - xStar = (x j - x₀) - (xStar - x₀) by abel]
    exact V.sub_mem (pdpSeq_sub_mem_range P Vt ℓ₀ b bt hVt hbt x₀ j)
      (pdpOpt_sub_mem V ℓ₀ b (isClosed_range_of_proj hP) hbV x₀)
  have hmk : ∀ j : ℕ, (LinearMap.ker P.toLinearMap).mkQ (x j - xStar) = s j := fun j ↦ by
    rw [show x j - xStar = pdpSeq P Vt ℓ₁ b bt hVt hbt 0 j -
        pdpOpt V ℓ₁ b (isClosed_range_of_proj hP) hbV 0 by
      rw [show x j - xStar = (x j - x₀) - (xStar - x₀) by abel,
        pdpSeq_sub_eq_pdpSeq_zero P Vt ℓ₀ b bt hVt hbt x₀ j,
        pdpOpt_sub_eq_pdpOpt_zero V ℓ₀ b (isClosed_range_of_proj hP) hbV x₀],
      map_sub, (pdpSeq_equiv_quotSteepestSeq P Vt ℓ₁ b bt hP hVt hsub hbt
        V.zero_mem (map_zero _) j).1, mkQ_pdpOpt_eq_quotOpt hP ℓ₁ hbV V.zero_mem,
      quotSteepestSeq_eq_quotOpt_add_bilinSteepestSeq hP Vt ℓ₁ b bt hVt hsub hbV hbt 0 j]
    dsimp only [s]; rw [add_sub_cancel_left, zero_sub]
  have hlift : ∀ j : ℕ, projQuotLift P (s j) = x j - xStar := fun j ↦
    projQuotLift_eq_of_mem_range hP (hmem j) (hmk j)
  refine ⟨hmem k, ?_, ?_⟩
  · change b (x k - xStar) (x k - xStar) = b (projQuotLift P (s k)) (projQuotLift P (s k))
    rw [hlift k]
  · have hlift_diff : projQuotLift P (s (k + 1) - s k) = x (k + 1) - x k := by
      rw [map_sub, hlift (k + 1), hlift k]; abel
    change b (x (k + 1) - x k) (x (k + 1) - x k) = b (projQuotLift P _) (projQuotLift P _)
    rw [hlift_diff]

section SpeedTheorems

variable {P : X →L[ℝ] X} (hP : P.comp P = P) {Vt : Submodule ℝ X} (hVt : IsClosed (Vt : Set X))
  (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
  (ℓ₀ : StrongDual ℝ X) {b bt : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
  (hbt_symm : ∀ u v : X, bt u v = bt v u)
  (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL))
  {γ Γ : ℝ} (hγ : 0 < γ) (hΓ : γ ≤ Γ)
  (hbound : ∀ v ∈ LinearMap.range P.toLinearMap,
    γ * sInf ((fun w : X ↦ bt w w) '' quotientSlice (LinearMap.ker P.toLinearMap) Vt v) ≤ b v v ∧
      b v v ≤ Γ * sInf ((fun w : X ↦ bt w w) '' quotientSlice (LinearMap.ker P.toLinearMap) Vt v))
include hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ hbound

private lemma pdpSeq_kantorovich_core (x₀ : X) (k : ℕ) :
    let hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
      fun v hv ↦ (hbound v hv).1
    let xStar := pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀; let Θ := (Γ / γ - 1) / (Γ / γ + 1)
    Real.sqrt (b (x (k + 1) - xStar) (x (k + 1) - xStar)) ≤
        Θ * Real.sqrt (b (x k - xStar) (x k - xStar)) ∧
      Real.sqrt (b (x k - xStar) (x k - xStar)) ≤
        Θ ^ k * Real.sqrt (b (x₀ - xStar) (x₀ - xStar)) ∧
      Real.sqrt (b (x (k + 2) - x (k + 1)) (x (k + 2) - x (k + 1))) ≤
        Θ * Real.sqrt (b (x (k + 1) - x k) (x (k + 1) - x k)) := by
  dsimp only
  have hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
    fun v hv ↦ (hbound v hv).1
  have hW := ContinuousLinearMap.isClosed_ker P
  have : CompleteSpace (X ⧸ LinearMap.ker P.toLinearMap) := completeQuotKer P
  let Bt := quotBt P Vt bt hP hVt hsub hbt; let hBt := isCoercive_quotBt P Vt bt hP hVt hsub hbt
  have hBt_symm : ∀ q₁ q₂, Bt q₁ q₂ = Bt q₂ q₁ :=
    quotientSurrogateForm_symm _ Vt hbt_symm hW hVt (sup_eq_top_of_range_proj_le hP hsub) hbt
  have hqb := quotEnergyForm_bounds_of_range hP hVt hsub hbt_symm hbt hbound
  have hθ_nn : 0 ≤ (Γ - γ) / (Γ + γ) := div_nonneg (sub_nonneg.mpr hΓ) (by linarith)
  let e₀ := -quotOpt P (ℓ₀ + b x₀) b hP hbV; rw [kantorovich_rate_eq_kappa hγ]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Real.sqrt_le_sqrt (bilin_bilinSteepestNext_le_kantorovich (quotEnergyForm_symm P hb)
      hBt_symm hBt hγ hΓ hqb (bilinSteepestSeq (quotEnergyForm P b) Bt hBt e₀ k))
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hθ_nn] at h1
    rw [(pdpSeq_sub_opt_quot_eq hP Vt ℓ₀ b bt hVt hsub hbV hbt x₀ k).2.1,
      (pdpSeq_sub_opt_quot_eq hP Vt ℓ₀ b bt hVt hsub hbV hbt x₀ (k + 1)).2.1]; exact h1
  · have h0 := (pdpSeq_sub_opt_quot_eq hP Vt ℓ₀ b bt hVt hsub hbV hbt x₀ 0).2.1
    rw [pdpSeq_zero, bilinSteepestSeq_zero] at h0
    rw [(pdpSeq_sub_opt_quot_eq hP Vt ℓ₀ b bt hVt hsub hbV hbt x₀ k).2.1, h0]
    exact sqrt_bilin_bilinSteepestSeq_le (quotEnergyForm_symm P hb) hBt_symm hBt hγ hΓ hqb e₀ k
  · have h2 := Real.sqrt_le_sqrt (bilin_stepDiff_succ_le_kantorovich (quotEnergyForm_symm P hb)
      hBt_symm hBt hγ hΓ hqb e₀ k)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hθ_nn] at h2
    rw [(pdpSeq_sub_opt_quot_eq hP Vt ℓ₀ b bt hVt hsub hbV hbt x₀ k).2.2,
      (pdpSeq_sub_opt_quot_eq hP Vt ℓ₀ b bt hVt hsub hbV hbt x₀ (k + 1)).2.2]; exact h2

/-- **Theorem, one-step energy contraction**:
`‖x_{k+1} - x_*‖_b ≤ ((Γ / γ - 1) / (Γ / γ + 1)) * ‖x_k - x_*‖_b`. -/
theorem sqrt_bilin_pdpSeq_succ_sub_opt_le (x₀ : X) (k : ℕ) :
    let hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
      fun v hv ↦ (hbound v hv).1
    let xStar := pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
    Real.sqrt (b (x (k + 1) - xStar) (x (k + 1) - xStar)) ≤
      ((Γ / γ - 1) / (Γ / γ + 1)) * Real.sqrt (b (x k - xStar) (x k - xStar)) :=
  (pdpSeq_kantorovich_core hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ hbound x₀ k).1

/-- **Theorem, geometric energy rate**:
`‖x_k - x_*‖_b ≤ ((Γ / γ - 1) / (Γ / γ + 1))^k * ‖x₀ - x_*‖_b`. -/
theorem sqrt_bilin_pdpSeq_sub_opt_le (x₀ : X) (k : ℕ) :
    let hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
      fun v hv ↦ (hbound v hv).1
    let xStar := pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
    Real.sqrt (b (x k - xStar) (x k - xStar)) ≤
      ((Γ / γ - 1) / (Γ / γ + 1)) ^ k * Real.sqrt (b (x₀ - xStar) (x₀ - xStar)) :=
  (pdpSeq_kantorovich_core hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ hbound x₀ k).2.1

/-- **Theorem, consecutive step-difference contraction**:
`‖x_{k+2} - x_{k+1}‖_b ≤ ((Γ / γ - 1) / (Γ / γ + 1)) * ‖x_{k+1} - x_k‖_b`. -/
theorem sqrt_bilin_pdpSeq_stepDiff_succ_le (x₀ : X) (k : ℕ) :
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
    Real.sqrt (b (x (k + 2) - x (k + 1)) (x (k + 2) - x (k + 1))) ≤
      ((Γ / γ - 1) / (Γ / γ + 1)) * Real.sqrt (b (x (k + 1) - x k) (x (k + 1) - x k)) :=
  (pdpSeq_kantorovich_core hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ hbound x₀ k).2.2

/-- **Theorem, quotient-norm rate**:
`‖[x_k - x_*]‖_b ≤ ((Γ / γ - 1) / (Γ / γ + 1))^k * ‖[x₀ - x_*]‖_b`. -/
theorem quotEnergyNorm_pdpSeq_sub_opt_le (x₀ : X) (k : ℕ) :
    let hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
      fun v hv ↦ (hbound v hv).1
    let xStar := pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
    quotEnergyNorm P b ((LinearMap.ker P.toLinearMap).mkQ (x k - xStar)) ≤
      ((Γ / γ - 1) / (Γ / γ + 1)) ^ k *
        quotEnergyNorm P b ((LinearMap.ker P.toLinearMap).mkQ (x₀ - xStar)) := by
  dsimp only
  have hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
    fun v hv ↦ (hbound v hv).1
  have hk_mem := (pdpSeq_sub_opt_quot_eq hP Vt ℓ₀ b bt hVt hsub hbV hbt x₀ k).1
  have h0_mem := (pdpSeq_sub_opt_quot_eq hP Vt ℓ₀ b bt hVt hsub hbV hbt x₀ 0).1
  rw [pdpSeq_zero] at h0_mem
  rw [quotEnergyNorm_mkQ_of_mem_range hP b hk_mem, quotEnergyNorm_mkQ_of_mem_range hP b h0_mem]
  exact sqrt_bilin_pdpSeq_sub_opt_le hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ hbound x₀ k

end SpeedTheorems

end LinearConvergenceSpeed

/-! ### Section 5: Error Estimate and Termination Criteria -/

section ErrorEstimateAndTermination

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Posterior contraction-factor estimator `[\bar Θ]`. -/
noncomputable def pdpContractionEst (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (m k : ℕ) : ℝ :=
  let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
  (Real.sqrt (b (x k - x (k - 1)) (x k - x (k - 1))) /
    Real.sqrt (b (x m - x (m - 1)) (x m - x (m - 1)))) ^ ((1 : ℝ) / ((k - m : ℕ) : ℝ))

theorem pdpContractionEst_def (P : X →L[ℝ] X) (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X)
    (b bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (m k : ℕ) :
    pdpContractionEst P Vt ℓ₀ b bt hVt hbt x₀ m k = let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
      (Real.sqrt (b (x k - x (k - 1)) (x k - x (k - 1))) /
        Real.sqrt (b (x m - x (m - 1)) (x m - x (m - 1)))) ^ ((1 : ℝ) / ((k - m : ℕ) : ℝ)) := rfl

/-- Posterior error estimator `[\|x_* - x_k\|_b]` (line 825). -/
noncomputable def pdpErrorEst (P : X →L[ℝ] X) (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X)
    (b bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (k : ℕ) (θBar : ℝ) : ℝ :=
  let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
  (θBar / Real.sqrt (1 - θBar ^ 2)) * Real.sqrt (b (x k - x (k - 1)) (x k - x (k - 1)))

theorem pdpErrorEst_def (P : X →L[ℝ] X) (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X)
    (b bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (k : ℕ) (θBar : ℝ) :
    pdpErrorEst P Vt ℓ₀ b bt hVt hbt x₀ k θBar = let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
      (θBar / Real.sqrt (1 - θBar ^ 2)) * Real.sqrt (b (x k - x (k - 1)) (x k - x (k - 1))) := rfl

/-- Lower initial-error estimator `\lfloor \|x_* - x_0\|_b \rfloor` (line 833). -/
noncomputable def pdpInitLowerEst (P : X →L[ℝ] X) (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X)
    (b bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (k : ℕ) : ℝ :=
  let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
  Real.sqrt (∑ i ∈ Finset.range k, b (x (i + 1) - x i) (x (i + 1) - x i))

theorem pdpInitLowerEst_def (P : X →L[ℝ] X) (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X)
    (b bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (k : ℕ) :
    pdpInitLowerEst P Vt ℓ₀ b bt hVt hbt x₀ k = let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
      Real.sqrt (∑ i ∈ Finset.range k, b (x (i + 1) - x i) (x (i + 1) - x i)) := rfl

/-- Nonnegativity of each step-difference `b`-energy term `b (x_{j+1} - x_j) (x_{j+1} - x_j)`. -/
theorem bilin_pdpSeq_stepDiff_nonneg {P : X →L[ℝ] X} (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) {b bt : X →L[ℝ] X →L[ℝ] ℝ} (hVt : IsClosed (Vt : Set X))
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (j : ℕ) :
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀; 0 ≤ b (x (j + 1) - x j) (x (j + 1) - x j) := by
  have hm : pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ (j + 1) - pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ j ∈
      LinearMap.range P.toLinearMap := by
    simpa [pdpSeq_succ] using pdpStep_sub_mem_range P Vt ℓ₀ b bt hVt hbt
      (pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ j)
  simpa [ContinuousLinearMap.bilinearComp_apply] using hbV.apply_self_nonneg ⟨_, hm⟩

private lemma bilin_pdpSeq_sub_opt_nonneg {P : X →L[ℝ] X} (hP : P.comp P = P)
    (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X) {b bt : X →L[ℝ] X →L[ℝ] ℝ}
    (hVt : IsClosed (Vt : Set X))
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (j : ℕ) :
    let xStar := pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀; 0 ≤ b (xStar - x j) (xStar - x j) := by
  have hm : pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀ -
      pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ j ∈ LinearMap.range P.toLinearMap := by
    rw [show pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀ -
        pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ j =
      (pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀ - x₀) -
        (pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ j - x₀) by abel]
    exact (LinearMap.range P.toLinearMap).sub_mem (pdpOpt_sub_mem _ ℓ₀ b _ hbV x₀)
      (pdpSeq_sub_mem_range P Vt ℓ₀ b bt hVt hbt x₀ j)
  simpa [ContinuousLinearMap.bilinearComp_apply] using hbV.apply_self_nonneg ⟨_, hm⟩

private lemma hasSum_geom_tail_mul {θ C : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    HasSum (fun i : ℕ ↦ (θ ^ 2) ^ (i + 1) * C) ((θ ^ 2 / (1 - θ ^ 2)) * C) := by
  have hmul :=
    ((hasSum_geometric_of_lt_one (sq_nonneg θ) (by nlinarith)).mul_left (θ ^ 2)).mul_right C
  rw [show (fun i : ℕ ↦ θ ^ 2 * (θ ^ 2) ^ i * C) = fun i : ℕ ↦ (θ ^ 2) ^ (i + 1) * C from
    funext fun i ↦ by rw [← pow_succ'], ← div_eq_mul_inv] at hmul; exact hmul

/-- Monotone lower bound on initial error (line 833). -/
theorem pdpInitLowerEst_le_sqrt_bilin {P : X →L[ℝ] X} (hP : P.comp P = P)
    (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u)
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (k : ℕ) :
    let xStar := pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
    pdpInitLowerEst P Vt ℓ₀ b bt hVt hbt x₀ k ≤ Real.sqrt (b (xStar - x₀) (xStar - x₀)) := by
  have hsum := bilin_pythagoras_pdpSeq_sum P Vt 0 ℓ₀ hb hbV bt hVt hbt
    (pdpOpt_sub_mem _ ℓ₀ b (isClosed_range_of_proj hP) hbV x₀)
    (isMinOn_pdpOpt 0 ℓ₀ hb (isClosed_range_of_proj hP) hbV x₀) k
  have htail := bilin_pdpSeq_sub_opt_nonneg hP Vt ℓ₀ hVt hbV hbt x₀ k
  dsimp only at hsum htail ⊢; rw [pdpInitLowerEst_def]; exact Real.sqrt_le_sqrt (by linarith)

section ErrorBounds

variable {P : X →L[ℝ] X} (hP : P.comp P = P) {Vt : Submodule ℝ X} (hVt : IsClosed (Vt : Set X))
  (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
  (ℓ₀ : StrongDual ℝ X) {b bt : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
  (hbt_symm : ∀ u v : X, bt u v = bt v u)
  (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL))
  {γ Γ : ℝ} (hγ : 0 < γ) (hΓ : γ ≤ Γ)
  (hbound : ∀ v ∈ LinearMap.range P.toLinearMap,
    γ * sInf ((fun w : X ↦ bt w w) '' quotientSlice (LinearMap.ker P.toLinearMap) Vt v) ≤ b v v ∧
      b v v ≤ Γ * sInf ((fun w : X ↦ bt w w) '' quotientSlice (LinearMap.ker P.toLinearMap) Vt v))
include hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ hbound

/-- Iterated step-difference contraction over `d` steps starting at index `j`. -/
theorem sqrt_bilin_pdpSeq_stepDiff_shift_le (x₀ : X) (j d : ℕ) :
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀; let Θ := (Γ / γ - 1) / (Γ / γ + 1)
    Real.sqrt (b (x (j + d + 1) - x (j + d)) (x (j + d + 1) - x (j + d))) ≤
      Θ ^ d * Real.sqrt (b (x (j + 1) - x j) (x (j + 1) - x j)) := by
  dsimp only; set x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
  have hθ_nn : 0 ≤ (Γ / γ - 1) / (Γ / γ + 1) := by
    rw [kantorovich_rate_eq_kappa hγ]; exact div_nonneg (sub_nonneg.mpr hΓ) (by linarith)
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 := sqrt_bilin_pdpSeq_stepDiff_succ_le hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ hbound
        x₀ (j + d)
      rw [show j + (d + 1) + 1 = j + d + 2 by omega, show j + (d + 1) = j + d + 1 by omega]
      calc Real.sqrt (b (x (j + d + 2) - x (j + d + 1)) (x (j + d + 2) - x (j + d + 1)))
          ≤ ((Γ / γ - 1) / (Γ / γ + 1)) *
              Real.sqrt (b (x (j + d + 1) - x (j + d)) (x (j + d + 1) - x (j + d))) := h1
        _ ≤ ((Γ / γ - 1) / (Γ / γ + 1)) * (((Γ / γ - 1) / (Γ / γ + 1)) ^ d *
              Real.sqrt (b (x (j + 1) - x j) (x (j + 1) - x j))) :=
            mul_le_mul_of_nonneg_left ih hθ_nn
        _ = ((Γ / γ - 1) / (Γ / γ + 1)) ^ (d + 1) *
              Real.sqrt (b (x (j + 1) - x j) (x (j + 1) - x j)) := by rw [pow_succ']; ring

/-- **Upper bound on posterior contraction estimator**:
`0 ≤ [\bar Θ] ≤ Θ`. -/
theorem pdpContractionEst_le (x₀ : X) {m k : ℕ} (hm : 1 ≤ m) (hmk : m < k)
    (hpos : 0 < b (pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ m - pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ (m - 1))
      (pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ m - pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ (m - 1))) :
    0 ≤ pdpContractionEst P Vt ℓ₀ b bt hVt hbt x₀ m k ∧
      pdpContractionEst P Vt ℓ₀ b bt hVt hbt x₀ m k ≤ (Γ / γ - 1) / (Γ / γ + 1) := by
  set x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀; set Θ := (Γ / γ - 1) / (Γ / γ + 1)
  have hθ_nn : 0 ≤ Θ := by
    dsimp only [Θ]; rw [kantorovich_rate_eq_kappa hγ]
    exact div_nonneg (sub_nonneg.mpr hΓ) (by linarith)
  have hden_pos : 0 < Real.sqrt (b (x m - x (m - 1)) (x m - x (m - 1))) := Real.sqrt_pos.mpr hpos
  have hratio_nn : 0 ≤ Real.sqrt (b (x k - x (k - 1)) (x k - x (k - 1))) /
      Real.sqrt (b (x m - x (m - 1)) (x m - x (m - 1))) :=
    div_nonneg (Real.sqrt_nonneg _) hden_pos.le
  rw [pdpContractionEst_def]; refine ⟨Real.rpow_nonneg hratio_nn _, ?_⟩
  have hstep_d := sqrt_bilin_pdpSeq_stepDiff_shift_le hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ
    hbound x₀ (m - 1) (k - m)
  rw [show m - 1 + (k - m) + 1 = k by omega, show m - 1 + (k - m) = k - 1 by omega,
    show m - 1 + 1 = m by omega] at hstep_d
  have hpow := Real.rpow_le_rpow hratio_nn ((div_le_iff₀ hden_pos).mpr hstep_d)
    (by positivity : (0 : ℝ) ≤ 1 / ((k - m : ℕ) : ℝ))
  have hrpow : (Θ ^ (k - m)) ^ ((1 : ℝ) / ((k - m : ℕ) : ℝ)) = Θ := by
    rw [← Real.rpow_natCast Θ (k - m), ← Real.rpow_mul hθ_nn,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  dsimp only [x]; rw [hrpow] at hpow; exact hpow

/-- **Energy-error series (`\eqref{eq:gradientSum}`)**:
`HasSum (fun i ↦ b (x_{k+i+1} - x_{k+i}) (x_{k+i+1} - x_{k+i})) (b (x_* - x_k) (x_* - x_k))`. -/
theorem hasSum_bilin_pdpSeq_stepDiff (x₀ : X) (k : ℕ) :
    let hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
      fun v hv ↦ (hbound v hv).1
    let xStar := pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
    HasSum (fun i : ℕ ↦ b (x (k + i + 1) - x (k + i)) (x (k + i + 1) - x (k + i)))
      (b (xStar - x k) (xStar - x k)) := by
  dsimp only
  have hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
    fun v hv ↦ (hbound v hv).1
  set xStar := pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
  set x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀; set Θ := (Γ / γ - 1) / (Γ / γ + 1)
  have hpyth_sum : ∀ n : ℕ, b (xStar - x k) (xStar - x k) =
      b (xStar - x (k + n)) (xStar - x (k + n)) +
        ∑ i ∈ Finset.range n, b (x (k + i + 1) - x (k + i)) (x (k + i + 1) - x (k + i)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        have h1 := bilin_pythagoras_pdpSeq P Vt 0 ℓ₀ hb hbV bt hVt hbt
          (pdpOpt_sub_mem _ ℓ₀ b (isClosed_range_of_proj hP) hbV x₀)
          (isMinOn_pdpOpt 0 ℓ₀ hb (isClosed_range_of_proj hP) hbV x₀) (k + n)
        rw [Finset.sum_range_succ, show k + (n + 1) = k + n + 1 by omega]; linarith
  have hb_neg : ∀ u : X, b (-u) (-u) = b u u := fun u ↦ by simp only [map_neg, neg_apply, neg_neg]
  have hθ_nn : 0 ≤ Θ := by
    dsimp only [Θ]; rw [kantorovich_rate_eq_kappa hγ]
    exact div_nonneg (sub_nonneg.mpr hΓ) (by linarith)
  have hθ_lt : Θ < 1 := by
    dsimp only [Θ]; rw [kantorovich_rate_eq_kappa hγ, div_lt_one (by linarith)]; linarith
  have htail_le : ∀ n : ℕ, b (xStar - x (k + n)) (xStar - x (k + n)) ≤
      (Θ ^ 2) ^ (k + n) * b (x₀ - xStar) (x₀ - xStar) := fun n ↦ by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (sqrt_bilin_pdpSeq_sub_opt_le hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ hbound x₀ (k + n)) 2
    have h0_nn : 0 ≤ b (x₀ - xStar) (x₀ - xStar) := by
      rw [← hb_neg (x₀ - xStar), show -(x₀ - xStar) = xStar - x₀ by abel]
      exact bilin_pdpSeq_sub_opt_nonneg hP Vt ℓ₀ hVt hbV hbt x₀ 0
    have hkn_nn : 0 ≤ b (x (k + n) - xStar) (x (k + n) - xStar) := by
      rw [← hb_neg (x (k + n) - xStar), show -(x (k + n) - xStar) = xStar - x (k + n) by abel]
      exact bilin_pdpSeq_sub_opt_nonneg hP Vt ℓ₀ hVt hbV hbt x₀ (k + n)
    rw [mul_pow, Real.sq_sqrt hkn_nn, Real.sq_sqrt h0_nn, ← pow_mul, mul_comm (k + n) 2, pow_mul]
      at hsq
    rwa [← hb_neg (x (k + n) - xStar), show -(x (k + n) - xStar) = xStar - x (k + n) by abel]
      at hsq
  have hlim_zero : Filter.Tendsto (fun n : ℕ ↦ b (xStar - x (k + n)) (xStar - x (k + n)))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa [add_comm] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg Θ)
        (by nlinarith)).comp (Filter.tendsto_add_atTop_nat k)).mul_const
        (b (x₀ - xStar) (x₀ - xStar)))
      (fun n ↦ bilin_pdpSeq_sub_opt_nonneg hP Vt ℓ₀ hVt hbV hbt x₀ (k + n)) htail_le
  refine (hasSum_iff_tendsto_nat_of_nonneg
    (fun i ↦ bilin_pdpSeq_stepDiff_nonneg Vt ℓ₀ hVt hbV hbt x₀ (k + i)) _).mpr ?_
  rw [show (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      b (x (k + i + 1) - x (k + i)) (x (k + i + 1) - x (k + i))) =
      fun n : ℕ ↦ b (xStar - x k) (xStar - x k) - b (xStar - x (k + n)) (xStar - x (k + n)) from
    funext fun n ↦ by linarith [hpyth_sum n]]
  simpa using tendsto_const_nhds.sub hlim_zero

private lemma stepDiff_geom_hasSum_le (x₀ : X) {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hstep : ∀ i : ℕ,
      let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
      Real.sqrt (b (x (k + i + 1) - x (k + i)) (x (k + i + 1) - x (k + i))) ≤
        θ ^ (i + 1) * Real.sqrt (b (x k - x (k - 1)) (x k - x (k - 1)))) :
    let hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
      fun v hv ↦ (hbound v hv).1
    let xStar := pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
    b (xStar - x k) (xStar - x k) ≤
      (θ ^ 2 / (1 - θ ^ 2)) * b (x k - x (k - 1)) (x k - x (k - 1)) := by
  dsimp only; set x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
  have hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
    fun v hv ↦ (hbound v hv).1
  refine hasSum_le (fun i ↦ ?_)
    (hasSum_bilin_pdpSeq_stepDiff hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ hbound x₀ k)
    (hasSum_geom_tail_mul hθ0 hθ1)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hstep i) 2
  have hnn1 := bilin_pdpSeq_stepDiff_nonneg Vt ℓ₀ hVt hbV hbt x₀ (k + i)
  have hnn2 : 0 ≤ b (x k - x (k - 1)) (x k - x (k - 1)) := by
    have hm := bilin_pdpSeq_stepDiff_nonneg Vt ℓ₀ hVt hbV hbt x₀ (k - 1)
    rwa [show k - 1 + 1 = k by omega] at hm
  dsimp only at hnn1 hnn2
  rwa [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2, ← pow_mul, mul_comm (i + 1) 2, pow_mul] at hsq

/-- **Two-sided initial error bounds (line 829)** under `1 ≤ k`. -/
theorem bilin_pdpSeq_init_error_two_sided_bounds (x₀ : X) {k : ℕ} (hk : 1 ≤ k) :
    let hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
      fun v hv ↦ (hbound v hv).1
    let xStar := pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀; let Θ := (Γ / γ - 1) / (Γ / γ + 1)
    (∑ i ∈ Finset.range k, b (x (i + 1) - x i) (x (i + 1) - x i)) ≤ b (xStar - x₀) (xStar - x₀) ∧
      b (xStar - x₀) (xStar - x₀) ≤
        (∑ i ∈ Finset.range k, b (x (i + 1) - x i) (x (i + 1) - x i)) +
          (Θ ^ 2 / (1 - Θ ^ 2)) * b (x k - x (k - 1)) (x k - x (k - 1)) := by
  dsimp only
  have hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
    fun v hv ↦ (hbound v hv).1
  set xStar := pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
  set x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀; set Θ := (Γ / γ - 1) / (Γ / γ + 1)
  have hθ0 : 0 ≤ Θ := by
    dsimp only [Θ]; rw [kantorovich_rate_eq_kappa hγ]
    exact div_nonneg (sub_nonneg.mpr hΓ) (by linarith)
  have hθ1 : Θ < 1 := by
    dsimp only [Θ]; rw [kantorovich_rate_eq_kappa hγ, div_lt_one (by linarith)]; linarith
  have hpyth := bilin_pythagoras_pdpSeq_sum P Vt 0 ℓ₀ hb hbV bt hVt hbt
    (pdpOpt_sub_mem _ ℓ₀ b (isClosed_range_of_proj hP) hbV x₀)
    (isMinOn_pdpOpt 0 ℓ₀ hb (isClosed_range_of_proj hP) hbV x₀) k
  have htail_nn := bilin_pdpSeq_sub_opt_nonneg hP Vt ℓ₀ hVt hbV hbt x₀ k
  have hgeom := stepDiff_geom_hasSum_le hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ hbound x₀
    hk hθ0 hθ1 fun i ↦ by
      have h1 := sqrt_bilin_pdpSeq_stepDiff_shift_le hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ
        hbound x₀ (k - 1) (i + 1)
      rwa [show k - 1 + (i + 1) + 1 = k + i + 1 by omega, show k - 1 + (i + 1) = k + i by omega,
        show k - 1 + 1 = k by omega] at h1
  dsimp only at htail_nn hgeom; exact ⟨by linarith, by linarith⟩

/-- **Posterior error bound (lines 821–825)**:
`√(b (x_* - x_k) (x_* - x_k)) ≤ pdpErrorEst ... x₀ k θBar`. -/
theorem sqrt_bilin_sub_pdpSeq_le_pdpErrorEst (x₀ : X) {k : ℕ} (hk : 1 ≤ k)
    {θBar : ℝ} (hθ0 : 0 ≤ θBar) (hθ1 : θBar < 1)
    (hstep : ∀ i : ℕ,
      let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
      Real.sqrt (b (x (k + i + 1) - x (k + i)) (x (k + i + 1) - x (k + i))) ≤
        θBar * Real.sqrt (b (x (k + i) - x (k + i - 1)) (x (k + i) - x (k + i - 1)))) :
    let hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
      fun v hv ↦ (hbound v hv).1
    let xStar := pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
    Real.sqrt (b (xStar - x k) (xStar - x k)) ≤ pdpErrorEst P Vt ℓ₀ b bt hVt hbt x₀ k θBar := by
  dsimp only; set x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
  have hsqrt_pow : ∀ i : ℕ,
      Real.sqrt (b (x (k + i + 1) - x (k + i)) (x (k + i + 1) - x (k + i))) ≤
        θBar ^ (i + 1) * Real.sqrt (b (x k - x (k - 1)) (x k - x (k - 1))) := fun i ↦ by
    induction i with
    | zero => simpa using hstep 0
    | succ i ih =>
        have hi := hstep (i + 1)
        rw [show k + (i + 1) - 1 = k + i by omega, show k + (i + 1) = k + i + 1 by omega] at hi
        calc Real.sqrt (b (x (k + i + 1 + 1) - x (k + i + 1)) (x (k + i + 1 + 1) - x (k + i + 1)))
            ≤ θBar * Real.sqrt (b (x (k + i + 1) - x (k + i)) (x (k + i + 1) - x (k + i))) := hi
          _ ≤ θBar * (θBar ^ (i + 1) * Real.sqrt (b (x k - x (k - 1)) (x k - x (k - 1)))) :=
              mul_le_mul_of_nonneg_left ih hθ0
          _ = θBar ^ (i + 2) * Real.sqrt (b (x k - x (k - 1)) (x k - x (k - 1))) := by
              rw [pow_succ']; ring
  have hsqrt := Real.sqrt_le_sqrt
    (stepDiff_geom_hasSum_le hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ hbound x₀ hk hθ0 hθ1
      hsqrt_pow)
  have hdenom_pos : 0 < 1 - θBar ^ 2 := by nlinarith
  rw [pdpErrorEst_def]; rwa [Real.sqrt_mul (div_nonneg (sq_nonneg _) hdenom_pos.le),
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hθ0] at hsqrt

/-- **Termination criterion (`\label{terminationCriterion}` → line 803)**. -/
theorem pdp_termination_criterion (x₀ : X) {k : ℕ} (hk : 1 ≤ k) {θBar Λ_PDP : ℝ}
    (hθ0 : 0 ≤ θBar) (hθ1 : θBar < 1) (hΛ : 0 ≤ Λ_PDP)
    (hstep : ∀ i : ℕ,
      let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
      Real.sqrt (b (x (k + i + 1) - x (k + i)) (x (k + i + 1) - x (k + i))) ≤
        θBar * Real.sqrt (b (x (k + i) - x (k + i - 1)) (x (k + i) - x (k + i - 1))))
    (hcrit : pdpErrorEst P Vt ℓ₀ b bt hVt hbt x₀ k θBar ≤
      Λ_PDP * pdpInitLowerEst P Vt ℓ₀ b bt hVt hbt x₀ k) :
    let hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
      fun v hv ↦ (hbound v hv).1
    let xStar := pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
    let x := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
    Real.sqrt (b (xStar - x k) (xStar - x k)) ≤
      Λ_PDP * Real.sqrt (b (xStar - x₀) (xStar - x₀)) := by
  have hbV := isCoercive_range_of_quotientSlice_lower hP hVt hsub hbt_symm hbt hγ
    fun v hv ↦ (hbound v hv).1
  calc Real.sqrt (b (pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
        - pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k) _)
      ≤ pdpErrorEst P Vt ℓ₀ b bt hVt hbt x₀ k θBar :=
        sqrt_bilin_sub_pdpSeq_le_pdpErrorEst hP hVt hsub ℓ₀ hb hbt_symm hbt hγ hΓ hbound x₀
          hk hθ0 hθ1 hstep
    _ ≤ Λ_PDP * pdpInitLowerEst P Vt ℓ₀ b bt hVt hbt x₀ k := hcrit
    _ ≤ Λ_PDP * Real.sqrt (b (pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b
        (isClosed_range_of_proj hP) hbV x₀ - x₀) _) :=
        mul_le_mul_of_nonneg_left
          (pdpInitLowerEst_le_sqrt_bilin hP Vt ℓ₀ hb hbV bt hVt hbt x₀ k) hΛ

end ErrorBounds

end ErrorEstimateAndTermination

end Papers.arxiv_2012_01848
