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

public import Papers.arxiv_2012_01848.ModifiedPPCG
public import Papers.arxiv_2012_01848.QuotientConvergence

/-!
# Primal-Dual Projection Algorithm for PDE-Constrained Optimal Control

Infinite-dimensional Banach/Hilbert-space formalization of Section 5.2 (`alg:PDPOC` and
`pro:cond_optctrl`, lines 956–1167) of Schiela, Stöcklein, and Weiser, *A primal dual projection
algorithm for efficient constraint preconditioning* (`arXiv:2012.01848`):

1. **Primal projection and adjoint multiplier representation (lines 960–1025)**:
   `Papers.arxiv_2012_01848.ocPrimalProj`, `Papers.arxiv_2012_01848.ocPrimalProj_idem`,
   `Papers.arxiv_2012_01848.range_ocPrimalProj_eq_ker`,
   `Papers.arxiv_2012_01848.ker_ocPrimalProj_eq_prod` (`W = Y × {0}`),
   `Papers.arxiv_2012_01848.subspace_assumption_oc` (`W ⊔ \tilde V = ⊤`),
   `Papers.arxiv_2012_01848.ocAdjointMultiplier`,
   `Papers.arxiv_2012_01848.dualProj_ocPrimalProj_eq` (`λ = (A^* p, -B^* p) = -(q'_y, B^* p)`),
   singleton coset slices `Papers.arxiv_2012_01848.ocQuotientSlice_eq_singleton`, and the Hilbert
   product quotient surrogate metric `Papers.arxiv_2012_01848.quotientSurrogateForm_oc_apply`.
2. **Algorithm 5 (`\label{alg:PDPOC}`, lines 1064–1108)**:
   Both general inexact iterations `Papers.arxiv_2012_01848.pdpOCInexactStep` /
   `Papers.arxiv_2012_01848.pdpOCInexactSeq` and exact iterations
   `Papers.arxiv_2012_01848.pdpOCStep` / `Papers.arxiv_2012_01848.pdpOCSeq`, proving:
   - `Papers.arxiv_2012_01848.pdpOCInexactSeq_residual_eq` (Remark line 1104: exact residual
     invariant `r_k = H z_k - s` for arbitrary inexact inner steps);
   - `Papers.arxiv_2012_01848.pdpOCExact_invariants` (Remark line 1106: `r_{k,p} = 0`, exact
     `A⁻¹ B δu_H`, and `r'_{k,y} = 0`);
   - `Papers.arxiv_2012_01848.pdpOCSeq_equiv_pdpSeq` (exact identification with Section 3
     `Papers.arxiv_2012_01848.pdpSeq` via `WithLp 2 (Y × U)`).
3. **Condition number estimates (`\label{pro:cond_optctrl}`, lines 1114–1167) and linear
   convergence**:
   `Papers.arxiv_2012_01848.ocMBilin_ker_surrogate_bounds_norm` (`(1 + ν⁻¹ ‖S‖²)(1 + ν⁻¹ ‖St‖²)`),
   `Papers.arxiv_2012_01848.ocMBilin_ker_surrogate_bounds_rel` (`(1 + ε/√ν + ε²/ν)²`),
   `Papers.arxiv_2012_01848.pdpOC_linear_convergence`, and
   `Papers.arxiv_2012_01848.pdpOC_nu_robust_convergence`.

## Main declarations

- `Papers.arxiv_2012_01848.ocPrimalProj` (`_def`, `_apply`, `_idem`),
  `Papers.arxiv_2012_01848.range_ocPrimalProj_eq_ker`,
  `Papers.arxiv_2012_01848.mem_ker_ocPrimalProj_iff`,
  `Papers.arxiv_2012_01848.ker_ocPrimalProj_eq_prod`,
  `Papers.arxiv_2012_01848.subspace_assumption_oc`,
  `Papers.arxiv_2012_01848.id_sub_ocPrimalProj_precomp_apply`,
  `Papers.arxiv_2012_01848.ocAdjointMultiplier` (`_def`),
  `Papers.arxiv_2012_01848.dualEvalAdjoint_ocAdjointMultiplier`,
  `Papers.arxiv_2012_01848.dualProj_ocPrimalProj_eq`,
  `Papers.arxiv_2012_01848.ocQuotientSlice_eq_singleton`,
  `Papers.arxiv_2012_01848.ocPrimalProjL2` (`_def`, `_apply`, `_idem`),
  `Papers.arxiv_2012_01848.ocConstraintL2` (`_def`, `_apply`),
  `Papers.arxiv_2012_01848.ocMBilinL2` (`_def`, `_apply`),
  `Papers.arxiv_2012_01848.quotientSurrogateForm_oc_apply`.
- `Papers.arxiv_2012_01848.pdpOCInexactStep` (`_def`),
  `Papers.arxiv_2012_01848.pdpOCInexactSeq` (`_zero`, `_succ`),
  `Papers.arxiv_2012_01848.pdpOCInexactSeq_residual_eq`,
  `Papers.arxiv_2012_01848.pdpOCExactInc` (`_def`),
  `Papers.arxiv_2012_01848.pdpOCStep` (`_def`),
  `Papers.arxiv_2012_01848.pdpOCSeq` (`_def`, `_zero`, `_succ`),
  `Papers.arxiv_2012_01848.pdpOCIterate` (`_def`, `_zero`, `_succ`),
  `Papers.arxiv_2012_01848.pdpOCAdjoint` (`_def`),
  `Papers.arxiv_2012_01848.pdpOCResidualX` (`_def`),
  `Papers.arxiv_2012_01848.pdpOCResidualP` (`_def`),
  `Papers.arxiv_2012_01848.pdpOCPrimalDir` (`_def`),
  `Papers.arxiv_2012_01848.pdpOCLineStep` (`_def`),
  `Papers.arxiv_2012_01848.pdpOCExact_invariants`,
  `Papers.arxiv_2012_01848.pdpOCSeq_equiv_pdpSeq`.
- `Papers.arxiv_2012_01848.ocMBilin_ker_surrogate_bounds_norm`,
  `Papers.arxiv_2012_01848.ocMBilin_ker_surrogate_bounds_rel`,
  `Papers.arxiv_2012_01848.pdpOC_linear_convergence`,
  `Papers.arxiv_2012_01848.pdpOC_nu_robust_convergence`.

## Source correspondence

Read against `paper_arxiv.tex`, Section 5.2 (lines 956–1167):
- `\label{projection}`, `(I - P)^*`, `W = Y × {0}`, and quotient metric (lines 974–1025):
  `Papers.arxiv_2012_01848.ocPrimalProj*`,
  `Papers.arxiv_2012_01848.subspace_assumption_oc`,
  `Papers.arxiv_2012_01848.dualProj_ocPrimalProj_eq`,
  `Papers.arxiv_2012_01848.quotientSurrogateForm_oc_apply`.
- `\label{eq:stepOC}`, and Remarks (lines 1040–1108):
  `Papers.arxiv_2012_01848.pdpOCInexactSeq_residual_eq`,
  `Papers.arxiv_2012_01848.pdpOCExact_invariants`,
  `Papers.arxiv_2012_01848.pdpOCSeq_equiv_pdpSeq`.
- `\label{eq:Mest}`, `\label{eq:relerror2}` (lines 1114–1167):
  `Papers.arxiv_2012_01848.ocMBilin_ker_surrogate_bounds_norm`,
  `Papers.arxiv_2012_01848.ocMBilin_ker_surrogate_bounds_rel`,
  `Papers.arxiv_2012_01848.pdpOC_linear_convergence`,
  `Papers.arxiv_2012_01848.pdpOC_nu_robust_convergence`.

## Formalization Notes

- Lines 1019, 1023, and 1163 omit the regularization weight `ν` (and line 1163 writes `‖u‖_G²` for
  `‖u‖_U²`), repaired consistently with Erratum 1 (`ocMBilin gForm ν`); the bound of
  `pro:cond_optctrl` holds verbatim for `ocMBilin gForm ν`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2012_01848

open Optimization
open ContinuousLinearMap (fst snd inl inr)

/-! ### Primal Projection, Subspace Assumption, and Adjoint Multiplier (Lines 960–1025) -/

section PrimalProjectionAndAdjoint

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Non-orthogonal primal projection `P (y, u) = (S u, u)` (`eq:projection`, lines 975–983). -/
noncomputable def ocPrimalProj (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    (Y × U) →L[ℝ] (Y × U) :=
  ((controlToState A B).comp (snd ℝ Y U)).prod (snd ℝ Y U)

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocPrimalProj`. -/
theorem ocPrimalProj_def (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    ocPrimalProj A B = ((controlToState A B).comp (snd ℝ Y U)).prod (snd ℝ Y U) := rfl

/-- Pointwise evaluation `ocPrimalProj A B (y, u) = (S u, u)`. -/
@[simp, grind =] theorem ocPrimalProj_apply (A : Y ≃L[ℝ] StrongDual ℝ P)
    (B : U →L[ℝ] StrongDual ℝ P) (x : Y × U) :
    ocPrimalProj A B x = (controlToState A B x.2, x.2) := rfl

/-- Idempotency `P ∘ P = P` of `Papers.arxiv_2012_01848.ocPrimalProj`. -/
theorem ocPrimalProj_idem (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    (ocPrimalProj A B).comp (ocPrimalProj A B) = ocPrimalProj A B := by
  ext x <;> rfl

/-- Range characterization `range P = ker (ocConstraint A B)` (`V = {(S u, u)}`). -/
theorem range_ocPrimalProj_eq_ker (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    LinearMap.range (ocPrimalProj A B).toLinearMap =
      LinearMap.ker (ocConstraint A B).toLinearMap := by
  ext x
  rw [LinearMap.mem_range, mem_ker_ocConstraint_iff]
  constructor
  · rintro ⟨w, rfl⟩; rfl
  · intro hx; exact ⟨x, Prod.ext hx.symm rfl⟩

/-- Kernel membership `x ∈ ker P ↔ x.2 = 0` (`W = Y × {0}`, line 991). -/
theorem mem_ker_ocPrimalProj_iff (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (x : Y × U) : x ∈ LinearMap.ker (ocPrimalProj A B).toLinearMap ↔ x.2 = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ocPrimalProj_apply, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h, map_zero], h⟩⟩

/-- Submodule identity `ker P = Y × {0}` (line 991). -/
theorem ker_ocPrimalProj_eq_prod (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    LinearMap.ker (ocPrimalProj A B).toLinearMap =
      (⊤ : Submodule ℝ Y).prod (⊥ : Submodule ℝ U) := by
  ext x
  rw [mem_ker_ocPrimalProj_iff]
  simp only [Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and]

/-- **Subspace assumption (`as:subspace`, lines 993–996)**: `W + Ṽ = Y × U` and `V ≤ W + Ṽ`. -/
theorem subspace_assumption_oc (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    LinearMap.ker (ocPrimalProj A B).toLinearMap ⊔
        LinearMap.ker (ocConstraint At B).toLinearMap = ⊤ ∧
      LinearMap.range (ocPrimalProj A B).toLinearMap ≤
        LinearMap.ker (ocPrimalProj A B).toLinearMap ⊔
          LinearMap.ker (ocConstraint At B).toLinearMap := by
  have htop : LinearMap.ker (ocPrimalProj A B).toLinearMap ⊔
      LinearMap.ker (ocConstraint At B).toLinearMap = ⊤ := by
    rw [eq_top_iff]; rintro ⟨y, u⟩ _
    have hW : (y - controlToState At B u, (0 : U)) ∈
        LinearMap.ker (ocPrimalProj A B).toLinearMap :=
      (mem_ker_ocPrimalProj_iff A B _).mpr rfl
    have hVt : (controlToState At B u, u) ∈ LinearMap.ker (ocConstraint At B).toLinearMap :=
      (mem_ker_ocConstraint_iff At B _).mpr rfl
    have hsplit : (y, u) = (y - controlToState At B u, (0 : U)) + (controlToState At B u, u) :=
      Prod.ext (sub_add_cancel _ _).symm (zero_add u).symm
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hW) (Submodule.mem_sup_right hVt)
  exact ⟨htop, htop ▸ le_top⟩

/-- Explicit block transpose `(I - P)^* φ` sending `(y, u) ↦ φ_Y y - φ_Y (S u)` (line 984). -/
theorem id_sub_ocPrimalProj_precomp_apply (A : Y ≃L[ℝ] StrongDual ℝ P)
    (B : U →L[ℝ] StrongDual ℝ P) (φ : StrongDual ℝ (Y × U)) (x : Y × U) :
    ((ContinuousLinearMap.id ℝ (Y × U) - ocPrimalProj A B).precomp ℝ φ) x =
      φ (x.1, 0) - φ (controlToState A B x.2, 0) := by
  rw [ContinuousLinearMap.precomp_apply]
  change φ (x - ocPrimalProj A B x) = _
  rw [ocPrimalProj_apply]
  have hsplit : x - (controlToState A B x.2, x.2) =
      (x.1, (0 : U)) - (controlToState A B x.2, (0 : U)) := by ext <;> simp
  rw [hsplit, map_sub]

/-- Adjoint state `p = -(A^*)⁻¹ q'_y` solving `A^* p = -q'_y` (`computationAdjoint`, line 1001). -/
noncomputable def ocAdjointMultiplier (A : Y ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (φ : StrongDual ℝ (Y × U)) : P :=
  -(dualEvalAdjointEquiv A hPRefl).symm (ocDualPrimalY φ)

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocAdjointMultiplier`. -/
theorem ocAdjointMultiplier_def (A : Y ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (φ : StrongDual ℝ (Y × U)) :
    ocAdjointMultiplier A hPRefl φ = -(dualEvalAdjointEquiv A hPRefl).symm (ocDualPrimalY φ) := rfl

/-- Adjoint PDE equation `A^* p = -φ_Y` (`computationAdjoint`, line 1001). -/
theorem dualEvalAdjoint_ocAdjointMultiplier (A : Y ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (φ : StrongDual ℝ (Y × U)) :
    dualEvalAdjoint A.toContinuousLinearMap (ocAdjointMultiplier A hPRefl φ) =
      -ocDualPrimalY φ := by
  rw [ocAdjointMultiplier, map_neg, ← dualEvalAdjointEquiv_apply A hPRefl,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **Dual projection multiplier representation (lines 998–1013)**:
`λ(φ) = P^* φ - φ = (A^* p, -B^* p) = -(φ_Y, B^* p)` where `p = ocAdjointMultiplier A φ`. -/
theorem dualProj_ocPrimalProj_eq (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (φ : StrongDual ℝ (Y × U)) :
    let p := ocAdjointMultiplier A hPRefl φ
    dualProj (ocPrimalProj A B) φ =
        (dualEvalAdjoint A.toContinuousLinearMap p).coprod (-dualEvalAdjoint B p) ∧
      dualProj (ocPrimalProj A B) φ = (-(ocDualPrimalY φ)).coprod (-dualEvalAdjoint B p) := by
  dsimp only
  set p := ocAdjointMultiplier A hPRefl φ
  have h1 : dualProj (ocPrimalProj A B) φ =
      (-(ocDualPrimalY φ)).coprod (-dualEvalAdjoint B p) := by
    refine ContinuousLinearMap.ext fun ⟨y, u⟩ ↦ ?_
    simp only [dualProj_apply, ocPrimalProj_apply, ContinuousLinearMap.coprod_apply,
      neg_apply, ocDualPrimalY_apply, dualEvalAdjoint_apply]
    have hsplit_yu : (y, u) = (y, (0 : U)) + ((0 : Y), u) := by ext <;> simp
    have hsplit_Su : (controlToState A B u, u) =
        (controlToState A B u, (0 : U)) + ((0 : Y), u) := by ext <;> simp
    have hBp : B u p = -φ (controlToState A B u, 0) := by
      have hp := DFunLike.congr_fun (dualEvalAdjoint_ocAdjointMultiplier A hPRefl φ)
        (controlToState A B u)
      rwa [dualEvalAdjoint_apply, ContinuousLinearEquiv.coe_coe, controlToState_apply,
        A.apply_symm_apply, neg_apply, ocDualPrimalY_apply] at hp
    conv_lhs => rw [hsplit_yu, hsplit_Su, map_add, map_add]
    linarith
  exact ⟨by rw [h1, dualEvalAdjoint_ocAdjointMultiplier], h1⟩

/-- Singleton coset slice characterization (line 1016): `[x]_W ∩ Ṽ = {(S̃ u, u)}`. -/
theorem ocQuotientSlice_eq_singleton (A At : Y ≃L[ℝ] StrongDual ℝ P)
    (B : U →L[ℝ] StrongDual ℝ P) (x : Y × U) :
    {w : Y × U | w ∈ LinearMap.ker (ocConstraint At B).toLinearMap ∧
        w - x ∈ LinearMap.ker (ocPrimalProj A B).toLinearMap} =
      {(controlToState At B x.2, x.2)} := by
  ext ⟨y, u⟩
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_ker_ocConstraint_iff,
    mem_ker_ocPrimalProj_iff, Prod.snd_sub, sub_eq_zero, Prod.ext_iff]
  dsimp only
  exact ⟨fun ⟨hy, hu⟩ ↦ ⟨by rw [hy, hu], hu⟩, fun ⟨hy, hu⟩ ↦ ⟨by rw [hy, hu], hu⟩⟩

end PrimalProjectionAndAdjoint

section HilbertProductLift

variable {Y U P : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `WithLp 2 (Y × U)` lift of `ocPrimalProj A B`. -/
noncomputable def ocPrimalProjL2 (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    WithLp 2 (Y × U) →L[ℝ] WithLp 2 (Y × U) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).symm.toContinuousLinearMap.comp
    ((ocPrimalProj A B).comp (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).toContinuousLinearMap)

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocPrimalProjL2`. -/
theorem ocPrimalProjL2_def (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    ocPrimalProjL2 A B =
      (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).symm.toContinuousLinearMap.comp
        ((ocPrimalProj A B).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).toContinuousLinearMap) :=
  rfl

/-- `WithLp 2 (Y × U)` lift of `ocConstraint A B`. -/
noncomputable def ocConstraintL2 (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    WithLp 2 (Y × U) →L[ℝ] StrongDual ℝ P :=
  (ocConstraint A B).comp (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).toContinuousLinearMap

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocConstraintL2`. -/
theorem ocConstraintL2_def (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    ocConstraintL2 A B =
      (ocConstraint A B).comp (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).toContinuousLinearMap :=
  rfl

/-- `WithLp 2 (Y × U)` lift of `ocMBilin gForm ν`. -/
noncomputable def ocMBilinL2 (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) :
    WithLp 2 (Y × U) →L[ℝ] WithLp 2 (Y × U) →L[ℝ] ℝ :=
  (ocMBilin gForm ν).bilinearComp
    (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).toContinuousLinearMap
    (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).toContinuousLinearMap

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocMBilinL2`. -/
theorem ocMBilinL2_def (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) :
    ocMBilinL2 (U := U) gForm ν = (ocMBilin gForm ν).bilinearComp
      (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).toContinuousLinearMap
      (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).toContinuousLinearMap := rfl

@[simp, grind =] theorem ocPrimalProjL2_apply (A : Y ≃L[ℝ] StrongDual ℝ P)
    (B : U →L[ℝ] StrongDual ℝ P) (x : WithLp 2 (Y × U)) :
    ocPrimalProjL2 A B x = WithLp.toLp 2 (controlToState A B x.snd, x.snd) := rfl

@[simp, grind =] theorem ocConstraintL2_apply (A : Y ≃L[ℝ] StrongDual ℝ P)
    (B : U →L[ℝ] StrongDual ℝ P) (x : WithLp 2 (Y × U)) :
    ocConstraintL2 A B x = A x.fst - B x.snd := rfl

@[simp, grind =] theorem ocMBilinL2_apply (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ)
    (x v : WithLp 2 (Y × U)) :
    ocMBilinL2 gForm ν x v = gForm x.fst v.fst + ν * ⟪x.snd, v.snd⟫_ℝ := rfl

/-- Idempotency `ocPrimalProjL2 A B ∘ ocPrimalProjL2 A B = ocPrimalProjL2 A B`. -/
theorem ocPrimalProjL2_idem (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    (ocPrimalProjL2 A B).comp (ocPrimalProjL2 A B) = ocPrimalProjL2 A B := by
  ext x
  simp

/-- Range characterization `range (ocPrimalProjL2 A B) = ker (ocConstraintL2 A B)`. -/
theorem range_ocPrimalProjL2_eq_ker (A : Y ≃L[ℝ] StrongDual ℝ P)
    (B : U →L[ℝ] StrongDual ℝ P) :
    LinearMap.range (ocPrimalProjL2 A B).toLinearMap =
      LinearMap.ker (ocConstraintL2 A B).toLinearMap := by
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, ocConstraintL2_apply, sub_eq_zero, ← A.eq_symm_apply]
  constructor
  · rintro ⟨w, rfl⟩; rfl
  · intro hx; exact ⟨x, WithLp.ofLp_injective 2 (Prod.ext hx.symm rfl)⟩

/-- Subspace assumption `ker P_L2 ⊔ ker C_L2 = ⊤` and `range P_L2 ≤ ker P_L2 ⊔ ker C_L2`. -/
theorem subspace_assumption_ocL2 (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    LinearMap.ker (ocPrimalProjL2 A B).toLinearMap ⊔
        LinearMap.ker (ocConstraintL2 At B).toLinearMap = ⊤ ∧
      LinearMap.range (ocPrimalProjL2 A B).toLinearMap ≤
        LinearMap.ker (ocPrimalProjL2 A B).toLinearMap ⊔
          LinearMap.ker (ocConstraintL2 At B).toLinearMap := by
  have htop : LinearMap.ker (ocPrimalProjL2 A B).toLinearMap ⊔
      LinearMap.ker (ocConstraintL2 At B).toLinearMap = ⊤ := by
    rw [eq_top_iff]; intro x _
    let w : WithLp 2 (Y × U) := WithLp.toLp 2 (x.fst - controlToState At B x.snd, (0 : U))
    let vt : WithLp 2 (Y × U) := WithLp.toLp 2 (controlToState At B x.snd, x.snd)
    have hW : w ∈ LinearMap.ker (ocPrimalProjL2 A B).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ocPrimalProjL2_apply]
      exact WithLp.ofLp_injective 2 (Prod.ext (by simp [w]) rfl)
    have hVt : vt ∈ LinearMap.ker (ocConstraintL2 At B).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ocConstraintL2_apply]
      simp [vt, controlToState_apply]
    have hsplit : x = w + vt :=
      WithLp.ofLp_injective 2 (Prod.ext (sub_add_cancel _ _).symm (zero_add _).symm)
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hW) (Submodule.mem_sup_right hVt)
  exact ⟨htop, htop ▸ le_top⟩

/-- Coercivity of `ocMBilinL2` on `ker (ocConstraintL2 A B)`. -/
theorem isCoercive_ocMBilinL2_ker (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν : ℝ} (hν : 0 < ν) :
    IsCoercive ((ocMBilinL2 gForm ν).bilinearComp
      (LinearMap.ker (ocConstraintL2 A B).toLinearMap).subtypeL
      (LinearMap.ker (ocConstraintL2 A B).toLinearMap).subtypeL) := by
  have hKpos : 0 < ‖controlToState A B‖ ^ 2 + 1 := by positivity
  refine ⟨ν / (‖controlToState A B‖ ^ 2 + 1), div_pos hν hKpos, fun x ↦ ?_⟩
  have hfst : x.1.fst = controlToState A B x.1.snd := by
    have hx := x.2
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ocConstraintL2_apply, sub_eq_zero] at hx
    rw [controlToState_apply]
    exact (A.eq_symm_apply).mpr hx
  have hnorm_sq : ‖x‖ ^ 2 ≤ (‖controlToState A B‖ ^ 2 + 1) * ‖x.1.snd‖ ^ 2 := by
    have hnorm : ‖x.1‖ ^ 2 = ‖x.1.fst‖ ^ 2 + ‖x.1.snd‖ ^ 2 := by
      simpa using WithLp.prod_norm_sq_eq_of_L2 x.1
    change ‖x.1‖ ^ 2 ≤ _
    rw [hnorm, hfst]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ((controlToState A B).le_opNorm x.1.snd) 2]
  rw [← real_inner_self_eq_norm_sq x.1.snd] at hnorm_sq
  have hlow : ν / (‖controlToState A B‖ ^ 2 + 1) * ‖x‖ * ‖x‖ ≤ ν * ⟪x.1.snd, x.1.snd⟫_ℝ := by
    rw [mul_assoc, ← sq, div_mul_eq_mul_div, div_le_iff₀ hKpos]
    nlinarith
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, ocMBilinL2_apply] using hlow.trans (le_add_of_nonneg_left (hg_psd _))

/-- Exact evaluation of the quotient surrogate metric on `WithLp 2 (Y × U) ⧸ ker P` (lines
1019–1024, with regularization weight `ν > 0` restored per Erratum 1). -/
theorem quotientSurrogateForm_oc_apply [CompleteSpace Y] [CompleteSpace U]
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) {gForm : Y →L[ℝ] Y →L[ℝ] ℝ}
    (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν : ℝ} (hν : 0 < ν) (x : WithLp 2 (Y × U)) :
    let W := LinearMap.ker (ocPrimalProjL2 A B).toLinearMap
    let Vt := LinearMap.ker (ocConstraintL2 At B).toLinearMap
    let hW := ContinuousLinearMap.isClosed_ker (ocPrimalProjL2 A B)
    let hVt := ContinuousLinearMap.isClosed_ker (ocConstraintL2 At B)
    let hspan := (subspace_assumption_ocL2 A At B).1
    let hbt := isCoercive_ocMBilinL2_ker At B hg_psd hν
    quotientSurrogateForm W Vt (ocMBilinL2 gForm ν) hW hVt hspan hbt (W.mkQ x) (W.mkQ x) =
      gForm (controlToState At B x.snd) (controlToState At B x.snd) + ν * ⟪x.snd, x.snd⟫_ℝ := by
  dsimp only
  set W := LinearMap.ker (ocPrimalProjL2 A B).toLinearMap
  set Vt := LinearMap.ker (ocConstraintL2 At B).toLinearMap
  have hW := ContinuousLinearMap.isClosed_ker (ocPrimalProjL2 A B)
  have hVt := ContinuousLinearMap.isClosed_ker (ocConstraintL2 At B)
  have hspan := (subspace_assumption_ocL2 A At B).1
  have hbt := isCoercive_ocMBilinL2_ker At B hg_psd hν
  have hbt_symm : ∀ u v : WithLp 2 (Y × U), ocMBilinL2 gForm ν u v = ocMBilinL2 gForm ν v u :=
    fun u v ↦ by simp only [ocMBilinL2_apply, hg_symm u.fst v.fst, real_inner_comm u.snd v.snd]
  let rep : WithLp 2 (Y × U) := WithLp.toLp 2 (controlToState At B x.snd, x.snd)
  have hrep_slice : rep ∈ quotientSlice W Vt x := by
    rw [mem_quotientSlice_iff]
    refine ⟨?_, ?_⟩
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ocConstraintL2_apply]
      simp [rep, controlToState_apply]
    · rw [← sub_eq_zero, ← map_sub, W.mkQ_apply, Submodule.Quotient.mk_eq_zero W,
        LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, ocPrimalProjL2_apply,
        ocPrimalProjL2_apply]
      exact WithLp.ofLp_injective 2 (Prod.ext (by simp [rep]) (by simp [rep]))
  have hslice_eq : ∀ w ∈ quotientSlice W Vt x, w = rep := by
    intro w hw
    rw [mem_quotientSlice_iff] at hw
    have hw_fst : w.fst = controlToState At B w.snd := by
      have hw' := hw.1
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ocConstraintL2_apply, sub_eq_zero] at hw'
      rw [controlToState_apply]
      exact (At.eq_symm_apply).mpr hw'
    have hdiff : w - x ∈ W := (Submodule.Quotient.mk_eq_zero W).mp (by
      rw [← W.mkQ_apply, map_sub, hw.2, sub_self])
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ocPrimalProjL2_apply] at hdiff
    have hsnd : w.snd = x.snd := by
      have h0 := congrArg (fun z : WithLp 2 (Y × U) ↦ z.snd) hdiff
      simpa using sub_eq_zero.mp h0
    exact WithLp.ofLp_injective 2
      (Prod.ext (by change w.fst = rep.fst; rw [hw_fst, hsnd]; rfl) hsnd)
  rw [quotientSurrogateForm_self_eq_sInf W Vt hbt_symm hW hVt hspan hbt x]
  have himg : (fun w : WithLp 2 (Y × U) ↦ ocMBilinL2 gForm ν w w) '' quotientSlice W Vt x =
      {ocMBilinL2 gForm ν rep rep} := by
    ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [hslice_eq w hw]
    · rintro rfl; exact ⟨rep, hrep_slice, rfl⟩
  rw [himg, csInf_singleton]
  rfl

end HilbertProductLift

/-! ### Algorithm 5 (`alg:PDPOC`), Inexact Residual Invariance, and Equivalence (Lines 1064–1108)
-/

section AlgorithmPDPOC

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- One outer iteration of Algorithm 5 (`alg:PDPOC`, lines 6, 7, 10–14) accepting arbitrary
(possibly inexact) inner solver increments `(δp_A, δz_H, δy_A)`. -/
noncomputable def pdpOCInexactStep
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ)
    (inc : P × ((Y × U) × P) × Y)
    (st : ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P) :
    ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P :=
  let x := st.1.1
  let p := st.1.2
  let r_x := st.2.1
  let r_p := st.2.2
  let δp_A := inc.1
  let δz_H := inc.2.1
  let δy_A := inc.2.2
  let p' := p + δp_A
  let r'_x := r_x + dualEvalAdjoint (ocConstraint A B) δp_A
  let δx : Y × U := (δy_A + δz_H.1.1, δz_H.1.2)
  let ω := if ocMBilin gForm ν δx δx = 0 then 0 else -(r'_x δx) / ocMBilin gForm ν δx δx
  let x' := x + ω • δx
  let r''_x := r'_x + ω • ocMBilin gForm ν δx
  let r'_p := r_p + ω • ocConstraint A B δx
  ((x', p'), r''_x, r'_p)

/-- Unfolding lemma for `Papers.arxiv_2012_01848.pdpOCInexactStep`. -/
theorem pdpOCInexactStep_def
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ)
    (inc : P × ((Y × U) × P) × Y)
    (st : ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P) :
    pdpOCInexactStep A B gForm ν inc st =
      let x := st.1.1
      let p := st.1.2
      let r_x := st.2.1
      let r_p := st.2.2
      let δp_A := inc.1
      let δz_H := inc.2.1
      let δy_A := inc.2.2
      let p' := p + δp_A
      let r'_x := r_x + dualEvalAdjoint (ocConstraint A B) δp_A
      let δx : Y × U := (δy_A + δz_H.1.1, δz_H.1.2)
      let ω := if ocMBilin gForm ν δx δx = 0 then 0 else -(r'_x δx) / ocMBilin gForm ν δx δx
      let x' := x + ω • δx
      let r''_x := r'_x + ω • ocMBilin gForm ν δx
      let r'_p := r_p + ω • ocConstraint A B δx
      ((x', p'), r''_x, r'_p) := rfl

/-- Iterated inexact Algorithm 5 (`alg:PDPOC`) state sequence `k ↦ ((x_k, p_k), r_{k,x}, r_{k,p})`.
-/
noncomputable def pdpOCInexactSeq
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (s_x : StrongDual ℝ (Y × U))
    (incFn : ℕ → ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P →
      P × ((Y × U) × P) × Y)
    (x₀ : Y × U) (p₀ : P) : ℕ → ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P
  | 0 =>
    let r₀_x := (ocMy gForm x₀.1).coprod (ocMu ν x₀.2) +
      dualEvalAdjoint (ocConstraint A B) p₀ - s_x
    let r₀_p := ocConstraint A B x₀
    ((x₀, p₀), r₀_x, r₀_p)
  | k + 1 =>
    let st := pdpOCInexactSeq A B gForm ν s_x incFn x₀ p₀ k
    pdpOCInexactStep A B gForm ν (incFn k st) st

/-- Initial state (`k = 0`) of `Papers.arxiv_2012_01848.pdpOCInexactSeq`. -/
@[simp, grind =] theorem pdpOCInexactSeq_zero
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (s_x : StrongDual ℝ (Y × U))
    (incFn : ℕ → ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P →
      P × ((Y × U) × P) × Y)
    (x₀ : Y × U) (p₀ : P) :
    pdpOCInexactSeq A B gForm ν s_x incFn x₀ p₀ 0 =
      ((x₀, p₀), (ocMy gForm x₀.1).coprod (ocMu ν x₀.2) +
        dualEvalAdjoint (ocConstraint A B) p₀ - s_x, ocConstraint A B x₀) := rfl

/-- Step recursion (`k + 1`) of `Papers.arxiv_2012_01848.pdpOCInexactSeq`. -/
@[simp, grind =] theorem pdpOCInexactSeq_succ
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (s_x : StrongDual ℝ (Y × U))
    (incFn : ℕ → ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P →
      P × ((Y × U) × P) × Y)
    (x₀ : Y × U) (p₀ : P) (k : ℕ) :
    pdpOCInexactSeq A B gForm ν s_x incFn x₀ p₀ (k + 1) =
      let st := pdpOCInexactSeq A B gForm ν s_x incFn x₀ p₀ k
      pdpOCInexactStep A B gForm ν (incFn k st) st := rfl

/-- **Inexact residual-correction invariant (Remark line 1104)**: regardless of inexactness in the
inner solves `incFn` at lines 5, 8, and 9 of Algorithm 5 (`alg:PDPOC`), the recursively updated
residual `(r_{k,x}, r_{k,p})` equals `H (x_k, p_k) - (s_x, 0)` identically for every `k : ℕ`. -/
theorem pdpOCInexactSeq_residual_eq
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (s_x : StrongDual ℝ (Y × U))
    (incFn : ℕ → ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P →
      P × ((Y × U) × P) × Y)
    (x₀ : Y × U) (p₀ : P) (k : ℕ) :
    let st := pdpOCInexactSeq A B gForm ν s_x incFn x₀ p₀ k
    st.2.1.coprod st.2.2 = ocSaddleOp A B gForm ν st.1 - s_x.coprod (0 : StrongDual ℝ P) := by
  induction k with
  | zero =>
    refine ContinuousLinearMap.ext fun ⟨⟨vy, vu⟩, vp⟩ ↦ ?_
    simp only [pdpOCInexactSeq, ContinuousLinearMap.coprod_apply, sub_apply,
      add_apply, ocMy_apply, ocMu_apply, dualEvalAdjoint_apply,
      ocConstraint_apply, ocSaddleOp_apply, ocMBilin_apply, zero_apply]
    ring
  | succ k ih =>
    change _ = _ at ih
    dsimp only [pdpOCInexactSeq, pdpOCInexactStep]
    refine ContinuousLinearMap.ext fun ⟨⟨vy, vu⟩, vp⟩ ↦ ?_
    have hprev := DFunLike.congr_fun ih ((vy, vu), vp)
    simp only [ContinuousLinearMap.coprod_apply, sub_apply,
      add_apply, smul_apply, smul_eq_mul,
      ocSaddleOp_apply, ocMBilin_apply, ocConstraint_apply, dualEvalAdjoint_apply,
      zero_apply, map_add, map_smul] at hprev ⊢
    linarith

variable [CompleteSpace U]

/-- Exact inner solver increments `(δp_A, δz_H, δy_A)` for lines 5, 8, and 9 of Algorithm 5. -/
noncomputable def pdpOCExactInc
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    {ν : ℝ} (hν : 0 < ν) (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (st : ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P) :
    P × ((Y × U) × P) × Y :=
  let r_x := st.2.1
  let r_p := st.2.2
  let δp_A := -(dualEvalAdjointEquiv A hPRefl).symm (ocDualPrimalY r_x)
  let r'_x := r_x + dualEvalAdjoint (ocConstraint A B) δp_A
  let δz_H := (ocSaddleEquiv At B hg_psd hν hPRefl).symm ((-r'_x).coprod (0 : StrongDual ℝ P))
  let δy_A := A.symm (-(r_p + ocConstraint A B δz_H.1))
  (δp_A, δz_H, δy_A)

/-- Unfolding lemma for `Papers.arxiv_2012_01848.pdpOCExactInc`. -/
theorem pdpOCExactInc_def
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    {ν : ℝ} (hν : 0 < ν) (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (st : ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P) :
    pdpOCExactInc A At B gForm hg_psd hν hPRefl st =
      let r_x := st.2.1
      let r_p := st.2.2
      let δp_A := -(dualEvalAdjointEquiv A hPRefl).symm (ocDualPrimalY r_x)
      let r'_x := r_x + dualEvalAdjoint (ocConstraint A B) δp_A
      let δz_H := (ocSaddleEquiv At B hg_psd hν hPRefl).symm
        ((-r'_x).coprod (0 : StrongDual ℝ P))
      let δy_A := A.symm (-(r_p + ocConstraint A B δz_H.1))
      (δp_A, δz_H, δy_A) := rfl

/-- One exact step of Algorithm 5 (`alg:PDPOC`). -/
noncomputable def pdpOCStep
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    {ν : ℝ} (hν : 0 < ν) (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (st : ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P) :
    ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P :=
  pdpOCInexactStep A B gForm ν (pdpOCExactInc A At B gForm hg_psd hν hPRefl st) st

/-- Unfolding lemma for `Papers.arxiv_2012_01848.pdpOCStep`. -/
theorem pdpOCStep_def
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    {ν : ℝ} (hν : 0 < ν) (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (st : ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P) :
    pdpOCStep A At B gForm hg_psd hν hPRefl st =
      pdpOCInexactStep A B gForm ν (pdpOCExactInc A At B gForm hg_psd hν hPRefl st) st := rfl

/-- Exact Algorithm 5 (`alg:PDPOC`) state sequence starting at `((x₀, p₀), r₀)`. -/
noncomputable def pdpOCSeq
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    {ν : ℝ} (hν : 0 < ν) (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (s_x : StrongDual ℝ (Y × U)) (x₀ : Y × U) (p₀ : P) :
    ℕ → ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P :=
  pdpOCInexactSeq A B gForm ν s_x (fun _ st ↦ pdpOCExactInc A At B gForm hg_psd hν hPRefl st) x₀ p₀

/-- Unfolding lemma for `Papers.arxiv_2012_01848.pdpOCSeq`. -/
theorem pdpOCSeq_def
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    {ν : ℝ} (hν : 0 < ν) (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (s_x : StrongDual ℝ (Y × U)) (x₀ : Y × U) (p₀ : P) :
    pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ =
      pdpOCInexactSeq A B gForm ν s_x
        (fun _ st ↦ pdpOCExactInc A At B gForm hg_psd hν hPRefl st) x₀ p₀ := rfl

/-- Initial state (`k = 0`) of `Papers.arxiv_2012_01848.pdpOCSeq`. -/
@[simp, grind =] theorem pdpOCSeq_zero
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    {ν : ℝ} (hν : 0 < ν) (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (s_x : StrongDual ℝ (Y × U)) (x₀ : Y × U) (p₀ : P) :
    pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ 0 =
      ((x₀, p₀), (ocMy gForm x₀.1).coprod (ocMu ν x₀.2) +
        dualEvalAdjoint (ocConstraint A B) p₀ - s_x, ocConstraint A B x₀) := rfl

/-- Step recursion (`k + 1`) of `Papers.arxiv_2012_01848.pdpOCSeq`. -/
@[simp, grind =] theorem pdpOCSeq_succ
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    {ν : ℝ} (hν : 0 < ν) (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (s_x : StrongDual ℝ (Y × U)) (x₀ : Y × U) (p₀ : P) (k : ℕ) :
    pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ (k + 1) =
      pdpOCStep A At B gForm hg_psd hν hPRefl
        (pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k) := rfl

section Projections

variable (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
  (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
  {ν : ℝ} (hν : 0 < ν) (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
  (s_x : StrongDual ℝ (Y × U)) (x₀ : Y × U) (p₀ : P)

/-- Primal iterate `x_k = (y_k, u_k)` extracted from `Papers.arxiv_2012_01848.pdpOCSeq`. -/
noncomputable def pdpOCIterate (k : ℕ) : Y × U :=
  (pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k).1.1

/-- Unfolding lemma for `Papers.arxiv_2012_01848.pdpOCIterate`. -/
theorem pdpOCIterate_def (k : ℕ) :
    pdpOCIterate A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k =
      (pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k).1.1 := rfl

/-- Dual iterate `p_k` extracted from `Papers.arxiv_2012_01848.pdpOCSeq`. -/
noncomputable def pdpOCAdjoint (k : ℕ) : P :=
  (pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k).1.2

/-- Unfolding lemma for `Papers.arxiv_2012_01848.pdpOCAdjoint`. -/
theorem pdpOCAdjoint_def (k : ℕ) :
    pdpOCAdjoint A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k =
      (pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k).1.2 := rfl

/-- Primal residual `r_{k,x}` extracted from `Papers.arxiv_2012_01848.pdpOCSeq`. -/
noncomputable def pdpOCResidualX (k : ℕ) : StrongDual ℝ (Y × U) :=
  (pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k).2.1

/-- Unfolding lemma for `Papers.arxiv_2012_01848.pdpOCResidualX`. -/
theorem pdpOCResidualX_def (k : ℕ) :
    pdpOCResidualX A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k =
      (pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k).2.1 := rfl

/-- Constraint residual `r_{k,p}` extracted from `Papers.arxiv_2012_01848.pdpOCSeq`. -/
noncomputable def pdpOCResidualP (k : ℕ) : StrongDual ℝ P :=
  (pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k).2.2

/-- Unfolding lemma for `Papers.arxiv_2012_01848.pdpOCResidualP`. -/
theorem pdpOCResidualP_def (k : ℕ) :
    pdpOCResidualP A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k =
      (pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k).2.2 := rfl

/-- Primal projected search direction `δx_k = (δy_A + δy_H, δu_H)` at step `k` of Algorithm 5. -/
noncomputable def pdpOCPrimalDir (k : ℕ) : Y × U :=
  let inc := pdpOCExactInc A At B gForm hg_psd hν hPRefl
    (pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k)
  (inc.2.2 + inc.2.1.1.1, inc.2.1.1.2)

/-- Unfolding lemma for `Papers.arxiv_2012_01848.pdpOCPrimalDir`. -/
theorem pdpOCPrimalDir_def (k : ℕ) :
    pdpOCPrimalDir A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k =
      let inc := pdpOCExactInc A At B gForm hg_psd hν hPRefl
        (pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k)
      (inc.2.2 + inc.2.1.1.1, inc.2.1.1.2) := rfl

/-- Guarded exact line-search step size `ω_k` at step `k` of Algorithm 5. -/
noncomputable def pdpOCLineStep (k : ℕ) : ℝ :=
  let st := pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k
  let inc := pdpOCExactInc A At B gForm hg_psd hν hPRefl st
  let r'_x := st.2.1 + dualEvalAdjoint (ocConstraint A B) inc.1
  let δx := pdpOCPrimalDir A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k
  if ocMBilin gForm ν δx δx = 0 then 0 else -(r'_x δx) / ocMBilin gForm ν δx δx

/-- Unfolding lemma for `Papers.arxiv_2012_01848.pdpOCLineStep`. -/
theorem pdpOCLineStep_def (k : ℕ) :
    pdpOCLineStep A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k =
      let st := pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k
      let inc := pdpOCExactInc A At B gForm hg_psd hν hPRefl st
      let r'_x := st.2.1 + dualEvalAdjoint (ocConstraint A B) inc.1
      let δx := pdpOCPrimalDir A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k
      if ocMBilin gForm ν δx δx = 0 then 0 else -(r'_x δx) / ocMBilin gForm ν δx δx := rfl

/-- Initial primal iterate `x_0` of `Papers.arxiv_2012_01848.pdpOCIterate`. -/
@[simp, grind =] theorem pdpOCIterate_zero :
    pdpOCIterate A At B gForm hg_psd hν hPRefl s_x x₀ p₀ 0 = x₀ := rfl

/-- Primal update formula `x_{k+1} = x_k + ω_k δx_k` of `Papers.arxiv_2012_01848.pdpOCIterate`. -/
@[simp, grind =] theorem pdpOCIterate_succ (k : ℕ) :
    pdpOCIterate A At B gForm hg_psd hν hPRefl s_x x₀ p₀ (k + 1) =
      pdpOCIterate A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k +
        pdpOCLineStep A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k •
          pdpOCPrimalDir A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k := rfl

end Projections

/-- **Exact-inverse invariants (Remark line 1106)**: when `ocConstraint A B x₀ = 0`, Algorithm 5
maintains `r_{k,p} = 0`, `C δx_k = 0`, `δx_k = P δx_H = (A⁻¹ B δu_H, δu_H)`, `r'_{k,y} = 0`,
and `r'_{k,u} = r_{k,u} - B^* δp_A` at every outer iteration `k`. -/
theorem pdpOCExact_invariants
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    {ν : ℝ} (hν : 0 < ν) (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (s_x : StrongDual ℝ (Y × U)) {x₀ : Y × U} (hx₀ : ocConstraint A B x₀ = 0)
    (p₀ : P) (k : ℕ) :
    let st := pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k
    let inc := pdpOCExactInc A At B gForm hg_psd hν hPRefl st
    let r'_x := st.2.1 + dualEvalAdjoint (ocConstraint A B) inc.1
    let δx := pdpOCPrimalDir A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k
    st.2.2 = 0 ∧ ocConstraint A B δx = 0 ∧
      δx = ocPrimalProj A B inc.2.1.1 ∧
      ocDualPrimalY r'_x = 0 ∧
      ocDualPrimalU r'_x = ocDualPrimalU st.2.1 - dualEvalAdjoint B inc.1 := by
  have hstep : ∀ st : ((Y × U) × P) × StrongDual ℝ (Y × U) × StrongDual ℝ P, st.2.2 = 0 →
      let inc := pdpOCExactInc A At B gForm hg_psd hν hPRefl st
      let r'_x := st.2.1 + dualEvalAdjoint (ocConstraint A B) inc.1
      let δx : Y × U := (inc.2.2 + inc.2.1.1.1, inc.2.1.1.2)
      ocConstraint A B δx = 0 ∧ δx = ocPrimalProj A B inc.2.1.1 ∧
        ocDualPrimalY r'_x = 0 ∧
        ocDualPrimalU r'_x = ocDualPrimalU st.2.1 - dualEvalAdjoint B inc.1 ∧
        (pdpOCStep A At B gForm hg_psd hν hPRefl st).2.2 = 0 := by
    intro st hrp
    dsimp only
    set inc := pdpOCExactInc A At B gForm hg_psd hν hPRefl st
    have hδy : inc.2.2 = A.symm (-(ocConstraint A B inc.2.1.1)) := by
      simp [inc, pdpOCExactInc, hrp]
    have hδx_fst : inc.2.2 + inc.2.1.1.1 = controlToState A B inc.2.1.1.2 := by
      rw [hδy, ocConstraint_apply, neg_sub, map_sub, A.symm_apply_apply, controlToState_apply]
      abel
    have hδx_eq : (inc.2.2 + inc.2.1.1.1, inc.2.1.1.2) = ocPrimalProj A B inc.2.1.1 :=
      Prod.ext hδx_fst rfl
    have hCδx : ocConstraint A B (inc.2.2 + inc.2.1.1.1, inc.2.1.1.2) = 0 := by
      rw [hδx_eq, ocConstraint_apply, ocPrimalProj_apply, controlToState_apply,
        A.apply_symm_apply, sub_self]
    have hry' : ocDualPrimalY (st.2.1 + dualEvalAdjoint (ocConstraint A B) inc.1) = 0 := by
      refine ContinuousLinearMap.ext fun y ↦ ?_
      simp only [ocDualPrimalY_apply, add_apply, dualEvalAdjoint_apply,
        ocConstraint_apply, map_zero, sub_zero, zero_apply, inc, pdpOCExactInc]
      rw [map_neg, apply_dualEvalAdjointEquiv_symm A hPRefl, ocDualPrimalY_apply]
      ring
    have hru' : ocDualPrimalU (st.2.1 + dualEvalAdjoint (ocConstraint A B) inc.1) =
        ocDualPrimalU st.2.1 - dualEvalAdjoint B inc.1 := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      simp only [ocDualPrimalU_apply, add_apply, sub_apply,
        dualEvalAdjoint_apply, ocConstraint_apply, map_zero, zero_sub, neg_apply]
      ring
    have hrp' : (pdpOCStep A At B gForm hg_psd hν hPRefl st).2.2 = 0 := by
      dsimp only [pdpOCStep, pdpOCInexactStep]
      change st.2.2 + _ • ocConstraint A B (inc.2.2 + inc.2.1.1.1, inc.2.1.1.2) = 0
      rw [hrp, hCδx, smul_zero, add_zero]
    exact ⟨hCδx, hδx_eq, hry', hru', hrp'⟩
  have hrp_k : ∀ j : ℕ, (pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ j).2.2 = 0 := by
    intro j
    induction j with
    | zero => simpa [pdpOCSeq_zero] using hx₀
    | succ j ih => exact (hstep _ ih).2.2.2.2
  have hs := hstep _ (hrp_k k)
  exact ⟨hrp_k k, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

end AlgorithmPDPOC

section EquivalenceWithGeneralPDP

variable {Y U P : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Equivalence with General PDP (Section 3)**: in Hilbert spaces `Y, U`, when
`ocConstraint A B x₀ = 0`, every primal iterate `pdpOCIterate ... k` lifts to
`pdpSeq` (`GeneralPDP`) on `WithLp 2 (Y × U)` with `P = ocPrimalProjL2 A B`,
`Vt = ker (ocConstraintL2 At B)`, and `b = bt = ocMBilinL2 gForm ν`. -/
theorem pdpOCSeq_equiv_pdpSeq
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν : ℝ} (hν : 0 < ν)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (s_x : StrongDual ℝ (Y × U)) {x₀ : Y × U} (hx₀ : ocConstraint A B x₀ = 0)
    (p₀ : P) (k : ℕ) :
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ Y U
    let P_op := ocPrimalProjL2 A B
    let Vt := LinearMap.ker (ocConstraintL2 At B).toLinearMap
    let b := ocMBilinL2 gForm ν
    let ℓ₀ := -s_x.comp e.toContinuousLinearMap
    let hVt := ContinuousLinearMap.isClosed_ker (ocConstraintL2 At B)
    let hbt := isCoercive_ocMBilinL2_ker At B hg_psd hν
    WithLp.toLp 2 (pdpOCIterate A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k) =
      pdpSeq P_op Vt ℓ₀ b b hVt hbt (WithLp.toLp 2 x₀) k := by
  dsimp only
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ Y U
  set P_op := ocPrimalProjL2 A B
  set Vt := LinearMap.ker (ocConstraintL2 At B).toLinearMap
  set b : WithLp 2 (Y × U) →L[ℝ] WithLp 2 (Y × U) →L[ℝ] ℝ := ocMBilinL2 gForm ν
  set ℓ₀ := -s_x.comp e.toContinuousLinearMap
  have hVt : IsClosed (Vt : Set (WithLp 2 (Y × U))) :=
    ContinuousLinearMap.isClosed_ker (ocConstraintL2 At B)
  have hbt := isCoercive_ocMBilinL2_ker At B hg_psd hν
  have hbt_symm : ∀ u v : WithLp 2 (Y × U), b u v = b v u := fun u v ↦ by
    simp only [b, ocMBilinL2_apply, hg_symm u.fst v.fst, real_inner_comm u.snd v.snd]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pdpOCIterate_succ, pdpSeq_succ, pdpStep_def]
    set st := pdpOCSeq A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k
    set inc := pdpOCExactInc A At B gForm hg_psd hν hPRefl st
    set r'_x := st.2.1 + dualEvalAdjoint (ocConstraint A B) inc.1
    set x_k := pdpOCIterate A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k
    have hinv := pdpOCExact_invariants A At B gForm hg_psd hν hPRefl s_x hx₀ p₀ k
    have hres := pdpOCInexactSeq_residual_eq A B gForm ν s_x
      (fun _ s ↦ pdpOCExactInc A At B gForm hg_psd hν hPRefl s) x₀ p₀ k
    change st.2.1.coprod st.2.2 = ocSaddleOp A B gForm ν st.1 - s_x.coprod 0 at hres
    have hrx_eq : st.2.1 = ocMBilin gForm ν x_k + dualEvalAdjoint (ocConstraint A B) st.1.2 - s_x :=
      ContinuousLinearMap.ext fun v ↦ by
        have h := DFunLike.congr_fun hres (v, (0 : P))
        simpa [ContinuousLinearMap.coprod_apply, ocSaddleOp_apply, dualEvalAdjoint_apply,
          ocConstraint_apply, pdpOCIterate_def, x_k, st] using h
    have hr'_eq : ∀ v : Y × U, r'_x v = (ocMBilin gForm ν x_k - s_x) (ocPrimalProj A B v) := by
      intro v
      have hC_proj : dualEvalAdjoint (ocConstraint A B) (st.1.2 + inc.1)
          (ocPrimalProj A B v) = 0 := by
        rw [dualEvalAdjoint_apply, ocConstraint_apply, ocPrimalProj_apply, controlToState_apply,
          A.apply_symm_apply, sub_self, zero_apply]
      have hry_diff : r'_x (v - ocPrimalProj A B v) = 0 := by
        have hv : v - ocPrimalProj A B v = (v.1 - controlToState A B v.2, (0 : U)) := by
          ext <;> simp
        rw [hv, ← ocDualPrimalY_apply, hinv.2.2.2.1, zero_apply]
      have hr'_split : r'_x v = r'_x (ocPrimalProj A B v) := by
        have hsub := map_sub r'_x v (ocPrimalProj A B v)
        linarith
      rw [hr'_split]
      change (st.2.1 + dualEvalAdjoint (ocConstraint A B) inc.1) (ocPrimalProj A B v) = _
      rw [add_apply, hrx_eq]
      have heq : (ocMBilin gForm ν x_k + dualEvalAdjoint (ocConstraint A B) st.1.2 - s_x)
          (ocPrimalProj A B v) + dualEvalAdjoint (ocConstraint A B) inc.1 (ocPrimalProj A B v) =
          (ocMBilin gForm ν x_k - s_x) (ocPrimalProj A B v) +
            dualEvalAdjoint (ocConstraint A B) (st.1.2 + inc.1) (ocPrimalProj A B v) := by
        simp only [add_apply, sub_apply, dualEvalAdjoint_apply, map_add]
        ring
      rw [heq, hC_proj, add_zero]
    have hδz_mem : WithLp.toLp 2 inc.2.1.1 ∈ Vt := by
      have hsol := (ocSaddleEquiv At B hg_psd hν hPRefl).apply_symm_apply
        ((-r'_x).coprod (0 : StrongDual ℝ P))
      change ocSaddleOp At B gForm ν inc.2.1 = (-r'_x).coprod (0 : StrongDual ℝ P) at hsol
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ocConstraintL2_apply]
      ext p
      have hp := DFunLike.congr_fun hsol ((0, 0), p)
      have h0 : ((0 : Y), (0 : U)) = 0 := rfl
      simp only [ocSaddleOp_apply, ContinuousLinearMap.coprod_apply, h0, map_zero,
        zero_apply, zero_add] at hp
      exact hp
    have hδz_min : IsMinOn (pdpSurrogateObj ℓ₀ b b (WithLp.toLp 2 x_k)
        (pdpMultiplier P_op ℓ₀ b (WithLp.toLp 2 x_k))) (Vt : Set (WithLp 2 (Y × U)))
        (WithLp.toLp 2 inc.2.1.1) := by
      have hpsd : ∀ v ∈ Vt, 0 ≤ b v v := fun v hv ↦ by
        simpa [ContinuousLinearMap.bilinearComp_apply, b, ocMBilinL2_apply,
          real_inner_self_eq_norm_sq] using hbt.apply_self_nonneg ⟨v, hv⟩
      have hset : (Vt : Set (WithLp 2 (Y × U))) = {z | z - 0 ∈ Vt} := by ext z; simp
      have hfn : pdpSurrogateObj ℓ₀ b b (WithLp.toLp 2 x_k)
          (pdpMultiplier P_op ℓ₀ b (WithLp.toLp 2 x_k)) =
          bilinQuadratic 0 (ℓ₀ + b (WithLp.toLp 2 x_k) +
            pdpMultiplier P_op ℓ₀ b (WithLp.toLp 2 x_k)) b :=
        funext (pdpSurrogateObj_def ℓ₀ b b (WithLp.toLp 2 x_k) _)
      rw [hset, hfn, isMinOn_bilinQuadratic_affine_iff 0 _ hbt_symm hpsd
        (by simpa using hδz_mem)]
      intro v hv
      have hsol := (ocSaddleEquiv At B hg_psd hν hPRefl).apply_symm_apply
        ((-r'_x).coprod (0 : StrongDual ℝ P))
      change ocSaddleOp At B gForm ν inc.2.1 = (-r'_x).coprod (0 : StrongDual ℝ P) at hsol
      have hv_dual := DFunLike.congr_fun hsol ((e v), 0)
      have hv_ker : ocConstraint At B (e v) = 0 := hv
      rw [ocSaddleOp_apply] at hv_dual
      simp only [hv_ker, map_zero, zero_apply, add_zero, ContinuousLinearMap.coprod_apply,
        neg_apply, hr'_eq] at hv_dual
      rw [← add_apply, grad_add_pdpMultiplier_eq_precomp,
        ContinuousLinearMap.precomp_apply]
      have hgrad : (ℓ₀ + b (WithLp.toLp 2 x_k)) (P_op v) =
          (ocMBilin gForm ν x_k - s_x) (ocPrimalProj A B (e v)) := by
        change -s_x (ocPrimalProj A B (e v)) +
            (gForm x_k.1 (controlToState A B v.snd) + ν * ⟪x_k.2, v.snd⟫_ℝ) =
          gForm x_k.1 (controlToState A B v.snd) + ν * ⟪x_k.2, v.snd⟫_ℝ -
            s_x (ocPrimalProj A B (e v))
        ring
      have hbv : b (WithLp.toLp 2 inc.2.1.1) v = ocMBilin gForm ν inc.2.1.1 (e v) := rfl
      rw [add_apply, ContinuousLinearMap.comp_apply]
      linarith
    have hδy_eq : pdpSurrogateDir P_op Vt ℓ₀ b b hVt hbt (WithLp.toLp 2 x_k) =
        WithLp.toLp 2 inc.2.1.1 :=
      ((eq_pdpSurrogateDir_iff P_op Vt ℓ₀ b hbt_symm hVt hbt (WithLp.toLp 2 x_k)
        (WithLp.toLp 2 inc.2.1.1)).mp ⟨hδz_mem, hδz_min⟩).symm
    have hδx_eq : pdpPrimalDir P_op Vt ℓ₀ b b hVt hbt (WithLp.toLp 2 x_k) =
        WithLp.toLp 2 (pdpOCPrimalDir A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k) := by
      have hdx : pdpOCPrimalDir A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k =
          ocPrimalProj A B inc.2.1.1 := hinv.2.2.1
      rw [pdpPrimalDir_def, hδy_eq, hdx]
      rfl
    have hω_eq : pdpLineStep P_op Vt ℓ₀ b b hVt hbt (WithLp.toLp 2 x_k) =
        pdpOCLineStep A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k := by
      set δx := pdpOCPrimalDir A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k
      have hPδx : ocPrimalProj A B δx = δx := by
        have hdx : δx = ocPrimalProj A B inc.2.1.1 := hinv.2.2.1
        rw [hdx]; ext <;> simp
      have hgrad_eq : (ℓ₀ + b (WithLp.toLp 2 x_k))
          (pdpPrimalDir P_op Vt ℓ₀ b b hVt hbt (WithLp.toLp 2 x_k)) = r'_x δx := by
        rw [hδx_eq, hr'_eq, hPδx]
        change -s_x δx + (gForm x_k.1 δx.1 + ν * ⟪x_k.2, δx.2⟫_ℝ) =
          gForm x_k.1 δx.1 + ν * ⟪x_k.2, δx.2⟫_ℝ - s_x δx
        ring
      have hb_eq : b (pdpPrimalDir P_op Vt ℓ₀ b b hVt hbt (WithLp.toLp 2 x_k))
          (pdpPrimalDir P_op Vt ℓ₀ b b hVt hbt (WithLp.toLp 2 x_k)) = ocMBilin gForm ν δx δx := by
        rw [hδx_eq]; rfl
      rw [pdpLineStep_def, pdpOCLineStep_def]
      dsimp only
      change (if (ℓ₀ + b (WithLp.toLp 2 x_k))
          (pdpPrimalDir P_op Vt ℓ₀ b b hVt hbt (WithLp.toLp 2 x_k)) = 0 ∨
          b (pdpPrimalDir P_op Vt ℓ₀ b b hVt hbt (WithLp.toLp 2 x_k))
            (pdpPrimalDir P_op Vt ℓ₀ b b hVt hbt (WithLp.toLp 2 x_k)) = 0 then 0 else _) =
        (if ocMBilin gForm ν δx δx = 0 then 0 else -(r'_x δx) / ocMBilin gForm ν δx δx)
      rw [hgrad_eq, hb_eq]
      by_cases hM : ocMBilin gForm ν δx δx = 0
      · simp only [hM, or_true, reduceIte]
      · by_cases hr : r'_x δx = 0
        · rw [hr]
          simp only [true_or, hM, reduceIte, neg_zero, zero_div]
        · simp only [hr, hM, or_self, reduceIte]
    change WithLp.toLp 2 (x_k + pdpOCLineStep A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k •
        pdpOCPrimalDir A At B gForm hg_psd hν hPRefl s_x x₀ p₀ k) =
      pdpSeq P_op Vt ℓ₀ b b hVt hbt (WithLp.toLp 2 x₀) k +
        pdpLineStep P_op Vt ℓ₀ b b hVt hbt
          (pdpSeq P_op Vt ℓ₀ b b hVt hbt (WithLp.toLp 2 x₀) k) •
          pdpPrimalDir P_op Vt ℓ₀ b b hVt hbt
            (pdpSeq P_op Vt ℓ₀ b b hVt hbt (WithLp.toLp 2 x₀) k)
    rw [← ih, hω_eq, hδx_eq]
    rfl

end EquivalenceWithGeneralPDP

/-! ### Condition Number Estimates (`pro:cond_optctrl`) and Convergence (Lines 1114–1167) -/

section ConditionEstimates

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Proposition (`\label{pro:cond_optctrl}`, first bound, line 1127)**:
two-sided equivalence `(1 + ν⁻¹ ‖S̃‖²)⁻¹ M(x̃, x̃) ≤ M(x, x) ≤ (1 + ν⁻¹ ‖S‖²) M(x̃, x̃)` with
condition number `(1 + ν⁻¹ ‖S‖_{U → G}²)(1 + ν⁻¹ ‖S̃‖_{U → G}²)`. -/
theorem ocMBilin_ker_surrogate_bounds_norm
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    {ν : ℝ} (hν : 0 < ν) (u : U) :
    let S := controlToState A B
    let St := controlToState At B
    let γ := (1 + ν⁻¹ * gSeminormOpNorm gForm St ^ 2)⁻¹
    let Γ := 1 + ν⁻¹ * gSeminormOpNorm gForm S ^ 2
    0 < γ ∧ γ ≤ Γ ∧
      γ * ocMBilin gForm ν (St u, u) (St u, u) ≤ ocMBilin gForm ν (S u, u) (S u, u) ∧
      ocMBilin gForm ν (S u, u) (S u, u) ≤ Γ * ocMBilin gForm ν (St u, u) (St u, u) ∧
      Γ / γ = (1 + ν⁻¹ * gSeminormOpNorm gForm S ^ 2) *
        (1 + ν⁻¹ * gSeminormOpNorm gForm St ^ 2) := by
  dsimp only
  set S := controlToState A B
  set St := controlToState At B
  set γ := (1 + ν⁻¹ * gSeminormOpNorm gForm St ^ 2)⁻¹
  set Γ := 1 + ν⁻¹ * gSeminormOpNorm gForm S ^ 2
  have h1S : 1 ≤ Γ := le_add_of_nonneg_right (by positivity)
  have h1St : 1 ≤ 1 + ν⁻¹ * gSeminormOpNorm gForm St ^ 2 := le_add_of_nonneg_right (by positivity)
  have hγ_pos : 0 < γ := inv_pos.mpr (by linarith)
  have hγ_le_1 : γ ≤ 1 := inv_le_one_of_one_le₀ h1St
  have hS_sq := gForm_apply_le_gSeminormOpNorm_sq hg_psd S u
  have hSt_sq := gForm_apply_le_gSeminormOpNorm_sq hg_psd St u
  have hnu_pos_uu : 0 ≤ ν * ⟪u, u⟫_ℝ := mul_nonneg hν.le real_inner_self_nonneg
  have hM_ge : ν * ⟪u, u⟫_ℝ ≤ ocMBilin gForm ν (S u, u) (S u, u) := by
    rw [ocMBilin_apply]; linarith [hg_psd (S u)]
  have hMt_ge : ν * ⟪u, u⟫_ℝ ≤ ocMBilin gForm ν (St u, u) (St u, u) := by
    rw [ocMBilin_apply]; linarith [hg_psd (St u)]
  have hM_le : ocMBilin gForm ν (S u, u) (S u, u) ≤ Γ * (ν * ⟪u, u⟫_ℝ) := by
    rw [ocMBilin_apply]
    calc gForm (S u) (S u) + ν * ⟪u, u⟫_ℝ
        ≤ gSeminormOpNorm gForm S ^ 2 * ⟪u, u⟫_ℝ + ν * ⟪u, u⟫_ℝ := by linarith
      _ = (1 + ν⁻¹ * gSeminormOpNorm gForm S ^ 2) * (ν * ⟪u, u⟫_ℝ) := by
          field_simp [hν.ne']; ring
  have hMt_le : ocMBilin gForm ν (St u, u) (St u, u) ≤
      (1 + ν⁻¹ * gSeminormOpNorm gForm St ^ 2) * (ν * ⟪u, u⟫_ℝ) := by
    rw [ocMBilin_apply]
    calc gForm (St u) (St u) + ν * ⟪u, u⟫_ℝ
        ≤ gSeminormOpNorm gForm St ^ 2 * ⟪u, u⟫_ℝ + ν * ⟪u, u⟫_ℝ := by linarith
      _ = (1 + ν⁻¹ * gSeminormOpNorm gForm St ^ 2) * (ν * ⟪u, u⟫_ℝ) := by
          field_simp [hν.ne']; ring
  have hlow : γ * ocMBilin gForm ν (St u, u) (St u, u) ≤ ocMBilin gForm ν (S u, u) (S u, u) :=
    calc γ * ocMBilin gForm ν (St u, u) (St u, u)
        ≤ γ * ((1 + ν⁻¹ * gSeminormOpNorm gForm St ^ 2) * (ν * ⟪u, u⟫_ℝ)) :=
          mul_le_mul_of_nonneg_left hMt_le hγ_pos.le
      _ = ν * ⟪u, u⟫_ℝ := by rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
      _ ≤ ocMBilin gForm ν (S u, u) (S u, u) := hM_ge
  have hhigh : ocMBilin gForm ν (S u, u) (S u, u) ≤ Γ * ocMBilin gForm ν (St u, u) (St u, u) :=
    hM_le.trans (mul_le_mul_of_nonneg_left hMt_ge (by positivity))
  exact ⟨hγ_pos, hγ_le_1.trans h1S, hlow, hhigh, div_inv_eq_mul _ _⟩

private lemma quadratic_rel_err_half
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε)
    {y yt : Y} {u : U} (herr : gSeminorm gForm (yt - y) ≤ ε * ‖u‖) :
    gForm y y + ν * ⟪u, u⟫_ℝ ≤
      (1 + ε / Real.sqrt ν + ε ^ 2 / ν) * (gForm yt yt + ν * ⟪u, u⟫_ℝ) := by
  have htri : gSeminorm gForm y ≤ gSeminorm gForm (y - yt) + gSeminorm gForm yt := by
    have := gSeminorm_add_le hg_symm hg_psd (y - yt) yt
    simpa [sub_add_cancel] using this
  have hneg : gSeminorm gForm (y - yt) = gSeminorm gForm (yt - y) := by
    rw [show y - yt = (-1 : ℝ) • (yt - y) by module, gSeminorm_smul, abs_neg, abs_one, one_mul]
  have hy_le : gSeminorm gForm y ≤ ε * ‖u‖ + gSeminorm gForm yt := by linarith
  have hsq : gForm y y ≤ (ε * ‖u‖ + gSeminorm gForm yt) ^ 2 := by
    rw [← gSeminorm_sq hg_psd y]
    exact pow_le_pow_left₀ (gSeminorm_nonneg gForm y) hy_le 2
  have hsqrtν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hyoung : 2 * gSeminorm gForm yt * (Real.sqrt ν * ‖u‖) ≤
      gForm yt yt + ν * ⟪u, u⟫_ℝ := by
    have hnn := sq_nonneg (gSeminorm gForm yt - Real.sqrt ν * ‖u‖)
    rw [sub_sq, gSeminorm_sq hg_psd, mul_pow, Real.sq_sqrt hν.le, ← real_inner_self_eq_norm_sq]
      at hnn
    linarith
  have hcross : 2 * gSeminorm gForm yt * (ε * ‖u‖) ≤
      (ε / Real.sqrt ν) * (gForm yt yt + ν * ⟪u, u⟫_ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hyoung (div_nonneg hε hsqrtν.le)
    have hlhs : (ε / Real.sqrt ν) * (2 * gSeminorm gForm yt * (Real.sqrt ν * ‖u‖)) =
        2 * gSeminorm gForm yt * (ε * ‖u‖) := by
      field_simp [hsqrtν.ne']
    rwa [hlhs] at hmul
  have herr_sq : ε ^ 2 * ‖u‖ ^ 2 = (ε ^ 2 / ν) * (ν * ⟪u, u⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq]
    field_simp [hν.ne']
  have hquad : gForm y y ≤ gForm yt yt + (ε / Real.sqrt ν) * (gForm yt yt + ν * ⟪u, u⟫_ℝ) +
      (ε ^ 2 / ν) * (ν * ⟪u, u⟫_ℝ) := by
    calc gForm y y ≤ gForm yt yt + 2 * gSeminorm gForm yt * (ε * ‖u‖) + ε ^ 2 * ‖u‖ ^ 2 := by
          rw [add_sq, gSeminorm_sq hg_psd] at hsq; linarith
      _ ≤ gForm yt yt + (ε / Real.sqrt ν) * (gForm yt yt + ν * ⟪u, u⟫_ℝ) +
          (ε ^ 2 / ν) * (ν * ⟪u, u⟫_ℝ) := by linarith [herr_sq]
  have hyt_nn : 0 ≤ gForm yt yt := hg_psd yt
  have heps_nu : 0 ≤ ε ^ 2 / ν := by positivity
  nlinarith

/-- **Proposition (`\label{pro:cond_optctrl}`, relative-error bound, lines 1129–1166)**:
if `‖S̃ u - S u‖_G ≤ ε ‖u‖` (`0 ≤ ε`), then `M` and `M̃` satisfy two-sided equivalence with
`c := 1 + ε / √ν + ε² / ν`, yielding condition number `κ ≤ (1 + ε / √ν + ε² / ν)²`. -/
theorem ocMBilin_ker_surrogate_bounds_rel
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε)
    (herr : ∀ u : U, gSeminorm gForm (controlToState At B u - controlToState A B u) ≤ ε * ‖u‖)
    (u : U) :
    let S := controlToState A B
    let St := controlToState At B
    let Γ := 1 + ε / Real.sqrt ν + ε ^ 2 / ν
    let γ := Γ⁻¹
    0 < γ ∧ γ ≤ Γ ∧
      γ * ocMBilin gForm ν (St u, u) (St u, u) ≤ ocMBilin gForm ν (S u, u) (S u, u) ∧
      ocMBilin gForm ν (S u, u) (S u, u) ≤ Γ * ocMBilin gForm ν (St u, u) (St u, u) ∧
      Γ / γ = (1 + ε / Real.sqrt ν + ε ^ 2 / ν) ^ 2 := by
  dsimp only
  set S := controlToState A B
  set St := controlToState At B
  set Γ := 1 + ε / Real.sqrt ν + ε ^ 2 / ν
  set γ := Γ⁻¹
  have hΓ_ge_1 : 1 ≤ Γ := le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
    (by positivity)
  have hγ_pos : 0 < γ := inv_pos.mpr (by linarith)
  have hγ_le_1 : γ ≤ 1 := inv_le_one_of_one_le₀ hΓ_ge_1
  have hupper : ocMBilin gForm ν (S u, u) (S u, u) ≤ Γ * ocMBilin gForm ν (St u, u) (St u, u) :=
    quadratic_rel_err_half hg_symm hg_psd hν hε (herr u)
  have herr_swap : gSeminorm gForm (S u - St u) ≤ ε * ‖u‖ := by
    rw [show S u - St u = (-1 : ℝ) • (St u - S u) by module, gSeminorm_smul, abs_neg, abs_one,
      one_mul]
    exact herr u
  have hlower' : ocMBilin gForm ν (St u, u) (St u, u) ≤
      Γ * ocMBilin gForm ν (S u, u) (S u, u) :=
    quadratic_rel_err_half hg_symm hg_psd hν hε herr_swap
  have hlower : γ * ocMBilin gForm ν (St u, u) (St u, u) ≤
      ocMBilin gForm ν (S u, u) (S u, u) := by
    calc γ * ocMBilin gForm ν (St u, u) (St u, u)
        ≤ γ * (Γ * ocMBilin gForm ν (S u, u) (S u, u)) :=
          mul_le_mul_of_nonneg_left hlower' hγ_pos.le
      _ = ocMBilin gForm ν (S u, u) (S u, u) := by
          rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  exact ⟨hγ_pos, hγ_le_1.trans hΓ_ge_1, hlower, hupper, by rw [div_inv_eq_mul, sq]⟩

end ConditionEstimates

section ConcreteConvergence

variable {Y U P : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- General quotient-slice equivalence transfer for `ocMBilinL2` under any uniform control-space
spectral bounds `γ, Γ`. -/
theorem ocMBilinL2_quotientSlice_bounds
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν : ℝ} (hν : 0 < ν) {γ Γ : ℝ}
    (hctl : ∀ u : U,
      γ * ocMBilin gForm ν (controlToState At B u, u) (controlToState At B u, u) ≤
        ocMBilin gForm ν (controlToState A B u, u) (controlToState A B u, u) ∧
      ocMBilin gForm ν (controlToState A B u, u) (controlToState A B u, u) ≤
        Γ * ocMBilin gForm ν (controlToState At B u, u) (controlToState At B u, u))
    {v : WithLp 2 (Y × U)} (hv : v ∈ LinearMap.range (ocPrimalProjL2 A B).toLinearMap) :
    let W := LinearMap.ker (ocPrimalProjL2 A B).toLinearMap
    let Vt := LinearMap.ker (ocConstraintL2 At B).toLinearMap
    γ * sInf ((fun w : WithLp 2 (Y × U) ↦ ocMBilinL2 gForm ν w w) '' quotientSlice W Vt v) ≤
        ocMBilinL2 gForm ν v v ∧
      ocMBilinL2 gForm ν v v ≤
        Γ * sInf ((fun w : WithLp 2 (Y × U) ↦ ocMBilinL2 gForm ν w w) '' quotientSlice W Vt v) := by
  dsimp only
  set W := LinearMap.ker (ocPrimalProjL2 A B).toLinearMap
  set Vt := LinearMap.ker (ocConstraintL2 At B).toLinearMap
  have hW := ContinuousLinearMap.isClosed_ker (ocPrimalProjL2 A B)
  have hVt := ContinuousLinearMap.isClosed_ker (ocConstraintL2 At B)
  have hspan := (subspace_assumption_ocL2 A At B).1
  have hbt := isCoercive_ocMBilinL2_ker At B hg_psd hν
  have hbt_symm : ∀ u w : WithLp 2 (Y × U), ocMBilinL2 gForm ν u w = ocMBilinL2 gForm ν w u :=
    fun u w ↦ by simp only [ocMBilinL2_apply, hg_symm u.fst w.fst, real_inner_comm u.snd w.snd]
  rw [← quotientSurrogateForm_self_eq_sInf W Vt hbt_symm hW hVt hspan hbt v,
    quotientSurrogateForm_oc_apply A At B hg_symm hg_psd hν v]
  rw [range_ocPrimalProjL2_eq_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ocConstraintL2_apply, sub_eq_zero, ← A.eq_symm_apply] at hv
  have hveq : ocMBilinL2 gForm ν v v =
      ocMBilin gForm ν (controlToState A B v.snd, v.snd) (controlToState A B v.snd, v.snd) := by
    simp only [ocMBilinL2_apply, ocMBilin_apply, hv, controlToState_apply]
  rw [hveq]
  exact hctl v.snd

/-- **Linear convergence of Algorithm 5 (`alg:PDPOC`)**: combining `pdpOCSeq_equiv_pdpSeq`,
`pro:cond_optctrl`, and `thm:speed`, under `‖S̃ - S‖_{U → G} ≤ ε` the primal energy error decays
geometrically with contraction rate `Θ = (κ - 1) / (κ + 1)`, `κ = (1 + ε / √ν + ε² / ν)²`. -/
theorem pdpOC_linear_convergence
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (herr : ∀ u : U, gSeminorm gForm (controlToState At B u - controlToState A B u) ≤ ε * ‖u‖)
    (s_x : StrongDual ℝ (Y × U)) {x₀ : Y × U} (hx₀ : ocConstraint A B x₀ = 0)
    (p₀ : P) (k : ℕ) :
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ Y U
    let P_op := ocPrimalProjL2 A B
    let xStar := e (pdpOpt (LinearMap.range P_op.toLinearMap) (-s_x.comp e.toContinuousLinearMap)
      (ocMBilinL2 gForm ν) (isClosed_range_of_proj (ocPrimalProjL2_idem A B))
      (range_ocPrimalProjL2_eq_ker A B ▸ isCoercive_ocMBilinL2_ker A B hg_psd hν)
      (WithLp.toLp 2 x₀))
    let x := pdpOCIterate A At B gForm hg_psd hν hPRefl s_x x₀ p₀
    let κ := (1 + ε / Real.sqrt ν + ε ^ 2 / ν) ^ 2
    Real.sqrt (ocMBilin gForm ν (x k - xStar) (x k - xStar)) ≤
      ((κ - 1) / (κ + 1)) ^ k * Real.sqrt (ocMBilin gForm ν (x₀ - xStar) (x₀ - xStar)) := by
  dsimp only
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ Y U
  set P_op := ocPrimalProjL2 A B
  set Vt := LinearMap.ker (ocConstraintL2 At B).toLinearMap
  set b : WithLp 2 (Y × U) →L[ℝ] WithLp 2 (Y × U) →L[ℝ] ℝ := ocMBilinL2 gForm ν
  set ℓ₀ := -s_x.comp e.toContinuousLinearMap
  have hP := ocPrimalProjL2_idem A B
  have hVt := ContinuousLinearMap.isClosed_ker (ocConstraintL2 At B)
  have hsub := (subspace_assumption_ocL2 A At B).2
  have hb_symm : ∀ u v : WithLp 2 (Y × U), b u v = b v u := fun u v ↦ by
    simp only [b, ocMBilinL2_apply, hg_symm u.fst v.fst, real_inner_comm u.snd v.snd]
  have hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P_op.toLinearMap).subtypeL (LinearMap.range P_op.toLinearMap).subtypeL) :=
    range_ocPrimalProjL2_eq_ker A B ▸ isCoercive_ocMBilinL2_ker A B hg_psd hν
  have hbt := isCoercive_ocMBilinL2_ker At B hg_psd hν
  set Γ := 1 + ε / Real.sqrt ν + ε ^ 2 / ν
  set γ := Γ⁻¹
  have hΓ_ge_1 : 1 ≤ Γ := le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
    (by positivity)
  have hγ_pos : 0 < γ := inv_pos.mpr (by linarith)
  have hγ_le_Γ : γ ≤ Γ := (inv_le_one_of_one_le₀ hΓ_ge_1).trans hΓ_ge_1
  have hbound : ∀ v ∈ LinearMap.range P_op.toLinearMap,
      γ * sInf ((fun w : WithLp 2 (Y × U) ↦ b w w) ''
          quotientSlice (LinearMap.ker P_op.toLinearMap) Vt v) ≤ b v v ∧
        b v v ≤ Γ * sInf ((fun w : WithLp 2 (Y × U) ↦ b w w) ''
          quotientSlice (LinearMap.ker P_op.toLinearMap) Vt v) :=
    fun v hv ↦ ocMBilinL2_quotientSlice_bounds A At B hg_symm hg_psd hν
      (fun u ↦ let h := ocMBilin_ker_surrogate_bounds_rel A At B hg_symm hg_psd hν hε herr u
        ⟨h.2.2.1, h.2.2.2.1⟩) hv
  have hconv := sqrt_bilin_pdpSeq_sub_opt_le hP hVt hsub ℓ₀ hb_symm hb_symm hbt hγ_pos
    hγ_le_Γ hbound (WithLp.toLp 2 x₀) k
  dsimp only at hconv
  change Real.sqrt (ocMBilinL2 gForm ν
      (pdpSeq P_op (LinearMap.ker (ocConstraintL2 At B).toLinearMap)
          (-s_x.comp e.toContinuousLinearMap) (ocMBilinL2 gForm ν) (ocMBilinL2 gForm ν) hVt hbt
          (WithLp.toLp 2 x₀) k -
        pdpOpt (LinearMap.range P_op.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV
          (WithLp.toLp 2 x₀)) _) ≤ _ at hconv
  rw [← pdpOCSeq_equiv_pdpSeq A At B gForm hg_symm hg_psd hν hPRefl s_x hx₀ p₀ k] at hconv
  have hκ : Γ / γ = (1 + ε / Real.sqrt ν + ε ^ 2 / ν) ^ 2 := by rw [div_inv_eq_mul, sq]
  rw [hκ] at hconv
  exact hconv

/-- **`ν`-robust convergence (line 1167)**: whenever `ε ≤ C * √ν` (`C ≥ 0`), the contraction
factor of `alg:PDPOC` is bounded uniformly away from `1` by `Θ_C = (κ_C - 1) / (κ_C + 1) < 1`
with `κ_C = (1 + C + C²)²`, independently of `ν > 0`. -/
theorem pdpOC_nu_robust_convergence
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (herr : ∀ u : U,
      gSeminorm gForm (controlToState At B u - controlToState A B u) ≤ (C * Real.sqrt ν) * ‖u‖)
    (s_x : StrongDual ℝ (Y × U)) {x₀ : Y × U} (hx₀ : ocConstraint A B x₀ = 0)
    (p₀ : P) (k : ℕ) :
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ Y U
    let P_op := ocPrimalProjL2 A B
    let xStar := e (pdpOpt (LinearMap.range P_op.toLinearMap) (-s_x.comp e.toContinuousLinearMap)
      (ocMBilinL2 gForm ν) (isClosed_range_of_proj (ocPrimalProjL2_idem A B))
      (range_ocPrimalProjL2_eq_ker A B ▸ isCoercive_ocMBilinL2_ker A B hg_psd hν)
      (WithLp.toLp 2 x₀))
    let x := pdpOCIterate A At B gForm hg_psd hν hPRefl s_x x₀ p₀
    let κC := (1 + C + C ^ 2) ^ 2
    ((κC - 1) / (κC + 1) < 1) ∧
      Real.sqrt (ocMBilin gForm ν (x k - xStar) (x k - xStar)) ≤
        ((κC - 1) / (κC + 1)) ^ k * Real.sqrt (ocMBilin gForm ν (x₀ - xStar) (x₀ - xStar)) := by
  dsimp only
  have hsqrtν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hε : 0 ≤ C * Real.sqrt ν := mul_nonneg hC hsqrtν.le
  have hconv := pdpOC_linear_convergence A At B hg_symm hg_psd hν hε hPRefl herr s_x hx₀ p₀ k
  have hκ_eq : (1 + (C * Real.sqrt ν) / Real.sqrt ν + (C * Real.sqrt ν) ^ 2 / ν) ^ 2 =
      (1 + C + C ^ 2) ^ 2 := by
    rw [mul_div_cancel_right₀ _ hsqrtν.ne', mul_pow, Real.sq_sqrt hν.le,
      mul_div_cancel_right₀ _ hν.ne']
  rw [hκ_eq] at hconv
  have hκC_pos : 0 < (1 + C + C ^ 2) ^ 2 := by positivity
  exact ⟨(div_lt_one (by linarith)).mpr (by linarith), hconv⟩

end ConcreteConvergence

end Papers.arxiv_2012_01848
