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

public import PaperLib.Optimization.FirstOrder.QuotientGradient
public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Abstract Saddle-Point Problems, Optimal Control, and Constraint Preconditioner

Infinite-dimensional Banach/Hilbert-space formalization of Sections 1–2 (lines 190–379) of
Schiela, Stöcklein, and Weiser, *A primal dual projection algorithm for efficient constraint
preconditioning* (`arXiv:2012.01848`): reflexive adjoint
(`Papers.arxiv_2012_01848.dualEvalAdjoint`),
abstract saddle-point equivalence (`Papers.arxiv_2012_01848.abstractSaddleEquiv`), optimal control
(eqs. (3)–(4), `Papers.arxiv_2012_01848.gSeminorm*`, `Papers.arxiv_2012_01848.ocSaddleEquiv`),
dual-basis Remark
(line 276), constraint preconditioner `Papers.arxiv_2012_01848.ocPrecondQ*`, and formal disproofs
of Source
Errata 1–2. Algorithm 1 (PPCG), indefiniteness, the spectral condition bound, and the
infinite-dimensional `lp 2` witness live in `Papers.arxiv_2012_01848.ProjectedPCG`.

## Main declarations

- Section 1: `Papers.arxiv_2012_01848.dualEvalAdjoint` (`_def`, `_apply`),
  `Papers.arxiv_2012_01848.dualEvalAdjointEquiv`
  (`_apply`, `apply_dualEvalAdjointEquiv_symm`, `dualEvalAdjoint_comp_dualEvalAdjointEquiv_symm`),
  `Papers.arxiv_2012_01848.completeSpace_of_surjective_inclusionInDoubleDual`,
  `Papers.arxiv_2012_01848.surjective_inclusionInDoubleDual_of_innerProductSpace`,
  `Papers.arxiv_2012_01848.ker_dualEvalAdjoint_eq_bot`,
  `Papers.arxiv_2012_01848.dualEvalAdjoint_injective`,
  `Papers.arxiv_2012_01848.range_dualEvalAdjoint_eq_orthogonalBilin_ker`,
  `Papers.arxiv_2012_01848.abstractSaddleOp`
  (`_def`, `_apply`), `Papers.arxiv_2012_01848.abstractSaddleEquiv` (`_def`, `_apply`),
  `Papers.arxiv_2012_01848.abstract_saddle_iff_isMinOn`,
  `Papers.arxiv_2012_01848.isMinOn_iff_exists_abstract_saddle`,
  `Papers.arxiv_2012_01848.existsUnique_abstractMinOn`,
  `Papers.arxiv_2012_01848.existsUnique_abstractSaddle`,
  `Papers.arxiv_2012_01848.abstractMinOn_eq_abstractSaddle_fst`.
- Section 2: `Papers.arxiv_2012_01848.gSeminorm*`, `Papers.arxiv_2012_01848.gSeminormOpNorm*`,
  `Papers.arxiv_2012_01848.gForm_apply_le_gSeminormOpNorm_sq`, `Papers.arxiv_2012_01848.ocObj*`,
  `Papers.arxiv_2012_01848.ocMy` / `ocMu` / `ocMBilin` / `ocRhs` (`_def`, `_apply`),
  `Papers.arxiv_2012_01848.ocConstraint` / `controlToState` (`_def`, `_apply`),
  `Papers.arxiv_2012_01848.surjective_ocConstraint`,
  `Papers.arxiv_2012_01848.mem_ker_ocConstraint_iff`,
  `Papers.arxiv_2012_01848.isCoercive_ocMBilin_ker`,
  `Papers.arxiv_2012_01848.dual_eval_eq_dotProduct_repr`,
  `Papers.arxiv_2012_01848.toMatrix_dualMap`, `Papers.arxiv_2012_01848.ocDualSplitEquiv`
  (`_apply`, `_symm_apply`),
  `Papers.arxiv_2012_01848.ocDualY` / `ocDualU` / `ocDualP` (`_def`, `_apply`),
  `Papers.arxiv_2012_01848.ocDual_eval_eq`,
  `Papers.arxiv_2012_01848.ocBlockSplit` (`_def`, `_apply`),
  `Papers.arxiv_2012_01848.ocSaddleOp*`,
  `Papers.arxiv_2012_01848.ocSaddleEquiv*`, `Papers.arxiv_2012_01848.oc_optimalitySystem_iff`,
  `Papers.arxiv_2012_01848.existsUnique_ocOpt`, `Papers.arxiv_2012_01848.ocPrecondMBilin*`,
  `Papers.arxiv_2012_01848.isCoercive_ocPrecondMBilin_ker`,
  `Papers.arxiv_2012_01848.ocPrecondQ*`,
  `Papers.arxiv_2012_01848.ocPrecondQEquiv*`,
  `Papers.arxiv_2012_01848.ocPrecondQ_neg_symm_solve`,
  `Papers.arxiv_2012_01848.apply_ocPrecondQ_neg_symm_of_dualP_eq_zero`,
  `Papers.arxiv_2012_01848.erratum1_Mu_without_nu_false`,
  `Papers.arxiv_2012_01848.erratum2_ppcg_precond_sign_false`.

## Formalization Notes

- **Erratum 1 (line 256)**: $(M_u u) w := \langle u, w \rangle_U$ omits $\nu > 0$
  (`erratum1_Mu_without_nu_false`); repair `ocMu ν := ν • innerSL ℝ`.
- **Erratum 2 (lines 366–375)**: eqs. (6)–(8) write $Q g = r$ for $g = -Q^{-1} r$ and line 375
  writes $r g = (Q g) g = (\tilde M_u g_u) g_u > 0$ (`erratum2_ppcg_precond_sign_false`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2012_01848

open Optimization

open ContinuousLinearMap (fst snd inl inr)

/-! ### Reflexive Banach Adjoint & Abstract Saddle-Point Equivalence (Section 1) -/

section ReflexiveAdjoint

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Reflexive Banach-space adjoint `C^* : P →L[ℝ] StrongDual ℝ E`. -/
noncomputable def dualEvalAdjoint (C : E →L[ℝ] StrongDual ℝ P) : P →L[ℝ] StrongDual ℝ E :=
  (C.precomp ℝ).comp (NormedSpace.inclusionInDoubleDual ℝ P)
/-- Unfolding lemma for `Papers.arxiv_2012_01848.dualEvalAdjoint`. -/
theorem dualEvalAdjoint_def (C : E →L[ℝ] StrongDual ℝ P) :
    dualEvalAdjoint C = (C.precomp ℝ).comp (NormedSpace.inclusionInDoubleDual ℝ P) := rfl
/-- Evaluation formula `(C^* p) e = C e p`. -/
@[simp, grind =] theorem dualEvalAdjoint_apply (C : E →L[ℝ] StrongDual ℝ P) (p : P) (e : E) :
    dualEvalAdjoint C p e = C e p := rfl

/-- Any reflexive normed space over `ℝ` is complete. -/
theorem completeSpace_of_surjective_inclusionInDoubleDual
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P)) : CompleteSpace P :=
  (LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ)
    hPRefl).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Every real Hilbert space is reflexive via Fréchet–Riesz representation. -/
theorem surjective_inclusionInDoubleDual_of_innerProductSpace (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ; let e := InnerProductSpace.toDual ℝ H
  let p := e.symm (Φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨p, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have h1 : f p = e p (e.symm f) :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm.trans (real_inner_comm _ _)
  rw [NormedSpace.dual_def, h1, e.apply_symm_apply]
  change Φ (e (e.symm f)) = Φ f; rw [e.apply_symm_apply]

/-- Surjectivity of `C` implies `ker (dualEvalAdjoint C) = ⊥`. -/
theorem ker_dualEvalAdjoint_eq_bot {C : E →L[ℝ] StrongDual ℝ P} (hCsurj : Function.Surjective C) :
    LinearMap.ker (dualEvalAdjoint C).toLinearMap = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro p hp
  refine (NormedSpace.inclusionInDoubleDualLi ℝ (E := P)).injective
    (ContinuousLinearMap.ext fun f ↦ ?_)
  obtain ⟨e, he⟩ := hCsurj f
  have hpe : C e p = 0 := by
    rw [← dualEvalAdjoint_apply C p e, show dualEvalAdjoint C p = 0 from hp]; rfl
  change f p = f 0; rw [map_zero, ← he]; exact hpe

/-- Surjectivity of `C` implies injectivity of `Papers.arxiv_2012_01848.dualEvalAdjoint C`. -/
theorem dualEvalAdjoint_injective {C : E →L[ℝ] StrongDual ℝ P} (hCsurj : Function.Surjective C) :
    Function.Injective (dualEvalAdjoint C) :=
  LinearMap.ker_eq_bot.mp (ker_dualEvalAdjoint_eq_bot hCsurj)

/-- Closed-range theorem: `range (dualEvalAdjoint C) = (ker C)^∘` for reflexive `P`. -/
theorem range_dualEvalAdjoint_eq_orthogonalBilin_ker [CompleteSpace E]
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    {C : E →L[ℝ] StrongDual ℝ P} (hC : IsClosed (C.range : Set (StrongDual ℝ P))) :
    LinearMap.range (dualEvalAdjoint C).toLinearMap =
      (LinearMap.ker C.toLinearMap).orthogonalBilin (topDualPairing ℝ E).flip := by
  have hpre := ContinuousLinearMap.range_precomp_eq_orthogonalBilin_ker (𝕜 := ℝ) C hC
  change _ = C.ker.orthogonalBilin (topDualPairing ℝ E).flip; rw [← hpre]; ext φ
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    dualEvalAdjoint_def]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨NormedSpace.inclusionInDoubleDual ℝ P p, hp⟩,
    fun ⟨Φ, hΦ⟩ ↦ let ⟨p, hp⟩ := hPRefl Φ; ⟨p, hp ▸ hΦ⟩⟩

/-- Continuous linear equivalence `A^* : P ≃L[ℝ] StrongDual ℝ E` induced by `A : E ≃L[ℝ] P^*`
when `P` is reflexive. -/
noncomputable def dualEvalAdjointEquiv (A : E ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P)) :
    P ≃L[ℝ] StrongDual ℝ E :=
  ((LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ)
    (show Function.Surjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := P)) from hPRefl)
    ).toContinuousLinearEquiv).trans (A.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).symm

/-- `Papers.arxiv_2012_01848.dualEvalAdjointEquiv` agrees pointwise with
`Papers.arxiv_2012_01848.dualEvalAdjoint`. -/
@[simp, grind =] theorem dualEvalAdjointEquiv_apply (A : E ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P)) (p : P) :
    dualEvalAdjointEquiv A hPRefl p = dualEvalAdjoint A.toContinuousLinearMap p := by ext _; rfl

/-- Evaluation identity for the inverse of `Papers.arxiv_2012_01848.dualEvalAdjointEquiv`. -/
@[simp, grind =] theorem apply_dualEvalAdjointEquiv_symm (A : E ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (φ : StrongDual ℝ E) (e : E) : A e ((dualEvalAdjointEquiv A hPRefl).symm φ) = φ e := by
  simpa only [dualEvalAdjointEquiv_apply, dualEvalAdjoint_apply, ContinuousLinearEquiv.coe_coe]
    using DFunLike.congr_fun ((dualEvalAdjointEquiv A hPRefl).apply_symm_apply φ) e

/-- Adjoint composition identity `B^* (A^*)⁻¹ φ = φ ∘ (A⁻¹ B)`. -/
theorem dualEvalAdjoint_comp_dualEvalAdjointEquiv_symm {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] (A : E ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P)) (φ : StrongDual ℝ E) :
    dualEvalAdjoint B ((dualEvalAdjointEquiv A hPRefl).symm φ) =
      φ.comp (A.symm.toContinuousLinearMap.comp B) := by
  ext u; rw [dualEvalAdjoint_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ← apply_dualEvalAdjointEquiv_symm A hPRefl φ (A.symm (B u)),
    A.apply_symm_apply]

end ReflexiveAdjoint

section AbstractSaddlePoint

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Abstract saddle-point block operator `(x, p) ↦ (M x + C^* p, C x)` on `X × P`. -/
noncomputable def abstractSaddleOp (C : X →L[ℝ] StrongDual ℝ P) (M : X →L[ℝ] X →L[ℝ] ℝ) :
    (X × P) →L[ℝ] StrongDual ℝ X × StrongDual ℝ P :=
  (M.comp (fst ℝ X P) + (dualEvalAdjoint C).comp (snd ℝ X P)).prod (C.comp (fst ℝ X P))
/-- Unfolding lemma for `Papers.arxiv_2012_01848.abstractSaddleOp`. -/
theorem abstractSaddleOp_def (C : X →L[ℝ] StrongDual ℝ P) (M : X →L[ℝ] X →L[ℝ] ℝ) :
    abstractSaddleOp C M =
      (M.comp (fst ℝ X P) + (dualEvalAdjoint C).comp (snd ℝ X P)).prod (C.comp (fst ℝ X P)) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2012_01848.abstractSaddleOp`. -/
@[simp, grind =] theorem abstractSaddleOp_apply (C : X →L[ℝ] StrongDual ℝ P)
    (M : X →L[ℝ] X →L[ℝ] ℝ) (z : X × P) :
    abstractSaddleOp C M z = (M z.1 + dualEvalAdjoint C z.2, C z.1) := rfl

private lemma set_constraint_eq_affine_ker (C : X →L[ℝ] StrongDual ℝ P) (c : StrongDual ℝ P)
    {x₀ : X} (hx₀ : C x₀ + c = 0) :
    {z : X | C z + c = 0} = {z : X | z - x₀ ∈ LinearMap.ker C.toLinearMap} := by
  ext z; simp only [Set.mem_ofPred_eq, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
    sub_eq_zero, eq_neg_of_add_eq_zero_right hx₀, ← sub_eq_add_neg]

/-- Continuous linear equivalence `(X × P) ≃L[ℝ] StrongDual ℝ X × StrongDual ℝ P`. -/
noncomputable def abstractSaddleEquiv [CompleteSpace X]
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    {C : X →L[ℝ] StrongDual ℝ P} (hCsurj : Function.Surjective C) {M : X →L[ℝ] X →L[ℝ] ℝ}
    (hM_coerc : IsCoercive (M.bilinearComp (LinearMap.ker C.toLinearMap).subtypeL
      (LinearMap.ker C.toLinearMap).subtypeL)) : (X × P) ≃L[ℝ] StrongDual ℝ X × StrongDual ℝ P := by
  have : CompleteSpace P := completeSpace_of_surjective_inclusionInDoubleDual hPRefl
  have hinj : (abstractSaddleOp C M).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']; rintro ⟨x, p⟩ hzp
    have h1 : M x + dualEvalAdjoint C p = 0 := congrArg Prod.fst hzp
    have h2 : C x = 0 := congrArg Prod.snd hzp
    have hx0 : x = 0 := by
      by_contra hne
      have hpos : 0 < M x x := lt_of_lt_of_le (mul_pos (mul_pos hM_coerc.choose_spec.1
        (norm_pos_iff.mpr hne)) (norm_pos_iff.mpr hne)) (hM_coerc.choose_spec.2 ⟨x, h2⟩)
      have hv := DFunLike.congr_fun h1 x
      rw [add_apply, dualEvalAdjoint_apply, h2, zero_apply, add_zero, zero_apply] at hv; linarith
    exact Prod.ext hx0 (dualEvalAdjoint_injective hCsurj
      (by rw [hx0, map_zero, zero_add] at h1; exact h1.trans (map_zero _).symm))
  have hsurj : (abstractSaddleOp C M).range = ⊤ := by
    rw [LinearMap.range_eq_top]; rintro ⟨f, g⟩; obtain ⟨x₀, hx₀⟩ := hCsurj g
    set V := LinearMap.ker C.toLinearMap
    have hV : CompleteSpace V := (ContinuousLinearMap.isClosed_ker C).completeSpace_coe
    set u := hM_coerc.solutionOfFunctional ((f - M x₀).comp V.subtypeL)
    set x := x₀ + V.subtypeL u
    have hCx : C x = g := by
      change C (x₀ + V.subtypeL u) = g
      rw [map_add, show C (V.subtypeL u) = 0 from u.2, add_zero, hx₀]
    have hCcl : IsClosed (C.range : Set (StrongDual ℝ P)) :=
      (Set.eq_univ_iff_forall.mpr hCsurj : (C.range : Set (StrongDual ℝ P)) = Set.univ) ▸
        isClosed_univ
    have horth : f - M x ∈ V.orthogonalBilin (topDualPairing ℝ X).flip :=
      Submodule.mem_orthogonalBilin.mpr fun w hw ↦ by
        have hs := hM_coerc.apply_solutionOfFunctional_eq ((f - M x₀).comp V.subtypeL) ⟨w, hw⟩
        simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
          Submodule.coe_subtype, ContinuousLinearMap.comp_apply, sub_apply] at hs
        simp only [LinearMap.flip_apply, topDualPairing_apply, sub_apply, x, map_add, add_apply,
          Submodule.coe_subtypeL, Submodule.coe_subtype]; linarith
    obtain ⟨p, hp⟩ := (range_dualEvalAdjoint_eq_orthogonalBilin_ker hPRefl hCcl).symm ▸ horth
    exact ⟨(x, p), Prod.ext (by
      change M x + dualEvalAdjoint C p = f
      rw [show dualEvalAdjoint C p = f - M x from hp, add_sub_cancel]) hCx⟩
  exact (ContinuousLinearEquiv.ofBijective (abstractSaddleOp C M) hinj hsurj :
    (X × P) ≃L[ℝ] StrongDual ℝ X × StrongDual ℝ P)

/-- Unfolding lemma for `Papers.arxiv_2012_01848.abstractSaddleEquiv`. -/
theorem abstractSaddleEquiv_def [CompleteSpace X]
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    {C : X →L[ℝ] StrongDual ℝ P} (hCsurj : Function.Surjective C) {M : X →L[ℝ] X →L[ℝ] ℝ}
    (hM_coerc : IsCoercive (M.bilinearComp (LinearMap.ker C.toLinearMap).subtypeL
      (LinearMap.ker C.toLinearMap).subtypeL)) :
    ⇑(abstractSaddleEquiv hPRefl hCsurj hM_coerc) = abstractSaddleOp C M := rfl

/-- Evaluation formula for `Papers.arxiv_2012_01848.abstractSaddleEquiv`. -/
@[simp, grind =] theorem abstractSaddleEquiv_apply [CompleteSpace X]
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    {C : X →L[ℝ] StrongDual ℝ P} (hCsurj : Function.Surjective C) {M : X →L[ℝ] X →L[ℝ] ℝ}
    (hM_coerc : IsCoercive (M.bilinearComp (LinearMap.ker C.toLinearMap).subtypeL
      (LinearMap.ker C.toLinearMap).subtypeL)) (z : X × P) :
    abstractSaddleEquiv hPRefl hCsurj hM_coerc z = (M z.1 + dualEvalAdjoint C z.2, C z.1) := rfl

section AbstractSaddleTheorems

variable {C : X →L[ℝ] StrongDual ℝ P} {M : X →L[ℝ] X →L[ℝ] ℝ}
  (hM_coerc : IsCoercive (M.bilinearComp (LinearMap.ker C.toLinearMap).subtypeL
    (LinearMap.ker C.toLinearMap).subtypeL))
include hM_coerc

private lemma hpsd_ker : ∀ v ∈ LinearMap.ker C.toLinearMap, 0 ≤ M v v := fun v hv ↦ by
  simpa [ContinuousLinearMap.bilinearComp_apply] using hM_coerc.apply_self_nonneg ⟨v, hv⟩

/-- Equivalence between eq. (2) and constrained minimization eq. (1) with multiplier equation. -/
theorem abstract_saddle_iff_isMinOn (hM_symm : ∀ u v : X, M u v = M v u)
    (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) (c : StrongDual ℝ P) (x : X) (p : P) :
    (ℓ₀ + M x + dualEvalAdjoint C p = 0 ∧ C x + c = 0) ↔
      (C x + c = 0 ∧ IsMinOn (bilinQuadratic q₀ ℓ₀ M) {z : X | C z + c = 0} x ∧
        dualEvalAdjoint C p = -(ℓ₀ + M x)) := by
  refine ⟨fun ⟨heq, hCx⟩ ↦ ?_, fun ⟨hCx, _, hp⟩ ↦ ⟨by rw [hp, add_neg_cancel], hCx⟩⟩
  have hp : dualEvalAdjoint C p = -(ℓ₀ + M x) := eq_neg_of_add_eq_zero_right heq
  refine ⟨hCx, ?_, hp⟩; rw [set_constraint_eq_affine_ker C c hCx]
  refine (isMinOn_bilinQuadratic_affine_iff q₀ ℓ₀ hM_symm (hpsd_ker hM_coerc)
    (by simp : x - x ∈ LinearMap.ker C.toLinearMap)).mpr fun v hv ↦ ?_
  have hCv : C v = 0 := hv
  rw [← add_apply, show (ℓ₀ + M x) v = -(dualEvalAdjoint C p v) by rw [hp, neg_apply, neg_neg],
    dualEvalAdjoint_apply, hCv, zero_apply, neg_zero]

variable [CompleteSpace X]

/-- Under reflexivity of `P` and surjectivity of `C`, `x` solves eq. (1) iff `∃ p`, `(x, p)`
solves eq. (2). -/
theorem isMinOn_iff_exists_abstract_saddle
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (hCsurj : Function.Surjective C) (hM_symm : ∀ u v : X, M u v = M v u)
    (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) (c : StrongDual ℝ P) (x : X) :
    (C x + c = 0 ∧ IsMinOn (bilinQuadratic q₀ ℓ₀ M) {z : X | C z + c = 0} x) ↔
      ∃ p : P, ℓ₀ + M x + dualEvalAdjoint C p = 0 ∧ C x + c = 0 := by
  have hCcl : IsClosed (C.range : Set (StrongDual ℝ P)) :=
    (Set.eq_univ_iff_forall.mpr hCsurj : (C.range : Set (StrongDual ℝ P)) = Set.univ) ▸
      isClosed_univ
  refine ⟨fun ⟨hCx, hmin⟩ ↦ ?_, fun ⟨p, hp⟩ ↦
    let h := (abstract_saddle_iff_isMinOn hM_coerc hM_symm q₀ ℓ₀ c x p).mp hp; ⟨h.1, h.2.1⟩⟩
  have hset := set_constraint_eq_affine_ker C c hCx; rw [hset] at hmin
  obtain ⟨p, hp⟩ := (range_dualEvalAdjoint_eq_orthogonalBilin_ker hPRefl hCcl).symm ▸
    Submodule.neg_mem _ ((isMinOn_bilinQuadratic_affine_iff_mem_orthogonal q₀ ℓ₀ hM_symm
      (hpsd_ker hM_coerc) (by simp : x - x ∈ LinearMap.ker C.toLinearMap)).mp hmin)
  exact ⟨p, (abstract_saddle_iff_isMinOn hM_coerc hM_symm q₀ ℓ₀ c x p).mpr ⟨hCx, hset ▸ hmin, hp⟩⟩

/-- Existence and uniqueness of the constrained minimizer solving eq. (1). -/
theorem existsUnique_abstractMinOn (hCsurj : Function.Surjective C)
    (hM_symm : ∀ u v : X, M u v = M v u) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) (c : StrongDual ℝ P) :
    ∃! x : X, C x + c = 0 ∧ IsMinOn (bilinQuadratic q₀ ℓ₀ M) {z : X | C z + c = 0} x := by
  obtain ⟨x₀, hx₀⟩ := hCsurj (-c)
  have hset := set_constraint_eq_affine_ker C c (by rw [hx₀, neg_add_cancel])
  have hiff : ∀ x : X, (C x + c = 0 ∧ IsMinOn (bilinQuadratic q₀ ℓ₀ M) {z : X | C z + c = 0} x) ↔
      (x - x₀ ∈ LinearMap.ker C.toLinearMap ∧
        IsMinOn (bilinQuadratic q₀ ℓ₀ M) {z : X | z - x₀ ∈ LinearMap.ker C.toLinearMap} x) :=
    fun x ↦ by have h' := hset; rw [Set.ext_iff] at h'
               rw [show C x + c = 0 ↔ x - x₀ ∈ LinearMap.ker C.toLinearMap from by
                 simpa only [Set.mem_ofPred_eq] using h' x, hset]
  simp only [hiff]; exact existsUnique_isMinOn_bilinQuadratic_affine q₀ ℓ₀ hM_symm
    (ContinuousLinearMap.isClosed_ker C) hM_coerc x₀

/-- Existence and uniqueness of the saddle-point solution `(x, p)` of eq. (2). -/
theorem existsUnique_abstractSaddle
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (hCsurj : Function.Surjective C) (ℓ₀ : StrongDual ℝ X) (c : StrongDual ℝ P) :
    ∃! z : X × P, ℓ₀ + M z.1 + dualEvalAdjoint C z.2 = 0 ∧ C z.1 + c = 0 := by
  let e := abstractSaddleEquiv hPRefl hCsurj hM_coerc
  have hf : M (e.symm (-ℓ₀, -c)).1 + dualEvalAdjoint C (e.symm (-ℓ₀, -c)).2 = -ℓ₀ :=
    congrArg Prod.fst (e.apply_symm_apply (-ℓ₀, -c))
  have hs : C (e.symm (-ℓ₀, -c)).1 = -c := congrArg Prod.snd (e.apply_symm_apply (-ℓ₀, -c))
  refine ⟨e.symm (-ℓ₀, -c), ⟨by rw [add_assoc, hf, add_neg_cancel], by rw [hs, neg_add_cancel]⟩,
    fun z ⟨hz1, hz2⟩ ↦ (e.eq_symm_apply).mpr (Prod.ext (ContinuousLinearMap.ext fun v ↦ by
      have hv := DFunLike.congr_fun hz1 v; simp only [add_apply, zero_apply] at hv
      change M z.1 v + dualEvalAdjoint C z.2 v = (-ℓ₀) v; simp only [neg_apply]; linarith)
      (by change C z.1 = -c; exact eq_neg_of_add_eq_zero_left hz2))⟩

/-- The unique minimizer of eq. (1) equals the primal component of any solution of eq. (2). -/
theorem abstractMinOn_eq_abstractSaddle_fst (hCsurj : Function.Surjective C)
    (hM_symm : ∀ u v : X, M u v = M v u) (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) (c : StrongDual ℝ P)
    {x : X} {z : X × P}
    (hx : C x + c = 0 ∧ IsMinOn (bilinQuadratic q₀ ℓ₀ M) {w : X | C w + c = 0} x)
    (hz : ℓ₀ + M z.1 + dualEvalAdjoint C z.2 = 0 ∧ C z.1 + c = 0) : x = z.1 :=
  (existsUnique_abstractMinOn hM_coerc hCsurj hM_symm q₀ ℓ₀ c).unique hx
    (let h := (abstract_saddle_iff_isMinOn hM_coerc hM_symm q₀ ℓ₀ c z.1 z.2).mp hz; ⟨h.1, h.2.1⟩)

end AbstractSaddleTheorems

end AbstractSaddlePoint

/-! ### Observation Seminorm, Optimal Control Problem, & Dual-Basis Remark (Section 2) -/

section ObservationSeminorm

variable {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma cauchy_schwarz_symm_psd {gForm : Y →L[ℝ] Y →L[ℝ] ℝ}
    (hg_symm : ∀ u v : Y, gForm u v = gForm v u) (hg_psd : ∀ y : Y, 0 ≤ gForm y y) (u v : Y) :
    gForm u v ^ 2 ≤ gForm u u * gForm v v := by
  rcases eq_or_lt_of_le (hg_psd v) with hvv0 | hvvpos
  · have h0 : gForm u v = 0 := by
      by_contra hne; have hnn := hg_psd (u + ((-gForm u u - 1) / (2 * gForm u v)) • v)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hg_symm v u, ← hvv0,
        mul_zero, add_zero] at hnn
      linarith [show gForm u u + 2 * ((-gForm u u - 1) / (2 * gForm u v)) * gForm u v = -1 by
        field_simp [hne]; ring]
    rw [h0, ← hvv0]; simp
  · have hnn := hg_psd (gForm v v • u - gForm u v • v)
    rw [show gForm (gForm v v • u - gForm u v • v) (gForm v v • u - gForm u v • v) =
        gForm v v * (gForm u u * gForm v v - gForm u v ^ 2) by
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hg_symm v u]; ring] at hnn
    linarith [nonneg_of_mul_nonneg_right hnn hvvpos]

/-- Observation seminorm `‖v‖_G = √(gForm v v)`. -/
noncomputable def gSeminorm (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (v : Y) : ℝ := Real.sqrt (gForm v v)
/-- Unfolding lemma for `Papers.arxiv_2012_01848.gSeminorm`. -/
theorem gSeminorm_def (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (v : Y) :
    gSeminorm gForm v = Real.sqrt (gForm v v) := rfl
/-- Nonnegativity of `Papers.arxiv_2012_01848.gSeminorm`. -/
theorem gSeminorm_nonneg (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (v : Y) : 0 ≤ gSeminorm gForm v :=
  Real.sqrt_nonneg _
/-- Squaring identity `‖v‖_G² = gForm v v` for PSD `gForm`. -/
theorem gSeminorm_sq {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_psd : ∀ y : Y, 0 ≤ gForm y y) (v : Y) :
    gSeminorm gForm v ^ 2 = gForm v v := Real.sq_sqrt (hg_psd v)
/-- Absolute homogeneity of `Papers.arxiv_2012_01848.gSeminorm`. -/
theorem gSeminorm_smul (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (c : ℝ) (v : Y) :
    gSeminorm gForm (c • v) = |c| * gSeminorm gForm v := by
  rw [gSeminorm_def, gSeminorm_def]; simp only [map_smul, smul_apply, smul_eq_mul]
  rw [show c * (c * gForm v v) = c ^ 2 * gForm v v by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
/-- Triangle inequality for `Papers.arxiv_2012_01848.gSeminorm` when `gForm` is symmetric PSD. -/
theorem gSeminorm_add_le {gForm : Y →L[ℝ] Y →L[ℝ] ℝ}
    (hg_symm : ∀ u v : Y, gForm u v = gForm v u) (hg_psd : ∀ y : Y, 0 ≤ gForm y y) (u v : Y) :
    gSeminorm gForm (u + v) ≤ gSeminorm gForm u + gSeminorm gForm v := by
  have habs : gForm u v ≤ gSeminorm gForm u * gSeminorm gForm v := (le_abs_self _).trans
    ((sq_le_sq.mp (by rw [mul_pow, gSeminorm_sq hg_psd, gSeminorm_sq hg_psd]
                      exact cauchy_schwarz_symm_psd hg_symm hg_psd u v)).trans_eq
      (abs_of_nonneg (mul_nonneg (gSeminorm_nonneg gForm u) (gSeminorm_nonneg gForm v))))
  rw [gSeminorm_def, ← Real.sqrt_sq
    (add_nonneg (gSeminorm_nonneg gForm u) (gSeminorm_nonneg gForm v))]
  refine Real.sqrt_le_sqrt (by
    simp only [map_add, add_apply, hg_symm v u]
    rw [add_sq, gSeminorm_sq hg_psd, gSeminorm_sq hg_psd]; linarith)

variable {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]

/-- Induced operator seminorm `‖S‖_{U → G} = inf {K ≥ 0 | ∀ u, ‖S u‖_G ≤ K ‖u‖_U}`. -/
noncomputable def gSeminormOpNorm (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (S : U →L[ℝ] Y) : ℝ :=
  sInf {K : ℝ | 0 ≤ K ∧ ∀ u : U, gSeminorm gForm (S u) ≤ K * ‖u‖}
/-- Unfolding lemma for `Papers.arxiv_2012_01848.gSeminormOpNorm`. -/
theorem gSeminormOpNorm_def (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (S : U →L[ℝ] Y) :
    gSeminormOpNorm gForm S =
      sInf {K : ℝ | 0 ≤ K ∧ ∀ u : U, gSeminorm gForm (S u) ≤ K * ‖u‖} := rfl
private lemma gSeminormOpNorm_set_nonempty (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (S : U →L[ℝ] Y) :
    {K : ℝ | 0 ≤ K ∧ ∀ u : U, gSeminorm gForm (S u) ≤ K * ‖u‖}.Nonempty :=
  ⟨Real.sqrt ‖gForm‖ * ‖S‖, mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), fun u ↦ by
    have h1 : gForm (S u) (S u) ≤ ‖gForm‖ * ‖S u‖ ^ 2 := by
      have h := (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using gForm.le_opNorm₂ (S u) (S u))
      nlinarith
    rw [gSeminorm_def, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt ‖gForm‖ * ‖S‖ * ‖u‖)]
    refine Real.sqrt_le_sqrt (by
      rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg gForm)]
      nlinarith [norm_nonneg gForm, norm_nonneg S, norm_nonneg u,
        pow_le_pow_left₀ (norm_nonneg (S u)) (S.le_opNorm u) 2])⟩
/-- Nonnegativity of `Papers.arxiv_2012_01848.gSeminormOpNorm`. -/
theorem gSeminormOpNorm_nonneg (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (S : U →L[ℝ] Y) :
    0 ≤ gSeminormOpNorm gForm S := le_csInf (gSeminormOpNorm_set_nonempty gForm S) (fun _ hK ↦ hK.1)
/-- Operator seminorm bound `‖S u‖_G ≤ ‖S‖_{U → G} ‖u‖`. -/
theorem gSeminorm_apply_le_gSeminormOpNorm (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (S : U →L[ℝ] Y) (u : U) :
    gSeminorm gForm (S u) ≤ gSeminormOpNorm gForm S * ‖u‖ := by
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
  · obtain ⟨_, _, hK⟩ := gSeminormOpNorm_set_nonempty gForm S
    have h0 : gSeminorm gForm (S u) ≤ 0 := by simpa [← hu0] using hK u
    rwa [← hu0, mul_zero]
  · rw [← div_le_iff₀ hupos]
    exact le_csInf (gSeminormOpNorm_set_nonempty gForm S)
      fun _ hK ↦ (div_le_iff₀ hupos).mpr (hK.2 u)
/-- Characterization of upper bounds on `Papers.arxiv_2012_01848.gSeminormOpNorm`. -/
theorem gSeminormOpNorm_le_iff (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (S : U →L[ℝ] Y) {K : ℝ} (hK : 0 ≤ K) :
    gSeminormOpNorm gForm S ≤ K ↔ ∀ u : U, gSeminorm gForm (S u) ≤ K * ‖u‖ :=
  ⟨fun h u ↦ (gSeminorm_apply_le_gSeminormOpNorm gForm S u).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg u)),
   fun h ↦ csInf_le ⟨0, fun _ hM ↦ hM.1⟩ ⟨hK, h⟩⟩
/-- Quadratic bound `gForm (S u) (S u) ≤ ‖S‖_{U → G}² ⟪u, u⟫` on an inner product space. -/
theorem gForm_apply_le_gSeminormOpNorm_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    (S : V →L[ℝ] Y) (u : V) :
    gForm (S u) (S u) ≤ gSeminormOpNorm gForm S ^ 2 * ⟪u, u⟫_ℝ := by
  have h2 := pow_le_pow_left₀ (gSeminorm_nonneg gForm (S u))
    (gSeminorm_apply_le_gSeminormOpNorm gForm S u) 2
  rwa [gSeminorm_sq hg_psd, mul_pow, ← real_inner_self_eq_norm_sq] at h2
end ObservationSeminorm

section OptimalControlProblem
variable {Y U : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
/-- Quadratic tracking objective of eq. (3). -/
noncomputable def ocObj (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (y_d : Y) (u_d : U)
    (x : Y × U) : ℝ :=
  (1 / 2 : ℝ) * gForm (x.1 - y_d) (x.1 - y_d) + (ν / 2 : ℝ) * ⟪x.2 - u_d, x.2 - u_d⟫_ℝ
/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocObj`. -/
theorem ocObj_def (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (y_d : Y) (u_d : U) (x : Y × U) :
    ocObj gForm ν y_d u_d x =
      (1 / 2 : ℝ) * gForm (x.1 - y_d) (x.1 - y_d) + (ν / 2 : ℝ) * ⟪x.2 - u_d, x.2 - u_d⟫_ℝ := rfl
/-- Evaluation of `Papers.arxiv_2012_01848.ocObj` at a pair `(y, u)`. -/
@[simp, grind =] theorem ocObj_apply (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (y_d : Y) (u_d : U)
    (y : Y) (u : U) : ocObj gForm ν y_d u_d (y, u) =
      (1 / 2 : ℝ) * gForm (y - y_d) (y - y_d) + (ν / 2 : ℝ) * ⟪u - u_d, u - u_d⟫_ℝ := rfl
/-- Seminorm form `(1/2) ‖y - y_d‖_G² + (ν/2) ‖u - u_d‖²` of eq. (3). -/
theorem ocObj_eq_gSeminorm_sq {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    (ν : ℝ) (y_d : Y) (u_d : U) (y : Y) (u : U) :
    ocObj gForm ν y_d u_d (y, u) =
      (1 / 2 : ℝ) * gSeminorm gForm (y - y_d) ^ 2 + (ν / 2 : ℝ) * ‖u - u_d‖ ^ 2 := by
  rw [ocObj_apply, gSeminorm_sq hg_psd, real_inner_self_eq_norm_sq]

/-- State block Hessian `M_y : Y →L[ℝ] StrongDual ℝ Y`. -/
def ocMy (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) : Y →L[ℝ] StrongDual ℝ Y := gForm
/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocMy`. -/
theorem ocMy_def (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) : ocMy gForm = gForm := rfl
/-- Pointwise evaluation of `Papers.arxiv_2012_01848.ocMy`. -/
@[simp, grind =] theorem ocMy_apply (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (y v : Y) :
    ocMy gForm y v = gForm y v := rfl
/-- Repaired control block Hessian `M_u := ν • innerSL ℝ` (repairing Erratum 1, line 256). -/
noncomputable def ocMu (ν : ℝ) : U →L[ℝ] StrongDual ℝ U := ν • innerSL ℝ
/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocMu`. -/
theorem ocMu_def (ν : ℝ) : ocMu (U := U) ν = ν • innerSL ℝ := rfl
/-- Pointwise evaluation `(ocMu ν u) w = ν * ⟪u, w⟫`. -/
@[simp, grind =] theorem ocMu_apply (ν : ℝ) (u w : U) : ocMu ν u w = ν * ⟪u, w⟫_ℝ := rfl

/-- Block-diagonal primal Hessian `M = diag(M_y, M_u)` of eq. (4). -/
noncomputable def ocMBilin (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) : (Y × U) →L[ℝ] (Y × U) →L[ℝ] ℝ :=
  ((fst ℝ Y U).precomp ℝ).comp ((ocMy gForm).comp (fst ℝ Y U)) +
    ((snd ℝ Y U).precomp ℝ).comp ((ocMu ν).comp (snd ℝ Y U))
/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocMBilin`. -/
theorem ocMBilin_def (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) :
    ocMBilin gForm ν = ((fst ℝ Y U).precomp ℝ).comp ((ocMy gForm).comp (fst ℝ Y U)) +
      ((snd ℝ Y U).precomp ℝ).comp ((ocMu ν).comp (snd ℝ Y U)) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2012_01848.ocMBilin`. -/
@[simp, grind =] theorem ocMBilin_apply (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (x v : Y × U) :
    ocMBilin gForm ν x v = gForm x.1 v.1 + ν * ⟪x.2, v.2⟫_ℝ := rfl
/-- Symmetry of `Papers.arxiv_2012_01848.ocMBilin` when `gForm` is symmetric. -/
theorem ocMBilin_symm {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (ν : ℝ) (u v : Y × U) : ocMBilin gForm ν u v = ocMBilin gForm ν v u := by
  simp only [ocMBilin_apply, hg_symm u.1 v.1, real_inner_comm u.2 v.2]
/-- Positive semidefiniteness of `Papers.arxiv_2012_01848.ocMBilin` for PSD `gForm` and `ν ≥ 0`.
-/
theorem ocMBilin_nonneg {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    {ν : ℝ} (hν : 0 ≤ ν) (x : Y × U) : 0 ≤ ocMBilin gForm ν x x :=
  add_nonneg (hg_psd x.1) (mul_nonneg hν real_inner_self_nonneg)

/-- Primal linear right-hand side `s_x = (s_y, s_u) : StrongDual ℝ (Y × U)` of eq. (4). -/
noncomputable def ocRhs (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (y_d : Y) (u_d : U) :
    StrongDual ℝ (Y × U) := (ocMy gForm y_d).coprod (ocMu ν u_d)
/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocRhs`. -/
theorem ocRhs_def (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (y_d : Y) (u_d : U) :
    ocRhs gForm ν y_d u_d = (ocMy gForm y_d).coprod (ocMu ν u_d) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2012_01848.ocRhs`. -/
@[simp, grind =] theorem ocRhs_apply (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (y_d : Y) (u_d : U)
    (x : Y × U) : ocRhs gForm ν y_d u_d x = gForm y_d x.1 + ν * ⟪u_d, x.2⟫_ℝ := rfl
/-- Expansion of `Papers.arxiv_2012_01848.ocObj` as a `Optimization.bilinQuadratic` plus a
constant. -/
theorem ocObj_eq_bilinQuadratic_add {gForm : Y →L[ℝ] Y →L[ℝ] ℝ}
    (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁) (ν : ℝ) (y_d : Y) (u_d : U) (x : Y × U) :
    ocObj gForm ν y_d u_d x =
      bilinQuadratic 0 (-ocRhs gForm ν y_d u_d) (ocMBilin gForm ν) x + ocObj gForm ν y_d u_d 0 := by
  rw [bilinQuadratic_def, ocObj_def, ocObj_def]
  simp only [zero_add, neg_apply, ocRhs_apply, ocMBilin_apply, map_sub, sub_apply,
    Prod.fst_zero, Prod.snd_zero, map_zero, zero_apply, inner_zero_left, inner_zero_right,
    inner_sub_left, inner_sub_right, hg_symm y_d x.1, real_inner_comm u_d x.2]; ring
/-- Minimizing `Papers.arxiv_2012_01848.ocObj` on `S` is equivalent to minimizing its
`bilinQuadratic`. -/
theorem isMinOn_ocObj_iff_bilinQuadratic {gForm : Y →L[ℝ] Y →L[ℝ] ℝ}
    (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁) (ν : ℝ) (y_d : Y) (u_d : U)
    (S : Set (Y × U)) (x : Y × U) :
    IsMinOn (ocObj gForm ν y_d u_d) S x ↔
      IsMinOn (bilinQuadratic 0 (-ocRhs gForm ν y_d u_d) (ocMBilin gForm ν)) S x := by
  constructor <;> intro hmin z hz <;> have hle := hmin hz <;> change _ ≤ _ at hle ⊢ <;>
    rw [ocObj_eq_bilinQuadratic_add hg_symm ν y_d u_d x,
      ocObj_eq_bilinQuadratic_add hg_symm ν y_d u_d z] at * <;> linarith

end OptimalControlProblem

section OptimalControlConstraint

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- State-equation constraint operator `C(y, u) = A y - B u`. -/
noncomputable def ocConstraint (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    (Y × U) →L[ℝ] StrongDual ℝ P := A.toContinuousLinearMap.comp (fst ℝ Y U) - B.comp (snd ℝ Y U)
/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocConstraint`. -/
theorem ocConstraint_def (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    ocConstraint A B = A.toContinuousLinearMap.comp (fst ℝ Y U) - B.comp (snd ℝ Y U) := rfl
/-- Pointwise evaluation `ocConstraint A B (y, u) = A y - B u`. -/
@[simp, grind =] theorem ocConstraint_apply (A : Y ≃L[ℝ] StrongDual ℝ P)
    (B : U →L[ℝ] StrongDual ℝ P) (x : Y × U) : ocConstraint A B x = A x.1 - B x.2 := rfl

/-- Bounded control-to-state mapping `S := A⁻¹ B : U →L[ℝ] Y`. -/
noncomputable def controlToState (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    U →L[ℝ] Y := A.symm.toContinuousLinearMap.comp B
/-- Unfolding lemma for `Papers.arxiv_2012_01848.controlToState`. -/
theorem controlToState_def (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    controlToState A B = A.symm.toContinuousLinearMap.comp B := rfl
/-- Pointwise evaluation `controlToState A B u = A⁻¹ (B u)`. -/
@[simp, grind =] theorem controlToState_apply (A : Y ≃L[ℝ] StrongDual ℝ P)
    (B : U →L[ℝ] StrongDual ℝ P) (u : U) : controlToState A B u = A.symm (B u) := rfl

/-- Surjectivity of the state-equation constraint operator `Papers.arxiv_2012_01848.ocConstraint A
B`. -/
theorem surjective_ocConstraint (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    Function.Surjective (ocConstraint A B) := fun f ↦ ⟨(A.symm f, 0), by simp⟩

/-- Kernel characterization `(y, u) ∈ ker C ↔ y = S u`. -/
theorem mem_ker_ocConstraint_iff (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (x : Y × U) :
    x ∈ LinearMap.ker (ocConstraint A B).toLinearMap ↔ x.1 = controlToState A B x.2 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ocConstraint_apply, sub_eq_zero,
    controlToState_apply, A.eq_symm_apply]

private lemma norm_ker_ocConstraint_le (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (x : LinearMap.ker (ocConstraint A B).toLinearMap) :
    ‖x‖ ^ 2 ≤ (‖controlToState A B‖ + 1) ^ 2 * (‖x.1.2‖ * ‖x.1.2‖) := by
  set S := controlToState A B
  have hny : ‖x.1.1‖ ≤ ‖S‖ * ‖x.1.2‖ := by
    rw [(mem_ker_ocConstraint_iff A B x.1).mp x.2]; exact S.le_opNorm x.1.2
  have hnx : ‖x‖ ≤ (‖S‖ + 1) * ‖x.1.2‖ := max_le (hny.trans (by nlinarith [norm_nonneg x.1.2]))
    (le_mul_of_one_le_left (norm_nonneg x.1.2) (by linarith [norm_nonneg S]))
  have h2 := pow_le_pow_left₀ (norm_nonneg x) hnx 2; rwa [mul_pow, sq ‖x.1.2‖] at h2

end OptimalControlConstraint

/-- Coercivity of `Papers.arxiv_2012_01848.ocMBilin` on `ker (ocConstraint A B)` for `gForm` PSD,
`ν > 0`. -/
theorem isCoercive_ocMBilin_ker {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν : ℝ} (hν : 0 < ν) :
    IsCoercive ((ocMBilin gForm ν).bilinearComp
      (LinearMap.ker (ocConstraint A B).toLinearMap).subtypeL
      (LinearMap.ker (ocConstraint A B).toLinearMap).subtypeL) := by
  have hKpos : 0 < (‖controlToState A B‖ + 1) ^ 2 := by positivity
  refine ⟨ν / (‖controlToState A B‖ + 1) ^ 2, div_pos hν hKpos, fun x ↦ ?_⟩
  have hsq := norm_ker_ocConstraint_le A B x
  rw [← sq ‖x.1.2‖, ← real_inner_self_eq_norm_sq x.1.2] at hsq
  have hlow : ν / (‖controlToState A B‖ + 1) ^ 2 * ‖x‖ * ‖x‖ ≤ ν * ⟪x.1.2, x.1.2⟫_ℝ := by
    rw [mul_assoc, ← sq, div_mul_eq_mul_div, div_le_iff₀ hKpos]; nlinarith
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, ocMBilin_apply] using hlow.trans (le_add_of_nonneg_left (hg_psd x.1.1))

section DualBasisRemark

/-- Coordinate pairing formula of Remark (line 276):
`l v = (b.dualBasis.equivFun l) ⬝ᵥ (b.equivFun v)`. -/
theorem dual_eval_eq_dotProduct_repr {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (l : Module.Dual ℝ V) (v : V) :
    l v = (b.dualBasis.equivFun l) ⬝ᵥ (b.equivFun v) := by
  calc l v = l (∑ i : ι, b.equivFun v i • b i) := by rw [b.sum_equivFun]
    _ = ∑ i : ι, b.dualBasis.equivFun l i * b.equivFun v i := by
        simp only [map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [b.dualBasis_equivFun, mul_comm]
    _ = (b.dualBasis.equivFun l) ⬝ᵥ (b.equivFun v) := rfl

/-- Coordinate matrix transpose formula of Remark (line 276) for `L.dualMap`. -/
theorem toMatrix_dualMap {V₁ V₂ ι₁ ι₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (b₁ : Module.Basis ι₁ ℝ V₁) (b₂ : Module.Basis ι₂ ℝ V₂) (L : V₁ →ₗ[ℝ] V₂) :
    LinearMap.toMatrix b₂.dualBasis b₁.dualBasis L.dualMap = (LinearMap.toMatrix b₁ b₂ L)ᵀ := by
  rw [LinearMap.dualMap_def]; exact LinearMap.toMatrix_transpose L

end DualBasisRemark

section OptimalControlSaddle

section DualSplit

variable (Y U P : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Canonical isomorphism `(Y^* × U^*) × P^* ≃L[ℝ] ((Y × U) × P)^*`. -/
noncomputable def ocDualSplitEquiv :
    ((StrongDual ℝ Y × StrongDual ℝ U) × StrongDual ℝ P) ≃L[ℝ] StrongDual ℝ ((Y × U) × P) :=
  let toM := ((fst ℝ Y U).comp (fst ℝ (Y × U) P)).precomp ℝ ∘L
      (fst ℝ (StrongDual ℝ Y) (StrongDual ℝ U) ∘L fst ℝ _ (StrongDual ℝ P)) +
    ((snd ℝ Y U).comp (fst ℝ (Y × U) P)).precomp ℝ ∘L
      (snd ℝ (StrongDual ℝ Y) (StrongDual ℝ U) ∘L fst ℝ _ (StrongDual ℝ P)) +
    (snd ℝ (Y × U) P).precomp ℝ ∘L snd ℝ (StrongDual ℝ Y × StrongDual ℝ U) (StrongDual ℝ P)
  let invM := (((inl ℝ (Y × U) P).comp (inl ℝ Y U)).precomp ℝ |>.prod
      (((inl ℝ (Y × U) P).comp (inr ℝ Y U)).precomp ℝ)).prod ((inr ℝ (Y × U) P).precomp ℝ)
  { toLinearMap := toM.toLinearMap, invFun := invM, continuous_toFun := toM.continuous
    continuous_invFun := invM.continuous
    left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Prod.ext (Prod.ext (ContinuousLinearMap.ext fun _ ↦ by
      simp [toM, invM]) (ContinuousLinearMap.ext fun _ ↦ by simp [toM, invM]))
      (ContinuousLinearMap.ext fun _ ↦ by simp [toM, invM])
    right_inv := fun r ↦ ContinuousLinearMap.ext fun ⟨⟨y, u⟩, p⟩ ↦ by
      have hd : ((y, u), p) = ((y, 0), (0 : P)) + ((0, u), (0 : P)) + ((0, 0), p) := by ext <;> simp
      change r ((y, 0), 0) + r ((0, u), 0) + r ((0, 0), p) = r ((y, u), p)
      conv_rhs => rw [hd, map_add, map_add] }

variable {Y U P}
/-- State-space dual projection `r ↦ (y ↦ r ((y, 0), 0))` of `r : StrongDual ℝ ((Y × U) × P)`. -/
def ocDualY (r : StrongDual ℝ ((Y × U) × P)) : StrongDual ℝ Y :=
  r.comp ((inl ℝ (Y × U) P).comp (inl ℝ Y U))
/-- Control-space dual projection `r ↦ (u ↦ r ((0, u), 0))` of `r : StrongDual ℝ ((Y × U) × P)`. -/
def ocDualU (r : StrongDual ℝ ((Y × U) × P)) : StrongDual ℝ U :=
  r.comp ((inl ℝ (Y × U) P).comp (inr ℝ Y U))
/-- Adjoint-space dual projection `r ↦ (p ↦ r ((0, 0), p))` of `r : StrongDual ℝ ((Y × U) × P)`. -/
def ocDualP (r : StrongDual ℝ ((Y × U) × P)) : StrongDual ℝ P := r.comp (inr ℝ (Y × U) P)
/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocDualY`. -/
theorem ocDualY_def (r : StrongDual ℝ ((Y × U) × P)) :
    ocDualY r = r.comp ((inl ℝ (Y × U) P).comp (inl ℝ Y U)) := rfl
/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocDualU`. -/
theorem ocDualU_def (r : StrongDual ℝ ((Y × U) × P)) :
    ocDualU r = r.comp ((inl ℝ (Y × U) P).comp (inr ℝ Y U)) := rfl
/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocDualP`. -/
theorem ocDualP_def (r : StrongDual ℝ ((Y × U) × P)) :
    ocDualP r = r.comp (inr ℝ (Y × U) P) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2012_01848.ocDualY`. -/
@[simp, grind =] theorem ocDualY_apply (r : StrongDual ℝ ((Y × U) × P)) (y : Y) :
    ocDualY r y = r ((y, 0), 0) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2012_01848.ocDualU`. -/
@[simp, grind =] theorem ocDualU_apply (r : StrongDual ℝ ((Y × U) × P)) (u : U) :
    ocDualU r u = r ((0, u), 0) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2012_01848.ocDualP`. -/
@[simp, grind =] theorem ocDualP_apply (r : StrongDual ℝ ((Y × U) × P)) (p : P) :
    ocDualP r p = r ((0, 0), p) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2012_01848.ocDualSplitEquiv`. -/
@[simp, grind =] theorem ocDualSplitEquiv_apply
    (f : (StrongDual ℝ Y × StrongDual ℝ U) × StrongDual ℝ P) (z : (Y × U) × P) :
    ocDualSplitEquiv Y U P f z = f.1.1 z.1.1 + f.1.2 z.1.2 + f.2 z.2 := rfl
/-- Inverse evaluation of `Papers.arxiv_2012_01848.ocDualSplitEquiv`. -/
@[simp, grind =] theorem ocDualSplitEquiv_symm_apply (r : StrongDual ℝ ((Y × U) × P)) :
    (ocDualSplitEquiv Y U P).symm r = ((ocDualY r, ocDualU r), ocDualP r) := rfl
/-- Componentwise decomposition `r z = ocDualY r z.1.1 + ocDualU r z.1.2 + ocDualP r z.2`. -/
theorem ocDual_eval_eq (r : StrongDual ℝ ((Y × U) × P)) (z : (Y × U) × P) :
    r z = ocDualY r z.1.1 + ocDualU r z.1.2 + ocDualP r z.2 := by
  simpa only [ocDualSplitEquiv_symm_apply, ocDualSplitEquiv_apply] using
    (DFunLike.congr_fun ((ocDualSplitEquiv Y U P).apply_symm_apply r) z).symm

end DualSplit

/-- Split-dual optimal-control saddle-point block map
`((y, u), p) ↦ ((My y + A^* p, Mu u - B^* p), A y - B u)`. -/
noncomputable def ocBlockSplit {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (My : Y →L[ℝ] StrongDual ℝ Y) (Mu : U →L[ℝ] StrongDual ℝ U)
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    ((Y × U) × P) →L[ℝ] (StrongDual ℝ Y × StrongDual ℝ U) × StrongDual ℝ P :=
  ((My.comp ((fst ℝ Y U).comp (fst ℝ (Y × U) P)) +
      (dualEvalAdjoint A.toContinuousLinearMap).comp (snd ℝ (Y × U) P)).prod
    (Mu.comp ((snd ℝ Y U).comp (fst ℝ (Y × U) P)) -
      (dualEvalAdjoint B).comp (snd ℝ (Y × U) P))).prod ((ocConstraint A B).comp (fst ℝ (Y × U) P))

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocBlockSplit`. -/
theorem ocBlockSplit_def {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (My : Y →L[ℝ] StrongDual ℝ Y) (Mu : U →L[ℝ] StrongDual ℝ U)
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) :
    ocBlockSplit My Mu A B =
      ((My.comp ((fst ℝ Y U).comp (fst ℝ (Y × U) P)) +
          (dualEvalAdjoint A.toContinuousLinearMap).comp (snd ℝ (Y × U) P)).prod
        (Mu.comp ((snd ℝ Y U).comp (fst ℝ (Y × U) P)) -
          (dualEvalAdjoint B).comp (snd ℝ (Y × U) P))).prod
        ((ocConstraint A B).comp (fst ℝ (Y × U) P)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2012_01848.ocBlockSplit`. -/
@[simp, grind =] theorem ocBlockSplit_apply {Y U P : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup P]
    [NormedSpace ℝ P] (My : Y →L[ℝ] StrongDual ℝ Y) (Mu : U →L[ℝ] StrongDual ℝ U)
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) (z : (Y × U) × P) :
    ocBlockSplit My Mu A B z =
      ((My z.1.1 + dualEvalAdjoint A.toContinuousLinearMap z.2,
        Mu z.1.2 - dualEvalAdjoint B z.2), ocConstraint A B z.1) := rfl

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Optimal control saddle-point operator `H : Z →L[ℝ] StrongDual ℝ Z` of eq. (4'). -/
noncomputable def ocSaddleOp (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) : ((Y × U) × P) →L[ℝ] StrongDual ℝ ((Y × U) × P) :=
  (ocDualSplitEquiv Y U P).toContinuousLinearMap.comp (ocBlockSplit (ocMy gForm) (ocMu ν) A B)
/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocSaddleOp`. -/
theorem ocSaddleOp_def (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) : ocSaddleOp A B gForm ν =
      (ocDualSplitEquiv Y U P).toContinuousLinearMap.comp
        (ocBlockSplit (ocMy gForm) (ocMu ν) A B) := rfl
/-- Bilinear evaluation formula for `Papers.arxiv_2012_01848.ocSaddleOp`. -/
@[simp, grind =] theorem ocSaddleOp_apply (A : Y ≃L[ℝ] StrongDual ℝ P)
    (B : U →L[ℝ] StrongDual ℝ P) (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (z w : (Y × U) × P) :
    ocSaddleOp A B gForm ν z w =
      ocMBilin gForm ν z.1 w.1 + ocConstraint A B w.1 z.2 + ocConstraint A B z.1 w.2 := by
  simp only [ocSaddleOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ocDualSplitEquiv_apply, ocBlockSplit_apply, add_apply, sub_apply, ocMBilin_apply, ocMy_apply,
    ocMu_apply, dualEvalAdjoint_apply, ocConstraint_apply]; ring
/-- Symmetry of `Papers.arxiv_2012_01848.ocSaddleOp` when `gForm` is symmetric. -/
theorem ocSaddleOp_symm (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (ν : ℝ) (z w : (Y × U) × P) : ocSaddleOp A B gForm ν z w = ocSaddleOp A B gForm ν w z := by
  rw [ocSaddleOp_apply, ocSaddleOp_apply, ocMBilin_symm hg_symm ν z.1 w.1]; ring

/-- Continuous invertibility `H : Z ≃L[ℝ] StrongDual ℝ Z` (line 290). -/
noncomputable def ocSaddleEquiv [CompleteSpace U]
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν : ℝ} (hν : 0 < ν)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P)) :
    ((Y × U) × P) ≃L[ℝ] StrongDual ℝ ((Y × U) × P) :=
  let S := controlToState A B
  let nuIn : U →L[ℝ] U →L[ℝ] ℝ := ν • innerSL ℝ
  let reducedU : U →L[ℝ] U →L[ℝ] ℝ := gForm.bilinearComp S S + nuIn
  have hRed : IsCoercive reducedU := ⟨ν, hν, fun u ↦ by
    have h1 := hg_psd (S u); have h2 : ν * ‖u‖ * ‖u‖ = ν * ⟪u, u⟫_ℝ := by
      rw [mul_assoc, ← sq, ← real_inner_self_eq_norm_sq]
    change ν * ‖u‖ * ‖u‖ ≤ gForm (S u) (S u) + ν * ⟪u, u⟫_ℝ; linarith⟩
  let qY := fst ℝ (StrongDual ℝ Y) (StrongDual ℝ U) ∘L fst ℝ _ (StrongDual ℝ P)
  let qU := snd ℝ (StrongDual ℝ Y) (StrongDual ℝ U) ∘L fst ℝ _ (StrongDual ℝ P)
  let qP := snd ℝ (StrongDual ℝ Y × StrongDual ℝ U) (StrongDual ℝ P)
  let y₀M := A.symm.toContinuousLinearMap ∘L qP
  let uM := hRed.solutionOfFunctional ∘L (qU + (S.precomp ℝ) ∘L (qY - gForm ∘L y₀M))
  let yM := S ∘L uM + y₀M
  let pM := (dualEvalAdjointEquiv A hPRefl).symm.toContinuousLinearMap ∘L (qY - gForm ∘L yM)
  let invM := ((yM.prod uM).prod pM) ∘L (ocDualSplitEquiv Y U P).symm.toContinuousLinearMap
  { toLinearMap := (ocSaddleOp A B gForm ν).toLinearMap, invFun := invM
    continuous_toFun := (ocSaddleOp A B gForm ν).continuous, continuous_invFun := invM.continuous
    left_inv := fun ⟨⟨y, u⟩, p⟩ ↦ by
      let q := (ocDualSplitEquiv Y U P).symm (ocSaddleOp A B gForm ν ((y, u), p))
      have hy₀ : y₀M q = y - S u := by
        change A.symm (ocDualP (ocSaddleOp A B gForm ν ((y, u), p))) = y - A.symm (B u)
        rw [show ocDualP (ocSaddleOp A B gForm ν ((y, u), p)) = A y - B u from
          ContinuousLinearMap.ext fun _ ↦ by simp [ocSaddleOp_apply, ocConstraint_apply],
          map_sub, A.symm_apply_apply]
      have hu : uM q = u := by
        refine (hRed.eq_solutionOfFunctional fun w ↦ ?_).symm
        change gForm (S u) (S w) + ν * ⟪u, w⟫_ℝ =
          ocDualU (ocSaddleOp A B gForm ν ((y, u), p)) w +
            (ocDualY (ocSaddleOp A B gForm ν ((y, u), p)) (S w) - gForm (y₀M q) (S w))
        rw [hy₀]; simp only [ocDualU_apply, ocDualY_apply, ocSaddleOp_apply, ocMBilin_apply,
          ocConstraint_apply, map_zero, inner_zero_right, mul_zero, zero_add, add_zero, sub_zero,
          zero_sub, neg_apply, map_sub, sub_apply, S, controlToState_apply, A.apply_symm_apply]
        ring
      have hy : yM q = y := by change S (uM q) + y₀M q = y; rw [hu, hy₀, add_sub_cancel]
      have hp : pM q = p := by
        change (dualEvalAdjointEquiv A hPRefl).symm
          (ocDualY (ocSaddleOp A B gForm ν ((y, u), p)) - gForm (yM q)) = p
        rw [hy, show ocDualY (ocSaddleOp A B gForm ν ((y, u), p)) - gForm y =
            dualEvalAdjoint A.toContinuousLinearMap p from ContinuousLinearMap.ext fun _ ↦ by
          simp [ocSaddleOp_apply, ocConstraint_apply]]
        exact (dualEvalAdjointEquiv A hPRefl).symm_apply_apply p
      exact Prod.ext (Prod.ext hy hu) hp
    right_inv := fun r ↦ ContinuousLinearMap.ext fun ⟨⟨wy, wu⟩, wp⟩ ↦ by
      let q := (ocDualSplitEquiv Y U P).symm r
      have h1 : gForm (yM q) wy + A wy (pM q) = ocDualY r wy := by
        change gForm (yM q) wy + A wy ((dualEvalAdjointEquiv A hPRefl).symm
          (ocDualY r - gForm (yM q))) = _; rw [apply_dualEvalAdjointEquiv_symm]; simp
      have h2 : ν * ⟪uM q, wu⟫_ℝ - B wu (pM q) = ocDualU r wu := by
        have hB : B wu (pM q) = ocDualY r (S wu) - gForm (yM q) (S wu) := DFunLike.congr_fun
          (dualEvalAdjoint_comp_dualEvalAdjointEquiv_symm A B hPRefl (ocDualY r - gForm (yM q))) wu
        have hsol := hRed.apply_solutionOfFunctional_eq
          (q.1.2 + (S.precomp ℝ) (q.1.1 - gForm (y₀M q))) wu
        change gForm (S (uM q)) (S wu) + ν * ⟪uM q, wu⟫_ℝ =
          ocDualU r wu + (ocDualY r (S wu) - gForm (y₀M q) (S wu)) at hsol
        have hgy : gForm (yM q) (S wu) = gForm (S (uM q)) (S wu) + gForm (y₀M q) (S wu) := by
          change gForm (S (uM q) + y₀M q) (S wu) = _; simp only [map_add, add_apply]
        linarith
      have h3 : ocConstraint A B (yM q, uM q) wp = ocDualP r wp := by
        change (A (A.symm (B (uM q)) + A.symm (ocDualP r)) - B (uM q)) wp = _
        simp [map_add]
      change ocSaddleOp A B gForm ν ((yM q, uM q), pM q) ((wy, wu), wp) = r ((wy, wu), wp)
      rw [ocSaddleOp_apply, ocMBilin_apply, ocDual_eval_eq r ((wy, wu), wp)]
      simp only [ocConstraint_apply, sub_apply] at h3 ⊢; linarith }

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocSaddleEquiv`. -/
theorem ocSaddleEquiv_def [CompleteSpace U]
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν : ℝ} (hν : 0 < ν)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P)) :
    ⇑(ocSaddleEquiv A B hg_psd hν hPRefl) = ocSaddleOp A B gForm ν := rfl
/-- Evaluation formula for `Papers.arxiv_2012_01848.ocSaddleEquiv`. -/
@[simp, grind =] theorem ocSaddleEquiv_apply [CompleteSpace U]
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν : ℝ} (hν : 0 < ν)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P)) (z : (Y × U) × P) :
    ocSaddleEquiv A B hg_psd hν hPRefl z = ocSaddleOp A B gForm ν z := rfl

/-- Optimality-system equivalence for eqs. (3)–(4) (lines 285–289 and eq. (4')). -/
theorem oc_optimalitySystem_iff (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν : ℝ} (hν : 0 < ν)
    (y_d : Y) (u_d : U) (y : Y) (u : U) (p : P) :
    (ocMy gForm (y - y_d) + dualEvalAdjoint A.toContinuousLinearMap p = 0 ∧
      ocMu ν (u - u_d) - dualEvalAdjoint B p = 0 ∧ A y - B u = 0) ↔
      (ocConstraint A B (y, u) = 0 ∧
        IsMinOn (ocObj gForm ν y_d u_d) {x : Y × U | ocConstraint A B x = 0} (y, u) ∧
        ocMy gForm y + dualEvalAdjoint A.toContinuousLinearMap p = ocMy gForm y_d ∧
        ocMu ν u - dualEvalAdjoint B p = ocMu ν u_d) := by
  have h1 : ocMy gForm (y - y_d) + dualEvalAdjoint A.toContinuousLinearMap p = 0 ↔
      ocMy gForm y + dualEvalAdjoint A.toContinuousLinearMap p = ocMy gForm y_d := by
    rw [map_sub, sub_add_eq_add_sub, sub_eq_zero]
  have h2 : ocMu ν (u - u_d) - dualEvalAdjoint B p = 0 ↔
      ocMu ν u - dualEvalAdjoint B p = ocMu ν u_d := by rw [map_sub, sub_right_comm, sub_eq_zero]
  refine ⟨fun ⟨ha, hb, h3⟩ ↦ ⟨h3, ?_, h1.mp ha, h2.mp hb⟩, fun ⟨h3, _, ha, hb⟩ ↦
    ⟨h1.mpr ha, h2.mpr hb, h3⟩⟩
  rw [isMinOn_ocObj_iff_bilinQuadratic hg_symm ν y_d u_d,
    show {x : Y × U | ocConstraint A B x = 0} =
      {x : Y × U | x - 0 ∈ LinearMap.ker (ocConstraint A B).toLinearMap} from by
      ext x; simp [LinearMap.mem_ker]]
  refine (isMinOn_bilinQuadratic_affine_iff 0 (-ocRhs gForm ν y_d u_d)
    (ocMBilin_symm hg_symm ν) (fun v _ ↦ ocMBilin_nonneg hg_psd hν.le v)
    (by simpa [LinearMap.mem_ker] using h3)).mpr fun v hv ↦ ?_
  have hv1 := DFunLike.congr_fun (h1.mp ha) v.1; have hv2 := DFunLike.congr_fun (h2.mp hb) v.2
  have hCp : A v.1 p - B v.2 p = 0 := by
    simpa only [sub_apply, zero_apply] using DFunLike.congr_fun (show A v.1 - B v.2 = 0 from hv) p
  simp only [neg_apply, ocRhs_apply, ocMBilin_apply, add_apply, ocMy_apply, dualEvalAdjoint_apply,
    ContinuousLinearEquiv.coe_coe, sub_apply, ocMu_apply] at hv1 hv2 ⊢; linarith

/-- Existence and uniqueness of optimal state, control, and adjoint state solving eqs. (3)–(4). -/
theorem existsUnique_ocOpt [CompleteSpace U]
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν : ℝ} (hν : 0 < ν)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P)) (y_d : Y) (u_d : U) :
    ∃! z : (Y × U) × P, ocSaddleOp A B gForm ν z = (ocRhs gForm ν y_d u_d).coprod 0 ∧
      IsMinOn (ocObj gForm ν y_d u_d) {x : Y × U | ocConstraint A B x = 0} z.1 ∧
      ocConstraint A B z.1 = 0 := by
  let e := ocSaddleEquiv A B hg_psd hν hPRefl
  let s : StrongDual ℝ ((Y × U) × P) := (ocRhs gForm ν y_d u_d).coprod 0; let zStar := e.symm s
  have hzStar : ocSaddleOp A B gForm ν zStar = s := e.apply_symm_apply s
  have h1 : ocMy gForm zStar.1.1 + dualEvalAdjoint A.toContinuousLinearMap zStar.2 =
      ocMy gForm y_d := ContinuousLinearMap.ext fun y ↦ by
    simpa [ocSaddleOp_apply, s] using DFunLike.congr_fun hzStar ((y, 0), 0)
  have h2 : ocMu ν zStar.1.2 - dualEvalAdjoint B zStar.2 = ocMu ν u_d :=
    ContinuousLinearMap.ext fun w ↦ by
      simpa [ocSaddleOp_apply, s, sub_eq_add_neg] using DFunLike.congr_fun hzStar ((0, w), 0)
  have h3 : ocConstraint A B zStar.1 = 0 := ContinuousLinearMap.ext fun p ↦ by
    simpa [ocSaddleOp_apply, s] using DFunLike.congr_fun hzStar ((0, 0), p)
  exact ⟨zStar, ⟨hzStar, ((oc_optimalitySystem_iff A B hg_symm hg_psd hν y_d u_d zStar.1.1
    zStar.1.2 zStar.2).mp ⟨by rw [map_sub, sub_add_eq_add_sub, h1, sub_self],
      by rw [map_sub, sub_right_comm, h2, sub_self], h3⟩).2.1, h3⟩,
    fun z ⟨hz_eq, _, _⟩ ↦ (e.eq_symm_apply).mpr hz_eq⟩

end OptimalControlSaddle

/-! ### Constraint Preconditioner $Q$ and Source Discrepancies 1–2 Disproofs -/

section PreconditionerAndErrata

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Preconditioner primal block `M̃ = diag(0, M̃_u)` of eq. (5). -/
noncomputable def ocPrecondMBilin (Mtu : U →L[ℝ] U →L[ℝ] ℝ) : (Y × U) →L[ℝ] (Y × U) →L[ℝ] ℝ :=
  ((snd ℝ Y U).precomp ℝ).comp (Mtu.comp (snd ℝ Y U))
/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocPrecondMBilin`. -/
theorem ocPrecondMBilin_def (Mtu : U →L[ℝ] U →L[ℝ] ℝ) :
    ocPrecondMBilin (Y := Y) Mtu = ((snd ℝ Y U).precomp ℝ).comp (Mtu.comp (snd ℝ Y U)) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2012_01848.ocPrecondMBilin`. -/
@[simp, grind =] theorem ocPrecondMBilin_apply (Mtu : U →L[ℝ] U →L[ℝ] ℝ) (x v : Y × U) :
    ocPrecondMBilin (Y := Y) Mtu x v = Mtu x.2 v.2 := rfl

/-- Coercivity of `Papers.arxiv_2012_01848.ocPrecondMBilin` on `ker (ocConstraint A B)`. -/
theorem isCoercive_ocPrecondMBilin_ker (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {Mtu : U →L[ℝ] U →L[ℝ] ℝ} (hMtu : IsCoercive Mtu) :
    IsCoercive ((ocPrecondMBilin (Y := Y) Mtu).bilinearComp
      (LinearMap.ker (ocConstraint A B).toLinearMap).subtypeL
      (LinearMap.ker (ocConstraint A B).toLinearMap).subtypeL) := by
  have hc := hMtu.choose_spec.1; have hKpos : 0 < (‖controlToState A B‖ + 1) ^ 2 := by positivity
  refine ⟨hMtu.choose / (‖controlToState A B‖ + 1) ^ 2, div_pos hc hKpos, fun x ↦ ?_⟩
  have hsq := norm_ker_ocConstraint_le A B x
  have hlow : hMtu.choose / (‖controlToState A B‖ + 1) ^ 2 * ‖x‖ * ‖x‖ ≤
      hMtu.choose * ‖x.1.2‖ * ‖x.1.2‖ := by
    rw [mul_assoc, ← sq, div_mul_eq_mul_div, div_le_iff₀ hKpos]; nlinarith
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, ocPrecondMBilin_apply] using hlow.trans (hMtu.choose_spec.2 x.1.2)

/-- Constraint preconditioner `Q : Z →L[ℝ] StrongDual ℝ Z` of eq. (5). -/
noncomputable def ocPrecondQ (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (Mtu : U →L[ℝ] U →L[ℝ] ℝ) : ((Y × U) × P) →L[ℝ] StrongDual ℝ ((Y × U) × P) :=
  (ocDualSplitEquiv Y U P).toContinuousLinearMap.comp (ocBlockSplit 0 Mtu A B)
/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocPrecondQ`. -/
theorem ocPrecondQ_def (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (Mtu : U →L[ℝ] U →L[ℝ] ℝ) : ocPrecondQ A B Mtu =
      (ocDualSplitEquiv Y U P).toContinuousLinearMap.comp (ocBlockSplit 0 Mtu A B) := rfl
/-- Bilinear evaluation formula for `Papers.arxiv_2012_01848.ocPrecondQ`. -/
@[simp, grind =] theorem ocPrecondQ_apply (A : Y ≃L[ℝ] StrongDual ℝ P)
    (B : U →L[ℝ] StrongDual ℝ P) (Mtu : U →L[ℝ] U →L[ℝ] ℝ) (z w : (Y × U) × P) :
    ocPrecondQ A B Mtu z w =
      Mtu z.1.2 w.1.2 + ocConstraint A B w.1 z.2 + ocConstraint A B z.1 w.2 := by
  simp only [ocPrecondQ_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ocDualSplitEquiv_apply, ocBlockSplit_apply, sub_apply, zero_apply, zero_add,
    dualEvalAdjoint_apply, ocConstraint_apply]; ring
/-- Symmetry of `Papers.arxiv_2012_01848.ocPrecondQ` when `Mtu` is symmetric. -/
theorem ocPrecondQ_symm (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {Mtu : U →L[ℝ] U →L[ℝ] ℝ} (hMtu_symm : ∀ u₁ u₂ : U, Mtu u₁ u₂ = Mtu u₂ u₁)
    (z w : (Y × U) × P) : ocPrecondQ A B Mtu z w = ocPrecondQ A B Mtu w z := by
  rw [ocPrecondQ_apply, ocPrecondQ_apply, hMtu_symm z.1.2 w.1.2]; ring

section PrecondEquiv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (A : Y ≃L[ℝ] StrongDual ℝ P) (B : V →L[ℝ] StrongDual ℝ P)
  {Mtu : V →L[ℝ] V →L[ℝ] ℝ} (hMtu : IsCoercive Mtu)
  (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
include A B hMtu hPRefl

/-- Continuous invertibility `Q : Z ≃L[ℝ] StrongDual ℝ Z` via decoupled triangular solve. -/
noncomputable def ocPrecondQEquiv : ((Y × V) × P) ≃L[ℝ] StrongDual ℝ ((Y × V) × P) :=
  let qY := fst ℝ (StrongDual ℝ Y) (StrongDual ℝ V) ∘L fst ℝ _ (StrongDual ℝ P)
  let qU := snd ℝ (StrongDual ℝ Y) (StrongDual ℝ V) ∘L fst ℝ _ (StrongDual ℝ P)
  let qP := snd ℝ (StrongDual ℝ Y × StrongDual ℝ V) (StrongDual ℝ P)
  let gP := (dualEvalAdjointEquiv A hPRefl).symm.toContinuousLinearMap ∘L qY
  let gU := hMtu.solutionOfFunctional ∘L (qU + dualEvalAdjoint B ∘L gP)
  let gY := A.symm.toContinuousLinearMap ∘L (qP + B ∘L gU)
  let invM := ((gY.prod gU).prod gP) ∘L (ocDualSplitEquiv Y V P).symm.toContinuousLinearMap
  { toLinearMap := (ocPrecondQ A B Mtu).toLinearMap, invFun := invM
    continuous_toFun := (ocPrecondQ A B Mtu).continuous, continuous_invFun := invM.continuous
    left_inv := fun ⟨⟨y, u⟩, p⟩ ↦ by
      have hgP : gP ((ocDualSplitEquiv Y V P).symm (ocPrecondQ A B Mtu ((y, u), p))) = p := by
        simpa [gP, qY, show ocDualY (ocPrecondQ A B Mtu ((y, u), p)) =
            dualEvalAdjoint A.toContinuousLinearMap p from ContinuousLinearMap.ext fun _ ↦ by
          simp [ocPrecondQ_apply, ocConstraint_apply]] using
            (dualEvalAdjointEquiv A hPRefl).symm_apply_apply p
      have hgU : gU ((ocDualSplitEquiv Y V P).symm (ocPrecondQ A B Mtu ((y, u), p))) = u := by
        change hMtu.solutionOfFunctional (ocDualU (ocPrecondQ A B Mtu ((y, u), p)) +
          dualEvalAdjoint B (gP _)) = u
        rw [hgP]; exact (hMtu.eq_solutionOfFunctional fun _ ↦ by
          simp [ocPrecondQ_apply, ocConstraint_apply]).symm
      have hgY : gY ((ocDualSplitEquiv Y V P).symm (ocPrecondQ A B Mtu ((y, u), p))) = y := by
        change A.symm (ocDualP (ocPrecondQ A B Mtu ((y, u), p)) + B (gU _)) = y
        rw [hgU, show ocDualP (ocPrecondQ A B Mtu ((y, u), p)) + B u = A y from
          ContinuousLinearMap.ext fun _ ↦ by simp [ocPrecondQ_apply, ocConstraint_apply],
          A.symm_apply_apply]
      exact Prod.ext (Prod.ext hgY hgU) hgP
    right_inv := fun r ↦ ContinuousLinearMap.ext fun ⟨⟨wy, wu⟩, wp⟩ ↦ by
      let q := (ocDualSplitEquiv Y V P).symm r
      have h1 : A wy (gP q) = ocDualY r wy := apply_dualEvalAdjointEquiv_symm A hPRefl _ wy
      have h2 : Mtu (gU q) wu - B wu (gP q) = ocDualU r wu := by
        have hs := hMtu.apply_solutionOfFunctional_eq (q.1.2 + dualEvalAdjoint B (gP q)) wu
        change Mtu (gU q) wu = ocDualU r wu + B wu (gP q) at hs; linarith
      have h3 : ocConstraint A B (gY q, gU q) wp = ocDualP r wp := by
        change (A (A.symm (ocDualP r + B (gU q))) - B (gU q)) wp = _; simp
      change ocPrecondQ A B Mtu ((gY q, gU q), gP q) ((wy, wu), wp) = _
      rw [ocPrecondQ_apply, ocDual_eval_eq r ((wy, wu), wp)]
      simp only [ocConstraint_apply, sub_apply] at h3 ⊢; linarith }

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocPrecondQEquiv`. -/
theorem ocPrecondQEquiv_def : ⇑(ocPrecondQEquiv A B hMtu hPRefl) = ocPrecondQ A B Mtu := rfl
/-- Evaluation formula for `Papers.arxiv_2012_01848.ocPrecondQEquiv`. -/
@[simp, grind =] theorem ocPrecondQEquiv_apply (z : (Y × V) × P) :
    ocPrecondQEquiv A B hMtu hPRefl z = ocPrecondQ A B Mtu z := rfl

/-- Repaired decoupled block solve for `g = -Q⁻¹ r` (repairing eqs. (6)–(8)). -/
theorem ocPrecondQ_neg_symm_solve (r : StrongDual ℝ ((Y × V) × P)) :
    let g := -(ocPrecondQEquiv A B hMtu hPRefl).symm r
    dualEvalAdjoint A.toContinuousLinearMap g.2 = -ocDualY r ∧
      Mtu g.1.2 - dualEvalAdjoint B g.2 = -ocDualU r ∧ A g.1.1 - B g.1.2 = -ocDualP r := by
  intro g; have hg : ocPrecondQ A B Mtu g = -r := by
    rw [← ocPrecondQEquiv_apply A B hMtu hPRefl, map_neg, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨ContinuousLinearMap.ext fun y ↦ ?_, ContinuousLinearMap.ext fun w ↦ ?_,
    ContinuousLinearMap.ext fun p ↦ ?_⟩
  · simpa [ocPrecondQ_apply, ocConstraint_apply] using DFunLike.congr_fun hg ((y, 0), 0)
  · simpa [ocPrecondQ_apply, ocConstraint_apply, sub_eq_add_neg] using
      DFunLike.congr_fun hg ((0, w), 0)
  · simpa [ocPrecondQ_apply, ocConstraint_apply] using DFunLike.congr_fun hg ((0, 0), p)

/-- Repaired pairing identity (repairing line 375): when `ocDualP r = 0` and `g = -Q⁻¹ r`,
`C g.1 = 0` and `r g = -(Q g) g = -(Mtu g.1.2 g.1.2) < 0` for `g.1.2 ≠ 0`. -/
theorem apply_ocPrecondQ_neg_symm_of_dualP_eq_zero {r : StrongDual ℝ ((Y × V) × P)}
    (hrp : ocDualP r = 0) :
    let g := -(ocPrecondQEquiv A B hMtu hPRefl).symm r
    ocConstraint A B g.1 = 0 ∧ r g = -(ocPrecondQ A B Mtu g g) ∧ r g = -(Mtu g.1.2 g.1.2) ∧
      r g = -((-ocDualU r + dualEvalAdjoint B g.2) g.1.2) ∧ (g.1.2 ≠ 0 → r g < 0) := by
  intro g; obtain ⟨_, hu, hp⟩ := ocPrecondQ_neg_symm_solve A B hMtu hPRefl r
  have hCg : ocConstraint A B g.1 = 0 := by rw [ocConstraint_apply, hp, hrp, neg_zero]
  have hQg : ocPrecondQ A B Mtu g = -r := by
    rw [← ocPrecondQEquiv_apply A B hMtu hPRefl, map_neg, ContinuousLinearEquiv.apply_symm_apply]
  have hrg1 : r g = -(ocPrecondQ A B Mtu g g) := by rw [hQg, neg_apply, neg_neg]
  have hrg2 : r g = -(Mtu g.1.2 g.1.2) := by
    rw [hrg1, ocPrecondQ_apply, hCg, zero_apply, add_zero, add_zero]
  refine ⟨hCg, hrg1, hrg2, by rw [hrg2, eq_add_of_sub_eq hu], fun hne ↦ ?_⟩
  rw [hrg2]; have hc := hMtu.choose_spec.1; have hnorm : 0 < ‖g.1.2‖ := norm_pos_iff.mpr hne
  linarith [lt_of_lt_of_le (by positivity) (hMtu.choose_spec.2 g.1.2)]

end PrecondEquiv

/-- **Erratum 1 disproof**: line 256 defines `M_u u w := ⟪u, w⟫_U` without `ν`. -/
theorem erratum1_Mu_without_nu_false :
    let A : ℝ ≃L[ℝ] StrongDual ℝ ℝ := (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv
    let B : ℝ →L[ℝ] StrongDual ℝ ℝ := innerSL ℝ; let gForm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    let ν : ℝ := 2; let MuLit : ℝ →L[ℝ] StrongDual ℝ ℝ := innerSL ℝ
    let Mtu : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := innerSL ℝ; let S := controlToState A B; let x : ℝ × ℝ := (1, 1)
    x ∈ LinearMap.ker (ocConstraint A B).toLinearMap ∧
      (∀ u : ℝ, 1 * Mtu u u ≤ MuLit u u ∧ MuLit u u ≤ 1 * Mtu u u) ∧
      (ocMy gForm x.1 x.1 + MuLit x.2 x.2 ≠ ocMBilin gForm ν x x) ∧
      ((gSeminormOpNorm gForm S ^ 2 + ν) * (1 / ν) * MuLit x.2 x.2 ≠
        (gSeminormOpNorm gForm S ^ 2 + ν) * ⟪x.2, x.2⟫_ℝ) ∧
      ¬ (ocMBilin gForm ν x x ≤
        (ν⁻¹ * gSeminormOpNorm gForm S ^ 2 + 1) * 1 * ocPrecondMBilin Mtu x x) := by
  dsimp only; let A : ℝ ≃L[ℝ] StrongDual ℝ ℝ :=
    (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv
  let B : ℝ →L[ℝ] StrongDual ℝ ℝ := innerSL ℝ; let S := controlToState A B
  have hS0 : gSeminormOpNorm (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) S = 0 := le_antisymm
    ((gSeminormOpNorm_le_iff 0 S le_rfl).mpr fun _ ↦ by simp [gSeminorm_def])
    (gSeminormOpNorm_nonneg 0 S)
  have h11 : (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 1 1 = 1 := by change ⟪(1 : ℝ), 1⟫_ℝ = 1; norm_num
  refine ⟨by rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ocConstraint_apply];
              exact ContinuousLinearMap.ext fun _ ↦ sub_self _, fun _ ↦ ⟨by simp, by simp⟩,
    by change 0 + (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 1 1 ≠ 0 + 2 * ⟪(1 : ℝ), 1⟫_ℝ; rw [h11]; norm_num,
    by rw [hS0]; change (0 ^ 2 + 2) * (1 / 2) * (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 1 1 ≠
         (0 ^ 2 + 2) * ⟪(1 : ℝ), 1⟫_ℝ; rw [h11]; norm_num,
    by rw [hS0]; change ¬ (0 + 2 * ⟪(1 : ℝ), 1⟫_ℝ ≤ (2⁻¹ * 0 ^ 2 + 1) * 1 *
         (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 1 1); rw [h11]; norm_num⟩

/-- **Erratum 2 disproof**: eqs. (6)–(8) sign (`Q g = r` vs `-r`) and line 375 pairing sign. -/
theorem erratum2_ppcg_precond_sign_false :
    let A : ℝ ≃L[ℝ] StrongDual ℝ ℝ := (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv
    let B : ℝ →L[ℝ] StrongDual ℝ ℝ := innerSL ℝ; let Mtu : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := innerSL ℝ
    have hMtu : IsCoercive Mtu := ⟨1, one_pos, fun u ↦ by
      dsimp only [Mtu]; rw [one_mul, ← sq, innerSL_apply_apply, real_inner_self_eq_norm_sq]⟩
    have hPRefl := surjective_inclusionInDoubleDual_of_innerProductSpace ℝ
    ∃ (r₁ r₂ : StrongDual ℝ ((ℝ × ℝ) × ℝ)),
      let g₁ := -(ocPrecondQEquiv A B hMtu hPRefl).symm r₁
      let g₂ := -(ocPrecondQEquiv A B hMtu hPRefl).symm r₂
      ocDualP r₁ = 0 ∧ g₁.1.2 ≠ 0 ∧ ocPrecondQ A B Mtu g₁ ≠ r₁ ∧
        r₁ g₁ ≠ ocPrecondQ A B Mtu g₁ g₁ ∧ r₁ g₁ ≠ Mtu g₁.1.2 g₁.1.2 ∧ ¬ (0 < r₁ g₁) ∧
      ocDualP r₂ ≠ 0 ∧ g₂.1.2 ≠ 0 ∧ r₂ g₂ ≠ -(Mtu g₂.1.2 g₂.1.2) ∧
        r₂ g₂ ≠ Mtu g₂.1.2 g₂.1.2 ∧ r₂ g₂ ≠ (ocDualU r₂ - dualEvalAdjoint B g₂.2) g₂.1.2 := by
  dsimp only; let A : ℝ ≃L[ℝ] StrongDual ℝ ℝ :=
    (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv
  let B : ℝ →L[ℝ] StrongDual ℝ ℝ := innerSL ℝ; let Mtu : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := innerSL ℝ
  have hMtu : IsCoercive Mtu := ⟨1, one_pos, fun u ↦ by
    dsimp only [Mtu]; rw [one_mul, ← sq, innerSL_apply_apply, real_inner_self_eq_norm_sq]⟩
  let Q := ocPrecondQEquiv A B hMtu (surjective_inclusionInDoubleDual_of_innerProductSpace ℝ)
  have hI : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun _ _ ↦ by
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  have hQ : ∀ g w : (ℝ × ℝ) × ℝ,
      Q g w = g.1.2 * w.1.2 + (w.1.1 - w.1.2) * g.2 + (g.1.1 - g.1.2) * w.2 := fun g w ↦ by
    simp only [Q, ocPrecondQEquiv_apply, ocPrecondQ_apply, Mtu, ocConstraint_apply, sub_apply, A, B,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.toDual_apply_apply]
    change ⟪g.1.2, w.1.2⟫_ℝ + (⟪w.1.1, g.2⟫_ℝ - ⟪w.1.2, g.2⟫_ℝ) +
      (⟪g.1.1, w.2⟫_ℝ - ⟪g.1.2, w.2⟫_ℝ) = _; simp only [hI]; ring
  let r₁ := Q ((1, 1), 0); let r₂ := Q ((2, 1), 1)
  have hg₁ : -Q.symm r₁ = ((-1, -1), 0) := by
    rw [show r₁ = -Q ((-1, -1), 0) from ContinuousLinearMap.ext fun _ ↦ by
      simp only [r₁, neg_apply, hQ]; ring, map_neg]
    change -(-Q.symm (Q ((-1, -1), 0))) = _; rw [Q.symm_apply_apply, neg_neg]
  have hg₂ : -Q.symm r₂ = ((-2, -1), -1) := by
    rw [show r₂ = -Q ((-2, -1), -1) from ContinuousLinearMap.ext fun _ ↦ by
      simp only [r₂, neg_apply, hQ]; ring, map_neg]
    change -(-Q.symm (Q ((-2, -1), -1))) = _; rw [Q.symm_apply_apply, neg_neg]
  have hM : ∀ a b : ℝ, Mtu a b = a * b := hI
  have hB : ∀ a b : ℝ, dualEvalAdjoint B a b = a * b := fun a b ↦ by
    change ⟪b, a⟫_ℝ = a * b; rw [hI, mul_comm]
  refine ⟨r₁, r₂, ContinuousLinearMap.ext fun _ ↦ by simp [r₁, hQ],
    by change (-Q.symm r₁).1.2 ≠ 0; rw [hg₁]; norm_num,
    fun heq ↦ by have h := DFunLike.congr_fun heq ((0, 1), 0)
                 change ocPrecondQ A B Mtu (-Q.symm r₁) ((0, 1), 0) = r₁ ((0, 1), 0) at h
                 rw [hg₁, ocPrecondQ_apply] at h; simp [r₁, hQ, hM] at h; norm_num at h,
    by change r₁ (-Q.symm r₁) ≠ ocPrecondQ A B Mtu (-Q.symm r₁) (-Q.symm r₁)
       rw [hg₁]; simp [r₁, ocPrecondQ_apply, hM, hQ]; norm_num,
    by change r₁ (-Q.symm r₁) ≠ Mtu (-Q.symm r₁).1.2 (-Q.symm r₁).1.2
       rw [hg₁]; simp [r₁, hM, hQ]; norm_num,
    by change ¬ (0 < r₁ (-Q.symm r₁)); rw [hg₁]; simp [r₁, hQ],
    fun h0 ↦ by have hp := DFunLike.congr_fun h0 1
                simp [ocDualP_apply, r₂, hQ] at hp; norm_num at hp,
    by change (-Q.symm r₂).1.2 ≠ 0; rw [hg₂]; norm_num,
    by change r₂ (-Q.symm r₂) ≠ -(Mtu (-Q.symm r₂).1.2 (-Q.symm r₂).1.2)
       rw [hg₂]; simp [r₂, hM, hQ]; norm_num,
    by change r₂ (-Q.symm r₂) ≠ Mtu (-Q.symm r₂).1.2 (-Q.symm r₂).1.2
       rw [hg₂]; simp [r₂, hM, hQ]; norm_num,
    by change r₂ (-Q.symm r₂) ≠ (ocDualU r₂ - dualEvalAdjoint B (-Q.symm r₂).2) (-Q.symm r₂).1.2
       rw [hg₂]; simp [r₂, ocDualU_apply, hB, hQ]; norm_num⟩

end PreconditionerAndErrata

end Papers.arxiv_2012_01848
