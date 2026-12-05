module
/- Source paper attribution (adapted work):
   Authors: K. Mahesh Krishna, P. Sam Johnson.
   Title: "Factorable Weak Operator-Valued Frames", arXiv:2011.05875 (v1),
   https://arxiv.org/abs/2011.05875. Copyright (c) 2020 K. Mahesh Krishna, P. Sam Johnson.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Adaptation notice: this Lean 4 formalization is an AI-generated adaptation of the
   source preprint; no endorsement by the authors or licensor is implied. -/

public import Papers.arxiv_2011_05875.WeakOVF

/-!
# Equivalence and Similarity of Factorable Weak Operator-Valued Frames

Theory of right-operator similarity (equivalence) for factorable weak operator-valued frames under
standard Lean axioms for Section 3 of `arXiv:2011.05875v1` (*Factorable Weak Operator-Valued
Frames* by K. Mahesh Krishna and P. Sam Johnson), developed over an arbitrary `[RCLike 𝕜]` scalar
field, Hilbert spaces `H`, `H₀`, and general index type `ι` alongside sequential `ι = ℕ`
specializations.

## Main declarations

- Similarity relation and equivalence structure:
  `IsSimilarFactorableWeakOVF`, `IsFactorableWeakOVF.comp_isUnit`,
  `IsFactorableWeakOVF.isSimilar_comp_isUnit`, `IsFactorableWeakOVF.isSimilar_refl`,
  `IsSimilarFactorableWeakOVF.symm`, `isSimilarFactorableWeakOVF_comm`,
  `IsSimilarFactorableWeakOVF.trans`, `equivalence_isSimilarFactorableWeakOVF`,
  `factorableWeakOVFSetoid`.
- Analysis, frame, and idempotent operator identities under similarity:
  `adjoint_ovfIdempotent`, `ovfAnalysis_eq_comp_of_forall_eq_comp`,
  `forall_eq_comp_iff_ovfAnalysis_eq_comp`, `IsFactorableWeakOVF.ovfAnalysis_eq_comp`,
  `IsFactorableWeakOVF.ovfFrameOp_eq_adjoint_comp_comp`,
  `IsFactorableWeakOVF.ovfIdempotent_eq_of_isUnit_comp`,
  `IsSimilarFactorableWeakOVF.ovfIdempotent_eq`,
  `IsFactorableWeakOVF.seqWeakOVFFrameOp_eq_adjoint_comp_comp`.
- Operator classification of similarity, explicit formulas, uniqueness, and Parseval criterion:
  `similarityOpA`, `similarityOpPsi`,
  `IsFactorableWeakOVF.rightSimilarity_tfae`,
  `isSimilarFactorableWeakOVF_iff_exists_ovfAnalysis_comp`,
  `isSimilarFactorableWeakOVF_iff_ovfIdempotent_eq`,
  `exists_ovfAnalysis_comp_iff_ovfIdempotent_eq`,
  `IsFactorableWeakOVF.eq_similarityOpA_of_forall_eq_comp`,
  `IsFactorableWeakOVF.eq_similarityOpPsi_of_forall_eq_comp`,
  `IsSimilarFactorableWeakOVF.existsUnique_comp_units`,
  `IsSimilarFactorableWeakOVF.existsUnique_ovfAnalysis_comp_units`,
  `adjoint_comp_eq_id_iff_comp_adjoint_eq_id`,
  `IsParsevalFactorableWeakOVF.comp_iff_adjoint_comp_eq_id`,
  `IsParsevalFactorableWeakOVF.comp_iff_comp_adjoint_eq_id`,
  `IsParsevalFactorableWeakOVF.parseval_tfae_of_isUnit_comp`.
- Canonical dual uniqueness, non-orthogonality, Parseval similarity normalizations, and concrete
  witnesses:
  `IsFactorableWeakOVF.eq_canonicalDual_iff_dual_and_isSimilar`,
  `IsFactorableWeakOVF.eq_canonicalDualWeakOVF_iff_isDualWeakOVF_and_isSimilar`,
  `IsSimilarFactorableWeakOVF.isFactorableWeakOVF_mixed`,
  `IsSimilarFactorableWeakOVF.ovfFrameOp_ne_zero`,
  `IsSimilarFactorableWeakOVF.not_hasSeqSOTSum_zero`,
  `isSimilarFactorableWeakOVF_subsingleton_ovfFrameOp_eq_zero`,
  `IsFactorableWeakOVF.isSimilar_parseval_left`,
  `IsFactorableWeakOVF.isSimilar_parseval_right`,
  `IsFactorableWeakOVF.exists_isSimilar_parseval`,
  `IsFactorableWeakOVF.isSimilar_parseval_canonicalDualWeakOVFA`,
  `IsFactorableWeakOVF.isSimilar_parseval_canonicalDualWeakOVFPsi`,
  `simWitnessParsevalA`, `simWitnessParsevalPsi`, `simWitnessScaledA`, `simWitnessScaledPsi`,
  `simWitnessAltParsevalPsi`, `simWitness_nonvacuity`.

## Source correspondence

From `FACTORABLE.tex` Section 3:

- Definition 3.1 (similarity relation on factorable weak OVFs):
  `IsSimilarFactorableWeakOVF`, `IsFactorableWeakOVF.comp_isUnit`,
  `IsFactorableWeakOVF.isSimilar_refl`, `IsSimilarFactorableWeakOVF.symm`,
  `IsSimilarFactorableWeakOVF.trans`, `equivalence_isSimilarFactorableWeakOVF`,
  `factorableWeakOVFSetoid`.
- Lemma 3.2: `IsFactorableWeakOVF.ovfAnalysis_eq_comp`,
  `IsFactorableWeakOVF.ovfFrameOp_eq_adjoint_comp_comp`,
  `IsFactorableWeakOVF.ovfIdempotent_eq_of_isUnit_comp`,
  `IsSimilarFactorableWeakOVF.ovfIdempotent_eq`.
- Theorem 3.3: `IsFactorableWeakOVF.rightSimilarity_tfae`,
  `isSimilarFactorableWeakOVF_iff_exists_ovfAnalysis_comp`,
  `isSimilarFactorableWeakOVF_iff_ovfIdempotent_eq`,
  `IsFactorableWeakOVF.eq_similarityOpA_of_forall_eq_comp`,
  `IsFactorableWeakOVF.eq_similarityOpPsi_of_forall_eq_comp`,
  `IsSimilarFactorableWeakOVF.existsUnique_comp_units`,
  `IsSimilarFactorableWeakOVF.existsUnique_ovfAnalysis_comp_units`,
  `adjoint_comp_eq_id_iff_comp_adjoint_eq_id`,
  `IsParsevalFactorableWeakOVF.comp_iff_adjoint_comp_eq_id`,
  `IsParsevalFactorableWeakOVF.parseval_tfae_of_isUnit_comp`.
- Corollary 3.4, Corollary 3.5, and similarity of every factorable weak OVF to Parseval
  factorable weak OVFs:
  `IsFactorableWeakOVF.eq_canonicalDual_iff_dual_and_isSimilar`,
  `IsFactorableWeakOVF.eq_canonicalDualWeakOVF_iff_isDualWeakOVF_and_isSimilar`,
  `IsSimilarFactorableWeakOVF.ovfFrameOp_ne_zero`,
  `IsSimilarFactorableWeakOVF.not_hasSeqSOTSum_zero`,
  `IsFactorableWeakOVF.isSimilar_parseval_left`,
  `IsFactorableWeakOVF.isSimilar_parseval_right`,
  `IsFactorableWeakOVF.exists_isSimilar_parseval`.
-/

public section

namespace Papers.arxiv_2011_05875

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

/-! ### 1. Algebraic Helpers on Bounded Operators and OVF Idempotents -/

section PreHilbertHelpers

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma ringInverse_comp_of_isUnit {T₁ T₂ : H →L[𝕜] H}
    (h₁ : IsUnit T₁) (h₂ : IsUnit T₂) :
    Ring.inverse (T₁.comp T₂) = (Ring.inverse T₂).comp (Ring.inverse T₁) := by
  obtain ⟨u₁, rfl⟩ := h₁
  obtain ⟨u₂, rfl⟩ := h₂
  change Ring.inverse ((u₁ * u₂ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) =
    Ring.inverse (u₂ : H →L[𝕜] H) * Ring.inverse (u₁ : H →L[𝕜] H)
  rw [Ring.inverse_unit (u₁ * u₂), Ring.inverse_unit u₂, Ring.inverse_unit u₁, mul_inv_rev]
  rfl

end PreHilbertHelpers

section Helpers

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

private lemma fac_bessel_left {A Ψ : ι → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    IsGBessel A := (isFactorableWeakOVF_iff.mp h).1

private lemma fac_bessel_right {A Ψ : ι → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    IsGBessel Ψ := (isFactorableWeakOVF_iff.mp h).2.1

private lemma fac_isUnit {A Ψ : ι → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    IsUnit (ovfFrameOp A Ψ) := (isFactorableWeakOVF_iff.mp h).2.2

private lemma parseval_bessel_left {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsParsevalFactorableWeakOVF A Ψ) : IsGBessel A :=
  (isParsevalFactorableWeakOVF_iff.mp h).1

private lemma parseval_bessel_right {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsParsevalFactorableWeakOVF A Ψ) : IsGBessel Ψ :=
  (isParsevalFactorableWeakOVF_iff.mp h).2.1

private lemma parseval_frameOp {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsParsevalFactorableWeakOVF A Ψ) :
    ovfFrameOp A Ψ = ContinuousLinearMap.id 𝕜 H :=
  (isParsevalFactorableWeakOVF_iff.mp h).2.2

private lemma adjoint_ringInverse_eq (S : H →L[𝕜] H) :
    (Ring.inverse S).adjoint = Ring.inverse S.adjoint := by
  by_cases hu : IsUnit S
  · obtain ⟨u, rfl⟩ := hu
    let v : (H →L[𝕜] H)ˣ :=
      { val := (u : H →L[𝕜] H).adjoint
        inv := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H).adjoint
        val_inv := by
          change ((u : H →L[𝕜] H).adjoint).comp (((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H).adjoint) = 1
          rw [← ContinuousLinearMap.adjoint_comp]
          change (((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) * (u : H →L[𝕜] H)).adjoint = 1
          have h1 : (((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) * (u : H →L[𝕜] H)) = 1 := by
            exact_mod_cast u.inv_mul
          rw [h1, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
        inv_val := by
          change (((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H).adjoint).comp ((u : H →L[𝕜] H).adjoint) = 1
          rw [← ContinuousLinearMap.adjoint_comp]
          change ((u : H →L[𝕜] H) * ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)).adjoint = 1
          have h1 : ((u : H →L[𝕜] H) * ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)) = 1 := by
            exact_mod_cast u.mul_inv
          rw [h1, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] }
    have hv : (u : H →L[𝕜] H).adjoint = (v : H →L[𝕜] H) := rfl
    rw [Ring.inverse_unit u, hv, Ring.inverse_unit v]
    rfl
  · have hnu_adj : ¬ IsUnit S.adjoint := fun hadj ↦
      hu (ContinuousLinearMap.isUnit_adjoint_iff.mp hadj)
    rw [Ring.inverse_non_unit S hu, Ring.inverse_non_unit S.adjoint hnu_adj, map_zero]

/-- Adjoint symmetry `(ovfIdempotent A Ψ).adjoint = ovfIdempotent Ψ A`. -/
@[simp, grind =] theorem adjoint_ovfIdempotent (A Ψ : ι → H →L[𝕜] H₀) :
    (ovfIdempotent A Ψ).adjoint = ovfIdempotent Ψ A := by
  rw [ovfIdempotent_def, ovfIdempotent_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    adjoint_ringInverse_eq, adjoint_ovfFrameOp, ContinuousLinearMap.comp_assoc]

end Helpers

/-! ### 2. Similarity of Factorable Weak OVFs and Equivalence Relation -/

section SimilarityRelation

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- Two factorable weak OVFs `(A, Ψ)` and `(B, Φ)` are similar if there exist bounded invertible
operators `R_{A,B}, R_{Ψ,Φ} : H →L[𝕜] H` (`IsUnit`) such that `B i = (A i).comp R_{A,B}` and
`Φ i = (Ψ i).comp R_{Ψ,Φ}` for all `i : ι`. -/
def IsSimilarFactorableWeakOVF (A Ψ B Φ : ι → H →L[𝕜] H₀) : Prop :=
  IsFactorableWeakOVF A Ψ ∧ IsFactorableWeakOVF B Φ ∧
    ∃ RAB RΨΦ : H →L[𝕜] H, IsUnit RAB ∧ IsUnit RΨΦ ∧
      (∀ i : ι, B i = (A i).comp RAB) ∧ (∀ i : ι, Φ i = (Ψ i).comp RΨΦ)

/-- Definitional equation for `IsSimilarFactorableWeakOVF`. -/
theorem isSimilarFactorableWeakOVF_def (A Ψ B Φ : ι → H →L[𝕜] H₀) :
    IsSimilarFactorableWeakOVF A Ψ B Φ =
      (IsFactorableWeakOVF A Ψ ∧ IsFactorableWeakOVF B Φ ∧
        ∃ RAB RΨΦ : H →L[𝕜] H, IsUnit RAB ∧ IsUnit RΨΦ ∧
          (∀ i : ι, B i = (A i).comp RAB) ∧ (∀ i : ι, Φ i = (Ψ i).comp RΨΦ)) := by rfl

/-- Characterization of `IsSimilarFactorableWeakOVF`. -/
@[simp, grind =] theorem isSimilarFactorableWeakOVF_iff {A Ψ B Φ : ι → H →L[𝕜] H₀} :
    IsSimilarFactorableWeakOVF A Ψ B Φ ↔
      IsFactorableWeakOVF A Ψ ∧ IsFactorableWeakOVF B Φ ∧
        ∃ RAB RΨΦ : H →L[𝕜] H, IsUnit RAB ∧ IsUnit RΨΦ ∧
          (∀ i : ι, B i = (A i).comp RAB) ∧ (∀ i : ι, Φ i = (Ψ i).comp RΨΦ) := by rfl

/-- Component swap symmetry: `(A, Ψ)` is similar to `(B, Φ)` iff `(Ψ, A)` is similar to
`(Φ, B)`. -/
theorem isSimilarFactorableWeakOVF_swap {A Ψ B Φ : ι → H →L[𝕜] H₀} :
    IsSimilarFactorableWeakOVF A Ψ B Φ ↔ IsSimilarFactorableWeakOVF Ψ A Φ B := by
  refine ⟨fun ⟨hAΨ, hBΦ, RAB, RΨΦ, hRAB, hRΨΦ, hB, hΦ⟩ ↦
    ⟨isFactorableWeakOVF_comm.mp hAΨ, isFactorableWeakOVF_comm.mp hBΦ,
      RΨΦ, RAB, hRΨΦ, hRAB, hΦ, hB⟩,
    fun ⟨hΨA, hΦB, RΨΦ, RAB, hRΨΦ, hRAB, hΦ, hB⟩ ↦
      ⟨isFactorableWeakOVF_comm.mp hΨA, isFactorableWeakOVF_comm.mp hΦB,
        RAB, RΨΦ, hRAB, hRΨΦ, hB, hΦ⟩⟩

/-- Right composition of a factorable weak OVF `(A, Ψ)` by bounded invertible operators `RAB` and
`RΨΦ` yields a factorable weak OVF. -/
theorem IsFactorableWeakOVF.comp_isUnit {A Ψ : ι → H →L[𝕜] H₀} {RAB RΨΦ : H →L[𝕜] H}
    (hAΨ : IsFactorableWeakOVF A Ψ) (hRAB : IsUnit RAB) (hRΨΦ : IsUnit RΨΦ) :
    IsFactorableWeakOVF (fun i ↦ (A i).comp RAB) (fun i ↦ (Ψ i).comp RΨΦ) := by
  have hA' := ovfAnalysis_comp (fac_bessel_left hAΨ) RAB
  have hΨ' := ovfAnalysis_comp (fac_bessel_right hAΨ) RΨΦ
  rw [isFactorableWeakOVF_iff]
  refine ⟨hA'.1, hΨ'.1, ?_⟩
  have hframe : ovfFrameOp (fun i ↦ (A i).comp RAB) (fun i ↦ (Ψ i).comp RΨΦ) =
      RΨΦ.adjoint.comp ((ovfFrameOp A Ψ).comp RAB) := by
    rw [ovfFrameOp_def, hA'.2, hΨ'.2, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (ovfAnalysis Ψ).adjoint,
      ← ovfFrameOp_def]
  rw [hframe]
  exact (ContinuousLinearMap.isUnit_adjoint_iff.mpr hRΨΦ).mul ((fac_isUnit hAΨ).mul hRAB)

/-- Right composition of a factorable weak OVF `(A, Ψ)` by bounded invertible operators `RAB` and
`RΨΦ` produces a factorable weak OVF similar to `(A, Ψ)`. -/
theorem IsFactorableWeakOVF.isSimilar_comp_isUnit {A Ψ : ι → H →L[𝕜] H₀} {RAB RΨΦ : H →L[𝕜] H}
    (hAΨ : IsFactorableWeakOVF A Ψ) (hRAB : IsUnit RAB) (hRΨΦ : IsUnit RΨΦ) :
    IsSimilarFactorableWeakOVF A Ψ (fun i ↦ (A i).comp RAB) (fun i ↦ (Ψ i).comp RΨΦ) :=
  ⟨hAΨ, hAΨ.comp_isUnit hRAB hRΨΦ, RAB, RΨΦ, hRAB, hRΨΦ, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Reflexivity of similarity on factorable weak OVFs. -/
theorem IsFactorableWeakOVF.isSimilar_refl {A Ψ : ι → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ) : IsSimilarFactorableWeakOVF A Ψ A Ψ :=
  ⟨hAΨ, hAΨ, ContinuousLinearMap.id 𝕜 H, ContinuousLinearMap.id 𝕜 H, isUnit_one, isUnit_one,
    fun i ↦ (ContinuousLinearMap.comp_id (A i)).symm,
    fun i ↦ (ContinuousLinearMap.comp_id (Ψ i)).symm⟩

/-- Symmetry of similarity on factorable weak OVFs. -/
theorem IsSimilarFactorableWeakOVF.symm {A Ψ B Φ : ι → H →L[𝕜] H₀}
    (h : IsSimilarFactorableWeakOVF A Ψ B Φ) : IsSimilarFactorableWeakOVF B Φ A Ψ := by
  obtain ⟨hAΨ, hBΦ, RAB, RΨΦ, hRAB, hRΨΦ, hB, hΦ⟩ := h
  refine ⟨hBΦ, hAΨ, Ring.inverse RAB, Ring.inverse RΨΦ,
    hRAB.ringInverse, hRΨΦ.ringInverse, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hB i, ContinuousLinearMap.comp_assoc]
    change (A i) = (A i).comp (RAB * Ring.inverse RAB)
    rw [Ring.mul_inverse_cancel RAB hRAB, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id]
  · rw [hΦ i, ContinuousLinearMap.comp_assoc]
    change (Ψ i) = (Ψ i).comp (RΨΦ * Ring.inverse RΨΦ)
    rw [Ring.mul_inverse_cancel RΨΦ hRΨΦ, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id]

/-- Symmetry equivalence for `IsSimilarFactorableWeakOVF`. -/
theorem isSimilarFactorableWeakOVF_comm {A Ψ B Φ : ι → H →L[𝕜] H₀} :
    IsSimilarFactorableWeakOVF A Ψ B Φ ↔ IsSimilarFactorableWeakOVF B Φ A Ψ :=
  ⟨IsSimilarFactorableWeakOVF.symm, IsSimilarFactorableWeakOVF.symm⟩

/-- Transitivity of similarity on factorable weak OVFs. -/
theorem IsSimilarFactorableWeakOVF.trans {A Ψ B Φ C Θ : ι → H →L[𝕜] H₀}
    (h₁ : IsSimilarFactorableWeakOVF A Ψ B Φ) (h₂ : IsSimilarFactorableWeakOVF B Φ C Θ) :
    IsSimilarFactorableWeakOVF A Ψ C Θ := by
  obtain ⟨hAΨ, _, RAB, RΨΦ, hRAB, hRΨΦ, hB, hΦ⟩ := h₁
  obtain ⟨_, hCΘ, RBC, RΦΘ, hRBC, hRΦΘ, hC, hΘ⟩ := h₂
  refine ⟨hAΨ, hCΘ, RAB.comp RBC, RΨΦ.comp RΦΘ, hRAB.mul hRBC, hRΨΦ.mul hRΦΘ,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hC i, hB i, ContinuousLinearMap.comp_assoc]
  · rw [hΘ i, hΦ i, ContinuousLinearMap.comp_assoc]

/-- Similarity is an equivalence relation on the subtype of factorable weak OVFs. -/
theorem equivalence_isSimilarFactorableWeakOVF :
    Equivalence (fun p q : {p : (ι → H →L[𝕜] H₀) × (ι → H →L[𝕜] H₀) //
      IsFactorableWeakOVF p.1 p.2} ↦
        IsSimilarFactorableWeakOVF p.1.1 p.1.2 q.1.1 q.1.2) :=
  ⟨fun p ↦ p.2.isSimilar_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

variable (𝕜 H H₀ ι) in
/-- Setoid packaging the similarity equivalence relation on the subtype of factorable weak OVFs. -/
def factorableWeakOVFSetoid :
    Setoid {p : (ι → H →L[𝕜] H₀) × (ι → H →L[𝕜] H₀) // IsFactorableWeakOVF p.1 p.2} where
  r p q := IsSimilarFactorableWeakOVF p.1.1 p.1.2 q.1.1 q.1.2
  iseqv := equivalence_isSimilarFactorableWeakOVF

/-- Definitional equation for `factorableWeakOVFSetoid`. -/
theorem factorableWeakOVFSetoid_def :
    (factorableWeakOVFSetoid 𝕜 H H₀ ι).r =
      fun p q ↦ IsSimilarFactorableWeakOVF p.1.1 p.1.2 q.1.1 q.1.2 := by rfl

@[simp, grind =] theorem factorableWeakOVFSetoid_r_iff
    {p q : {p : (ι → H →L[𝕜] H₀) × (ι → H →L[𝕜] H₀) // IsFactorableWeakOVF p.1 p.2}} :
    (factorableWeakOVFSetoid 𝕜 H H₀ ι).r p q ↔
      IsSimilarFactorableWeakOVF p.1.1 p.1.2 q.1.1 q.1.2 := by rfl

end SimilarityRelation

/-! ### 3. Analysis, Frame, and Idempotent Operators Under Right Similarity -/

section AnalysisRightComp

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- If `A` is g-Bessel and `B i = (A i).comp R` for all `i`, then `B` is g-Bessel and
`ovfAnalysis B = (ovfAnalysis A).comp R`. -/
theorem ovfAnalysis_eq_comp_of_forall_eq_comp {A B : ι → H →L[𝕜] H₀} {R : H →L[𝕜] H}
    (hA : IsGBessel A) (hB : ∀ i : ι, B i = (A i).comp R) :
    IsGBessel B ∧ ovfAnalysis B = (ovfAnalysis A).comp R := by
  have hEq : B = fun i ↦ (A i).comp R := funext hB
  rw [hEq]
  exact ovfAnalysis_comp hA R

/-- For g-Bessel families `A` and `B`, `∀ i, B i = (A i).comp R` holds if and only if
`ovfAnalysis B = (ovfAnalysis A).comp R`. -/
theorem forall_eq_comp_iff_ovfAnalysis_eq_comp {A B : ι → H →L[𝕜] H₀} {R : H →L[𝕜] H}
    (hA : IsGBessel A) (hB : IsGBessel B) :
    (∀ i : ι, B i = (A i).comp R) ↔ ovfAnalysis B = (ovfAnalysis A).comp R := by
  refine ⟨fun h ↦ (ovfAnalysis_eq_comp_of_forall_eq_comp hA h).2, fun hθ i ↦ ?_⟩
  rw [← adjoint_ovfEmbed_comp_ovfAnalysis hB i, hθ, ← ContinuousLinearMap.comp_assoc,
    adjoint_ovfEmbed_comp_ovfAnalysis hA i]

end AnalysisRightComp

section SimilarityOperators

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- For a factorable weak OVF `(A, Ψ)`, right composition `B i = (A i).comp RAB` and
`Φ i = (Ψ i).comp RΨΦ` transforms the analysis operators by `θ_B = θ_A RAB` and
`θ_Φ = θ_Ψ RΨΦ`. -/
theorem IsFactorableWeakOVF.ovfAnalysis_eq_comp {A Ψ B Φ : ι → H →L[𝕜] H₀}
    {RAB RΨΦ : H →L[𝕜] H} (hAΨ : IsFactorableWeakOVF A Ψ)
    (hB : ∀ i : ι, B i = (A i).comp RAB) (hΦ : ∀ i : ι, Φ i = (Ψ i).comp RΨΦ) :
    ovfAnalysis B = (ovfAnalysis A).comp RAB ∧ ovfAnalysis Φ = (ovfAnalysis Ψ).comp RΨΦ :=
  ⟨(ovfAnalysis_eq_comp_of_forall_eq_comp (fac_bessel_left hAΨ) hB).2,
   (ovfAnalysis_eq_comp_of_forall_eq_comp (fac_bessel_right hAΨ) hΦ).2⟩

/-- For a factorable weak OVF `(A, Ψ)`, right composition `B i = (A i).comp RAB` and
`Φ i = (Ψ i).comp RΨΦ` transforms the mixed frame operator by
`S_{B, Φ} = R_{Ψ, Φ}^* S_{A, Ψ} R_{A, B}`. -/
theorem IsFactorableWeakOVF.ovfFrameOp_eq_adjoint_comp_comp {A Ψ B Φ : ι → H →L[𝕜] H₀}
    {RAB RΨΦ : H →L[𝕜] H} (hAΨ : IsFactorableWeakOVF A Ψ)
    (hB : ∀ i : ι, B i = (A i).comp RAB) (hΦ : ∀ i : ι, Φ i = (Ψ i).comp RΨΦ) :
    ovfFrameOp B Φ = RΨΦ.adjoint.comp ((ovfFrameOp A Ψ).comp RAB) := by
  obtain ⟨hθB, hθΦ⟩ := hAΨ.ovfAnalysis_eq_comp hB hΦ
  rw [ovfFrameOp_def, hθB, hθΦ, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (ovfAnalysis Ψ).adjoint,
    ← ovfFrameOp_def]

/-- Sequential `ℕ` specialization of `ovfFrameOp_eq_adjoint_comp_comp` in terms of
`seqWeakOVFFrameOp`. -/
theorem IsFactorableWeakOVF.seqWeakOVFFrameOp_eq_adjoint_comp_comp
    {A Ψ B Φ : ℕ → H →L[𝕜] H₀} {RAB RΨΦ : H →L[𝕜] H}
    (hAΨ : IsFactorableWeakOVF A Ψ) (hBΦ : IsFactorableWeakOVF B Φ)
    (hB : ∀ n : ℕ, B n = (A n).comp RAB) (hΦ : ∀ n : ℕ, Φ n = (Ψ n).comp RΨΦ) :
    seqWeakOVFFrameOp B Φ = RΨΦ.adjoint.comp ((seqWeakOVFFrameOp A Ψ).comp RAB) := by
  rw [hBΦ.isWeakOVF.2, hAΨ.isWeakOVF.2]
  exact hAΨ.ovfFrameOp_eq_adjoint_comp_comp hB hΦ

/-- Transformation of analysis operators, frame operator, and invariance of the canonical
idempotent `P_{B, Φ} = P_{A, Ψ}` when `(A, Ψ)` is right-multiplied by invertible operators `RAB`
and `RΨΦ`. -/
theorem IsFactorableWeakOVF.ovfIdempotent_eq_of_isUnit_comp {A Ψ B Φ : ι → H →L[𝕜] H₀}
    {RAB RΨΦ : H →L[𝕜] H} (hAΨ : IsFactorableWeakOVF A Ψ)
    (hRAB : IsUnit RAB) (hRΨΦ : IsUnit RΨΦ)
    (hB : ∀ i : ι, B i = (A i).comp RAB) (hΦ : ∀ i : ι, Φ i = (Ψ i).comp RΨΦ) :
    (ovfAnalysis B = (ovfAnalysis A).comp RAB ∧ ovfAnalysis Φ = (ovfAnalysis Ψ).comp RΨΦ) ∧
      ovfFrameOp B Φ = RΨΦ.adjoint.comp ((ovfFrameOp A Ψ).comp RAB) ∧
      ovfIdempotent B Φ = ovfIdempotent A Ψ := by
  have hθ := hAΨ.ovfAnalysis_eq_comp hB hΦ
  have hS := hAΨ.ovfFrameOp_eq_adjoint_comp_comp hB hΦ
  have huS := fac_isUnit hAΨ
  refine ⟨hθ, hS, ?_⟩
  have hRΨΦ_adj : IsUnit RΨΦ.adjoint := ContinuousLinearMap.isUnit_adjoint_iff.mpr hRΨΦ
  have hinv : Ring.inverse (ovfFrameOp B Φ) =
      ((Ring.inverse RAB).comp (Ring.inverse (ovfFrameOp A Ψ))).comp
        (Ring.inverse RΨΦ.adjoint) := by
    have huSR : IsUnit ((ovfFrameOp A Ψ).comp RAB) :=
      ContinuousLinearMap.mul_def (ovfFrameOp A Ψ) RAB ▸ huS.mul hRAB
    rw [hS, ringInverse_comp_of_isUnit hRΨΦ_adj huSR,
      ringInverse_comp_of_isUnit huS hRAB]
  rw [ovfIdempotent_def, hθ.1, hθ.2, hinv, ContinuousLinearMap.adjoint_comp]
  have hcancel_right : (Ring.inverse RΨΦ.adjoint).comp RΨΦ.adjoint =
      ContinuousLinearMap.id 𝕜 H := Ring.inverse_mul_cancel RΨΦ.adjoint hRΨΦ_adj
  have hcancel_left : RAB.comp (Ring.inverse RAB) = ContinuousLinearMap.id 𝕜 H :=
    Ring.mul_inverse_cancel RAB hRAB
  calc ((ovfAnalysis A).comp RAB).comp
        ((((Ring.inverse RAB).comp (Ring.inverse (ovfFrameOp A Ψ))).comp
          (Ring.inverse RΨΦ.adjoint)).comp (RΨΦ.adjoint.comp (ovfAnalysis Ψ).adjoint))
      = ((ovfAnalysis A).comp RAB).comp
          (((Ring.inverse RAB).comp (Ring.inverse (ovfFrameOp A Ψ))).comp
            (((Ring.inverse RΨΦ.adjoint).comp RΨΦ.adjoint).comp (ovfAnalysis Ψ).adjoint)) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = (ovfAnalysis A).comp
          ((RAB.comp (Ring.inverse RAB)).comp
            ((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint)) := by
        rw [hcancel_right, ContinuousLinearMap.id_comp]
        simp only [ContinuousLinearMap.comp_assoc]
    _ = ovfIdempotent A Ψ := by
        rw [hcancel_left, ContinuousLinearMap.id_comp, ← ovfIdempotent_def]

/-- Similar factorable weak OVFs have equal canonical idempotent operators `P_{B, Φ} = P_{A, Ψ}`. -/
theorem IsSimilarFactorableWeakOVF.ovfIdempotent_eq {A Ψ B Φ : ι → H →L[𝕜] H₀}
    (h : IsSimilarFactorableWeakOVF A Ψ B Φ) :
    ovfIdempotent B Φ = ovfIdempotent A Ψ := by
  obtain ⟨hAΨ, _, RAB, RΨΦ, hRAB, hRΨΦ, hB, hΦ⟩ := h
  exact (hAΨ.ovfIdempotent_eq_of_isUnit_comp hRAB hRΨΦ hB hΦ).2.2

end SimilarityOperators

/-! ### 4. Operator Classification of Similarity, Uniqueness, and Parseval Criterion -/

section RightSimilarityClassification

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- Canonical right-similarity operator `R_{A, B} := S_{A, Ψ}⁻¹ θ_Ψ^* θ_B : H →L[𝕜] H`. -/
noncomputable def similarityOpA (A Ψ B : ι → H →L[𝕜] H₀) : H →L[𝕜] H :=
  (Ring.inverse (ovfFrameOp A Ψ)).comp ((ovfAnalysis Ψ).adjoint.comp (ovfAnalysis B))

/-- Definitional equation for `similarityOpA`. -/
theorem similarityOpA_def (A Ψ B : ι → H →L[𝕜] H₀) :
    similarityOpA A Ψ B =
      (Ring.inverse (ovfFrameOp A Ψ)).comp ((ovfAnalysis Ψ).adjoint.comp (ovfAnalysis B)) := by rfl

@[simp, grind =] theorem similarityOpA_apply (A Ψ B : ι → H →L[𝕜] H₀) (h : H) :
    similarityOpA A Ψ B h =
      Ring.inverse (ovfFrameOp A Ψ) ((ovfAnalysis Ψ).adjoint (ovfAnalysis B h)) := by rfl

/-- Canonical right-similarity operator `R_{Ψ, Φ} := (S_{A, Ψ}⁻¹)^* θ_A^* θ_Φ : H →L[𝕜] H`. -/
noncomputable def similarityOpPsi (A Ψ Φ : ι → H →L[𝕜] H₀) : H →L[𝕜] H :=
  (Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp ((ovfAnalysis A).adjoint.comp (ovfAnalysis Φ))

/-- Definitional equation for `similarityOpPsi`. -/
theorem similarityOpPsi_def (A Ψ Φ : ι → H →L[𝕜] H₀) :
    similarityOpPsi A Ψ Φ =
      (Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
        ((ovfAnalysis A).adjoint.comp (ovfAnalysis Φ)) := by rfl

@[simp, grind =] theorem similarityOpPsi_apply (A Ψ Φ : ι → H →L[𝕜] H₀) (h : H) :
    similarityOpPsi A Ψ Φ h =
      (Ring.inverse (ovfFrameOp A Ψ)).adjoint ((ovfAnalysis A).adjoint (ovfAnalysis Φ h)) := by rfl

/-- Duality relation `similarityOpPsi A Ψ Φ = similarityOpA Ψ A Φ`. -/
theorem similarityOpPsi_eq_similarityOpA (A Ψ Φ : ι → H →L[𝕜] H₀) :
    similarityOpPsi A Ψ Φ = similarityOpA Ψ A Φ := by
  rw [similarityOpPsi_def, similarityOpA_def, adjoint_ringInverse_eq, adjoint_ovfFrameOp]

/-- Any bounded operator `R` satisfying `ovfAnalysis B = (ovfAnalysis A).comp R` for a factorable
weak OVF `(A, Ψ)` must equal `S_{A, Ψ}⁻¹ θ_Ψ^* θ_B` (`similarityOpA A Ψ B`). -/
theorem IsFactorableWeakOVF.eq_similarityOpA_of_ovfAnalysis_eq_comp
    {A Ψ B : ι → H →L[𝕜] H₀} {R : H →L[𝕜] H} (hAΨ : IsFactorableWeakOVF A Ψ)
    (hθB : ovfAnalysis B = (ovfAnalysis A).comp R) :
    R = (Ring.inverse (ovfFrameOp A Ψ)).comp ((ovfAnalysis Ψ).adjoint.comp (ovfAnalysis B)) := by
  rw [hθB, ← ContinuousLinearMap.comp_assoc (ovfAnalysis Ψ).adjoint, ← ovfFrameOp_def,
    ← ContinuousLinearMap.comp_assoc]
  change R = (Ring.inverse (ovfFrameOp A Ψ) * ovfFrameOp A Ψ).comp R
  rw [Ring.inverse_mul_cancel _ (fac_isUnit hAΨ), ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]

/-- Any bounded operator `R'` satisfying `ovfAnalysis Φ = (ovfAnalysis Ψ).comp R'` for a factorable
weak OVF `(A, Ψ)` must equal `(S_{A, Ψ}⁻¹)^* θ_A^* θ_Φ` (`similarityOpPsi A Ψ Φ`). -/
theorem IsFactorableWeakOVF.eq_similarityOpPsi_of_ovfAnalysis_eq_comp
    {A Ψ Φ : ι → H →L[𝕜] H₀} {R' : H →L[𝕜] H} (hAΨ : IsFactorableWeakOVF A Ψ)
    (hθΦ : ovfAnalysis Φ = (ovfAnalysis Ψ).comp R') :
    R' = (Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
      ((ovfAnalysis A).adjoint.comp (ovfAnalysis Φ)) := by
  have h := (isFactorableWeakOVF_comm.mp hAΨ).eq_similarityOpA_of_ovfAnalysis_eq_comp hθΦ
  rwa [← similarityOpA_def, ← similarityOpPsi_eq_similarityOpA, similarityOpPsi_def] at h

/-- Any bounded operator `R` satisfying `∀ i, B i = (A i).comp R` for a factorable weak OVF
`(A, Ψ)` equals `S_{A, Ψ}⁻¹ θ_Ψ^* θ_B`. -/
theorem IsFactorableWeakOVF.eq_similarityOpA_of_forall_eq_comp
    {A Ψ B : ι → H →L[𝕜] H₀} {R : H →L[𝕜] H} (hAΨ : IsFactorableWeakOVF A Ψ)
    (hB : ∀ i : ι, B i = (A i).comp R) :
    R = (Ring.inverse (ovfFrameOp A Ψ)).comp ((ovfAnalysis Ψ).adjoint.comp (ovfAnalysis B)) :=
  hAΨ.eq_similarityOpA_of_ovfAnalysis_eq_comp
    (ovfAnalysis_eq_comp_of_forall_eq_comp (fac_bessel_left hAΨ) hB).2

/-- Any bounded operator `R'` satisfying `∀ i, Φ i = (Ψ i).comp R'` for a factorable weak OVF
`(A, Ψ)` equals `(S_{A, Ψ}⁻¹)^* θ_A^* θ_Φ`. -/
theorem IsFactorableWeakOVF.eq_similarityOpPsi_of_forall_eq_comp
    {A Ψ Φ : ι → H →L[𝕜] H₀} {R' : H →L[𝕜] H} (hAΨ : IsFactorableWeakOVF A Ψ)
    (hΦ : ∀ i : ι, Φ i = (Ψ i).comp R') :
    R' = (Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
      ((ovfAnalysis A).adjoint.comp (ovfAnalysis Φ)) :=
  hAΨ.eq_similarityOpPsi_of_ovfAnalysis_eq_comp
    (ovfAnalysis_eq_comp_of_forall_eq_comp (fac_bessel_right hAΨ) hΦ).2

private lemma similarityOpA_mul_symm_of_ovfIdempotent_eq
    {A Ψ B Φ : ι → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ) (hP : ovfIdempotent B Φ = ovfIdempotent A Ψ) :
    (similarityOpA A Ψ B).comp (similarityOpA B Φ A) = ContinuousLinearMap.id 𝕜 H := by
  calc (similarityOpA A Ψ B).comp (similarityOpA B Φ A)
      = (Ring.inverse (ovfFrameOp A Ψ)).comp
          ((ovfAnalysis Ψ).adjoint.comp
            (((ovfAnalysis B).comp
              ((Ring.inverse (ovfFrameOp B Φ)).comp (ovfAnalysis Φ).adjoint)).comp
              (ovfAnalysis A))) := by
        simp only [similarityOpA_def, ContinuousLinearMap.comp_assoc]
    _ = (Ring.inverse (ovfFrameOp A Ψ)).comp
          ((ovfAnalysis Ψ).adjoint.comp ((ovfIdempotent B Φ).comp (ovfAnalysis A))) := by
        rw [← ovfIdempotent_def]
    _ = (Ring.inverse (ovfFrameOp A Ψ)).comp (ovfFrameOp A Ψ) := by
        rw [hP, hAΨ.ovfIdempotent_comp_ovfAnalysis, ← ovfFrameOp_def]
    _ = ContinuousLinearMap.id 𝕜 H := Ring.inverse_mul_cancel _ (fac_isUnit hAΨ)

/-- When `ovfIdempotent B Φ = ovfIdempotent A Ψ` for two factorable weak OVFs `(A, Ψ)` and
`(B, Φ)`, the canonical operators `similarityOpA A Ψ B` and `similarityOpPsi A Ψ Φ` are units
implementing `θ_B = θ_A R_{A,B}`, `θ_Φ = θ_Ψ R_{Ψ,Φ}`, `B_i = A_i R_{A,B}`, and
`Φ_i = Ψ_i R_{Ψ,Φ}`. -/
theorem IsFactorableWeakOVF.similarityOp_of_ovfIdempotent_eq
    {A Ψ B Φ : ι → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ) (hBΦ : IsFactorableWeakOVF B Φ)
    (hP : ovfIdempotent B Φ = ovfIdempotent A Ψ) :
    IsUnit (similarityOpA A Ψ B) ∧ IsUnit (similarityOpPsi A Ψ Φ) ∧
      ovfAnalysis B = (ovfAnalysis A).comp (similarityOpA A Ψ B) ∧
      ovfAnalysis Φ = (ovfAnalysis Ψ).comp (similarityOpPsi A Ψ Φ) ∧
      (∀ i : ι, B i = (A i).comp (similarityOpA A Ψ B)) ∧
      (∀ i : ι, Φ i = (Ψ i).comp (similarityOpPsi A Ψ Φ)) := by
  have hAB_BA : (similarityOpA A Ψ B).comp (similarityOpA B Φ A) = ContinuousLinearMap.id 𝕜 H :=
    similarityOpA_mul_symm_of_ovfIdempotent_eq hAΨ hP
  have hBA_AB : (similarityOpA B Φ A).comp (similarityOpA A Ψ B) = ContinuousLinearMap.id 𝕜 H :=
    similarityOpA_mul_symm_of_ovfIdempotent_eq hBΦ hP.symm
  have huAB : IsUnit (similarityOpA A Ψ B) :=
    ⟨⟨similarityOpA A Ψ B, similarityOpA B Φ A, hAB_BA, hBA_AB⟩, rfl⟩
  have hP_adj : ovfIdempotent Φ B = ovfIdempotent Ψ A := by
    simpa only [adjoint_ovfIdempotent] using congrArg ContinuousLinearMap.adjoint hP
  have hΨA := isFactorableWeakOVF_comm.mp hAΨ
  have hΦB := isFactorableWeakOVF_comm.mp hBΦ
  have hΨΦ_ΦΨ : (similarityOpA Ψ A Φ).comp (similarityOpA Φ B Ψ) = ContinuousLinearMap.id 𝕜 H :=
    similarityOpA_mul_symm_of_ovfIdempotent_eq hΨA hP_adj
  have hΦΨ_ΨΦ : (similarityOpA Φ B Ψ).comp (similarityOpA Ψ A Φ) = ContinuousLinearMap.id 𝕜 H :=
    similarityOpA_mul_symm_of_ovfIdempotent_eq hΦB hP_adj.symm
  have huΨΦ : IsUnit (similarityOpPsi A Ψ Φ) := by
    rw [similarityOpPsi_eq_similarityOpA]
    exact ⟨⟨similarityOpA Ψ A Φ, similarityOpA Φ B Ψ, hΨΦ_ΦΨ, hΦΨ_ΨΦ⟩, rfl⟩
  have hθB : ovfAnalysis B = (ovfAnalysis A).comp (similarityOpA A Ψ B) := by
    calc ovfAnalysis B = (ovfIdempotent B Φ).comp (ovfAnalysis B) :=
          hBΦ.ovfIdempotent_comp_ovfAnalysis.symm
      _ = (ovfIdempotent A Ψ).comp (ovfAnalysis B) := by rw [hP]
      _ = (ovfAnalysis A).comp (similarityOpA A Ψ B) := by
          simp only [ovfIdempotent_def, similarityOpA_def, ContinuousLinearMap.comp_assoc]
  have hθΦ : ovfAnalysis Φ = (ovfAnalysis Ψ).comp (similarityOpPsi A Ψ Φ) := by
    rw [similarityOpPsi_eq_similarityOpA]
    calc ovfAnalysis Φ = (ovfIdempotent Φ B).comp (ovfAnalysis Φ) :=
          hΦB.ovfIdempotent_comp_ovfAnalysis.symm
      _ = (ovfIdempotent Ψ A).comp (ovfAnalysis Φ) := by rw [hP_adj]
      _ = (ovfAnalysis Ψ).comp (similarityOpA Ψ A Φ) := by
          simp only [ovfIdempotent_def, similarityOpA_def, ContinuousLinearMap.comp_assoc]
  exact ⟨huAB, huΨΦ, hθB, hθΦ,
    (forall_eq_comp_iff_ovfAnalysis_eq_comp (fac_bessel_left hAΨ) (fac_bessel_left hBΦ)).mpr hθB,
    (forall_eq_comp_iff_ovfAnalysis_eq_comp (fac_bessel_right hAΨ) (fac_bessel_right hBΦ)).mpr hθΦ⟩

/-- Two factorable weak OVFs `(A, Ψ)` and `(B, Φ)` are similar if and only if their analysis
operators are related by invertible right factors. -/
theorem isSimilarFactorableWeakOVF_iff_exists_ovfAnalysis_comp {A Ψ B Φ : ι → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ) (hBΦ : IsFactorableWeakOVF B Φ) :
    IsSimilarFactorableWeakOVF A Ψ B Φ ↔
      ∃ RAB RΨΦ : H →L[𝕜] H, IsUnit RAB ∧ IsUnit RΨΦ ∧
        ovfAnalysis B = (ovfAnalysis A).comp RAB ∧
        ovfAnalysis Φ = (ovfAnalysis Ψ).comp RΨΦ := by
  rw [isSimilarFactorableWeakOVF_iff, and_iff_right hAΨ, and_iff_right hBΦ]
  refine ⟨fun ⟨RAB, RΨΦ, hRAB, hRΨΦ, hB, hΦ⟩ ↦
    ⟨RAB, RΨΦ, hRAB, hRΨΦ, (hAΨ.ovfAnalysis_eq_comp hB hΦ).1,
      (hAΨ.ovfAnalysis_eq_comp hB hΦ).2⟩,
    fun ⟨RAB, RΨΦ, hRAB, hRΨΦ, hθB, hθΦ⟩ ↦
      ⟨RAB, RΨΦ, hRAB, hRΨΦ,
        (forall_eq_comp_iff_ovfAnalysis_eq_comp (fac_bessel_left hAΨ)
          (fac_bessel_left hBΦ)).mpr hθB,
        (forall_eq_comp_iff_ovfAnalysis_eq_comp (fac_bessel_right hAΨ)
          (fac_bessel_right hBΦ)).mpr hθΦ⟩⟩

/-- Two factorable weak OVFs `(A, Ψ)` and `(B, Φ)` are similar if and only if
`ovfIdempotent B Φ = ovfIdempotent A Ψ`. -/
theorem isSimilarFactorableWeakOVF_iff_ovfIdempotent_eq {A Ψ B Φ : ι → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ) (hBΦ : IsFactorableWeakOVF B Φ) :
    IsSimilarFactorableWeakOVF A Ψ B Φ ↔ ovfIdempotent B Φ = ovfIdempotent A Ψ := by
  refine ⟨fun h ↦ h.ovfIdempotent_eq, fun hP ↦ ?_⟩
  obtain ⟨huAB, huΨΦ, _, _, hB, hΦ⟩ := hAΨ.similarityOp_of_ovfIdempotent_eq hBΦ hP
  exact ⟨hAΨ, hBΦ, similarityOpA A Ψ B, similarityOpPsi A Ψ Φ, huAB, huΨΦ, hB, hΦ⟩

/-- Analysis-operator right-similarity of factorable weak OVFs is equivalent to equality of
canonical idempotents `ovfIdempotent B Φ = ovfIdempotent A Ψ`. -/
theorem exists_ovfAnalysis_comp_iff_ovfIdempotent_eq {A Ψ B Φ : ι → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ) (hBΦ : IsFactorableWeakOVF B Φ) :
    (∃ RAB RΨΦ : H →L[𝕜] H, IsUnit RAB ∧ IsUnit RΨΦ ∧
      ovfAnalysis B = (ovfAnalysis A).comp RAB ∧
      ovfAnalysis Φ = (ovfAnalysis Ψ).comp RΨΦ) ↔
        ovfIdempotent B Φ = ovfIdempotent A Ψ :=
  (isSimilarFactorableWeakOVF_iff_exists_ovfAnalysis_comp hAΨ hBΦ).symm.trans
    (isSimilarFactorableWeakOVF_iff_ovfIdempotent_eq hAΨ hBΦ)

/-- Three-way classification of similarity for two factorable weak OVFs `(A, Ψ)` and `(B, Φ)` via
termwise right composition, analysis-operator right composition, and equality of canonical
idempotents `P_{B, Φ} = P_{A, Ψ}`. -/
theorem IsFactorableWeakOVF.rightSimilarity_tfae {A Ψ B Φ : ι → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ) (hBΦ : IsFactorableWeakOVF B Φ) :
    List.TFAE
      [ ∃ RAB RΨΦ : H →L[𝕜] H, IsUnit RAB ∧ IsUnit RΨΦ ∧
          (∀ i : ι, B i = (A i).comp RAB) ∧ (∀ i : ι, Φ i = (Ψ i).comp RΨΦ),
        ∃ RAB RΨΦ : H →L[𝕜] H, IsUnit RAB ∧ IsUnit RΨΦ ∧
          ovfAnalysis B = (ovfAnalysis A).comp RAB ∧
          ovfAnalysis Φ = (ovfAnalysis Ψ).comp RΨΦ,
        ovfIdempotent B Φ = ovfIdempotent A Ψ ] := by
  tfae_have 1 ↔ 2 := by
    have h := isSimilarFactorableWeakOVF_iff_exists_ovfAnalysis_comp hAΨ hBΦ
    rwa [isSimilarFactorableWeakOVF_iff, and_iff_right hAΨ, and_iff_right hBΦ] at h
  tfae_have 2 ↔ 3 := exists_ovfAnalysis_comp_iff_ovfIdempotent_eq hAΨ hBΦ
  tfae_finish

/-- Existence, uniqueness (`∃!`), and explicit formulas for the invertible operators `R_{A, B}` and
`R_{Ψ, Φ}` satisfying `B_i = A_i R_{A, B}` and `Φ_i = Ψ_i R_{Ψ, Φ}` when `(A, Ψ)` and `(B, Φ)` are
similar factorable weak OVFs. -/
theorem IsSimilarFactorableWeakOVF.existsUnique_comp_units {A Ψ B Φ : ι → H →L[𝕜] H₀}
    (h : IsSimilarFactorableWeakOVF A Ψ B Φ) :
    (∃! RAB : H →L[𝕜] H, IsUnit RAB ∧ ∀ i : ι, B i = (A i).comp RAB) ∧
    (∃! RΨΦ : H →L[𝕜] H, IsUnit RΨΦ ∧ ∀ i : ι, Φ i = (Ψ i).comp RΨΦ) ∧
    (∃! R : (H →L[𝕜] H) × (H →L[𝕜] H), IsUnit R.1 ∧ IsUnit R.2 ∧
      (∀ i : ι, B i = (A i).comp R.1) ∧ (∀ i : ι, Φ i = (Ψ i).comp R.2)) := by
  have hAΨ := h.1
  have hBΦ := h.2.1
  obtain ⟨huAB, huΨΦ, _, _, hB, hΦ⟩ :=
    hAΨ.similarityOp_of_ovfIdempotent_eq hBΦ h.ovfIdempotent_eq
  refine ⟨⟨similarityOpA A Ψ B, ⟨huAB, hB⟩, fun R ⟨_, hR⟩ ↦ ?_⟩,
    ⟨similarityOpPsi A Ψ Φ, ⟨huΨΦ, hΦ⟩, fun R' ⟨_, hR'⟩ ↦ ?_⟩,
    ⟨(similarityOpA A Ψ B, similarityOpPsi A Ψ Φ), ⟨huAB, huΨΦ, hB, hΦ⟩,
      fun R ⟨_, _, hR1, hR2⟩ ↦ Prod.ext ?_ ?_⟩⟩
  · rw [similarityOpA_def]; exact hAΨ.eq_similarityOpA_of_forall_eq_comp hR
  · rw [similarityOpPsi_def]; exact hAΨ.eq_similarityOpPsi_of_forall_eq_comp hR'
  · rw [similarityOpA_def]; exact hAΨ.eq_similarityOpA_of_forall_eq_comp hR1
  · rw [similarityOpPsi_def]; exact hAΨ.eq_similarityOpPsi_of_forall_eq_comp hR2

/-- Existence, uniqueness (`∃!`), and explicit formulas for the invertible operators `R_{A, B}` and
`R_{Ψ, Φ}` satisfying `θ_B = θ_A R_{A, B}` and `θ_Φ = θ_Ψ R_{Ψ, Φ}` when `(A, Ψ)` and `(B, Φ)` are
similar factorable weak OVFs. -/
theorem IsSimilarFactorableWeakOVF.existsUnique_ovfAnalysis_comp_units
    {A Ψ B Φ : ι → H →L[𝕜] H₀} (h : IsSimilarFactorableWeakOVF A Ψ B Φ) :
    (∃! RAB : H →L[𝕜] H, IsUnit RAB ∧ ovfAnalysis B = (ovfAnalysis A).comp RAB) ∧
    (∃! RΨΦ : H →L[𝕜] H, IsUnit RΨΦ ∧ ovfAnalysis Φ = (ovfAnalysis Ψ).comp RΨΦ) ∧
    (∃! R : (H →L[𝕜] H) × (H →L[𝕜] H), IsUnit R.1 ∧ IsUnit R.2 ∧
      ovfAnalysis B = (ovfAnalysis A).comp R.1 ∧
      ovfAnalysis Φ = (ovfAnalysis Ψ).comp R.2) := by
  have hAΨ := h.1
  have hBΦ := h.2.1
  obtain ⟨huAB, huΨΦ, hθB, hθΦ, _, _⟩ :=
    hAΨ.similarityOp_of_ovfIdempotent_eq hBΦ h.ovfIdempotent_eq
  refine ⟨⟨similarityOpA A Ψ B, ⟨huAB, hθB⟩, fun R ⟨_, hR⟩ ↦ ?_⟩,
    ⟨similarityOpPsi A Ψ Φ, ⟨huΨΦ, hθΦ⟩, fun R' ⟨_, hR'⟩ ↦ ?_⟩,
    ⟨(similarityOpA A Ψ B, similarityOpPsi A Ψ Φ), ⟨huAB, huΨΦ, hθB, hθΦ⟩,
      fun R ⟨_, _, hR1, hR2⟩ ↦ Prod.ext ?_ ?_⟩⟩
  · rw [similarityOpA_def]; exact hAΨ.eq_similarityOpA_of_ovfAnalysis_eq_comp hR
  · rw [similarityOpPsi_def]; exact hAΨ.eq_similarityOpPsi_of_ovfAnalysis_eq_comp hR'
  · rw [similarityOpA_def]; exact hAΨ.eq_similarityOpA_of_ovfAnalysis_eq_comp hR1
  · rw [similarityOpPsi_def]; exact hAΨ.eq_similarityOpPsi_of_ovfAnalysis_eq_comp hR2

end RightSimilarityClassification

section ParsevalCriterion

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- When `IsUnit RAB`, `RΨΦ.adjoint.comp RAB = id` holds if and only if
`RAB.comp RΨΦ.adjoint = id` (valid in infinite dimensions without Dedekind finiteness because `RAB`
is invertible). -/
theorem adjoint_comp_eq_id_iff_comp_adjoint_eq_id {RAB RΨΦ : H →L[𝕜] H}
    (hRAB : IsUnit RAB) :
    RΨΦ.adjoint.comp RAB = ContinuousLinearMap.id 𝕜 H ↔
      RAB.comp RΨΦ.adjoint = ContinuousLinearMap.id 𝕜 H := by
  obtain ⟨u, rfl⟩ := hRAB
  change RΨΦ.adjoint * (u : H →L[𝕜] H) = 1 ↔ (u : H →L[𝕜] H) * RΨΦ.adjoint = 1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hinv : RΨΦ.adjoint = ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) := by
      calc RΨΦ.adjoint
          = RΨΦ.adjoint * ((u : H →L[𝕜] H) * ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)) := by
            have h1 : (u : H →L[𝕜] H) * ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) = 1 := by
              exact_mod_cast u.mul_inv
            rw [h1, mul_one]
        _ = (RΨΦ.adjoint * (u : H →L[𝕜] H)) * ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) :=
            (mul_assoc _ _ _).symm
        _ = ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) := by rw [h, one_mul]
    rw [hinv]
    exact_mod_cast u.mul_inv
  · have hinv : RΨΦ.adjoint = ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) := by
      calc RΨΦ.adjoint
          = (((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) * (u : H →L[𝕜] H)) * RΨΦ.adjoint := by
            have h1 : (((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) * (u : H →L[𝕜] H)) = 1 := by
              exact_mod_cast u.inv_mul
            rw [h1, one_mul]
        _ = ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) * ((u : H →L[𝕜] H) * RΨΦ.adjoint) :=
            mul_assoc _ _ _
        _ = ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) := by rw [h, mul_one]
    rw [hinv]
    exact_mod_cast u.inv_mul

variable [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- If `(A, Ψ)` is a Parseval factorable weak OVF and `B_i = A_i R_{A,B}`, `Φ_i = Ψ_i R_{Ψ,Φ}`,
then `(B, Φ)` is a Parseval factorable weak OVF if and only if `R_{Ψ,Φ}^* R_{A,B} = I_H`. -/
theorem IsParsevalFactorableWeakOVF.comp_iff_adjoint_comp_eq_id
    {A Ψ B Φ : ι → H →L[𝕜] H₀} {RAB RΨΦ : H →L[𝕜] H}
    (hAΨ : IsParsevalFactorableWeakOVF A Ψ)
    (hB : ∀ i : ι, B i = (A i).comp RAB) (hΦ : ∀ i : ι, Φ i = (Ψ i).comp RΨΦ) :
    IsParsevalFactorableWeakOVF B Φ ↔
      RΨΦ.adjoint.comp RAB = ContinuousLinearMap.id 𝕜 H := by
  have hB_bess := (ovfAnalysis_eq_comp_of_forall_eq_comp (parseval_bessel_left hAΨ) hB).1
  have hΦ_bess := (ovfAnalysis_eq_comp_of_forall_eq_comp (parseval_bessel_right hAΨ) hΦ).1
  have hS := hAΨ.isFactorableWeakOVF.ovfFrameOp_eq_adjoint_comp_comp hB hΦ
  rw [parseval_frameOp hAΨ, ContinuousLinearMap.id_comp] at hS
  rw [isParsevalFactorableWeakOVF_iff, and_iff_right hB_bess, and_iff_right hΦ_bess, hS]

/-- If `(A, Ψ)` is a Parseval factorable weak OVF, `IsUnit RAB`, and `B_i = A_i R_{A,B}`,
`Φ_i = Ψ_i R_{Ψ,Φ}`, then `(B, Φ)` is a Parseval factorable weak OVF if and only if
`R_{A,B} R_{Ψ,Φ}^* = I_H`. -/
theorem IsParsevalFactorableWeakOVF.comp_iff_comp_adjoint_eq_id
    {A Ψ B Φ : ι → H →L[𝕜] H₀} {RAB RΨΦ : H →L[𝕜] H}
    (hAΨ : IsParsevalFactorableWeakOVF A Ψ) (hRAB : IsUnit RAB)
    (hB : ∀ i : ι, B i = (A i).comp RAB) (hΦ : ∀ i : ι, Φ i = (Ψ i).comp RΨΦ) :
    IsParsevalFactorableWeakOVF B Φ ↔
      RAB.comp RΨΦ.adjoint = ContinuousLinearMap.id 𝕜 H :=
  (hAΨ.comp_iff_adjoint_comp_eq_id hB hΦ).trans (adjoint_comp_eq_id_iff_comp_adjoint_eq_id hRAB)

/-- Complete Parseval similarity criterion: if `(A, Ψ)` is a Parseval factorable weak OVF and
`B_i = A_i R_{A,B}`, `Φ_i = Ψ_i R_{Ψ,Φ}` for invertible `RAB` and `RΨΦ`, then `(B, Φ)` is a
factorable weak OVF and `(B, Φ)` is Parseval iff `R_{Ψ,Φ}^* R_{A,B} = I_H` iff
`R_{A,B} R_{Ψ,Φ}^* = I_H`. -/
theorem IsParsevalFactorableWeakOVF.parseval_tfae_of_isUnit_comp
    {A Ψ B Φ : ι → H →L[𝕜] H₀} {RAB RΨΦ : H →L[𝕜] H}
    (hAΨ : IsParsevalFactorableWeakOVF A Ψ)
    (hRAB : IsUnit RAB) (hRΨΦ : IsUnit RΨΦ)
    (hB : ∀ i : ι, B i = (A i).comp RAB) (hΦ : ∀ i : ι, Φ i = (Ψ i).comp RΨΦ) :
    IsFactorableWeakOVF B Φ ∧
      List.TFAE
        [ IsParsevalFactorableWeakOVF B Φ,
          RΨΦ.adjoint.comp RAB = ContinuousLinearMap.id 𝕜 H,
          RAB.comp RΨΦ.adjoint = ContinuousLinearMap.id 𝕜 H ] := by
  have hB_eq : B = fun i ↦ (A i).comp RAB := funext hB
  have hΦ_eq : Φ = fun i ↦ (Ψ i).comp RΨΦ := funext hΦ
  have hfac : IsFactorableWeakOVF B Φ := by
    rw [hB_eq, hΦ_eq]
    exact hAΨ.isFactorableWeakOVF.comp_isUnit hRAB hRΨΦ
  refine ⟨hfac, ?_⟩
  tfae_have 1 ↔ 2 := hAΨ.comp_iff_adjoint_comp_eq_id hB hΦ
  tfae_have 2 ↔ 3 := adjoint_comp_eq_id_iff_comp_adjoint_eq_id hRAB
  tfae_finish

end ParsevalCriterion

/-! ### 5. Uniqueness of Similar Duals, Non-Orthogonality, and Parseval Similarity -/

section CorollariesAndParseval

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- For any factorable weak OVF `(A, Ψ)`, the canonical dual
`(fun i ↦ A_i S_{A, Ψ}⁻¹, fun i ↦ Ψ_i (S_{A, Ψ}⁻¹)^*)` is the unique factorable weak OVF that is
both dual (`ovfFrameOp B Ψ = id` and `ovfFrameOp A Φ = id`) and similar to `(A, Ψ)`. -/
theorem IsFactorableWeakOVF.eq_canonicalDual_iff_dual_and_isSimilar
    {A Ψ B Φ : ι → H →L[𝕜] H₀} (hAΨ : IsFactorableWeakOVF A Ψ) :
    (B = (fun i ↦ (A i).comp (Ring.inverse (ovfFrameOp A Ψ))) ∧
      Φ = (fun i ↦ (Ψ i).comp (Ring.inverse (ovfFrameOp A Ψ)).adjoint)) ↔
      (ovfFrameOp B Ψ = ContinuousLinearMap.id 𝕜 H ∧
        ovfFrameOp A Φ = ContinuousLinearMap.id 𝕜 H ∧
        IsSimilarFactorableWeakOVF A Ψ B Φ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    let S := ovfFrameOp A Ψ
    have hu : IsUnit S := fac_isUnit hAΨ
    have hsim : IsSimilarFactorableWeakOVF A Ψ
        (fun i ↦ (A i).comp (Ring.inverse S))
        (fun i ↦ (Ψ i).comp (Ring.inverse S).adjoint) :=
      hAΨ.isSimilar_comp_isUnit hu.ringInverse
        (ContinuousLinearMap.isUnit_adjoint_iff.mpr hu.ringInverse)
    have hdual1 : ovfFrameOp (fun i ↦ (A i).comp (Ring.inverse S)) Ψ =
        ContinuousLinearMap.id 𝕜 H := by
      have h1 := hAΨ.ovfFrameOp_eq_adjoint_comp_comp (RAB := Ring.inverse S)
        (RΨΦ := ContinuousLinearMap.id 𝕜 H) (fun _ ↦ rfl)
        (fun i ↦ (ContinuousLinearMap.comp_id (Ψ i)).symm)
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp] at h1
      rw [h1]
      exact Ring.mul_inverse_cancel S hu
    have hdual2 : ovfFrameOp A (fun i ↦ (Ψ i).comp (Ring.inverse S).adjoint) =
        ContinuousLinearMap.id 𝕜 H := by
      have h2 := hAΨ.ovfFrameOp_eq_adjoint_comp_comp (RAB := ContinuousLinearMap.id 𝕜 H)
        (RΨΦ := (Ring.inverse S).adjoint)
        (fun i ↦ (ContinuousLinearMap.comp_id (A i)).symm) (fun _ ↦ rfl)
      rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_id] at h2
      rw [h2]
      exact Ring.inverse_mul_cancel S hu
    exact ⟨hdual1, hdual2, hsim⟩
  · rintro ⟨hBΨ, hAΦ, hsim⟩
    obtain ⟨_, _, RAB, RΨΦ, _, _, hB, hΦ⟩ := hsim
    have hRAB := hAΨ.eq_similarityOpA_of_forall_eq_comp hB
    rw [← ovfFrameOp_def, hBΨ, ContinuousLinearMap.comp_id] at hRAB
    have hΦA : ovfFrameOp Φ A = ContinuousLinearMap.id 𝕜 H := by
      rw [← adjoint_ovfFrameOp A Φ, hAΦ, ContinuousLinearMap.adjoint_id]
    have hRΨΦ := hAΨ.eq_similarityOpPsi_of_forall_eq_comp hΦ
    rw [← ovfFrameOp_def, hΦA, ContinuousLinearMap.comp_id] at hRΨΦ
    exact ⟨funext fun i ↦ by rw [hB i, hRAB], funext fun i ↦ by rw [hΦ i, hRΨΦ]⟩

/-- Sequential `ℕ` canonical dual uniqueness: for any factorable weak OVF `(A, Ψ)` on `ℕ`,
`(canonicalDualWeakOVFA A Ψ, canonicalDualWeakOVFPsi A Ψ)` is the unique pair `(B, Φ)` satisfying
`IsDualWeakOVF A Ψ B Φ` and `IsSimilarFactorableWeakOVF A Ψ B Φ`. -/
theorem IsFactorableWeakOVF.eq_canonicalDualWeakOVF_iff_isDualWeakOVF_and_isSimilar
    {A Ψ B Φ : ℕ → H →L[𝕜] H₀} (hAΨ : IsFactorableWeakOVF A Ψ) :
    (B = canonicalDualWeakOVFA A Ψ ∧ Φ = canonicalDualWeakOVFPsi A Ψ) ↔
      (IsDualWeakOVF A Ψ B Φ ∧ IsSimilarFactorableWeakOVF A Ψ B Φ) := by
  have hw := hAΨ.isWeakOVF
  have hA_eq : canonicalDualWeakOVFA A Ψ =
      fun n ↦ (A n).comp (Ring.inverse (ovfFrameOp A Ψ)) := by
    funext n
    rw [canonicalDualWeakOVFA_def, hw.2]
  have hΨ_eq : canonicalDualWeakOVFPsi A Ψ =
      fun n ↦ (Ψ n).comp (Ring.inverse (ovfFrameOp A Ψ)).adjoint := by
    funext n
    rw [canonicalDualWeakOVFPsi_def, hw.2]
  rw [hA_eq, hΨ_eq, hAΨ.eq_canonicalDual_iff_dual_and_isSimilar]
  refine ⟨fun ⟨hBΨ, hAΦ, hsim⟩ ↦ ?_, fun ⟨hdual, hsim⟩ ↦ ?_⟩
  · refine ⟨isDualWeakOVF_iff.mpr ⟨hw.1, hsim.2.1.isWeakOVF.1, ?_, ?_⟩, hsim⟩
    · rw [← hBΨ]
      exact hasSeqSOTSum_ovfFrameOp (fac_bessel_left hsim.2.1) (fac_bessel_right hAΨ)
    · rw [← hAΦ]
      exact hasSeqSOTSum_ovfFrameOp (fac_bessel_left hAΨ) (fac_bessel_right hsim.2.1)
  · obtain ⟨_, _, hsBΨ, hsAΦ⟩ := isDualWeakOVF_iff.mp hdual
    have hBΨ : ovfFrameOp B Ψ = ContinuousLinearMap.id 𝕜 H :=
      (hasSeqSOTSum_ovfFrameOp (fac_bessel_left hsim.2.1) (fac_bessel_right hAΨ)).unique hsBΨ
    have hAΦ : ovfFrameOp A Φ = ContinuousLinearMap.id 𝕜 H :=
      (hasSeqSOTSum_ovfFrameOp (fac_bessel_left hAΨ) (fac_bessel_right hsim.2.1)).unique hsAΦ
    exact ⟨hBΨ, hAΦ, hsim⟩

/-- If `(A, Ψ)` and `(B, Φ)` are similar factorable weak OVFs, then both mixed pairs `(B, Ψ)` and
`(A, Φ)` are themselves factorable weak OVFs (in particular `ovfFrameOp B Ψ` and `ovfFrameOp A Φ`
are invertible). -/
theorem IsSimilarFactorableWeakOVF.isFactorableWeakOVF_mixed {A Ψ B Φ : ι → H →L[𝕜] H₀}
    (h : IsSimilarFactorableWeakOVF A Ψ B Φ) :
    IsFactorableWeakOVF B Ψ ∧ IsFactorableWeakOVF A Φ := by
  obtain ⟨hAΨ, hBΦ, RAB, RΨΦ, hRAB, hRΨΦ, hB, hΦ⟩ := h
  have hBΨ : ovfFrameOp B Ψ = (ovfFrameOp A Ψ).comp RAB := by
    have h1 := hAΨ.ovfFrameOp_eq_adjoint_comp_comp hB
      (fun i ↦ (ContinuousLinearMap.comp_id (Ψ i)).symm)
    rwa [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp] at h1
  have hAΦ : ovfFrameOp A Φ = RΨΦ.adjoint.comp (ovfFrameOp A Ψ) := by
    have h2 := hAΨ.ovfFrameOp_eq_adjoint_comp_comp
      (fun i ↦ (ContinuousLinearMap.comp_id (A i)).symm) hΦ
    rwa [ContinuousLinearMap.comp_id] at h2
  exact ⟨isFactorableWeakOVF_iff.mpr
      ⟨fac_bessel_left hBΦ, fac_bessel_right hAΨ, hBΨ ▸ (fac_isUnit hAΨ).mul hRAB⟩,
    isFactorableWeakOVF_iff.mpr
      ⟨fac_bessel_left hAΨ, fac_bessel_right hBΦ,
        hAΦ ▸ (ContinuousLinearMap.isUnit_adjoint_iff.mpr hRΨΦ).mul (fac_isUnit hAΨ)⟩⟩

/-- On a nontrivial Hilbert space `H`, two similar factorable weak OVFs have non-vanishing mixed
frame operators `ovfFrameOp B Ψ ≠ 0` and `ovfFrameOp A Φ ≠ 0` (hence cannot be orthogonal). -/
theorem IsSimilarFactorableWeakOVF.ovfFrameOp_ne_zero [Nontrivial H]
    {A Ψ B Φ : ι → H →L[𝕜] H₀} (h : IsSimilarFactorableWeakOVF A Ψ B Φ) :
    ovfFrameOp B Ψ ≠ 0 ∧ ovfFrameOp A Φ ≠ 0 := by
  have hnt : Nontrivial (H →L[𝕜] H) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact ⟨⟨ContinuousLinearMap.id 𝕜 H, 0, fun heq ↦ hx (DFunLike.congr_fun heq x)⟩⟩
  obtain ⟨hBΨ, hAΦ⟩ := h.isFactorableWeakOVF_mixed
  exact ⟨(fac_isUnit hBΨ).ne_zero, (fac_isUnit hAΦ).ne_zero⟩

/-- Sequential `ℕ` non-orthogonality on a nontrivial Hilbert space `H`: if `(A, Ψ)` and `(B, Φ)`
are similar factorable weak OVFs on `ℕ`, neither `∑ Ψₙ^* Bₙ` nor `∑ Φₙ^* Aₙ` converges
sequentially in SOT to `0`. -/
theorem IsSimilarFactorableWeakOVF.not_hasSeqSOTSum_zero [Nontrivial H]
    {A Ψ B Φ : ℕ → H →L[𝕜] H₀} (h : IsSimilarFactorableWeakOVF A Ψ B Φ) :
    ¬ HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (B n)) 0 ∧
      ¬ HasSeqSOTSum (fun n ↦ (Φ n).adjoint.comp (A n)) 0 := by
  obtain ⟨hne1, hne2⟩ := h.ovfFrameOp_ne_zero
  refine ⟨fun h0 ↦ hne1 ((hasSeqSOTSum_ovfFrameOp
      (fac_bessel_left h.2.1) (fac_bessel_right h.1)).unique h0),
    fun h0 ↦ hne2 ((hasSeqSOTSum_ovfFrameOp
      (fac_bessel_left h.1) (fac_bessel_right h.2.1)).unique h0)⟩

/-- Left Parseval normalization: for every factorable weak OVF `(A, Ψ)`, the pair
`(fun i ↦ A_i S_{A, Ψ}⁻¹, Ψ)` is a Parseval factorable weak OVF similar to `(A, Ψ)`. -/
theorem IsFactorableWeakOVF.isSimilar_parseval_left {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) :
    IsParsevalFactorableWeakOVF (fun i ↦ (A i).comp (Ring.inverse (ovfFrameOp A Ψ))) Ψ ∧
      IsSimilarFactorableWeakOVF A Ψ (fun i ↦ (A i).comp (Ring.inverse (ovfFrameOp A Ψ))) Ψ := by
  have hu : IsUnit (Ring.inverse (ovfFrameOp A Ψ)) := (fac_isUnit h).ringInverse
  have hid_unit : IsUnit (ContinuousLinearMap.id 𝕜 H) := isUnit_one
  have hfac_left : IsFactorableWeakOVF
      (fun i ↦ (A i).comp (Ring.inverse (ovfFrameOp A Ψ))) Ψ := by
    simpa only [ContinuousLinearMap.comp_id] using h.comp_isUnit hu hid_unit
  have hsim : IsSimilarFactorableWeakOVF A Ψ
      (fun i ↦ (A i).comp (Ring.inverse (ovfFrameOp A Ψ))) Ψ :=
    ⟨h, hfac_left, Ring.inverse (ovfFrameOp A Ψ), ContinuousLinearMap.id 𝕜 H, hu, hid_unit,
      fun _ ↦ rfl, fun i ↦ (ContinuousLinearMap.comp_id (Ψ i)).symm⟩
  have hS : ovfFrameOp (fun i ↦ (A i).comp (Ring.inverse (ovfFrameOp A Ψ))) Ψ =
      ContinuousLinearMap.id 𝕜 H := by
    have h1 := h.ovfFrameOp_eq_adjoint_comp_comp (RAB := Ring.inverse (ovfFrameOp A Ψ))
      (RΨΦ := ContinuousLinearMap.id 𝕜 H) (fun _ ↦ rfl)
      (fun i ↦ (ContinuousLinearMap.comp_id (Ψ i)).symm)
    rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp] at h1
    rw [h1]
    exact Ring.mul_inverse_cancel _ (fac_isUnit h)
  exact ⟨isParsevalFactorableWeakOVF_iff.mpr
    ⟨fac_bessel_left hfac_left, fac_bessel_right h, hS⟩, hsim⟩

/-- Right Parseval normalization: for every factorable weak OVF `(A, Ψ)`, the pair
`(A, fun i ↦ Ψ_i (S_{A, Ψ}⁻¹)^*)` is a Parseval factorable weak OVF similar to `(A, Ψ)`. -/
theorem IsFactorableWeakOVF.isSimilar_parseval_right {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) :
    IsParsevalFactorableWeakOVF A
      (fun i ↦ (Ψ i).comp (Ring.inverse (ovfFrameOp A Ψ)).adjoint) ∧
      IsSimilarFactorableWeakOVF A Ψ A
        (fun i ↦ (Ψ i).comp (Ring.inverse (ovfFrameOp A Ψ)).adjoint) := by
  have hu : IsUnit (Ring.inverse (ovfFrameOp A Ψ)).adjoint :=
    ContinuousLinearMap.isUnit_adjoint_iff.mpr (fac_isUnit h).ringInverse
  have hid_unit : IsUnit (ContinuousLinearMap.id 𝕜 H) := isUnit_one
  have hfac_right : IsFactorableWeakOVF A
      (fun i ↦ (Ψ i).comp (Ring.inverse (ovfFrameOp A Ψ)).adjoint) := by
    simpa only [ContinuousLinearMap.comp_id] using h.comp_isUnit hid_unit hu
  have hsim : IsSimilarFactorableWeakOVF A Ψ A
      (fun i ↦ (Ψ i).comp (Ring.inverse (ovfFrameOp A Ψ)).adjoint) :=
    ⟨h, hfac_right, ContinuousLinearMap.id 𝕜 H, (Ring.inverse (ovfFrameOp A Ψ)).adjoint,
      hid_unit, hu, fun i ↦ (ContinuousLinearMap.comp_id (A i)).symm, fun _ ↦ rfl⟩
  have hS : ovfFrameOp A (fun i ↦ (Ψ i).comp (Ring.inverse (ovfFrameOp A Ψ)).adjoint) =
      ContinuousLinearMap.id 𝕜 H := by
    have h2 := h.ovfFrameOp_eq_adjoint_comp_comp (RAB := ContinuousLinearMap.id 𝕜 H)
      (RΨΦ := (Ring.inverse (ovfFrameOp A Ψ)).adjoint)
      (fun i ↦ (ContinuousLinearMap.comp_id (A i)).symm) (fun _ ↦ rfl)
    rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_id] at h2
    rw [h2]
    exact Ring.inverse_mul_cancel _ (fac_isUnit h)
  exact ⟨isParsevalFactorableWeakOVF_iff.mpr
    ⟨fac_bessel_left h, fac_bessel_right hfac_right, hS⟩, hsim⟩

/-- Every factorable weak OVF is similar to a Parseval factorable weak OVF. -/
theorem IsFactorableWeakOVF.exists_isSimilar_parseval {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) :
    ∃ B Φ : ι → H →L[𝕜] H₀,
      IsParsevalFactorableWeakOVF B Φ ∧ IsSimilarFactorableWeakOVF A Ψ B Φ :=
  ⟨_, _, h.isSimilar_parseval_left.1, h.isSimilar_parseval_left.2⟩

/-- Sequential `ℕ` left Parseval normalization via `canonicalDualWeakOVFA`. -/
theorem IsFactorableWeakOVF.isSimilar_parseval_canonicalDualWeakOVFA
    {A Ψ : ℕ → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    IsParsevalFactorableWeakOVF (canonicalDualWeakOVFA A Ψ) Ψ ∧
      IsParsevalWeakOVF (canonicalDualWeakOVFA A Ψ) Ψ ∧
      IsSimilarFactorableWeakOVF A Ψ (canonicalDualWeakOVFA A Ψ) Ψ := by
  have hA_eq : canonicalDualWeakOVFA A Ψ =
      fun n ↦ (A n).comp (Ring.inverse (ovfFrameOp A Ψ)) := by
    funext n
    rw [canonicalDualWeakOVFA_def, h.isWeakOVF.2]
  rw [hA_eq]
  obtain ⟨hp, hsim⟩ := h.isSimilar_parseval_left
  exact ⟨hp, hp.isParsevalWeakOVF, hsim⟩

/-- Sequential `ℕ` right Parseval normalization via `canonicalDualWeakOVFPsi`. -/
theorem IsFactorableWeakOVF.isSimilar_parseval_canonicalDualWeakOVFPsi
    {A Ψ : ℕ → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    IsParsevalFactorableWeakOVF A (canonicalDualWeakOVFPsi A Ψ) ∧
      IsParsevalWeakOVF A (canonicalDualWeakOVFPsi A Ψ) ∧
      IsSimilarFactorableWeakOVF A Ψ A (canonicalDualWeakOVFPsi A Ψ) := by
  have hΨ_eq : canonicalDualWeakOVFPsi A Ψ =
      fun n ↦ (Ψ n).comp (Ring.inverse (ovfFrameOp A Ψ)).adjoint := by
    funext n
    rw [canonicalDualWeakOVFPsi_def, h.isWeakOVF.2]
  rw [hΨ_eq]
  obtain ⟨hp, hsim⟩ := h.isSimilar_parseval_right
  exact ⟨hp, hp.isParsevalWeakOVF, hsim⟩

end CorollariesAndParseval

/-! ### 6. Hypothesis Sharpness (`[Nontrivial H]`) and `EuclideanSpace ℂ (Fin 2)` Witnesses -/

section SharpnessAndWitnesses

/-- Sharpness of `[Nontrivial H]` in `IsSimilarFactorableWeakOVF.ovfFrameOp_ne_zero`: on the zero
Hilbert space `EuclideanSpace ℂ (Fin 0)` with nontrivial codomain `ℂ`, `(0, 0)` is a Parseval
factorable weak OVF similar to itself, yet `ovfFrameOp 0 0 = 0` and
`HasSeqSOTSum (fun n ↦ (0 : ℕ → EuclideanSpace ℂ (Fin 0) →L[ℂ] ℂ) n |>.adjoint.comp 0) 0`. -/
theorem isSimilarFactorableWeakOVF_subsingleton_ovfFrameOp_eq_zero :
    let A : ℕ → EuclideanSpace ℂ (Fin 0) →L[ℂ] ℂ := 0
    IsParsevalFactorableWeakOVF A A ∧
      IsSimilarFactorableWeakOVF A A A A ∧
      ovfFrameOp A A = 0 ∧
      HasSeqSOTSum (fun n ↦ (A n).adjoint.comp (A n)) 0 := by
  intro A
  have hBess : IsGBessel A := by
    rw [isGBessel_iff]
    refine ⟨0, isGBesselWithBound_iff.mpr ⟨le_rfl, fun x ↦ ?_⟩⟩
    have h0 : (fun n : ℕ ↦ ‖A n x‖ ^ 2) = fun _ ↦ 0 := by funext n; simp [A]
    rw [h0]
    exact ⟨summable_zero, by rw [tsum_zero]; simp⟩
  have hid : ovfFrameOp A A = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 0)) := by
    ext x i
    exact Fin.elim0 i
  have hzero : ovfFrameOp A A = 0 := by
    ext x i
    exact Fin.elim0 i
  have hp : IsParsevalFactorableWeakOVF A A :=
    isParsevalFactorableWeakOVF_iff.mpr ⟨hBess, hBess, hid⟩
  have hsot : HasSeqSOTSum (fun n ↦ (A n).adjoint.comp (A n)) 0 := by
    rw [← hzero]
    exact hasSeqSOTSum_ovfFrameOp hBess hBess
  exact ⟨hp, hp.isFactorableWeakOVF.isSimilar_refl, hzero, hsot⟩

/-- First sequence of the Parseval factorable weak OVF witness on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def simWitnessParsevalA :
    ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  | 0 => ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  | _ + 1 => 0

/-- Second sequence of the Parseval factorable weak OVF witness on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def simWitnessParsevalPsi :
    ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  simWitnessParsevalA

/-- First sequence of the scaled factorable weak OVF witness on `EuclideanSpace ℂ (Fin 2)`:
`B₀ = 2 I`, `B_{n+1} = 0`. -/
noncomputable def simWitnessScaledA :
    ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  | 0 => (2 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  | _ + 1 => 0

/-- Second sequence of the non-Parseval scaled factorable weak OVF witness on
`EuclideanSpace ℂ (Fin 2)`: `Φ₀ = 3 I`, `Φ_{n+1} = 0`. -/
noncomputable def simWitnessScaledPsi :
    ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  | 0 => (3 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  | _ + 1 => 0

/-- Second sequence of a distinct Parseval factorable weak OVF similar to
`(simWitnessParsevalA, simWitnessParsevalPsi)` on `EuclideanSpace ℂ (Fin 2)`:
`Θ₀ = 2⁻¹ I`, `Θ_{n+1} = 0`. -/
noncomputable def simWitnessAltParsevalPsi :
    ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  | 0 => (2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  | _ + 1 => 0

private lemma smul_id_comp_smul_id (a b : ℂ) :
    (a • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).comp
      (b • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) =
      (a * b) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ContinuousLinearMap.ext fun x ↦ by
    rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.id_apply, smul_smul]

private lemma isUnit_smul_id_euclidean {c : ℂ} (hc : c ≠ 0) :
    IsUnit (c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) :=
  ⟨⟨c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)),
    c⁻¹ • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)),
    by
      change (c • ContinuousLinearMap.id ℂ _).comp (c⁻¹ • ContinuousLinearMap.id ℂ _) =
        ContinuousLinearMap.id ℂ _
      rw [smul_id_comp_smul_id, mul_inv_cancel₀ hc, one_smul],
    by
      change (c⁻¹ • ContinuousLinearMap.id ℂ _).comp (c • ContinuousLinearMap.id ℂ _) =
        ContinuousLinearMap.id ℂ _
      rw [smul_id_comp_smul_id, inv_mul_cancel₀ hc, one_smul]⟩, rfl⟩

private lemma adjoint_smul_id_euclidean (c : ℂ) :
    (c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).adjoint =
      (star c) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  rw [map_smulₛₗ ContinuousLinearMap.adjoint, ContinuousLinearMap.adjoint_id]
  rfl

/-- Concrete non-vacuity check on `EuclideanSpace ℂ (Fin 2)` indexed by `ℕ`:
`(simWitnessParsevalA, simWitnessParsevalPsi)` and `(simWitnessScaledA, simWitnessAltParsevalPsi)`
are two distinct similar Parseval factorable weak OVFs, while
`(simWitnessScaledA, simWitnessScaledPsi)` is a non-Parseval factorable weak OVF similar to both
with equal `ovfIdempotent` and non-zero mixed frame operator. -/
theorem simWitness_nonvacuity :
    IsParsevalFactorableWeakOVF simWitnessParsevalA simWitnessParsevalPsi ∧
      IsFactorableWeakOVF simWitnessScaledA simWitnessScaledPsi ∧
      ¬ IsParsevalFactorableWeakOVF simWitnessScaledA simWitnessScaledPsi ∧
      IsParsevalFactorableWeakOVF simWitnessScaledA simWitnessAltParsevalPsi ∧
      simWitnessScaledA ≠ simWitnessParsevalA ∧
      IsSimilarFactorableWeakOVF simWitnessParsevalA simWitnessParsevalPsi
        simWitnessScaledA simWitnessScaledPsi ∧
      IsSimilarFactorableWeakOVF simWitnessParsevalA simWitnessParsevalPsi
        simWitnessScaledA simWitnessAltParsevalPsi ∧
      ovfIdempotent simWitnessScaledA simWitnessScaledPsi =
        ovfIdempotent simWitnessParsevalA simWitnessParsevalPsi ∧
      ovfFrameOp simWitnessScaledA simWitnessParsevalPsi ≠ 0 := by
  have hBess : IsGBessel simWitnessParsevalA := by
    rw [isGBessel_iff]
    refine ⟨1, isGBesselWithBound_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩⟩
    have hsum : HasSum (fun n : ℕ ↦ ‖simWitnessParsevalA n x‖ ^ 2) (‖x‖ ^ 2) := by
      have heq : (fun n : ℕ ↦ ‖simWitnessParsevalA n x‖ ^ 2) =
          fun n ↦ if n = 0 then ‖x‖ ^ 2 else 0 := by
        funext n
        cases n <;> simp [simWitnessParsevalA]
      rw [heq]
      exact hasSum_ite_eq 0 (‖x‖ ^ 2)
    exact ⟨hsum.summable, by rw [hsum.tsum_eq, one_mul]⟩
  have hsot_id : HasSeqSOTSum
      (fun n ↦ (simWitnessParsevalPsi n).adjoint.comp (simWitnessParsevalA n))
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) := by
    rw [hasSeqSOTSum_iff]
    intro x
    have hev : ∀ᶠ m in atTop,
        x = ∑ n ∈ Finset.range m,
          ((simWitnessParsevalPsi n).adjoint.comp (simWitnessParsevalA n)) x := by
      rw [eventually_atTop]
      refine ⟨1, fun m hm ↦ ?_⟩
      rw [eq_comm, Finset.sum_eq_single 0]
      · simp [simWitnessParsevalPsi, simWitnessParsevalA, ContinuousLinearMap.adjoint_id]
      · intro k _ hk0
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp [simWitnessParsevalPsi, simWitnessParsevalA]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_le_iff.mp hm))).elim
    exact tendsto_const_nhds.congr' hev
  have hS_id : ovfFrameOp simWitnessParsevalA simWitnessParsevalPsi =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (hasSeqSOTSum_ovfFrameOp hBess hBess).unique hsot_id
  have hparseval : IsParsevalFactorableWeakOVF simWitnessParsevalA simWitnessParsevalPsi :=
    isParsevalFactorableWeakOVF_iff.mpr ⟨hBess, hBess, hS_id⟩
  have hu2 : IsUnit ((2 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) :=
    isUnit_smul_id_euclidean two_ne_zero
  have hu3 : IsUnit ((3 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) :=
    isUnit_smul_id_euclidean (by norm_num)
  have hu2_inv : IsUnit ((2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) :=
    isUnit_smul_id_euclidean (inv_ne_zero two_ne_zero)
  have hB2 : ∀ n : ℕ, simWitnessScaledA n =
      (simWitnessParsevalA n).comp
        ((2 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) := fun n ↦ by
    cases n <;> ext x <;> simp [simWitnessScaledA, simWitnessParsevalA]
  have hΦ3 : ∀ n : ℕ, simWitnessScaledPsi n =
      (simWitnessParsevalPsi n).comp
        ((3 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) := fun n ↦ by
    cases n <;> ext x <;> simp [simWitnessScaledPsi, simWitnessParsevalPsi, simWitnessParsevalA]
  have hΘ2 : ∀ n : ℕ, simWitnessAltParsevalPsi n =
      (simWitnessParsevalPsi n).comp
        ((2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) := fun n ↦ by
    cases n <;> ext x <;>
      simp [simWitnessAltParsevalPsi, simWitnessParsevalPsi, simWitnessParsevalA]
  have hsim_scaled : IsSimilarFactorableWeakOVF simWitnessParsevalA simWitnessParsevalPsi
      simWitnessScaledA simWitnessScaledPsi := by
    have hs := hparseval.isFactorableWeakOVF.isSimilar_comp_isUnit hu2 hu3
    rwa [← funext hB2, ← funext hΦ3] at hs
  have hsim_alt : IsSimilarFactorableWeakOVF simWitnessParsevalA simWitnessParsevalPsi
      simWitnessScaledA simWitnessAltParsevalPsi := by
    have hs := hparseval.isFactorableWeakOVF.isSimilar_comp_isUnit hu2 hu2_inv
    rwa [← funext hB2, ← funext hΘ2] at hs
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have he0_zero : e0.ofLp 0 = 1 := by simp [e0]
  have hnot_parseval : ¬ IsParsevalFactorableWeakOVF simWitnessScaledA simWitnessScaledPsi := by
    rw [hparseval.comp_iff_adjoint_comp_eq_id hB2 hΦ3, adjoint_smul_id_euclidean,
      smul_id_comp_smul_id]
    intro heq
    have hev1 := DFunLike.congr_fun heq e0
    rw [smul_apply, ContinuousLinearMap.id_apply] at hev1
    have hev2 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u.ofLp 0) hev1
    rw [PiLp.smul_apply, smul_eq_mul, he0_zero] at hev2
    norm_num at hev2
  have halt_parseval : IsParsevalFactorableWeakOVF simWitnessScaledA simWitnessAltParsevalPsi := by
    rw [hparseval.comp_iff_adjoint_comp_eq_id hB2 hΘ2, adjoint_smul_id_euclidean,
      smul_id_comp_smul_id]
    have h1 : star (2⁻¹ : ℂ) * 2 = 1 := by norm_num
    rw [h1, one_smul]
  have hne : simWitnessScaledA ≠ simWitnessParsevalA := fun heq ↦ by
    have hev1 := DFunLike.congr_fun (congrFun heq 0) e0
    change ((2 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) e0 =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) e0 at hev1
    rw [smul_apply, ContinuousLinearMap.id_apply] at hev1
    have hev2 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u.ofLp 0) hev1
    rw [PiLp.smul_apply, smul_eq_mul, he0_zero] at hev2
    norm_num at hev2
  exact ⟨hparseval, hsim_scaled.2.1, hnot_parseval, halt_parseval, hne, hsim_scaled, hsim_alt,
    hsim_scaled.ovfIdempotent_eq, hsim_scaled.ovfFrameOp_ne_zero.1⟩

end SharpnessAndWitnesses

end Papers.arxiv_2011_05875
