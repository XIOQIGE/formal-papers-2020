module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, P. Sam Johnson,
   "Factorable Weak Operator-Valued Frames", arXiv:2011.05875, https://arxiv.org/abs/2011.05875.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05875.GroupLikeFrames

/-!
# Dual Normalizations for Group-Like Factorable Weak OVFs (Corollary 5.6)

Corollary 5.6(i)–(ii) (left normalization, right normalization with $S_{A, \Psi}^*$, and
literal un-starred Corollary 5.6(ii) under `IsSelfAdjoint (ovfFrameOp A Ψ)`) together with their
unit-invertible direct implications for Section 5 of `arXiv:2011.05875v1` (*Factorable Weak
Operator-Valued Frames* by K. Mahesh Krishna and P. Sam Johnson), formalized under standard Lean
axioms.

## Main declarations

- `exists_groupLikeUnitaryRep_left_imp_of_isUnit`: direct implication for left-normalized
  group-like factorable weak OVFs assuming only invertibility of $S_{A, \Psi}$.
- `IsFactorableWeakOVF.exists_groupLikeUnitaryRep_left_iff`: Corollary 5.6(i), left normalization
  $A_U = A_I S^{-1} \pi(U)^{-1} S$, $\Psi_U = \Psi_I \pi(U)^{-1}$.
- `exists_groupLikeUnitaryRep_right_imp_of_isUnit`: direct implication for right-normalized
  group-like factorable weak OVFs with $S_{A, \Psi}^*$ on the right.
- `IsFactorableWeakOVF.exists_groupLikeUnitaryRep_right_iff`: Corollary 5.6(ii) with
  $\Psi_U = \Psi_I (S^{-1})^* \pi(U)^{-1} S^*$.
- `IsFactorableWeakOVF.exists_groupLikeUnitaryRep_right_literal_iff_of_isSelfAdjoint`: literal
  un-starred Corollary 5.6(ii) under `IsSelfAdjoint (ovfFrameOp A Ψ)`.

## Source correspondence

From `FACTORABLE.tex` Section 5 (lines 890–927):

- Corollary 5.6(i)–(ii): `IsFactorableWeakOVF.exists_groupLikeUnitaryRep_left_iff`,
  `IsFactorableWeakOVF.exists_groupLikeUnitaryRep_right_iff`,
  `IsFactorableWeakOVF.exists_groupLikeUnitaryRep_right_literal_iff_of_isSelfAdjoint`.

## Formalization notes

- In Corollary 5.6(ii), the proof (`FACTORABLE.tex`, line 918) already writes
  $\Psi_U (S_{A, \Psi}^{-1})^* = (\Psi_I (S_{A, \Psi}^{-1})^*) \pi(U)^{-1}$, and multiplying on
  the right by $((S_{A, \Psi}^{-1})^*)^{-1} = S_{A, \Psi}^*$ gives the trailing adjoint $*$
  omitted in the statement display (line 899).
  `IsFactorableWeakOVF.exists_groupLikeUnitaryRep_right_iff` proves the general equivalence with
  $S_{A, \Psi}^*$,
  `IsFactorableWeakOVF.exists_groupLikeUnitaryRep_right_literal_iff_of_isSelfAdjoint` recovers the
  literal display when $S_{A, \Psi}^* = S_{A, \Psi}$, and `cor56ii_literal_counterexample` in
  `GroupLikeExamples` records the non-self-adjoint witness. Both parts inherit
  `[Nontrivial K] [Nontrivial H₀]` from Theorem 5.5. See `README.md` for details.
-/

public section

namespace Papers.arxiv_2011_05875

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

section GroupLikeCorollaries

variable {𝕜 K H H₀ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

private lemma isUnit_ovfAnalysis_adjoint_comp {ι : Type*}
    {A : ι → H →L[𝕜] H₀} {R : H →L[𝕜] H} (hR : IsUnit R)
    (hA : IsGBessel A) :
    Function.Injective (ovfAnalysis (fun i ↦ (A i).comp R)).adjoint ↔
      Function.Injective (ovfAnalysis A).adjoint := by
  have hcomp := (ovfAnalysis_comp hA R).2
  have hadj : (ovfAnalysis (fun i ↦ (A i).comp R)).adjoint =
      R.adjoint.comp (ovfAnalysis A).adjoint := by
    rw [hcomp, ContinuousLinearMap.adjoint_comp]
  rw [hadj]
  have hR_adj_bij : Function.Bijective R.adjoint :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp
      ((ContinuousLinearMap.isUnit_adjoint_iff).mpr hR))
  refine ⟨fun h x y hxy ↦ h (by simp only [ContinuousLinearMap.comp_apply, hxy]),
    fun h x y hxy ↦ h (hR_adj_bij.1 hxy)⟩

/-- Direct implication for left-normalized group-like factorable weak OVFs assuming only
invertibility of $S_{A, \Psi}$. -/
theorem exists_groupLikeUnitaryRep_left_imp_of_isUnit
    {U : Set (unitary (K →L[𝕜] K))} (hU : IsGroupLikeUnitarySystem U)
    {A Ψ : ↥U → H →L[𝕜] H₀} (hS : IsUnit (ovfFrameOp A Ψ))
    (hπ : ∃ π : ↥U → unitary (H →L[𝕜] H), IsGroupLikeUnitaryRep hU π ∧ ∀ u : ↥U,
      A u = (A (groupLikeUnit hU)).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
        ((((π u)⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H).comp (ovfFrameOp A Ψ))) ∧
      Ψ u = (Ψ (groupLikeUnit hU)).comp (((π u)⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H))
    (u v w : ↥U) :
    (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
        ((Ring.inverse (ovfFrameOp A Ψ)).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
          (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint)) =
      ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
        star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
        ((A v).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
          ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp (A w).adjoint))) ∧
    (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
        ((Ring.inverse (ovfFrameOp A Ψ)).comp
          (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint) =
      ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
        star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
        ((A v).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ w).adjoint)) ∧
    (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
        (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint =
      ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
        star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
        ((Ψ v).comp (Ψ w).adjoint) := by
  let S := ovfFrameOp A Ψ
  let Sinv := Ring.inverse S
  have hmul : S.comp Sinv = ContinuousLinearMap.id 𝕜 H := Ring.mul_inverse_cancel S hS
  obtain ⟨π, hπrep, h⟩ := hπ
  have hA' : ∀ k : ↥U, (A k).comp Sinv =
      ((A (groupLikeUnit hU)).comp Sinv).comp (((π k)⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H) :=
    fun k ↦ by
      rw [(h k).1]
      simp only [ContinuousLinearMap.comp_assoc, S, Sinv, hmul, ContinuousLinearMap.comp_id]
  have hd := exists_groupLikeUnitaryRep_imp_comp_adjoint_eq hU (A := fun k ↦ (A k).comp Sinv)
    (Ψ := Ψ) ⟨π, hπrep, fun k ↦ ⟨hA' k, (h k).2⟩⟩ u v w
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, S, Sinv] using hd

/-- **Corollary 5.6(i)** (left-normalized characterization of group-like factorable weak OVFs):
for a factorable weak OVF $(A_U, \Psi_U)_{U \in \mathcal{U}}$ with $\theta_A^*$ injective, there
exists a unitary representation $\pi$ of $\mathcal{U}$ on $H$ such that
$A_U = A_I S^{-1} \pi(U)^{-1} S$ and $\Psi_U = \Psi_I \pi(U)^{-1}$ if and only if the
$S^{-1}$-weighted projective translation-invariance kernel identities hold. -/
theorem IsFactorableWeakOVF.exists_groupLikeUnitaryRep_left_iff [Nontrivial K] [Nontrivial H₀]
    {U : Set (unitary (K →L[𝕜] K))} (hU : IsGroupLikeUnitarySystem U) {A Ψ : ↥U → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) (hinjA : Function.Injective (ovfAnalysis A).adjoint) :
    (∃ π : ↥U → unitary (H →L[𝕜] H), IsGroupLikeUnitaryRep hU π ∧ ∀ u : ↥U,
      A u = (A (groupLikeUnit hU)).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
        ((((π u)⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H).comp (ovfFrameOp A Ψ))) ∧
      Ψ u = (Ψ (groupLikeUnit hU)).comp (((π u)⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H)) ↔
    ∀ u v w : ↥U,
      (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
          ((Ring.inverse (ovfFrameOp A Ψ)).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
            (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint)) =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          ((A v).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
            ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp (A w).adjoint))) ∧
      (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
          ((Ring.inverse (ovfFrameOp A Ψ)).comp
            (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint) =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          ((A v).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ w).adjoint)) ∧
      (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
          (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          ((Ψ v).comp (Ψ w).adjoint) := by
  obtain ⟨hAb, hΨb, hS⟩ := isFactorableWeakOVF_iff.mp h
  let S := ovfFrameOp A Ψ
  let Sinv := Ring.inverse S
  have hmul : S.comp Sinv = ContinuousLinearMap.id 𝕜 H := Ring.mul_inverse_cancel S hS
  have himul : Sinv.comp S = ContinuousLinearMap.id 𝕜 H := Ring.inverse_mul_cancel S hS
  have hA_comp := ovfAnalysis_comp hAb Sinv
  have hFrame_eq : ovfFrameOp (fun u ↦ (A u).comp Sinv) Ψ = ContinuousLinearMap.id 𝕜 H := by
    calc ovfFrameOp (fun u ↦ (A u).comp Sinv) Ψ
        = (ovfAnalysis Ψ).adjoint.comp (ovfAnalysis (fun u ↦ (A u).comp Sinv)) :=
            ovfFrameOp_def _ _
      _ = (ovfAnalysis Ψ).adjoint.comp ((ovfAnalysis A).comp Sinv) :=
            congrArg ((ovfAnalysis Ψ).adjoint.comp) hA_comp.2
      _ = ((ovfAnalysis Ψ).adjoint.comp (ovfAnalysis A)).comp Sinv :=
            (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = S.comp Sinv := congrArg (·.comp Sinv) (ovfFrameOp_def A Ψ).symm
      _ = ContinuousLinearMap.id 𝕜 H := hmul
  have hparseval : IsParsevalFactorableWeakOVF (fun u ↦ (A u).comp Sinv) Ψ :=
    isParsevalFactorableWeakOVF_iff.mpr ⟨hA_comp.1, hΨb, hFrame_eq⟩
  have hinj_comp : Function.Injective (ovfAnalysis (fun u ↦ (A u).comp Sinv)).adjoint :=
    (isUnit_ovfAnalysis_adjoint_comp hS.ringInverse hAb).mpr hinjA
  have hequiv := hparseval.exists_groupLikeUnitaryRep_iff hU hinj_comp
  refine ⟨fun hπ u v w ↦ exists_groupLikeUnitaryRep_left_imp_of_isUnit hU hS hπ u v w,
    fun hinv ↦ ?_⟩
  have hinv' : ∀ u v w : ↥U,
      ((A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp Sinv).comp
          ((A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).comp Sinv).adjoint =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          (((A v).comp Sinv).comp ((A w).comp Sinv).adjoint) ∧
      ((A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp Sinv).comp
          (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          (((A v).comp Sinv).comp (Ψ w).adjoint) ∧
      (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
          (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          ((Ψ v).comp (Ψ w).adjoint) := fun u v w ↦ by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, S, Sinv] using
      hinv u v w
  obtain ⟨π, hπrep, hπ⟩ := hequiv.mpr hinv'
  refine ⟨π, hπrep, fun u ↦ ⟨?_, (hπ u).2⟩⟩
  have hu := congrArg (fun T : H →L[𝕜] H₀ ↦ T.comp S) (hπ u).1
  simpa only [ContinuousLinearMap.comp_assoc, himul, ContinuousLinearMap.comp_id, S, Sinv] using hu

/-- Direct implication for right-normalized group-like factorable weak OVFs (with $S_{A, \Psi}^*$
on the right) assuming only invertibility of $S_{A, \Psi}$. -/
theorem exists_groupLikeUnitaryRep_right_imp_of_isUnit
    {U : Set (unitary (K →L[𝕜] K))} (hU : IsGroupLikeUnitarySystem U)
    {A Ψ : ↥U → H →L[𝕜] H₀} (hS : IsUnit (ovfFrameOp A Ψ))
    (hπ : ∃ π : ↥U → unitary (H →L[𝕜] H), IsGroupLikeUnitaryRep hU π ∧ ∀ u : ↥U,
      A u = (A (groupLikeUnit hU)).comp (((π u)⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H) ∧
      Ψ u = (Ψ (groupLikeUnit hU)).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
        ((((π u)⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H).comp (ovfFrameOp A Ψ).adjoint)))
    (u v w : ↥U) :
    (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
        (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint =
      ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
        star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
        ((A v).comp (A w).adjoint) ∧
    (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
        ((Ring.inverse (ovfFrameOp A Ψ)).comp
          (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint) =
      ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
        star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
        ((A v).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ w).adjoint)) ∧
    (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
        ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
          (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint)) =
      ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
        star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
        ((Ψ v).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
          ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ w).adjoint))) := by
  let S := ovfFrameOp A Ψ
  let Sinv := Ring.inverse S
  have hmul_adj : S.adjoint.comp Sinv.adjoint = ContinuousLinearMap.id 𝕜 H := by
    have h1 := congrArg ContinuousLinearMap.adjoint (Ring.inverse_mul_cancel S hS)
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] using h1
  obtain ⟨π, hπrep, h⟩ := hπ
  have hΨ' : ∀ k : ↥U, (Ψ k).comp Sinv.adjoint =
      ((Ψ (groupLikeUnit hU)).comp Sinv.adjoint).comp
        (((π k)⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H) := fun k ↦ by
    rw [(h k).2]
    simp only [ContinuousLinearMap.comp_assoc, S, Sinv, hmul_adj, ContinuousLinearMap.comp_id]
  have hd := exists_groupLikeUnitaryRep_imp_comp_adjoint_eq hU (A := A)
    (Ψ := fun k ↦ (Ψ k).comp Sinv.adjoint) ⟨π, hπrep, fun k ↦ ⟨(h k).1, hΨ' k⟩⟩ u v w
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc, S, Sinv] using hd

/-- **Corollary 5.6(ii)** (repaired right-normalized characterization of group-like factorable
weak OVFs with $S_{A, \Psi}^*$ on the right): for a factorable weak OVF
$(A_U, \Psi_U)_{U \in \mathcal{U}}$ with $\theta_A^*$ injective, there exists a unitary
representation $\pi$ of $\mathcal{U}$ on $H$ such that $A_U = A_I \pi(U)^{-1}$ and
$\Psi_U = \Psi_I (S^{-1})^* \pi(U)^{-1} S^*$ if and only if the right-normalized projective
translation-invariance kernel identities hold. -/
theorem IsFactorableWeakOVF.exists_groupLikeUnitaryRep_right_iff [Nontrivial K] [Nontrivial H₀]
    {U : Set (unitary (K →L[𝕜] K))} (hU : IsGroupLikeUnitarySystem U) {A Ψ : ↥U → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) (hinjA : Function.Injective (ovfAnalysis A).adjoint) :
    (∃ π : ↥U → unitary (H →L[𝕜] H), IsGroupLikeUnitaryRep hU π ∧ ∀ u : ↥U,
      A u = (A (groupLikeUnit hU)).comp (((π u)⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H) ∧
      Ψ u = (Ψ (groupLikeUnit hU)).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
        ((((π u)⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H).comp (ovfFrameOp A Ψ).adjoint))) ↔
    ∀ u v w : ↥U,
      (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
          (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          ((A v).comp (A w).adjoint) ∧
      (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
          ((Ring.inverse (ovfFrameOp A Ψ)).comp
            (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint) =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          ((A v).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ w).adjoint)) ∧
      (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
          ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
            (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint)) =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          ((Ψ v).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
            ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ w).adjoint))) := by
  obtain ⟨hAb, hΨb, hS⟩ := isFactorableWeakOVF_iff.mp h
  let S := ovfFrameOp A Ψ
  let Sinv := Ring.inverse S
  have himul : Sinv.comp S = ContinuousLinearMap.id 𝕜 H := Ring.inverse_mul_cancel S hS
  have himul_adj : Sinv.adjoint.comp S.adjoint = ContinuousLinearMap.id 𝕜 H := by
    have h1 := congrArg ContinuousLinearMap.adjoint (Ring.mul_inverse_cancel S hS)
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] using h1
  let HT := HilbertTensor 𝕜 (lp (fun _ : ↥U ↦ 𝕜) 2) H₀
  let θA : H →L[𝕜] HT := ovfAnalysis A
  let θΨ : H →L[𝕜] HT := ovfAnalysis Ψ
  have hΨ_comp := ovfAnalysis_comp hΨb Sinv.adjoint
  have hFrame_eq : ovfFrameOp A (fun u ↦ (Ψ u).comp Sinv.adjoint) =
      ContinuousLinearMap.id 𝕜 H := by
    have h1 : ovfFrameOp A (fun u ↦ (Ψ u).comp Sinv.adjoint) =
        (ovfAnalysis (fun u ↦ (Ψ u).comp Sinv.adjoint)).adjoint.comp θA := ovfFrameOp_def _ _
    have h2 : (ovfAnalysis (fun u ↦ (Ψ u).comp Sinv.adjoint)).adjoint.comp θA =
        (θΨ.comp Sinv.adjoint).adjoint.comp θA :=
      congrArg (fun T : H →L[𝕜] HT ↦ T.adjoint.comp θA) hΨ_comp.2
    have h3 : (θΨ.comp Sinv.adjoint).adjoint.comp θA =
        (Sinv.adjoint.adjoint.comp θΨ.adjoint).comp θA :=
      congrArg (·.comp θA) (ContinuousLinearMap.adjoint_comp θΨ Sinv.adjoint)
    have h4 : (Sinv.adjoint.adjoint.comp θΨ.adjoint).comp θA =
        (Sinv.comp θΨ.adjoint).comp θA :=
      congrArg (fun W : H →L[𝕜] H ↦ (W.comp θΨ.adjoint).comp θA)
        (ContinuousLinearMap.adjoint_adjoint Sinv)
    have h5 : (Sinv.comp θΨ.adjoint).comp θA = Sinv.comp (θΨ.adjoint.comp θA) :=
      ContinuousLinearMap.comp_assoc Sinv θΨ.adjoint θA
    have h6 : Sinv.comp (θΨ.adjoint.comp θA) = Sinv.comp S :=
      congrArg (Sinv.comp ·) (ovfFrameOp_def A Ψ).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans himul)))))
  have hparseval : IsParsevalFactorableWeakOVF A (fun u ↦ (Ψ u).comp Sinv.adjoint) :=
    isParsevalFactorableWeakOVF_iff.mpr ⟨hAb, hΨ_comp.1, hFrame_eq⟩
  have hequiv := hparseval.exists_groupLikeUnitaryRep_iff hU hinjA
  refine ⟨fun hπ u v w ↦ exists_groupLikeUnitaryRep_right_imp_of_isUnit hU hS hπ u v w,
    fun hinv ↦ ?_⟩
  have hinv' : ∀ u v w : ↥U,
      (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
          (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          ((A v).comp (A w).adjoint) ∧
      (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
          ((Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).comp Sinv.adjoint).adjoint =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          ((A v).comp ((Ψ w).comp Sinv.adjoint).adjoint) ∧
      ((Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp Sinv.adjoint).comp
          ((Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).comp Sinv.adjoint).adjoint =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          (((Ψ v).comp Sinv.adjoint).comp ((Ψ w).comp Sinv.adjoint).adjoint) := fun u v w ↦ by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc, S, Sinv] using hinv u v w
  obtain ⟨π, hπrep, hπ⟩ := hequiv.mpr hinv'
  refine ⟨π, hπrep, fun u ↦ ⟨(hπ u).1, ?_⟩⟩
  have hu := congrArg (fun T : H →L[𝕜] H₀ ↦ T.comp S.adjoint) (hπ u).2
  simpa only [ContinuousLinearMap.comp_assoc, himul_adj, ContinuousLinearMap.comp_id, S, Sinv]
    using hu

/-- Literal un-starred Corollary 5.6(ii) under `IsSelfAdjoint (ovfFrameOp A Ψ)`. -/
theorem IsFactorableWeakOVF.exists_groupLikeUnitaryRep_right_literal_iff_of_isSelfAdjoint
    [Nontrivial K] [Nontrivial H₀] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) {A Ψ : ↥U → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) (hinjA : Function.Injective (ovfAnalysis A).adjoint)
    (hsa : IsSelfAdjoint (ovfFrameOp A Ψ)) :
    (∃ π : ↥U → unitary (H →L[𝕜] H), IsGroupLikeUnitaryRep hU π ∧ ∀ u : ↥U,
      A u = (A (groupLikeUnit hU)).comp (((π u)⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H) ∧
      Ψ u = (Ψ (groupLikeUnit hU)).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
        ((((π u)⁻¹ : unitary (H →L[𝕜] H)) : H →L[𝕜] H).comp (ovfFrameOp A Ψ)))) ↔
    ∀ u v w : ↥U,
      (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
          (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          ((A v).comp (A w).adjoint) ∧
      (A (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
          ((Ring.inverse (ovfFrameOp A Ψ)).comp
            (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint) =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          ((A v).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ w).adjoint)) ∧
      (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))).comp
          ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
            (Ψ (groupLikeRep hU (groupLikeIncl u * groupLikeIncl w))).adjoint)) =
        ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          star (groupLikePhase hU (groupLikeIncl u * groupLikeIncl w) : 𝕜)) •
          ((Ψ v).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
            ((Ring.inverse (ovfFrameOp A Ψ)).comp (Ψ w).adjoint))) := by
  have hadj : (ovfFrameOp A Ψ).adjoint = ovfFrameOp A Ψ := hsa.adjoint_eq
  simpa only [hadj] using h.exists_groupLikeUnitaryRep_right_iff hU hinjA

end GroupLikeCorollaries

end Papers.arxiv_2011_05875
