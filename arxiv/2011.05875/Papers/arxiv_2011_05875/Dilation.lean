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
import PaperLib.Analysis.GeneralizedFrame.Parameterization

/-!
# Orthonormal Factorable Weak OVFs, Naimark–Han–Larson Dilation, and Operator Characterizations

Biorthonormality characterizations of orthonormal factorable weak operator-valued frames, the
classical Naimark–Han–Larson dilation for Parseval Hilbert frames, the operator Naimark–Han–Larson
dilation for Parseval factorable weak OVFs, Holub-type tensor-coordinate characterizations, and
Christensen–Sun-type parameterizations relative to operator orthonormal bases
(`IsGOrthonormalBasis`) for Section 2 of `arXiv:2011.05875v1` (*Factorable Weak Operator-Valued
Frames* by K. Mahesh Krishna and P. Sam Johnson).

## Main declarations

- Biorthonormality: `isGBiorthonormal_iff_comp_adjoint_eq`,
  `isGBiorthonormal_iff_comp_adjoint_eq_ite`, `IsParsevalFactorableWeakOVF.ovfIdempotent_eq`,
  `IsFactorableWeakOVF.isOrthonormal_iff`, `IsFactorableWeakOVF.isOrthonormal_iff_ite`,
  `IsFactorableWeakOVF.isOrthonormal_nat_iff`,
  `isOrthonormalFactorableWeakOVF_iff_isParseval_and_isGBiorthonormal`.
- Classical Naimark–Han–Larson dilation: `naimarkDilationSpace`, `naimarkDilationInl`,
  `naimarkDilationProj`, `naimarkDilationEquiv`, `naimarkHilbertBasis`,
  `adjoint_naimarkDilationInl_naimarkHilbertBasis`,
  `naimarkDilationProj_naimarkHilbertBasis`, `exists_naimark_dilation`.
- Operator Naimark–Han–Larson dilation:
  `IsFactorableWeakOVF.range_ovfAnalysis_eq_iff_isStarProjection_ovfIdempotent`,
  `ovfDilationSpace`, `ovfDilationInl`, `ovfDilationB`, `ovfDilationPhi`,
  `IsParsevalFactorableWeakOVF.isOrthonormal_ovfDilation`,
  `IsParsevalFactorableWeakOVF.isOrthonormal_ovfDilation_of_range_eq`,
  `IsParsevalFactorableWeakOVF.exists_orthonormal_dilation`,
  `IsParsevalFactorableWeakOVF.exists_orthonormal_dilation_of_range_eq`.
- Tensor-coordinate & operator-ONB characterizations:
  `isFactorableWeakOVF_iff_exists_adjoint_ovfEmbed_comp`,
  `isRieszFactorableWeakOVF_iff_exists_adjoint_ovfEmbed_comp`,
  `isOrthonormalFactorableWeakOVF_iff_exists_adjoint_ovfEmbed_comp`,
  `isOrthonormalFactorableWeakOVF_iff_exists_adjoint_ovfEmbed_comp'`,
  `forall_inner_adjoint_eq_iff_comp_adjoint_eq`, `forall_inner_adjoint_eq_iff_comp_adjoint_eq_ite`,
  `isGOrthonormalBasis_norm_sq_eq_one`, `isGOrthonormalBasis_hasSeqSOTSum_id`,
  `isGOrthonormalBasis_adjoint_ovfEmbed`, `isFactorableWeakOVF_iff_exists_comp_of_onb`,
  `isRieszFactorableWeakOVF_iff_exists_comp_of_onb`,
  `isOrthonormalFactorableWeakOVF_iff_exists_comp_of_onb`,
  `isOrthonormalFactorableWeakOVF_iff_exists_comp_of_onb'`.
- Non-vacuity witness: `dilationWitnessVecA`, `dilationWitnessVecPsi`,
  `dilationWitnessA`, `dilationWitnessPsi`, `dilationWitness_nonvacuity`.

## Source correspondence

From `FACTORABLE.tex` Section 2:
- Proposition 2.9: `IsFactorableWeakOVF.isOrthonormal_iff`,
  `IsFactorableWeakOVF.isOrthonormal_iff_ite`, `IsFactorableWeakOVF.isOrthonormal_nat_iff`,
  `isOrthonormalFactorableWeakOVF_iff_isParseval_and_isGBiorthonormal`.
- Theorem 2.10: `naimarkDilationSpace`, `naimarkDilationInl`, `naimarkDilationProj`,
  `naimarkHilbertBasis`, `exists_naimark_dilation`.
- Theorem 2.12: `ovfDilationSpace`, `ovfDilationInl`, `ovfDilationB`,
  `ovfDilationPhi`, `IsFactorableWeakOVF.range_ovfAnalysis_eq_iff_isStarProjection_ovfIdempotent`,
  `IsParsevalFactorableWeakOVF.isOrthonormal_ovfDilation`,
  `IsParsevalFactorableWeakOVF.exists_orthonormal_dilation`.
- Theorem 2.13, Corollary 2.14, Corollary 2.15:
  `isFactorableWeakOVF_iff_exists_adjoint_ovfEmbed_comp`,
  `isRieszFactorableWeakOVF_iff_exists_adjoint_ovfEmbed_comp`,
  `isOrthonormalFactorableWeakOVF_iff_exists_adjoint_ovfEmbed_comp`.
- Definition 2.16, Example 2.17, Theorem 2.18, Corollary 2.19: `IsGOrthonormalBasis`,
  `forall_inner_adjoint_eq_iff_comp_adjoint_eq`, `isGOrthonormalBasis_norm_sq_eq_one`,
  `IsGOrthonormalBasis.gFrameCLM_eq_id`, `isGOrthonormalBasis_hasSeqSOTSum_id`,
  `isGOrthonormalBasis_adjoint_ovfEmbed`, `isFactorableWeakOVF_iff_exists_comp_of_onb`,
  `isRieszFactorableWeakOVF_iff_exists_comp_of_onb`,
  `isOrthonormalFactorableWeakOVF_iff_exists_comp_of_onb`.
-/

public section

namespace Papers.arxiv_2011_05875

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

/-! ### 1. Biorthonormality Characterization of Orthonormal Factorable Weak OVFs -/

section OrthonormalCharacterization

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- Equivalence between `IsGBiorthonormal A Ψ` and `Aᵢ Ψᵢ^* = id`, `Aᵢ Ψⱼ^* = 0` (`i ≠ j`). -/
theorem isGBiorthonormal_iff_comp_adjoint_eq {A Ψ : ι → H →L[𝕜] H₀} :
    IsGBiorthonormal A Ψ ↔
      (∀ i : ι, (A i).comp (Ψ i).adjoint = ContinuousLinearMap.id 𝕜 H₀) ∧
        ∀ i j : ι, i ≠ j → (A i).comp (Ψ j).adjoint = 0 := by
  rw [isGBiorthonormal_iff]
  refine and_congr ⟨fun h i ↦ ?_, fun h i y z ↦ ?_⟩ ⟨fun h i j hij ↦ ?_, fun h i j hij y z ↦ ?_⟩
  · ext z; refine ext_inner_left 𝕜 fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, h i y z,
      ContinuousLinearMap.id_apply]
  · rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, h i,
      ContinuousLinearMap.id_apply]
  · ext z; refine ext_inner_left 𝕜 fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, h i j hij y z,
      zero_apply, inner_zero_right]
  · rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, h i j hij,
      zero_apply, inner_zero_right]

/-- Kronecker-delta characterization of `IsGBiorthonormal A Ψ` in operator form. -/
theorem isGBiorthonormal_iff_comp_adjoint_eq_ite [DecidableEq ι] {A Ψ : ι → H →L[𝕜] H₀} :
    IsGBiorthonormal A Ψ ↔ ∀ i j : ι, (A i).comp (Ψ j).adjoint =
      if i = j then ContinuousLinearMap.id 𝕜 H₀ else 0 := by
  rw [isGBiorthonormal_iff_comp_adjoint_eq]
  refine ⟨fun ⟨hsame, hne⟩ i j ↦ ?_, fun h ↦
    ⟨fun i ↦ by simpa using h i i, fun i j hij ↦ by simpa [hij] using h i j⟩⟩
  split_ifs with hij; · subst hij; exact hsame i
  · exact hne i j hij
/-- For a Parseval factorable weak OVF `(A, Ψ)`, `ovfIdempotent A Ψ = θ_A θ_Ψ^*`. -/
theorem IsParsevalFactorableWeakOVF.ovfIdempotent_eq {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsParsevalFactorableWeakOVF A Ψ) :
    ovfIdempotent A Ψ = (ovfAnalysis A).comp (ovfAnalysis Ψ).adjoint := by
  obtain ⟨_, _, hS⟩ := isParsevalFactorableWeakOVF_iff.mp h
  rw [ovfIdempotent_def, hS, ← ContinuousLinearMap.one_def, Ring.inverse_one,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
private lemma comp_adjoint_ovfAnalysis_eq_id_iff_comp_adjoint_eq
    {A Ψ : ι → H →L[𝕜] H₀} (hA : IsGBessel A) (hΨ : IsGBessel Ψ) :
    (ovfAnalysis A).comp (ovfAnalysis Ψ).adjoint =
        ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) ↔
      (∀ i : ι, (A i).comp (Ψ i).adjoint = ContinuousLinearMap.id 𝕜 H₀) ∧
        ∀ i j : ι, i ≠ j → (A i).comp (Ψ j).adjoint = 0 := by
  have hentry : ∀ i j : ι,
      ((ovfEmbed 𝕜 i).adjoint.comp ((ovfAnalysis A).comp (ovfAnalysis Ψ).adjoint)).comp
        (ovfEmbed 𝕜 j) = (A i).comp (Ψ j).adjoint := fun i j ↦ by
    calc ((ovfEmbed 𝕜 i).adjoint.comp ((ovfAnalysis A).comp (ovfAnalysis Ψ).adjoint)).comp
            (ovfEmbed 𝕜 j)
        = ((ovfEmbed 𝕜 i).adjoint.comp (ovfAnalysis A)).comp
            ((ovfAnalysis Ψ).adjoint.comp (ovfEmbed 𝕜 j)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (A i).comp (Ψ j).adjoint := by
          rw [adjoint_ovfEmbed_comp_ovfAnalysis hA i, adjoint_ovfAnalysis_comp_ovfEmbed hΨ j]
  refine ⟨fun hid ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun ⟨hsame, hne⟩ ↦ ?_⟩
  · rw [← hentry i i, hid, ContinuousLinearMap.comp_id, adjoint_ovfEmbed_comp_ovfEmbed_self]
  · rw [← hentry i j, hid, ContinuousLinearMap.comp_id, adjoint_ovfEmbed_comp_ovfEmbed_of_ne 𝕜 hij]
  · classical
    ext z
    have hsingle : ∀ (j : ι) (y : H₀),
        ((ovfAnalysis A).comp (ovfAnalysis Ψ).adjoint) (ovfEmbed 𝕜 j y) = ovfEmbed 𝕜 j y := by
      intro j y; rw [ContinuousLinearMap.comp_apply, adjoint_ovfAnalysis_ovfEmbed hΨ j y]
      have hs := hasSum_ovfAnalysis hA ((Ψ j).adjoint y)
      have hterm : (fun i : ι ↦ ovfEmbed 𝕜 i (A i ((Ψ j).adjoint y))) =
          (fun i : ι ↦ if i = j then ovfEmbed 𝕜 j y else 0) := by
        funext i; by_cases hij : i = j
        · subst hij; have h1 := DFunLike.congr_fun (hsame i) y
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1; simp [h1]
        · have h0 := DFunLike.congr_fun (hne i j hij) y
          rw [ContinuousLinearMap.comp_apply, zero_apply] at h0; simp [hij, h0]
      rw [hterm] at hs; exact hs.unique (hasSum_ite_eq j (ovfEmbed 𝕜 j y))
    have hz := hasSum_ovfEmbed_adjoint 𝕜 z
    have hz' := ((ovfAnalysis A).comp (ovfAnalysis Ψ).adjoint).hasSum hz
    simp_rw [hsingle] at hz'; simpa using hz'.unique hz
/-- A factorable weak OVF `(A, Ψ)` is orthonormal if and only if it is Parseval and satisfies
`Aᵢ Ψᵢ^* = id` for all `i` and `Aᵢ Ψⱼ^* = 0` for all `i ≠ j`. -/
theorem IsFactorableWeakOVF.isOrthonormal_iff {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) :
    IsOrthonormalFactorableWeakOVF A Ψ ↔ IsParsevalFactorableWeakOVF A Ψ ∧
      (∀ i : ι, (A i).comp (Ψ i).adjoint = ContinuousLinearMap.id 𝕜 H₀) ∧
      ∀ i j : ι, i ≠ j → (A i).comp (Ψ j).adjoint = 0 := by
  obtain ⟨hA, hΨ, _⟩ := isFactorableWeakOVF_iff.mp h
  rw [isOrthonormalFactorableWeakOVF_iff, isRieszFactorableWeakOVF_iff,
    ← comp_adjoint_ovfAnalysis_eq_id_iff_comp_adjoint_eq hA hΨ]
  refine ⟨fun ⟨hp, _, hid⟩ ↦ ⟨hp, by rwa [hp.ovfIdempotent_eq] at hid⟩,
    fun ⟨hp, hid⟩ ↦ ⟨hp, h, by rwa [hp.ovfIdempotent_eq]⟩⟩
/-- Kronecker-delta characterization of `IsOrthonormalFactorableWeakOVF` for `(A, Ψ)`. -/
theorem IsFactorableWeakOVF.isOrthonormal_iff_ite [DecidableEq ι] {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) :
    IsOrthonormalFactorableWeakOVF A Ψ ↔ IsParsevalFactorableWeakOVF A Ψ ∧
      ∀ i j : ι, (A i).comp (Ψ j).adjoint =
        if i = j then ContinuousLinearMap.id 𝕜 H₀ else 0 := by
  rw [h.isOrthonormal_iff, ← isGBiorthonormal_iff_comp_adjoint_eq,
    isGBiorthonormal_iff_comp_adjoint_eq_ite]
/-- Sequential `ℕ`-indexed characterization of `IsOrthonormalFactorableWeakOVF` for `(A, Ψ)`. -/
theorem IsFactorableWeakOVF.isOrthonormal_nat_iff {A Ψ : ℕ → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) :
    IsOrthonormalFactorableWeakOVF A Ψ ↔ IsParsevalWeakOVF A Ψ ∧
      (∀ n : ℕ, (A n).comp (Ψ n).adjoint = ContinuousLinearMap.id 𝕜 H₀) ∧
      ∀ n m : ℕ, n ≠ m → (A n).comp (Ψ m).adjoint = 0 := by
  obtain ⟨hA, hΨ, _⟩ := isFactorableWeakOVF_iff.mp h; rw [h.isOrthonormal_iff]
  refine and_congr_left fun _ ↦ ⟨IsParsevalFactorableWeakOVF.isParsevalWeakOVF, fun hp ↦ ?_⟩
  exact isParsevalFactorableWeakOVF_iff.mpr
    ⟨hA, hΨ, h.isWeakOVF.2.symm.trans hp.seqWeakOVFFrameOp_eq_id⟩
/-- Bridge between `IsOrthonormalFactorableWeakOVF A Ψ`, `IsParsevalFactorableWeakOVF A Ψ`, and
`IsGBiorthonormal A Ψ`. -/
theorem isOrthonormalFactorableWeakOVF_iff_isParseval_and_isGBiorthonormal
    {A Ψ : ι → H →L[𝕜] H₀} :
    IsOrthonormalFactorableWeakOVF A Ψ ↔
      IsParsevalFactorableWeakOVF A Ψ ∧ IsGBiorthonormal A Ψ := by
  refine ⟨fun ho ↦ ?_, fun ⟨hp, hbi⟩ ↦ ?_⟩
  · obtain ⟨hp, _⟩ := isOrthonormalFactorableWeakOVF_iff.mp ho
    have h := (hp.isFactorableWeakOVF.isOrthonormal_iff).mp ho
    exact ⟨h.1, isGBiorthonormal_iff_comp_adjoint_eq.mpr h.2⟩
  · exact (hp.isFactorableWeakOVF.isOrthonormal_iff).mpr
      ⟨hp, isGBiorthonormal_iff_comp_adjoint_eq.mp hbi⟩
end OrthonormalCharacterization

/-! ### 2. Classical Naimark–Han–Larson Dilation for Parseval Frames -/

section NaimarkDilationDefs

universe u₁ u₂ u₃
variable (𝕜 : Type u₁) [RCLike 𝕜] {H : Type u₂} {ι : Type u₃}
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Explicit dilation Hilbert space `H ⊕₂ (range T_{τ})ᗮ` for `τ : ι → H` via `WithLp 2`. -/
abbrev naimarkDilationSpace (τ : ι → H) : Type (max u₁ u₂ u₃) :=
  WithLp 2 (H × ↥(LinearMap.range (gAnalysisCLM (scalarGFamily 𝕜 τ)).toLinearMap)ᗮ)

/-- Canonical isometric inclusion `h ↦ (h, 0)` of `H` into `naimarkDilationSpace 𝕜 τ`. -/
noncomputable def naimarkDilationInl (τ : ι → H) : H →ₗᵢ[𝕜] naimarkDilationSpace 𝕜 τ where
  toLinearMap :=
    (WithLp.linearEquiv 2 𝕜
      (H ×
        ↥(LinearMap.range (gAnalysisCLM (scalarGFamily 𝕜 τ)).toLinearMap)ᗮ)).symm.toLinearMap.comp
      (LinearMap.inl 𝕜 H ↥(LinearMap.range (gAnalysisCLM (scalarGFamily 𝕜 τ)).toLinearMap)ᗮ)
  norm_map' h := WithLp.norm_toLp_fst 2 H _ h

/-- Definitional equation for `naimarkDilationInl`. -/
theorem naimarkDilationInl_def (τ : ι → H) (h : H) :
    naimarkDilationInl 𝕜 τ h = WithLp.toLp 2 (h, 0) := by rfl
@[simp, grind =] theorem naimarkDilationInl_apply (τ : ι → H) (h : H) :
    naimarkDilationInl 𝕜 τ h = WithLp.toLp 2 (h, 0) := by rfl

/-- Canonical orthogonal projection `(h, g) ↦ (h, 0)` on `naimarkDilationSpace 𝕜 τ` onto `H`. -/
noncomputable def naimarkDilationProj (τ : ι → H) :
    naimarkDilationSpace 𝕜 τ →L[𝕜] naimarkDilationSpace 𝕜 τ :=
  (naimarkDilationInl 𝕜 τ).toContinuousLinearMap.comp
    (WithLp.fstL 2 𝕜 H ↥(LinearMap.range (gAnalysisCLM (scalarGFamily 𝕜 τ)).toLinearMap)ᗮ)
/-- Definitional equation for `naimarkDilationProj`. -/
theorem naimarkDilationProj_def (τ : ι → H) :
    naimarkDilationProj 𝕜 τ = (naimarkDilationInl 𝕜 τ).toContinuousLinearMap.comp
      (WithLp.fstL 2 𝕜 H ↥(LinearMap.range (gAnalysisCLM (scalarGFamily 𝕜 τ)).toLinearMap)ᗮ) := by
  rfl
@[simp, grind =] theorem naimarkDilationProj_apply (τ : ι → H) (w : naimarkDilationSpace 𝕜 τ) :
    naimarkDilationProj 𝕜 τ w = WithLp.toLp 2 (w.fst, 0) := by rfl

end NaimarkDilationDefs

section NaimarkDilation

universe u₁ u₂ u₃
variable {𝕜 : Type u₁} {H : Type u₂} {ι : Type u₃} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

@[simp, grind =] theorem adjoint_toContinuousLinearMap_naimarkDilationInl_apply (τ : ι → H)
    (w : naimarkDilationSpace 𝕜 τ) :
    (naimarkDilationInl 𝕜 τ).toContinuousLinearMap.adjoint w = w.fst := by
  refine ext_inner_right 𝕜 fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
    naimarkDilationInl_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_toLp,
    inner_zero_right, add_zero]

variable (𝕜) in
/-- `naimarkDilationProj 𝕜 τ` is an orthogonal projection onto `range (naimarkDilationInl 𝕜 τ)`. -/
theorem isStarProjection_naimarkDilationProj (τ : ι → H) :
    IsStarProjection (naimarkDilationProj 𝕜 τ) ∧
      LinearMap.range (naimarkDilationProj 𝕜 τ).toLinearMap =
        LinearMap.range (naimarkDilationInl 𝕜 τ).toLinearMap := by
  refine ⟨⟨?_, ?_⟩, le_antisymm ?_ ?_⟩
  · change (naimarkDilationProj 𝕜 τ).comp (naimarkDilationProj 𝕜 τ) = naimarkDilationProj 𝕜 τ
    ext w; simp
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
    change ⟪naimarkDilationProj 𝕜 τ u, v⟫_𝕜 = ⟪u, naimarkDilationProj 𝕜 τ v⟫_𝕜
    simp [WithLp.prod_inner_apply]
  · rintro w ⟨u, rfl⟩; exact ⟨u.fst, rfl⟩
  · rintro w ⟨h, rfl⟩; exact ⟨naimarkDilationInl 𝕜 τ h, by simp⟩

private lemma gFrameCLM_eq_one_of_isParsevalGFrame {Λ : ι → H →L[𝕜] 𝕜}
    (hΛ : IsParsevalGFrame Λ) : gFrameCLM Λ = 1 := by
  have hsym : ((gFrameCLM Λ - 1 : H →L[𝕜] H) : H →ₗ[𝕜] H).IsSymmetric :=
    ((isSelfAdjoint_gFrameCLM Λ).sub (IsSelfAdjoint.one _)).isSymmetric
  have hzero : (gFrameCLM Λ - 1 : H →L[𝕜] H) = 0 := by
    rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero,
      ← hsym.inner_map_self_eq_zero]
    intro f; change ⟪(gFrameCLM Λ - 1) f, f⟫_𝕜 = 0
    rw [sub_apply, one_apply_eq_self, inner_sub_left, inner_gFrameCLM_left,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_pow, norm_gAnalysisCLM_apply_sq hΛ.isGFrame.isGBessel,
      hΛ.tsum_eq f, sub_self]
  exact sub_eq_zero.mp hzero

/-- Unitary equivalence `naimarkDilationSpace 𝕜 τ ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2` induced by a
Parseval vector frame `τ : ι → H`. -/
noncomputable def naimarkDilationEquiv {τ : ι → H}
    (hτ : IsParsevalFrame 𝕜 τ) : naimarkDilationSpace 𝕜 τ ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 := by
  let Λ := scalarGFamily 𝕜 τ
  have hP : IsParsevalGFrame Λ := isParsevalGFrame_scalarGFamily_iff.mpr hτ
  have hS : gFrameCLM Λ = 1 := gFrameCLM_eq_one_of_isParsevalGFrame hP
  let θ : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 := gAnalysisCLM Λ
  let M : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) := LinearMap.range θ.toLinearMap
  have hcomp_orth : ∀ z : lp (fun _ : ι ↦ 𝕜) 2, z - θ (gSynthesisCLM Λ z) ∈ Mᗮ := by
    intro z u hu; obtain ⟨x, rfl⟩ := hu; change ⟪θ x, z - θ (gSynthesisCLM Λ z)⟫_𝕜 = 0
    rw [inner_sub_right, ← inner_gSynthesisCLM_left, ← gFrameCLM_apply, hS, one_apply_eq_self,
      gSynthesisCLM_def, ContinuousLinearMap.adjoint_inner_right, sub_self]
  have hsyn_orth : ∀ g : ↥Mᗮ, gSynthesisCLM Λ (g : lp (fun _ : ι ↦ 𝕜) 2) = 0 := fun g ↦ by
    refine ext_inner_right 𝕜 fun x ↦ ?_
    rw [inner_gSynthesisCLM_left, inner_zero_left]
    exact (Submodule.mem_orthogonal' M (g : lp (fun _ : ι ↦ 𝕜) 2)).mp g.2 (θ x) ⟨x, rfl⟩
  exact
    { toFun := fun w ↦ θ w.fst + (w.snd : lp (fun _ : ι ↦ 𝕜) 2)
      invFun := fun z ↦
        WithLp.toLp 2 (gSynthesisCLM Λ z, ⟨z - θ (gSynthesisCLM Λ z), hcomp_orth z⟩)
      map_add' := fun u v ↦ by
        change θ (u.fst + v.fst) + ((u.snd : lp (fun _ : ι ↦ 𝕜) 2) + v.snd) =
          (θ u.fst + u.snd) + (θ v.fst + v.snd)
        rw [map_add]; abel
      map_smul' := fun c u ↦ by
        change θ (c • u.fst) + c • (u.snd : lp (fun _ : ι ↦ 𝕜) 2) = c • (θ u.fst + u.snd)
        rw [map_smul, smul_add]
      left_inv := fun w ↦ by
        have h1 : gSynthesisCLM Λ (θ w.fst + (w.snd : lp (fun _ : ι ↦ 𝕜) 2)) = w.fst := by
          rw [map_add, ← gFrameCLM_apply, hS, one_apply_eq_self, hsyn_orth w.snd, add_zero]
        apply WithLp.ofLp_injective 2; refine Prod.ext h1 (Subtype.ext ?_)
        change (θ w.fst + (w.snd : lp (fun _ : ι ↦ 𝕜) 2)) -
            θ (gSynthesisCLM Λ (θ w.fst + (w.snd : lp (fun _ : ι ↦ 𝕜) 2))) =
          (w.snd : lp (fun _ : ι ↦ 𝕜) 2)
        rw [h1, add_sub_cancel_left]
      right_inv := fun z ↦ by simp
      norm_map' := fun w ↦ by
        change ‖θ w.fst + (w.snd : lp (fun _ : ι ↦ 𝕜) 2)‖ = ‖w‖
        have horth : ⟪θ w.fst, (w.snd : lp (fun _ : ι ↦ 𝕜) 2)⟫_𝕜 = 0 :=
          w.snd.2 (θ w.fst) ⟨w.fst, rfl⟩
        have hθnorm : ‖θ w.fst‖ ^ 2 = ‖w.fst‖ ^ 2 := by
          rw [norm_gAnalysisCLM_apply_sq hP.isGFrame.isGBessel, hP.tsum_eq]
        have hsq : ‖θ w.fst + (w.snd : lp (fun _ : ι ↦ 𝕜) 2)‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_add_left, inner_add_right, inner_add_right,
            horth, show ⟪(w.snd : lp (fun _ : ι ↦ 𝕜) 2), θ w.fst⟫_𝕜 = 0 by
              rw [← inner_conj_symm, horth, map_zero],
            add_zero, zero_add, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq, hθnorm,
            Submodule.norm_coe, ← WithLp.prod_norm_sq_eq_of_L2]
        nlinarith [norm_nonneg (θ w.fst + (w.snd : lp (fun _ : ι ↦ 𝕜) 2)), norm_nonneg w] }

/-- Explicit orthonormal basis `HilbertBasis ι 𝕜 (naimarkDilationSpace 𝕜 τ)` dilating `τ`. -/
noncomputable def naimarkHilbertBasis {τ : ι → H}
    (hτ : IsParsevalFrame 𝕜 τ) : HilbertBasis ι 𝕜 (naimarkDilationSpace 𝕜 τ) :=
  HilbertBasis.ofRepr (naimarkDilationEquiv hτ)
/-- First coordinate `(naimarkHilbertBasis hτ i).fst` recovers `τ i`. -/
@[simp, grind =] theorem fst_naimarkHilbertBasis
    {τ : ι → H} (hτ : IsParsevalFrame 𝕜 τ) (i : ι) :
    (naimarkHilbertBasis hτ i).fst = τ i := by
  classical
  have hP : IsParsevalGFrame (scalarGFamily 𝕜 τ) := isParsevalGFrame_scalarGFamily_iff.mpr hτ
  change gSynthesisCLM (scalarGFamily 𝕜 τ) (lp.single 2 i (1 : 𝕜)) = τ i
  rw [gSynthesisCLM_single hP.isGFrame.isGBessel, adjoint_scalarGFamily_one]
/-- First coordinate of `naimarkHilbertBasis hτ i` recovers `τ i` via `(naimarkDilationInl)^*`. -/
@[grind =] theorem adjoint_naimarkDilationInl_naimarkHilbertBasis
    {τ : ι → H} (hτ : IsParsevalFrame 𝕜 τ) (i : ι) :
    (naimarkDilationInl 𝕜 τ).toContinuousLinearMap.adjoint (naimarkHilbertBasis hτ i) = τ i := by
  rw [adjoint_toContinuousLinearMap_naimarkDilationInl_apply, fst_naimarkHilbertBasis]
/-- Orthogonal projection `naimarkDilationProj 𝕜 τ` maps `b i` to `naimarkDilationInl 𝕜 τ (τ i)`. -/
@[grind =] theorem naimarkDilationProj_naimarkHilbertBasis
    {τ : ι → H} (hτ : IsParsevalFrame 𝕜 τ) (i : ι) :
    naimarkDilationProj 𝕜 τ (naimarkHilbertBasis hτ i) = naimarkDilationInl 𝕜 τ (τ i) := by
  rw [naimarkDilationProj_apply, fst_naimarkHilbertBasis, naimarkDilationInl_apply]
/-- Naimark–Han–Larson dilation theorem for Parseval vector frames: every Parseval frame `τ : ι → H`
dilates to a `HilbertBasis` on a Hilbert space `H₁` containing `H` isometrically via `J`, with an
orthogonal projection `P` onto `J(H)` satisfying `J^* (b i) = τ i` and `P (b i) = J (τ i)`. -/
theorem exists_naimark_dilation {τ : ι → H} (hτ : IsParsevalFrame 𝕜 τ) :
    ∃ (H₁ : Type (max u₁ u₂ u₃)) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace 𝕜 H₁)
      (_ : CompleteSpace H₁) (J : H →ₗᵢ[𝕜] H₁) (b : HilbertBasis ι 𝕜 H₁) (P : H₁ →L[𝕜] H₁),
      IsStarProjection P ∧ LinearMap.range P.toLinearMap = LinearMap.range J.toLinearMap ∧
        (∀ i : ι, J.toContinuousLinearMap.adjoint (b i) = τ i) ∧ ∀ i : ι, P (b i) = J (τ i) := by
  obtain ⟨hproj, hrange⟩ := isStarProjection_naimarkDilationProj 𝕜 τ
  exact ⟨naimarkDilationSpace 𝕜 τ, inferInstance, inferInstance, inferInstance,
    naimarkDilationInl 𝕜 τ, naimarkHilbertBasis hτ, naimarkDilationProj 𝕜 τ, hproj, hrange,
    adjoint_naimarkDilationInl_naimarkHilbertBasis hτ,
    naimarkDilationProj_naimarkHilbertBasis hτ⟩
end NaimarkDilation

/-! ### 3. Operator Naimark–Han–Larson Dilation for Parseval Factorable Weak OVFs -/

section OperatorDilationSpace

universe u₁ u₂ u₃ u₄
variable {𝕜 : Type u₁} {H : Type u₂} {H₀ : Type u₃} {ι : Type u₄} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- Explicit dilation Hilbert space `H ⊕₂ (range θ_A)ᗮ` of an operator family `A` via `WithLp 2`. -/
abbrev ovfDilationSpace (A : ι → H →L[𝕜] H₀) : Type (max u₁ u₂ u₃ u₄) :=
  WithLp 2 (H × ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ)
/-- Canonical isometric inclusion `h ↦ (h, 0)` of `H` into `ovfDilationSpace A`. -/
noncomputable def ovfDilationInl (A : ι → H →L[𝕜] H₀) : H →ₗᵢ[𝕜] ovfDilationSpace A where
  toLinearMap :=
    (WithLp.linearEquiv 2 𝕜
      (H × ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ)).symm.toLinearMap.comp
      (LinearMap.inl 𝕜 H ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ)
  norm_map' h := WithLp.norm_toLp_fst 2 H _ h
/-- Definitional equation for `ovfDilationInl`. -/
theorem ovfDilationInl_def (A : ι → H →L[𝕜] H₀) (h : H) :
    ovfDilationInl A h = WithLp.toLp 2 (h, 0) := by rfl
@[simp, grind =] theorem ovfDilationInl_apply (A : ι → H →L[𝕜] H₀) (h : H) :
    ovfDilationInl A h = WithLp.toLp 2 (h, 0) := by rfl
end OperatorDilationSpace

section OperatorDilation

universe u₁ u₂ u₃ u₄
variable {𝕜 : Type u₁} {H : Type u₂} {H₀ : Type u₃} {ι : Type u₄} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

private lemma adjoint_ringInverse_eq_of_isUnit {T : H →L[𝕜] H} (hu : IsUnit T) :
    (Ring.inverse T).adjoint = Ring.inverse T.adjoint := by
  obtain ⟨u, rfl⟩ := hu
  let uVal : H →L[𝕜] H := (u : H →L[𝕜] H)
  let uInv : H →L[𝕜] H := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
  let uAdj : (H →L[𝕜] H)ˣ :=
    { val := uVal.adjoint
      inv := uInv.adjoint
      val_inv := by
        rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
          ← ContinuousLinearMap.mul_def, u.inv_mul, ContinuousLinearMap.one_def,
          ContinuousLinearMap.adjoint_id]
      inv_val := by
        rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
          ← ContinuousLinearMap.mul_def, u.mul_inv, ContinuousLinearMap.one_def,
          ContinuousLinearMap.adjoint_id] }
  rw [show Ring.inverse uVal = uInv from Ring.inverse_unit u,
    show Ring.inverse uVal.adjoint = uInv.adjoint from Ring.inverse_unit uAdj]

private lemma adjoint_ovfIdempotent_eq {A Ψ : ι → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    (ovfIdempotent A Ψ).adjoint = ovfIdempotent Ψ A := by
  obtain ⟨_, _, hu⟩ := isFactorableWeakOVF_iff.mp h
  rw [ovfIdempotent_def, ovfIdempotent_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    adjoint_ringInverse_eq_of_isUnit hu, adjoint_ovfFrameOp, ContinuousLinearMap.comp_assoc]

/-- For any factorable weak OVF `(A, Ψ)`, `range θ_A = range θ_Ψ` if and only if `ovfIdempotent A Ψ`
is an orthogonal projection (`IsStarProjection`). -/
theorem IsFactorableWeakOVF.range_ovfAnalysis_eq_iff_isStarProjection_ovfIdempotent
    {A Ψ : ι → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    LinearMap.range (ovfAnalysis A).toLinearMap =
        LinearMap.range (ovfAnalysis Ψ).toLinearMap ↔
      IsStarProjection (ovfIdempotent A Ψ) := by
  have hΨA : IsFactorableWeakOVF Ψ A := isFactorableWeakOVF_comm.mp h
  refine ⟨fun hrange ↦ ⟨h.isIdempotentElem_ovfIdempotent.1, ?_⟩, fun hproj ↦ ?_⟩
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    have hcomp : (ovfIdempotent A Ψ).comp (ovfIdempotent A Ψ).adjoint =
        (ovfIdempotent A Ψ).adjoint := by
      ext z
      have hz : (ovfIdempotent A Ψ).adjoint z ∈ LinearMap.range (ovfAnalysis A).toLinearMap := by
        rw [hrange, adjoint_ovfIdempotent_eq h, ← hΨA.isIdempotentElem_ovfIdempotent.2]
        exact ⟨z, rfl⟩
      obtain ⟨x, hx⟩ := hz
      change ovfIdempotent A Ψ ((ovfIdempotent A Ψ).adjoint z) = (ovfIdempotent A Ψ).adjoint z
      rw [← hx]; exact DFunLike.congr_fun h.ovfIdempotent_comp_ovfAnalysis x
    have hadj := congrArg ContinuousLinearMap.adjoint hcomp
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at hadj
    exact hcomp.symm.trans hadj
  · have hself : (ovfIdempotent A Ψ).adjoint = ovfIdempotent A Ψ := by
      simpa only [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] using hproj.isSelfAdjoint
    rw [← h.isIdempotentElem_ovfIdempotent.2, ← hΨA.isIdempotentElem_ovfIdempotent.2,
      ← adjoint_ovfIdempotent_eq h, hself]

/-- First dilated operator family `Bᵢ : ovfDilationSpace A →L[𝕜] H₀` sending
`(h, g) ↦ Aᵢ h + Lᵢ^* (I - P_{A, Ψ}) g`. -/
noncomputable def ovfDilationB (A Ψ : ι → H →L[𝕜] H₀) (i : ι) : ovfDilationSpace A →L[𝕜] H₀ :=
  (A i).comp (WithLp.fstL 2 𝕜 H ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ) +
    (ovfEmbed 𝕜 i).adjoint.comp
      ((ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) -
          ovfIdempotent A Ψ).comp ((LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ.subtypeL.comp
        (WithLp.sndL 2 𝕜 H ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ)))
/-- Definitional equation for `ovfDilationB`. -/
theorem ovfDilationB_def (A Ψ : ι → H →L[𝕜] H₀) (i : ι) :
    ovfDilationB A Ψ i =
      (A i).comp (WithLp.fstL 2 𝕜 H ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ) +
        (ovfEmbed 𝕜 i).adjoint.comp
          ((ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) -
              ovfIdempotent A Ψ).comp ((LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ.subtypeL.comp
            (WithLp.sndL 2 𝕜 H ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ))) := by rfl
@[simp, grind =] theorem ovfDilationB_apply (A Ψ : ι → H →L[𝕜] H₀) (i : ι)
    (w : ovfDilationSpace A) :
    ovfDilationB A Ψ i w = A i w.fst + (ovfEmbed 𝕜 i).adjoint
      ((ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) - ovfIdempotent A Ψ)
        (w.snd : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀)) := by rfl
@[simp, grind =] theorem ovfDilationB_comp_ovfDilationInl (A Ψ : ι → H →L[𝕜] H₀) (i : ι) :
    (ovfDilationB A Ψ i).comp (ovfDilationInl A).toContinuousLinearMap = A i := by ext h; simp

/-- Second dilated operator family `Φᵢ : ovfDilationSpace A →L[𝕜] H₀` sending
`(h, g) ↦ Ψᵢ h + Lᵢ^* (I - P_{A, Ψ}) g`. -/
noncomputable def ovfDilationPhi (A Ψ : ι → H →L[𝕜] H₀) (i : ι) : ovfDilationSpace A →L[𝕜] H₀ :=
  (Ψ i).comp (WithLp.fstL 2 𝕜 H ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ) +
    (ovfEmbed 𝕜 i).adjoint.comp
      ((ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) -
          ovfIdempotent A Ψ).comp ((LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ.subtypeL.comp
        (WithLp.sndL 2 𝕜 H ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ)))
/-- Definitional equation for `ovfDilationPhi`. -/
theorem ovfDilationPhi_def (A Ψ : ι → H →L[𝕜] H₀) (i : ι) :
    ovfDilationPhi A Ψ i =
      (Ψ i).comp (WithLp.fstL 2 𝕜 H ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ) +
        (ovfEmbed 𝕜 i).adjoint.comp
          ((ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) -
              ovfIdempotent A Ψ).comp ((LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ.subtypeL.comp
            (WithLp.sndL 2 𝕜 H ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ))) := by rfl
@[simp, grind =] theorem ovfDilationPhi_apply (A Ψ : ι → H →L[𝕜] H₀) (i : ι)
    (w : ovfDilationSpace A) :
    ovfDilationPhi A Ψ i w = Ψ i w.fst + (ovfEmbed 𝕜 i).adjoint
      ((ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) - ovfIdempotent A Ψ)
        (w.snd : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀)) := by rfl
@[simp, grind =] theorem ovfDilationPhi_comp_ovfDilationInl (A Ψ : ι → H →L[𝕜] H₀) (i : ι) :
    (ovfDilationPhi A Ψ i).comp (ovfDilationInl A).toContinuousLinearMap = Ψ i := by ext h; simp

private noncomputable def ovfIdempotentCompl (A Ψ : ι → H →L[𝕜] H₀) :
    HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ :=
  ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) - ovfIdempotent A Ψ
private lemma ovfIdempotentCompl_apply (A Ψ : ι → H →L[𝕜] H₀)
    (z : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) :
    ovfIdempotentCompl A Ψ z = z - ovfIdempotent A Ψ z := by rfl
private lemma adjoint_ovfIdempotentCompl {A Ψ : ι → H →L[𝕜] H₀}
    (hproj : IsStarProjection (ovfIdempotent A Ψ)) :
    (ovfIdempotentCompl A Ψ).adjoint = ovfIdempotentCompl A Ψ := by
  have hP : (ovfIdempotent A Ψ).adjoint = ovfIdempotent A Ψ := by
    simpa only [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] using hproj.isSelfAdjoint
  rw [ovfIdempotentCompl, map_sub, ContinuousLinearMap.adjoint_id, hP]
private lemma ovfIdempotentCompl_ovfAnalysis_eq_zero {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) (x : H) :
    ovfIdempotentCompl A Ψ (ovfAnalysis A x) = 0 := by
  rw [ovfIdempotentCompl_apply, ← ContinuousLinearMap.comp_apply,
    h.ovfIdempotent_comp_ovfAnalysis, sub_self]
private lemma ovfIdempotentCompl_mem_orthogonal {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) (hproj : IsStarProjection (ovfIdempotent A Ψ))
    (z : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) :
    ovfIdempotentCompl A Ψ z ∈ (LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ := by
  rintro u ⟨x, rfl⟩; change ⟪ovfAnalysis A x, ovfIdempotentCompl A Ψ z⟫_𝕜 = 0
  rw [← adjoint_ovfIdempotentCompl hproj, ContinuousLinearMap.adjoint_inner_right,
    ovfIdempotentCompl_ovfAnalysis_eq_zero h x, inner_zero_left]
private lemma adjoint_ovfAnalysis_orthogonal_eq_zero {A Ψ : ι → H →L[𝕜] H₀}
    (hrange : LinearMap.range (ovfAnalysis A).toLinearMap =
      LinearMap.range (ovfAnalysis Ψ).toLinearMap)
    (g : ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ) :
    (ovfAnalysis Ψ).adjoint (g : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) = 0 := by
  have hg : (g : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) ∈
      (LinearMap.range (ovfAnalysis Ψ).toLinearMap)ᗮ := hrange ▸ g.2
  refine ext_inner_left 𝕜 fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  exact hg (ovfAnalysis Ψ x) ⟨x, rfl⟩
private lemma ovfIdempotentCompl_orthogonal_eq {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsParsevalFactorableWeakOVF A Ψ)
    (hrange : LinearMap.range (ovfAnalysis A).toLinearMap =
      LinearMap.range (ovfAnalysis Ψ).toLinearMap)
    (g : ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ) :
    ovfIdempotentCompl A Ψ (g : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) = g := by
  rw [ovfIdempotentCompl_apply, h.ovfIdempotent_eq, ContinuousLinearMap.comp_apply,
    adjoint_ovfAnalysis_orthogonal_eq_zero hrange g, map_zero, sub_zero]
private noncomputable def ovfDilationAnalysisOp (A Ψ C : ι → H →L[𝕜] H₀) :
    ovfDilationSpace A →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ :=
  (ovfAnalysis C).comp (WithLp.fstL 2 𝕜 H ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ) +
    (ovfIdempotentCompl A Ψ).comp ((LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ.subtypeL.comp
      (WithLp.sndL 2 𝕜 H ↥(LinearMap.range (ovfAnalysis A).toLinearMap)ᗮ))
private lemma ovfDilationAnalysisOp_apply (A Ψ C : ι → H →L[𝕜] H₀) (w : ovfDilationSpace A) :
    ovfDilationAnalysisOp A Ψ C w = ovfAnalysis C w.fst +
      ovfIdempotentCompl A Ψ (w.snd : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) := by rfl
private lemma isGBessel_and_ovfAnalysis_ovfDilationB {A Ψ : ι → H →L[𝕜] H₀} (hA : IsGBessel A) :
    IsGBessel (ovfDilationB A Ψ) ∧ ovfAnalysis (ovfDilationB A Ψ) = ovfDilationAnalysisOp A Ψ A :=
  isGBessel_of_eq_adjoint_ovfEmbed_comp fun i ↦ by
    ext w; rw [ovfDilationB_apply, ContinuousLinearMap.comp_apply, ovfDilationAnalysisOp_apply,
      map_add, adjoint_ovfEmbed_ovfAnalysis_apply hA i w.fst]; rfl
private lemma isGBessel_and_ovfAnalysis_ovfDilationPhi {A Ψ : ι → H →L[𝕜] H₀}
    (hΨ : IsGBessel Ψ) :
    IsGBessel (ovfDilationPhi A Ψ) ∧
      ovfAnalysis (ovfDilationPhi A Ψ) = ovfDilationAnalysisOp A Ψ Ψ :=
  isGBessel_of_eq_adjoint_ovfEmbed_comp fun i ↦ by
    ext w; rw [ovfDilationPhi_apply, ContinuousLinearMap.comp_apply, ovfDilationAnalysisOp_apply,
      map_add, adjoint_ovfEmbed_ovfAnalysis_apply hΨ i w.fst]; rfl
private lemma adjoint_ovfDilationAnalysisOp_psi {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) (hproj : IsStarProjection (ovfIdempotent A Ψ))
    (z : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) :
    (ovfDilationAnalysisOp A Ψ Ψ).adjoint z =
      WithLp.toLp 2 ((ovfAnalysis Ψ).adjoint z,
        ⟨ovfIdempotentCompl A Ψ z, ovfIdempotentCompl_mem_orthogonal h hproj z⟩) := by
  refine ext_inner_right 𝕜 fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ovfDilationAnalysisOp_apply,
    WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_left (ovfIdempotentCompl A Ψ),
    adjoint_ovfIdempotentCompl hproj]; rfl

private lemma inner_ovfDilationAnalysisOp_eq {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsParsevalFactorableWeakOVF A Ψ)
    (hrange : LinearMap.range (ovfAnalysis A).toLinearMap =
      LinearMap.range (ovfAnalysis Ψ).toLinearMap)
    (w u : ovfDilationSpace A) :
    ⟪ovfDilationAnalysisOp A Ψ A w, ovfDilationAnalysisOp A Ψ Ψ u⟫_𝕜 =
      ⟪w.fst, u.fst⟫_𝕜 + ⟪w.snd, u.snd⟫_𝕜 := by
  have hS : ovfFrameOp A Ψ = ContinuousLinearMap.id 𝕜 H :=
    ((isParsevalFactorableWeakOVF_iff.mp h).2).2
  rw [ovfDilationAnalysisOp_apply, ovfDilationAnalysisOp_apply,
    ovfIdempotentCompl_orthogonal_eq h hrange w.snd,
    ovfIdempotentCompl_orthogonal_eq h hrange u.snd,
    inner_add_left, inner_add_right, inner_add_right]
  have h1 : ⟪ovfAnalysis A w.fst, ovfAnalysis Ψ u.fst⟫_𝕜 = ⟪w.fst, u.fst⟫_𝕜 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ovfFrameOp_apply,
      DFunLike.congr_fun hS w.fst, ContinuousLinearMap.id_apply]
  have h2 : ⟪ovfAnalysis A w.fst, (u.snd : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀)⟫_𝕜 = 0 :=
    u.snd.2 (ovfAnalysis A w.fst) ⟨w.fst, rfl⟩
  have h3 : ⟪(w.snd : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀), ovfAnalysis Ψ u.fst⟫_𝕜 = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left,
      adjoint_ovfAnalysis_orthogonal_eq_zero hrange w.snd, inner_zero_left]
  rw [h1, h2, h3, add_zero, zero_add, Submodule.coe_inner]
private lemma adjoint_comp_ovfDilationAnalysisOp_eq_id {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsParsevalFactorableWeakOVF A Ψ)
    (hrange : LinearMap.range (ovfAnalysis A).toLinearMap =
      LinearMap.range (ovfAnalysis Ψ).toLinearMap) :
    (ovfDilationAnalysisOp A Ψ Ψ).adjoint.comp (ovfDilationAnalysisOp A Ψ A) =
      ContinuousLinearMap.id 𝕜 (ovfDilationSpace A) := by
  refine ContinuousLinearMap.ext fun w ↦ ext_inner_right 𝕜 fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_ovfDilationAnalysisOp_eq h hrange w u, ContinuousLinearMap.id_apply,
    WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_snd]

/-- Explicit operator Naimark–Han–Larson dilation: for a Parseval factorable weak OVF `(A, Ψ)`
satisfying `range θ_A = range θ_Ψ` and `IsStarProjection (ovfIdempotent A Ψ)`, the dilated pair
`(ovfDilationB A Ψ, ovfDilationPhi A Ψ)` is an orthonormal factorable weak OVF on
`ovfDilationSpace A`. -/
theorem IsParsevalFactorableWeakOVF.isOrthonormal_ovfDilation {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsParsevalFactorableWeakOVF A Ψ)
    (hrange : LinearMap.range (ovfAnalysis A).toLinearMap =
      LinearMap.range (ovfAnalysis Ψ).toLinearMap)
    (hproj : IsStarProjection (ovfIdempotent A Ψ)) :
    IsOrthonormalFactorableWeakOVF (ovfDilationB A Ψ) (ovfDilationPhi A Ψ) := by
  obtain ⟨hA, hΨ, _⟩ := isParsevalFactorableWeakOVF_iff.mp h
  obtain ⟨hB_bess, hθB⟩ := isGBessel_and_ovfAnalysis_ovfDilationB (Ψ := Ψ) hA
  obtain ⟨hΦ_bess, hθΦ⟩ := isGBessel_and_ovfAnalysis_ovfDilationPhi (A := A) hΨ
  have hFac := h.isFactorableWeakOVF
  have hFrame : ovfFrameOp (ovfDilationB A Ψ) (ovfDilationPhi A Ψ) =
      ContinuousLinearMap.id 𝕜 (ovfDilationSpace A) :=
    ((ovfFrameOp_def (ovfDilationB A Ψ) (ovfDilationPhi A Ψ)).trans
      (congrArg₂ ContinuousLinearMap.comp (congrArg ContinuousLinearMap.adjoint hθΦ) hθB)).trans
      (adjoint_comp_ovfDilationAnalysisOp_eq_id h hrange)
  have hParseval : IsParsevalFactorableWeakOVF (ovfDilationB A Ψ) (ovfDilationPhi A Ψ) :=
    isParsevalFactorableWeakOVF_iff.mpr ⟨hB_bess, hΦ_bess, hFrame⟩
  have hIdem_eq : ovfIdempotent (ovfDilationB A Ψ) (ovfDilationPhi A Ψ) =
      (ovfDilationAnalysisOp A Ψ A).comp (ovfDilationAnalysisOp A Ψ Ψ).adjoint :=
    hParseval.ovfIdempotent_eq.trans
      (congrArg₂ ContinuousLinearMap.comp hθB (congrArg ContinuousLinearMap.adjoint hθΦ))
  have hRiesz : ovfIdempotent (ovfDilationB A Ψ) (ovfDilationPhi A Ψ) =
      ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) := by
    refine hIdem_eq.trans (ContinuousLinearMap.ext fun z ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, adjoint_ovfDilationAnalysisOp_psi hFac hproj,
      ovfDilationAnalysisOp_apply, ContinuousLinearMap.id_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      ← ContinuousLinearMap.comp_apply (ovfAnalysis A), ← h.ovfIdempotent_eq,
      ovfIdempotentCompl_orthogonal_eq h hrange ⟨_, ovfIdempotentCompl_mem_orthogonal hFac hproj z⟩,
      Subtype.coe_mk, ovfIdempotentCompl_apply, add_sub_cancel]
  exact isOrthonormalFactorableWeakOVF_iff.mpr
    ⟨hParseval, isRieszFactorableWeakOVF_iff.mpr ⟨hParseval.isFactorableWeakOVF, hRiesz⟩⟩

/-- Convenience form of `IsParsevalFactorableWeakOVF.isOrthonormal_ovfDilation` requiring only
`range θ_A = range θ_Ψ`, deducing `IsStarProjection (ovfIdempotent A Ψ)` automatically. -/
theorem IsParsevalFactorableWeakOVF.isOrthonormal_ovfDilation_of_range_eq
    {A Ψ : ι → H →L[𝕜] H₀} (h : IsParsevalFactorableWeakOVF A Ψ)
    (hrange : LinearMap.range (ovfAnalysis A).toLinearMap =
      LinearMap.range (ovfAnalysis Ψ).toLinearMap) :
    IsOrthonormalFactorableWeakOVF (ovfDilationB A Ψ) (ovfDilationPhi A Ψ) :=
  h.isOrthonormal_ovfDilation hrange
    (h.isFactorableWeakOVF.range_ovfAnalysis_eq_iff_isStarProjection_ovfIdempotent.mp hrange)
/-- Operator Naimark–Han–Larson dilation theorem: every Parseval factorable weak OVF `(A, Ψ)` with
`range θ_A = range θ_Ψ` and orthogonal projection `ovfIdempotent A Ψ` dilates to an orthonormal
factorable weak OVF `(B, Φ)` on a Hilbert space `H₁` containing `H` via a linear isometry `J` with
`Bᵢ ∘ J = Aᵢ` and `Φᵢ ∘ J = Ψᵢ` for all `i : ι`. -/
theorem IsParsevalFactorableWeakOVF.exists_orthonormal_dilation {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsParsevalFactorableWeakOVF A Ψ)
    (hrange : LinearMap.range (ovfAnalysis A).toLinearMap =
      LinearMap.range (ovfAnalysis Ψ).toLinearMap)
    (hproj : IsStarProjection (ovfIdempotent A Ψ)) :
    ∃ (H₁ : Type (max u₁ u₂ u₃ u₄)) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace 𝕜 H₁)
      (_ : CompleteSpace H₁) (J : H →ₗᵢ[𝕜] H₁) (B Φ : ι → H₁ →L[𝕜] H₀),
      IsOrthonormalFactorableWeakOVF B Φ ∧ ∀ i : ι, (B i).comp J.toContinuousLinearMap = A i ∧
        (Φ i).comp J.toContinuousLinearMap = Ψ i :=
  ⟨ovfDilationSpace A, inferInstance, inferInstance, inferInstance, ovfDilationInl A,
    ovfDilationB A Ψ, ovfDilationPhi A Ψ, h.isOrthonormal_ovfDilation hrange hproj,
    fun i ↦ ⟨ovfDilationB_comp_ovfDilationInl A Ψ i, ovfDilationPhi_comp_ovfDilationInl A Ψ i⟩⟩
/-- Convenience existential dilation theorem assuming only `range θ_A = range θ_Ψ`. -/
theorem IsParsevalFactorableWeakOVF.exists_orthonormal_dilation_of_range_eq
    {A Ψ : ι → H →L[𝕜] H₀} (h : IsParsevalFactorableWeakOVF A Ψ)
    (hrange : LinearMap.range (ovfAnalysis A).toLinearMap =
      LinearMap.range (ovfAnalysis Ψ).toLinearMap) :
    ∃ (H₁ : Type (max u₁ u₂ u₃ u₄)) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace 𝕜 H₁)
      (_ : CompleteSpace H₁) (J : H →ₗᵢ[𝕜] H₁) (B Φ : ι → H₁ →L[𝕜] H₀),
      IsOrthonormalFactorableWeakOVF B Φ ∧ ∀ i : ι, (B i).comp J.toContinuousLinearMap = A i ∧
        (Φ i).comp J.toContinuousLinearMap = Ψ i :=
  h.exists_orthonormal_dilation hrange
    (h.isFactorableWeakOVF.range_ovfAnalysis_eq_iff_isStarProjection_ovfIdempotent.mp hrange)
end OperatorDilation

/-! ### 4. Tensor-Coordinate Characterizations via `ovfEmbed` -/

section TensorCoordinateCharacterizations

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- Holub-type characterization of factorable weak OVFs via `Aᵢ = Lᵢ^* U`, `Ψᵢ = Lᵢ^* V`. -/
theorem isFactorableWeakOVF_iff_exists_adjoint_ovfEmbed_comp {A Ψ : ι → H →L[𝕜] H₀} :
    IsFactorableWeakOVF A Ψ ↔
      ∃ U V : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀, IsUnit (V.adjoint.comp U) ∧
        ∀ i : ι, A i = (ovfEmbed 𝕜 i).adjoint.comp U ∧ Ψ i = (ovfEmbed 𝕜 i).adjoint.comp V := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hA, hΨ, hu⟩ := isFactorableWeakOVF_iff.mp h; rw [ovfFrameOp_def] at hu
    exact ⟨ovfAnalysis A, ovfAnalysis Ψ, hu, fun i ↦
      ⟨(adjoint_ovfEmbed_comp_ovfAnalysis hA i).symm,
        (adjoint_ovfEmbed_comp_ovfAnalysis hΨ i).symm⟩⟩
  · rintro ⟨U, V, hUnit, hUV⟩
    obtain ⟨hA, hθA⟩ := isGBessel_of_eq_adjoint_ovfEmbed_comp (fun i ↦ (hUV i).1)
    obtain ⟨hΨ, hθΨ⟩ := isGBessel_of_eq_adjoint_ovfEmbed_comp (fun i ↦ (hUV i).2)
    exact isFactorableWeakOVF_iff.mpr ⟨hA, hΨ, by rwa [ovfFrameOp_def, hθA, hθΨ]⟩
/-- Tensor-coordinate characterization of Riesz factorable weak OVFs via `U (V^* U)⁻¹ V^* = id`. -/
theorem isRieszFactorableWeakOVF_iff_exists_adjoint_ovfEmbed_comp {A Ψ : ι → H →L[𝕜] H₀} :
    IsRieszFactorableWeakOVF A Ψ ↔
      ∃ U V : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀, IsUnit (V.adjoint.comp U) ∧
        U.comp ((Ring.inverse (V.adjoint.comp U)).comp V.adjoint) =
          ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) ∧
        ∀ i : ι, A i = (ovfEmbed 𝕜 i).adjoint.comp U ∧ Ψ i = (ovfEmbed 𝕜 i).adjoint.comp V := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hFac, hIdem⟩ := isRieszFactorableWeakOVF_iff.mp h
    obtain ⟨hA, hΨ, hu⟩ := isFactorableWeakOVF_iff.mp hFac
    rw [ovfFrameOp_def] at hu; rw [ovfIdempotent_def, ovfFrameOp_def] at hIdem
    exact ⟨ovfAnalysis A, ovfAnalysis Ψ, hu, hIdem, fun i ↦
      ⟨(adjoint_ovfEmbed_comp_ovfAnalysis hA i).symm,
        (adjoint_ovfEmbed_comp_ovfAnalysis hΨ i).symm⟩⟩
  · rintro ⟨U, V, hUnit, hIdem, hUV⟩
    obtain ⟨hA, hθA⟩ := isGBessel_of_eq_adjoint_ovfEmbed_comp (fun i ↦ (hUV i).1)
    obtain ⟨hΨ, hθΨ⟩ := isGBessel_of_eq_adjoint_ovfEmbed_comp (fun i ↦ (hUV i).2)
    exact isRieszFactorableWeakOVF_iff.mpr
      ⟨isFactorableWeakOVF_iff.mpr ⟨hA, hΨ, by rwa [ovfFrameOp_def, hθA, hθΨ]⟩,
        by rwa [ovfIdempotent_def, ovfFrameOp_def, hθA, hθΨ]⟩
/-- Tensor-coordinate characterization of orthonormal factorable weak OVFs (`V^* U = id`,
`U V^* = id`). -/
theorem isOrthonormalFactorableWeakOVF_iff_exists_adjoint_ovfEmbed_comp {A Ψ : ι → H →L[𝕜] H₀} :
    IsOrthonormalFactorableWeakOVF A Ψ ↔
      ∃ U V : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀, IsUnit (V.adjoint.comp U) ∧
        V.adjoint.comp U = ContinuousLinearMap.id 𝕜 H ∧
        U.comp V.adjoint =
          ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) ∧
        ∀ i : ι, A i = (ovfEmbed 𝕜 i).adjoint.comp U ∧ Ψ i = (ovfEmbed 𝕜 i).adjoint.comp V := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hp, hr⟩ := isOrthonormalFactorableWeakOVF_iff.mp h
    obtain ⟨hA, hΨ, hS⟩ := isParsevalFactorableWeakOVF_iff.mp hp
    obtain ⟨hFac, hIdem⟩ := isRieszFactorableWeakOVF_iff.mp hr
    obtain ⟨_, _, hu⟩ := isFactorableWeakOVF_iff.mp hFac
    rw [ovfFrameOp_def] at hu hS; rw [hp.ovfIdempotent_eq] at hIdem
    exact ⟨ovfAnalysis A, ovfAnalysis Ψ, hu, hS, hIdem, fun i ↦
      ⟨(adjoint_ovfEmbed_comp_ovfAnalysis hA i).symm,
        (adjoint_ovfEmbed_comp_ovfAnalysis hΨ i).symm⟩⟩
  · rintro ⟨U, V, _, hVU, hUV_id, hUV⟩
    obtain ⟨hA, hθA⟩ := isGBessel_of_eq_adjoint_ovfEmbed_comp (fun i ↦ (hUV i).1)
    obtain ⟨hΨ, hθΨ⟩ := isGBessel_of_eq_adjoint_ovfEmbed_comp (fun i ↦ (hUV i).2)
    have hp : IsParsevalFactorableWeakOVF A Ψ :=
      isParsevalFactorableWeakOVF_iff.mpr ⟨hA, hΨ, by rwa [ovfFrameOp_def, hθA, hθΨ]⟩
    exact isOrthonormalFactorableWeakOVF_iff.mpr ⟨hp, isRieszFactorableWeakOVF_iff.mpr
      ⟨hp.isFactorableWeakOVF, by rwa [hp.ovfIdempotent_eq, hθA, hθΨ]⟩⟩
/-- Simplified tensor-coordinate characterization of orthonormal factorable weak OVFs. -/
theorem isOrthonormalFactorableWeakOVF_iff_exists_adjoint_ovfEmbed_comp' {A Ψ : ι → H →L[𝕜] H₀} :
    IsOrthonormalFactorableWeakOVF A Ψ ↔
      ∃ U V : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀,
        V.adjoint.comp U = ContinuousLinearMap.id 𝕜 H ∧
        U.comp V.adjoint =
          ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) ∧
        ∀ i : ι, A i = (ovfEmbed 𝕜 i).adjoint.comp U ∧ Ψ i = (ovfEmbed 𝕜 i).adjoint.comp V := by
  rw [isOrthonormalFactorableWeakOVF_iff_exists_adjoint_ovfEmbed_comp]; constructor
  · rintro ⟨U, V, _, hVU, hUV_id, hUV⟩; exact ⟨U, V, hVU, hUV_id, hUV⟩
  · rintro ⟨U, V, hVU, hUV_id, hUV⟩
    have hu : IsUnit (V.adjoint.comp U) := by
      rw [hVU, ← ContinuousLinearMap.one_def]; exact isUnit_one
    exact ⟨U, V, hu, hVU, hUV_id, hUV⟩

end TensorCoordinateCharacterizations

/-! ### 5. Operator Orthonormal Bases (`IsGOrthonormalBasis`) and Endomorphism Characterizations -/

section OperatorOrthonormalBasis

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- Equivalence between `⟪Fᵢ^* y, Fⱼ^* z⟫ = δ_{i,j} ⟪y, z⟫` and `Fᵢ Fⱼ^* = δ_{i,j} I_{H₀}`. -/
theorem forall_inner_adjoint_eq_iff_comp_adjoint_eq {F : ι → H →L[𝕜] H₀} :
    ((∀ i : ι, ∀ y z : H₀, ⟪(F i).adjoint y, (F i).adjoint z⟫_𝕜 = ⟪y, z⟫_𝕜) ∧
      ∀ i j : ι, i ≠ j → ∀ y z : H₀, ⟪(F i).adjoint y, (F j).adjoint z⟫_𝕜 = 0) ↔
      (∀ i : ι, (F i).comp (F i).adjoint = ContinuousLinearMap.id 𝕜 H₀) ∧
        ∀ i j : ι, i ≠ j → (F i).comp (F j).adjoint = 0 := by
  rw [← isGBiorthonormal_iff, isGBiorthonormal_iff_comp_adjoint_eq]
/-- Kronecker-delta form of `forall_inner_adjoint_eq_iff_comp_adjoint_eq`. -/
theorem forall_inner_adjoint_eq_iff_comp_adjoint_eq_ite [DecidableEq ι] {F : ι → H →L[𝕜] H₀} :
    (∀ i j : ι, ∀ y z : H₀,
      ⟪(F i).adjoint y, (F j).adjoint z⟫_𝕜 = if i = j then ⟪y, z⟫_𝕜 else 0) ↔
      ∀ i j : ι, (F i).comp (F j).adjoint = if i = j then ContinuousLinearMap.id 𝕜 H₀ else 0 := by
  rw [← isGBiorthonormal_iff_const_ite, isGBiorthonormal_iff_comp_adjoint_eq_ite]
/-- Diagonal operator orthogonality `(F i).comp (F i).adjoint = id` for `IsGOrthonormalBasis F`. -/
theorem isGOrthonormalBasis_comp_adjoint_self {F : ι → H →L[𝕜] H₀} (hF : IsGOrthonormalBasis F)
    (i : ι) : (F i).comp (F i).adjoint = ContinuousLinearMap.id 𝕜 H₀ :=
  ((forall_inner_adjoint_eq_iff_comp_adjoint_eq.mp
    ⟨(isGOrthonormalBasis_iff.mp hF).1, (isGOrthonormalBasis_iff.mp hF).2.1⟩).1) i
/-- Off-diagonal operator orthogonality `(F i).comp (F j).adjoint = 0` (`i ≠ j`). -/
theorem isGOrthonormalBasis_comp_adjoint_of_ne {F : ι → H →L[𝕜] H₀} (hF : IsGOrthonormalBasis F)
    {i j : ι} (hij : i ≠ j) : (F i).comp (F j).adjoint = 0 :=
  ((forall_inner_adjoint_eq_iff_comp_adjoint_eq.mp
    ⟨(isGOrthonormalBasis_iff.mp hF).1, (isGOrthonormalBasis_iff.mp hF).2.1⟩).2) i j hij

/-- On a nontrivial `H₀`, `‖F i‖ ^ 2 = 1` and `‖(F i).comp (F i).adjoint‖ = 1`. -/
theorem isGOrthonormalBasis_norm_sq_eq_one [Nontrivial H₀] {F : ι → H →L[𝕜] H₀}
    (hF : IsGOrthonormalBasis F) (i : ι) : ‖F i‖ ^ 2 = 1 ∧ ‖(F i).comp (F i).adjoint‖ = 1 := by
  have hcomp : ‖(F i).comp (F i).adjoint‖ = 1 := by
    rw [isGOrthonormalBasis_comp_adjoint_self hF i, ContinuousLinearMap.norm_id]
  have hsq : ‖F i‖ ^ 2 = ‖(F i).comp (F i).adjoint‖ := by
    calc ‖F i‖ ^ 2 = ‖(F i).adjoint‖ * ‖(F i).adjoint‖ := by rw [LinearIsometryEquiv.norm_map, sq]
      _ = ‖((F i).adjoint).adjoint.comp (F i).adjoint‖ :=
          (ContinuousLinearMap.norm_adjoint_comp_self (F i).adjoint).symm
      _ = ‖(F i).comp (F i).adjoint‖ := by rw [ContinuousLinearMap.adjoint_adjoint]
  exact ⟨hsq.trans hcomp, hcomp⟩

/-- Sequential SOT Parseval identity `∑_{n=0}^∞ Fₙ^* Fₙ = I_H` for `IsGOrthonormalBasis F`. -/
theorem isGOrthonormalBasis_hasSeqSOTSum_id {F : ℕ → H →L[𝕜] H₀} (hF : IsGOrthonormalBasis F) :
    HasSeqSOTSum (fun n ↦ (F n).adjoint.comp (F n)) (ContinuousLinearMap.id 𝕜 H) := by
  rw [hasSeqSOTSum_iff]; intro x
  have hs := (hasSum_gFrameCLM hF.isGFrame.isGBessel x).tendsto_sum_nat
  rwa [hF.gFrameCLM_eq_id, one_apply_eq_self] at hs
/-- Every operator orthonormal basis `F` forms an orthonormal factorable weak OVF `(F, F)`. -/
theorem isOrthonormalFactorableWeakOVF_of_onb {F : ι → H →L[𝕜] H₀}
    (hF : IsGOrthonormalBasis F) : IsOrthonormalFactorableWeakOVF F F := by
  have hFrame : ovfFrameOp F F = ContinuousLinearMap.id 𝕜 H := by
    rw [ovfFrameOp_eq_gMixedFrameCLM, gMixedFrameCLM_self, hF.gFrameCLM_eq_id,
      ContinuousLinearMap.one_def]
  have hp : IsParsevalFactorableWeakOVF F F :=
    isParsevalFactorableWeakOVF_iff.mpr ⟨hF.isGFrame.isGBessel, hF.isGFrame.isGBessel, hFrame⟩
  exact (hp.isFactorableWeakOVF.isOrthonormal_iff).mpr
    ⟨hp, isGOrthonormalBasis_comp_adjoint_self hF,
      fun _ _ hij ↦ isGOrthonormalBasis_comp_adjoint_of_ne hF hij⟩
/-- Coordinate adjoints `i ↦ (ovfEmbed 𝕜 i).adjoint` form a canonical operator orthonormal basis. -/
theorem isGOrthonormalBasis_adjoint_ovfEmbed :
    IsGOrthonormalBasis (fun i : ι ↦ (ovfEmbed 𝕜 (H₀ := H₀) i).adjoint) := by
  rw [isGOrthonormalBasis_iff]
  refine ⟨fun i x y ↦ ?_, fun i j hij x y ↦ ?_, fun z ↦ hasSum_norm_adjoint_ovfEmbed_sq 𝕜 z⟩
  · rw [ContinuousLinearMap.adjoint_adjoint, ← ovfEmbedIsometry_apply, ← ovfEmbedIsometry_apply,
      (ovfEmbedIsometry 𝕜 i).inner_map_map]
  · rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint,
      ← ovfEmbedIsometry_apply, ← ovfEmbedIsometry_apply]
    exact orthogonalFamily_ovfEmbedIsometry 𝕜 hij x y

private lemma isGBessel_and_ovfAnalysis_of_eq_comp {F A : ι → H →L[𝕜] H₀} {U : H →L[𝕜] H}
    (hF : IsGOrthonormalBasis F) (hU : ∀ i : ι, A i = (F i).comp U) :
    IsGBessel A ∧ ovfAnalysis A = (ovfAnalysis F).comp U := by
  have hU' : ∀ i : ι, A i = (F i).comp U.adjoint.adjoint := by
    simpa [ContinuousLinearMap.adjoint_adjoint] using hU
  have hg : gAnalysisCLM A = (gAnalysisCLM F).comp U := by
    simpa [ContinuousLinearMap.adjoint_adjoint] using
      gAnalysisCLM_eq_comp_adjoint_of_eq_comp_adjoint hF hU'
  exact ⟨isGBessel_of_forall_eq_comp_adjoint hF hU',
    by rw [ovfAnalysis_def, hg, ← ContinuousLinearMap.comp_assoc, ← ovfAnalysis_def]⟩
private lemma ovfFrameOp_and_ovfIdempotent_of_eq_comp {F A Ψ : ι → H →L[𝕜] H₀}
    {U V : H →L[𝕜] H} (hF : IsGOrthonormalBasis F)
    (hU : ∀ i : ι, A i = (F i).comp U) (hV : ∀ i : ι, Ψ i = (F i).comp V) :
    IsGBessel A ∧ IsGBessel Ψ ∧ ovfFrameOp A Ψ = V.adjoint.comp U ∧
      ovfIdempotent A Ψ = (ovfAnalysis F).comp
        ((U.comp ((Ring.inverse (V.adjoint.comp U)).comp V.adjoint)).comp
          (ovfAnalysis F).adjoint) := by
  obtain ⟨hA, hθA⟩ := isGBessel_and_ovfAnalysis_of_eq_comp hF hU
  obtain ⟨hΨ, hθΨ⟩ := isGBessel_and_ovfAnalysis_of_eq_comp hF hV
  obtain ⟨hpF, _⟩ := isOrthonormalFactorableWeakOVF_iff.mp
    (isOrthonormalFactorableWeakOVF_of_onb hF)
  obtain ⟨_, _, hFF⟩ := isParsevalFactorableWeakOVF_iff.mp hpF
  have hFrame : ovfFrameOp A Ψ = V.adjoint.comp U := by
    ext x; have h1 := DFunLike.congr_fun hFF (U x)
    rw [ovfFrameOp_apply, ContinuousLinearMap.id_apply] at h1
    rw [ovfFrameOp_apply, hθA, hθΨ, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1,
      ContinuousLinearMap.comp_apply]
  refine ⟨hA, hΨ, hFrame, ?_⟩
  ext z; rw [ovfIdempotent_def, hθA, hθΨ, hFrame, ContinuousLinearMap.adjoint_comp]; rfl

/-- Relative to an operator orthonormal basis `F`, `(A, Ψ)` is a factorable weak OVF iff there
exist `U, V : H →L[𝕜] H` with `V^* U` invertible and `Aᵢ = Fᵢ U`, `Ψᵢ = Fᵢ V`. -/
theorem isFactorableWeakOVF_iff_exists_comp_of_onb {F A Ψ : ι → H →L[𝕜] H₀}
    (hF : IsGOrthonormalBasis F) :
    IsFactorableWeakOVF A Ψ ↔ ∃ U V : H →L[𝕜] H,
      IsUnit (V.adjoint.comp U) ∧ ∀ i : ι, A i = (F i).comp U ∧ Ψ i = (F i).comp V := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hA, hΨ, hu⟩ := isFactorableWeakOVF_iff.mp h
    obtain ⟨WA, hWA⟩ := (isGBessel_iff_exists_eq_comp_adjoint (Λ := A) hF).mp hA
    obtain ⟨WΨ, hWΨ⟩ := (isGBessel_iff_exists_eq_comp_adjoint (Λ := Ψ) hF).mp hΨ
    obtain ⟨_, _, hFrame, _⟩ := ovfFrameOp_and_ovfIdempotent_of_eq_comp hF hWA hWΨ
    exact ⟨WA.adjoint, WΨ.adjoint, hFrame ▸ hu, fun i ↦ ⟨hWA i, hWΨ i⟩⟩
  · rintro ⟨U, V, hUnit, hUV⟩
    obtain ⟨hA, hΨ, hFrame, _⟩ := ovfFrameOp_and_ovfIdempotent_of_eq_comp hF
      (fun i ↦ (hUV i).1) (fun i ↦ (hUV i).2)
    exact isFactorableWeakOVF_iff.mpr ⟨hA, hΨ, hFrame.symm ▸ hUnit⟩
/-- Relative to `F`, `(A, Ψ)` is Riesz iff `U (V^* U)⁻¹ V^* = id` with `Aᵢ = Fᵢ U`, `Ψᵢ = Fᵢ V`. -/
theorem isRieszFactorableWeakOVF_iff_exists_comp_of_onb {F A Ψ : ι → H →L[𝕜] H₀}
    (hF : IsGOrthonormalBasis F) :
    IsRieszFactorableWeakOVF A Ψ ↔ ∃ U V : H →L[𝕜] H, IsUnit (V.adjoint.comp U) ∧
      U.comp ((Ring.inverse (V.adjoint.comp U)).comp V.adjoint) = ContinuousLinearMap.id 𝕜 H ∧
      ∀ i : ι, A i = (F i).comp U ∧ Ψ i = (F i).comp V := by
  obtain ⟨hpF, hrF⟩ := isOrthonormalFactorableWeakOVF_iff.mp
    (isOrthonormalFactorableWeakOVF_of_onb hF)
  obtain ⟨_, _, hθF_left⟩ := isParsevalFactorableWeakOVF_iff.mp hpF
  obtain ⟨_, hθF_right⟩ := isRieszFactorableWeakOVF_iff.mp hrF
  rw [hpF.ovfIdempotent_eq] at hθF_right; refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hFac, hIdem⟩ := isRieszFactorableWeakOVF_iff.mp h
    obtain ⟨U, V, hUnit, hUV⟩ := (isFactorableWeakOVF_iff_exists_comp_of_onb hF).mp hFac
    obtain ⟨_, _, _, hIdemEq⟩ := ovfFrameOp_and_ovfIdempotent_of_eq_comp hF
      (fun i ↦ (hUV i).1) (fun i ↦ (hUV i).2)
    refine ⟨U, V, hUnit, ?_, hUV⟩
    ext x; have h1 := DFunLike.congr_fun hIdem (ovfAnalysis F x); rw [hIdemEq] at h1
    have h2 := congrArg (ovfAnalysis F).adjoint h1
    have hx : ∀ y : H, (ovfAnalysis F).adjoint (ovfAnalysis F y) = y := fun y ↦ by
      simpa [ovfFrameOp_apply] using DFunLike.congr_fun hθF_left y
    simpa [ContinuousLinearMap.comp_apply, hx] using h2
  · rintro ⟨U, V, hUnit, hIdemH, hUV⟩
    obtain ⟨hA, hΨ, hFrame, hIdemEq⟩ := ovfFrameOp_and_ovfIdempotent_of_eq_comp hF
      (fun i ↦ (hUV i).1) (fun i ↦ (hUV i).2)
    refine isRieszFactorableWeakOVF_iff.mpr
      ⟨isFactorableWeakOVF_iff.mpr ⟨hA, hΨ, hFrame.symm ▸ hUnit⟩, ?_⟩
    rw [hIdemEq, hIdemH, ContinuousLinearMap.id_comp, hθF_right]
/-- Relative to `F`, `(A, Ψ)` is orthonormal iff `IsUnit (V^* U)`, `V^* U = id = U V^*`, and
`Aᵢ = Fᵢ U`, `Ψᵢ = Fᵢ V`. -/
theorem isOrthonormalFactorableWeakOVF_iff_exists_comp_of_onb
    {F A Ψ : ι → H →L[𝕜] H₀} (hF : IsGOrthonormalBasis F) :
    IsOrthonormalFactorableWeakOVF A Ψ ↔ ∃ U V : H →L[𝕜] H, IsUnit (V.adjoint.comp U) ∧
      V.adjoint.comp U = ContinuousLinearMap.id 𝕜 H ∧
      U.comp V.adjoint = ContinuousLinearMap.id 𝕜 H ∧
      ∀ i : ι, A i = (F i).comp U ∧ Ψ i = (F i).comp V := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hp, hr⟩ := isOrthonormalFactorableWeakOVF_iff.mp h
    obtain ⟨_, _, hS⟩ := isParsevalFactorableWeakOVF_iff.mp hp
    obtain ⟨U, V, hUnit, hIdemH, hUV⟩ :=
      (isRieszFactorableWeakOVF_iff_exists_comp_of_onb hF).mp hr
    obtain ⟨_, _, hFrame, _⟩ := ovfFrameOp_and_ovfIdempotent_of_eq_comp hF
      (fun i ↦ (hUV i).1) (fun i ↦ (hUV i).2)
    have hVU : V.adjoint.comp U = ContinuousLinearMap.id 𝕜 H := hFrame.symm.trans hS
    have hUV_id : U.comp V.adjoint = ContinuousLinearMap.id 𝕜 H := by
      rwa [hVU, ← ContinuousLinearMap.one_def, Ring.inverse_one, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp] at hIdemH
    exact ⟨U, V, hUnit, hVU, hUV_id, hUV⟩
  · rintro ⟨U, V, hUnit, hVU, hUV_id, hUV⟩
    have hIdemH : U.comp ((Ring.inverse (V.adjoint.comp U)).comp V.adjoint) =
        ContinuousLinearMap.id 𝕜 H := by
      rw [hVU, ← ContinuousLinearMap.one_def, Ring.inverse_one, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp, hUV_id]
    have hRiesz : IsRieszFactorableWeakOVF A Ψ :=
      (isRieszFactorableWeakOVF_iff_exists_comp_of_onb hF).mpr ⟨U, V, hUnit, hIdemH, hUV⟩
    obtain ⟨hA, hΨ, hFrame, _⟩ := ovfFrameOp_and_ovfIdempotent_of_eq_comp hF
      (fun i ↦ (hUV i).1) (fun i ↦ (hUV i).2)
    exact isOrthonormalFactorableWeakOVF_iff.mpr
      ⟨isParsevalFactorableWeakOVF_iff.mpr ⟨hA, hΨ, hFrame.trans hVU⟩, hRiesz⟩
/-- Simplified operator-ONB characterization of orthonormal factorable weak OVFs. -/
theorem isOrthonormalFactorableWeakOVF_iff_exists_comp_of_onb'
    {F A Ψ : ι → H →L[𝕜] H₀} (hF : IsGOrthonormalBasis F) :
    IsOrthonormalFactorableWeakOVF A Ψ ↔ ∃ U V : H →L[𝕜] H,
      V.adjoint.comp U = ContinuousLinearMap.id 𝕜 H ∧
      U.comp V.adjoint = ContinuousLinearMap.id 𝕜 H ∧
      ∀ i : ι, A i = (F i).comp U ∧ Ψ i = (F i).comp V := by
  rw [isOrthonormalFactorableWeakOVF_iff_exists_comp_of_onb hF]; constructor
  · rintro ⟨U, V, _, hVU, hUV_id, hUV⟩; exact ⟨U, V, hVU, hUV_id, hUV⟩
  · rintro ⟨U, V, hVU, hUV_id, hUV⟩
    have hu : IsUnit (V.adjoint.comp U) := by
      rw [hVU, ← ContinuousLinearMap.one_def]; exact isUnit_one
    exact ⟨U, V, hu, hVU, hUV_id, hUV⟩

end OperatorOrthonormalBasis

/-! ### 6. Concrete Intended-Domain Non-Vacuity Witness on `EuclideanSpace ℂ (Fin 2)` -/

section NonVacuityWitness

/-- First shear vector sequence in `EuclideanSpace ℂ (Fin 2)`: `(1, 0)`, `(1, 1)`, `0, 0, ...`. -/
def dilationWitnessVecA : ℕ → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0] | 1 => WithLp.toLp 2 ![1, 1] | _ + 2 => 0

/-- Second dual-shear vector sequence in `EuclideanSpace ℂ (Fin 2)`: `(1, -1)`, `(0, 1)`, `0`. -/
def dilationWitnessVecPsi : ℕ → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, -1] | 1 => WithLp.toLp 2 ![0, 1] | _ + 2 => 0

/-- First operator sequence `A : ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ` of the dilation witness. -/
noncomputable def dilationWitnessA : ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  scalarGFamily ℂ dilationWitnessVecA

/-- Second operator sequence `Ψ : ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ` of the dilation witness. -/
noncomputable def dilationWitnessPsi : ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  scalarGFamily ℂ dilationWitnessVecPsi

private lemma isGBessel_scalarGFamily_of_zero_after_two {v : ℕ → EuclideanSpace ℂ (Fin 2)}
    (hv : ∀ n : ℕ, v (n + 2) = 0) : IsGBessel (scalarGFamily ℂ v) := by
  rw [isGBessel_iff]
  refine ⟨‖v 0‖ ^ 2 + ‖v 1‖ ^ 2, isGBesselWithBound_iff.mpr ⟨by positivity, fun x ↦ ?_⟩⟩
  have hzero : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) → ‖scalarGFamily ℂ v n x‖ ^ 2 = 0 := by
    intro n hn; rcases n with _ | _ | n; · simp at hn
    · simp at hn
    · simp [hv n]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero, Finset.sum_pair zero_ne_one, add_mul]
  have hbound : ∀ k : ℕ, ‖scalarGFamily ℂ v k x‖ ^ 2 ≤ ‖v k‖ ^ 2 * ‖x‖ ^ 2 := fun k ↦ by
    rw [scalarGFamily_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (v k) x) 2).trans_eq
      (mul_pow ‖v k‖ ‖x‖ 2)
  exact add_le_add (hbound 0) (hbound 1)

/-- Joint non-vacuity and dilation witness on `H = EuclideanSpace ℂ (Fin 2)`, `H₀ = ℂ`, `ι = ℕ`:
`(dilationWitnessA, dilationWitnessPsi)` satisfies `A ≠ Ψ`, `IsParsevalFactorableWeakOVF`,
`¬ IsRieszFactorableWeakOVF`, `range θ_A = range θ_Ψ` with nontrivial orthogonal complement,
`IsStarProjection (ovfIdempotent A Ψ)`, and dilates via `(ovfDilationB, ovfDilationPhi)` to an
orthonormal factorable weak OVF. -/
theorem dilationWitness_nonvacuity :
    dilationWitnessA ≠ dilationWitnessPsi ∧
      IsParsevalFactorableWeakOVF dilationWitnessA dilationWitnessPsi ∧
      ¬ IsRieszFactorableWeakOVF dilationWitnessA dilationWitnessPsi ∧
      LinearMap.range (ovfAnalysis dilationWitnessA).toLinearMap =
        LinearMap.range (ovfAnalysis dilationWitnessPsi).toLinearMap ∧
      Nontrivial ↥(LinearMap.range (ovfAnalysis dilationWitnessA).toLinearMap)ᗮ ∧
      IsStarProjection (ovfIdempotent dilationWitnessA dilationWitnessPsi) ∧
      IsOrthonormalFactorableWeakOVF
        (ovfDilationB dilationWitnessA dilationWitnessPsi)
        (ovfDilationPhi dilationWitnessA dilationWitnessPsi) := by
  have hA : IsGBessel dilationWitnessA := isGBessel_scalarGFamily_of_zero_after_two fun _ ↦ rfl
  have hΨ : IsGBessel dilationWitnessPsi := isGBessel_scalarGFamily_of_zero_after_two fun _ ↦ rfl
  have hne : dilationWitnessA ≠ dilationWitnessPsi := by
    intro heq; let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h01 := DFunLike.congr_fun (congrFun heq 0) e₁
    have hA0 : dilationWitnessA 0 e₁ = 0 := by
      simp [dilationWitnessA, dilationWitnessVecA, e₁, PiLp.inner_apply, Fin.sum_univ_two]
    have hΨ0 : dilationWitnessPsi 0 e₁ = -1 := by
      simp [dilationWitnessPsi, dilationWitnessVecPsi, e₁, PiLp.inner_apply, Fin.sum_univ_two]
    rw [hA0, hΨ0] at h01; norm_num at h01
  have hParseval : IsParsevalFactorableWeakOVF dilationWitnessA dilationWitnessPsi := by
    refine isParsevalFactorableWeakOVF_iff.mpr ⟨hA, hΨ, ?_⟩; ext x i
    have hs := hasSum_gMixedFrameCLM hΨ hA x; rw [← ovfFrameOp_eq_gMixedFrameCLM] at hs
    have hzero : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) →
        (dilationWitnessPsi n).adjoint (dilationWitnessA n x) = 0 := by
      intro n hn; rcases n with _ | _ | n; · simp at hn
      · simp at hn
      · simp [dilationWitnessA, dilationWitnessVecA]
    rw [← hs.tsum_eq, tsum_eq_sum hzero, Finset.sum_pair zero_ne_one, ContinuousLinearMap.id_apply]
    have hA0 : dilationWitnessA 0 x = x 0 := by
      simp [dilationWitnessA, dilationWitnessVecA, PiLp.inner_apply, Fin.sum_univ_two]
    have hA1 : dilationWitnessA 1 x = x 0 + x 1 := by
      simp [dilationWitnessA, dilationWitnessVecA, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [dilationWitnessPsi, adjoint_scalarGFamily_apply, hA0, hA1]
    fin_cases i <;> simp [dilationWitnessVecPsi]
  have hrange : LinearMap.range (ovfAnalysis dilationWitnessA).toLinearMap =
      LinearMap.range (ovfAnalysis dilationWitnessPsi).toLinearMap := by
    refine le_antisymm ?_ ?_
    · rintro z ⟨x, rfl⟩
      refine ⟨WithLp.toLp 2 ![2 * x 0 + x 1, x 0 + x 1], ?_⟩
      change ovfAnalysis dilationWitnessPsi _ = ovfAnalysis dilationWitnessA x
      apply (ovfTensorEquivLp ℂ ℕ ℂ).injective; ext n
      rw [ovfTensorEquivLp_apply, ovfTensorEquivLp_apply,
        adjoint_ovfEmbed_ovfAnalysis_apply hΨ, adjoint_ovfEmbed_ovfAnalysis_apply hA]
      rcases n with _ | _ | n <;>
        simp [dilationWitnessPsi, dilationWitnessA, dilationWitnessVecPsi, dilationWitnessVecA,
          PiLp.inner_apply, Fin.sum_univ_two]
      ring
    · rintro z ⟨y, rfl⟩
      refine ⟨WithLp.toLp 2 ![y 0 - y 1, 2 * y 1 - y 0], ?_⟩
      change ovfAnalysis dilationWitnessA _ = ovfAnalysis dilationWitnessPsi y
      apply (ovfTensorEquivLp ℂ ℕ ℂ).injective; ext n
      rw [ovfTensorEquivLp_apply, ovfTensorEquivLp_apply,
        adjoint_ovfEmbed_ovfAnalysis_apply hA, adjoint_ovfEmbed_ovfAnalysis_apply hΨ]
      rcases n with _ | _ | n <;>
        simp [dilationWitnessPsi, dilationWitnessA, dilationWitnessVecPsi, dilationWitnessVecA,
          PiLp.inner_apply, Fin.sum_univ_two] <;> ring
  let z₂ : HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ℂ := ovfEmbed ℂ 2 (1 : ℂ)
  have hz₂_ne : z₂ ≠ 0 := fun hz0 ↦ by
    have hn : ‖z₂‖ = 1 := by simp [z₂]
    rw [hz0, norm_zero] at hn; exact zero_ne_one hn
  have hz₂_orth : z₂ ∈ (LinearMap.range (ovfAnalysis dilationWitnessA).toLinearMap)ᗮ := by
    rintro u ⟨x, rfl⟩; change ⟪ovfAnalysis dilationWitnessA x, z₂⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_ovfAnalysis_ovfEmbed hA 2 (1 : ℂ)]
    simp [dilationWitnessA, dilationWitnessVecA]
  have hNontriv : Nontrivial ↥(LinearMap.range (ovfAnalysis dilationWitnessA).toLinearMap)ᗮ :=
    ⟨⟨⟨z₂, hz₂_orth⟩, 0, fun h0 ↦ hz₂_ne (congrArg Subtype.val h0)⟩⟩
  have hnotRiesz : ¬ IsRieszFactorableWeakOVF dilationWitnessA dilationWitnessPsi := fun hR ↦ by
    obtain ⟨_, hIdem⟩ := isRieszFactorableWeakOVF_iff.mp hR
    have hz : ovfIdempotent dilationWitnessA dilationWitnessPsi z₂ = z₂ := by
      rw [hIdem, ContinuousLinearMap.id_apply]
    rw [hParseval.ovfIdempotent_eq, ContinuousLinearMap.comp_apply,
      adjoint_ovfAnalysis_ovfEmbed hΨ 2 (1 : ℂ)] at hz
    have hΨ2 : (dilationWitnessPsi 2).adjoint (1 : ℂ) = 0 := by
      simp [dilationWitnessPsi, dilationWitnessVecPsi]
    rw [hΨ2, map_zero] at hz; exact hz₂_ne hz.symm
  have hproj : IsStarProjection (ovfIdempotent dilationWitnessA dilationWitnessPsi) :=
    (hParseval.isFactorableWeakOVF.range_ovfAnalysis_eq_iff_isStarProjection_ovfIdempotent).mp
      hrange
  exact ⟨hne, hParseval, hnotRiesz, hrange, hNontriv, hproj,
    hParseval.isOrthonormal_ovfDilation hrange hproj⟩

end NonVacuityWitness

end Papers.arxiv_2011_05875
