module
/- Source paper attribution (adapted work):
   Authors: K. Mahesh Krishna, P. Sam Johnson.
   Title: "Factorable Weak Operator-Valued Frames", arXiv:2011.05875 (v1),
   https://arxiv.org/abs/2011.05875. Copyright (c) 2020 K. Mahesh Krishna, P. Sam Johnson.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Adaptation notice: this Lean 4 formalization is an AI-generated adaptation of the
   source preprint; no endorsement by the authors or licensor is implied. -/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Papers.arxiv_2011_05875.Equivalence

/-!
# Duals, Parameterizations, and Orthogonality of Factorable Weak OVFs

Operator characterizations via synthesis and analysis series, Li-type operator parameterizations
of all dual factorable weak operator-valued frames, orthogonality of sequential and factorable
weak operator-valued frames, non-orthogonality of similar factorable weak OVFs, Parseval
operator/scalar interpolation, Hilbert direct sums, and infinite-dimensional `ℓ²(ℕ, ℂ)` witnesses
under standard Lean axioms for Section 2 (and the Section 3 non-orthogonality corollary) of
`arXiv:2011.05875v1` (*Factorable Weak Operator-Valued Frames* by K. Mahesh Krishna and P. Sam
Johnson).

## Main declarations

- Synthesis series characterizations and four-way operator criteria:
  `eq_adjoint_ovfAnalysis_of_hasSum`, `exists_hasSum_adjoint_ovfEmbed_iff_isGBessel`,
  `eq_adjoint_ovfAnalysis_of_tendsto_sum_range`,
  `exists_tendsto_sum_range_adjoint_ovfEmbed_iff_isGBessel`,
  `isFactorableWeakOVF_iff_exists_synthesis_synthesis`,
  `isFactorableWeakOVF_iff_exists_synthesis_analysis`,
  `isFactorableWeakOVF_iff_exists_analysis_synthesis`,
  `isFactorableWeakOVF_iff_exists_analysis_analysis`, `isFactorableWeakOVF_operator_char_tfae`,
  `isFactorableWeakOVF_nat_iff_exists_synthesis_synthesis`,
  `isFactorableWeakOVF_nat_iff_exists_synthesis_analysis`,
  `isFactorableWeakOVF_nat_iff_exists_analysis_synthesis`,
  `isFactorableWeakOVF_nat_iff_exists_analysis_analysis`,
  `isFactorableWeakOVF_seq_operator_char_tfae`.
- Factorable duality, right/left-inverse structure, and Li parameterization:
  `IsDualFactorableWeakOVF`, `IsDualFactorableWeakOVF.symm`, `isDualFactorableWeakOVF_comm`,
  `IsDualFactorableWeakOVF.isDualWeakOVF`, `isDualFactorableWeakOVF_iff_isDualWeakOVF`,
  `IsFactorableWeakOVF.isDualFactorableWeakOVF_canonicalDual`,
  `IsFactorableWeakOVF.isDualFactorableWeakOVF_iff_exists_right_left_inv`,
  `IsFactorableWeakOVF.isDualWeakOVF_iff_exists_right_left_inv`,
  `IsFactorableWeakOVF.adjoint_ovfAnalysis_comp_eq_id_iff`,
  `IsFactorableWeakOVF.comp_ovfAnalysis_eq_id_iff`,
  `IsFactorableWeakOVF.isDualFactorableWeakOVF_iff_exists_param`,
  `IsFactorableWeakOVF.isDualWeakOVF_iff_exists_param`,
  `IsFactorableWeakOVF.isDualWeakOVF_iff_exists_canonicalDual_param`.
- Orthogonality, non-orthogonality under similarity, Parseval interpolation, and direct sums:
  `IsOrthogonalWeakOVF`, `IsOrthogonalFactorableWeakOVF`,
  `IsOrthogonalFactorableWeakOVF.isOrthogonalWeakOVF`,
  `isOrthogonalFactorableWeakOVF_iff_isOrthogonalWeakOVF`,
  `IsSimilarFactorableWeakOVF.not_isOrthogonalFactorableWeakOVF`,
  `IsSimilarFactorableWeakOVF.not_isOrthogonalWeakOVF`, `ovfAnalysis_add`,
  `IsParsevalWeakOVF.comp_add_of_isOrthogonalWeakOVF`,
  `IsParsevalWeakOVF.smul_add_of_isOrthogonalWeakOVF`,
  `IsParsevalFactorableWeakOVF.comp_add_of_isOrthogonal`,
  `IsParsevalFactorableWeakOVF.smul_add_of_isOrthogonal`, `ovfDirectSumOp`,
  `adjoint_ovfDirectSumOp`, `adjoint_ovfDirectSumOp_apply`,
  `adjoint_ovfDirectSumOp_comp_ovfDirectSumOp`,
  `IsOrthogonalWeakOVF.hasSeqSOTSum_ovfDirectSumOp`,
  `IsOrthogonalWeakOVF.isWeakOVF_ovfDirectSumOp`,
  `IsParsevalWeakOVF.ovfDirectSumOp_of_isOrthogonalWeakOVF`, `ovfAnalysis_ovfDirectSumOp`,
  `IsOrthogonalFactorableWeakOVF.isFactorableWeakOVF_ovfDirectSumOp`,
  `IsParsevalFactorableWeakOVF.ovfDirectSumOp_of_isOrthogonal`, `dualOrthWitnessA`,
  `dualOrthWitnessB`, `dualOrthWitness_infinite_dim_nonvacuity`.

## Source correspondence

From `FACTORABLE.tex` Section 2 (lines 455–580) and Section 3 (lines 638–646):
- Theorem 2.20:
  `isFactorableWeakOVF_iff_exists_synthesis_synthesis`--
  `isFactorableWeakOVF_seq_operator_char_tfae`.
- Lemma 2.21: `IsDualFactorableWeakOVF`,
  `IsFactorableWeakOVF.isDualFactorableWeakOVF_iff_exists_right_left_inv`,
  `IsFactorableWeakOVF.isDualWeakOVF_iff_exists_right_left_inv`.
- Lemma 2.22: `IsFactorableWeakOVF.adjoint_ovfAnalysis_comp_eq_id_iff`,
  `IsFactorableWeakOVF.comp_ovfAnalysis_eq_id_iff`.
- Theorem 2.23 (Li parameterization of dual factorable weak OVFs, lines 517–543):
  `IsFactorableWeakOVF.isDualFactorableWeakOVF_iff_exists_param`,
  `IsFactorableWeakOVF.isDualWeakOVF_iff_exists_param`,
  `IsFactorableWeakOVF.isDualWeakOVF_iff_exists_canonicalDual_param`.
- Definition 2.24 (orthogonality of weak OVFs, lines 545–550) and Corollary 3.5
  (non-orthogonality under similarity, lines 638–646): `IsOrthogonalWeakOVF`,
  `IsOrthogonalFactorableWeakOVF`,
  `isOrthogonalFactorableWeakOVF_iff_isOrthogonalWeakOVF`,
  `IsSimilarFactorableWeakOVF.not_isOrthogonalFactorableWeakOVF`,
  `IsSimilarFactorableWeakOVF.not_isOrthogonalWeakOVF`.
- Proposition 2.25 (Parseval interpolation, lines 552–566) and Proposition 2.26 (orthogonal
  Hilbert direct sums, lines 568–580):
  `IsParsevalWeakOVF.comp_add_of_isOrthogonalWeakOVF`,
  `IsParsevalWeakOVF.smul_add_of_isOrthogonalWeakOVF`,
  `IsParsevalFactorableWeakOVF.comp_add_of_isOrthogonal`,
  `IsParsevalFactorableWeakOVF.smul_add_of_isOrthogonal`, `ovfDirectSumOp`,
  `IsOrthogonalWeakOVF.isWeakOVF_ovfDirectSumOp`,
  `IsParsevalWeakOVF.ovfDirectSumOp_of_isOrthogonalWeakOVF`,
  `IsOrthogonalFactorableWeakOVF.isFactorableWeakOVF_ovfDirectSumOp`,
  `IsParsevalFactorableWeakOVF.ovfDirectSumOp_of_isOrthogonal`.
-/

public section

namespace Papers.arxiv_2011_05875

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

/-! ### 1. Synthesis Series Convergence and Four-Way Operator Characterizations -/

section OperatorCharacterizations

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- If `U` is represented unconditionally in SOT by `y ↦ ∑' i, Aᵢ^* (Lᵢ^* y)`, then `A` is
g-Bessel and `U = (ovfAnalysis A).adjoint`. -/
theorem eq_adjoint_ovfAnalysis_of_hasSum {A : ι → H →L[𝕜] H₀}
    {U : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H}
    (hU : ∀ y, HasSum (fun i : ι ↦ (A i).adjoint ((ovfEmbed 𝕜 i).adjoint y)) (U y)) :
    IsGBessel A ∧ U = (ovfAnalysis A).adjoint := by
  have hcomp : ∀ k : ι, U.comp (ovfEmbed 𝕜 k) = (A k).adjoint := fun k ↦ by
    ext y₀; classical
    have hs := hU (ovfEmbed 𝕜 k y₀)
    have hterm : (fun i : ι ↦ (A i).adjoint ((ovfEmbed 𝕜 i).adjoint (ovfEmbed 𝕜 k y₀))) =
        fun i : ι ↦ if i = k then (A k).adjoint y₀ else 0 := by
      funext i; by_cases hik : i = k
      · subst hik
        have h1 := DFunLike.congr_fun (adjoint_ovfEmbed_comp_ovfEmbed_self 𝕜 i) y₀
        simp only [comp_apply, id_apply] at h1
        rw [ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim, h1]
      · have h0 := DFunLike.congr_fun (adjoint_ovfEmbed_comp_ovfEmbed_of_ne 𝕜 hik) y₀
        simp only [comp_apply, zero_apply] at h0
        rw [ite_eq_right_iff.mpr fun heq ↦ (hik heq).elim, h0, map_zero]
    rw [hterm] at hs; exact hs.unique (hasSum_ite_eq k ((A k).adjoint y₀))
  obtain ⟨hBess, hθ⟩ := isGBessel_of_eq_adjoint_ovfEmbed_comp (A := A) (U := U.adjoint) fun k ↦ by
    simpa only [adjoint_comp, adjoint_adjoint] using
      (congrArg ContinuousLinearMap.adjoint (hcomp k)).symm
  exact ⟨hBess, by rw [hθ, adjoint_adjoint]⟩

/-- Existence of a bounded synthesis operator `y ↦ ∑' i, Aᵢ^* (Lᵢ^* y)` is equivalent to
`IsGBessel A`. -/
theorem exists_hasSum_adjoint_ovfEmbed_iff_isGBessel {A : ι → H →L[𝕜] H₀} :
    (∃ U : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H,
      ∀ y, HasSum (fun i : ι ↦ (A i).adjoint ((ovfEmbed 𝕜 i).adjoint y)) (U y)) ↔ IsGBessel A :=
  ⟨fun ⟨_, hU⟩ ↦ (eq_adjoint_ovfAnalysis_of_hasSum hU).1,
   fun hA ↦ ⟨(ovfAnalysis A).adjoint, hasSum_adjoint_ovfAnalysis hA⟩⟩

/-- If `U` is represented sequentially on `ℕ` by `y ↦ lim_{m → ∞} ∑_{n < m} Aₙ^* (Lₙ^* y)`, then
`A` is g-Bessel and `U = (ovfAnalysis A).adjoint`. -/
theorem eq_adjoint_ovfAnalysis_of_tendsto_sum_range {A : ℕ → H →L[𝕜] H₀}
    {U : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ →L[𝕜] H}
    (hU : ∀ y, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m,
      (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)) atTop (𝓝 (U y))) :
    IsGBessel A ∧ U = (ovfAnalysis A).adjoint := by
  have hcomp : ∀ k : ℕ, U.comp (ovfEmbed 𝕜 k) = (A k).adjoint := fun k ↦ by
    ext y₀
    have hev : ∀ᶠ m in atTop, (A k).adjoint y₀ =
        ∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint (ovfEmbed 𝕜 k y₀)) := by
      rw [eventually_atTop]; refine ⟨k + 1, fun m hm ↦ ?_⟩
      rw [eq_comm, Finset.sum_eq_single k]
      · have h1 := DFunLike.congr_fun (adjoint_ovfEmbed_comp_ovfEmbed_self 𝕜 k) y₀
        simp only [comp_apply, id_apply] at h1; rw [h1]
      · intro n _ hnk
        have h0 := DFunLike.congr_fun (adjoint_ovfEmbed_comp_ovfEmbed_of_ne 𝕜 hnk) y₀
        simp only [comp_apply, zero_apply] at h0; rw [h0, map_zero]
      · intro hk; exact (hk (Finset.mem_range.mpr hm)).elim
    exact tendsto_nhds_unique (hU (ovfEmbed 𝕜 k y₀)) (tendsto_const_nhds.congr' hev)
  obtain ⟨hBess, hθ⟩ := isGBessel_of_eq_adjoint_ovfEmbed_comp (A := A) (U := U.adjoint) fun k ↦ by
    simpa only [adjoint_comp, adjoint_adjoint] using
      (congrArg ContinuousLinearMap.adjoint (hcomp k)).symm
  exact ⟨hBess, by rw [hθ, adjoint_adjoint]⟩

/-- Sequential `ℕ` existence of a bounded synthesis operator `y ↦ lim ∑ Aₙ^* (Lₙ^* y)` is
equivalent to `IsGBessel A`. -/
theorem exists_tendsto_sum_range_adjoint_ovfEmbed_iff_isGBessel {A : ℕ → H →L[𝕜] H₀} :
    (∃ U : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ →L[𝕜] H,
      ∀ y, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y))
        atTop (𝓝 (U y))) ↔ IsGBessel A :=
  ⟨fun ⟨_, hU⟩ ↦ (eq_adjoint_ovfAnalysis_of_tendsto_sum_range hU).1,
   fun hA ↦ ⟨(ovfAnalysis A).adjoint, tendsto_sum_range_adjoint_ovfAnalysis hA⟩⟩

/-- Synthesis–synthesis characterization of `IsFactorableWeakOVF` on `ι`. -/
theorem isFactorableWeakOVF_iff_exists_synthesis_synthesis {A Ψ : ι → H →L[𝕜] H₀} :
    IsFactorableWeakOVF A Ψ ↔ ∃ U V : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H,
      (∀ y, HasSum (fun i : ι ↦ (A i).adjoint ((ovfEmbed 𝕜 i).adjoint y)) (U y)) ∧
      (∀ z, HasSum (fun i : ι ↦ (Ψ i).adjoint ((ovfEmbed 𝕜 i).adjoint z)) (V z)) ∧
      IsUnit (V.comp U.adjoint) := by
  rw [isFactorableWeakOVF_iff]
  refine ⟨fun ⟨hA, hΨ, hu⟩ ↦ ⟨(ovfAnalysis A).adjoint, (ovfAnalysis Ψ).adjoint,
    hasSum_adjoint_ovfAnalysis hA, hasSum_adjoint_ovfAnalysis hΨ, ?_⟩, ?_⟩
  · rwa [adjoint_adjoint, ← ovfFrameOp_def]
  · rintro ⟨U, V, hU, hV, hu⟩
    obtain ⟨hA, rfl⟩ := eq_adjoint_ovfAnalysis_of_hasSum hU
    obtain ⟨hΨ, rfl⟩ := eq_adjoint_ovfAnalysis_of_hasSum hV
    rw [adjoint_adjoint, ← ovfFrameOp_def] at hu; exact ⟨hA, hΨ, hu⟩

/-- Synthesis–analysis characterization of `IsFactorableWeakOVF` on `ι`. -/
theorem isFactorableWeakOVF_iff_exists_synthesis_analysis {A Ψ : ι → H →L[𝕜] H₀} :
    IsFactorableWeakOVF A Ψ ↔ ∃ (U : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H)
      (S : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀),
      (∀ y, HasSum (fun i : ι ↦ (A i).adjoint ((ovfEmbed 𝕜 i).adjoint y)) (U y)) ∧
      (∀ g, HasSum (fun i : ι ↦ ovfEmbed 𝕜 i (Ψ i g)) (S g)) ∧
      IsUnit (S.adjoint.comp U.adjoint) := by
  rw [isFactorableWeakOVF_iff]
  refine ⟨fun ⟨hA, hΨ, hu⟩ ↦ ⟨(ovfAnalysis A).adjoint, ovfAnalysis Ψ,
    hasSum_adjoint_ovfAnalysis hA, hasSum_ovfAnalysis hΨ, ?_⟩, ?_⟩
  · rwa [adjoint_adjoint, ← ovfFrameOp_def]
  · rintro ⟨U, S, hU, hS, hu⟩
    obtain ⟨hA, rfl⟩ := eq_adjoint_ovfAnalysis_of_hasSum hU
    have hΨ : IsGBessel Ψ := exists_hasSum_ovfEmbed_iff_isGBessel.mp ⟨S, hS⟩
    rw [eq_ovfAnalysis_of_hasSum hS, adjoint_adjoint, ← ovfFrameOp_def] at hu; exact ⟨hA, hΨ, hu⟩

/-- Analysis–synthesis characterization of `IsFactorableWeakOVF` on `ι`. -/
theorem isFactorableWeakOVF_iff_exists_analysis_synthesis {A Ψ : ι → H →L[𝕜] H₀} :
    IsFactorableWeakOVF A Ψ ↔ ∃ (R : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀)
      (V : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H),
      (∀ h, HasSum (fun i : ι ↦ ovfEmbed 𝕜 i (A i h)) (R h)) ∧
      (∀ z, HasSum (fun i : ι ↦ (Ψ i).adjoint ((ovfEmbed 𝕜 i).adjoint z)) (V z)) ∧
      IsUnit (V.comp R) := by
  rw [isFactorableWeakOVF_iff]
  refine ⟨fun ⟨hA, hΨ, hu⟩ ↦ ⟨ovfAnalysis A, (ovfAnalysis Ψ).adjoint,
    hasSum_ovfAnalysis hA, hasSum_adjoint_ovfAnalysis hΨ, by rwa [← ovfFrameOp_def]⟩, ?_⟩
  rintro ⟨R, V, hR, hV, hu⟩
  have hA : IsGBessel A := exists_hasSum_ovfEmbed_iff_isGBessel.mp ⟨R, hR⟩
  obtain ⟨hΨ, rfl⟩ := eq_adjoint_ovfAnalysis_of_hasSum hV
  rw [eq_ovfAnalysis_of_hasSum hR, ← ovfFrameOp_def] at hu; exact ⟨hA, hΨ, hu⟩

/-- Analysis–analysis characterization of `IsFactorableWeakOVF` on `ι`. -/
theorem isFactorableWeakOVF_iff_exists_analysis_analysis {A Ψ : ι → H →L[𝕜] H₀} :
    IsFactorableWeakOVF A Ψ ↔ ∃ R S : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀,
      (∀ h, HasSum (fun i : ι ↦ ovfEmbed 𝕜 i (A i h)) (R h)) ∧
      (∀ g, HasSum (fun i : ι ↦ ovfEmbed 𝕜 i (Ψ i g)) (S g)) ∧ IsUnit (S.adjoint.comp R) := by
  rw [isFactorableWeakOVF_iff]
  refine ⟨fun ⟨hA, hΨ, hu⟩ ↦ ⟨ovfAnalysis A, ovfAnalysis Ψ,
    hasSum_ovfAnalysis hA, hasSum_ovfAnalysis hΨ, by rwa [← ovfFrameOp_def]⟩, ?_⟩
  rintro ⟨R, S, hR, hS, hu⟩
  have hA : IsGBessel A := exists_hasSum_ovfEmbed_iff_isGBessel.mp ⟨R, hR⟩
  have hΨ : IsGBessel Ψ := exists_hasSum_ovfEmbed_iff_isGBessel.mp ⟨S, hS⟩
  rw [eq_ovfAnalysis_of_hasSum hR, eq_ovfAnalysis_of_hasSum hS, ← ovfFrameOp_def] at hu
  exact ⟨hA, hΨ, hu⟩

/-- Five-way `List.TFAE` equivalence between `IsFactorableWeakOVF A Ψ` and the four unconditional
operator characterizations on `ι`. -/
theorem isFactorableWeakOVF_operator_char_tfae (A Ψ : ι → H →L[𝕜] H₀) :
    List.TFAE [IsFactorableWeakOVF A Ψ,
      ∃ U V : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H,
        (∀ y, HasSum (fun i ↦ (A i).adjoint ((ovfEmbed 𝕜 i).adjoint y)) (U y)) ∧
        (∀ z, HasSum (fun i ↦ (Ψ i).adjoint ((ovfEmbed 𝕜 i).adjoint z)) (V z)) ∧
        IsUnit (V.comp U.adjoint),
      ∃ (U : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H)
        (S : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀),
        (∀ y, HasSum (fun i ↦ (A i).adjoint ((ovfEmbed 𝕜 i).adjoint y)) (U y)) ∧
        (∀ g, HasSum (fun i ↦ ovfEmbed 𝕜 i (Ψ i g)) (S g)) ∧ IsUnit (S.adjoint.comp U.adjoint),
      ∃ (R : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀)
        (V : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H),
        (∀ h, HasSum (fun i ↦ ovfEmbed 𝕜 i (A i h)) (R h)) ∧
        (∀ z, HasSum (fun i ↦ (Ψ i).adjoint ((ovfEmbed 𝕜 i).adjoint z)) (V z)) ∧
        IsUnit (V.comp R),
      ∃ R S : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀,
        (∀ h, HasSum (fun i ↦ ovfEmbed 𝕜 i (A i h)) (R h)) ∧
        (∀ g, HasSum (fun i ↦ ovfEmbed 𝕜 i (Ψ i g)) (S g)) ∧ IsUnit (S.adjoint.comp R)] := by
  tfae_have 1 ↔ 2 := isFactorableWeakOVF_iff_exists_synthesis_synthesis
  tfae_have 1 ↔ 3 := isFactorableWeakOVF_iff_exists_synthesis_analysis
  tfae_have 1 ↔ 4 := isFactorableWeakOVF_iff_exists_analysis_synthesis
  tfae_have 1 ↔ 5 := isFactorableWeakOVF_iff_exists_analysis_analysis
  tfae_finish

/-- Sequential `ℕ` synthesis–synthesis characterization of `IsFactorableWeakOVF`. -/
theorem isFactorableWeakOVF_nat_iff_exists_synthesis_synthesis {A Ψ : ℕ → H →L[𝕜] H₀} :
    IsFactorableWeakOVF A Ψ ↔ ∃ U V : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ →L[𝕜] H,
      (∀ y, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y))
        atTop (𝓝 (U y))) ∧
      (∀ z, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (Ψ n).adjoint ((ovfEmbed 𝕜 n).adjoint z))
        atTop (𝓝 (V z))) ∧ IsUnit (V.comp U.adjoint) := by
  rw [isFactorableWeakOVF_iff]
  refine ⟨fun ⟨hA, hΨ, hu⟩ ↦ ⟨(ovfAnalysis A).adjoint, (ovfAnalysis Ψ).adjoint,
    tendsto_sum_range_adjoint_ovfAnalysis hA, tendsto_sum_range_adjoint_ovfAnalysis hΨ, ?_⟩, ?_⟩
  · rwa [adjoint_adjoint, ← ovfFrameOp_def]
  · rintro ⟨U, V, hU, hV, hu⟩
    obtain ⟨hA, rfl⟩ := eq_adjoint_ovfAnalysis_of_tendsto_sum_range hU
    obtain ⟨hΨ, rfl⟩ := eq_adjoint_ovfAnalysis_of_tendsto_sum_range hV
    rw [adjoint_adjoint, ← ovfFrameOp_def] at hu; exact ⟨hA, hΨ, hu⟩

/-- Sequential `ℕ` synthesis–analysis characterization of `IsFactorableWeakOVF`. -/
theorem isFactorableWeakOVF_nat_iff_exists_synthesis_analysis {A Ψ : ℕ → H →L[𝕜] H₀} :
    IsFactorableWeakOVF A Ψ ↔ ∃ (U : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ →L[𝕜] H)
      (S : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀),
      (∀ y, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y))
        atTop (𝓝 (U y))) ∧
      (∀ g, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (Ψ n g)) atTop (𝓝 (S g))) ∧
      IsUnit (S.adjoint.comp U.adjoint) := by
  rw [isFactorableWeakOVF_iff]
  refine ⟨fun ⟨hA, hΨ, hu⟩ ↦ ⟨(ovfAnalysis A).adjoint, ovfAnalysis Ψ,
    tendsto_sum_range_adjoint_ovfAnalysis hA, tendsto_sum_range_ovfAnalysis hΨ, ?_⟩, ?_⟩
  · rwa [adjoint_adjoint, ← ovfFrameOp_def]
  · rintro ⟨U, S, hU, hS, hu⟩
    obtain ⟨hA, rfl⟩ := eq_adjoint_ovfAnalysis_of_tendsto_sum_range hU
    have hΨ : IsGBessel Ψ := exists_tendsto_sum_range_ovfEmbed_iff_isGBessel.mp ⟨S, hS⟩
    rw [eq_ovfAnalysis_of_tendsto_sum_range hS, adjoint_adjoint, ← ovfFrameOp_def] at hu
    exact ⟨hA, hΨ, hu⟩

/-- Sequential `ℕ` analysis–synthesis characterization of `IsFactorableWeakOVF`. -/
theorem isFactorableWeakOVF_nat_iff_exists_analysis_synthesis {A Ψ : ℕ → H →L[𝕜] H₀} :
    IsFactorableWeakOVF A Ψ ↔ ∃ (R : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀)
      (V : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ →L[𝕜] H),
      (∀ h, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h)) atTop (𝓝 (R h))) ∧
      (∀ z, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (Ψ n).adjoint ((ovfEmbed 𝕜 n).adjoint z))
        atTop (𝓝 (V z))) ∧ IsUnit (V.comp R) := by
  rw [isFactorableWeakOVF_iff]
  refine ⟨fun ⟨hA, hΨ, hu⟩ ↦ ⟨ovfAnalysis A, (ovfAnalysis Ψ).adjoint,
    tendsto_sum_range_ovfAnalysis hA, tendsto_sum_range_adjoint_ovfAnalysis hΨ,
    by rwa [← ovfFrameOp_def]⟩, ?_⟩
  rintro ⟨R, V, hR, hV, hu⟩
  have hA : IsGBessel A := exists_tendsto_sum_range_ovfEmbed_iff_isGBessel.mp ⟨R, hR⟩
  obtain ⟨hΨ, rfl⟩ := eq_adjoint_ovfAnalysis_of_tendsto_sum_range hV
  rw [eq_ovfAnalysis_of_tendsto_sum_range hR, ← ovfFrameOp_def] at hu; exact ⟨hA, hΨ, hu⟩

/-- Sequential `ℕ` analysis–analysis characterization of `IsFactorableWeakOVF`. -/
theorem isFactorableWeakOVF_nat_iff_exists_analysis_analysis {A Ψ : ℕ → H →L[𝕜] H₀} :
    IsFactorableWeakOVF A Ψ ↔ ∃ R S : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
      (∀ h, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h)) atTop (𝓝 (R h))) ∧
      (∀ g, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (Ψ n g)) atTop (𝓝 (S g))) ∧
      IsUnit (S.adjoint.comp R) := by
  rw [isFactorableWeakOVF_iff]
  refine ⟨fun ⟨hA, hΨ, hu⟩ ↦ ⟨ovfAnalysis A, ovfAnalysis Ψ,
    tendsto_sum_range_ovfAnalysis hA, tendsto_sum_range_ovfAnalysis hΨ,
    by rwa [← ovfFrameOp_def]⟩, ?_⟩
  rintro ⟨R, S, hR, hS, hu⟩
  have hA : IsGBessel A := exists_tendsto_sum_range_ovfEmbed_iff_isGBessel.mp ⟨R, hR⟩
  have hΨ : IsGBessel Ψ := exists_tendsto_sum_range_ovfEmbed_iff_isGBessel.mp ⟨S, hS⟩
  rw [eq_ovfAnalysis_of_tendsto_sum_range hR, eq_ovfAnalysis_of_tendsto_sum_range hS,
    ← ovfFrameOp_def] at hu
  exact ⟨hA, hΨ, hu⟩

/-- Five-way `List.TFAE` equivalence between `IsFactorableWeakOVF A Ψ` and the four sequential SOT
operator characterizations on `ℕ`. -/
theorem isFactorableWeakOVF_seq_operator_char_tfae (A Ψ : ℕ → H →L[𝕜] H₀) :
    List.TFAE [IsFactorableWeakOVF A Ψ,
      ∃ U V : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ →L[𝕜] H,
        (∀ y, Tendsto (fun m ↦ ∑ n ∈ Finset.range m,
            (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)) atTop (𝓝 (U y))) ∧
        (∀ z, Tendsto (fun m ↦ ∑ n ∈ Finset.range m,
            (Ψ n).adjoint ((ovfEmbed 𝕜 n).adjoint z)) atTop (𝓝 (V z))) ∧
        IsUnit (V.comp U.adjoint),
      ∃ (U : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ →L[𝕜] H)
        (S : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀),
        (∀ y, Tendsto (fun m ↦ ∑ n ∈ Finset.range m,
            (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)) atTop (𝓝 (U y))) ∧
        (∀ g, Tendsto (fun m ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (Ψ n g)) atTop (𝓝 (S g))) ∧
        IsUnit (S.adjoint.comp U.adjoint),
      ∃ (R : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀)
        (V : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ →L[𝕜] H),
        (∀ h, Tendsto (fun m ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h)) atTop (𝓝 (R h))) ∧
        (∀ z, Tendsto (fun m ↦ ∑ n ∈ Finset.range m,
            (Ψ n).adjoint ((ovfEmbed 𝕜 n).adjoint z)) atTop (𝓝 (V z))) ∧ IsUnit (V.comp R),
      ∃ R S : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
        (∀ h, Tendsto (fun m ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h)) atTop (𝓝 (R h))) ∧
        (∀ g, Tendsto (fun m ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (Ψ n g)) atTop (𝓝 (S g))) ∧
        IsUnit (S.adjoint.comp R)] := by
  tfae_have 1 ↔ 2 := isFactorableWeakOVF_nat_iff_exists_synthesis_synthesis
  tfae_have 1 ↔ 3 := isFactorableWeakOVF_nat_iff_exists_synthesis_analysis
  tfae_have 1 ↔ 4 := isFactorableWeakOVF_nat_iff_exists_analysis_synthesis
  tfae_have 1 ↔ 5 := isFactorableWeakOVF_nat_iff_exists_analysis_analysis
  tfae_finish

end OperatorCharacterizations

/-! ### 2. Factorable Duality, Right/Left Inverses, and Li Parameterization -/

section DualParameterization

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- Factorable duality of weak operator-valued frames on `ι`: `(B, Φ)` is a dual factorable weak
OVF for `(A, Ψ)` if both pairs are factorable weak OVFs and `ovfFrameOp B Ψ = id` and
`ovfFrameOp A Φ = id`. -/
def IsDualFactorableWeakOVF (A Ψ B Φ : ι → H →L[𝕜] H₀) : Prop :=
  IsFactorableWeakOVF A Ψ ∧ IsFactorableWeakOVF B Φ ∧
    ovfFrameOp B Ψ = ContinuousLinearMap.id 𝕜 H ∧ ovfFrameOp A Φ = ContinuousLinearMap.id 𝕜 H

/-- Definitional equation for `IsDualFactorableWeakOVF`. -/
theorem isDualFactorableWeakOVF_def (A Ψ B Φ : ι → H →L[𝕜] H₀) :
    IsDualFactorableWeakOVF A Ψ B Φ = (IsFactorableWeakOVF A Ψ ∧ IsFactorableWeakOVF B Φ ∧
      ovfFrameOp B Ψ = ContinuousLinearMap.id 𝕜 H ∧
      ovfFrameOp A Φ = ContinuousLinearMap.id 𝕜 H) := by rfl

/-- Characterization of `IsDualFactorableWeakOVF`. -/
@[simp, grind =] theorem isDualFactorableWeakOVF_iff {A Ψ B Φ : ι → H →L[𝕜] H₀} :
    IsDualFactorableWeakOVF A Ψ B Φ ↔ IsFactorableWeakOVF A Ψ ∧ IsFactorableWeakOVF B Φ ∧
      ovfFrameOp B Ψ = ContinuousLinearMap.id 𝕜 H ∧
      ovfFrameOp A Φ = ContinuousLinearMap.id 𝕜 H := by rfl

/-- Symmetry of factorable duality. -/
theorem IsDualFactorableWeakOVF.symm {A Ψ B Φ : ι → H →L[𝕜] H₀}
    (h : IsDualFactorableWeakOVF A Ψ B Φ) : IsDualFactorableWeakOVF B Φ A Ψ :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Symmetry equivalence for `IsDualFactorableWeakOVF`. -/
theorem isDualFactorableWeakOVF_comm {A Ψ B Φ : ι → H →L[𝕜] H₀} :
    IsDualFactorableWeakOVF A Ψ B Φ ↔ IsDualFactorableWeakOVF B Φ A Ψ :=
  ⟨IsDualFactorableWeakOVF.symm, IsDualFactorableWeakOVF.symm⟩

/-- Canonical dual `(factorableCanonicalDualA A Ψ, factorableCanonicalDualPsi A Ψ)` satisfies
`IsDualFactorableWeakOVF`. -/
theorem IsFactorableWeakOVF.isDualFactorableWeakOVF_canonicalDual {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) :
    IsDualFactorableWeakOVF A Ψ (factorableCanonicalDualA A Ψ) (factorableCanonicalDualPsi A Ψ) :=
  ⟨h, h.canonicalDual.1, h.canonicalDual.2.2.1, h.canonicalDual.2.2.2⟩

/-- Every factorable dual pair on `ℕ` is a sequential dual weak OVF (`IsDualWeakOVF`). -/
theorem IsDualFactorableWeakOVF.isDualWeakOVF {A Ψ B Φ : ℕ → H →L[𝕜] H₀}
    (h : IsDualFactorableWeakOVF A Ψ B Φ) : IsDualWeakOVF A Ψ B Φ := by
  obtain ⟨hAΨ, hBΦ, hBΨ, hAΦ⟩ := h
  obtain ⟨hA, hΨ, _⟩ := isFactorableWeakOVF_iff.mp hAΨ
  obtain ⟨hB, hΦ, _⟩ := isFactorableWeakOVF_iff.mp hBΦ
  refine isDualWeakOVF_iff.mpr ⟨hAΨ.isWeakOVF.1, hBΦ.isWeakOVF.1, ?_, ?_⟩
  · rw [← hBΨ]; exact hasSeqSOTSum_ovfFrameOp hB hΨ
  · rw [← hAΦ]; exact hasSeqSOTSum_ovfFrameOp hA hΦ

/-- On `ℕ`, for factorable weak OVFs `(A, Ψ)` and `(B, Φ)`, `IsDualFactorableWeakOVF A Ψ B Φ` is
equivalent to `IsDualWeakOVF A Ψ B Φ`. -/
theorem isDualFactorableWeakOVF_iff_isDualWeakOVF {A Ψ B Φ : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ) (hBΦ : IsFactorableWeakOVF B Φ) :
    IsDualFactorableWeakOVF A Ψ B Φ ↔ IsDualWeakOVF A Ψ B Φ := by
  obtain ⟨hA, hΨ, _⟩ := isFactorableWeakOVF_iff.mp hAΨ
  obtain ⟨hB, hΦ, _⟩ := isFactorableWeakOVF_iff.mp hBΦ
  refine ⟨IsDualFactorableWeakOVF.isDualWeakOVF, fun hdual ↦ ?_⟩
  obtain ⟨_, _, hsBΨ, hsAΦ⟩ := isDualWeakOVF_iff.mp hdual
  exact ⟨hAΨ, hBΦ, (hasSeqSOTSum_ovfFrameOp hB hΨ).unique hsBΨ,
    (hasSeqSOTSum_ovfFrameOp hA hΦ).unique hsAΦ⟩

/-- Characterization of all dual factorable weak OVFs via right-inverses of `θ_Ψ^*` and
left-inverses of `θ_A` with invertible product `V U`. -/
theorem IsFactorableWeakOVF.isDualFactorableWeakOVF_iff_exists_right_left_inv
    {A Ψ B Φ : ι → H →L[𝕜] H₀} (hAΨ : IsFactorableWeakOVF A Ψ) :
    IsDualFactorableWeakOVF A Ψ B Φ ↔
      ∃ (U : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀)
        (V : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H),
        (ovfAnalysis Ψ).adjoint.comp U = ContinuousLinearMap.id 𝕜 H ∧
        V.comp (ovfAnalysis A) = ContinuousLinearMap.id 𝕜 H ∧ IsUnit (V.comp U) ∧
        ∀ i : ι, B i = (ovfEmbed 𝕜 i).adjoint.comp U ∧
          Φ i = (ovfEmbed 𝕜 i).adjoint.comp V.adjoint := by
  refine ⟨fun ⟨_, hBΦ, hBΨ, hAΦ⟩ ↦ ?_, ?_⟩
  · obtain ⟨hB, hΦ, huBΦ⟩ := isFactorableWeakOVF_iff.mp hBΦ
    rw [ovfFrameOp_def] at hBΨ hAΦ huBΦ
    refine ⟨ovfAnalysis B, (ovfAnalysis Φ).adjoint, hBΨ, hAΦ, huBΦ, fun i ↦
      ⟨(adjoint_ovfEmbed_comp_ovfAnalysis hB i).symm,
       by rw [adjoint_adjoint]; exact (adjoint_ovfEmbed_comp_ovfAnalysis hΦ i).symm⟩⟩
  · rintro ⟨U, V, hU_right, hV_left, huVU, hBΦ_eq⟩
    obtain ⟨hB_bess, hθB⟩ := isGBessel_of_eq_adjoint_ovfEmbed_comp fun i ↦ (hBΦ_eq i).1
    obtain ⟨hΦ_bess, hθΦ⟩ := isGBessel_of_eq_adjoint_ovfEmbed_comp fun i ↦ (hBΦ_eq i).2
    have hS_BΦ : ovfFrameOp B Φ = V.comp U := by rw [ovfFrameOp_def, hθB, hθΦ, adjoint_adjoint]
    exact ⟨hAΨ, isFactorableWeakOVF_iff.mpr ⟨hB_bess, hΦ_bess, hS_BΦ ▸ huVU⟩,
      by rw [ovfFrameOp_def, hθB, hU_right],
      by rw [ovfFrameOp_def, hθΦ, adjoint_adjoint, hV_left]⟩

/-- Sequential `ℕ` right/left-inverse characterization of all dual factorable weak OVFs. -/
theorem IsFactorableWeakOVF.isDualWeakOVF_iff_exists_right_left_inv
    {A Ψ B Φ : ℕ → H →L[𝕜] H₀} (hAΨ : IsFactorableWeakOVF A Ψ) :
    (IsFactorableWeakOVF B Φ ∧ IsDualWeakOVF A Ψ B Φ) ↔
      ∃ (U : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀)
        (V : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ →L[𝕜] H),
        (ovfAnalysis Ψ).adjoint.comp U = ContinuousLinearMap.id 𝕜 H ∧
        V.comp (ovfAnalysis A) = ContinuousLinearMap.id 𝕜 H ∧ IsUnit (V.comp U) ∧
        ∀ n : ℕ, B n = (ovfEmbed 𝕜 n).adjoint.comp U ∧
          Φ n = (ovfEmbed 𝕜 n).adjoint.comp V.adjoint := by
  rw [← hAΨ.isDualFactorableWeakOVF_iff_exists_right_left_inv]
  exact ⟨fun ⟨hBΦ, hdual⟩ ↦ (isDualFactorableWeakOVF_iff_isDualWeakOVF hAΨ hBΦ).mpr hdual,
    fun h ↦ ⟨h.2.1, h.isDualWeakOVF⟩⟩

/-- Right-inverse parameterization for `(ovfAnalysis Ψ).adjoint`: `θ_Ψ^* R = id` iff
`R = θ_A S_{A, Ψ}⁻¹ + (I - P_{A, Ψ}) U` for some bounded linear operator `U`. -/
theorem IsFactorableWeakOVF.adjoint_ovfAnalysis_comp_eq_id_iff {A Ψ : ι → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ)
    {R : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀} :
    (ovfAnalysis Ψ).adjoint.comp R = ContinuousLinearMap.id 𝕜 H ↔
      ∃ U : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀,
        R = (ovfAnalysis A).comp (Ring.inverse (ovfFrameOp A Ψ)) +
          (ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) -
            ovfIdempotent A Ψ).comp U := by
  obtain ⟨_, _, huS⟩ := isFactorableWeakOVF_iff.mp hAΨ
  have hmul : ∀ x : H, ovfFrameOp A Ψ (Ring.inverse (ovfFrameOp A Ψ) x) = x :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (ovfFrameOp A Ψ) huS)
  refine ⟨fun hR ↦ ⟨R, ?_⟩, ?_⟩
  · ext x; have hx : (ovfAnalysis Ψ).adjoint (R x) = x := DFunLike.congr_fun hR x
    simp only [ovfIdempotent_def, add_apply, sub_apply, comp_apply, id_apply, hx]; abel
  · rintro ⟨U, rfl⟩; ext x
    simp only [ovfIdempotent_def, comp_apply, add_apply, sub_apply, id_apply, map_add, map_sub,
      ← ovfFrameOp_apply, hmul]; abel

/-- Left-inverse parameterization for `ovfAnalysis A`: `L θ_A = id` iff
`L = S_{A, Ψ}⁻¹ θ_Ψ^* + V (I - P_{A, Ψ})` for some bounded linear operator `V`. -/
theorem IsFactorableWeakOVF.comp_ovfAnalysis_eq_id_iff {A Ψ : ι → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ)
    {L : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H} :
    L.comp (ovfAnalysis A) = ContinuousLinearMap.id 𝕜 H ↔
      ∃ V : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H,
        L = (Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint +
          V.comp (ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) -
            ovfIdempotent A Ψ) := by
  obtain ⟨_, _, huS⟩ := isFactorableWeakOVF_iff.mp hAΨ
  have hinv_mul : ∀ x : H, Ring.inverse (ovfFrameOp A Ψ) (ovfFrameOp A Ψ x) = x :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel (ovfFrameOp A Ψ) huS)
  refine ⟨fun hL ↦ ⟨L, ?_⟩, ?_⟩
  · ext z; have hz : ∀ x : H, L (ovfAnalysis A x) = x := DFunLike.congr_fun hL
    simp only [ovfIdempotent_def, add_apply, sub_apply, comp_apply, id_apply, map_sub, hz]; abel
  · rintro ⟨V, rfl⟩; ext x
    simp only [ovfIdempotent_def, comp_apply, add_apply, sub_apply, id_apply, ← ovfFrameOp_apply,
      hinv_mul, sub_self, map_zero, add_zero]

omit [CompleteSpace H] [CompleteSpace H₀] in
private lemma abstract_left_comp_right_param {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace 𝕜 K] {θA : H →L[𝕜] K} {Q : K →L[𝕜] H} {Sinv : H →L[𝕜] H}
    (hQS : ∀ x : H, Q (θA (Sinv x)) = x) (U : H →L[𝕜] K) (V : K →L[𝕜] H) :
    (Sinv.comp Q + V.comp (ContinuousLinearMap.id 𝕜 K - θA.comp (Sinv.comp Q))).comp
      (θA.comp Sinv + (ContinuousLinearMap.id 𝕜 K - θA.comp (Sinv.comp Q)).comp U) =
      Sinv + V.comp U - V.comp ((θA.comp (Sinv.comp Q)).comp U) := by
  ext x; simp only [comp_apply, add_apply, sub_apply, id_apply, map_add, map_sub, hQS]; abel

private lemma left_inv_comp_right_inv_param_eq {A Ψ : ι → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ)
    (U : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀)
    (V : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H) :
    ((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint +
        V.comp (ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) -
          ovfIdempotent A Ψ)).comp
      ((ovfAnalysis A).comp (Ring.inverse (ovfFrameOp A Ψ)) +
        (ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) -
          ovfIdempotent A Ψ).comp U) =
      Ring.inverse (ovfFrameOp A Ψ) + V.comp U - V.comp ((ovfIdempotent A Ψ).comp U) := by
  obtain ⟨_, _, huS⟩ := isFactorableWeakOVF_iff.mp hAΨ
  rw [ovfIdempotent_def]
  refine abstract_left_comp_right_param (fun x ↦ ?_) U V
  rw [← ovfFrameOp_apply]
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel (ovfFrameOp A Ψ) huS) x

private lemma param_B_eq {A : ι → H →L[𝕜] H₀} (Ψ : ι → H →L[𝕜] H₀) (hA : IsGBessel A)
    (U : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) (i : ι) :
    (ovfEmbed 𝕜 i).adjoint.comp ((ovfAnalysis A).comp (Ring.inverse (ovfFrameOp A Ψ)) +
        (ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) -
          ovfIdempotent A Ψ).comp U) =
      (A i).comp (Ring.inverse (ovfFrameOp A Ψ)) + (ovfEmbed 𝕜 i).adjoint.comp U -
        (A i).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp ((ovfAnalysis Ψ).adjoint.comp U)) := by
  ext x
  simp only [ovfIdempotent_def, comp_apply, add_apply, sub_apply, id_apply, map_add, map_sub,
    adjoint_ovfEmbed_ovfAnalysis_apply hA i, add_sub_assoc]

private lemma param_Phi_eq (A : ι → H →L[𝕜] H₀) {Ψ : ι → H →L[𝕜] H₀} (hΨ : IsGBessel Ψ)
    (V : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H) (i : ι) :
    (ovfEmbed 𝕜 i).adjoint.comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint +
        V.comp (ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) -
          ovfIdempotent A Ψ)).adjoint =
      (Ψ i).comp (Ring.inverse (ovfFrameOp A Ψ)).adjoint +
        (ovfEmbed 𝕜 i).adjoint.comp V.adjoint -
        (Ψ i).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
          ((ovfAnalysis A).adjoint.comp V.adjoint)) := by
  ext x
  simp only [ovfIdempotent_def, map_add, map_sub, adjoint_comp, adjoint_adjoint, adjoint_id,
    comp_apply, add_apply, sub_apply, id_apply, adjoint_ovfEmbed_ovfAnalysis_apply hΨ i,
    add_sub_assoc]

/-- Complete Li-type parameterization of all dual factorable weak OVFs on `ι`: `(B, Φ)` satisfies
`IsDualFactorableWeakOVF A Ψ B Φ` iff there exist bounded linear operators `U` and `V` such that
`S_{A, Ψ}⁻¹ + V U - V P_{A, Ψ} U` is invertible and `Bᵢ`, `Φᵢ` are given by the canonical dual
perturbed by `U` and `V`. -/
theorem IsFactorableWeakOVF.isDualFactorableWeakOVF_iff_exists_param
    {A Ψ B Φ : ι → H →L[𝕜] H₀} (hAΨ : IsFactorableWeakOVF A Ψ) :
    IsDualFactorableWeakOVF A Ψ B Φ ↔
      ∃ (U : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀)
        (V : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H),
        IsUnit (Ring.inverse (ovfFrameOp A Ψ) + V.comp U -
          V.comp ((ovfIdempotent A Ψ).comp U)) ∧
        ∀ i : ι,
          B i = (A i).comp (Ring.inverse (ovfFrameOp A Ψ)) + (ovfEmbed 𝕜 i).adjoint.comp U -
            (A i).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
              ((ovfAnalysis Ψ).adjoint.comp U)) ∧
          Φ i = (Ψ i).comp (Ring.inverse (ovfFrameOp A Ψ)).adjoint +
            (ovfEmbed 𝕜 i).adjoint.comp V.adjoint -
            (Ψ i).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
              ((ovfAnalysis A).adjoint.comp V.adjoint)) := by
  obtain ⟨hA, hΨ, _⟩ := isFactorableWeakOVF_iff.mp hAΨ
  rw [hAΨ.isDualFactorableWeakOVF_iff_exists_right_left_inv]
  refine ⟨?_, ?_⟩
  · rintro ⟨R, L, hR, hL, huLR, hBΦ⟩
    obtain ⟨U, hRU⟩ := hAΨ.adjoint_ovfAnalysis_comp_eq_id_iff.mp hR
    obtain ⟨V, hLV⟩ := hAΨ.comp_ovfAnalysis_eq_id_iff.mp hL
    have hLR : L.comp R =
        Ring.inverse (ovfFrameOp A Ψ) + V.comp U - V.comp ((ovfIdempotent A Ψ).comp U) :=
      (congrArg₂ ContinuousLinearMap.comp hLV hRU).trans
        (left_inv_comp_right_inv_param_eq hAΨ U V)
    refine ⟨U, V, Eq.mp (congrArg IsUnit hLR) huLR, fun i ↦
      ⟨(hBΦ i).1.trans ((congrArg (ovfEmbed 𝕜 i).adjoint.comp hRU).trans (param_B_eq Ψ hA U i)),
       (hBΦ i).2.trans ((congrArg (fun T ↦ (ovfEmbed 𝕜 i).adjoint.comp T.adjoint) hLV).trans
         (param_Phi_eq A hΨ V i))⟩⟩
  · rintro ⟨U, V, hu, hBΦ⟩
    refine ⟨(ovfAnalysis A).comp (Ring.inverse (ovfFrameOp A Ψ)) +
        (ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) -
          ovfIdempotent A Ψ).comp U,
      (Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint +
        V.comp (ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) -
          ovfIdempotent A Ψ),
      hAΨ.adjoint_ovfAnalysis_comp_eq_id_iff.mpr ⟨U, rfl⟩,
      hAΨ.comp_ovfAnalysis_eq_id_iff.mpr ⟨V, rfl⟩,
      Eq.mpr (congrArg IsUnit (left_inv_comp_right_inv_param_eq hAΨ U V)) hu,
      fun i ↦ ⟨(hBΦ i).1.trans (param_B_eq Ψ hA U i).symm,
        (hBΦ i).2.trans (param_Phi_eq A hΨ V i).symm⟩⟩

/-- Sequential `ℕ` Li-type parameterization of all dual factorable weak OVFs. -/
theorem IsFactorableWeakOVF.isDualWeakOVF_iff_exists_param
    {A Ψ B Φ : ℕ → H →L[𝕜] H₀} (hAΨ : IsFactorableWeakOVF A Ψ) :
    (IsFactorableWeakOVF B Φ ∧ IsDualWeakOVF A Ψ B Φ) ↔
      ∃ (U : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀)
        (V : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ →L[𝕜] H),
        IsUnit (Ring.inverse (ovfFrameOp A Ψ) + V.comp U -
          V.comp ((ovfIdempotent A Ψ).comp U)) ∧
        ∀ n : ℕ,
          B n = (A n).comp (Ring.inverse (ovfFrameOp A Ψ)) + (ovfEmbed 𝕜 n).adjoint.comp U -
            (A n).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
              ((ovfAnalysis Ψ).adjoint.comp U)) ∧
          Φ n = (Ψ n).comp (Ring.inverse (ovfFrameOp A Ψ)).adjoint +
            (ovfEmbed 𝕜 n).adjoint.comp V.adjoint -
            (Ψ n).comp ((Ring.inverse (ovfFrameOp A Ψ)).adjoint.comp
              ((ovfAnalysis A).adjoint.comp V.adjoint)) := by
  rw [← hAΨ.isDualFactorableWeakOVF_iff_exists_param]
  exact ⟨fun ⟨hBΦ, hdual⟩ ↦ (isDualFactorableWeakOVF_iff_isDualWeakOVF hAΨ hBΦ).mpr hdual,
    fun h ↦ ⟨h.2.1, h.isDualWeakOVF⟩⟩

/-- Sequential `ℕ` Li-type parameterization written via `canonicalDualWeakOVFA`,
`canonicalDualWeakOVFPsi`, and `seqWeakOVFFrameOp`. -/
theorem IsFactorableWeakOVF.isDualWeakOVF_iff_exists_canonicalDual_param
    {A Ψ B Φ : ℕ → H →L[𝕜] H₀} (hAΨ : IsFactorableWeakOVF A Ψ) :
    (IsFactorableWeakOVF B Φ ∧ IsDualWeakOVF A Ψ B Φ) ↔
      ∃ (U : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀)
        (V : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ →L[𝕜] H),
        IsUnit (Ring.inverse (seqWeakOVFFrameOp A Ψ) + V.comp U -
          V.comp ((ovfIdempotent A Ψ).comp U)) ∧
        ∀ n : ℕ,
          B n = canonicalDualWeakOVFA A Ψ n + (ovfEmbed 𝕜 n).adjoint.comp U -
            (canonicalDualWeakOVFA A Ψ n).comp ((ovfAnalysis Ψ).adjoint.comp U) ∧
          Φ n = canonicalDualWeakOVFPsi A Ψ n + (ovfEmbed 𝕜 n).adjoint.comp V.adjoint -
            (canonicalDualWeakOVFPsi A Ψ n).comp ((ovfAnalysis A).adjoint.comp V.adjoint) := by
  have hS : seqWeakOVFFrameOp A Ψ = ovfFrameOp A Ψ := hAΨ.isWeakOVF.2
  simp only [canonicalDualWeakOVFA_def, canonicalDualWeakOVFPsi_def, hS, comp_assoc]
  exact hAΨ.isDualWeakOVF_iff_exists_param

end DualParameterization

/-! ### 3. Orthogonality of Weak and Factorable Weak OVFs and Similarity -/

section Orthogonality

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

/-- Sequential weak OVF orthogonality: `∑ Ψₙ^* Bₙ = 0` and `∑ Φₙ^* Aₙ = 0` sequentially in SOT. -/
def IsOrthogonalWeakOVF (A Ψ B Φ : ℕ → H →L[𝕜] H₀) : Prop :=
  IsWeakOVF A Ψ ∧ IsWeakOVF B Φ ∧
    HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (B n)) 0 ∧
    HasSeqSOTSum (fun n ↦ (Φ n).adjoint.comp (A n)) 0

/-- Definitional equation for `IsOrthogonalWeakOVF`. -/
theorem isOrthogonalWeakOVF_def (A Ψ B Φ : ℕ → H →L[𝕜] H₀) :
    IsOrthogonalWeakOVF A Ψ B Φ = (IsWeakOVF A Ψ ∧ IsWeakOVF B Φ ∧
      HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (B n)) 0 ∧
      HasSeqSOTSum (fun n ↦ (Φ n).adjoint.comp (A n)) 0) := by rfl

/-- Characterization of `IsOrthogonalWeakOVF`. -/
@[simp, grind =] theorem isOrthogonalWeakOVF_iff {A Ψ B Φ : ℕ → H →L[𝕜] H₀} :
    IsOrthogonalWeakOVF A Ψ B Φ ↔ IsWeakOVF A Ψ ∧ IsWeakOVF B Φ ∧
      HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (B n)) 0 ∧
      HasSeqSOTSum (fun n ↦ (Φ n).adjoint.comp (A n)) 0 := by rfl

/-- Symmetry of sequential weak OVF orthogonality. -/
theorem IsOrthogonalWeakOVF.symm {A Ψ B Φ : ℕ → H →L[𝕜] H₀}
    (h : IsOrthogonalWeakOVF A Ψ B Φ) : IsOrthogonalWeakOVF B Φ A Ψ :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Symmetry equivalence for `IsOrthogonalWeakOVF`. -/
theorem isOrthogonalWeakOVF_comm {A Ψ B Φ : ℕ → H →L[𝕜] H₀} :
    IsOrthogonalWeakOVF A Ψ B Φ ↔ IsOrthogonalWeakOVF B Φ A Ψ :=
  ⟨IsOrthogonalWeakOVF.symm, IsOrthogonalWeakOVF.symm⟩

/-- General-index factorable orthogonality: `ovfFrameOp B Ψ = 0` and `ovfFrameOp A Φ = 0`. -/
def IsOrthogonalFactorableWeakOVF (A Ψ B Φ : ι → H →L[𝕜] H₀) : Prop :=
  IsFactorableWeakOVF A Ψ ∧ IsFactorableWeakOVF B Φ ∧ ovfFrameOp B Ψ = 0 ∧ ovfFrameOp A Φ = 0

/-- Definitional equation for `IsOrthogonalFactorableWeakOVF`. -/
theorem isOrthogonalFactorableWeakOVF_def (A Ψ B Φ : ι → H →L[𝕜] H₀) :
    IsOrthogonalFactorableWeakOVF A Ψ B Φ =
      (IsFactorableWeakOVF A Ψ ∧ IsFactorableWeakOVF B Φ ∧
        ovfFrameOp B Ψ = 0 ∧ ovfFrameOp A Φ = 0) := by rfl

/-- Characterization of `IsOrthogonalFactorableWeakOVF`. -/
@[simp, grind =] theorem isOrthogonalFactorableWeakOVF_iff {A Ψ B Φ : ι → H →L[𝕜] H₀} :
    IsOrthogonalFactorableWeakOVF A Ψ B Φ ↔
      IsFactorableWeakOVF A Ψ ∧ IsFactorableWeakOVF B Φ ∧
        ovfFrameOp B Ψ = 0 ∧ ovfFrameOp A Φ = 0 := by rfl

/-- Symmetry of factorable weak OVF orthogonality. -/
theorem IsOrthogonalFactorableWeakOVF.symm {A Ψ B Φ : ι → H →L[𝕜] H₀}
    (h : IsOrthogonalFactorableWeakOVF A Ψ B Φ) : IsOrthogonalFactorableWeakOVF B Φ A Ψ :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Symmetry equivalence for `IsOrthogonalFactorableWeakOVF`. -/
theorem isOrthogonalFactorableWeakOVF_comm {A Ψ B Φ : ι → H →L[𝕜] H₀} :
    IsOrthogonalFactorableWeakOVF A Ψ B Φ ↔ IsOrthogonalFactorableWeakOVF B Φ A Ψ :=
  ⟨IsOrthogonalFactorableWeakOVF.symm, IsOrthogonalFactorableWeakOVF.symm⟩

/-- Every orthogonal pair of factorable weak OVFs on `ℕ` satisfies `IsOrthogonalWeakOVF`. -/
theorem IsOrthogonalFactorableWeakOVF.isOrthogonalWeakOVF {A Ψ B Φ : ℕ → H →L[𝕜] H₀}
    (h : IsOrthogonalFactorableWeakOVF A Ψ B Φ) : IsOrthogonalWeakOVF A Ψ B Φ := by
  obtain ⟨hAΨ, hBΦ, hBΨ, hAΦ⟩ := h
  obtain ⟨hA, hΨ, _⟩ := isFactorableWeakOVF_iff.mp hAΨ
  obtain ⟨hB, hΦ, _⟩ := isFactorableWeakOVF_iff.mp hBΦ
  refine ⟨hAΨ.isWeakOVF.1, hBΦ.isWeakOVF.1, ?_, ?_⟩
  · rw [← hBΨ]; exact hasSeqSOTSum_ovfFrameOp hB hΨ
  · rw [← hAΦ]; exact hasSeqSOTSum_ovfFrameOp hA hΦ

/-- Equivalence on `ℕ` between `IsOrthogonalFactorableWeakOVF` and `IsOrthogonalWeakOVF` for
factorable weak OVFs. -/
theorem isOrthogonalFactorableWeakOVF_iff_isOrthogonalWeakOVF {A Ψ B Φ : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ) (hBΦ : IsFactorableWeakOVF B Φ) :
    IsOrthogonalFactorableWeakOVF A Ψ B Φ ↔ IsOrthogonalWeakOVF A Ψ B Φ := by
  obtain ⟨hA, hΨ, _⟩ := isFactorableWeakOVF_iff.mp hAΨ
  obtain ⟨hB, hΦ, _⟩ := isFactorableWeakOVF_iff.mp hBΦ
  refine ⟨IsOrthogonalFactorableWeakOVF.isOrthogonalWeakOVF, fun horth ↦ ?_⟩
  obtain ⟨_, _, hsBΨ, hsAΦ⟩ := isOrthogonalWeakOVF_iff.mp horth
  exact ⟨hAΨ, hBΦ, (hasSeqSOTSum_ovfFrameOp hB hΨ).unique hsBΨ,
    (hasSeqSOTSum_ovfFrameOp hA hΦ).unique hsAΦ⟩

/-- On a nontrivial Hilbert space `H`, two similar factorable weak OVFs cannot be orthogonal. -/
theorem IsSimilarFactorableWeakOVF.not_isOrthogonalFactorableWeakOVF [Nontrivial H]
    {A Ψ B Φ : ι → H →L[𝕜] H₀} (h : IsSimilarFactorableWeakOVF A Ψ B Φ) :
    ¬ IsOrthogonalFactorableWeakOVF A Ψ B Φ :=
  fun horth ↦ h.ovfFrameOp_ne_zero.1 horth.2.2.1

/-- On a nontrivial Hilbert space `H`, two similar factorable weak OVFs on `ℕ` cannot be
sequentially orthogonal. -/
theorem IsSimilarFactorableWeakOVF.not_isOrthogonalWeakOVF [Nontrivial H]
    {A Ψ B Φ : ℕ → H →L[𝕜] H₀} (h : IsSimilarFactorableWeakOVF A Ψ B Φ) :
    ¬ IsOrthogonalWeakOVF A Ψ B Φ :=
  fun horth ↦ h.not_hasSeqSOTSum_zero.1 horth.2.2.1

end Orthogonality

/-! ### 4. Operator and Scalar Interpolation of Orthogonal Parseval OVFs -/

section Interpolation

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

private lemma hasSeqSOTSum_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {T₁ T₂ : ℕ → E →L[𝕜] F} {S₁ S₂ : E →L[𝕜] F}
    (h₁ : HasSeqSOTSum T₁ S₁) (h₂ : HasSeqSOTSum T₂ S₂) :
    HasSeqSOTSum (fun n ↦ T₁ n + T₂ n) (S₁ + S₂) := by
  rw [hasSeqSOTSum_iff] at h₁ h₂ ⊢
  exact fun x ↦ by simpa only [add_apply, Finset.sum_add_distrib] using (h₁ x).add (h₂ x)

private lemma smul_id_cdef_eq_id {c d e f : 𝕜} (hcdef : star c * e + star d * f = 1) :
    (c • ContinuousLinearMap.id 𝕜 H).adjoint.comp (e • ContinuousLinearMap.id 𝕜 H) +
      (d • ContinuousLinearMap.id 𝕜 H).adjoint.comp (f • ContinuousLinearMap.id 𝕜 H) =
      ContinuousLinearMap.id 𝕜 H := by
  have hadj : ∀ s : 𝕜, (s • ContinuousLinearMap.id 𝕜 H).adjoint =
      (star s) • ContinuousLinearMap.id 𝕜 H := fun s ↦ by
    rw [map_smulₛₗ ContinuousLinearMap.adjoint, adjoint_id]; rfl
  rw [hadj, hadj]; ext x
  simp only [add_apply, comp_apply, smul_apply, id_apply, smul_smul, ← add_smul, hcdef, one_smul]

omit [CompleteSpace H] in
/-- Pointwise sum of two g-Bessel families is g-Bessel, with additive `ovfAnalysis`. -/
theorem ovfAnalysis_add {A B : ι → H →L[𝕜] H₀} (hA : IsGBessel A) (hB : IsGBessel B) :
    IsGBessel (fun i ↦ A i + B i) ∧
      ovfAnalysis (fun i ↦ A i + B i) = ovfAnalysis A + ovfAnalysis B := by
  have hsum : ∀ h : H, HasSum (fun i : ι ↦ ovfEmbed 𝕜 i ((A i + B i) h))
      ((ovfAnalysis A + ovfAnalysis B) h) := fun h ↦ by
    simpa only [add_apply, map_add] using (hasSum_ovfAnalysis hA h).add (hasSum_ovfAnalysis hB h)
  exact ⟨exists_hasSum_ovfEmbed_iff_isGBessel.mp ⟨ovfAnalysis A + ovfAnalysis B, hsum⟩,
    (eq_ovfAnalysis_of_hasSum hsum).symm⟩

/-- Operator interpolation of orthogonal sequential Parseval weak OVFs under
`C^* E + D^* F = id`. -/
theorem IsParsevalWeakOVF.comp_add_of_isOrthogonalWeakOVF
    {A Ψ B Φ : ℕ → H →L[𝕜] H₀} {C D E F : H →L[𝕜] H}
    (hAΨ : IsParsevalWeakOVF A Ψ) (hBΦ : IsParsevalWeakOVF B Φ)
    (horth : IsOrthogonalWeakOVF A Ψ B Φ)
    (hCDEF : C.adjoint.comp E + D.adjoint.comp F = ContinuousLinearMap.id 𝕜 H) :
    IsParsevalWeakOVF (fun n ↦ (A n).comp C + (B n).comp D)
      (fun n ↦ (Ψ n).comp E + (Φ n).comp F) := by
  have hECFD : E.adjoint.comp C + F.adjoint.comp D = ContinuousLinearMap.id 𝕜 H := by
    simpa only [map_add, adjoint_comp, adjoint_adjoint, adjoint_id] using
      congrArg ContinuousLinearMap.adjoint hCDEF
  have hterm : (fun n : ℕ ↦ ((Ψ n).comp E + (Φ n).comp F).adjoint.comp
        ((A n).comp C + (B n).comp D)) =
      fun n ↦ (E.adjoint.comp (((Ψ n).adjoint.comp (A n)).comp C) +
          E.adjoint.comp (((Ψ n).adjoint.comp (B n)).comp D)) +
        (F.adjoint.comp (((Φ n).adjoint.comp (A n)).comp C) +
          F.adjoint.comp (((Φ n).adjoint.comp (B n)).comp D)) := by
    funext n; ext x; simp only [map_add, adjoint_comp, comp_apply, add_apply]; abel
  rw [isParsevalWeakOVF_iff, hterm]
  have hs1 := ((isParsevalWeakOVF_iff.mp hAΨ).comp_right C).comp_left E.adjoint
  have hs2 := (horth.2.2.1.comp_right D).comp_left E.adjoint
  have hs3 := (horth.2.2.2.comp_right C).comp_left F.adjoint
  have hs4 := ((isParsevalWeakOVF_iff.mp hBΦ).comp_right D).comp_left F.adjoint
  simpa only [id_comp, zero_comp, comp_zero, add_zero, zero_add, hECFD] using
    hasSeqSOTSum_add (hasSeqSOTSum_add hs1 hs2) (hasSeqSOTSum_add hs3 hs4)

/-- Scalar interpolation of orthogonal sequential Parseval weak OVFs under
`star c * e + star d * f = 1`. -/
theorem IsParsevalWeakOVF.smul_add_of_isOrthogonalWeakOVF
    {A Ψ B Φ : ℕ → H →L[𝕜] H₀} {c d e f : 𝕜}
    (hAΨ : IsParsevalWeakOVF A Ψ) (hBΦ : IsParsevalWeakOVF B Φ)
    (horth : IsOrthogonalWeakOVF A Ψ B Φ) (hcdef : star c * e + star d * f = 1) :
    IsParsevalWeakOVF (fun n ↦ c • A n + d • B n) (fun n ↦ e • Ψ n + f • Φ n) := by
  have hsmul : ∀ (s : 𝕜) (T : H →L[𝕜] H₀), s • T = T.comp (s • ContinuousLinearMap.id 𝕜 H) :=
    fun s T ↦ by ext x; simp
  simpa only [← hsmul] using
    hAΨ.comp_add_of_isOrthogonalWeakOVF hBΦ horth (smul_id_cdef_eq_id hcdef)

/-- General-index factorable Parseval operator interpolation under `C^* E + D^* F = id`. -/
theorem IsParsevalFactorableWeakOVF.comp_add_of_isOrthogonal
    {A Ψ B Φ : ι → H →L[𝕜] H₀} {C D E F : H →L[𝕜] H}
    (hAΨ : IsParsevalFactorableWeakOVF A Ψ) (hBΦ : IsParsevalFactorableWeakOVF B Φ)
    (horth : IsOrthogonalFactorableWeakOVF A Ψ B Φ)
    (hCDEF : C.adjoint.comp E + D.adjoint.comp F = ContinuousLinearMap.id 𝕜 H) :
    IsParsevalFactorableWeakOVF (fun i ↦ (A i).comp C + (B i).comp D)
      (fun i ↦ (Ψ i).comp E + (Φ i).comp F) := by
  obtain ⟨hA, hΨ, hSAΨ⟩ := isParsevalFactorableWeakOVF_iff.mp hAΨ
  obtain ⟨hB, hΦ, hSBΦ⟩ := isParsevalFactorableWeakOVF_iff.mp hBΦ
  have hECFD : E.adjoint.comp C + F.adjoint.comp D = ContinuousLinearMap.id 𝕜 H := by
    simpa only [map_add, adjoint_comp, adjoint_adjoint, adjoint_id] using
      congrArg ContinuousLinearMap.adjoint hCDEF
  obtain ⟨hAC_bess, hθAC⟩ := ovfAnalysis_comp hA C
  obtain ⟨hBD_bess, hθBD⟩ := ovfAnalysis_comp hB D
  obtain ⟨hΨE_bess, hθΨE⟩ := ovfAnalysis_comp hΨ E
  obtain ⟨hΦF_bess, hθΦF⟩ := ovfAnalysis_comp hΦ F
  obtain ⟨hAB_bess, hθAB⟩ := ovfAnalysis_add hAC_bess hBD_bess
  obtain ⟨hΨΦ_bess, hθΨΦ⟩ := ovfAnalysis_add hΨE_bess hΦF_bess
  refine isParsevalFactorableWeakOVF_iff.mpr ⟨hAB_bess, hΨΦ_bess, ?_⟩
  rw [ovfFrameOp_def, hθAB, hθΨΦ, hθAC, hθBD, hθΨE, hθΦF]; ext x
  simp only [map_add, adjoint_comp, comp_apply, add_apply, ← ovfFrameOp_apply, hSAΨ, hSBΦ,
    horth.2.2.1, horth.2.2.2, id_apply, zero_apply, map_zero, add_zero, zero_add]
  exact DFunLike.congr_fun hECFD x

/-- General-index factorable Parseval scalar interpolation under `star c * e + star d * f = 1`. -/
theorem IsParsevalFactorableWeakOVF.smul_add_of_isOrthogonal
    {A Ψ B Φ : ι → H →L[𝕜] H₀} {c d e f : 𝕜}
    (hAΨ : IsParsevalFactorableWeakOVF A Ψ) (hBΦ : IsParsevalFactorableWeakOVF B Φ)
    (horth : IsOrthogonalFactorableWeakOVF A Ψ B Φ) (hcdef : star c * e + star d * f = 1) :
    IsParsevalFactorableWeakOVF (fun i ↦ c • A i + d • B i) (fun i ↦ e • Ψ i + f • Φ i) := by
  have hsmul : ∀ (s : 𝕜) (T : H →L[𝕜] H₀), s • T = T.comp (s • ContinuousLinearMap.id 𝕜 H) :=
    fun s T ↦ by ext x; simp
  simpa only [← hsmul] using hAΨ.comp_add_of_isOrthogonal hBΦ horth (smul_id_cdef_eq_id hcdef)

end Interpolation

/-! ### 5. Hilbert Direct Sums of Orthogonal Weak and Factorable Weak OVFs -/

section DirectSum

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

omit [CompleteSpace H] [CompleteSpace H₀] in
/-- Direct-sum bounded linear operator `T₁ ⊕ T₂ : WithLp 2 (H × H) →L[𝕜] H₀` sending
`hg ↦ T₁ hg.fst + T₂ hg.snd`. -/
noncomputable def ovfDirectSumOp (T₁ T₂ : H →L[𝕜] H₀) : WithLp 2 (H × H) →L[𝕜] H₀ :=
  T₁.comp (WithLp.fstL 2 𝕜 H H) + T₂.comp (WithLp.sndL 2 𝕜 H H)

omit [CompleteSpace H] [CompleteSpace H₀] in
/-- Definitional equation for `ovfDirectSumOp`. -/
theorem ovfDirectSumOp_def (T₁ T₂ : H →L[𝕜] H₀) :
    ovfDirectSumOp T₁ T₂ = T₁.comp (WithLp.fstL 2 𝕜 H H) + T₂.comp (WithLp.sndL 2 𝕜 H H) := by rfl

omit [CompleteSpace H] [CompleteSpace H₀] in
/-- Pointwise evaluation `(ovfDirectSumOp T₁ T₂) hg = T₁ hg.fst + T₂ hg.snd`. -/
@[simp, grind =] theorem ovfDirectSumOp_apply (T₁ T₂ : H →L[𝕜] H₀) (hg : WithLp 2 (H × H)) :
    ovfDirectSumOp T₁ T₂ hg = T₁ hg.fst + T₂ hg.snd := by rfl

/-- Operator formula for `(ovfDirectSumOp Ψ₁ Ψ₂).adjoint` via `WithLp.inlL` and `WithLp.inrL`. -/
theorem adjoint_ovfDirectSumOp (Ψ₁ Ψ₂ : H →L[𝕜] H₀) :
    (ovfDirectSumOp Ψ₁ Ψ₂).adjoint =
      (WithLp.inlL 2 𝕜 H H).comp Ψ₁.adjoint + (WithLp.inrL 2 𝕜 H H).comp Ψ₂.adjoint := by
  rw [ovfDirectSumOp_def, map_add, adjoint_comp, adjoint_comp, WithLp.adjoint_fstL,
    WithLp.adjoint_sndL]

/-- Pointwise evaluation `(ovfDirectSumOp Ψ₁ Ψ₂).adjoint y = WithLp.toLp 2 (Ψ₁^* y, Ψ₂^* y)`. -/
@[simp, grind =] theorem adjoint_ovfDirectSumOp_apply (Ψ₁ Ψ₂ : H →L[𝕜] H₀) (y : H₀) :
    (ovfDirectSumOp Ψ₁ Ψ₂).adjoint y = WithLp.toLp 2 (Ψ₁.adjoint y, Ψ₂.adjoint y) := by
  rw [adjoint_ovfDirectSumOp, add_apply, comp_apply, comp_apply, WithLp.inlL_apply,
    WithLp.inrL_apply]
  exact WithLp.ofLp_injective 2 <| Prod.ext (add_zero _) (zero_add _)

/-- Block-matrix decomposition of `(Ψ₁ ⊕ Φ₁)^* (A₁ ⊕ B₁)` on `WithLp 2 (H × H)`. -/
theorem adjoint_ovfDirectSumOp_comp_ovfDirectSumOp (A₁ B₁ Ψ₁ Φ₁ : H →L[𝕜] H₀) :
    (ovfDirectSumOp Ψ₁ Φ₁).adjoint.comp (ovfDirectSumOp A₁ B₁) =
      ContinuousLinearMap.blockOp (Ψ₁.adjoint.comp A₁) (Ψ₁.adjoint.comp B₁)
        (Φ₁.adjoint.comp A₁) (Φ₁.adjoint.comp B₁) := by
  ext hg; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [map_add]

omit [CompleteSpace H] [CompleteSpace H₀] in
private lemma isUnit_diag_blockOp {S₁ S₂ : H →L[𝕜] H} (hu₁ : IsUnit S₁) (hu₂ : IsUnit S₂) :
    IsUnit (ContinuousLinearMap.blockOp S₁ (0 : H →L[𝕜] H) (0 : H →L[𝕜] H) S₂) := by
  refine ⟨⟨ContinuousLinearMap.blockOp S₁ 0 0 S₂,
    ContinuousLinearMap.blockOp (Ring.inverse S₁) 0 0 (Ring.inverse S₂), ?_, ?_⟩, rfl⟩
  · simp only [ContinuousLinearMap.blockOp_mul_blockOp, zero_comp, comp_zero, add_zero, zero_add]
    have h1 : S₁.comp (Ring.inverse S₁) = 1 := Ring.mul_inverse_cancel S₁ hu₁
    have h2 : S₂.comp (Ring.inverse S₂) = 1 := Ring.mul_inverse_cancel S₂ hu₂
    rw [h1, h2, ContinuousLinearMap.blockOp_one]
  · simp only [ContinuousLinearMap.blockOp_mul_blockOp, zero_comp, comp_zero, add_zero, zero_add]
    have h1 : (Ring.inverse S₁).comp S₁ = 1 := Ring.inverse_mul_cancel S₁ hu₁
    have h2 : (Ring.inverse S₂).comp S₂ = 1 := Ring.inverse_mul_cancel S₂ hu₂
    rw [h1, h2, ContinuousLinearMap.blockOp_one]

/-- Sequential SOT convergence of `∑ (Ψₙ ⊕ Φₙ)^* (Aₙ ⊕ Bₙ)` to `S_{A, Ψ} ⊕ S_{B, Φ}` for
orthogonal weak OVFs. -/
theorem IsOrthogonalWeakOVF.hasSeqSOTSum_ovfDirectSumOp {A Ψ B Φ : ℕ → H →L[𝕜] H₀}
    (horth : IsOrthogonalWeakOVF A Ψ B Φ) :
    HasSeqSOTSum (fun n ↦ (ovfDirectSumOp (Ψ n) (Φ n)).adjoint.comp (ovfDirectSumOp (A n) (B n)))
      (ContinuousLinearMap.blockOp (seqWeakOVFFrameOp A Ψ) 0 0 (seqWeakOVFFrameOp B Φ)) := by
  obtain ⟨hAΨ, hBΦ, hsBΨ, hsAΦ⟩ := horth
  have hterm : (fun n : ℕ ↦
        (ovfDirectSumOp (Ψ n) (Φ n)).adjoint.comp (ovfDirectSumOp (A n) (B n))) =
      fun n ↦ (WithLp.inlL 2 𝕜 H H).comp
          (((Ψ n).adjoint.comp (A n)).comp (WithLp.fstL 2 𝕜 H H) +
            ((Ψ n).adjoint.comp (B n)).comp (WithLp.sndL 2 𝕜 H H)) +
        (WithLp.inrL 2 𝕜 H H).comp
          (((Φ n).adjoint.comp (A n)).comp (WithLp.fstL 2 𝕜 H H) +
            ((Φ n).adjoint.comp (B n)).comp (WithLp.sndL 2 𝕜 H H)) := by
    funext n; rw [adjoint_ovfDirectSumOp_comp_ovfDirectSumOp, ContinuousLinearMap.blockOp_def]
  rw [hterm, ContinuousLinearMap.blockOp_def]
  exact hasSeqSOTSum_add
    ((hasSeqSOTSum_add (hAΨ.hasSeqSOTSum.comp_right (WithLp.fstL 2 𝕜 H H))
      (hsBΨ.comp_right (WithLp.sndL 2 𝕜 H H))).comp_left (WithLp.inlL 2 𝕜 H H))
    ((hasSeqSOTSum_add (hsAΦ.comp_right (WithLp.fstL 2 𝕜 H H))
      (hBΦ.hasSeqSOTSum.comp_right (WithLp.sndL 2 𝕜 H H))).comp_left (WithLp.inrL 2 𝕜 H H))

/-- Direct sum of two orthogonal sequential weak OVFs is a weak OVF on `WithLp 2 (H × H)` with
diagonal frame operator `hg ↦ WithLp.toLp 2 (S_{A, Ψ} hg.fst, S_{B, Φ} hg.snd)`. -/
theorem IsOrthogonalWeakOVF.isWeakOVF_ovfDirectSumOp {A Ψ B Φ : ℕ → H →L[𝕜] H₀}
    (horth : IsOrthogonalWeakOVF A Ψ B Φ) :
    IsWeakOVF (fun n ↦ ovfDirectSumOp (A n) (B n)) (fun n ↦ ovfDirectSumOp (Ψ n) (Φ n)) ∧
      seqWeakOVFFrameOp (fun n ↦ ovfDirectSumOp (A n) (B n))
        (fun n ↦ ovfDirectSumOp (Ψ n) (Φ n)) =
        ContinuousLinearMap.blockOp (seqWeakOVFFrameOp A Ψ) 0 0 (seqWeakOVFFrameOp B Φ) ∧
      ∀ hg : WithLp 2 (H × H),
        seqWeakOVFFrameOp (fun n ↦ ovfDirectSumOp (A n) (B n))
          (fun n ↦ ovfDirectSumOp (Ψ n) (Φ n)) hg =
          WithLp.toLp 2 (seqWeakOVFFrameOp A Ψ hg.fst, seqWeakOVFFrameOp B Φ hg.snd) := by
  have hs := horth.hasSeqSOTSum_ovfDirectSumOp
  have hu := isUnit_diag_blockOp
    horth.1.isUnit_seqWeakOVFFrameOp horth.2.1.isUnit_seqWeakOVFFrameOp
  have hS := (eq_seqWeakOVFFrameOp_of_hasSeqSOTSum hs).symm
  refine ⟨isWeakOVF_iff.mpr ⟨_, hu, hs⟩, hS, fun hg ↦ ?_⟩
  rw [hS]; simp only [ContinuousLinearMap.blockOp_apply, zero_apply, add_zero, zero_add]

/-- Direct sum of two orthogonal sequential Parseval weak OVFs is a Parseval weak OVF on
`WithLp 2 (H × H)`. -/
theorem IsParsevalWeakOVF.ovfDirectSumOp_of_isOrthogonalWeakOVF {A Ψ B Φ : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsParsevalWeakOVF A Ψ) (hBΦ : IsParsevalWeakOVF B Φ)
    (horth : IsOrthogonalWeakOVF A Ψ B Φ) :
    IsParsevalWeakOVF (fun n ↦ ovfDirectSumOp (A n) (B n))
      (fun n ↦ ovfDirectSumOp (Ψ n) (Φ n)) := by
  have hs := horth.hasSeqSOTSum_ovfDirectSumOp
  rw [hAΨ.seqWeakOVFFrameOp_eq_id, hBΦ.seqWeakOVFFrameOp_eq_id,
    ContinuousLinearMap.blockOp_id] at hs
  exact isParsevalWeakOVF_iff.mpr hs

omit [CompleteSpace H] in
/-- `ovfDirectSumOp` preserves g-Bessel families and decomposes `ovfAnalysis` via `fstL` and
`sndL`. -/
theorem ovfAnalysis_ovfDirectSumOp {A B : ι → H →L[𝕜] H₀}
    (hA : IsGBessel A) (hB : IsGBessel B) :
    IsGBessel (fun i ↦ ovfDirectSumOp (A i) (B i)) ∧
      ovfAnalysis (fun i ↦ ovfDirectSumOp (A i) (B i)) =
        (ovfAnalysis A).comp (WithLp.fstL 2 𝕜 H H) +
          (ovfAnalysis B).comp (WithLp.sndL 2 𝕜 H H) := by
  obtain ⟨hA_fst, hθA⟩ := ovfAnalysis_comp hA (WithLp.fstL 2 𝕜 H H)
  obtain ⟨hB_snd, hθB⟩ := ovfAnalysis_comp hB (WithLp.sndL 2 𝕜 H H)
  obtain ⟨hsum, hθsum⟩ := ovfAnalysis_add hA_fst hB_snd
  have heq : (fun i : ι ↦ ovfDirectSumOp (A i) (B i)) =
      fun i ↦ (A i).comp (WithLp.fstL 2 𝕜 H H) + (B i).comp (WithLp.sndL 2 𝕜 H H) := rfl
  exact ⟨heq ▸ hsum, by rw [heq, hθsum, hθA, hθB]⟩

/-- Direct sum of two orthogonal factorable weak OVFs on `ι` is a factorable weak OVF on
`WithLp 2 (H × H)` with diagonal `ovfFrameOp`. -/
theorem IsOrthogonalFactorableWeakOVF.isFactorableWeakOVF_ovfDirectSumOp
    {A Ψ B Φ : ι → H →L[𝕜] H₀} (horth : IsOrthogonalFactorableWeakOVF A Ψ B Φ) :
    IsFactorableWeakOVF (fun i ↦ ovfDirectSumOp (A i) (B i))
      (fun i ↦ ovfDirectSumOp (Ψ i) (Φ i)) ∧
      ovfFrameOp (fun i ↦ ovfDirectSumOp (A i) (B i))
        (fun i ↦ ovfDirectSumOp (Ψ i) (Φ i)) =
        ContinuousLinearMap.blockOp (ovfFrameOp A Ψ) 0 0 (ovfFrameOp B Φ) := by
  obtain ⟨hAΨ, hBΦ, hBΨ, hAΦ⟩ := horth
  obtain ⟨hA, hΨ, huAΨ⟩ := isFactorableWeakOVF_iff.mp hAΨ
  obtain ⟨hB, hΦ, huBΦ⟩ := isFactorableWeakOVF_iff.mp hBΦ
  obtain ⟨hAB_bess, hθAB⟩ := ovfAnalysis_ovfDirectSumOp hA hB
  obtain ⟨hΨΦ_bess, hθΨΦ⟩ := ovfAnalysis_ovfDirectSumOp hΨ hΦ
  have hS : ovfFrameOp (fun i ↦ ovfDirectSumOp (A i) (B i))
      (fun i ↦ ovfDirectSumOp (Ψ i) (Φ i)) =
      ContinuousLinearMap.blockOp (ovfFrameOp A Ψ) 0 0 (ovfFrameOp B Φ) := by
    rw [ovfFrameOp_def, hθAB, hθΨΦ, map_add, adjoint_comp, adjoint_comp,
      WithLp.adjoint_fstL, WithLp.adjoint_sndL]
    ext hg
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [← ovfFrameOp_apply, hBΨ, hAΦ]
  exact ⟨isFactorableWeakOVF_iff.mpr ⟨hAB_bess, hΨΦ_bess, hS ▸ isUnit_diag_blockOp huAΨ huBΦ⟩, hS⟩

/-- Direct sum of two orthogonal Parseval factorable weak OVFs on `ι` is a Parseval factorable
weak OVF on `WithLp 2 (H × H)`. -/
theorem IsParsevalFactorableWeakOVF.ovfDirectSumOp_of_isOrthogonal
    {A Ψ B Φ : ι → H →L[𝕜] H₀}
    (hAΨ : IsParsevalFactorableWeakOVF A Ψ) (hBΦ : IsParsevalFactorableWeakOVF B Φ)
    (horth : IsOrthogonalFactorableWeakOVF A Ψ B Φ) :
    IsParsevalFactorableWeakOVF (fun i ↦ ovfDirectSumOp (A i) (B i))
      (fun i ↦ ovfDirectSumOp (Ψ i) (Φ i)) := by
  obtain ⟨hfac, hS⟩ := horth.isFactorableWeakOVF_ovfDirectSumOp
  obtain ⟨hAB, hΨΦ, _⟩ := isFactorableWeakOVF_iff.mp hfac
  rw [(isParsevalFactorableWeakOVF_iff.mp hAΨ).2.2, (isParsevalFactorableWeakOVF_iff.mp hBΦ).2.2,
    ContinuousLinearMap.blockOp_id] at hS
  exact isParsevalFactorableWeakOVF_iff.mpr ⟨hAB, hΨΦ, hS⟩

end DirectSum

/-! ### 6. Infinite-Dimensional Intended-Domain Witness on `ℓ²(ℕ, ℂ)` -/

section InfiniteDimWitness

/-- Even-index coordinate-extraction sequence on `lp (fun _ : ℕ ↦ ℂ) 2`:
`A_{2k} x = x_k` and `A_{2k+1} = 0`. -/
noncomputable def dualOrthWitnessA (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
  if n % 2 = 0 then scalarGFamily ℂ (l2BasisVec ℂ (ι := ℕ)) (n / 2) else 0

/-- Odd-index coordinate-extraction sequence on `lp (fun _ : ℕ ↦ ℂ) 2`:
`B_{2k} = 0` and `B_{2k+1} x = x_k`. -/
noncomputable def dualOrthWitnessB (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
  if n % 2 = 1 then scalarGFamily ℂ (l2BasisVec ℂ (ι := ℕ)) (n / 2) else 0

private lemma isParsevalFactorable_of_reindexed_basis
    {F : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ} {f : ℕ → ℕ} (hf : Function.Injective f)
    (hF_on : ∀ k : ℕ, F (f k) = scalarGFamily ℂ (l2BasisVec ℂ (ι := ℕ)) k)
    (hF_off : ∀ n : ℕ, n ∉ Set.range f → F n = 0) :
    IsParsevalFactorableWeakOVF F F := by
  have hBess : IsGBessel F := by
    rw [isGBessel_iff]; refine ⟨1, isGBesselWithBound_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩⟩
    have hx_norm : HasSum (fun k : ℕ ↦ ‖x k‖ ^ 2) (‖x‖ ^ 2) := by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hn := lp.hasSum_norm (p := 2) (by rw [h2]; positivity) x
      rw [h2] at hn; simpa only [Real.rpow_two] using hn
    have hcomp : (fun n : ℕ ↦ ‖F n x‖ ^ 2) ∘ f = fun k : ℕ ↦ ‖x k‖ ^ 2 := by
      funext k; simp [Function.comp_apply, hF_on k, scalarGFamily_apply, inner_l2BasisVec_left]
    have hout : ∀ n : ℕ, n ∉ Set.range f → ‖F n x‖ ^ 2 = 0 := fun n hn ↦ by simp [hF_off n hn]
    have hsum := (hf.hasSum_iff hout).mp (hcomp ▸ hx_norm)
    exact ⟨hsum.summable, by rw [hsum.tsum_eq, one_mul]⟩
  have hsot : HasSeqSOTSum (fun n ↦ (F n).adjoint.comp (F n))
      (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [hasSeqSOTSum_iff]; intro x
    have hsingle : HasSum (fun k : ℕ ↦ lp.single 2 k (x k)) x :=
      lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top x
    have hcomp : (fun n : ℕ ↦ ((F n).adjoint.comp (F n)) x) ∘ f =
        fun k : ℕ ↦ lp.single 2 k (x k) := by
      funext k
      rw [Function.comp_apply, comp_apply, hF_on k, scalarGFamily_apply,
        adjoint_scalarGFamily_apply, inner_l2BasisVec_left, l2BasisVec_eq_single,
        ← lp.single_smul, smul_eq_mul, mul_one]
    have hout : ∀ n : ℕ, n ∉ Set.range f → ((F n).adjoint.comp (F n)) x = 0 :=
      fun n hn ↦ by simp [hF_off n hn]
    exact ((hf.hasSum_iff hout).mp (hcomp ▸ hsingle)).tendsto_sum_nat
  exact isParsevalFactorableWeakOVF_iff.mpr ⟨hBess, hBess,
    (hasSeqSOTSum_ovfFrameOp hBess hBess).unique hsot⟩

/-- Joint intended-domain non-vacuity witness on the infinite-dimensional Hilbert space
`lp (fun _ : ℕ ↦ ℂ) 2`: `(dualOrthWitnessA, dualOrthWitnessA)` and
`(dualOrthWitnessB, dualOrthWitnessB)` are orthogonal Parseval factorable weak OVFs, setting
`U = ovfAnalysis dualOrthWitnessB` and `V = 0` in the Li dual parameterization produces a genuine
non-canonical dual `(A + B, A)` distinct from `canonicalDualWeakOVFA A A`, and both Parseval
scalar interpolation and the Parseval `WithLp 2` direct sum apply simultaneously. -/
theorem dualOrthWitness_infinite_dim_nonvacuity :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      IsParsevalFactorableWeakOVF dualOrthWitnessA dualOrthWitnessA ∧
      IsParsevalFactorableWeakOVF dualOrthWitnessB dualOrthWitnessB ∧
      IsOrthogonalFactorableWeakOVF dualOrthWitnessA dualOrthWitnessA
        dualOrthWitnessB dualOrthWitnessB ∧
      IsOrthogonalWeakOVF dualOrthWitnessA dualOrthWitnessA dualOrthWitnessB dualOrthWitnessB ∧
      IsDualFactorableWeakOVF dualOrthWitnessA dualOrthWitnessA
        (fun n ↦ dualOrthWitnessA n + dualOrthWitnessB n) dualOrthWitnessA ∧
      IsDualWeakOVF dualOrthWitnessA dualOrthWitnessA
        (fun n ↦ dualOrthWitnessA n + dualOrthWitnessB n) dualOrthWitnessA ∧
      (fun n ↦ dualOrthWitnessA n + dualOrthWitnessB n) ≠
        canonicalDualWeakOVFA dualOrthWitnessA dualOrthWitnessA ∧
      IsParsevalFactorableWeakOVF
        (fun n ↦ (2⁻¹ : ℂ) • dualOrthWitnessA n + (2⁻¹ : ℂ) • dualOrthWitnessB n)
        (fun n ↦ dualOrthWitnessA n + dualOrthWitnessB n) ∧
      IsParsevalFactorableWeakOVF
        (fun n ↦ ovfDirectSumOp (dualOrthWitnessA n) (dualOrthWitnessB n))
        (fun n ↦ ovfDirectSumOp (dualOrthWitnessA n) (dualOrthWitnessB n)) := by
  have hinf : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦
    Infinite.not_finite
      (orthonormal_l2BasisVec ℂ (ι := ℕ)).linearIndependent.finite_of_isNoetherian
  have hpA : IsParsevalFactorableWeakOVF dualOrthWitnessA dualOrthWitnessA :=
    isParsevalFactorable_of_reindexed_basis (f := fun k ↦ 2 * k)
      (fun a b h ↦ by dsimp only at h; omega)
      (fun k ↦ by simp [dualOrthWitnessA, show (2 * k) % 2 = 0 by omega,
        show (2 * k) / 2 = k by omega])
      (fun n hn ↦ by simp [dualOrthWitnessA,
        show n % 2 ≠ 0 from fun hev ↦ hn ⟨n / 2, by dsimp only; omega⟩])
  have hpB : IsParsevalFactorableWeakOVF dualOrthWitnessB dualOrthWitnessB :=
    isParsevalFactorable_of_reindexed_basis (f := fun k ↦ 2 * k + 1)
      (fun a b h ↦ by dsimp only at h; omega)
      (fun k ↦ by simp [dualOrthWitnessB, show (2 * k + 1) % 2 = 1 by omega,
        show (2 * k + 1) / 2 = k by omega])
      (fun n hn ↦ by simp [dualOrthWitnessB,
        show n % 2 ≠ 1 from fun hodd ↦ hn ⟨n / 2, by dsimp only; omega⟩])
  have hsot_zero : HasSeqSOTSum
      (fun _ : ℕ ↦ (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) 0 :=
    hasSeqSOTSum_iff.mpr fun x ↦ by simp
  have hsotAB : HasSeqSOTSum
      (fun n ↦ (dualOrthWitnessA n).adjoint.comp (dualOrthWitnessB n)) 0 := by
    have h0 : (fun n : ℕ ↦ (dualOrthWitnessA n).adjoint.comp (dualOrthWitnessB n)) =
        fun _ ↦ 0 := by
      funext n; by_cases h : n % 2 = 0
      · have h1 : n % 2 ≠ 1 := by omega
        rw [dualOrthWitnessB, ite_eq_right_iff.mpr fun heq ↦ (h1 heq).elim, comp_zero]
      · rw [dualOrthWitnessA, ite_eq_right_iff.mpr fun heq ↦ (h heq).elim, map_zero, zero_comp]
    rwa [h0]
  have hsotBA : HasSeqSOTSum
      (fun n ↦ (dualOrthWitnessB n).adjoint.comp (dualOrthWitnessA n)) 0 := by
    have h0 : (fun n : ℕ ↦ (dualOrthWitnessB n).adjoint.comp (dualOrthWitnessA n)) =
        fun _ ↦ 0 := by
      funext n; by_cases h : n % 2 = 0
      · have h1 : n % 2 ≠ 1 := by omega
        rw [dualOrthWitnessB, ite_eq_right_iff.mpr fun heq ↦ (h1 heq).elim, map_zero, zero_comp]
      · rw [dualOrthWitnessA, ite_eq_right_iff.mpr fun heq ↦ (h heq).elim, comp_zero]
    rwa [h0]
  have horth_weak : IsOrthogonalWeakOVF dualOrthWitnessA dualOrthWitnessA
      dualOrthWitnessB dualOrthWitnessB :=
    ⟨hpA.isParsevalWeakOVF.isWeakOVF, hpB.isParsevalWeakOVF.isWeakOVF, hsotAB, hsotBA⟩
  have horth_fac : IsOrthogonalFactorableWeakOVF dualOrthWitnessA dualOrthWitnessA
      dualOrthWitnessB dualOrthWitnessB :=
    (isOrthogonalFactorableWeakOVF_iff_isOrthogonalWeakOVF
      hpA.isFactorableWeakOVF hpB.isFactorableWeakOVF).mpr horth_weak
  have hS_inv : Ring.inverse (ovfFrameOp dualOrthWitnessA dualOrthWitnessA) =
      ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [(isParsevalFactorableWeakOVF_iff.mp hpA).2.2, ← one_def, Ring.inverse_one, one_def]
  have hdual_noncan : IsDualFactorableWeakOVF dualOrthWitnessA dualOrthWitnessA
      (fun n ↦ dualOrthWitnessA n + dualOrthWitnessB n) dualOrthWitnessA := by
    rw [hpA.isFactorableWeakOVF.isDualFactorableWeakOVF_iff_exists_param]
    refine ⟨ovfAnalysis dualOrthWitnessB, 0, ?_, fun n ↦ ⟨?_, ?_⟩⟩
    · rw [hS_inv, zero_comp, zero_comp, add_zero, sub_zero]; exact isUnit_one
    · have hBA : (ovfAnalysis dualOrthWitnessA).adjoint.comp (ovfAnalysis dualOrthWitnessB) =
          0 := by
        rw [← ovfFrameOp_def, horth_fac.2.2.1]
      rw [hS_inv, comp_id,
        adjoint_ovfEmbed_comp_ovfAnalysis (isParsevalFactorableWeakOVF_iff.mp hpB).1 n,
        hBA, comp_zero, comp_zero, sub_zero]
    · rw [hS_inv, adjoint_id, comp_id, map_zero, comp_zero, comp_zero, comp_zero, comp_zero,
        add_zero, sub_zero]
  have hneq_can : (fun n ↦ dualOrthWitnessA n + dualOrthWitnessB n) ≠
      canonicalDualWeakOVFA dualOrthWitnessA dualOrthWitnessA := by
    intro heq
    have hev := DFunLike.congr_fun (congrFun heq 1) (l2BasisVec ℂ (0 : ℕ))
    rw [add_apply, canonicalDualWeakOVFA_apply, hpA.isParsevalWeakOVF.seqWeakOVFFrameOp_eq_id,
      ← one_def, Ring.inverse_one, one_def, id_apply] at hev
    simp only [dualOrthWitnessA, dualOrthWitnessB, Nat.one_mod, one_ne_zero, ↓reduceIte,
      zero_apply, zero_add] at hev
    have hdiv : (1 : ℕ) / 2 = 0 := by decide
    rw [hdiv, scalarGFamily_apply, inner_l2BasisVec_left, l2BasisVec_apply_self] at hev
    exact one_ne_zero hev
  have hscalar : star (2⁻¹ : ℂ) * (1 : ℂ) + star (2⁻¹ : ℂ) * (1 : ℂ) = 1 := by norm_num
  have hinterp : IsParsevalFactorableWeakOVF
      (fun n ↦ (2⁻¹ : ℂ) • dualOrthWitnessA n + (2⁻¹ : ℂ) • dualOrthWitnessB n)
      (fun n ↦ dualOrthWitnessA n + dualOrthWitnessB n) := by
    simpa only [one_smul] using hpA.smul_add_of_isOrthogonal hpB horth_fac hscalar
  exact ⟨hinf, hpA, hpB, horth_fac, horth_weak, hdual_noncan, hdual_noncan.isDualWeakOVF,
    hneq_can, hinterp, hpA.ovfDirectSumOp_of_isOrthogonal hpB horth_fac⟩

end InfiniteDimWitness

end Papers.arxiv_2011_05875
