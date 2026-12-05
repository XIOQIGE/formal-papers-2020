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
import PaperLib.Analysis.NormedSpace.CasazzaChristensen

/-!
# Perturbations of Factorable Weak Operator-Valued Frames

Complete formalization of Section 6 (*Perturbations*) of `arXiv:2011.05875v1`
(*Factorable Weak Operator-Valued Frames* by K. Mahesh Krishna and P. Sam Johnson):
the Casazza–Christensen–Kalton perturbation theorem for bounded invertible operators between Banach
spaces, the three-parameter finite-partial-sum perturbation theorem for factorable weak OVFs, its
quadratic operator-norm `ℓ²` corollary, the mixed quadratic/weighted-norm perturbation theorem, and
a genuine infinite-dimensional intended-domain witness on `lp (fun _ : ℕ ↦ ℂ) 2` verifying all
three perturbation criteria simultaneously.

## Main declarations

- Banach-space operator perturbation interface:
  `casazza_christensen_isInvertible`, `casazza_christensen_isInvertible_of_nontrivial`.
- Three-parameter factorable weak OVF perturbation:
  `forall_ge_one_sum_sub_le_iff`, `forall_sum_sub_le_rpow_iff`,
  `isFactorableWeakOVF_of_sum_sub_le`, `isWeakOVFWithBounds_of_sum_sub_le`.
- Quadratic operator-norm `ℓ²` perturbation corollary:
  `isFactorableWeakOVF_of_tsum_norm_sub_sq_mul_lt`,
  `isWeakOVFWithBounds_of_tsum_norm_sub_sq_lt`.
- Mixed quadratic and weighted-norm perturbation:
  `isFactorableWeakOVF_of_tsum_norm_sub_mul_lt`,
  `isWeakOVFWithBounds_of_tsum_norm_sub_mul_lt`.
- Infinite-dimensional intended-domain witness:
  `perturbWitnessA`, `perturbWitnessA_def`, `perturbWitnessA_apply`,
  `perturbWitnessB`, `perturbWitnessB_def`, `perturbWitnessB_apply`,
  `perturbWitness_infinite_dim_satisfaction`.

## Source correspondence

From `FACTORABLE.tex` Section 6:

- Theorem 6.1: `casazza_christensen_isInvertible`,
  `casazza_christensen_isInvertible_of_nontrivial` (via
  `PaperLib.Analysis.NormedSpace.CasazzaChristensen`).
- Theorem 6.2 (lines 964–1013):
  `forall_ge_one_sum_sub_le_iff`, `forall_sum_sub_le_rpow_iff`,
  `isFactorableWeakOVF_of_sum_sub_le`, `isWeakOVFWithBounds_of_sum_sub_le`.
- Corollary 6.3 (lines 1014–1022):
  `isFactorableWeakOVF_of_tsum_norm_sub_sq_mul_lt`,
  `isWeakOVFWithBounds_of_tsum_norm_sub_sq_lt`.
- Theorem 6.4:
  `isFactorableWeakOVF_of_tsum_norm_sub_mul_lt`,
  `isWeakOVFWithBounds_of_tsum_norm_sub_mul_lt`.
-/

public section

namespace Papers.arxiv_2011_05875

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

/-! ### 1. Banach-Space Operator Perturbation Interface (`\label{cc1}`) -/

section BanachPerturbationInterface

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- Unconditional Banach-space Casazza–Christensen–Kalton perturbation interface: if
`U : X →L[𝕜] Y` is bounded invertible (`U.IsInvertible`) and `V : X →L[𝕜] Y` satisfies
`‖U x - V x‖ ≤ α * ‖U x‖ + β * ‖V x‖` for all `x : X` with `α, β ∈ [0, 1)`, then `V` is bounded
invertible with explicit two-sided forward and division-free inverse norm bounds. -/
theorem casazza_christensen_isInvertible {U V : X →L[𝕜] Y} (hU : U.IsInvertible)
    {α β : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hUV : ∀ x : X, ‖U x - V x‖ ≤ α * ‖U x‖ + β * ‖V x‖) :
    V.IsInvertible ∧
      (∀ x : X, ((1 - α) / (1 + β)) * ‖U x‖ ≤ ‖V x‖ ∧ ‖V x‖ ≤ ((1 + α) / (1 - β)) * ‖U x‖) ∧
      (∀ y : Y, ((1 - β) / (1 + α)) * ‖y‖ ≤ ‖U‖ * ‖V.inverse y‖ ∧
        ‖V.inverse y‖ ≤ ((1 + β) / (1 - α)) * ‖U.inverse‖ * ‖y‖) := by
  obtain ⟨S, rfl⟩ := hU
  have hSM : ∀ x : X, ‖((S : X →L[𝕜] Y) - V) x‖ ≤ α * ‖S x‖ + β * ‖V x‖ := fun x ↦ by
    simpa only [sub_apply, ContinuousLinearEquiv.coe_coe] using hUV x
  let eV : X ≃L[𝕜] Y := S.ofNormSubLe V hα₁ hβ₀ hβ₁ hSM
  have heV : (eV : X →L[𝕜] Y) = V := S.toContinuousLinearMap_ofNormSubLe V hα₁ hβ₀ hβ₁ hSM
  have hVinv : V.inverse = (eV.symm : Y →L[𝕜] X) := by
    rw [← heV, ContinuousLinearMap.inverse_equiv]
  have hSinv : ((S : X →L[𝕜] Y)).inverse = (S.symm : Y →L[𝕜] X) :=
    ContinuousLinearMap.inverse_equiv S
  refine ⟨⟨eV, heV⟩, fun x ↦ ⟨?_, ?_⟩, fun y ↦ ⟨?_, ?_⟩⟩
  · have hlow := S.le_norm_comp_symm_of_norm_sub_le V hβ₀ hSM (S x)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hlow
  · have hupp := S.norm_comp_symm_le_of_norm_sub_le V hβ₁ hSM (S x)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hupp
  · have hlow := S.le_norm_comp_ofNormSubLe_symm V hα₀ hα₁ hβ₀ hβ₁ hSM y
    have happ : (((S : X →L[𝕜] Y).comp (eV.symm : Y →L[𝕜] X)) y) =
        (S : X →L[𝕜] Y) (V.inverse y) := by
      rw [hVinv, ContinuousLinearMap.comp_apply]
    exact (hlow.trans_eq (congrArg norm happ)).trans ((S : X →L[𝕜] Y).le_opNorm (V.inverse y))
  · have hupp := S.norm_comp_ofNormSubLe_symm_le V hα₁ hβ₀ hβ₁ hSM y
    have hdecomp : V.inverse y =
        ((S : X →L[𝕜] Y)).inverse (((S : X →L[𝕜] Y).comp (eV.symm : Y →L[𝕜] X)) y) := by
      rw [hVinv, hSinv, ContinuousLinearMap.comp_apply]
      change eV.symm y = S.symm (S (eV.symm y))
      exact (S.symm_apply_apply (eV.symm y)).symm
    calc ‖V.inverse y‖
        = ‖((S : X →L[𝕜] Y)).inverse (((S : X →L[𝕜] Y).comp (eV.symm : Y →L[𝕜] X)) y)‖ :=
          congrArg norm hdecomp
      _ ≤ ‖((S : X →L[𝕜] Y)).inverse‖ * ‖((S : X →L[𝕜] Y).comp (eV.symm : Y →L[𝕜] X)) y‖ :=
          ((S : X →L[𝕜] Y)).inverse.le_opNorm _
      _ ≤ ‖((S : X →L[𝕜] Y)).inverse‖ * (((1 + β) / (1 - α)) * ‖y‖) :=
          mul_le_mul_of_nonneg_left hupp (norm_nonneg _)
      _ = ((1 + β) / (1 - α)) * ‖((S : X →L[𝕜] Y)).inverse‖ * ‖y‖ := by ring

/-- Banach-space Casazza–Christensen–Kalton perturbation interface on nontrivial spaces
(`[Nontrivial X]`, so `0 < ‖U‖`), giving the exact `1 / ‖U‖` lower bound on `‖V.inverse y‖`. -/
theorem casazza_christensen_isInvertible_of_nontrivial [Nontrivial X]
    {U V : X →L[𝕜] Y} (hU : U.IsInvertible)
    {α β : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hUV : ∀ x : X, ‖U x - V x‖ ≤ α * ‖U x‖ + β * ‖V x‖) :
    V.IsInvertible ∧
      (∀ x : X, ((1 - α) / (1 + β)) * ‖U x‖ ≤ ‖V x‖ ∧ ‖V x‖ ≤ ((1 + α) / (1 - β)) * ‖U x‖) ∧
      (∀ y : Y, ((1 - β) / (1 + α)) * (1 / ‖U‖) * ‖y‖ ≤ ‖V.inverse y‖ ∧
        ‖V.inverse y‖ ≤ ((1 + β) / (1 - α)) * ‖U.inverse‖ * ‖y‖) := by
  obtain ⟨hV, hfwd, hrev⟩ := casazza_christensen_isInvertible hU hα₀ hα₁ hβ₀ hβ₁ hUV
  have hU_pos : 0 < ‖U‖ := by
    refine lt_of_le_of_ne (norm_nonneg U) (Ne.symm fun h0 ↦ ?_)
    rw [ContinuousLinearMap.opNorm_zero_iff] at h0
    obtain ⟨S, hSU⟩ := hU
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have hx0 : S x = S 0 := by
      rw [map_zero]
      exact DFunLike.congr_fun (hSU.trans h0) x
    exact hx (S.injective hx0)
  refine ⟨hV, hfwd, fun y ↦ ⟨?_, (hrev y).2⟩⟩
  have hmul : (((1 - β) / (1 + α)) * (1 / ‖U‖) * ‖y‖) * ‖U‖ ≤ ‖V.inverse y‖ * ‖U‖ := by
    calc (((1 - β) / (1 + α)) * (1 / ‖U‖) * ‖y‖) * ‖U‖
        = ((1 - β) / (1 + α)) * ‖y‖ * ((1 / ‖U‖) * ‖U‖) := by ring
      _ = ((1 - β) / (1 + α)) * ‖y‖ := by rw [one_div_mul_cancel hU_pos.ne', mul_one]
      _ ≤ ‖U‖ * ‖V.inverse y‖ := (hrev y).1
      _ = ‖V.inverse y‖ * ‖U‖ := mul_comm _ _
  exact le_of_mul_le_mul_right hmul hU_pos

end BanachPerturbationInterface

/-! ### 2. Three-Parameter Perturbation of Factorable Weak OVFs (`\label{PERTURBATION RESULT 1}`) -/

section FactorablePerturbations

variable {𝕜 H H₀ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]

private lemma ringInverse_mul_of_isUnit {R : Type*} [Ring R] {a b : R}
    (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse b * Ring.inverse a := by
  obtain ⟨ua, ha_eq⟩ := ha
  obtain ⟨ub, hb_eq⟩ := hb
  rw [← ha_eq, ← hb_eq, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
    mul_inv_rev, Units.val_mul]

omit [CompleteSpace H] in
private lemma opNorm_pos_of_isUnit_clm [Nontrivial H] {T : H →L[𝕜] H} (hT : IsUnit T) :
    0 < ‖T‖ := by
  refine lt_of_le_of_ne (norm_nonneg T) (Ne.symm fun h0 ↦ ?_)
  rw [ContinuousLinearMap.opNorm_zero_iff] at h0
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h1 := apply_ringInverse_apply hT x
  simp [h0] at h1
  exact hx h1.symm

private lemma opNorm_ovfAnalysis_pos_of_isFactorableWeakOVF [Nontrivial H]
    {A Ψ : ℕ → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    0 < ‖Ring.inverse (ovfFrameOp A Ψ).adjoint‖ ∧ 0 < ‖ovfAnalysis A‖ ∧ 0 < ‖ovfAnalysis Ψ‖ := by
  have hu := (isFactorableWeakOVF_iff.mp h).2.2
  have hS_pos : 0 < ‖ovfFrameOp A Ψ‖ := opNorm_pos_of_isUnit_clm hu
  have huSA_adj : IsUnit (ovfFrameOp A Ψ).adjoint := (ContinuousLinearMap.isUnit_adjoint_iff).mpr hu
  refine ⟨opNorm_pos_of_isUnit_clm huSA_adj.ringInverse,
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun hA0 ↦ ?_),
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun hΨ0 ↦ ?_)⟩
  · rw [ContinuousLinearMap.opNorm_zero_iff] at hA0
    exact hS_pos.ne' (by simp [ovfFrameOp_def, hA0])
  · rw [ContinuousLinearMap.opNorm_zero_iff] at hΨ0
    exact hS_pos.ne' (by simp [ovfFrameOp_def, hΨ0])

private lemma opNorm_ovfAnalysis_comp_ringInverse_adjoint_pos [Nontrivial H]
    {A Ψ : ℕ → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    0 < ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖ := by
  have hu : IsUnit (ovfFrameOp A Ψ).adjoint :=
    (ContinuousLinearMap.isUnit_adjoint_iff).mpr (isFactorableWeakOVF_iff.mp h).2.2
  refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ ?_)
  rw [ContinuousLinearMap.opNorm_zero_iff] at h0
  have hid : (ovfAnalysis A).adjoint.comp
      ((ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)) =
      ContinuousLinearMap.id 𝕜 H := by
    rw [← ContinuousLinearMap.comp_assoc, ← ovfFrameOp_def, ← adjoint_ovfFrameOp]
    exact Ring.mul_inverse_cancel _ hu
  rw [h0, comp_zero] at hid
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact hx (congr_arg (fun T : H →L[𝕜] H ↦ T x) hid).symm

private lemma isWeakOVFWithBounds_of_inv_and_opNorm_le {B Ψ : ℕ → H →L[𝕜] H₀}
    (hBΨ : IsFactorableWeakOVF B Ψ) {num den b : ℝ} (hnum_pos : 0 < num) (hden_pos : 0 < den)
    (hb_pos : 0 < b) (hinv_le : ‖Ring.inverse (ovfFrameOp B Ψ)‖ ≤ den / num)
    (hop_le : ‖ovfFrameOp B Ψ‖ ≤ b) :
    IsWeakOVFWithBounds B Ψ (num / den) b := by
  obtain ⟨hwBΨ, hseq_eq⟩ := hBΨ.isWeakOVF
  refine isWeakOVFWithBounds_iff.mpr ⟨hwBΨ,
    isWeakOVFLowerBound_iff.mpr ⟨div_pos hnum_pos hden_pos, fun x ↦ ?_⟩,
    isWeakOVFUpperBound_iff.mpr ⟨hb_pos, fun x ↦ ?_⟩⟩
  · rw [hseq_eq, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hlow := norm_le_norm_ringInverse_mul_norm_apply (isFactorableWeakOVF_iff.mp hBΨ).2.2 x
    have hmul : ‖x‖ ≤ (den / num) * ‖ovfFrameOp B Ψ x‖ :=
      hlow.trans (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _))
    have hmul' := (le_div_iff₀ hnum_pos).mp (by simpa only [div_mul_eq_mul_div] using hmul)
    linarith only [hmul']
  · rw [hseq_eq]
    exact ((ovfFrameOp B Ψ).le_opNorm x).trans (mul_le_mul_of_nonneg_right hop_le (norm_nonneg x))

/-- Equivalence between quantifying the partial-sum perturbation bound over `m ≥ 1` (`1 ≤ m`) and
over all `m : ℕ` (since the `m = 0` partial sums vanish identically). -/
theorem forall_ge_one_sum_sub_le_iff {A B : ℕ → H →L[𝕜] H₀} {α β γ : ℝ} :
    (∀ m : ℕ, 1 ≤ m → ∀ y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
      ‖∑ n ∈ Finset.range m, ((A n).adjoint - (B n).adjoint) ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
        α * ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        β * ‖∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        γ * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2)) ↔
    (∀ m : ℕ, ∀ y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
      ‖∑ n ∈ Finset.range m, ((A n).adjoint - (B n).adjoint) ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
        α * ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        β * ‖∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        γ * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2)) := by
  refine ⟨fun h m y ↦ ?_, fun h m _ y ↦ h m y⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · exact h m (Nat.one_le_iff_ne_zero.mpr hm0) y

/-- Equivalence between the `Real.sqrt` formulation and the `^ (1 / 2 : ℝ)` formulation of the
partial-sum perturbation bound. -/
theorem forall_sum_sub_le_rpow_iff {A B : ℕ → H →L[𝕜] H₀} {α β γ : ℝ} :
    (∀ m : ℕ, 1 ≤ m → ∀ y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
      ‖∑ n ∈ Finset.range m, ((A n).adjoint - (B n).adjoint) ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
        α * ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        β * ‖∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        γ * (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2) ^ (1 / 2 : ℝ)) ↔
    (∀ m : ℕ, 1 ≤ m → ∀ y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
      ‖∑ n ∈ Finset.range m, ((A n).adjoint - (B n).adjoint) ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
        α * ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        β * ‖∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        γ * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2)) := by
  simp_rw [← Real.sqrt_eq_rpow]

private noncomputable def ovfBandVec (k m : ℕ)
    (y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀) :
    HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ :=
  ∑ j ∈ Finset.Ico k m, ovfEmbed 𝕜 j ((ovfEmbed 𝕜 j).adjoint y)

private lemma mul_div_two_mul_add {C₁ C₂ ε : ℝ} (h₁ : C₁ ≠ 0) (h₂ : C₂ ≠ 0) :
    C₁ * (ε / (2 * C₁)) + C₂ * (ε / (2 * C₂)) = ε := by
  field_simp
  ring

private lemma adjoint_ovfEmbed_ovfBandVec (k m n : ℕ)
    (y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀) :
    (ovfEmbed 𝕜 n).adjoint (ovfBandVec (𝕜 := 𝕜) k m y) =
      if n ∈ Finset.Ico k m then (ovfEmbed 𝕜 n).adjoint y else 0 := by
  rw [ovfBandVec, map_sum]
  split_ifs with hn
  · rw [Finset.sum_eq_single n]
    · simpa only [comp_apply, id_apply] using DFunLike.congr_fun
        (adjoint_ovfEmbed_comp_ovfEmbed_self 𝕜 n) ((ovfEmbed 𝕜 n).adjoint y)
    · intro j _ hjn
      simpa only [comp_apply, zero_apply] using DFunLike.congr_fun
        (adjoint_ovfEmbed_comp_ovfEmbed_of_ne 𝕜 (Ne.symm hjn)) ((ovfEmbed 𝕜 j).adjoint y)
    · exact fun hni ↦ (hni hn).elim
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnj : n ≠ j := fun hEq ↦ hn (hEq ▸ hj)
    simpa only [comp_apply, zero_apply] using DFunLike.congr_fun
      (adjoint_ovfEmbed_comp_ovfEmbed_of_ne 𝕜 hnj) ((ovfEmbed 𝕜 j).adjoint y)

private lemma sum_range_apply_ovfBandVec {E : Type*} [AddCommGroup E] {k m : ℕ} (hkm : k ≤ m)
    (F : ℕ → H₀ → E) (hF0 : ∀ n, F n 0 = 0)
    (y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀) :
    (∑ n ∈ Finset.range m, F n ((ovfEmbed 𝕜 n).adjoint (ovfBandVec (𝕜 := 𝕜) k m y))) =
      (∑ n ∈ Finset.range m, F n ((ovfEmbed 𝕜 n).adjoint y)) -
        (∑ n ∈ Finset.range k, F n ((ovfEmbed 𝕜 n).adjoint y)) := by
  rw [← Finset.sum_range_add_sum_Ico _ hkm]
  have hhead : ∑ n ∈ Finset.range k,
      F n ((ovfEmbed 𝕜 n).adjoint (ovfBandVec (𝕜 := 𝕜) k m y)) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [adjoint_ovfEmbed_ovfBandVec, ite_eq_right_iff.mpr fun hmem ↦
        ((not_le_of_gt (Finset.mem_range.mp hn)) (Finset.mem_Ico.mp hmem).1).elim, hF0]
  have htail : ∑ n ∈ Finset.Ico k m,
      F n ((ovfEmbed 𝕜 n).adjoint (ovfBandVec (𝕜 := 𝕜) k m y)) =
      ∑ n ∈ Finset.Ico k m, F n ((ovfEmbed 𝕜 n).adjoint y) :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [adjoint_ovfEmbed_ovfBandVec, ite_eq_left_iff.mpr fun hnot ↦ (hnot hn).elim]
  rw [hhead, zero_add, htail]
  exact eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico _ hkm)

private lemma partial_sum_norm_le_of_sum_sub_le {A B : ℕ → H →L[𝕜] H₀} {α β γ : ℝ} (hβ1 : β < 1)
    (hp3 : ∀ (m : ℕ) (y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀),
      ‖∑ n ∈ Finset.range m, ((A n).adjoint - (B n).adjoint) ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
        α * ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        β * ‖∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        γ * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2))
    (m : ℕ) (y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀) :
    ‖∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
      ((1 + α) / (1 - β)) * ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        (γ / (1 - β)) * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2) := by
  have hsubβ_pos : 0 < 1 - β := by linarith only [hβ1]
  set sA := ∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)
  set sB := ∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)
  have htri : ‖sB‖ ≤ ‖sA - sB‖ + ‖sA‖ := by
    have h : sB = sA - (sA - sB) := by abel
    calc ‖sB‖ = ‖sA - (sA - sB)‖ := congrArg _ h
      _ ≤ ‖sA‖ + ‖sA - sB‖ := norm_sub_le _ _
      _ = ‖sA - sB‖ + ‖sA‖ := add_comm _ _
  have h3 := hp3 m y
  simp only [sub_apply, Finset.sum_sub_distrib] at h3
  have hcomb : ‖sB‖ * (1 - β) ≤
      (1 + α) * ‖sA‖ +
        γ * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2) := by
    linarith only [htri, h3]
  exact ((le_div_iff₀ hsubβ_pos).mpr hcomb).trans_eq (by ring)

private lemma cauchySeq_partial_sum_of_p1 {A B : ℕ → H →L[𝕜] H₀} (hA : IsGBessel A)
    {cA cN : ℝ} (hcA_nonneg : 0 ≤ cA) (hcN_nonneg : 0 ≤ cN)
    (hp1 : ∀ (m : ℕ) (y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀),
      ‖∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
        cA * ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
          cN * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2))
    (y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀) :
    CauchySeq (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hC₁_pos : 0 < cA + 1 := by linarith only [hcA_nonneg]
  have hC₂_pos : 0 < cN + 1 := by linarith only [hcN_nonneg]
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp
    (tendsto_sum_range_adjoint_ovfAnalysis hA y).cauchySeq (ε / (2 * (cA + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp
    (hasSum_norm_adjoint_ovfEmbed_sq 𝕜 y).tendsto_sum_nat.cauchySeq
    ((ε / (2 * (cN + 1))) ^ 2) (by positivity)
  refine ⟨max N₁ N₂, fun a ha b hb ↦ ?_⟩
  have hpair : ∀ k m : ℕ, max N₁ N₂ ≤ k → k ≤ m →
      dist (∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y))
        (∑ n ∈ Finset.range k, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)) < ε := by
    intro k m hk hkm
    have hk₁ : N₁ ≤ k := (le_max_left _ _).trans hk
    have hk₂ : N₂ ≤ k := (le_max_right _ _).trans hk
    have hband := hp1 m (ovfBandVec (𝕜 := 𝕜) k m y)
    rw [sum_range_apply_ovfBandVec hkm (fun n v ↦ (B n).adjoint v) (fun _ ↦ map_zero _) y,
      sum_range_apply_ovfBandVec hkm (fun n v ↦ (A n).adjoint v) (fun _ ↦ map_zero _) y,
      sum_range_apply_ovfBandVec hkm (fun _ v ↦ ‖v‖ ^ 2) (fun _ ↦ by simp) y] at hband
    have hdA : ‖(∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)) -
        (∑ n ∈ Finset.range k, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y))‖ <
        ε / (2 * (cA + 1)) := by
      simpa only [dist_eq_norm] using hN₁ m (hk₁.trans hkm) k hk₁
    have hdN_abs := hN₂ m (hk₂.trans hkm) k hk₂
    rw [Real.dist_eq] at hdN_abs
    have hsqrt_le : Real.sqrt ((∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2) -
        (∑ n ∈ Finset.range k, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2)) ≤ ε / (2 * (cN + 1)) :=
      (Real.sqrt_le_sqrt ((le_abs_self _).trans hdN_abs.le)).trans_eq (Real.sqrt_sq (by positivity))
    have ht1 : cA * ‖(∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)) -
        (∑ n ∈ Finset.range k, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y))‖ <
        (cA + 1) * (ε / (2 * (cA + 1))) :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hdA hC₁_pos)
    have ht2 : cN * Real.sqrt ((∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2) -
        (∑ n ∈ Finset.range k, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2)) ≤
        (cN + 1) * (ε / (2 * (cN + 1))) :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left hsqrt_le hC₂_pos.le)
    calc dist (∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y))
          (∑ n ∈ Finset.range k, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y))
        = ‖(∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)) -
            (∑ n ∈ Finset.range k, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y))‖ := dist_eq_norm _ _
      _ ≤ _ := hband
      _ < (cA + 1) * (ε / (2 * (cA + 1))) + (cN + 1) * (ε / (2 * (cN + 1))) :=
        add_lt_add_of_lt_of_le ht1 ht2
      _ = ε := mul_div_two_mul_add hC₁_pos.ne' hC₂_pos.ne'
  rcases le_total b a with hba | hab
  · exact hpair b a hb hba
  · rw [dist_comm]; exact hpair a b ha hab

private lemma isGBessel_and_ovfAnalysis_bounds_of_sum_sub_le
    {A B : ℕ → H →L[𝕜] H₀} (hA : IsGBessel A) {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ1 : β < 1) (hγ : 0 ≤ γ)
    (hp3_ge1 : ∀ m : ℕ, 1 ≤ m → ∀ y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
      ‖∑ n ∈ Finset.range m, ((A n).adjoint - (B n).adjoint) ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
        α * ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        β * ‖∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        γ * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2)) :
    IsGBessel B ∧
      ‖ovfAnalysis B‖ ≤ ((1 + α) * ‖ovfAnalysis A‖ + γ) / (1 - β) ∧
      ∀ y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
        ‖(ovfAnalysis A).adjoint y - (ovfAnalysis B).adjoint y‖ ≤
          α * ‖(ovfAnalysis A).adjoint y‖ + β * ‖(ovfAnalysis B).adjoint y‖ + γ * ‖y‖ := by
  have hp3 := forall_ge_one_sum_sub_le_iff.mp hp3_ge1
  have hsubβ_pos : 0 < 1 - β := by linarith only [hβ1]
  have hp1 := partial_sum_norm_le_of_sum_sub_le hβ1 hp3
  have hcA_nn : 0 ≤ (1 + α) / (1 - β) := div_nonneg (by linarith only [hα]) hsubβ_pos.le
  have hcN_nn : 0 ≤ γ / (1 - β) := div_nonneg hγ hsubβ_pos.le
  have hex : ∀ y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
      ∃ w : H, Tendsto
        (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y))
        atTop (𝓝 w) := fun y ↦
    cauchySeq_tendsto_of_complete (cauchySeq_partial_sum_of_p1 hA hcA_nn hcN_nn hp1 y)
  let tbFun : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ → H := fun y ↦ (hex y).choose
  have htb_lim : ∀ y, Tendsto
      (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y))
      atTop (𝓝 (tbFun y)) := fun y ↦ (hex y).choose_spec
  have htb_bound : ∀ y, ‖tbFun y‖ ≤
      (((1 + α) * ‖ovfAnalysis A‖ + γ) / (1 - β)) * ‖y‖ := fun y ↦ by
    have hlimR : Tendsto
        (fun m : ℕ ↦ ((1 + α) / (1 - β)) *
            ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
          (γ / (1 - β)) * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2))
        atTop (𝓝 (((1 + α) / (1 - β)) * ‖(ovfAnalysis A).adjoint y‖ +
          (γ / (1 - β)) * Real.sqrt (‖y‖ ^ 2))) :=
      (((tendsto_sum_range_adjoint_ovfAnalysis hA y).norm).const_mul _).add
        ((Real.continuous_sqrt.continuousAt.tendsto.comp
          (hasSum_norm_adjoint_ovfEmbed_sq 𝕜 y).tendsto_sum_nat).const_mul _)
    have hp2 := le_of_tendsto_of_tendsto (htb_lim y).norm hlimR
      (Eventually.of_forall fun m ↦ hp1 m y)
    rw [Real.sqrt_sq (norm_nonneg y)] at hp2
    have hA_op : ‖(ovfAnalysis A).adjoint y‖ ≤ ‖ovfAnalysis A‖ * ‖y‖ := by
      simpa only [LinearIsometryEquiv.norm_map] using (ovfAnalysis A).adjoint.le_opNorm y
    calc ‖tbFun y‖ ≤ ((1 + α) / (1 - β)) * ‖(ovfAnalysis A).adjoint y‖ + (γ / (1 - β)) * ‖y‖ := hp2
      _ ≤ ((1 + α) / (1 - β)) * (‖ovfAnalysis A‖ * ‖y‖) + (γ / (1 - β)) * ‖y‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hA_op hcA_nn) _
      _ = (((1 + α) * ‖ovfAnalysis A‖ + γ) / (1 - β)) * ‖y‖ := by ring
  let TB : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ →L[𝕜] H :=
    LinearMap.mkContinuous
      { toFun := tbFun
        map_add' := fun y₁ y₂ ↦ tendsto_nhds_unique (htb_lim (y₁ + y₂))
          (by simpa only [map_add, Finset.sum_add_distrib] using (htb_lim y₁).add (htb_lim y₂))
        map_smul' := fun c y ↦ by
          simp only [RingHom.id_apply]
          refine tendsto_nhds_unique (htb_lim (c • y)) ?_
          simpa only [map_smul, Finset.smul_sum] using (htb_lim y).const_smul c }
      (((1 + α) * ‖ovfAnalysis A‖ + γ) / (1 - β)) htb_bound
  have hTB_norm : ‖TB‖ ≤ ((1 + α) * ‖ovfAnalysis A‖ + γ) / (1 - β) :=
    LinearMap.mkContinuous_norm_le _
      (div_nonneg (add_nonneg (mul_nonneg (by linarith only [hα]) (norm_nonneg _)) hγ) hsubβ_pos.le)
      _
  have hB_eq_comp : ∀ n : ℕ, B n = (ovfEmbed 𝕜 n).adjoint.comp TB.adjoint := fun n ↦ by
    have hTB_n : TB.comp (ovfEmbed 𝕜 n) = (B n).adjoint := by
      ext v
      have hev : ∀ᶠ m in atTop,
          (B n).adjoint v =
            ∑ k ∈ Finset.range m, (B k).adjoint ((ovfEmbed 𝕜 k).adjoint (ovfEmbed 𝕜 n v)) := by
        rw [eventually_atTop]
        refine ⟨n + 1, fun m hm ↦ ?_⟩
        rw [eq_comm, Finset.sum_eq_single n]
        · simpa only [comp_apply, id_apply] using
            congrArg (B n).adjoint (DFunLike.congr_fun (adjoint_ovfEmbed_comp_ovfEmbed_self 𝕜 n) v)
        · intro k _ hkn
          have h0 := DFunLike.congr_fun (adjoint_ovfEmbed_comp_ovfEmbed_of_ne 𝕜 hkn) v
          simp only [comp_apply, zero_apply] at h0
          rw [h0, map_zero]
        · exact fun hni ↦ (hni (Finset.mem_range.mpr hm)).elim
      exact tendsto_nhds_unique (htb_lim (ovfEmbed 𝕜 n v)) (tendsto_const_nhds.congr' hev)
    simpa only [adjoint_comp, adjoint_adjoint] using
      (congrArg ContinuousLinearMap.adjoint hTB_n).symm
  obtain ⟨hB_bess, hovfB_eq⟩ := isGBessel_of_eq_adjoint_ovfEmbed_comp hB_eq_comp
  have hovfB_norm : ‖ovfAnalysis B‖ ≤ ((1 + α) * ‖ovfAnalysis A‖ + γ) / (1 - β) := by
    rw [hovfB_eq, LinearIsometryEquiv.norm_map]; exact hTB_norm
  refine ⟨hB_bess, hovfB_norm, fun y ↦ ?_⟩
  have hL : Tendsto
      (fun m : ℕ ↦
        ‖∑ n ∈ Finset.range m, ((A n).adjoint - (B n).adjoint) ((ovfEmbed 𝕜 n).adjoint y)‖)
      atTop (𝓝 ‖(ovfAnalysis A).adjoint y - (ovfAnalysis B).adjoint y‖) := by
    simpa only [sub_apply, Finset.sum_sub_distrib] using
      ((tendsto_sum_range_adjoint_ovfAnalysis hA y).sub
        (tendsto_sum_range_adjoint_ovfAnalysis hB_bess y)).norm
  have hR : Tendsto
      (fun m : ℕ ↦
        α * ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        β * ‖∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        γ * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2))
      atTop (𝓝 (α * ‖(ovfAnalysis A).adjoint y‖ + β * ‖(ovfAnalysis B).adjoint y‖ +
        γ * Real.sqrt (‖y‖ ^ 2))) :=
    ((((tendsto_sum_range_adjoint_ovfAnalysis hA y).norm).const_mul α).add
      (((tendsto_sum_range_adjoint_ovfAnalysis hB_bess y).norm).const_mul β)).add
      ((Real.continuous_sqrt.continuousAt.tendsto.comp
        (hasSum_norm_adjoint_ovfEmbed_sq 𝕜 y).tendsto_sum_nat).const_mul γ)
  have hle := le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun m ↦ hp3 m y)
  rwa [Real.sqrt_sq (norm_nonneg y)] at hle

/-- Unconditional three-parameter perturbation theorem for factorable weak OVFs: under the
partial-sum inequality for `m ≥ 1` with `0 ≤ α, β, γ` and
`max (α + γ * ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖) β < 1`, `(B, Ψ)` is
a factorable weak OVF satisfying the stated operator and inverse-operator norm bounds. -/
theorem isFactorableWeakOVF_of_sum_sub_le {A Ψ B : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ) {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hmax : max (α + γ * ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖) β < 1)
    (hp3 : ∀ m : ℕ, 1 ≤ m → ∀ y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
      ‖∑ n ∈ Finset.range m, ((A n).adjoint - (B n).adjoint) ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
        α * ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        β * ‖∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        γ * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2)) :
    IsFactorableWeakOVF B Ψ ∧
      ‖Ring.inverse (ovfFrameOp B Ψ)‖ ≤
        (1 + β) * ‖Ring.inverse (ovfFrameOp A Ψ).adjoint‖ /
          (1 - (α + γ * ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖)) ∧
      ‖ovfFrameOp B Ψ‖ ≤
        ‖ovfAnalysis Ψ‖ * ((1 + α) * ‖ovfAnalysis A‖ + γ) / (1 - β) := by
  obtain ⟨hA, hΨ, huS⟩ := isFactorableWeakOVF_iff.mp hAΨ
  have hα'_lt : α + γ * ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖ < 1 :=
    (le_max_left _ _).trans_lt hmax
  have hβ1 : β < 1 := (le_max_right _ _).trans_lt hmax
  obtain ⟨hB, hovfB_norm, hlim_p3⟩ :=
    isGBessel_and_ovfAnalysis_bounds_of_sum_sub_le hA hα hβ1 hγ hp3
  let SA_adj : H →L[𝕜] H := (ovfFrameOp A Ψ).adjoint
  have huSA_adj : IsUnit SA_adj := (ContinuousLinearMap.isUnit_adjoint_iff).mpr huS
  let W : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀ :=
    (ovfAnalysis Ψ).comp (Ring.inverse SA_adj)
  let T : H →L[𝕜] H := (ovfFrameOp B Ψ).adjoint.comp (Ring.inverse SA_adj)
  let α' : ℝ := α + γ * ‖W‖
  have hT_pert : ∀ h : H, ‖T h - h‖ ≤ α' * ‖h‖ + β * ‖T h‖ := fun h ↦ by
    have h1 := hlim_p3 (W h)
    have hAW : (ovfAnalysis A).adjoint (W h) = h := by
      change ((ovfAnalysis A).adjoint.comp (ovfAnalysis Ψ)) (Ring.inverse SA_adj h) = h
      rw [← ovfFrameOp_def, ← adjoint_ovfFrameOp]; exact apply_ringInverse_apply huSA_adj h
    have hBW : (ovfAnalysis B).adjoint (W h) = T h := by
      change ((ovfAnalysis B).adjoint.comp (ovfAnalysis Ψ)) (Ring.inverse SA_adj h) = T h
      rw [← ovfFrameOp_def, ← adjoint_ovfFrameOp]; rfl
    rw [hAW, hBW, norm_sub_rev] at h1
    have hW_le : γ * ‖W h‖ ≤ (γ * ‖W‖) * ‖h‖ :=
      (mul_le_mul_of_nonneg_left (W.le_opNorm h) hγ).trans_eq (by ring)
    change ‖T h - h‖ ≤ (α + γ * ‖W‖) * ‖h‖ + β * ‖T h‖
    linarith only [h1, hW_le]
  have huT : IsUnit T :=
    T.isUnit_of_norm_sub_id_le hα'_lt hβ hβ1 hT_pert
  have hTinv_le : ‖Ring.inverse T‖ ≤ (1 + β) / (1 - α') :=
    T.norm_inverse_le_of_norm_sub_id_le hα'_lt hβ hβ1 hT_pert
  have hSB_adj_eq : (ovfFrameOp B Ψ).adjoint = T * SA_adj := by
    ext h
    change (ovfFrameOp B Ψ).adjoint h = (ovfFrameOp B Ψ).adjoint (Ring.inverse SA_adj (SA_adj h))
    rw [ringInverse_apply_apply huSA_adj]
  have huSB_adj : IsUnit (ovfFrameOp B Ψ).adjoint := hSB_adj_eq ▸ huT.mul huSA_adj
  have huSB : IsUnit (ovfFrameOp B Ψ) := (ContinuousLinearMap.isUnit_adjoint_iff).mp huSB_adj
  have hBΨ : IsFactorableWeakOVF B Ψ := isFactorableWeakOVF_iff.mpr ⟨hB, hΨ, huSB⟩
  have hinv_le : ‖Ring.inverse (ovfFrameOp B Ψ)‖ ≤
      (1 + β) * ‖Ring.inverse SA_adj‖ / (1 - α') := by
    have hnorm_adj : ‖Ring.inverse (ovfFrameOp B Ψ)‖ = ‖Ring.inverse (ovfFrameOp B Ψ).adjoint‖ := by
      rw [ContinuousLinearMap.ringInverse_adjoint, LinearIsometryEquiv.norm_map]
    rw [hnorm_adj, hSB_adj_eq, ringInverse_mul_of_isUnit huT huSA_adj]
    calc ‖Ring.inverse SA_adj * Ring.inverse T‖
        ≤ ‖Ring.inverse SA_adj‖ * ‖Ring.inverse T‖ := opNorm_comp_le _ _
      _ ≤ ‖Ring.inverse SA_adj‖ * ((1 + β) / (1 - α')) :=
        mul_le_mul_of_nonneg_left hTinv_le (norm_nonneg _)
      _ = (1 + β) * ‖Ring.inverse SA_adj‖ / (1 - α') := by ring
  have hop_le : ‖ovfFrameOp B Ψ‖ ≤
      ‖ovfAnalysis Ψ‖ * ((1 + α) * ‖ovfAnalysis A‖ + γ) / (1 - β) := by
    rw [ovfFrameOp_def]
    calc ‖(ovfAnalysis Ψ).adjoint.comp (ovfAnalysis B)‖
        ≤ ‖(ovfAnalysis Ψ).adjoint‖ * ‖ovfAnalysis B‖ := opNorm_comp_le _ _
      _ = ‖ovfAnalysis Ψ‖ * ‖ovfAnalysis B‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖ovfAnalysis Ψ‖ * (((1 + α) * ‖ovfAnalysis A‖ + γ) / (1 - β)) :=
        mul_le_mul_of_nonneg_left hovfB_norm (norm_nonneg _)
      _ = ‖ovfAnalysis Ψ‖ * ((1 + α) * ‖ovfAnalysis A‖ + γ) / (1 - β) := by ring
  exact ⟨hBΨ, hinv_le, hop_le⟩

/-- Three-parameter perturbation theorem for factorable weak OVFs on a nontrivial Hilbert space
`H`: `(B, Ψ)` is a factorable weak OVF with explicit lower and upper weak OVF bounds. -/
theorem isWeakOVFWithBounds_of_sum_sub_le [Nontrivial H] {A Ψ B : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ) {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hmax : max (α + γ * ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖) β < 1)
    (hp3 : ∀ m : ℕ, 1 ≤ m → ∀ y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
      ‖∑ n ∈ Finset.range m, ((A n).adjoint - (B n).adjoint) ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
        α * ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        β * ‖∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        γ * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2)) :
    IsFactorableWeakOVF B Ψ ∧
      IsWeakOVFWithBounds B Ψ
        ((1 - (α + γ * ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖)) /
          ((1 + β) * ‖Ring.inverse (ovfFrameOp A Ψ).adjoint‖))
        (‖ovfAnalysis Ψ‖ * ((1 + α) * ‖ovfAnalysis A‖ + γ) / (1 - β)) := by
  obtain ⟨hBΨ, hinv_le, hop_le⟩ :=
    isFactorableWeakOVF_of_sum_sub_le hAΨ hα hβ hγ hmax hp3
  obtain ⟨hSinv_pos, hθA_pos, hθΨ_pos⟩ := opNorm_ovfAnalysis_pos_of_isFactorableWeakOVF hAΨ
  have hα'_lt : α + γ * ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖ < 1 :=
    (le_max_left _ _).trans_lt hmax
  have hβ1 : β < 1 := (le_max_right _ _).trans_lt hmax
  have hb_pos : 0 < ‖ovfAnalysis Ψ‖ * ((1 + α) * ‖ovfAnalysis A‖ + γ) / (1 - β) :=
    div_pos (mul_pos hθΨ_pos (add_pos_of_pos_of_nonneg
      (mul_pos (by linarith only [hα]) hθA_pos) hγ)) (by linarith only [hβ1])
  exact ⟨hBΨ, isWeakOVFWithBounds_of_inv_and_opNorm_le hBΨ (by linarith only [hα'_lt])
    (mul_pos (by linarith only [hβ]) hSinv_pos) hb_pos hinv_le hop_le⟩

/-! ### 3. Quadratic Operator-Norm `ℓ²` Perturbation Corollary -/

private lemma norm_sum_adjoint_sub_le_sqrt_mul_sqrt (A B : ℕ → H →L[𝕜] H₀) (m : ℕ)
    (y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀) :
    ‖∑ n ∈ Finset.range m, ((A n).adjoint - (B n).adjoint) ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
      Real.sqrt (∑ n ∈ Finset.range m, ‖A n - B n‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2) := by
  have h1 : ‖∑ n ∈ Finset.range m, ((A n).adjoint - (B n).adjoint) ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
      ∑ n ∈ Finset.range m, ‖A n - B n‖ * ‖(ovfEmbed 𝕜 n).adjoint y‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [← map_sub]
    calc ‖(A n - B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖
        ≤ ‖(A n - B n).adjoint‖ * ‖(ovfEmbed 𝕜 n).adjoint y‖ :=
          (A n - B n).adjoint.le_opNorm _
      _ = ‖A n - B n‖ * ‖(ovfEmbed 𝕜 n).adjoint y‖ := by rw [LinearIsometryEquiv.norm_map]
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range m, ‖A n - B n‖ * ‖(ovfEmbed 𝕜 n).adjoint y‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
    (fun n ↦ ‖A n - B n‖) (fun n ↦ ‖(ovfEmbed 𝕜 n).adjoint y‖)
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq hsum_nonneg,
    Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsqrt
  exact h1.trans hsqrt

/-- Unconditional division-free quadratic `ℓ²` perturbation corollary: if
`∑' n, ‖A n - B n‖ ^ 2` is summable and
`(∑' n, ‖A n - B n‖ ^ 2) * ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖ ^ 2 < 1`,
then `(B, Ψ)` is a factorable weak OVF with explicit norm bounds. -/
theorem isFactorableWeakOVF_of_tsum_norm_sub_sq_mul_lt {A Ψ B : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ)
    (hsum : Summable (fun n : ℕ ↦ ‖A n - B n‖ ^ 2))
    (hr : (∑' n : ℕ, ‖A n - B n‖ ^ 2) *
      ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖ ^ 2 < 1) :
    IsFactorableWeakOVF B Ψ ∧
      ‖Ring.inverse (ovfFrameOp B Ψ)‖ ≤
        ‖Ring.inverse (ovfFrameOp A Ψ).adjoint‖ /
          (1 - Real.sqrt (∑' n : ℕ, ‖A n - B n‖ ^ 2) *
            ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖) ∧
      ‖ovfFrameOp B Ψ‖ ≤
        ‖ovfAnalysis Ψ‖ * (‖ovfAnalysis A‖ + Real.sqrt (∑' n : ℕ, ‖A n - B n‖ ^ 2)) := by
  let r : ℝ := ∑' n : ℕ, ‖A n - B n‖ ^ 2
  have hr_nonneg : 0 ≤ r := tsum_nonneg fun _ ↦ sq_nonneg _
  let W := (ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)
  have hsqrt_lt : Real.sqrt r * ‖W‖ < 1 := by
    have hsq : (Real.sqrt r * ‖W‖) ^ 2 < 1 := by rwa [mul_pow, Real.sq_sqrt hr_nonneg]
    nlinarith only [hsq, mul_nonneg (Real.sqrt_nonneg r) (norm_nonneg W)]
  have hmax : max (0 + Real.sqrt r * ‖W‖) 0 < 1 := by
    rwa [zero_add, max_eq_left (mul_nonneg (Real.sqrt_nonneg r) (norm_nonneg W))]
  have hp3 : ∀ m : ℕ, 1 ≤ m → ∀ y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
      ‖∑ n ∈ Finset.range m, ((A n).adjoint - (B n).adjoint) ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
        0 * ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        0 * ‖∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        Real.sqrt r * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2) :=
    fun m _ y ↦ by
      simp only [zero_mul, add_zero, zero_add]
      exact (norm_sum_adjoint_sub_le_sqrt_mul_sqrt A B m y).trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (hsum.sum_le_tsum (Finset.range m) fun _ _ ↦ sq_nonneg _))
        (Real.sqrt_nonneg _))
  obtain ⟨hBΨ, hinv_le, hop_le⟩ :=
    isFactorableWeakOVF_of_sum_sub_le hAΨ le_rfl le_rfl (Real.sqrt_nonneg r) hmax hp3
  exact ⟨hBΨ, by simpa only [r, W, add_zero, one_mul, zero_add] using hinv_le,
    by simpa only [r, add_zero, one_mul, sub_zero, div_one] using hop_le⟩

/-- Quadratic operator-norm `ℓ²` perturbation corollary on a nontrivial Hilbert space `H`: if
`r := ∑' n, ‖A n - B n‖ ^ 2` is strictly less than
`1 / ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖ ^ 2`, then `(B, Ψ)` is a
factorable weak OVF with bounds
`(1 - √r * ‖θ_Ψ (S_{A, Ψ}^*)⁻¹‖) / ‖(S_{A, Ψ}^*)⁻¹‖` and `‖θ_Ψ‖ * (‖θ_A‖ + √r)`. -/
theorem isWeakOVFWithBounds_of_tsum_norm_sub_sq_lt [Nontrivial H] {A Ψ B : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ)
    (hsum : Summable (fun n : ℕ ↦ ‖A n - B n‖ ^ 2))
    (hr : (∑' n : ℕ, ‖A n - B n‖ ^ 2) <
      1 / ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖ ^ 2) :
    IsFactorableWeakOVF B Ψ ∧
      IsWeakOVFWithBounds B Ψ
        ((1 - Real.sqrt (∑' n : ℕ, ‖A n - B n‖ ^ 2) *
          ‖(ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖) /
          ‖Ring.inverse (ovfFrameOp A Ψ).adjoint‖)
        (‖ovfAnalysis Ψ‖ * (‖ovfAnalysis A‖ + Real.sqrt (∑' n : ℕ, ‖A n - B n‖ ^ 2))) := by
  let r : ℝ := ∑' n : ℕ, ‖A n - B n‖ ^ 2
  have hr_nonneg : 0 ≤ r := tsum_nonneg fun _ ↦ sq_nonneg _
  let W := (ovfAnalysis Ψ).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)
  have hW_pos : 0 < ‖W‖ := opNorm_ovfAnalysis_comp_ringInverse_adjoint_pos hAΨ
  have hr_mul : r * ‖W‖ ^ 2 < 1 := (lt_div_iff₀ (sq_pos_of_pos hW_pos)).mp hr
  obtain ⟨hBΨ, hinv_le, hop_le⟩ := isFactorableWeakOVF_of_tsum_norm_sub_sq_mul_lt hAΨ hsum hr_mul
  have hsqrt_lt : Real.sqrt r * ‖W‖ < 1 := by
    have hsq : (Real.sqrt r * ‖W‖) ^ 2 < 1 := by rwa [mul_pow, Real.sq_sqrt hr_nonneg]
    nlinarith only [hsq, mul_nonneg (Real.sqrt_nonneg r) (norm_nonneg W)]
  obtain ⟨hSinv_pos, hθA_pos, hθΨ_pos⟩ := opNorm_ovfAnalysis_pos_of_isFactorableWeakOVF hAΨ
  exact ⟨hBΨ, isWeakOVFWithBounds_of_inv_and_opNorm_le hBΨ (by linarith only [hsqrt_lt]) hSinv_pos
    (mul_pos hθΨ_pos (add_pos_of_pos_of_nonneg hθA_pos (Real.sqrt_nonneg _))) hinv_le hop_le⟩

/-! ### 4. Mixed Quadratic and Weighted-Norm Perturbation (`\label{OVFQUADRATICPERTURBATION}`) -/

/-- Unconditional mixed `ℓ²` / weighted-norm perturbation theorem: if `(A, Ψ)` is a factorable
weak OVF, `∑' n, ‖A n - B n‖ ^ 2` converges, and
`∑' n, ‖A n - B n‖ * ‖(Ψ n).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖ < 1`, then `(B, Ψ)` is a
factorable weak OVF with explicit norm bounds. -/
theorem isFactorableWeakOVF_of_tsum_norm_sub_mul_lt {A Ψ B : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ)
    (hsum_sq : Summable (fun n : ℕ ↦ ‖A n - B n‖ ^ 2))
    (hsum_prod : Summable (fun n : ℕ ↦
      ‖A n - B n‖ * ‖(Ψ n).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖))
    (hlt : (∑' n : ℕ, ‖A n - B n‖ * ‖(Ψ n).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖) < 1) :
    IsFactorableWeakOVF B Ψ ∧
      ‖Ring.inverse (ovfFrameOp B Ψ)‖ ≤
        ‖Ring.inverse (ovfFrameOp A Ψ).adjoint‖ /
          (1 - ∑' n : ℕ, ‖A n - B n‖ * ‖(Ψ n).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖) ∧
      ‖ovfFrameOp B Ψ‖ ≤
        ‖ovfAnalysis Ψ‖ * (Real.sqrt (∑' n : ℕ, ‖A n - B n‖ ^ 2) + ‖ovfAnalysis A‖) := by
  obtain ⟨hA, hΨ, huS⟩ := isFactorableWeakOVF_iff.mp hAΨ
  let α_sq : ℝ := ∑' n : ℕ, ‖A n - B n‖ ^ 2
  let β_prod : ℝ := ∑' n : ℕ,
    ‖A n - B n‖ * ‖(Ψ n).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖
  have hp3 : ∀ m : ℕ, 1 ≤ m → ∀ y : HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
      ‖∑ n ∈ Finset.range m, ((A n).adjoint - (B n).adjoint) ((ovfEmbed 𝕜 n).adjoint y)‖ ≤
        0 * ‖∑ n ∈ Finset.range m, (A n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        0 * ‖∑ n ∈ Finset.range m, (B n).adjoint ((ovfEmbed 𝕜 n).adjoint y)‖ +
        Real.sqrt α_sq * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed 𝕜 n).adjoint y‖ ^ 2) := by
    intro m _ y
    simp only [zero_mul, add_zero, zero_add]
    refine (norm_sum_adjoint_sub_le_sqrt_mul_sqrt A B m y).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (hsum_sq.sum_le_tsum (Finset.range m) fun _ _ ↦ sq_nonneg _))
      (Real.sqrt_nonneg _)
  obtain ⟨hB, hovfB_norm, -⟩ :=
    isGBessel_and_ovfAnalysis_bounds_of_sum_sub_le hA le_rfl zero_lt_one
      (Real.sqrt_nonneg α_sq) hp3
  let SA_adj : H →L[𝕜] H := (ovfFrameOp A Ψ).adjoint
  have huSA_adj : IsUnit SA_adj := (ContinuousLinearMap.isUnit_adjoint_iff).mpr huS
  let R : H →L[𝕜] H := Ring.inverse SA_adj
  let T : H →L[𝕜] H := (ovfFrameOp B Ψ).adjoint.comp R
  have hT_pert : ∀ h : H, ‖T h - h‖ ≤ β_prod * ‖h‖ + 0 * ‖T h‖ := by
    intro h
    rw [zero_mul, add_zero]
    have hsA : HasSum (fun n : ℕ ↦ (A n).adjoint (Ψ n (R h))) h := by
      have hs := hasSum_gMixedFrameCLM hA hΨ (R h)
      rw [← ovfFrameOp_eq_gMixedFrameCLM, ← adjoint_ovfFrameOp] at hs
      have hid : SA_adj (R h) = h := apply_ringInverse_apply huSA_adj h
      rwa [hid] at hs
    have hsB : HasSum (fun n : ℕ ↦ (B n).adjoint (Ψ n (R h))) (T h) := by
      have hs := hasSum_gMixedFrameCLM hB hΨ (R h)
      rw [← ovfFrameOp_eq_gMixedFrameCLM, ← adjoint_ovfFrameOp] at hs
      exact hs
    have hdiff_lim : Tendsto
        (fun m : ℕ ↦ ‖∑ n ∈ Finset.range m, ((A n - B n).adjoint) (Ψ n (R h))‖)
        atTop (𝓝 ‖T h - h‖) := by
      have hsub := (hsA.sub hsB).tendsto_sum_nat.norm
      rw [norm_sub_rev h (T h)] at hsub
      have hterm : ∀ n : ℕ,
          (A n).adjoint (Ψ n (R h)) - (B n).adjoint (Ψ n (R h)) =
            (A n - B n).adjoint (Ψ n (R h)) := fun n ↦ by
        rw [map_sub, sub_apply]
      simpa only [hterm] using hsub
    have hpartial_le : ∀ m : ℕ,
        ‖∑ n ∈ Finset.range m, ((A n - B n).adjoint) (Ψ n (R h))‖ ≤ β_prod * ‖h‖ := by
      intro m
      calc ‖∑ n ∈ Finset.range m, ((A n - B n).adjoint) (Ψ n (R h))‖
          ≤ ∑ n ∈ Finset.range m, ‖((A n - B n).adjoint) (Ψ n (R h))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range m, (‖A n - B n‖ * ‖(Ψ n).comp R‖) * ‖h‖ := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          calc ‖((A n - B n).adjoint) (Ψ n (R h))‖
              ≤ ‖(A n - B n).adjoint‖ * ‖((Ψ n).comp R) h‖ := (A n - B n).adjoint.le_opNorm _
            _ = ‖A n - B n‖ * ‖((Ψ n).comp R) h‖ := by rw [LinearIsometryEquiv.norm_map]
            _ ≤ ‖A n - B n‖ * (‖(Ψ n).comp R‖ * ‖h‖) :=
              mul_le_mul_of_nonneg_left (((Ψ n).comp R).le_opNorm h) (norm_nonneg _)
            _ = (‖A n - B n‖ * ‖(Ψ n).comp R‖) * ‖h‖ := by ring
        _ = (∑ n ∈ Finset.range m, ‖A n - B n‖ * ‖(Ψ n).comp R‖) * ‖h‖ :=
          (Finset.sum_mul _ _ _).symm
        _ ≤ β_prod * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (hsum_prod.sum_le_tsum (Finset.range m) fun _ _ ↦
              mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (norm_nonneg h)
    exact le_of_tendsto_of_tendsto hdiff_lim tendsto_const_nhds
      (Eventually.of_forall hpartial_le)
  have huT : IsUnit T :=
    T.isUnit_of_norm_sub_id_le hlt le_rfl zero_lt_one hT_pert
  have hTinv_le : ‖Ring.inverse T‖ ≤ (1 + 0) / (1 - β_prod) :=
    T.norm_inverse_le_of_norm_sub_id_le hlt le_rfl zero_lt_one hT_pert
  have hSB_adj_eq : (ovfFrameOp B Ψ).adjoint = T * SA_adj := by
    ext h
    change (ovfFrameOp B Ψ).adjoint h = (ovfFrameOp B Ψ).adjoint (R (SA_adj h))
    exact (congrArg _ (ringInverse_apply_apply huSA_adj h)).symm
  have huSB : IsUnit (ovfFrameOp B Ψ) :=
    (ContinuousLinearMap.isUnit_adjoint_iff).mp (hSB_adj_eq ▸ huT.mul huSA_adj)
  have hBΨ : IsFactorableWeakOVF B Ψ := isFactorableWeakOVF_iff.mpr ⟨hB, hΨ, huSB⟩
  have hinv_le : ‖Ring.inverse (ovfFrameOp B Ψ)‖ ≤ ‖R‖ / (1 - β_prod) := by
    have hnorm_adj : ‖Ring.inverse (ovfFrameOp B Ψ)‖ = ‖Ring.inverse (ovfFrameOp B Ψ).adjoint‖ := by
      rw [ContinuousLinearMap.ringInverse_adjoint, LinearIsometryEquiv.norm_map]
    rw [hnorm_adj, hSB_adj_eq, ringInverse_mul_of_isUnit huT huSA_adj]
    calc ‖R * Ring.inverse T‖ ≤ ‖R‖ * ‖Ring.inverse T‖ := opNorm_comp_le _ _
      _ ≤ ‖R‖ * ((1 + 0) / (1 - β_prod)) :=
        mul_le_mul_of_nonneg_left hTinv_le (norm_nonneg _)
      _ = ‖R‖ / (1 - β_prod) := by ring
  have hop_le : ‖ovfFrameOp B Ψ‖ ≤
      ‖ovfAnalysis Ψ‖ * (Real.sqrt α_sq + ‖ovfAnalysis A‖) := by
    rw [ovfFrameOp_def]
    calc ‖(ovfAnalysis Ψ).adjoint.comp (ovfAnalysis B)‖
        ≤ ‖(ovfAnalysis Ψ).adjoint‖ * ‖ovfAnalysis B‖ := opNorm_comp_le _ _
      _ = ‖ovfAnalysis Ψ‖ * ‖ovfAnalysis B‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖ovfAnalysis Ψ‖ * (((1 + 0) * ‖ovfAnalysis A‖ + Real.sqrt α_sq) / (1 - 0)) :=
        mul_le_mul_of_nonneg_left hovfB_norm (norm_nonneg _)
      _ = ‖ovfAnalysis Ψ‖ * (Real.sqrt α_sq + ‖ovfAnalysis A‖) := by ring
  exact ⟨hBΨ, hinv_le, hop_le⟩

/-- Mixed `ℓ²` / weighted-norm perturbation theorem on a nontrivial Hilbert space `H`: `(B, Ψ)` is
a factorable weak OVF with lower bound
`(1 - ∑' n, ‖A n - B n‖ * ‖Ψ_n (S_{A, Ψ}^*)⁻¹‖) / ‖(S_{A, Ψ}^*)⁻¹‖` and upper bound
`‖θ_Ψ‖ * (√(∑' n, ‖A n - B n‖ ^ 2) + ‖θ_A‖)`. -/
theorem isWeakOVFWithBounds_of_tsum_norm_sub_mul_lt [Nontrivial H] {A Ψ B : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ)
    (hsum_sq : Summable (fun n : ℕ ↦ ‖A n - B n‖ ^ 2))
    (hsum_prod : Summable (fun n : ℕ ↦
      ‖A n - B n‖ * ‖(Ψ n).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖))
    (hlt : (∑' n : ℕ, ‖A n - B n‖ * ‖(Ψ n).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖) < 1) :
    IsFactorableWeakOVF B Ψ ∧
      IsWeakOVFWithBounds B Ψ
        ((1 - ∑' n : ℕ, ‖A n - B n‖ * ‖(Ψ n).comp (Ring.inverse (ovfFrameOp A Ψ).adjoint)‖) /
          ‖Ring.inverse (ovfFrameOp A Ψ).adjoint‖)
        (‖ovfAnalysis Ψ‖ * (Real.sqrt (∑' n : ℕ, ‖A n - B n‖ ^ 2) + ‖ovfAnalysis A‖)) := by
  obtain ⟨hBΨ, hinv_le, hop_le⟩ :=
    isFactorableWeakOVF_of_tsum_norm_sub_mul_lt hAΨ hsum_sq hsum_prod hlt
  obtain ⟨hSinv_pos, hθA_pos, hθΨ_pos⟩ := opNorm_ovfAnalysis_pos_of_isFactorableWeakOVF hAΨ
  exact ⟨hBΨ, isWeakOVFWithBounds_of_inv_and_opNorm_le hBΨ (by linarith only [hlt]) hSinv_pos
    (mul_pos hθΨ_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hθA_pos)) hinv_le hop_le⟩

end FactorablePerturbations

/-! ### 5. Infinite-Dimensional Intended-Domain Perturbation Witness -/

section InfiniteDimWitness

/-- Canonical coordinate-evaluation operator sequence `Aₙ = ⟪eₙ, ·⟫_ℂ` on the infinite-dimensional
Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2` with fiber `H₀ = ℂ`. -/
noncomputable def perturbWitnessA (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
  scalarGFamily ℂ (l2BasisVec ℂ (ι := ℕ)) n

/-- Definitional equation for `perturbWitnessA`. -/
theorem perturbWitnessA_def (n : ℕ) :
    perturbWitnessA n = innerSL ℂ (l2BasisVec ℂ (ι := ℕ) n) := by
  rw [perturbWitnessA, scalarGFamily_def]

@[simp, grind =] theorem perturbWitnessA_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    perturbWitnessA n x = x n := by
  rw [perturbWitnessA, scalarGFamily_apply, inner_l2BasisVec_left]

/-- Genuine infinite perturbation `Bₙ = (1 + 1 / (4 * 2 ^ n)) • Aₙ` on `lp (fun _ : ℕ ↦ ℂ) 2`,
differing from `perturbWitnessA` at every index `n : ℕ`. -/
noncomputable def perturbWitnessB (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
  ((1 + (1 / (4 * (2 : ℝ) ^ n) : ℝ) : ℝ) : ℂ) • perturbWitnessA n

/-- Definitional equation for `perturbWitnessB`. -/
theorem perturbWitnessB_def (n : ℕ) :
    perturbWitnessB n = ((1 + (1 / (4 * (2 : ℝ) ^ n) : ℝ) : ℝ) : ℂ) • perturbWitnessA n := by rfl

@[simp, grind =] theorem perturbWitnessB_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    perturbWitnessB n x = ((1 + (1 / (4 * (2 : ℝ) ^ n) : ℝ) : ℝ) : ℂ) * x n := by
  rw [perturbWitnessB_def, smul_apply, perturbWitnessA_apply, smul_eq_mul]

private lemma not_finiteDimensional_lp_nat_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfd
  have hli : LinearIndependent ℂ (l2BasisVec ℂ (ι := ℕ)) :=
    (orthonormal_l2BasisVec ℂ).linearIndependent
  exact Infinite.not_finite hli.finite_of_isNoetherian

private lemma isGOrthonormalBasis_perturbWitnessA :
    IsGOrthonormalBasis perturbWitnessA := by
  change IsGOrthonormalBasis (scalarGFamily ℂ (l2BasisVec ℂ (ι := ℕ)))
  have hcomp : IsGComplete (scalarGFamily ℂ (l2BasisVec ℂ (ι := ℕ))) := by
    rw [isGComplete_iff]
    intro x hx
    ext n
    simpa [scalarGFamily_apply, inner_l2BasisVec_left] using hx n
  exact isGOrthonormalBasis_scalarGFamily_iff.mpr
    ⟨orthonormal_l2BasisVec ℂ, isGComplete_scalarGFamily_iff_dense_span.mp hcomp⟩

private lemma norm_perturbWitnessA (n : ℕ) : ‖perturbWitnessA n‖ = 1 := by
  rw [perturbWitnessA_def, innerSL_apply_norm, norm_l2BasisVec]

private lemma norm_sub_perturbWitness (n : ℕ) :
    ‖perturbWitnessA n - perturbWitnessB n‖ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hsub : perturbWitnessA n - perturbWitnessB n =
      ((-(1 / (4 * (2 : ℝ) ^ n) : ℝ)) : ℂ) • perturbWitnessA n := by
    ext x
    simp only [sub_apply, smul_apply, perturbWitnessA_apply, perturbWitnessB_apply, smul_eq_mul]
    push_cast
    ring
  have hpos : (0 : ℝ) < 1 / (4 * (2 : ℝ) ^ n) := by positivity
  rw [hsub, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    norm_perturbWitnessA, mul_one, one_div, mul_inv, ← inv_pow, ← one_div, ← one_div]

/-- Joint intended-domain non-vacuity check on the infinite-dimensional Hilbert space
`lp (fun _ : ℕ ↦ ℂ) 2`: `(perturbWitnessA, perturbWitnessA)` is a Parseval factorable weak OVF,
`perturbWitnessB n ≠ perturbWitnessA n` for every `n : ℕ`, and all hypotheses of the
three-parameter perturbation theorem (with strictly positive `α = 1/8, β = 1/8, γ = 1/2`), the
quadratic `ℓ²` corollary, and the mixed weighted-norm theorem hold simultaneously, yielding a
factorable weak OVF `(perturbWitnessB, perturbWitnessA)` with explicit bounds. -/
theorem perturbWitness_infinite_dim_satisfaction :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    IsParsevalFactorableWeakOVF perturbWitnessA perturbWitnessA ∧
    (∀ n : ℕ, perturbWitnessB n ≠ perturbWitnessA n) ∧
    max ((1 / 8 : ℝ) + (1 / 2 : ℝ) *
      ‖(ovfAnalysis perturbWitnessA).comp
        (Ring.inverse (ovfFrameOp perturbWitnessA perturbWitnessA).adjoint)‖) (1 / 8 : ℝ) < 1 ∧
    (∀ m : ℕ, 1 ≤ m → ∀ y : HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ℂ,
      ‖∑ n ∈ Finset.range m,
          ((perturbWitnessA n).adjoint - (perturbWitnessB n).adjoint)
            ((ovfEmbed ℂ n).adjoint y)‖ ≤
        (1 / 8 : ℝ) * ‖∑ n ∈ Finset.range m,
          (perturbWitnessA n).adjoint ((ovfEmbed ℂ n).adjoint y)‖ +
        (1 / 8 : ℝ) * ‖∑ n ∈ Finset.range m,
          (perturbWitnessB n).adjoint ((ovfEmbed ℂ n).adjoint y)‖ +
        (1 / 2 : ℝ) * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed ℂ n).adjoint y‖ ^ 2)) ∧
    Summable (fun n : ℕ ↦ ‖perturbWitnessA n - perturbWitnessB n‖ ^ 2) ∧
    (∑' n : ℕ, ‖perturbWitnessA n - perturbWitnessB n‖ ^ 2) <
      1 / ‖(ovfAnalysis perturbWitnessA).comp
        (Ring.inverse (ovfFrameOp perturbWitnessA perturbWitnessA).adjoint)‖ ^ 2 ∧
    Summable (fun n : ℕ ↦ ‖perturbWitnessA n - perturbWitnessB n‖ *
      ‖(perturbWitnessA n).comp
        (Ring.inverse (ovfFrameOp perturbWitnessA perturbWitnessA).adjoint)‖) ∧
    (∑' n : ℕ, ‖perturbWitnessA n - perturbWitnessB n‖ *
      ‖(perturbWitnessA n).comp
        (Ring.inverse (ovfFrameOp perturbWitnessA perturbWitnessA).adjoint)‖) < 1 ∧
    IsFactorableWeakOVF perturbWitnessB perturbWitnessA ∧
    IsWeakOVFWithBounds perturbWitnessB perturbWitnessA (1 / 2) (3 / 2) := by
  have horth := isGOrthonormalBasis_perturbWitnessA
  have hBessA : IsGBessel perturbWitnessA := horth.isGFrame.isGBessel
  have hS_eq : ovfFrameOp perturbWitnessA perturbWitnessA =
      ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [ovfFrameOp_eq_gMixedFrameCLM, gMixedFrameCLM_self, horth.gFrameCLM_eq_id, one_def]
  have hParseval : IsParsevalFactorableWeakOVF perturbWitnessA perturbWitnessA :=
    isParsevalFactorableWeakOVF_iff.mpr ⟨hBessA, hBessA, hS_eq⟩
  have hFac : IsFactorableWeakOVF perturbWitnessA perturbWitnessA :=
    hParseval.isFactorableWeakOVF
  have hR_eq : Ring.inverse (ovfFrameOp perturbWitnessA perturbWitnessA).adjoint =
      ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [hS_eq, adjoint_id, ← one_def, Ring.inverse_one]
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := by
    refine ⟨l2BasisVec ℂ (0 : ℕ), 0, fun h0 ↦ ?_⟩
    have hn := norm_l2BasisVec ℂ (0 : ℕ)
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hθA_isom : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, ‖ovfAnalysis perturbWitnessA x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖ovfAnalysis perturbWitnessA x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_ovfAnalysis_apply_sq hBessA x, ← norm_gAnalysisCLM_apply_sq hBessA x,
        horth.norm_gAnalysisCLM_apply x]
    nlinarith only [hsq, norm_nonneg (ovfAnalysis perturbWitnessA x), norm_nonneg x]
  have hθA_norm : ‖ovfAnalysis perturbWitnessA‖ = 1 := by
    refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ by rw [hθA_isom, one_mul]) ?_
    have h1 := (ovfAnalysis perturbWitnessA).le_opNorm (l2BasisVec ℂ (0 : ℕ))
    rwa [hθA_isom, norm_l2BasisVec, mul_one] at h1
  have hW_norm : ‖(ovfAnalysis perturbWitnessA).comp
      (Ring.inverse (ovfFrameOp perturbWitnessA perturbWitnessA).adjoint)‖ = 1 := by
    rw [hR_eq, comp_id, hθA_norm]
  have hneq : ∀ n : ℕ, perturbWitnessB n ≠ perturbWitnessA n := fun n hEq ↦ by
    have hd := norm_sub_perturbWitness n
    rw [hEq, sub_self, norm_zero] at hd
    linarith only [hd, show (0 : ℝ) < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n by positivity]
  have hsq_eq : (fun n : ℕ ↦ ‖perturbWitnessA n - perturbWitnessB n‖ ^ 2) =
      (fun n : ℕ ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ n) := by
    funext n
    rw [norm_sub_perturbWitness, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have hsum_sq : Summable (fun n : ℕ ↦ ‖perturbWitnessA n - perturbWitnessB n‖ ^ 2) := by
    rw [hsq_eq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_sq : (∑' n : ℕ, ‖perturbWitnessA n - perturbWitnessB n‖ ^ 2) = 1 / 12 := by
    rw [hsq_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hprod_eq : (fun n : ℕ ↦ ‖perturbWitnessA n - perturbWitnessB n‖ *
      ‖(perturbWitnessA n).comp
        (Ring.inverse (ovfFrameOp perturbWitnessA perturbWitnessA).adjoint)‖) =
      (fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := by
    funext n; rw [hR_eq, comp_id, norm_perturbWitnessA, mul_one, norm_sub_perturbWitness]
  have hsum_prod : Summable (fun n : ℕ ↦ ‖perturbWitnessA n - perturbWitnessB n‖ *
      ‖(perturbWitnessA n).comp
        (Ring.inverse (ovfFrameOp perturbWitnessA perturbWitnessA).adjoint)‖) := by
    rw [hprod_eq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_prod : (∑' n : ℕ, ‖perturbWitnessA n - perturbWitnessB n‖ *
      ‖(perturbWitnessA n).comp
        (Ring.inverse (ovfFrameOp perturbWitnessA perturbWitnessA).adjoint)‖) = 1 / 2 := by
    rw [hprod_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hp3_wit : ∀ m : ℕ, 1 ≤ m → ∀ y : HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ℂ,
      ‖∑ n ∈ Finset.range m,
          ((perturbWitnessA n).adjoint - (perturbWitnessB n).adjoint)
            ((ovfEmbed ℂ n).adjoint y)‖ ≤
        (1 / 8 : ℝ) * ‖∑ n ∈ Finset.range m,
          (perturbWitnessA n).adjoint ((ovfEmbed ℂ n).adjoint y)‖ +
        (1 / 8 : ℝ) * ‖∑ n ∈ Finset.range m,
          (perturbWitnessB n).adjoint ((ovfEmbed ℂ n).adjoint y)‖ +
        (1 / 2 : ℝ) * Real.sqrt (∑ n ∈ Finset.range m, ‖(ovfEmbed ℂ n).adjoint y‖ ^ 2) := by
    intro m _ y
    have hcs := norm_sum_adjoint_sub_le_sqrt_mul_sqrt perturbWitnessA perturbWitnessB m y
    have hpart : ∑ n ∈ Finset.range m, ‖perturbWitnessA n - perturbWitnessB n‖ ^ 2 ≤
        (1 / 2 : ℝ) ^ 2 :=
      ((hsum_sq.sum_le_tsum (Finset.range m) fun _ _ ↦ sq_nonneg _).trans_eq htsum_sq).trans
        (by norm_num)
    have hsqrt_quarter : Real.sqrt (∑ n ∈ Finset.range m,
        ‖perturbWitnessA n - perturbWitnessB n‖ ^ 2) ≤ 1 / 2 :=
      (Real.sqrt_le_sqrt hpart).trans_eq (Real.sqrt_sq (by norm_num))
    have hmid := hcs.trans (mul_le_mul_of_nonneg_right hsqrt_quarter (Real.sqrt_nonneg _))
    have hnonnegA : 0 ≤ (1 / 8 : ℝ) * ‖∑ n ∈ Finset.range m,
        (perturbWitnessA n).adjoint ((ovfEmbed ℂ n).adjoint y)‖ := by positivity
    have hnonnegB : 0 ≤ (1 / 8 : ℝ) * ‖∑ n ∈ Finset.range m,
        (perturbWitnessB n).adjoint ((ovfEmbed ℂ n).adjoint y)‖ := by positivity
    linarith only [hmid, hnonnegA, hnonnegB]
  have hthm64 := isWeakOVFWithBounds_of_tsum_norm_sub_mul_lt hFac hsum_sq hsum_prod
    (by rw [htsum_prod]; norm_num)
  have hbounds_half : IsWeakOVFWithBounds perturbWitnessB perturbWitnessA (1 / 2) (3 / 2) := by
    obtain ⟨hwB, hlowB, huppB⟩ := isWeakOVFWithBounds_iff.mp hthm64.2
    have ha_eq : (1 - ∑' n : ℕ, ‖perturbWitnessA n - perturbWitnessB n‖ *
        ‖(perturbWitnessA n).comp
          (Ring.inverse (ovfFrameOp perturbWitnessA perturbWitnessA).adjoint)‖) /
        ‖Ring.inverse (ovfFrameOp perturbWitnessA perturbWitnessA).adjoint‖ = 1 / 2 := by
      rw [htsum_prod, hR_eq, norm_id]
      norm_num
    rw [ha_eq] at hlowB
    refine isWeakOVFWithBounds_iff.mpr ⟨hwB, hlowB, isWeakOVFUpperBound_iff.mpr
      ⟨by norm_num, fun x ↦ ?_⟩⟩
    have hub := (isWeakOVFUpperBound_iff.mp huppB).2 x
    have hub_le : ‖ovfAnalysis perturbWitnessA‖ *
        (Real.sqrt (∑' n : ℕ, ‖perturbWitnessA n - perturbWitnessB n‖ ^ 2) +
          ‖ovfAnalysis perturbWitnessA‖) ≤ 3 / 2 := by
      rw [hθA_norm, htsum_sq, one_mul]
      have hsq12 : Real.sqrt (1 / 12 : ℝ) ≤ 1 / 2 :=
        (Real.sqrt_le_sqrt (by norm_num : (1 / 12 : ℝ) ≤ (1 / 2) ^ 2)).trans_eq
          (Real.sqrt_sq (by norm_num))
      linarith only [hsq12]
    exact hub.trans (mul_le_mul_of_nonneg_right hub_le (norm_nonneg x))
  exact ⟨not_finiteDimensional_lp_nat_complex, hParseval, hneq,
    by rw [hW_norm]; norm_num, hp3_wit, hsum_sq,
    by rw [htsum_sq, hW_norm]; norm_num, hsum_prod,
    by rw [htsum_prod]; norm_num, hthm64.1, hbounds_half⟩

end InfiniteDimWitness

end Papers.arxiv_2011_05875
