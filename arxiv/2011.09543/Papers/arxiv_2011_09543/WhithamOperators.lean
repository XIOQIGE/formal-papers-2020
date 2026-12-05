module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgueni Dinvay, "Travelling waves in the
   Boussinesq type systems", arXiv:2011.09543, https://arxiv.org/abs/2011.09543, DOI:
   https://doi.org/10.1016/j.matpur.2022.04.006. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09543.WhithamSymbols
public import Papers.arxiv_2011_09543.Operators

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Whitham Multiplier Operators and Shared Helpers for Section 5 Models

This module provides the shared Assumption 1 builder for `whithamM` paired with smooth even symbols
`(F, G, H)`, the Whitham Fourier multiplier operators `K`, `K` (smoothing order `-1`), `K⁻¹`,
and `K²` (smoothing order `-2`) on `EvenRealBesselSpace s` (`H_e^s(ℝ)`), and spatial-dilation and
weighted-Fourier identities used across Subsections 5.2–5.4 of Evgueni Dinvay, *Travelling waves in
the Boussinesq type systems* (`arXiv:2011.09543`, `draft_01.tex`).

## Main declarations

- `Papers.«arxiv-2011.09543».isAdmissibleSymbolQuadruple_whitham`: Assumption 1 builder for
  `whithamM`.
- `Papers.«arxiv-2011.09543».whithamKOp`, `whithamKSmoothOp`, `whithamKInvOp`,
  `whithamKSqSmoothOp`: bounded, smoothing, and order-`1` inverse Whitham multiplier operators.
- `Papers.«arxiv-2011.09543».whithamKSmoothOp_injective`,
  `Papers.«arxiv-2011.09543».whithamKSqSmoothOp_injective`: injectivity of the smoothing Whitham
  multipliers.
- `Papers.«arxiv-2011.09543».opM_opM_eq_whithamKOp`,
  `Papers.«arxiv-2011.09543».evenRealDilation_inv_opG0`: operator identities for `M² = K` and
  dilation conjugation of `opG0`.

## Source correspondence

- `\label{K_multiplier}`: `Papers.«arxiv-2011.09543».whithamKOp`, `whithamKSmoothOp`,
  `whithamKInvOp`, `whithamKSqSmoothOp`

## Formalization notes

None.
-/

public section

noncomputable section

open BesselPotentialSpace MeasureTheory Filter Set Topology
open scoped ENNReal BesselPotentialSpace FourierTransform Real

namespace Papers.arxiv_2011_09543

/-! ### Shared `whithamM` admissibility builder and weighted-Fourier utilities -/

section WhithamShared

private lemma contDiff_top_lipschitz_iteratedDeriv_three_whitham {M : ℝ → ℝ}
    (hM : ContDiff ℝ ⊤ M) {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) :
    ∃ L₃ : NNReal,
      LipschitzOnWith L₃ (iteratedDerivWithin 3 M (Icc (-ξ₁) ξ₁)) (Icc (-ξ₁) ξ₁) := by
  have hu : UniqueDiffOn ℝ (Icc (-ξ₁) ξ₁) := uniqueDiffOn_Icc (by linarith)
  have hdiff3 : Differentiable ℝ (iteratedDeriv 3 M) :=
    hM.differentiable_iteratedDeriv 3 (WithTop.coe_lt_top (3 : ℕ∞))
  have hcont4 : Continuous (iteratedDeriv 4 M) := hM.continuous_iteratedDeriv 4 le_top
  have hne : (Icc (-ξ₁) ξ₁).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont4.continuousOn.norm
  have hlip_amb : LipschitzOnWith ‖iteratedDeriv 4 M ξ₀‖₊ (iteratedDeriv 3 M) (Icc (-ξ₁) ξ₁) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hdiff3 x) fun x hx ↦ by
      change ‖deriv (iteratedDeriv 3 M) x‖ ≤ ‖iteratedDeriv 4 M ξ₀‖
      rw [← iteratedDeriv_succ]
      exact hmax hx
  refine ⟨‖iteratedDeriv 4 M ξ₀‖₊, fun x hx y hy ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv hu (hM.contDiffAt.of_le le_top) hx,
    iteratedDerivWithin_eq_iteratedDeriv hu (hM.contDiffAt.of_le le_top) hy]
  exact hlip_amb hx hy

private lemma contDiff_top_second_deriv_bound_whitham {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) :
    ∃ C ≥ 0, ∀ ξ ∈ Icc (-ξ₁) ξ₁, |derivWithin (deriv φ) (Icc (-ξ₁) ξ₁) ξ| ≤ C := by
  have hu : UniqueDiffOn ℝ (Icc (-ξ₁) ξ₁) := uniqueDiffOn_Icc (by linarith)
  have hcont2 : Continuous (iteratedDeriv 2 φ) := hφ.continuous_iteratedDeriv 2 le_top
  have hdiff1 : Differentiable ℝ (deriv φ) := by
    simpa [iteratedDeriv_one] using hφ.differentiable_iteratedDeriv 1 (WithTop.coe_lt_top (1 : ℕ∞))
  have hne : (Icc (-ξ₁) ξ₁).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont2.continuousOn.abs
  refine ⟨|iteratedDeriv 2 φ ξ₀|, abs_nonneg _, fun ξ hξ ↦ ?_⟩
  rw [(hdiff1 ξ).derivWithin (hu ξ hξ),
    show deriv (deriv φ) ξ = iteratedDeriv 2 φ ξ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact hmax hξ

/-- General Assumption 1 builder for `whithamM` paired with smooth even symbols `(F, G, H)`. -/
theorem isAdmissibleSymbolQuadruple_whitham {F G H : ℝ → ℝ} {sₕ : ℝ}
    (hsₕ : 0 ≤ sₕ)
    (hF_even : Function.Even F) (hG_even : Function.Even G) (hH_even : Function.Even H)
    (hF_cd : ContDiff ℝ ⊤ F) (hG_cd : ContDiff ℝ ⊤ G) (hH_cd : ContDiff ℝ ⊤ H)
    (hF_bd : ∃ C ≥ 0, ∀ ξ : ℝ, |F ξ| ≤ C)
    (hG_bd : ∃ C ≥ 0, ∀ ξ : ℝ, |G ξ| ≤ C * (1 + ξ ^ 2) ^ (-sₕ / 2))
    (hH_bd : ∃ C ≥ 0, ∀ ξ : ℝ, |H ξ| ≤ C * (1 + ξ ^ 2) ^ (sₕ / 2))
    (hF'_bd : ∃ C ≥ 0, ∀ ξ : ℝ, |deriv F ξ| ≤ C)
    (hG'_bd : ∃ C ≥ 0, ∀ ξ : ℝ, |deriv G ξ| ≤ C)
    (hH'_bd : ∃ C ≥ 0, ∀ ξ : ℝ, |deriv H ξ| ≤ C)
    (hFGH_0 : F 0 + G 0 * H 0 ≠ 0) :
    ∃ ξ₁ > 0, IsAdmissibleSymbolQuadruple whithamM F G H ξ₁ 0 sₕ := by
  obtain ⟨ξ₁, hξ₁, m₂, hm₂, hM2_le⟩ := exists_whithamM_iteratedDeriv_two_neg
  have hu : UniqueDiffOn ℝ (Icc (-ξ₁) ξ₁) := uniqueDiffOn_Icc (by linarith)
  obtain ⟨L₃, hLip⟩ := contDiff_top_lipschitz_iteratedDeriv_three_whitham contDiff_whithamM hξ₁
  obtain ⟨CM', hCM', hderivM⟩ := exists_abs_deriv_whithamM_le
  obtain ⟨CF', hCF', hderivF⟩ := hF'_bd
  obtain ⟨CG', hCG', hderivG⟩ := hG'_bd
  obtain ⟨CH', hCH', hderivH⟩ := hH'_bd
  obtain ⟨CF2, hCF2, hF2⟩ := contDiff_top_second_deriv_bound_whitham hF_cd hξ₁
  obtain ⟨CG2, hCG2, hG2⟩ := contDiff_top_second_deriv_bound_whitham hG_cd hξ₁
  obtain ⟨CH2, hCH2, hH2⟩ := contDiff_top_second_deriv_bound_whitham hH_cd hξ₁
  obtain ⟨CF, hCF, hFbd⟩ := hF_bd
  obtain ⟨CG, hCG, hGbd⟩ := hG_bd
  obtain ⟨CH, hCH, hHbd⟩ := hH_bd
  refine ⟨ξ₁, hξ₁, ?_⟩
  rw [isAdmissibleSymbolQuadruple_iff]
  refine ⟨whithamM_even, hF_even, hG_even, hH_even, hξ₁, by norm_num, hsₕ,
    (contDiff_whithamM.of_le le_top).contDiffOn, ⟨L₃, hLip⟩,
    ⟨whithamM ξ₁, by simpa only [whithamM_zero] using whithamM_lt_one hξ₁.ne',
      fun ξ hξ ↦ whithamM_le_of_le_abs hξ₁ hξ⟩,
    ⟨m₂, hm₂, fun ξ hξ ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu
        (contDiff_whithamM.contDiffAt.of_le le_top) hξ]
      exact hM2_le ξ hξ⟩,
    ⟨1, one_pos, fun ξ ↦ by rw [whithamM_zero]; linarith [whithamM_pos ξ]⟩,
    contDiff_whithamM.differentiable (by simp), hF_cd.differentiable (by simp),
    hG_cd.differentiable (by simp), hH_cd.differentiable (by simp),
    ⟨max (max CM' CF') (max CG' CH'), by positivity, fun ξ ↦ ?_⟩,
    fun ξ _ ↦ ?_,
    ⟨max CF2 (max CG2 CH2), by positivity, fun ξ hξ ↦ ?_⟩,
    ⟨CF, hCF, hFbd⟩, ⟨max CG CH, by positivity, fun ξ ↦ ?_⟩, ?_⟩
  · simp only [zero_div, Real.rpow_zero, mul_one]
    exact ⟨(hderivM ξ).trans (le_trans (le_max_left _ _) (le_max_left _ _)),
      (hderivF ξ).trans (le_trans (le_max_right _ _) (le_max_left _ _)),
      (hderivG ξ).trans (le_trans (le_max_left _ _) (le_max_right _ _)),
      (hderivH ξ).trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  · exact
      ⟨((by simpa [iteratedDeriv_one] using
          hF_cd.differentiable_iteratedDeriv 1 (WithTop.coe_lt_top (1 : ℕ∞)) ξ :
          DifferentiableAt ℝ (deriv F) ξ)).differentiableWithinAt,
        ((by simpa [iteratedDeriv_one] using
          hG_cd.differentiable_iteratedDeriv 1 (WithTop.coe_lt_top (1 : ℕ∞)) ξ :
          DifferentiableAt ℝ (deriv G) ξ)).differentiableWithinAt,
        ((by simpa [iteratedDeriv_one] using
          hH_cd.differentiable_iteratedDeriv 1 (WithTop.coe_lt_top (1 : ℕ∞)) ξ :
          DifferentiableAt ℝ (deriv H) ξ)).differentiableWithinAt⟩
  · exact ⟨(hF2 ξ hξ).trans (le_max_left _ _),
      (hG2 ξ hξ).trans (le_trans (le_max_left _ _) (le_max_right _ _)),
      (hH2 ξ hξ).trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  · exact ⟨(hGbd ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      (hHbd ξ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  · rw [gamma_def, iteratedDeriv_two_whithamM_zero]
    exact div_ne_zero (neg_ne_zero.mpr hFGH_0) (by norm_num)

/-- Compatibility of `evenRealInclusion` with `kdvSoliton`. -/
theorem evenRealInclusion_kdvSoliton {γ s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    evenRealInclusion h (kdvSoliton γ s₂) = kdvSoliton γ s₁ := by
  rw [kdvSoliton_def, map_smul, evenRealInclusion_kdvSechSqEvenReal, ← kdvSoliton_def]

/-- Almost-everywhere weighted Fourier formula for addition in `EvenRealBesselSpace s`. -/
theorem coe_wf_add (s : ℝ) (u v : EvenRealBesselSpace s) :
    𝓕 ((u + v : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ 𝓕 (u : H^{s}(ℝ)).toLp ξ + 𝓕 (v : H^{s}(ℝ)).toLp ξ := by
  have h : 𝓕 ((u + v : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp =
      𝓕 (u : H^{s}(ℝ)).toLp + 𝓕 (v : H^{s}(ℝ)).toLp := by
    rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply,
      Submodule.coe_add, map_add]
  rw [h]
  exact (Lp.coeFn_add (𝓕 (u : H^{s}(ℝ)).toLp) (𝓕 (v : H^{s}(ℝ)).toLp)).mono fun ξ hξ ↦ by
    simpa only [Pi.add_apply] using hξ

/-- Almost-everywhere weighted Fourier formula for subtraction in `EvenRealBesselSpace s`. -/
theorem coe_wf_sub (s : ℝ) (u v : EvenRealBesselSpace s) :
    𝓕 ((u - v : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ 𝓕 (u : H^{s}(ℝ)).toLp ξ - 𝓕 (v : H^{s}(ℝ)).toLp ξ := by
  rw [wf_sub]
  exact (Lp.coeFn_sub (𝓕 (u : H^{s}(ℝ)).toLp) (𝓕 (v : H^{s}(ℝ)).toLp)).mono fun ξ hξ ↦ by
    simpa only [Pi.sub_apply] using hξ

/-- Almost-everywhere weighted Fourier formula for scalar multiplication in `EvenRealBesselSpace s`.
-/
theorem coe_wf_smul (s : ℝ) (c : ℝ) (u : EvenRealBesselSpace s) :
    𝓕 ((c • u : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ (c : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ := by
  rw [wf_smul]
  exact (Lp.coeFn_smul (c : ℂ) (𝓕 (u : H^{s}(ℝ)).toLp)).mono fun ξ hξ ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul] using hξ

/-- Almost-everywhere weighted Fourier formula for `0` in `EvenRealBesselSpace s`. -/
theorem coe_wf_zero (s : ℝ) :
    ((𝓕 ((0 : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun _ : ℝ ↦ (0 : ℂ) := by
  have h : 𝓕 ((0 : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp = (0 : Lp ℂ 2 volume) := by
    rw [← weightedFourierEquiv_apply, Submodule.coe_zero, map_zero]
  filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 volume ↦ (g : ℝ → ℂ)) h),
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h1 h2
  exact h1.trans h2

/-- Spatial-dilation conjugation for `opG0`: `S_{ε⁻¹} ∘ G(D) ∘ S_ε = G_ε(D)`. -/
theorem evenRealDilation_inv_opG0 {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (u : EvenRealBesselSpace s) :
    evenRealDilation s (inv_ne_zero hε) (opG0 hA s (evenRealDilation s hε u)) =
      opGEps0 hA s ε u := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ ε * ξ) volume volume := by
    have h := QuasiMeasurePreserving.of_map_le_smul (measurable_const_smul ε)
      (Measure.map_addHaar_smul (volume : Measure ℝ) hε).le
    simpa only [smul_eq_mul] using h
  filter_upwards [weightedFourierEquiv_evenRealDilation s (inv_ne_zero hε)
      (opG0 hA s (evenRealDilation s hε u)),
    hqmp.ae_eq_comp (weightedFourierEquiv_opG0 hA s (evenRealDilation s hε u)),
    hqmp.ae_eq_comp (weightedFourierEquiv_evenRealDilation s hε u),
    weightedFourierEquiv_opGEps0 hA s ε u] with ξ h1 h2 h3 h4
  simp only [weightedFourierEquiv_apply, Function.comp_apply] at h1 h2 h3 h4 ⊢
  rw [h1, div_inv_eq_mul, mul_comm ξ ε, h2, h3, h4, rescaleSymbol_def]
  have h_ex : ε * ξ / ε = ξ := by field_simp [hε]
  rw [h_ex, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hε_abs : |ε⁻¹|⁻¹ * |ε|⁻¹ = 1 := by
    rw [abs_inv, inv_inv]; exact mul_inv_cancel₀ (abs_pos.mpr hε).ne'
  have ha : (1 + ξ ^ 2) ^ (s / 2) ≠ 0 := by positivity
  have hb : (1 + (ε * ξ) ^ 2) ^ (s / 2) ≠ 0 := by positivity
  calc |ε⁻¹|⁻¹ * ((1 + ξ ^ 2) ^ (s / 2) / (1 + (ε * ξ) ^ 2) ^ (s / 2)) *
        G (2 * Real.pi * ε * ξ) *
        (|ε|⁻¹ * ((1 + (ε * ξ) ^ 2) ^ (s / 2) / (1 + ξ ^ 2) ^ (s / 2)))
      = (|ε⁻¹|⁻¹ * |ε|⁻¹) *
          (((1 + ξ ^ 2) ^ (s / 2) / (1 + (ε * ξ) ^ 2) ^ (s / 2)) *
            ((1 + (ε * ξ) ^ 2) ^ (s / 2) / (1 + ξ ^ 2) ^ (s / 2))) *
          G (2 * Real.pi * ε * ξ) := by ring
    _ = 1 * 1 * G (ε * (2 * Real.pi * ξ)) := by
        rw [hε_abs]; congr 1
        · field_simp [ha, hb]
        · congr 1; ring
    _ = G (ε * (2 * Real.pi * ξ)) := by ring

end WhithamShared

/-! ### Whitham multiplier operators `K`, `K⁻¹`, `K²` -/

section WhithamKOperators

private lemma abs_whithamK_le_one (k : ℝ) : |whithamK k| ≤ 1 := by
  rw [abs_of_pos (whithamK_pos k)]; exact whithamK_le_one k

/-- Bounded Whitham multiplier `K = tanh(D) / D : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def whithamKOp (s : ℝ) : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  physMultOp s contDiff_whithamK.continuous.aestronglyMeasurable whithamK_even zero_le_one
    abs_whithamK_le_one

/-- Weighted Fourier action of `whithamKOp`. -/
theorem weightedFourierEquiv_whithamKOp (s : ℝ) (u : EvenRealBesselSpace s) :
    𝓕 ((whithamKOp s u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ ((whithamK (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultOp s _ _ _ _ u

private lemma abs_whithamK_le_sqrt_two_rpow (k : ℝ) :
    |whithamK k| ≤ Real.sqrt 2 * (1 + k ^ 2) ^ (-(1 : ℝ) / 2) := by
  rw [abs_of_pos (whithamK_pos k)]; exact whithamK_le_sqrt_two_mul_rpow k

/-- Smoothing Whitham multiplier `K : H_e^{s - 1}(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def whithamKSmoothOp (s : ℝ) : EvenRealBesselSpace (s - 1) →L[ℝ] EvenRealBesselSpace s :=
  (evenRealCopy (by ring : (s - 1) - (-1) = s)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (physMultiplierOfBound (s - 1) (-1) contDiff_whithamK.continuous.aestronglyMeasurable
      whithamK_even (Real.sqrt_nonneg 2) abs_whithamK_le_sqrt_two_rpow)

/-- Weighted Fourier action of `whithamKSmoothOp`. -/
theorem weightedFourierEquiv_whithamKSmoothOp (s : ℝ) (u : EvenRealBesselSpace (s - 1)) :
    𝓕 ((whithamKSmoothOp s u : H^{s}(ℝ)).toLp) =ᵐ[volume] fun ξ : ℝ ↦
      (((1 + ξ ^ 2) ^ ((1 : ℝ) / 2) * whithamK (2 * Real.pi * ξ) : ℝ) : ℂ) *
        𝓕 (u : H^{s - 1}(ℝ)).toLp ξ := by
  dsimp only [whithamKSmoothOp]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, wf_copy]
  filter_upwards [weightedFourierEquiv_physMultiplierOfBound (s - 1) (-1) _ _ _ _ u] with ξ hξ
  simpa [show -(-(1 : ℝ)) / 2 = (1 : ℝ) / 2 by norm_num] using hξ

/-- Injectivity of the smoothing Whitham multiplier `whithamKSmoothOp s`. -/
theorem whithamKSmoothOp_injective (s : ℝ) : Function.Injective (whithamKSmoothOp s) := by
  intro u v huv
  apply Subtype.ext; apply (weightedFourierEquiv (s - 1)).injective; refine Lp.ext ?_
  have hF := congrArg (fun z : EvenRealBesselSpace s ↦ 𝓕 ((z : H^{s}(ℝ)).toLp)) huv
  filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 volume ↦ (g : ℝ → ℂ)) hF),
    weightedFourierEquiv_whithamKSmoothOp s u,
    weightedFourierEquiv_whithamKSmoothOp s v] with ξ h1 h2 h3
  simp only [weightedFourierEquiv_apply] at h1 h2 h3 ⊢
  rw [h2, h3] at h1
  have hpos : (0 : ℝ) < (1 + ξ ^ 2) ^ ((1 : ℝ) / 2) * whithamK (2 * Real.pi * ξ) :=
    mul_pos (by positivity) (whithamK_pos _)
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') h1

private lemma whithamK_inv_even : Function.Even (fun k : ℝ ↦ (whithamK k)⁻¹) := fun k ↦ by
  simp [whithamK_even k]

private lemma abs_whithamK_inv_le_rpow (k : ℝ) :
    |(whithamK k)⁻¹| ≤ (whithamK 1)⁻¹ * (1 + k ^ 2) ^ ((1 : ℝ) / 2) := by
  rw [abs_of_pos (inv_pos.mpr (whithamK_pos k))]; exact whithamK_inv_le_rpow k

/-- Order-`1` inverse Whitham multiplier `K⁻¹ : H_e^s(ℝ) →L[ℝ] H_e^{s - 1}(ℝ)`. -/
def whithamKInvOp (s : ℝ) : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - 1) :=
  physMultiplierOfBound s 1 contDiff_whithamK_inv.continuous.aestronglyMeasurable
    whithamK_inv_even (inv_pos.mpr (whithamK_pos 1)).le abs_whithamK_inv_le_rpow

/-- Weighted Fourier action of `whithamKInvOp`. -/
theorem weightedFourierEquiv_whithamKInvOp (s : ℝ) (u : EvenRealBesselSpace s) :
    𝓕 ((whithamKInvOp s u : H^{s - 1}(ℝ)).toLp) =ᵐ[volume] fun ξ : ℝ ↦
      (((1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) * (whithamK (2 * Real.pi * ξ))⁻¹ : ℝ) : ℂ) *
        𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultiplierOfBound s 1 _ _ _ _ u

private lemma whithamK_sq_even : Function.Even (fun k : ℝ ↦ (whithamK k) ^ 2) := fun k ↦ by
  simp [whithamK_even k]

private lemma abs_whithamK_sq_le_rpow (k : ℝ) :
    |(whithamK k) ^ 2| ≤ 2 * (1 + k ^ 2) ^ (-(2 : ℝ) / 2) := by
  rw [abs_of_pos (sq_pos_of_pos (whithamK_pos k)),
    show -(2 : ℝ) / 2 = -(1 : ℝ) by norm_num]
  have hk := whithamK_le_sqrt_two_mul_rpow k
  have hk2 := pow_le_pow_left₀ (whithamK_pos k).le hk 2
  have hr : (Real.sqrt 2 * (1 + k ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 =
      2 * (1 + k ^ 2) ^ (-(1 : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast ((1 + k ^ 2) ^ _),
      ← Real.rpow_mul (by positivity)]
    congr 2; norm_num
  linarith

/-- Order-`(-2)` smoothing multiplier `K² : H_e^{s - 2}(ℝ) →L[ℝ] H_e^s(ℝ)` for the DDK model. -/
def whithamKSqSmoothOp (s : ℝ) : EvenRealBesselSpace (s - 2) →L[ℝ] EvenRealBesselSpace s :=
  (evenRealCopy (by ring : (s - 2) - (-2) = s)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (physMultiplierOfBound (s - 2) (-2) contDiff_whithamK_sq.continuous.aestronglyMeasurable
      whithamK_sq_even (by norm_num) abs_whithamK_sq_le_rpow)

/-- Weighted Fourier action of `whithamKSqSmoothOp`. -/
theorem weightedFourierEquiv_whithamKSqSmoothOp (s : ℝ) (u : EvenRealBesselSpace (s - 2)) :
    𝓕 ((whithamKSqSmoothOp s u : H^{s}(ℝ)).toLp) =ᵐ[volume] fun ξ : ℝ ↦
      (((1 + ξ ^ 2) ^ ((1 : ℝ)) * (whithamK (2 * Real.pi * ξ)) ^ 2 : ℝ) : ℂ) *
        𝓕 (u : H^{s - 2}(ℝ)).toLp ξ := by
  dsimp only [whithamKSqSmoothOp]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, wf_copy]
  filter_upwards [weightedFourierEquiv_physMultiplierOfBound (s - 2) (-2)
    contDiff_whithamK_sq.continuous.aestronglyMeasurable whithamK_sq_even (by norm_num)
    abs_whithamK_sq_le_rpow u] with ξ hξ
  simpa only [show -(-(2 : ℝ)) / 2 = (1 : ℝ) by norm_num] using hξ

/-- Injectivity of the smoothing squared Whitham multiplier `whithamKSqSmoothOp s`. -/
theorem whithamKSqSmoothOp_injective (s : ℝ) : Function.Injective (whithamKSqSmoothOp s) := by
  intro u v huv
  apply Subtype.ext; apply (weightedFourierEquiv (s - 2)).injective; refine Lp.ext ?_
  have hF := congrArg (fun z : EvenRealBesselSpace s ↦ 𝓕 ((z : H^{s}(ℝ)).toLp)) huv
  filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 volume ↦ (g : ℝ → ℂ)) hF),
    weightedFourierEquiv_whithamKSqSmoothOp s u,
    weightedFourierEquiv_whithamKSqSmoothOp s v] with ξ h1 h2 h3
  simp only [weightedFourierEquiv_apply] at h1 h2 h3 ⊢
  rw [h2, h3] at h1
  have hpos : (0 : ℝ) < (1 + ξ ^ 2) ^ (1 : ℝ) * (whithamK (2 * Real.pi * ξ)) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (whithamK_pos _))
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') h1

/-- Operator identity `M(D)² = K(D)` on `H_e^s(ℝ)` when `M = whithamM`. -/
theorem opM_opM_eq_whithamKOp {F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM F G H ξ₁ β sₕ) (s : ℝ)
    (v : EvenRealBesselSpace s) :
    opM hA s (opM hA s v) = whithamKOp s v := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_opM hA s (opM hA s v), weightedFourierEquiv_opM hA s v,
    weightedFourierEquiv_whithamKOp s v] with ξ h1 h2 h3
  simp only [weightedFourierEquiv_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1; rw [Complex.ofReal_inj, whithamM_def]
  exact Real.mul_self_sqrt (whithamK_pos _).le

/-- Inverse cancellation `K (K⁻¹ u) = u` between `whithamKSmoothOp s` and `whithamKInvOp s`. -/
theorem whithamKSmoothOp_whithamKInvOp (s : ℝ) (u : EvenRealBesselSpace s) :
    whithamKSmoothOp s (whithamKInvOp s u) = u := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_whithamKSmoothOp s (whithamKInvOp s u),
    weightedFourierEquiv_whithamKInvOp s u] with ξ h1 h2
  simp only [weightedFourierEquiv_apply] at h1 h2 ⊢
  rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul]
  have h12 : (1 + ξ ^ 2) ^ ((1 : ℝ) / 2) * (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  have hK_ne : whithamK (2 * Real.pi * ξ) ≠ 0 := (whithamK_pos _).ne'
  have hreal : ((1 + ξ ^ 2) ^ ((1 : ℝ) / 2) * whithamK (2 * Real.pi * ξ)) *
      ((1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) * (whithamK (2 * Real.pi * ξ))⁻¹) = 1 := by
    calc _ = ((1 + ξ ^ 2) ^ ((1 : ℝ) / 2) * (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2)) *
            (whithamK (2 * Real.pi * ξ) * (whithamK (2 * Real.pi * ξ))⁻¹) := by ring
      _ = 1 * 1 := by rw [h12, mul_inv_cancel₀ hK_ne]
      _ = 1 := mul_one 1
  rw [hreal, Complex.ofReal_one, one_mul]

/-- Compatibility of `whithamKSmoothOp s` with the inclusion `H_e^s(ℝ) ↪ H_e^{s - 1}(ℝ)`. -/
theorem whithamKSmoothOp_evenRealInclusion (s : ℝ) (u : EvenRealBesselSpace s) :
    whithamKSmoothOp s (evenRealInclusion (by linarith : s - 1 ≤ s) u) = whithamKOp s u := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_whithamKSmoothOp s
      (evenRealInclusion (by linarith : s - 1 ≤ s) u),
    weightedFourierEquiv_evenRealInclusion (by linarith : s - 1 ≤ s) u,
    weightedFourierEquiv_whithamKOp s u] with ξ h1 h2 h3
  simp only [weightedFourierEquiv_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3, ← mul_assoc, ← Complex.ofReal_mul]
  have h12 : (1 + ξ ^ 2) ^ ((1 : ℝ) / 2) * (1 + ξ ^ 2) ^ ((s - 1 - s) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show (1 : ℝ) / 2 + (s - 1 - s) / 2 = 0 by ring,
      Real.rpow_zero]
  congr 1; rw [Complex.ofReal_inj]
  calc (1 + ξ ^ 2) ^ ((1 : ℝ) / 2) * whithamK (2 * Real.pi * ξ) *
        (1 + ξ ^ 2) ^ ((s - 1 - s) / 2)
      = whithamK (2 * Real.pi * ξ) *
          ((1 + ξ ^ 2) ^ ((1 : ℝ) / 2) * (1 + ξ ^ 2) ^ ((s - 1 - s) / 2)) := by ring
    _ = whithamK (2 * Real.pi * ξ) := by rw [h12, mul_one]

/-- Composition identity `K² (K⁻¹ z) = K z` from `H_e^{s - 1}(ℝ)` to `H_e^s(ℝ)`. -/
theorem whithamKSqSmoothOp_whithamKInvOp (s : ℝ) (z : EvenRealBesselSpace (s - 1)) :
    whithamKSqSmoothOp s
        (evenRealCopy (by ring : (s - 1) - 1 = s - 2) (whithamKInvOp (s - 1) z)) =
      whithamKSmoothOp s z := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  have hc := wf_copy (by ring : (s - 1) - 1 = s - 2) (whithamKInvOp (s - 1) z)
  filter_upwards [weightedFourierEquiv_whithamKSqSmoothOp s
      (evenRealCopy (by ring : (s - 1) - 1 = s - 2) (whithamKInvOp (s - 1) z)),
    Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 volume ↦ (g : ℝ → ℂ)) hc),
    weightedFourierEquiv_whithamKInvOp (s - 1) z,
    weightedFourierEquiv_whithamKSmoothOp s z] with ξ h1 h2 h3 h4
  simp only [weightedFourierEquiv_apply] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1; rw [Complex.ofReal_inj]
  have hpow : (1 + ξ ^ 2) ^ (1 : ℝ) * (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) =
      (1 + ξ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
  have hK_ne : whithamK (2 * Real.pi * ξ) ≠ 0 := (whithamK_pos _).ne'
  calc (1 + ξ ^ 2) ^ (1 : ℝ) * (whithamK (2 * Real.pi * ξ)) ^ 2 *
        ((1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) * (whithamK (2 * Real.pi * ξ))⁻¹)
      = ((1 + ξ ^ 2) ^ (1 : ℝ) * (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2)) *
          ((whithamK (2 * Real.pi * ξ) * (whithamK (2 * Real.pi * ξ))⁻¹) *
            whithamK (2 * Real.pi * ξ)) := by ring
    _ = (1 + ξ ^ 2) ^ ((1 : ℝ) / 2) * whithamK (2 * Real.pi * ξ) := by
          rw [hpow, mul_inv_cancel₀ hK_ne, one_mul]

end WhithamKOperators

end Papers.arxiv_2011_09543

end
