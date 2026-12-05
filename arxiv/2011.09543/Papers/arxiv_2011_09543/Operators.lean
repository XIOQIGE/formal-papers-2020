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

public import PaperLib.Analysis.Sobolev.EvenRealBessel.Multiplication
public import Papers.arxiv_2011_09543.Symbols

import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Multiplier Operators and Trilinear Rescaling for Boussinesq-Type Systems

This module lifts the symbol-level estimates of `Papers.arxiv_2011_09543.Symbols` to bounded
linear and trilinear operators on `EvenRealBesselSpace s` (`H_e^s(ℝ)`), formalizing the operator
calculus of Sections 2–3 of Evgueni Dinvay, *Travelling waves in the Boussinesq type systems*
(`arXiv:2011.09543v2`, `draft_03.tex`).

## Main declarations

- `Papers.arxiv_2011_09543.rescaleSymbol`: frequency rescaling `ξ ↦ φ (ε * ξ)`.
- `Papers.arxiv_2011_09543.physMultiplierOfBound`, `Papers.arxiv_2011_09543.physMultOp`:
  physical-frequency even real Fourier multipliers on `EvenRealBesselSpace s` with operator norm
  bounds and spatial-dilation conjugation (`evenRealDilation_physMultOp`).
- `Papers.arxiv_2011_09543.IsAdmissibleSymbolQuadruple.exists_bound_M`:
  global boundedness of `M`.
- `Papers.arxiv_2011_09543.opM`, `opF`, `opG`, `opG0`, `opH`, `sqDiffOp`, `opMEps`, `opFEps`,
  `opGEps`, `opGEps0`, `opHEps`, `invSumOpEps`, `invDiffScaledOpEps`, `invSqDiffScaledOpEps`,
  `sqDiffOpEps`: unscaled and rescaled multiplier and resolvent operators with exact inverse
  identities `sqDiffOpEps_comp_invSqDiffScaledOpEps` and `invSqDiffScaledOpEps_comp_sqDiffOpEps`.
- `Papers.arxiv_2011_09543.rescaleTrilinear`, `IsAdmissibleTrilinearOp`:
  rescaled trilinear operators and Assumption 2 with witnesses.

## Source correspondence

- Assumption 2: `Papers.arxiv_2011_09543.IsAdmissibleTrilinearOp`
-/

public section

noncomputable section

open BesselPotentialSpace MeasureTheory Filter Set Topology
open scoped ENNReal BesselPotentialSpace FourierTransform Real

namespace Papers.arxiv_2011_09543

/-! ### Frequency rescaling of real multiplier symbols -/

/-- Frequency-rescaled multiplier symbol `ξ ↦ φ (ε * ξ)`. -/
def rescaleSymbol (φ : ℝ → ℝ) (ε : ℝ) (ξ : ℝ) : ℝ := φ (ε * ξ)

theorem rescaleSymbol_def (φ : ℝ → ℝ) (ε ξ : ℝ) : rescaleSymbol φ ε ξ = φ (ε * ξ) := by rfl

@[simp, grind =]
theorem rescaleSymbol_zero (φ : ℝ → ℝ) (ξ : ℝ) :
    rescaleSymbol φ 0 ξ = φ 0 := by simp [rescaleSymbol]

@[simp, grind =]
theorem rescaleSymbol_one (φ : ℝ → ℝ) (ξ : ℝ) : rescaleSymbol φ 1 ξ = φ ξ := by simp [rescaleSymbol]

theorem rescaleSymbol_even {φ : ℝ → ℝ} (hφ : Function.Even φ) (ε : ℝ) :
    Function.Even (rescaleSymbol φ ε) := fun ξ ↦ by simp [rescaleSymbol, mul_neg, hφ (ε * ξ)]

theorem continuous_rescaleSymbol {φ : ℝ → ℝ} (hφ : Continuous φ) (ε : ℝ) :
    Continuous (rescaleSymbol φ ε) := hφ.comp (continuous_const.mul continuous_id)

/-! ### Physical-frequency multiplier operators and spatial-dilation conjugation -/

private theorem qmp_const_mul {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun ξ : ℝ ↦ c * ξ) volume volume := by
  have h := QuasiMeasurePreserving.of_map_le_smul (measurable_const_smul c)
    (Measure.map_addHaar_smul (volume : Measure ℝ) hc).le
  simpa only [smul_eq_mul] using h

/-- Weighted Fourier transform of a difference in `EvenRealBesselSpace s`. -/
theorem wf_sub (s : ℝ) (u v : EvenRealBesselSpace s) :
    𝓕 ((u - v : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp =
      𝓕 (u : H^{s}(ℝ)).toLp - 𝓕 (v : H^{s}(ℝ)).toLp := by
  rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply,
    Submodule.coe_sub, map_sub]

/-- Weighted Fourier transform of scalar multiplication in `EvenRealBesselSpace s`. -/
theorem wf_smul (s : ℝ) (c : ℝ) (u : EvenRealBesselSpace s) :
    𝓕 ((c • u : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp = (c : ℂ) • 𝓕 (u : H^{s}(ℝ)).toLp := by
  rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply]
  exact (weightedFourierEquiv s).map_smul (c : ℂ) (u : H^{s}(ℝ))

/-- Weighted Fourier transform of `evenRealCopy`. -/
theorem wf_copy {s₁ s₂ : ℝ} (h : s₁ = s₂) (u : EvenRealBesselSpace s₁) :
    𝓕 ((evenRealCopy h u : H^{s₂}(ℝ)).toLp) = 𝓕 (u : H^{s₁}(ℝ)).toLp := by
  rw [coe_evenRealCopy, toLp_copy _ h]

/-- Weighted Fourier transform of `J_{\\mathrm{phys}}^{-2}` on `H_e^{s-2}(ℝ)`. -/
theorem wf_physBessel_symm_two (s : ℝ) (z : EvenRealBesselSpace (s - 2)) :
    𝓕 (((physBesselEquiv s 2).symm z : H^{s}(ℝ)).toLp) =ᵐ[volume] fun ξ : ℝ ↦
      (((1 + ξ ^ 2) ^ (- -(2 : ℝ) / 2) * (physBesselSymbol ξ) ^ (-(2 : ℝ)) : ℝ) : ℂ) *
        𝓕 (z : H^{s - 2}(ℝ)).toLp ξ := by
  rw [physBesselEquiv_symm_apply, wf_copy]
  exact weightedFourierEquiv_physBesselEquiv (s - 2) (-2) z

/-- Explicit formula for `(physBesselSymbol ξ)^(-2)`. -/
theorem physBesselSymbol_rpow_neg_two (ξ : ℝ) :
    (physBesselSymbol ξ) ^ (-(2 : ℝ)) = (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
  rw [Real.rpow_neg (physBesselSymbol_pos ξ).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, physBesselSymbol_sq]
  congr 1; ring

/-- Bessel weight exponent cancellation `(1+ξ^2)^1 (1+ξ^2)^(-1) = 1`. -/
theorem rpow_two_sub_cancel (s ξ : ℝ) :
    (1 + ξ ^ 2) ^ (- -(2 : ℝ) / 2) * (1 + ξ ^ 2) ^ ((s - 2 - s) / 2) = 1 := by
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
    show - -(2 : ℝ) / 2 + (s - 2 - s) / 2 = 0 by ring, Real.rpow_zero]

private theorem ae_even_two_pi {φ : ℝ → ℝ} (heven : Function.Even φ) :
    ∀ᵐ ξ ∂volume, φ (2 * Real.pi * -ξ) = φ (2 * Real.pi * ξ) :=
  .of_forall fun ξ ↦ by rw [mul_neg, heven (2 * Real.pi * ξ)]

private theorem ae_bound_two_pi_of_forall (r : ℝ) {φ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k : ℝ, |φ k| ≤ C * (1 + k ^ 2) ^ (r / 2)) : ∀ᵐ ξ ∂volume,
    |φ (2 * Real.pi * ξ)| ≤ C * (2 * Real.pi) ^ max r 0 * (1 + ξ ^ 2) ^ (r / 2) :=
  .of_forall fun ξ ↦ by
    have h1 : (1 + (2 * Real.pi * ξ) ^ 2) ^ (r / 2) = (physBesselSymbol ξ) ^ r := by
      rw [physBesselSymbol_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      exact congrArg₂ Real.rpow (by ring) (by ring)
    calc |φ (2 * Real.pi * ξ)| ≤ C * (physBesselSymbol ξ) ^ r := by
          rw [← h1]; exact hbound (2 * Real.pi * ξ)
      _ ≤ C * ((2 * Real.pi) ^ max r 0 * (1 + ξ ^ 2) ^ (r / 2)) :=
          mul_le_mul_of_nonneg_left (physBesselSymbol_rpow_le r ξ) hC
      _ = C * (2 * Real.pi) ^ max r 0 * (1 + ξ ^ 2) ^ (r / 2) := by ring

/-- Physical-frequency even real Fourier multiplier `φ(D) : H_e^s(ℝ) →L[ℝ] H_e^{s - r}(ℝ)`. -/
def physMultiplierOfBound (s r : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume) (heven : Function.Even φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C * (1 + k ^ 2) ^ (r / 2)) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - r) :=
  evenRealMultiplier s r
    (memLp_top_besselWeight_mul_two_pi r hmeas hC (.of_forall hbound)) (ae_even_two_pi heven)

theorem norm_physMultiplierOfBound_le (s r : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume) (heven : Function.Even φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C * (1 + k ^ 2) ^ (r / 2)) :
    ‖physMultiplierOfBound s r hmeas heven hC hbound‖ ≤ C * (2 * Real.pi) ^ max r 0 :=
  norm_evenRealMultiplier_le_of_bound s r _ _
    (mul_nonneg hC (Real.rpow_nonneg (by positivity) _)) (ae_bound_two_pi_of_forall r hC hbound)

theorem weightedFourierEquiv_physMultiplierOfBound (s r : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume) (heven : Function.Even φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C * (1 + k ^ 2) ^ (r / 2))
    (u : EvenRealBesselSpace s) :
    𝓕 ((physMultiplierOfBound s r hmeas heven hC hbound u : H^{s - r}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (-r / 2) * φ (2 * Real.pi * ξ) : ℝ) : ℂ) *
        𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_evenRealMultiplier s r
    (memLp_top_besselWeight_mul_two_pi r hmeas hC (.of_forall hbound)) (ae_even_two_pi heven) u

/-- Bounded physical-frequency Fourier multiplier `φ(D) : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def physMultOp (s : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume) (heven : Function.Even φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  (evenRealCopy (sub_zero s)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (physMultiplierOfBound s 0 hmeas heven hC (fun k ↦ by simpa using hbound k))

theorem physMultOp_def (s : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume) (heven : Function.Even φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C) :
    physMultOp s hmeas heven hC hbound =
      (evenRealCopy (sub_zero s)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (physMultiplierOfBound s 0 hmeas heven hC (fun k ↦ by simpa using hbound k)) := by rfl

theorem weightedFourierEquiv_physMultOp (s : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume) (heven : Function.Even φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C) (u : EvenRealBesselSpace s) :
    𝓕 ((physMultOp s hmeas heven hC hbound u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ ((φ (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ := by
  rw [physMultOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, wf_copy]
  filter_upwards [weightedFourierEquiv_physMultiplierOfBound s 0 hmeas heven hC
    (fun k ↦ by simpa using hbound k) u] with ξ hξ
  simpa using hξ

theorem norm_physMultOp_le (s : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume) (heven : Function.Even φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C) :
    ‖physMultOp s hmeas heven hC hbound‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  rw [physMultOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
  have hle := norm_physMultiplierOfBound_le s 0 hmeas heven hC (fun k ↦ by simpa using hbound k)
  simp only [max_self, Real.rpow_zero, mul_one] at hle
  exact (physMultiplierOfBound s 0 hmeas heven hC _).le_of_opNorm_le hle u

theorem physMultOp_congr (s : ℝ) {φ₁ φ₂ : ℝ → ℝ}
    (hm₁ : AEStronglyMeasurable φ₁ volume) (he₁ : Function.Even φ₁)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hb₁ : ∀ k : ℝ, |φ₁ k| ≤ C₁)
    (hm₂ : AEStronglyMeasurable φ₂ volume) (he₂ : Function.Even φ₂)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (hb₂ : ∀ k : ℝ, |φ₂ k| ≤ C₂) (h : ∀ k : ℝ, φ₁ k = φ₂ k) :
    physMultOp s hm₁ he₁ hC₁ hb₁ = physMultOp s hm₂ he₂ hC₂ hb₂ := by
  ext1 u; apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_physMultOp s hm₁ he₁ hC₁ hb₁ u,
    weightedFourierEquiv_physMultOp s hm₂ he₂ hC₂ hb₂ u] with ξ h1 h2
  simp only [weightedFourierEquiv_apply] at h1 h2 ⊢; rw [h1, h2, h (2 * Real.pi * ξ)]

/-- Operator norm bound from bounded physical-frequency Fourier multiplier symbol. -/
theorem opNorm_le_of_weightedFourier_mul (s : ℝ)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) {ψ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable ψ volume) (heven : Function.Even ψ)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ k : ℝ, |ψ k| ≤ B)
    (hT : ∀ u : EvenRealBesselSpace s, 𝓕 ((T u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ ((ψ (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ) : ‖T‖ ≤ B := by
  have hEq : T = physMultOp s hmeas heven hB hbound := by
    ext1 u; apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
    filter_upwards [hT u, weightedFourierEquiv_physMultOp s hmeas heven hB hbound u] with ξ h1 h2
    simp only [weightedFourierEquiv_apply] at h1 h2 ⊢; rw [h1, h2]
  rw [hEq]; exact norm_physMultOp_le s hmeas heven hB hbound

/-- Weighted Fourier action of `J_{\mathrm{phys}}^{-2}` on `H_e^s(ℝ)`. -/
theorem weightedFourierEquiv_physBessel_inv_two (s : ℝ) (u : EvenRealBesselSpace s) :
    𝓕 (((physBesselEquiv s 2).symm
        (evenRealInclusion (by linarith : s - 2 ≤ s) u) : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ := by
  filter_upwards [wf_physBessel_symm_two s (evenRealInclusion (by linarith : s - 2 ≤ s) u),
    weightedFourierEquiv_evenRealInclusion (by linarith : s - 2 ≤ s) u] with ξ h1 h2
  rw [h1, h2, ← mul_assoc]; congr 1; rw [← Complex.ofReal_mul]; congr 1
  rw [physBesselSymbol_rpow_neg_two]
  linear_combination (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ * rpow_two_sub_cancel s ξ

/-- **Spatial-dilation conjugation of bounded physical multipliers**: `S_ε ∘ φ_ε(D) = φ(D) ∘ S_ε`.
-/
theorem evenRealDilation_physMultOp (s : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume) (heven : Function.Even φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C)
    {ε : ℝ} (hε : ε ≠ 0) (hmeas_eps : AEStronglyMeasurable (rescaleSymbol φ ε) volume)
    (hb_eps : ∀ k : ℝ, |rescaleSymbol φ ε k| ≤ C) (u : EvenRealBesselSpace s) :
    evenRealDilation s hε (physMultOp s hmeas_eps (rescaleSymbol_even heven ε) hC hb_eps u) =
      physMultOp s hmeas heven hC hbound (evenRealDilation s hε u) := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  have hqmp := qmp_const_mul (inv_ne_zero hε)
  filter_upwards [weightedFourierEquiv_evenRealDilation s hε
      (physMultOp s hmeas_eps (rescaleSymbol_even heven ε) hC hb_eps u),
    hqmp.ae_eq_comp
      (weightedFourierEquiv_physMultOp s hmeas_eps (rescaleSymbol_even heven ε) hC hb_eps u),
    weightedFourierEquiv_physMultOp s hmeas heven hC hbound (evenRealDilation s hε u),
    weightedFourierEquiv_evenRealDilation s hε u] with ξ ha hb hc hd
  simp only [weightedFourierEquiv_apply, Function.comp_apply, ← div_eq_inv_mul] at ha hb hc hd ⊢
  rw [ha, hb, hc, hd, rescaleSymbol_def,
    show ε * (2 * Real.pi * (ξ / ε)) = 2 * Real.pi * ξ by field_simp [hε]]; ring

/-- Inverse form of spatial-dilation conjugation: `S_{ε⁻¹} ∘ φ(D) ∘ S_ε = φ_ε(D)`. -/
theorem evenRealDilation_inv_physMultOp_evenRealDilation (s : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume) (heven : Function.Even φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℝ, |φ k| ≤ C)
    {ε : ℝ} (hε : ε ≠ 0) (hmeas_eps : AEStronglyMeasurable (rescaleSymbol φ ε) volume)
    (hb_eps : ∀ k : ℝ, |rescaleSymbol φ ε k| ≤ C) (u : EvenRealBesselSpace s) :
    evenRealDilation s (inv_ne_zero hε)
        (physMultOp s hmeas heven hC hbound (evenRealDilation s hε u)) =
      physMultOp s hmeas_eps (rescaleSymbol_even heven ε) hC hb_eps u := by
  rw [← evenRealDilation_physMultOp s hmeas heven hC hbound hε hmeas_eps hb_eps u,
    ← evenRealDilation_symm s hε, ContinuousLinearEquiv.symm_apply_apply]

/-- Spatial-dilation conjugation of order-`r` physical multipliers: `S_ε ∘ φ_ε(D) = φ(D) ∘ S_ε`. -/
theorem evenRealDilation_physMultiplierOfBound (s r : ℝ) {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ volume) (heven : Function.Even φ)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ k : ℝ, |φ k| ≤ C₁ * (1 + k ^ 2) ^ (r / 2))
    {ε : ℝ} (hε : ε ≠ 0) (hmeas_eps : AEStronglyMeasurable (rescaleSymbol φ ε) volume)
    (hb₂ : ∀ k : ℝ, |rescaleSymbol φ ε k| ≤ C₂ * (1 + k ^ 2) ^ (r / 2))
    (u : EvenRealBesselSpace s) :
    evenRealDilation (s - r) hε
        (physMultiplierOfBound s r hmeas_eps (rescaleSymbol_even heven ε) hC₂ hb₂ u) =
      physMultiplierOfBound s r hmeas heven hC₁ hb₁ (evenRealDilation s hε u) := by
  apply Subtype.ext; apply (weightedFourierEquiv (s - r)).injective; refine Lp.ext ?_
  have hqmp := qmp_const_mul (inv_ne_zero hε)
  filter_upwards [weightedFourierEquiv_evenRealDilation (s - r) hε
      (physMultiplierOfBound s r hmeas_eps (rescaleSymbol_even heven ε) hC₂ hb₂ u),
    hqmp.ae_eq_comp
      (weightedFourierEquiv_physMultiplierOfBound s r hmeas_eps (rescaleSymbol_even heven ε)
        hC₂ hb₂ u),
    weightedFourierEquiv_physMultiplierOfBound s r hmeas heven hC₁ hb₁ (evenRealDilation s hε u),
    weightedFourierEquiv_evenRealDilation s hε u] with ξ ha hb hc hd
  simp only [weightedFourierEquiv_apply, Function.comp_apply, ← div_eq_inv_mul] at ha hb hc hd ⊢
  rw [ha, hb, hc, hd, rescaleSymbol_def,
    show ε * (2 * Real.pi * (ξ / ε)) = 2 * Real.pi * ξ by field_simp [hε], ← mul_assoc, ← mul_assoc]
  congr 1; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  have hp1 : (1 + ξ ^ 2) ^ ((s - r) / 2) = (1 + ξ ^ 2) ^ (-r / 2) * (1 + ξ ^ 2) ^ (s / 2) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2)]; congr 1; ring
  have hp2 : (1 + (ξ / ε) ^ 2) ^ ((s - r) / 2) =
      (1 + (ξ / ε) ^ 2) ^ (-r / 2) * (1 + (ξ / ε) ^ 2) ^ (s / 2) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (ξ / ε) ^ 2)]; congr 1; ring
  have hne1 : (1 + (ξ / ε) ^ 2) ^ (-r / 2) ≠ 0 := by positivity
  have hne2 : (1 + (ξ / ε) ^ 2) ^ (s / 2) ≠ 0 := by positivity
  rw [hp1, hp2]; field_simp [hne1, hne2]

/-! ### Global boundedness of `M` and concrete multiplier operators for admissible quadruples -/

section AdmissibleOperators

variable {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}

/-- Every admissible dispersion symbol `M` is globally bounded on `ℝ`. -/
theorem IsAdmissibleSymbolQuadruple.exists_bound_M
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) : ∃ C_M ≥ 0, ∀ ξ : ℝ, |M ξ| ≤ C_M := by
  obtain ⟨m₁, hm₁, houter⟩ := hA.exists_sup_outer_lt_M0
  obtain ⟨m₃, hm₃, hinf⟩ := hA.exists_inf_add_M0_pos
  have hM_le_M0 : ∀ ξ : ℝ, M ξ ≤ M 0 := fun ξ ↦ by
    by_cases hξ : |ξ| ≤ ξ₁
    · by_contra hlt; push Not at hlt
      have h2neg := hA.iteratedDeriv_two_M_zero_neg
      have hgap : 0 < M ξ - M 0 := by linarith
      set δ : ℝ := Real.sqrt ((M ξ - M 0) / (-iteratedDeriv 2 M 0))
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hgap (by linarith))
      have hδ_sq : δ ^ 2 = (M ξ - M 0) / (-iteratedDeriv 2 M 0) :=
        Real.sq_sqrt (div_nonneg hgap.le (by linarith))
      have hw := hA.waveSpeed_sub_M_pos hδ_pos.ne' (ξ / δ)
      rw [mul_div_cancel₀ ξ hδ_pos.ne', waveSpeed_def, hδ_sq] at hw
      have hsimp : -(1 / 2) * iteratedDeriv 2 M 0 * ((M ξ - M 0) / (-iteratedDeriv 2 M 0)) =
          (1 / 2) * (M ξ - M 0) := by field_simp [h2neg.ne]
      linarith
    · push Not at hξ; linarith [houter ξ hξ.le]
  refine ⟨max (M 0) |m₃ - M 0|, le_trans (abs_nonneg _) (le_max_right _ _), fun ξ ↦ ?_⟩
  rw [abs_le]
  exact ⟨by linarith [hinf ξ, neg_abs_le (m₃ - M 0), le_max_right (M 0) |m₃ - M 0|],
    (hM_le_M0 ξ).trans (le_max_left _ _)⟩

private theorem abs_G_rescale_le_bessel (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ)
    {C_GH : ℝ} (hC : 0 ≤ C_GH)
    (hGH : ∀ k, |G k| ≤ C_GH * (1 + k ^ 2) ^ (-sₕ / 2) ∧ |H k| ≤ C_GH * (1 + k ^ 2) ^ (sₕ / 2))
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (k : ℝ) :
    |rescaleSymbol G ε k| ≤ (C_GH * |ε| ^ (-sₕ)) * (1 + k ^ 2) ^ (-sₕ / 2) := by
  have habs : 0 < |ε| := abs_pos.mpr hε0
  have hrpow : (Real.sqrt (1 + k ^ 2) / Real.sqrt (1 + (ε * k) ^ 2)) ^ sₕ ≤ (1 / |ε|) ^ sₕ :=
    Real.rpow_le_rpow (by positivity) (bessel_div_scale_le_inv_abs hε0 hε1 k) hA.sh_nonneg
  have hrew : (1 + (ε * k) ^ 2) ^ (-sₕ / 2) =
      (Real.sqrt (1 + k ^ 2) / Real.sqrt (1 + (ε * k) ^ 2)) ^ sₕ * (1 + k ^ 2) ^ (-sₕ / 2) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have h1 : (1 + (ε * k) ^ 2) ^ (-sₕ / 2) = ((1 + (ε * k) ^ 2) ^ (sₕ / 2))⁻¹ := by
      rw [show -sₕ / 2 = -(sₕ / 2) by ring, Real.rpow_neg (by positivity)]
    have h2 : (1 + k ^ 2) ^ (sₕ / 2) * (1 + k ^ 2) ^ (-sₕ / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show sₕ / 2 + -sₕ / 2 = 0 by ring, Real.rpow_zero]
    rw [show (1 / 2 : ℝ) * sₕ = sₕ / 2 by ring, h1, div_mul_eq_mul_div, h2, one_div]
  have hinv : (1 / |ε|) ^ sₕ = |ε| ^ (-sₕ) := by
    rw [one_div, Real.inv_rpow habs.le, Real.rpow_neg habs.le]
  calc |rescaleSymbol G ε k| ≤ C_GH * (1 + (ε * k) ^ 2) ^ (-sₕ / 2) := (hGH (ε * k)).1
    _ = C_GH * ((Real.sqrt (1 + k ^ 2) / Real.sqrt (1 + (ε * k) ^ 2)) ^ sₕ *
          (1 + k ^ 2) ^ (-sₕ / 2)) := by rw [hrew]
    _ ≤ C_GH * ((1 / |ε|) ^ sₕ * (1 + k ^ 2) ^ (-sₕ / 2)) := by gcongr
    _ = (C_GH * |ε| ^ (-sₕ)) * (1 + k ^ 2) ^ (-sₕ / 2) := by rw [hinv]; ring

private theorem abs_G_rescale_le (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {C_GH : ℝ}
    (hGH : ∀ k, |G k| ≤ C_GH * (1 + k ^ 2) ^ (-sₕ / 2) ∧ |H k| ≤ C_GH * (1 + k ^ 2) ^ (sₕ / 2))
    (ε k : ℝ) : |rescaleSymbol G ε k| ≤ C_GH := by
  have h1 : (1 + (ε * k) ^ 2) ^ (-sₕ / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [sq_nonneg (ε * k)]) (by linarith [hA.sh_nonneg])
  have hC : 0 ≤ C_GH := by
    have h0 := (hGH 0).1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.one_rpow, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  exact ((hGH (ε * k)).1).trans (mul_le_of_le_one_right hC h1)

private theorem abs_H_rescale_le_bessel (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ)
    {C_GH : ℝ} (hC : 0 ≤ C_GH)
    (hGH : ∀ k, |G k| ≤ C_GH * (1 + k ^ 2) ^ (-sₕ / 2) ∧ |H k| ≤ C_GH * (1 + k ^ 2) ^ (sₕ / 2))
    {ε : ℝ} (hε1 : |ε| ≤ 1) (k : ℝ) :
    |rescaleSymbol H ε k| ≤ C_GH * (1 + k ^ 2) ^ (sₕ / 2) := by
  have hsqrt : Real.sqrt (1 + (ε * k) ^ 2) ≤ Real.sqrt (1 + k ^ 2) := by
    have := bessel_scale_div_le_one hε1 k
    rwa [div_le_one (Real.sqrt_pos.mpr (by positivity))] at this
  have hle : (1 + (ε * k) ^ 2) ^ (sₕ / 2) ≤ (1 + k ^ 2) ^ (sₕ / 2) := by
    simpa only [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + (ε * k) ^ 2),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + k ^ 2),
      show (1 / 2 : ℝ) * sₕ = sₕ / 2 by ring] using
      Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt hA.sh_nonneg
  exact ((hGH (ε * k)).2).trans (mul_le_mul_of_nonneg_left hle hC)

/-- Unscaled dispersion multiplier `M(D) : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def opM (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  physMultOp s hA.differentiable_M.continuous.aestronglyMeasurable hA.even_M
    hA.exists_bound_M.choose_spec.1 hA.exists_bound_M.choose_spec.2

/-- Unscaled multiplier `F(D) : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def opF (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  physMultOp s hA.differentiable_F.continuous.aestronglyMeasurable hA.even_F
    hA.exists_bound_F.choose_spec.1 hA.exists_bound_F.choose_spec.2

/-- Unscaled smoothing multiplier `G(D) : H_e^{s - sₕ}(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def opG (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    EvenRealBesselSpace (s - sₕ) →L[ℝ] EvenRealBesselSpace s :=
  (evenRealCopy (by ring : (s - sₕ) - (-sₕ) = s)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (physMultiplierOfBound (s - sₕ) (-sₕ) hA.differentiable_G.continuous.aestronglyMeasurable
      hA.even_G hA.exists_smoothing_bound_GH.choose_spec.1
      (fun k ↦ (hA.exists_smoothing_bound_GH.choose_spec.2 k).1))

/-- Unscaled bounded multiplier `G(D) : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def opG0 (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  physMultOp s hA.differentiable_G.continuous.aestronglyMeasurable hA.even_G
    hA.exists_smoothing_bound_GH.choose_spec.1
    (fun k ↦ by simpa using abs_G_rescale_le hA hA.exists_smoothing_bound_GH.choose_spec.2 1 k)

/-- Unscaled order-`sₕ` multiplier `H(D) : H_e^s(ℝ) →L[ℝ] H_e^{s - sₕ}(ℝ)`. -/
def opH (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - sₕ) :=
  physMultiplierOfBound s sₕ hA.differentiable_H.continuous.aestronglyMeasurable hA.even_H
    hA.exists_smoothing_bound_GH.choose_spec.1
    (fun k ↦ (hA.exists_smoothing_bound_GH.choose_spec.2 k).2)

/-- Rescaled dispersion multiplier `M_ε(D) : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def opMEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  physMultOp s (continuous_rescaleSymbol hA.differentiable_M.continuous ε).aestronglyMeasurable
    (rescaleSymbol_even hA.even_M ε) hA.exists_bound_M.choose_spec.1
    (fun k ↦ hA.exists_bound_M.choose_spec.2 (ε * k))

/-- Rescaled multiplier `F_ε(D) : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def opFEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  physMultOp s (continuous_rescaleSymbol hA.differentiable_F.continuous ε).aestronglyMeasurable
    (rescaleSymbol_even hA.even_F ε) hA.exists_bound_F.choose_spec.1
    (fun k ↦ hA.exists_bound_F.choose_spec.2 (ε * k))

/-- Rescaled smoothing multiplier `G_ε(D) : H_e^{s - sₕ}(ℝ) →L[ℝ] H_e^s(ℝ)` for `0 < |ε| ≤ 1`. -/
def opGEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) :
    EvenRealBesselSpace (s - sₕ) →L[ℝ] EvenRealBesselSpace s :=
  (evenRealCopy (by ring : (s - sₕ) - (-sₕ) = s)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (physMultiplierOfBound (s - sₕ) (-sₕ)
      (continuous_rescaleSymbol hA.differentiable_G.continuous ε).aestronglyMeasurable
      (rescaleSymbol_even hA.even_G ε)
      (mul_nonneg hA.exists_smoothing_bound_GH.choose_spec.1 (Real.rpow_nonneg (abs_nonneg ε) _))
      (abs_G_rescale_le_bessel hA hA.exists_smoothing_bound_GH.choose_spec.1
        hA.exists_smoothing_bound_GH.choose_spec.2 hε0 hε1))

/-- Rescaled bounded multiplier `G_ε(D) : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)` (uniformly bounded in `ε`). -/
def opGEps0 (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  physMultOp s (continuous_rescaleSymbol hA.differentiable_G.continuous ε).aestronglyMeasurable
    (rescaleSymbol_even hA.even_G ε) hA.exists_smoothing_bound_GH.choose_spec.1
    (abs_G_rescale_le hA hA.exists_smoothing_bound_GH.choose_spec.2 ε)

/-- Rescaled order-`sₕ` multiplier `H_ε(D) : H_e^s(ℝ) →L[ℝ] H_e^{s - sₕ}(ℝ)` for `|ε| ≤ 1`. -/
def opHEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε1 : |ε| ≤ 1) : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - sₕ) :=
  physMultiplierOfBound s sₕ
    (continuous_rescaleSymbol hA.differentiable_H.continuous ε).aestronglyMeasurable
    (rescaleSymbol_even hA.even_H ε) hA.exists_smoothing_bound_GH.choose_spec.1
    (abs_H_rescale_le_bessel hA hA.exists_smoothing_bound_GH.choose_spec.1
      hA.exists_smoothing_bound_GH.choose_spec.2 hε1)

/-- The inverse-sum multiplier `(ω_ε + M_ε(D))⁻¹ : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def invSumOpEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  physMultOp s
    ((continuous_const.add (continuous_rescaleSymbol hA.differentiable_M.continuous ε)).inv₀
      (fun k ↦ (lt_of_lt_of_le hA.exists_pos_le_waveSpeed_add_M.choose_spec.1
        (hA.exists_pos_le_waveSpeed_add_M.choose_spec.2 ε k)).ne')).aestronglyMeasurable
    (fun k ↦ by simp [rescaleSymbol, mul_neg, hA.even_M (ε * k)])
    (inv_nonneg.mpr hA.exists_pos_le_waveSpeed_add_M.choose_spec.1.le)
    (fun k ↦ by
      have hm₃ := hA.exists_pos_le_waveSpeed_add_M.choose_spec.1
      have hge := hA.exists_pos_le_waveSpeed_add_M.choose_spec.2 ε k
      change |(waveSpeed M ε + rescaleSymbol M ε k)⁻¹| ≤ _
      rw [rescaleSymbol_def, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hm₃ hge))]
      exact inv_anti₀ hm₃ hge)

private theorem invDiffScaled_bound (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ)
    {ε : ℝ} (hε : ε ≠ 0) :
    ∃ C ≥ 0, ∀ k : ℝ, |ε ^ 2 / (waveSpeed M ε - rescaleSymbol M ε k)| ≤ C := by
  obtain ⟨C₀, hC₀, hsw⟩ := stefanov_wright_resolvent_bound hA
  have h2neg := hA.iteratedDeriv_two_M_zero_neg
  have hneg_pos : 0 < -iteratedDeriv 2 M 0 := by linarith
  refine ⟨C₀ * ε ^ 2 + 2 / (-iteratedDeriv 2 M 0), by positivity, fun k ↦ ?_⟩
  set a : ℝ := ε ^ 2 / (waveSpeed M ε - M (ε * k))
  set b : ℝ := 2 / (iteratedDeriv 2 M 0 * (1 + k ^ 2))
  have htri : |a| ≤ |a + b| + |b| := by simpa using abs_add_le (a + b) (-b)
  have h2 : |b| ≤ 2 / (-iteratedDeriv 2 M 0) := by
    dsimp [b]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
      abs_of_neg h2neg, abs_of_pos (by positivity : (0 : ℝ) < 1 + k ^ 2)]
    exact div_le_div_of_nonneg_left (by norm_num) hneg_pos
      (le_mul_of_one_le_right hneg_pos.le (by linarith [sq_nonneg k]))
  exact htri.trans (add_le_add (hsw ε hε k) h2)

/-- The scaled resolvent multiplier `ε^2 (ω_ε - M_ε(D))⁻¹ : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def invDiffScaledOpEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  physMultOp s (continuous_const.div (continuous_const.sub
      (continuous_rescaleSymbol hA.differentiable_M.continuous ε))
      (fun k ↦ (hA.waveSpeed_sub_M_pos hε k).ne')).aestronglyMeasurable
    (fun k ↦ by simp [rescaleSymbol, mul_neg, hA.even_M (ε * k)])
    (invDiffScaled_bound hA hε).choose_spec.1 (invDiffScaled_bound hA hε).choose_spec.2

/-- The combined scaled inverse operator `ε^2 (ω_ε^2 - M_ε(D)^2)⁻¹ : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def invSqDiffScaledOpEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  (invDiffScaledOpEps hA s hε).comp (invSumOpEps hA s ε)

/-- The unscaled left-hand side operator `(ω_ε^2 - M(D)^2) : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def sqDiffOp (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  (waveSpeed M ε ^ 2) • ContinuousLinearMap.id ℝ (EvenRealBesselSpace s) -
    (opM hA s).comp (opM hA s)

/-- The rescaled left-hand side operator `(ω_ε^2 - M_ε(D)^2) : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def sqDiffOpEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  (waveSpeed M ε ^ 2) • ContinuousLinearMap.id ℝ (EvenRealBesselSpace s) -
    (opMEps hA s ε).comp (opMEps hA s ε)

theorem invSqDiffScaledOpEps_def (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) : invSqDiffScaledOpEps hA s hε =
      (invDiffScaledOpEps hA s hε).comp (invSumOpEps hA s ε) := by rfl

theorem sqDiffOp_def (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ) :
    sqDiffOp hA s ε = (waveSpeed M ε ^ 2) • ContinuousLinearMap.id ℝ (EvenRealBesselSpace s) -
      (opM hA s).comp (opM hA s) := by rfl

theorem sqDiffOpEps_def (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ) :
    sqDiffOpEps hA s ε = (waveSpeed M ε ^ 2) • ContinuousLinearMap.id ℝ (EvenRealBesselSpace s) -
      (opMEps hA s ε).comp (opMEps hA s ε) := by rfl

@[simp] theorem sqDiffOp_apply (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ)
    (u : EvenRealBesselSpace s) :
    sqDiffOp hA s ε u = (waveSpeed M ε ^ 2) • u - opM hA s (opM hA s u) := by rfl

@[simp] theorem sqDiffOpEps_apply (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ)
    (u : EvenRealBesselSpace s) :
    sqDiffOpEps hA s ε u = (waveSpeed M ε ^ 2) • u - opMEps hA s ε (opMEps hA s ε u) := by rfl

@[simp] theorem invSqDiffScaledOpEps_apply (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ)
    (s : ℝ) {ε : ℝ} (hε : ε ≠ 0) (u : EvenRealBesselSpace s) :
    invSqDiffScaledOpEps hA s hε u = invDiffScaledOpEps hA s hε (invSumOpEps hA s ε u) := by rfl

/-- Weighted Fourier action of `opM`: `M(D) u` multiplies `𝓕 u.toLp` by `M(2π ξ)`. -/
theorem weightedFourierEquiv_opM (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    (u : EvenRealBesselSpace s) :
    𝓕 ((opM hA s u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ ((M (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultOp s _ _ _ _ u

/-- Weighted Fourier action of `opF`: `F(D) u` multiplies `𝓕 u.toLp` by `F(2π ξ)`. -/
theorem weightedFourierEquiv_opF (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    (u : EvenRealBesselSpace s) :
    𝓕 ((opF hA s u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ ((F (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultOp s _ _ _ _ u

/-- Weighted Fourier action of `opG`:
`G(D) u` multiplies `𝓕 u.toLp` by `(1 + ξ^2)^{sₕ/2} G(2π ξ)`. -/
theorem weightedFourierEquiv_opG (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    (u : EvenRealBesselSpace (s - sₕ)) :
    𝓕 ((opG hA s u : H^{s}(ℝ)).toLp) =ᵐ[volume] fun ξ : ℝ ↦
      (((1 + ξ ^ 2) ^ (-(-sₕ) / 2) * G (2 * Real.pi * ξ) : ℝ) : ℂ) *
        𝓕 (u : H^{s - sₕ}(ℝ)).toLp ξ := by
  dsimp only [opG]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, wf_copy]
  exact weightedFourierEquiv_physMultiplierOfBound (s - sₕ) (-sₕ) _ _ _ _ u

/-- Weighted Fourier action of `opG0`: `G(D) u` multiplies `𝓕 u.toLp` by `G(2π ξ)`. -/
theorem weightedFourierEquiv_opG0 (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    (u : EvenRealBesselSpace s) :
    𝓕 ((opG0 hA s u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ ((G (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultOp s _ _ _ _ u

/-- Weighted Fourier action of `opH`:
`H(D) u` multiplies `𝓕 u.toLp` by `(1 + ξ^2)^{-sₕ/2} H(2π ξ)`. -/
theorem weightedFourierEquiv_opH (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    (u : EvenRealBesselSpace s) :
    𝓕 ((opH hA s u : H^{s - sₕ}(ℝ)).toLp) =ᵐ[volume] fun ξ : ℝ ↦
      (((1 + ξ ^ 2) ^ (-sₕ / 2) * H (2 * Real.pi * ξ) : ℝ) : ℂ) *
        𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultiplierOfBound s sₕ _ _ _ _ u

/-- Weighted Fourier action of `opMEps`:
`M_ε(D) u` multiplies `𝓕 u.toLp` by `rescaleSymbol M ε (2π ξ)`. -/
theorem weightedFourierEquiv_opMEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ)
    (u : EvenRealBesselSpace s) :
    𝓕 ((opMEps hA s ε u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ ((rescaleSymbol M ε (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultOp s _ _ _ _ u

/-- Weighted Fourier action of `opFEps`:
`F_ε(D) u` multiplies `𝓕 u.toLp` by `rescaleSymbol F ε (2π ξ)`. -/
theorem weightedFourierEquiv_opFEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ)
    (u : EvenRealBesselSpace s) :
    𝓕 ((opFEps hA s ε u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ ((rescaleSymbol F ε (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultOp s _ _ _ _ u

/-- Weighted Fourier action of `opGEps`. -/
theorem weightedFourierEquiv_opGEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (u : EvenRealBesselSpace (s - sₕ)) :
    𝓕 ((opGEps hA s hε0 hε1 u : H^{s}(ℝ)).toLp) =ᵐ[volume] fun ξ : ℝ ↦
      (((1 + ξ ^ 2) ^ (-(-sₕ) / 2) * rescaleSymbol G ε (2 * Real.pi * ξ) : ℝ) : ℂ) *
        𝓕 (u : H^{s - sₕ}(ℝ)).toLp ξ := by
  dsimp only [opGEps]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, wf_copy]
  exact weightedFourierEquiv_physMultiplierOfBound (s - sₕ) (-sₕ) _ _ _ _ u

/-- Weighted Fourier action of `opGEps0`:
`G_ε(D) u` multiplies `𝓕 u.toLp` by `rescaleSymbol G ε (2π ξ)`. -/
theorem weightedFourierEquiv_opGEps0 (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ)
    (u : EvenRealBesselSpace s) :
    𝓕 ((opGEps0 hA s ε u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ ((rescaleSymbol G ε (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultOp s _ _ _ _ u

/-- Weighted Fourier action of `opHEps`. -/
theorem weightedFourierEquiv_opHEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε1 : |ε| ≤ 1) (u : EvenRealBesselSpace s) :
    𝓕 ((opHEps hA s hε1 u : H^{s - sₕ}(ℝ)).toLp) =ᵐ[volume] fun ξ : ℝ ↦
      (((1 + ξ ^ 2) ^ (-sₕ / 2) * rescaleSymbol H ε (2 * Real.pi * ξ) : ℝ) : ℂ) *
        𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultiplierOfBound s sₕ _ _ _ _ u

/-- Weighted Fourier action of `invSumOpEps`. -/
theorem weightedFourierEquiv_invSumOpEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ)
    (s ε : ℝ) (u : EvenRealBesselSpace s) :
    𝓕 ((invSumOpEps hA s ε u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ (((waveSpeed M ε + rescaleSymbol M ε (2 * Real.pi * ξ))⁻¹ : ℝ) : ℂ) *
        𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultOp s _ _ _ _ u

/-- Weighted Fourier action of `invDiffScaledOpEps`. -/
theorem weightedFourierEquiv_invDiffScaledOpEps
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (u : EvenRealBesselSpace s) :
    𝓕 ((invDiffScaledOpEps hA s hε u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ ((ε ^ 2 / (waveSpeed M ε - rescaleSymbol M ε (2 * Real.pi * ξ)) : ℝ) : ℂ) *
        𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultOp s _ _ _ _ u

/-- Uniform operator norm bound for `opFEps hA s ε` across all `ε : ℝ`. -/
theorem exists_norm_opFEps_le (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    ∃ C ≥ 0, ∀ ε : ℝ, ‖opFEps hA s ε‖ ≤ C :=
  ⟨hA.exists_bound_F.choose, hA.exists_bound_F.choose_spec.1, fun _ ↦ norm_physMultOp_le s _ _ _ _⟩

/-- Uniform operator norm bound for `opGEps0 hA s ε` across all `ε : ℝ`. -/
theorem exists_norm_opGEps0_le (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    ∃ C ≥ 0, ∀ ε : ℝ, ‖opGEps0 hA s ε‖ ≤ C :=
  ⟨hA.exists_smoothing_bound_GH.choose, hA.exists_smoothing_bound_GH.choose_spec.1,
    fun _ ↦ norm_physMultOp_le s _ _ _ _⟩

/-- Operator norm bound for `opGEps`: `‖G_ε‖_{H^{s - sₕ} → H^s} ≤ C |ε|^{-sₕ}` for `0 < |ε| ≤ 1`.
-/
theorem exists_norm_opGEps_le (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε0 : ε ≠ 0) → (hε1 : |ε| ≤ 1) →
      ‖opGEps hA s hε0 hε1‖ ≤ C * |ε| ^ (-sₕ) := by
  refine ⟨hA.exists_smoothing_bound_GH.choose, hA.exists_smoothing_bound_GH.choose_spec.1,
    fun ε hε0 hε1 ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hA.exists_smoothing_bound_GH.choose_spec.1 (Real.rpow_nonneg (abs_nonneg ε) _))
      fun u ↦ ?_⟩
  dsimp only [opGEps]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
  have hle := norm_physMultiplierOfBound_le (s - sₕ) (-sₕ)
    (continuous_rescaleSymbol hA.differentiable_G.continuous ε).aestronglyMeasurable
    (rescaleSymbol_even hA.even_G ε)
    (mul_nonneg hA.exists_smoothing_bound_GH.choose_spec.1 (Real.rpow_nonneg (abs_nonneg ε) _))
    (abs_G_rescale_le_bessel hA hA.exists_smoothing_bound_GH.choose_spec.1
      hA.exists_smoothing_bound_GH.choose_spec.2 hε0 hε1)
  rw [max_eq_right (by linarith [hA.sh_nonneg] : -sₕ ≤ 0), Real.rpow_zero, mul_one] at hle
  exact (physMultiplierOfBound (s - sₕ) (-sₕ) _ _ _ _).le_of_opNorm_le hle u

/-- Uniform operator norm bound for `opHEps hA s hε1` for `|ε| ≤ 1`. -/
theorem exists_norm_opHEps_le (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε1 : |ε| ≤ 1) → ‖opHEps hA s hε1‖ ≤ C :=
  ⟨hA.exists_smoothing_bound_GH.choose * (2 * Real.pi) ^ max sₕ 0,
    mul_nonneg hA.exists_smoothing_bound_GH.choose_spec.1 (Real.rpow_nonneg (by positivity) _),
    fun _ _ ↦ norm_physMultiplierOfBound_le s sₕ _ _ _ _⟩

/-- Uniform operator norm bound for `invSumOpEps hA s ε` across all `ε : ℝ`. -/
theorem exists_norm_invSumOpEps_le (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    ∃ C ≥ 0, ∀ ε : ℝ, ‖invSumOpEps hA s ε‖ ≤ C :=
  ⟨hA.exists_pos_le_waveSpeed_add_M.choose⁻¹,
    inv_nonneg.mpr hA.exists_pos_le_waveSpeed_add_M.choose_spec.1.le,
    fun _ ↦ norm_physMultOp_le s _ _ _ _⟩

/-- Exact algebraic inverse identity:
`(ω_ε^2 - M_ε^2) ∘ [ε^2 (ω_ε^2 - M_ε^2)⁻¹] = ε^2 • id` on `H_e^s(ℝ)` for every `ε ≠ 0`. -/
theorem sqDiffOpEps_comp_invSqDiffScaledOpEps
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    (sqDiffOpEps hA s ε).comp (invSqDiffScaledOpEps hA s hε) =
      (ε ^ 2) • ContinuousLinearMap.id ℝ (EvenRealBesselSpace s) := by
  ext1 u; apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  set w := invSqDiffScaledOpEps hA s hε u
  have hL : 𝓕 ((sqDiffOpEps hA s ε w : H^{s}(ℝ)).toLp) =
      ((waveSpeed M ε ^ 2 : ℝ) : ℂ) • 𝓕 (w : H^{s}(ℝ)).toLp -
        𝓕 ((opMEps hA s ε (opMEps hA s ε w) : H^{s}(ℝ)).toLp) := by
    rw [sqDiffOpEps_def]
    exact (wf_sub s ((waveSpeed M ε ^ 2) • w) (opMEps hA s ε (opMEps hA s ε w))).trans
      (by rw [wf_smul])
  have hR : 𝓕 (((ε ^ 2) • u : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp =
      ((ε ^ 2 : ℝ) : ℂ) • 𝓕 (u : H^{s}(ℝ)).toLp := wf_smul s (ε ^ 2) u
  filter_upwards [Lp.coeFn_sub (((waveSpeed M ε ^ 2 : ℝ) : ℂ) • 𝓕 (w : H^{s}(ℝ)).toLp)
      (𝓕 ((opMEps hA s ε (opMEps hA s ε w) : H^{s}(ℝ)).toLp)),
    Lp.coeFn_smul ((waveSpeed M ε ^ 2 : ℝ) : ℂ) (𝓕 (w : H^{s}(ℝ)).toLp),
    Lp.coeFn_smul ((ε ^ 2 : ℝ) : ℂ) (𝓕 (u : H^{s}(ℝ)).toLp),
    weightedFourierEquiv_opMEps hA s ε (opMEps hA s ε w),
    weightedFourierEquiv_opMEps hA s ε w,
    weightedFourierEquiv_invDiffScaledOpEps hA s hε (invSumOpEps hA s ε u),
    weightedFourierEquiv_invSumOpEps hA s ε u] with ξ hsub hs1 hs2 hm2 hm1 hd hsum
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, weightedFourierEquiv_apply] at *
  change 𝓕 ((sqDiffOpEps hA s ε w : H^{s}(ℝ)).toLp) ξ =
    𝓕 (((ε ^ 2) • u : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp ξ
  rw [hL, hR, hsub, Pi.sub_apply, hs1, hs2, smul_eq_mul, smul_eq_mul, hm2, hm1]
  have hw : 𝓕 (w : H^{s}(ℝ)).toLp ξ =
      ((ε ^ 2 / (waveSpeed M ε - rescaleSymbol M ε (2 * Real.pi * ξ)) : ℝ) : ℂ) *
        ((((waveSpeed M ε + rescaleSymbol M ε (2 * Real.pi * ξ))⁻¹ : ℝ) : ℂ) *
          𝓕 (u : H^{s}(ℝ)).toLp ξ) := by
    change 𝓕 ((invDiffScaledOpEps hA s hε (invSumOpEps hA s ε u) : H^{s}(ℝ)).toLp) ξ = _
    rw [hd, hsum]
  rw [hw]
  set k : ℝ := 2 * Real.pi * ξ
  have hdiff_ne : waveSpeed M ε - rescaleSymbol M ε k ≠ 0 := (hA.waveSpeed_sub_M_pos hε k).ne'
  have hsum_ne : waveSpeed M ε + rescaleSymbol M ε k ≠ 0 :=
    (lt_of_lt_of_le hA.exists_pos_le_waveSpeed_add_M.choose_spec.1
      (hA.exists_pos_le_waveSpeed_add_M.choose_spec.2 ε k)).ne'
  have hreal : (waveSpeed M ε ^ 2 - rescaleSymbol M ε k * rescaleSymbol M ε k) *
      ((ε ^ 2 / (waveSpeed M ε - rescaleSymbol M ε k)) *
        (waveSpeed M ε + rescaleSymbol M ε k)⁻¹) = ε ^ 2 := by
    field_simp [hdiff_ne, hsum_ne]; ring
  have hC := congrArg Complex.ofReal hreal
  push_cast at hC ⊢; linear_combination 𝓕 (u : H^{s}(ℝ)).toLp ξ * hC

/-- Left-inverse algebraic identity:
`[ε^2 (ω_ε^2 - M_ε^2)⁻¹] ∘ (ω_ε^2 - M_ε^2) = ε^2 • id` on `H_e^s(ℝ)` for every `ε ≠ 0`. -/
theorem invSqDiffScaledOpEps_comp_sqDiffOpEps
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    (invSqDiffScaledOpEps hA s hε).comp (sqDiffOpEps hA s ε) =
      (ε ^ 2) • ContinuousLinearMap.id ℝ (EvenRealBesselSpace s) := by
  ext1 u; apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  set w := sqDiffOpEps hA s ε u
  have hw_eq : 𝓕 ((w : H^{s}(ℝ)).toLp) =
      ((waveSpeed M ε ^ 2 : ℝ) : ℂ) • 𝓕 (u : H^{s}(ℝ)).toLp -
        𝓕 ((opMEps hA s ε (opMEps hA s ε u) : H^{s}(ℝ)).toLp) := by
    change 𝓕 ((sqDiffOpEps hA s ε u : H^{s}(ℝ)).toLp) = _
    rw [sqDiffOpEps_def]
    exact (wf_sub s ((waveSpeed M ε ^ 2) • u) (opMEps hA s ε (opMEps hA s ε u))).trans
      (by rw [wf_smul])
  have hR : 𝓕 (((ε ^ 2) • u : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp =
      ((ε ^ 2 : ℝ) : ℂ) • 𝓕 (u : H^{s}(ℝ)).toLp := wf_smul s (ε ^ 2) u
  filter_upwards [weightedFourierEquiv_invDiffScaledOpEps hA s hε (invSumOpEps hA s ε w),
    weightedFourierEquiv_invSumOpEps hA s ε w,
    Lp.coeFn_sub (((waveSpeed M ε ^ 2 : ℝ) : ℂ) • 𝓕 (u : H^{s}(ℝ)).toLp)
      (𝓕 ((opMEps hA s ε (opMEps hA s ε u) : H^{s}(ℝ)).toLp)),
    Lp.coeFn_smul ((waveSpeed M ε ^ 2 : ℝ) : ℂ) (𝓕 (u : H^{s}(ℝ)).toLp),
    Lp.coeFn_smul ((ε ^ 2 : ℝ) : ℂ) (𝓕 (u : H^{s}(ℝ)).toLp),
    weightedFourierEquiv_opMEps hA s ε (opMEps hA s ε u),
    weightedFourierEquiv_opMEps hA s ε u] with ξ hd hsum hsub hs1 hs2 hm2 hm1
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, weightedFourierEquiv_apply] at *
  change 𝓕 ((invDiffScaledOpEps hA s hε (invSumOpEps hA s ε w) : H^{s}(ℝ)).toLp) ξ =
    𝓕 (((ε ^ 2) • u : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp ξ
  rw [hd, hsum, hw_eq, hsub, Pi.sub_apply, hs1, smul_eq_mul, hm2, hm1, hR, hs2, smul_eq_mul]
  set k : ℝ := 2 * Real.pi * ξ
  have hdiff_ne : waveSpeed M ε - rescaleSymbol M ε k ≠ 0 := (hA.waveSpeed_sub_M_pos hε k).ne'
  have hsum_ne : waveSpeed M ε + rescaleSymbol M ε k ≠ 0 :=
    (lt_of_lt_of_le hA.exists_pos_le_waveSpeed_add_M.choose_spec.1
      (hA.exists_pos_le_waveSpeed_add_M.choose_spec.2 ε k)).ne'
  have hreal : (ε ^ 2 / (waveSpeed M ε - rescaleSymbol M ε k)) *
      ((waveSpeed M ε + rescaleSymbol M ε k)⁻¹ *
        (waveSpeed M ε ^ 2 - rescaleSymbol M ε k * rescaleSymbol M ε k)) = ε ^ 2 := by
    field_simp [hdiff_ne, hsum_ne]; ring
  have hC := congrArg Complex.ofReal hreal
  push_cast at hC ⊢; linear_combination 𝓕 (u : H^{s}(ℝ)).toLp ξ * hC

/-- Commutation of `invSumOpEps hA s ε` and `J_{\mathrm{phys}}^{-2}` on `H_e^s(ℝ)`. -/
theorem invSumOpEps_physBessel_inv_two_comm
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s ε : ℝ) (u : EvenRealBesselSpace s) :
    invSumOpEps hA s ε ((physBesselEquiv s 2).symm
        (evenRealInclusion (by linarith : s - 2 ≤ s) u)) =
      (physBesselEquiv s 2).symm (evenRealInclusion (by linarith : s - 2 ≤ s)
        (invSumOpEps hA s ε u)) := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_invSumOpEps hA s ε
      ((physBesselEquiv s 2).symm (evenRealInclusion (by linarith : s - 2 ≤ s) u)),
    weightedFourierEquiv_physBessel_inv_two s u,
    weightedFourierEquiv_physBessel_inv_two s (invSumOpEps hA s ε u),
    weightedFourierEquiv_invSumOpEps hA s ε u] with ξ a1 a2 b1 b2
  simp only [weightedFourierEquiv_apply] at a1 a2 b1 b2 ⊢; rw [a1, a2, b1, b2]; ring

/-- Compatibility of `opGEps` and `opGEps0` along the canonical inclusion `H_e^s ↪ H_e^{s-sₕ}`. -/
theorem opGEps_comp_evenRealInclusion (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (u : EvenRealBesselSpace s) :
    opGEps hA s hε0 hε1 (evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) u) =
      opGEps0 hA s ε u := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_opGEps hA s hε0 hε1
      (evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) u),
    weightedFourierEquiv_evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) u,
    weightedFourierEquiv_opGEps0 hA s ε u] with ξ a1 a2 a3
  simp only [weightedFourierEquiv_apply] at a1 a2 a3 ⊢
  rw [a1, a2, a3, ← mul_assoc]; congr 1; rw [← Complex.ofReal_mul]; congr 1
  have hpow : (1 + ξ ^ 2) ^ (-(-sₕ) / 2) * (1 + ξ ^ 2) ^ ((s - sₕ - s) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
      show -(-sₕ) / 2 + (s - sₕ - s) / 2 = 0 by ring, Real.rpow_zero]
  linear_combination rescaleSymbol G ε (2 * Real.pi * ξ) * hpow

/-- Spatial-dilation conjugation for `opMEps`: `S_ε ∘ M_ε = M ∘ S_ε`. -/
theorem evenRealDilation_opMEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (u : EvenRealBesselSpace s) :
    evenRealDilation s hε (opMEps hA s ε u) = opM hA s (evenRealDilation s hε u) :=
  evenRealDilation_physMultOp s hA.differentiable_M.continuous.aestronglyMeasurable hA.even_M
    hA.exists_bound_M.choose_spec.1 hA.exists_bound_M.choose_spec.2 hε
    (continuous_rescaleSymbol hA.differentiable_M.continuous ε).aestronglyMeasurable
    (fun k ↦ hA.exists_bound_M.choose_spec.2 (ε * k)) u

/-- Spatial-dilation conjugation for `sqDiffOpEps`: `S_ε ∘ (ω_ε^2 - M_ε^2) = (ω_ε^2 - M^2) ∘ S_ε`.
-/
theorem evenRealDilation_sqDiffOpEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (u : EvenRealBesselSpace s) :
    evenRealDilation s hε (sqDiffOpEps hA s ε u) =
      sqDiffOp hA s ε (evenRealDilation s hε u) := by
  simp only [sqDiffOpEps_apply, sqDiffOp_apply, map_sub, map_smul, evenRealDilation_opMEps]

/-- Spatial-dilation conjugation for `opFEps`: `S_ε ∘ F_ε = F ∘ S_ε`. -/
theorem evenRealDilation_opFEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (u : EvenRealBesselSpace s) :
    evenRealDilation s hε (opFEps hA s ε u) = opF hA s (evenRealDilation s hε u) :=
  evenRealDilation_physMultOp s hA.differentiable_F.continuous.aestronglyMeasurable hA.even_F
    hA.exists_bound_F.choose_spec.1 hA.exists_bound_F.choose_spec.2 hε
    (continuous_rescaleSymbol hA.differentiable_F.continuous ε).aestronglyMeasurable
    (fun k ↦ hA.exists_bound_F.choose_spec.2 (ε * k)) u

/-- Spatial-dilation conjugation for `opHEps`: `S_ε ∘ H_ε = H ∘ S_ε`. -/
theorem evenRealDilation_opHEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (u : EvenRealBesselSpace s) :
    evenRealDilation (s - sₕ) hε0 (opHEps hA s hε1 u) = opH hA s (evenRealDilation s hε0 u) :=
  evenRealDilation_physMultiplierOfBound s sₕ
    hA.differentiable_H.continuous.aestronglyMeasurable hA.even_H
    hA.exists_smoothing_bound_GH.choose_spec.1 hA.exists_smoothing_bound_GH.choose_spec.1
    (fun k ↦ (hA.exists_smoothing_bound_GH.choose_spec.2 k).2) hε0
    (continuous_rescaleSymbol hA.differentiable_H.continuous ε).aestronglyMeasurable
    (abs_H_rescale_le_bessel hA hA.exists_smoothing_bound_GH.choose_spec.1
      hA.exists_smoothing_bound_GH.choose_spec.2 hε1) u

private theorem evenRealDilation_evenRealCopy {s₁ s₂ : ℝ} (h : s₁ = s₂) {ε : ℝ} (hε : ε ≠ 0)
    (w : EvenRealBesselSpace s₁) :
    evenRealDilation s₂ hε (evenRealCopy h w) = evenRealCopy h (evenRealDilation s₁ hε w) := by
  subst h; simp

/-- Spatial-dilation conjugation for `opGEps`: `S_ε ∘ G_ε = G ∘ S_ε`. -/
theorem evenRealDilation_opGEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (u : EvenRealBesselSpace (s - sₕ)) :
    evenRealDilation s hε0 (opGEps hA s hε0 hε1 u) =
      opG hA s (evenRealDilation (s - sₕ) hε0 u) := by
  dsimp only [opGEps, opG]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [evenRealDilation_evenRealCopy]; congr 1
  exact evenRealDilation_physMultiplierOfBound (s - sₕ) (-sₕ)
    hA.differentiable_G.continuous.aestronglyMeasurable hA.even_G
    hA.exists_smoothing_bound_GH.choose_spec.1
    (mul_nonneg hA.exists_smoothing_bound_GH.choose_spec.1 (Real.rpow_nonneg (abs_nonneg ε) _))
    (fun k ↦ (hA.exists_smoothing_bound_GH.choose_spec.2 k).1) hε0
    (continuous_rescaleSymbol hA.differentiable_G.continuous ε).aestronglyMeasurable
    (abs_G_rescale_le_bessel hA hA.exists_smoothing_bound_GH.choose_spec.1
      hA.exists_smoothing_bound_GH.choose_spec.2 hε0 hε1) u

end AdmissibleOperators

/-! ### Trilinear operator rescaling and Assumption 2 -/

section Trilinear

/-- Dilation-rescaled trilinear operator `T_ε(f, g, h) = S_{ε⁻¹}(T(S_ε f, S_ε g, S_ε h))`. -/
def rescaleTrilinear {s : ℝ}
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) {ε : ℝ} (hε : ε ≠ 0) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  let S := (evenRealDilation s hε).toContinuousLinearMap
  let Sinv := (evenRealDilation s (inv_ne_zero hε)).toContinuousLinearMap
  let post2 := (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s) (EvenRealBesselSpace s)
      (EvenRealBesselSpace s) Sinv).comp ((ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s)
      (EvenRealBesselSpace s) (EvenRealBesselSpace s)).flip S)
  let post1 := (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s)
      (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
      (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) post2).comp ((ContinuousLinearMap.compL ℝ
      (EvenRealBesselSpace s) (EvenRealBesselSpace s)
      (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)).flip S)
  (post1.comp T).comp S

@[simp] theorem rescaleTrilinear_apply {s : ℝ}
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    {ε : ℝ} (hε : ε ≠ 0) (f g h : EvenRealBesselSpace s) :
    rescaleTrilinear T hε f g h = evenRealDilation s (inv_ne_zero hε)
      (T (evenRealDilation s hε f) (evenRealDilation s hε g) (evenRealDilation s hε h)) := by rfl

/-- Spatial-dilation equivariance: `S_ε (T_ε(f, g, h)) = T(S_ε f, S_ε g, S_ε h)`. -/
theorem evenRealDilation_rescaleTrilinear {s : ℝ}
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    {ε : ℝ} (hε : ε ≠ 0) (f g h : EvenRealBesselSpace s) :
    evenRealDilation s hε (rescaleTrilinear T hε f g h) =
      T (evenRealDilation s hε f) (evenRealDilation s hε g) (evenRealDilation s hε h) := by
  rw [rescaleTrilinear_apply, ← evenRealDilation_symm s hε, ContinuousLinearEquiv.apply_symm_apply]

/-- Trilinear operator norm bound `‖T_ε f g h‖ ≤ ‖T_ε‖ ‖f‖ ‖g‖ ‖h‖`. -/
theorem norm_rescaleTrilinear_le {s : ℝ}
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    {ε : ℝ} (hε : ε ≠ 0) (f g h : EvenRealBesselSpace s) :
    ‖rescaleTrilinear T hε f g h‖ ≤ ‖rescaleTrilinear T hε‖ * ‖f‖ * ‖g‖ * ‖h‖ :=
  calc ‖rescaleTrilinear T hε f g h‖
      ≤ ‖rescaleTrilinear T hε f g‖ * ‖h‖ := (rescaleTrilinear T hε f g).le_opNorm h
    _ ≤ (‖rescaleTrilinear T hε f‖ * ‖g‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right ((rescaleTrilinear T hε f).le_opNorm g) (norm_nonneg h)
    _ ≤ ((‖rescaleTrilinear T hε‖ * ‖f‖) * ‖g‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((rescaleTrilinear T hε).le_opNorm f) (norm_nonneg g))
          (norm_nonneg h)

/-- Assumption 2: admissibility of a bounded trilinear operator `T`
on `H_e^s(ℝ)` with `sₜ < 2`, `‖T_ε‖ ≤ C |ε|^{-sₜ}`, and `‖T_ε(σ, σ, σ)‖_{H^s} = o(1 / |ε|)`. -/
def IsAdmissibleTrilinearOp {s : ℝ} (γ : ℝ) (sₜ : ℝ)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) : Prop :=
  sₜ < 2 ∧
  (∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → |ε| ≤ 1 → ‖rescaleTrilinear T hε‖ ≤ C * |ε| ^ (-sₜ)) ∧
  Tendsto (fun ε : ℝ ↦ if hε : ε ≠ 0 then
    |ε| * ‖rescaleTrilinear T hε (kdvSoliton γ s) (kdvSoliton γ s) (kdvSoliton γ s)‖ else 0)
    (𝓝[≠] 0) (𝓝 0)

theorem isAdmissibleTrilinearOp_iff {s : ℝ} (γ : ℝ) (sₜ : ℝ)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) :
    IsAdmissibleTrilinearOp γ sₜ T ↔
      sₜ < 2 ∧
      (∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → |ε| ≤ 1 → ‖rescaleTrilinear T hε‖ ≤ C * |ε| ^ (-sₜ)) ∧
      Tendsto (fun ε : ℝ ↦ if hε : ε ≠ 0 then
        |ε| * ‖rescaleTrilinear T hε (kdvSoliton γ s) (kdvSoliton γ s) (kdvSoliton γ s)‖ else 0)
        (𝓝[≠] 0) (𝓝 0) := Iff.rfl

theorem IsAdmissibleTrilinearOp.st_lt_two {s γ sₜ : ℝ}
    {T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s}
    (hT : IsAdmissibleTrilinearOp γ sₜ T) : sₜ < 2 := hT.1

theorem IsAdmissibleTrilinearOp.exists_opNorm_bound {s γ sₜ : ℝ}
    {T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s}
    (hT : IsAdmissibleTrilinearOp γ sₜ T) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → |ε| ≤ 1 → ‖rescaleTrilinear T hε‖ ≤ C * |ε| ^ (-sₜ) :=
  hT.2.1

theorem IsAdmissibleTrilinearOp.tendsto_soliton {s γ sₜ : ℝ}
    {T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s}
    (hT : IsAdmissibleTrilinearOp γ sₜ T) :
    Tendsto (fun ε : ℝ ↦ if hε : ε ≠ 0 then
      |ε| * ‖rescaleTrilinear T hε (kdvSoliton γ s) (kdvSoliton γ s) (kdvSoliton γ s)‖ else 0)
      (𝓝[≠] 0) (𝓝 0) := hT.2.2

/-- Cubic Banach-algebra multiplication `(f, g, h) ↦ (1 / 2) • (f · g · h)` on `H_e^s(ℝ)`. -/
def cubicAlgMul {s : ℝ} (hs : (1 / 2 : ℝ) < s) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  (1 / 2 : ℝ) • ((ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s) (EvenRealBesselSpace s)
      (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) (evenRealAlgMul hs)).comp
      (evenRealAlgMul hs))

@[simp] theorem cubicAlgMul_apply {s : ℝ} (hs : (1 / 2 : ℝ) < s) (f g h : EvenRealBesselSpace s) :
    cubicAlgMul hs f g h = (1 / 2 : ℝ) • evenRealAlgMul hs (evenRealAlgMul hs f g) h := by rfl

/-- `cubicAlgMul` is invariant under spatial dilation rescaling. -/
theorem rescaleTrilinear_cubicAlgMul {s : ℝ} (hs : (1 / 2 : ℝ) < s) {ε : ℝ} (hε : ε ≠ 0) :
    rescaleTrilinear (cubicAlgMul hs) hε = cubicAlgMul hs := by
  ext f g h
  rw [rescaleTrilinear_apply, cubicAlgMul_apply, cubicAlgMul_apply,
    ← evenRealAlgMul_evenRealDilation hs hε, ← evenRealAlgMul_evenRealDilation hs hε,
    map_smul, ← evenRealDilation_symm s hε, ContinuousLinearEquiv.symm_apply_apply]

/-- Non-vacuity witness: `cubicAlgMul hs` satisfies `IsAdmissibleTrilinearOp γ 0`. -/
theorem isAdmissibleTrilinearOp_cubicAlgMul {s : ℝ} (hs : (1 / 2 : ℝ) < s) (γ : ℝ) :
    IsAdmissibleTrilinearOp γ 0 (cubicAlgMul hs) := by
  rw [isAdmissibleTrilinearOp_iff]
  refine ⟨by norm_num, ⟨‖cubicAlgMul hs‖, norm_nonneg (cubicAlgMul hs), fun ε hε _ ↦ ?_⟩, ?_⟩
  · rw [rescaleTrilinear_cubicAlgMul hs hε]; simp
  · have hlim : Tendsto (fun ε : ℝ ↦
        |ε| * ‖cubicAlgMul hs (kdvSoliton γ s) (kdvSoliton γ s) (kdvSoliton γ s)‖)
        (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ |ε|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using h0.mul_const ‖cubicAlgMul hs (kdvSoliton γ s) (kdvSoliton γ s) (kdvSoliton γ s)‖
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
    simp [hε, rescaleTrilinear_cubicAlgMul hs hε]

/-- Non-tautology witness: for `sₜ = 2`, no trilinear operator satisfies
`IsAdmissibleTrilinearOp γ 2 T`. -/
theorem exists_not_isAdmissibleTrilinearOp (s γ : ℝ) :
    ∃ sₜ : ℝ, ∃ T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s, ¬ IsAdmissibleTrilinearOp γ sₜ T :=
  ⟨2, 0, fun h ↦ lt_irrefl 2 h.st_lt_two⟩

end Trilinear

end Papers.arxiv_2011_09543

end
