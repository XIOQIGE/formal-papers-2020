module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, "Directed harmonic currents
   near non-hyperbolic linearized singularities", arXiv:2011.05909v1,
   https://arxiv.org/abs/2011.05909, DOI: https://doi.org/10.1017/etds.2022.46. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Leafwise Harmonic Disintegration on Flow Boxes

This module proves, completely under standard Lean axioms, the two-dimensional Weyl regularity
theorem for positive Borel measures on open subsets of `ℂ` and the Berndtsson–Sibony leafwise
harmonic disintegration theorem on open subsets and product flow boxes in `ℂ × ℂ`.

Given a finite positive Borel measure `ν` supported on an open set `W ⊆ ℂ × ℂ` that is weakly
harmonic along horizontal `ℂ`-slices against smooth compactly supported product test functions, we
disintegrate `ν` along `Prod.snd : ℂ × ℂ → ℂ` and construct a jointly measurable nonnegative
density `h : ℂ → ℂ → ℝ` such that `ζ ↦ h α ζ` is harmonic on every horizontal slice `W_α` and
reconstructs the fiber measures against planar Lebesgue measure. Specializing to a connected flow
box `B ×ˢ T_dom` with basepoint `b₀ ∈ B` yields the strictly positive normalized representation
with `h α b₀ = 1` together with full uniqueness of the transversal measure and almost-everywhere
uniqueness of the leafwise harmonic densities.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05909

open MeasureTheory ProbabilityTheory Filter Metric Set InnerProductSpace Laplacian
open TopologicalSpace
open scoped Topology ENNReal ContDiff CompactlySupported

/-! ### Smooth Radial Bump Family and One-Dimensional Radial Potentials on `ℂ` -/

private def radialProfileRaw (s : ℝ) : ℝ := Real.smoothTransition (2 - 2 * s)

private lemma contDiff_norm_sq_complex : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ ‖z‖ ^ 2) := by
  have h_eq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ z.re * z.re + z.im * z.im := by
    ext z; rw [Complex.sq_norm, Complex.normSq_apply]
  rw [h_eq]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

private def radialMass₀ : ℝ := ∫ z : ℂ, radialProfileRaw (‖z‖ ^ 2)

private lemma radialMass₀_pos : 0 < radialMass₀ := by
  have h_cd : ContDiff ℝ (⊤ : ℕ∞) radialProfileRaw :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have h_cs : HasCompactSupport (fun z : ℂ ↦ radialProfileRaw (‖z‖ ^ 2)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) fun z hz ↦ by
      rw [Function.mem_support] at hz; rw [mem_closedBall_zero_iff]
      refine le_of_not_gt fun h_gt ↦ hz ?_
      unfold radialProfileRaw; exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have h_int : Integrable (fun z : ℂ ↦ radialProfileRaw (‖z‖ ^ 2)) (volume : Measure ℂ) :=
    (h_cd.comp contDiff_norm_sq_complex).continuous.integrable_of_hasCompactSupport h_cs
  calc (0 : ℝ)
    _ < (volume : Measure ℂ).real (ball (0 : ℂ) (1 / 2)) :=
        ENNReal.toReal_pos (measure_ball_pos volume (0 : ℂ) (by positivity)).ne'
          measure_ball_lt_top.ne
    _ = ∫ _ in ball (0 : ℂ) (1 / 2), (1 : ℝ) := by simp
    _ ≤ ∫ z in ball (0 : ℂ) (1 / 2), radialProfileRaw (‖z‖ ^ 2) :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne)) h_int.integrableOn
          measurableSet_ball fun z hz ↦ by
            rw [mem_ball_zero_iff] at hz
            exact (Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg z])).ge
    _ ≤ ∫ z : ℂ, radialProfileRaw (‖z‖ ^ 2) :=
        setIntegral_le_integral h_int
          (Filter.Eventually.of_forall fun _ ↦ Real.smoothTransition.nonneg _)

private def radialProfile (s : ℝ) : ℝ := radialMass₀⁻¹ * radialProfileRaw s

private lemma contDiff_radialProfile : ContDiff ℝ (⊤ : ℕ∞) radialProfile :=
  contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private def scaledProfile (ε s : ℝ) : ℝ := ε⁻¹ ^ 2 * radialProfile (ε⁻¹ ^ 2 * s)

private lemma contDiff_scaledProfile (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledProfile ε) :=
  contDiff_const.mul (contDiff_radialProfile.comp (contDiff_const.mul contDiff_id))

private lemma scaledProfile_eq_const_of_le {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ (ε / 2) ^ 2) :
    scaledProfile ε s = scaledProfile ε 0 := by
  have h_le : ε⁻¹ ^ 2 * s ≤ 1 / 2 := by
    have h_q : ε⁻¹ ^ 2 * (ε / 2) ^ 2 = 1 / 4 := by field_simp [hε.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg ε⁻¹)]
  simp only [scaledProfile, radialProfile, radialProfileRaw, mul_zero, sub_zero]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by norm_num)]

private lemma scaledProfile_eq_zero_of_ge {ε s : ℝ} (hε : 0 < ε) (hs : ε ^ 2 ≤ s) :
    scaledProfile ε s = 0 := by
  have h1 : 1 ≤ ε⁻¹ ^ 2 * s := by
    rw [inv_pow, ← div_eq_inv_mul, one_le_div (sq_pos_of_pos hε)]; exact hs
  simp only [scaledProfile, radialProfile, radialProfileRaw]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, mul_zero]

private def radialBump (ε : ℝ) (z : ℂ) : ℝ := scaledProfile ε (‖z‖ ^ 2)

private lemma contDiff_radialBump (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radialBump ε) :=
  (contDiff_scaledProfile ε).comp contDiff_norm_sq_complex

private lemma radialBump_nonneg (ε : ℝ) (z : ℂ) : 0 ≤ radialBump ε z :=
  mul_nonneg (sq_nonneg _)
    (mul_nonneg (inv_nonneg.mpr radialMass₀_pos.le) (Real.smoothTransition.nonneg _))

private lemma radialBump_le (ε : ℝ) (z : ℂ) : radialBump ε z ≤ ε⁻¹ ^ 2 * radialMass₀⁻¹ :=
  mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _)
      (inv_nonneg.mpr radialMass₀_pos.le)).trans_eq (mul_one _))
    (sq_nonneg _)

private lemma radialBump_sub_comm (ε : ℝ) (w b : ℂ) :
    radialBump ε (w - b) = radialBump ε (b - w) := by simp [radialBump, scaledProfile, norm_sub_rev]

private lemma radialBump_eq_zero_of_le_norm {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : ε ≤ ‖z‖) :
    radialBump ε z = 0 := scaledProfile_eq_zero_of_ge hε (by nlinarith)

private lemma tsupport_radialBump_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (radialBump ε) ⊆ closedBall (0 : ℂ) ε := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hz; rw [mem_closedBall_zero_iff]
  exact le_of_not_gt fun h_gt ↦ hz (radialBump_eq_zero_of_le_norm hε h_gt.le)

private lemma hasCompactSupport_radialBump {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (radialBump ε) :=
  (isCompact_closedBall (0 : ℂ) ε).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_radialBump_subset hε)

private lemma integral_radialBump_sub {ε : ℝ} (hε : 0 < ε) (b : ℂ) :
    ∫ w : ℂ, radialBump ε (b - w) = 1 := by
  have h_norm : ∫ z : ℂ, radialProfile (‖z‖ ^ 2) = 1 := by
    change ∫ z : ℂ, radialMass₀⁻¹ * radialProfileRaw (‖z‖ ^ 2) = 1
    rw [integral_const_mul]; exact inv_mul_cancel₀ radialMass₀_pos.ne'
  rw [integral_sub_left_eq_self _ volume b,
    show radialBump ε = fun z : ℂ ↦ ε⁻¹ ^ 2 * radialProfile (‖(ε⁻¹ : ℝ) • z‖ ^ 2) by
      ext z; unfold radialBump scaledProfile
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_pow],
    integral_const_mul, Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℂ))
      (fun z : ℂ ↦ radialProfile (‖z‖ ^ 2)) ε⁻¹ (hR := inv_nonneg.mpr hε.le),
    Complex.finrank_real_complex, smul_eq_mul, h_norm, mul_one, inv_pow, inv_inv]
  exact inv_mul_cancel₀ (pow_ne_zero 2 hε.ne')

private lemma intervalIntegral_scaledProfile_eq {ε u : ℝ} (hε : 0 < ε) (hu : ε ^ 2 ≤ u) :
    ∫ s in (0 : ℝ)..u, scaledProfile ε s = ∫ σ in (0 : ℝ)..1, radialProfile σ := by
  have h_cont : Continuous (scaledProfile ε) := (contDiff_scaledProfile ε).continuous
  have h_tail : ∫ s in (ε ^ 2)..u, scaledProfile ε s = 0 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      rw [uIcc_of_le hu] at hs; exact scaledProfile_eq_zero_of_ge hε hs.1).trans
      intervalIntegral.integral_zero
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h_cont.intervalIntegrable 0 (ε ^ 2)) (h_cont.intervalIntegrable (ε ^ 2) u),
    h_tail, add_zero]
  unfold scaledProfile
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
    (fun σ ↦ radialProfile σ) (pow_ne_zero 2 (inv_ne_zero hε.ne')),
    mul_zero, show ε⁻¹ ^ 2 * ε ^ 2 = 1 by field_simp [hε.ne'], smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 (inv_ne_zero hε.ne')), one_mul]

private def profileDiff (ε₁ ε₂ s : ℝ) : ℝ := scaledProfile ε₂ s - scaledProfile ε₁ s

private lemma contDiff_profileDiff (ε₁ ε₂ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (profileDiff ε₁ ε₂) :=
  (contDiff_scaledProfile ε₂).sub (contDiff_scaledProfile ε₁)

private def profileQuotient (ε₁ ε₂ u : ℝ) : ℝ :=
  if u = 0 then profileDiff ε₁ ε₂ 0 else (∫ s in (0 : ℝ)..u, profileDiff ε₁ ε₂ s) / u

private lemma contDiff_profileQuotient {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) :
    ContDiff ℝ (⊤ : ℕ∞) (profileQuotient ε₁ ε₂) := by
  set I₁ : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, profileDiff ε₁ ε₂ s
  have hD_cont : Continuous (profileDiff ε₁ ε₂) := (contDiff_profileDiff ε₁ ε₂).continuous
  have hI₁_deriv : ∀ u, HasDerivAt I₁ (profileDiff ε₁ ε₂ u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hD_cont.intervalIntegrable 0 u)
      (hD_cont.stronglyMeasurableAtFilter _ _) hD_cont.continuousAt
  have hI₁_smooth : ContDiff ℝ (⊤ : ℕ∞) I₁ := contDiff_infty_iff_deriv.mpr
    ⟨fun u ↦ (hI₁_deriv u).differentiableAt,
      (funext fun u ↦ (hI₁_deriv u).deriv) ▸ contDiff_profileDiff ε₁ ε₂⟩
  rw [contDiff_iff_contDiffAt]; intro u
  rcases lt_or_ge u ((ε₁ / 2) ^ 2) with hu_lt | hu_ge
  · refine (contDiffAt_const (c := profileDiff ε₁ ε₂ 0)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu_lt] with v hv
    unfold profileQuotient; split_ifs with hv0; · rfl
    rw [(intervalIntegral.integral_congr (g := fun _ ↦ profileDiff ε₁ ε₂ 0) fun s hs ↦ by
        have hs_le : s ≤ (ε₁ / 2) ^ 2 := by
          rcases le_total 0 v with h0v | hv0'
          · rw [uIcc_of_le h0v] at hs; exact hs.2.trans (mem_Iio.mp hv).le
          · rw [uIcc_of_ge hv0'] at hs; exact hs.2.trans (sq_nonneg _)
        rw [profileDiff,
          scaledProfile_eq_const_of_le (hε₁.trans_le hε₁₂) (hs_le.trans (by nlinarith)),
          scaledProfile_eq_const_of_le hε₁ hs_le, profileDiff]),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ hv0]
  · have hu_pos : 0 < u := lt_of_lt_of_le (sq_pos_of_pos (half_pos hε₁)) hu_ge
    refine (hI₁_smooth.contDiffAt.div contDiffAt_id hu_pos.ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu_pos] with v hv
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hv.ne'

private def radialPotential (ε₁ ε₂ t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ u in (ε₂ ^ 2)..t, profileQuotient ε₁ ε₂ u

private lemma hasDerivAt_radialPotential {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) (t : ℝ) :
    HasDerivAt (radialPotential ε₁ ε₂) ((1 / 4 : ℝ) * profileQuotient ε₁ ε₂ t) t := by
  have hH : Continuous (profileQuotient ε₁ ε₂) := (contDiff_profileQuotient hε₁ hε₁₂).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable (ε₂ ^ 2) t)
    (hH.stronglyMeasurableAtFilter _ _) hH.continuousAt).const_mul (1 / 4 : ℝ)

private lemma contDiff_radialPotential {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) :
    ContDiff ℝ (⊤ : ℕ∞) (radialPotential ε₁ ε₂) :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_radialPotential hε₁ hε₁₂ t).differentiableAt,
    (funext fun t ↦ (hasDerivAt_radialPotential hε₁ hε₁₂ t).deriv) ▸
      contDiff_const.mul (contDiff_profileQuotient hε₁ hε₁₂)⟩

private lemma radialPotential_eq_zero_of_ge {ε₁ ε₂ t : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂)
    (ht : ε₂ ^ 2 ≤ t) : radialPotential ε₁ ε₂ t = 0 := by
  unfold radialPotential
  rw [(intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
    rw [uIcc_of_le ht] at hu
    have hu_pos : 0 < u := (sq_pos_of_pos (hε₁.trans_le hε₁₂)).trans_le hu.1
    rw [profileQuotient, ite_eq_right_iff.mpr fun h ↦ absurd h hu_pos.ne']; unfold profileDiff
    rw [intervalIntegral.integral_sub
        ((contDiff_scaledProfile ε₂).continuous.intervalIntegrable 0 u)
        ((contDiff_scaledProfile ε₁).continuous.intervalIntegrable 0 u),
      intervalIntegral_scaledProfile_eq (hε₁.trans_le hε₁₂) hu.1,
      intervalIntegral_scaledProfile_eq hε₁ ((by nlinarith : ε₁ ^ 2 ≤ ε₂ ^ 2).trans hu.1),
      sub_self, zero_div]).trans intervalIntegral.integral_zero, mul_zero]

private lemma laplacian_radialPotential_comp {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) (z : ℂ) :
    Δ (fun w : ℂ ↦ radialPotential ε₁ ε₂ (‖w‖ ^ 2)) z = radialBump ε₂ z - radialBump ε₁ z := by
  set Q := radialPotential ε₁ ε₂; set t := ‖z‖ ^ 2
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_radialPotential hε₁ hε₁₂
  rw [(hQ.of_le (by simp)).laplacian_comp_norm_sq z, Complex.finrank_real_complex]
  have h_lhs : HasDerivAt (fun u ↦ u * deriv Q u) (1 * deriv Q t + t * deriv (deriv Q) t) t :=
    (hasDerivAt_id t).mul ((contDiff_infty_iff_deriv.mp hQ).2.differentiable (by simp) t).hasDerivAt
  have h_eq_fun : (fun u ↦ u * deriv Q u) =
      fun u ↦ (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..u, profileDiff ε₁ ε₂ s := funext fun u ↦ by
    rw [(hasDerivAt_radialPotential hε₁ hε₁₂ u).deriv, ← mul_left_comm]
    unfold profileQuotient; split_ifs with hu; · subst hu; simp
    rw [mul_div_cancel₀ _ hu]
  have hD_cont : Continuous (profileDiff ε₁ ε₂) := (contDiff_profileDiff ε₁ ε₂).continuous
  rw [h_eq_fun] at h_lhs
  have h_deriv_eq := h_lhs.unique
    ((intervalIntegral.integral_hasDerivAt_right (hD_cont.intervalIntegrable 0 t)
      (hD_cont.stronglyMeasurableAtFilter _ _) hD_cont.continuousAt).const_mul (1 / 4 : ℝ))
  change 4 * t * deriv (deriv Q) t + 2 * (2 : ℕ) * deriv Q t = profileDiff ε₁ ε₂ t
  push_cast; linarith

private def ratComplex (c : ℚ × ℚ) : ℂ := (c.1 : ℂ) + (c.2 : ℂ) * Complex.I

private lemma exists_ratComplex_dist_lt (w : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℚ × ℚ, dist (ratComplex c) w < δ := by
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self w.re (half_pos hδ))
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (sub_lt_self w.im (half_pos hδ))
  have h_re : |(q₁ : ℝ) - w.re| < δ / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have h_im : |(q₂ : ℝ) - w.im| < δ / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨(q₁, q₂), ?_⟩
  rw [dist_eq_norm, show ratComplex (q₁, q₂) - w =
    (((q₁ : ℝ) - w.re : ℝ) : ℂ) + (((q₂ : ℝ) - w.im : ℝ) : ℂ) * Complex.I by
      apply Complex.ext <;> simp [ratComplex]]
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
  simp only [Real.norm_eq_abs]; linarith

private lemma tendsto_ratComplex_seq (w : ℂ) :
    ∃ c : ℕ → ℚ × ℚ, Tendsto (fun n ↦ ratComplex (c n)) atTop (𝓝 w) := by
  choose c hc using fun n : ℕ ↦ exists_ratComplex_dist_lt w (by positivity : (0 : ℝ) < 1 / (n + 1))
  exact ⟨c, Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N, hN⟩ := exists_nat_one_div_lt hε
    ⟨N, fun n hn ↦ (hc n).trans <| lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN⟩⟩

private def translatedPotential (w : ℂ) (ε₁ ε₂ : ℝ) (b : ℂ) : ℝ :=
  radialPotential ε₁ ε₂ (‖b - w‖ ^ 2)

private lemma contDiff_translatedPotential (w : ℂ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) :
    ContDiff ℝ (⊤ : ℕ∞) (translatedPotential w ε₁ ε₂) :=
  (contDiff_radialPotential hε₁ hε₁₂).comp
    (contDiff_norm_sq_complex.comp (contDiff_id.sub contDiff_const))

private lemma tsupport_translatedPotential_subset (w : ℂ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hε₁₂ : ε₁ ≤ ε₂) : tsupport (translatedPotential w ε₁ ε₂) ⊆ closedBall w ε₂ := by
  refine closure_minimal (fun b hb ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hb; rw [mem_closedBall, dist_eq_norm]
  exact le_of_not_gt fun h_gt ↦
    hb (radialPotential_eq_zero_of_ge hε₁ hε₁₂ (by nlinarith [hε₁.trans_le hε₁₂]))

private lemma hasCompactSupport_translatedPotential (w : ℂ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hε₁₂ : ε₁ ≤ ε₂) : HasCompactSupport (translatedPotential w ε₁ ε₂) :=
  (isCompact_closedBall w ε₂).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_translatedPotential_subset w hε₁ hε₁₂)

private lemma laplacian_translatedPotential (w : ℂ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂)
    (b : ℂ) :
    Δ (translatedPotential w ε₁ ε₂) b = radialBump ε₂ (w - b) - radialBump ε₁ (w - b) := by
  let f : ℂ → ℝ := fun z ↦ radialPotential ε₁ ε₂ (‖z‖ ^ 2)
  rw [show translatedPotential w ε₁ ε₂ = fun b' ↦ f (b' + (-w)) by
    ext; simp [translatedPotential, f, sub_eq_add_neg],
    congr_fun (TauCeti.laplacian_comp_add_right f (-w)) b]
  dsimp only [f]
  rw [← sub_eq_add_neg, laplacian_radialPotential_comp hε₁ hε₁₂ (b - w),
    radialBump_sub_comm ε₂ w b, radialBump_sub_comm ε₁ w b]

private def translatedBump (w : ℂ) (ε : ℝ) (b : ℂ) : ℝ := radialBump ε (w - b)

private lemma contDiff_translatedBump (w : ℂ) (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (translatedBump w ε) :=
  (contDiff_radialBump ε).comp (contDiff_const.sub contDiff_id)

private lemma tsupport_translatedBump_subset (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    tsupport (translatedBump w ε) ⊆ closedBall w ε := by
  refine closure_minimal (fun b hb ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hb; rw [mem_closedBall', dist_eq_norm]
  exact le_of_not_gt fun h_gt ↦ hb (radialBump_eq_zero_of_le_norm hε h_gt.le)

private lemma hasCompactSupport_translatedBump (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (translatedBump w ε) :=
  (isCompact_closedBall w ε).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_translatedBump_subset w hε)

private lemma laplacian_translatedBump (w : ℂ) (ε : ℝ) (b : ℂ) :
    Δ (translatedBump w ε) b = Δ (radialBump ε) (w - b) := by
  rw [show translatedBump w ε =
    (fun s : ℂ ↦ radialBump ε (s + w)) ∘ (LinearIsometryEquiv.neg ℝ (E := ℂ)) by
      ext; simp [translatedBump, neg_add_eq_sub],
    TauCeti.laplacian_comp_linearIsometryEquiv_right, TauCeti.laplacian_comp_add_right]
  simp [neg_add_eq_sub]

/-! ### Local Integrability, Thickening, and 2D Radial Weyl Regularity -/

private lemma integrable_of_continuous_tsupport_subset {κ : Measure ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hκK : κ K < ⊤) {f : ℂ → ℝ} (hf : Continuous f) (hfK : tsupport f ⊆ K) :
    Integrable f κ := by
  obtain ⟨C, hC⟩ := (HasCompactSupport.of_support_subset_isCompact hK
    ((subset_tsupport f).trans hfK)).exists_bound_of_continuous hf
  have _ : IsFiniteMeasure (κ.restrict K) := ⟨by simp [hκK]⟩
  have h_ind : K.indicator f = f := funext fun z ↦ by
    by_cases hz : z ∈ K; · exact indicator_of_mem hz f
    rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport fun h ↦ hz (hfK h)]
  rw [← h_ind, integrable_indicator_iff hK.isClosed.measurableSet]
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma setIntegral_eq_integral_of_tsupport_subset {κ : Measure ℂ} {B : Set ℂ}
    (hB : MeasurableSet B) {g : ℂ → ℝ} (hg : tsupport g ⊆ B) :
    ∫ z in B, g z ∂κ = ∫ z, g z ∂κ := by
  rw [← integral_indicator hB]; congr 1; ext z
  by_cases hz : z ∈ B; · exact indicator_of_mem hz g
  rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport fun h ↦ hz (hg h)]

private def weylDensity (B : Set ℂ) (κ : Measure ℂ) (w : ℂ) : ℝ := by
  classical
  exact if h : ∃ q : ℚ, 0 < q ∧ closedBall w (q : ℝ) ⊆ B then
    ∫ b, radialBump (h.choose : ℝ) (w - b) ∂κ else 0

private lemma weylDensity_nonneg (B : Set ℂ) (κ : Measure ℂ) (w : ℂ) : 0 ≤ weylDensity B κ w := by
  unfold weylDensity; split_ifs; · exact integral_nonneg fun _ ↦ radialBump_nonneg _ _
  exact le_rfl

private lemma weylDensity_eq_zero_of_notMem {B : Set ℂ} (κ : Measure ℂ) {w : ℂ} (hw : w ∉ B) :
    weylDensity B κ w = 0 := by
  unfold weylDensity; split_ifs with h
  · exact False.elim (hw (h.choose_spec.2
      (mem_closedBall_self (by exact_mod_cast h.choose_spec.1.le))))
  · rfl

private lemma measurable_of_continuousOn_zero_compl {B : Set ℂ} (hB : IsOpen B) {h : ℂ → ℝ}
    (hh_cont : ContinuousOn h B) (hh_zero : ∀ z ∉ B, h z = 0) : Measurable h := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  rw [show h ⁻¹' U = (B ∩ h ⁻¹' U) ∪ (Bᶜ ∩ h ⁻¹' U) by ext z; by_cases hz : z ∈ B <;> simp [hz]]
  refine MeasurableSet.union ?_ ?_
  · obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp hh_cont U hU
    rw [inter_comm, hV_eq]; exact hV_open.measurableSet.inter hB.measurableSet
  · by_cases h0 : (0 : ℝ) ∈ U
    · rw [show Bᶜ ∩ h ⁻¹' U = Bᶜ by ext z; simp +contextual [hh_zero, h0]]
      exact hB.isClosed_compl.measurableSet
    · rw [show Bᶜ ∩ h ⁻¹' U = ∅ by ext z; simp +contextual [hh_zero, h0]]
      exact MeasurableSet.empty

private lemma integral_comp_sub_eq_zero_of_rat {B : Set ℂ} (hB : IsOpen B) (κ : Measure ℂ)
    (hκ_comp : ∀ K : Set ℂ, IsCompact K → K ⊆ B → κ K < ⊤) {Φ : ℂ → ℝ} {R : ℝ}
    (hΦ_cont : Continuous Φ) (hΦ_zero : ∀ z : ℂ, R < ‖z‖ → Φ z = 0)
    (h_rat : ∀ c : ℚ × ℚ, closedBall (ratComplex c) R ⊆ B → ∫ b, Φ (ratComplex c - b) ∂κ = 0)
    {w : ℂ} (hsub : closedBall w R ⊆ B) : ∫ b, Φ (w - b) ∂κ = 0 := by
  have h_tsupp : ∀ y : ℂ, tsupport (fun b ↦ Φ (y - b)) ⊆ closedBall y R := fun y ↦ by
    refine closure_minimal (fun b hb ↦ ?_) isClosed_closedBall
    rw [Function.mem_support] at hb; rw [mem_closedBall', dist_eq_norm]
    exact le_of_not_gt fun hgt ↦ hb (hΦ_zero _ hgt)
  obtain ⟨δ, hδ, hK_sub⟩ := (isCompact_closedBall w R).exists_cthickening_subset_open hB hsub
  set K := cthickening δ (closedBall w R)
  have hK_comp : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening isBounded_closedBall.cthickening
  have _ : IsFiniteMeasure (κ.restrict K) := ⟨by simp [hκ_comp K hK_comp hK_sub]⟩
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R)
    fun z hz ↦ by
      rw [Function.mem_support] at hz; rw [mem_closedBall_zero_iff]
      exact le_of_not_gt fun hgt ↦ hz (hΦ_zero z hgt)).exists_bound_of_continuous hΦ_cont
  obtain ⟨c, hc_tendsto⟩ := tendsto_ratComplex_seq w
  have h_tendsto : Tendsto (fun n ↦ ∫ b in K, Φ (ratComplex (c n) - b) ∂κ)
      atTop (𝓝 (∫ b in K, Φ (w - b) ∂κ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun _ ↦ (hΦ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (integrable_const M) (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ hM _)
      (Filter.Eventually.of_forall fun _ ↦
        (hΦ_cont.tendsto _).comp (hc_tendsto.sub tendsto_const_nhds))
  have h_ev : (fun n ↦ ∫ b in K, Φ (ratComplex (c n) - b) ∂κ) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [hc_tendsto.eventually (ball_mem_nhds w hδ)] with n hn
    have h_ball_K : closedBall (ratComplex (c n)) R ⊆ K := fun z hz ↦
      mem_cthickening_of_dist_le z (z - (ratComplex (c n) - w)) δ (closedBall w R)
        (by rw [mem_closedBall, dist_eq_norm,
              show z - (ratComplex (c n) - w) - w = z - ratComplex (c n) by abel, ← dist_eq_norm]
            exact mem_closedBall.mp hz)
        (by rw [dist_eq_norm, sub_sub_cancel, ← dist_eq_norm]; exact (mem_ball.mp hn).le)
    rw [setIntegral_eq_integral_of_tsupport_subset isClosed_cthickening.measurableSet
      ((h_tsupp _).trans h_ball_K)]
    exact h_rat (c n) (h_ball_K.trans hK_sub)
  rw [← setIntegral_eq_integral_of_tsupport_subset isClosed_cthickening.measurableSet
    ((h_tsupp w).trans (self_subset_cthickening (δ := δ) (closedBall w R)))]
  exact tendsto_nhds_unique h_tendsto (tendsto_const_nhds.congr' h_ev.symm)

private lemma weylDensity_eq_integral_of_rat {B : Set ℂ} (hB : IsOpen B) (κ : Measure ℂ)
    (hκ_comp : ∀ K : Set ℂ, IsCompact K → K ⊆ B → κ K < ⊤)
    (h_rat_diff : ∀ (c : ℚ × ℚ) (q₁ q₂ : ℚ), 0 < q₁ → q₁ < q₂ →
      closedBall (ratComplex c) (q₂ : ℝ) ⊆ B →
      ∫ b, Δ (translatedPotential (ratComplex c) q₁ q₂) b ∂κ = 0)
    {w : ℂ} {q : ℚ} (hq : 0 < q) (hsub : closedBall w (q : ℝ) ⊆ B) :
    weylDensity B κ w = ∫ b, radialBump (q : ℝ) (w - b) ∂κ := by
  have h_le : ∀ {r₁ r₂ : ℚ}, 0 < r₁ → r₁ < r₂ → closedBall w (r₂ : ℝ) ⊆ B →
      ∫ b, radialBump (r₂ : ℝ) (w - b) ∂κ = ∫ b, radialBump (r₁ : ℝ) (w - b) ∂κ := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂_sub
    have hr₁_r : 0 < (r₁ : ℝ) := by exact_mod_cast hr₁
    have hr₂_r : 0 < (r₂ : ℝ) := by exact_mod_cast hr₁.trans hr₁₂
    have hr₁₂_r : (r₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hr₁₂.le
    have h_zero := integral_comp_sub_eq_zero_of_rat hB κ hκ_comp
      (Φ := fun z ↦ radialBump (r₂ : ℝ) z - radialBump (r₁ : ℝ) z) (R := (r₂ : ℝ))
      ((contDiff_radialBump _).continuous.sub (contDiff_radialBump _).continuous)
      (fun z hz ↦ by
        rw [radialBump_eq_zero_of_le_norm hr₂_r hz.le,
          radialBump_eq_zero_of_le_norm hr₁_r (hr₁₂_r.trans hz.le), sub_self])
      (fun c hc ↦ by
        simpa [laplacian_translatedPotential (ratComplex c) hr₁_r hr₁₂_r] using
          h_rat_diff c r₁ r₂ hr₁ hr₁₂ hc) hr₂_sub
    change ∫ b, translatedBump w r₂ b - translatedBump w r₁ b ∂κ = 0 at h_zero
    have hκ_ball : κ (closedBall w (r₂ : ℝ)) < ⊤ := hκ_comp _ (isCompact_closedBall _ _) hr₂_sub
    rwa [integral_sub
      (integrable_of_continuous_tsupport_subset (isCompact_closedBall w r₂) hκ_ball
        (contDiff_translatedBump w r₂).continuous (tsupport_translatedBump_subset w hr₂_r))
      (integrable_of_continuous_tsupport_subset (isCompact_closedBall w r₂) hκ_ball
        (contDiff_translatedBump w r₁).continuous
        ((tsupport_translatedBump_subset w hr₁_r).trans (closedBall_subset_closedBall hr₁₂_r))),
      sub_eq_zero] at h_zero
  unfold weylDensity; split_ifs with hex
  · rcases lt_trichotomy hex.choose q with hlt | h_eq | hgt
    · exact (h_le hex.choose_spec.1 hlt hsub).symm
    · rw [h_eq]
    · exact h_le hq hgt hex.choose_spec.2
  · exact False.elim (hex ⟨q, hq, hsub⟩)

private lemma contDiffOn_and_harmonicOnNhd_weylDensity {B : Set ℂ} (hB : IsOpen B) (κ : Measure ℂ)
    (hκ_comp : ∀ K : Set ℂ, IsCompact K → K ⊆ B → κ K < ⊤)
    (h_rat_diff : ∀ (c : ℚ × ℚ) (q₁ q₂ : ℚ), 0 < q₁ → q₁ < q₂ →
      closedBall (ratComplex c) (q₂ : ℝ) ⊆ B →
      ∫ b, Δ (translatedPotential (ratComplex c) q₁ q₂) b ∂κ = 0)
    (h_rat_bump : ∀ (c : ℚ × ℚ) (q : ℚ), 0 < q → closedBall (ratComplex c) (q : ℝ) ⊆ B →
      ∫ b, Δ (translatedBump (ratComplex c) q) b ∂κ = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (weylDensity B κ) B ∧ HarmonicOnNhd (weylDensity B κ) B := by
  have h_local : ∀ w₀ ∈ B, ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ (⊤ : ℕ∞) (weylDensity B κ) (ball w₀ r) ∧
      ∀ w ∈ ball w₀ r, HarmonicAt (weylDensity B κ) w := fun w₀ hw₀ ↦ by
    obtain ⟨R, hR, hR_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hB.mem_nhds hw₀)
    obtain ⟨q, hq0, hqR⟩ := exists_rat_btwn (half_pos hR)
    have hq : 0 < q := by exact_mod_cast hq0
    have h2q_sub : closedBall w₀ (2 * (q : ℝ)) ⊆ B :=
      (closedBall_subset_closedBall (by linarith)).trans hR_sub
    set K := closedBall w₀ (2 * (q : ℝ))
    have _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let μK : Measure K := κ.comap (Subtype.val : K → ℂ)
    have h_emb : MeasurableEmbedding (Subtype.val : K → ℂ) :=
      MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
    have h_map_μK : μK.map (Subtype.val : K → ℂ) = κ.restrict K :=
      (h_emb.map_comap κ).trans (by simp)
    have _ : IsFiniteMeasure μK := ⟨by
      rw [h_emb.comap_apply, image_univ, Subtype.range_coe]
      exact hκ_comp K (isCompact_closedBall _ _) h2q_sub⟩
    set H : ℂ → ℝ := fun w ↦ ∫ y : K, (1 : ℝ) • radialBump (q : ℝ) (w - y.1) ∂μK
    have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℂ × ℂ ↦ radialBump (q : ℝ) (p.1 - p.2)) Set.univ :=
      ((contDiff_radialBump (q : ℝ)).comp (contDiff_fst.sub contDiff_snd)).contDiffOn
    have hH_smooth : ContDiffOn ℝ (⊤ : ℕ∞) H Set.univ :=
      TauCeti.contDiffOn_integral_smul_of_contDiffOn (integrable_const (1 : ℝ))
        continuous_subtype_val isOpen_univ hF_smooth (fun _ _ _ ↦ mem_univ _)
    have hw_sub_K : ∀ w ∈ ball w₀ (q : ℝ), closedBall w (q : ℝ) ⊆ K := fun w hw z hz ↦ by
      rw [mem_closedBall] at hz ⊢; rw [mem_ball] at hw; linarith [dist_triangle z w w₀]
    have h_eq_ball : EqOn (weylDensity B κ) H (ball w₀ (q : ℝ)) := fun w hw ↦ by
      rw [weylDensity_eq_integral_of_rat hB κ hκ_comp h_rat_diff hq ((hw_sub_K w hw).trans h2q_sub)]
      change ∫ b, translatedBump w (q : ℝ) b ∂κ = H w
      rw [← setIntegral_eq_integral_of_tsupport_subset isClosed_closedBall.measurableSet
        ((tsupport_translatedBump_subset w hq0).trans (hw_sub_K w hw)), ← h_map_μK,
        h_emb.integral_map]
      simp [H, translatedBump]
    have hΔH_zero : ∀ w ∈ ball w₀ (q : ℝ), Δ H w = 0 := fun w hw ↦ by
      have h_lap := TauCeti.laplacian_integral_smul_of_contDiffOn (μ := μK)
        (integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ (hF_smooth.of_le (by simp))
        (x₀ := w) (fun _ ↦ mem_univ _)
      change Δ H w = _ at h_lap
      rw [h_lap, show (∫ y : K, (1 : ℝ) • Δ (fun z : ℂ ↦ radialBump (q : ℝ) (z - y.1)) w ∂μK) =
          ∫ y : K, Δ (radialBump (q : ℝ)) (w - y.1) ∂μK from
        integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          dsimp only
          rw [one_smul, show (fun z : ℂ ↦ radialBump (q : ℝ) (z - y.1)) =
            fun z ↦ radialBump (q : ℝ) (z + (-y.1)) by ext; simp [sub_eq_add_neg],
            congr_fun (TauCeti.laplacian_comp_add_right (radialBump (q : ℝ)) (-y.1)) w,
            ← sub_eq_add_neg]),
        ← h_emb.integral_map (fun b : ℂ ↦ Δ (radialBump (q : ℝ)) (w - b)), h_map_μK,
        setIntegral_eq_integral_of_tsupport_subset isClosed_closedBall.measurableSet (by
          rw [(funext (laplacian_translatedBump w q)).symm]
          exact (TauCeti.tsupport_laplacian_subset _).trans
            ((tsupport_translatedBump_subset w hq0).trans (hw_sub_K w hw)))]
      exact integral_comp_sub_eq_zero_of_rat hB κ hκ_comp (Φ := Δ (radialBump (q : ℝ)))
        (R := (q : ℝ)) (((contDiff_radialBump (q : ℝ)).of_le (by simp)).continuous_laplacian)
        (fun z hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hz.not_ge
          (mem_closedBall_zero_iff.mp
            (tsupport_radialBump_subset hq0 (TauCeti.tsupport_laplacian_subset _ hm))))
        (fun c hc ↦ by simpa [laplacian_translatedBump] using h_rat_bump c q hq hc)
        ((hw_sub_K w hw).trans h2q_sub)
    refine ⟨q, hq0, (hH_smooth.mono (subset_univ _)).congr h_eq_ball, fun w hw ↦ ?_⟩
    refine (harmonicAt_congr_nhds
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) h_eq_ball)).mpr
      ⟨(hH_smooth.of_le (by simp)).contDiffAt univ_mem, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz; exact hΔH_zero z hz
  exact ⟨fun w₀ hw₀ ↦ by
    obtain ⟨r, hr, hcd, -⟩ := h_local w₀ hw₀
    exact (hcd w₀ (mem_ball_self hr)).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))),
    fun w₀ hw₀ ↦ by obtain ⟨r, hr, -, hharm⟩ := h_local w₀ hw₀; exact hharm w₀ (mem_ball_self hr)⟩

private lemma integral_mul_weylDensity_eq {B : Set ℂ} (hB : IsOpen B) (κ : Measure ℂ)
    (hκ_comp : ∀ K : Set ℂ, IsCompact K → K ⊆ B → κ K < ⊤)
    (h_rat_diff : ∀ (c : ℚ × ℚ) (q₁ q₂ : ℚ), 0 < q₁ → q₁ < q₂ →
      closedBall (ratComplex c) (q₂ : ℝ) ⊆ B →
      ∫ b, Δ (translatedPotential (ratComplex c) q₁ q₂) b ∂κ = 0)
    {φ : ℂ → ℝ} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ B) :
    ∫ b, φ b ∂κ = ∫ w, φ w * weylDensity B κ w ∂volume := by
  set h := weylDensity B κ; set K := tsupport φ
  have hK_comp : IsCompact K := hφ_cs
  obtain ⟨δ, hδ, h_cthick⟩ := hK_comp.exists_cthickening_subset_open hB hφ_sub
  set K₁ := cthickening (δ / 2) K
  have hK₁_comp : IsCompact K₁ :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK_comp.isBounded.cthickening
  have hK₁_sub : K₁ ⊆ B := (cthickening_mono (by linarith : δ / 2 ≤ δ) K).trans h_cthick
  have hκK₁ : κ K₁ < ⊤ := hκ_comp K₁ hK₁_comp hK₁_sub
  have _ : IsFiniteMeasure (κ.restrict K₁) := ⟨by simp [hκK₁]⟩
  have _ : IsFiniteMeasure ((volume : Measure ℂ).restrict K) :=
    ⟨by simpa using hK_comp.measure_lt_top⟩
  refine eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) dist_nonneg)
  rw [zero_add, dist_eq_norm, Real.norm_eq_abs]
  have h_denom : 0 < κ.real K₁ + 1 := by positivity
  obtain ⟨ε₀, hε₀, h_uc⟩ := Metric.uniformContinuous_iff.mp
    (hφ_cs.uniformContinuous_of_continuous hφ_cont) (η / (κ.real K₁ + 1)) (div_pos hη h_denom)
  obtain ⟨q, hq0, hq_lt⟩ := exists_rat_btwn (lt_min (half_pos hδ) hε₀)
  have hq : 0 < q := by exact_mod_cast hq0
  have hq_δ : (q : ℝ) ≤ δ / 2 := (hq_lt.trans_le (min_le_left _ _)).le
  have hq_ε₀ : (q : ℝ) < ε₀ := hq_lt.trans_le (min_le_right _ _)
  obtain ⟨Cφ, hCφ⟩ := hφ_cs.exists_bound_of_continuous hφ_cont
  have h_int_bw : ∀ b : ℂ, Integrable (translatedBump b (q : ℝ)) volume ∧
      Integrable (fun w ↦ φ w * radialBump (q : ℝ) (b - w)) volume := fun b ↦
    ⟨(contDiff_translatedBump b (q : ℝ)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_translatedBump b hq0),
     (hφ_cont.mul ((contDiff_radialBump (q : ℝ)).continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hφ_cs.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_mul_subset_left (f := φ) (g := fun w ↦ radialBump (q : ℝ) (b - w))))⟩
  have h_prod_int : Integrable (fun p : ℂ × ℂ ↦ φ p.1 * radialBump (q : ℝ) (p.1 - p.2))
      (((volume : Measure ℂ).restrict K).prod (κ.restrict K₁)) :=
    Integrable.of_bound
      ((hφ_cont.comp continuous_fst).mul ((contDiff_radialBump (q : ℝ)).continuous.comp
        (continuous_fst.sub continuous_snd))).aestronglyMeasurable
      (Cφ * ((q : ℝ)⁻¹ ^ 2 * radialMass₀⁻¹))
      (Filter.Eventually.of_forall fun p ↦ by
        rw [norm_mul, Real.norm_of_nonneg (radialBump_nonneg _ _)]
        exact mul_le_mul (hCφ p.1) (radialBump_le _ _) (radialBump_nonneg _ _)
          ((norm_nonneg _).trans (hCφ 0)))
  have h_conv_eq : ∀ b : ℂ, (∫ w in K, φ w * radialBump (q : ℝ) (w - b) ∂volume) =
      ∫ w, φ w * radialBump (q : ℝ) (b - w) ∂volume := fun b ↦ by
    rw [setIntegral_eq_integral_of_tsupport_subset (isClosed_tsupport φ).measurableSet
      (tsupport_mul_subset_left (f := φ) (g := fun w ↦ radialBump (q : ℝ) (w - b)))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [radialBump_sub_comm])
  have h_lhs_fubini : ∫ w, φ w * h w ∂volume =
      ∫ b in K₁, (∫ w, φ w * radialBump (q : ℝ) (b - w) ∂volume) ∂κ := by
    have h_pt : ∀ w : ℂ, φ w * h w = ∫ b in K₁, φ w * radialBump (q : ℝ) (w - b) ∂κ := fun w ↦ by
      by_cases hwK : w ∈ K
      · have hw_sub_K₁ : closedBall w (q : ℝ) ⊆ K₁ := fun z hz ↦
          mem_cthickening_of_dist_le z w (δ / 2) K hwK ((mem_closedBall.mp hz).trans hq_δ)
        dsimp only [h]
        rw [weylDensity_eq_integral_of_rat hB κ hκ_comp h_rat_diff hq (hw_sub_K₁.trans hK₁_sub),
          ← integral_const_mul]
        exact (setIntegral_eq_integral_of_tsupport_subset isClosed_cthickening.measurableSet
          ((tsupport_mul_subset_right (f := fun _ ↦ φ w) (g := translatedBump w (q : ℝ))).trans
            ((tsupport_translatedBump_subset w hq0).trans hw_sub_K₁))).symm
      · simp [image_eq_zero_of_notMem_tsupport hwK]
    rw [← setIntegral_eq_integral_of_tsupport_subset (isClosed_tsupport φ).measurableSet
      (tsupport_mul_subset_left (f := φ) (g := h)),
      setIntegral_congr_fun (isClosed_tsupport φ).measurableSet fun w _ ↦ h_pt w,
      ← integral_prod _ h_prod_int, integral_prod_symm _ h_prod_int]
    exact setIntegral_congr_fun isClosed_cthickening.measurableSet fun b _ ↦ h_conv_eq b
  rw [h_lhs_fubini, ← setIntegral_eq_integral_of_tsupport_subset
    isClosed_cthickening.measurableSet (self_subset_cthickening (δ := δ / 2) K),
    ← integral_sub ((integrable_of_continuous_tsupport_subset hK₁_comp hκK₁ hφ_cont
      (self_subset_cthickening (δ := δ / 2) K)).integrableOn)
      (h_prod_int.swap.integral_prod_left.congr (Filter.Eventually.of_forall h_conv_eq)),
    ← Real.norm_eq_abs]
  have h_pt_diff : ∀ b : ℂ, ‖(φ - fun b' ↦ ∫ w, φ w * radialBump (q : ℝ) (b' - w) ∂volume) b‖ ≤
      η / (κ.real K₁ + 1) := fun b ↦ by
    dsimp only [Pi.sub_apply]
    have h_int_b : Integrable (fun w ↦ φ b * radialBump (q : ℝ) (b - w)) volume :=
      (h_int_bw b).1.const_mul (φ b)
    have h_int_sub : Integrable (fun w ↦ (φ b - φ w) * radialBump (q : ℝ) (b - w)) volume :=
      (h_int_b.sub (h_int_bw b).2).congr (Filter.Eventually.of_forall fun _ ↦ by
        change φ b * _ - φ _ * _ = _; ring)
    rw [show φ b - ∫ w, φ w * radialBump (q : ℝ) (b - w) ∂volume =
      ∫ w, (φ b - φ w) * radialBump (q : ℝ) (b - w) ∂volume by
        conv_lhs => rw [show φ b = ∫ w, φ b * radialBump (q : ℝ) (b - w) ∂volume by
          rw [integral_const_mul, integral_radialBump_sub hq0 b, mul_one]]
        rw [← integral_sub h_int_b (h_int_bw b).2]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
          change φ b * _ - φ _ * _ = _; ring)]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono h_int_sub.norm
      ((h_int_bw b).1.const_mul (η / (κ.real K₁ + 1))) fun w ↦ ?_).trans_eq ?_)
    · dsimp only [translatedBump]
      rw [norm_mul, Real.norm_of_nonneg (radialBump_nonneg _ _), Real.norm_eq_abs]
      by_cases hw_lt : ‖b - w‖ < (q : ℝ)
      · exact mul_le_mul_of_nonneg_right
          (le_of_lt (h_uc (by rw [dist_eq_norm]; exact hw_lt.trans hq_ε₀))) (radialBump_nonneg _ _)
      · push Not at hw_lt; rw [radialBump_eq_zero_of_le_norm hq0 hw_lt, mul_zero, mul_zero]
    · unfold translatedBump; rw [integral_const_mul, integral_radialBump_sub hq0 b, mul_one]
  exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall h_pt_diff)).trans
    (by rw [show (κ.restrict K₁).real Set.univ = κ.real K₁ by simp [measureReal_def]]
        exact (mul_le_mul_of_nonneg_left (by linarith : κ.real K₁ ≤ κ.real K₁ + 1)
          (div_nonneg hη.le h_denom.le)).trans_eq (div_mul_cancel₀ η h_denom.ne'))

private lemma restrict_eq_withDensity_weylDensity {B : Set ℂ} (hB : IsOpen B) (κ : Measure ℂ)
    (hκ_comp : ∀ K : Set ℂ, IsCompact K → K ⊆ B → κ K < ⊤)
    (h_rat_diff : ∀ (c : ℚ × ℚ) (q₁ q₂ : ℚ), 0 < q₁ → q₁ < q₂ →
      closedBall (ratComplex c) (q₂ : ℝ) ⊆ B →
      ∫ b, Δ (translatedPotential (ratComplex c) q₁ q₂) b ∂κ = 0)
    (h_rat_bump : ∀ (c : ℚ × ℚ) (q : ℚ), 0 < q → closedBall (ratComplex c) (q : ℝ) ⊆ B →
      ∫ b, Δ (translatedBump (ratComplex c) q) b ∂κ = 0) :
    κ.restrict B =
      (volume.restrict B).withDensity (fun w ↦ ENNReal.ofReal (weylDensity B κ w)) := by
  set h := weylDensity B κ
  have hh_harm : HarmonicOnNhd h B :=
    (contDiffOn_and_harmonicOnNhd_weylDensity hB κ hκ_comp h_rat_diff h_rat_bump).2
  have hh_meas : Measurable (fun w ↦ ENNReal.ofReal (h w)) :=
    (measurable_of_continuousOn_zero_compl hB hh_harm.continuousOn
      fun _ hz ↦ weylDensity_eq_zero_of_notMem κ hz).ennreal_ofReal
  let Ω : Opens ℂ := ⟨B, hB⟩
  have _ : LocallyCompactSpace Ω := hB.locallyCompactSpace
  have h_emb : MeasurableEmbedding (Subtype.val : Ω → ℂ) :=
    MeasurableEmbedding.subtype_coe hB.measurableSet
  set μ₁ := κ.restrict B
  set μ₂ := (volume.restrict B).withDensity (fun w ↦ ENNReal.ofReal (h w))
  let ν₁ : Measure Ω := μ₁.comap Subtype.val; let ν₂ : Measure Ω := μ₂.comap Subtype.val
  have h_map₁ : ν₁.map Subtype.val = μ₁ := by
    rw [h_emb.map_comap, Subtype.range_coe]; change (κ.restrict B).restrict B = κ.restrict B
    rw [Measure.restrict_restrict hB.measurableSet, inter_self]
  have h_map₂ : ν₂.map Subtype.val = μ₂ := by
    rw [h_emb.map_comap, Subtype.range_coe]
    exact (restrict_withDensity hB.measurableSet _).trans
      (by rw [Measure.restrict_restrict hB.measurableSet, inter_self])
  have _ : IsFiniteMeasureOnCompacts ν₁ := ⟨fun K hK ↦ by
    rw [h_emb.comap_apply]
    exact (Measure.restrict_le_self _).trans_lt
      (hκ_comp _ (hK.image continuous_subtype_val) (by rintro _ ⟨⟨z, hzB⟩, -, rfl⟩; exact hzB))⟩
  have _ : IsFiniteMeasureOnCompacts ν₂ := ⟨fun K hK ↦ by
    rw [h_emb.comap_apply]
    have hK_im : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    have hK_sub : Subtype.val '' K ⊆ B := by rintro _ ⟨⟨z, hzB⟩, -, rfl⟩; exact hzB
    rcases (Subtype.val '' K).eq_empty_or_nonempty with h_emp | h_ne; · simp [h_emp]
    obtain ⟨_, -, h_max⟩ := hK_im.exists_isMaxOn h_ne (hh_harm.continuousOn.mono hK_sub)
    dsimp only [μ₂]
    rw [withDensity_apply _ hK_im.measurableSet, Measure.restrict_restrict hK_im.measurableSet,
      inter_eq_self_of_subset_left hK_sub]
    exact (setLIntegral_mono measurable_const fun _ hw ↦
      ENNReal.ofReal_le_ofReal (h_max hw)).trans_lt
      (by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_im.measure_lt_top])⟩
  have hν_eq : ν₁ = ν₂ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    set F : ℂ → ℝ := Function.extend Subtype.val f 0
    have hF_sub : tsupport F ⊆ B :=
      (f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val).trans
        (by rintro _ ⟨⟨z, hzB⟩, -, rfl⟩; exact hzB)
    have hF_cs : HasCompactSupport F :=
      (f.hasCompactSupport.isCompact.image continuous_subtype_val).of_isClosed_subset
        (isClosed_tsupport F)
        (f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val)
    have hF_val : ∀ x : Ω, F x.1 = f x := fun x ↦ Subtype.val_injective.extend_apply f 0 x
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hF_val x).symm),
      ← h_emb.integral_map, h_map₁,
      setIntegral_eq_integral_of_tsupport_subset hB.measurableSet hF_sub,
      integral_congr_ae (μ := ν₂) (Filter.Eventually.of_forall fun x ↦ (hF_val x).symm),
      ← h_emb.integral_map, h_map₂]
    dsimp only [μ₂]
    rw [integral_withDensity_eq_integral_toReal_smul hh_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      setIntegral_congr_fun hB.measurableSet fun z _ ↦ by
        rw [ENNReal.toReal_ofReal (weylDensity_nonneg B κ z), smul_eq_mul, mul_comm],
      setIntegral_eq_integral_of_tsupport_subset hB.measurableSet
        ((tsupport_mul_subset_left (f := F) (g := h)).trans hF_sub)]
    exact integral_mul_weylDensity_eq hB κ hκ_comp h_rat_diff
      (f.hasCompactSupport.continuous_extend_zero hB f.continuous) hF_cs hF_sub
  rw [← h_map₁, hν_eq, h_map₂]

/-! ### Public 2D Weyl Lemma for Positive Measures on Open Planar Sets -/

/-- **Two-dimensional Weyl regularity for positive Borel measures on open subsets of `ℂ`**.
If `κ` is a Borel measure on `ℂ` that is finite on compact subsets of an open set `B ⊆ ℂ` and
satisfies `∫ z in B, Δ ψ z ∂κ = 0` for every smooth test function `ψ` compactly supported in `B`,
then `κ.restrict B` is absolutely continuous with respect to planar Lebesgue measure on `B` with a
smooth nonnegative harmonic density `h : ℂ → ℝ` vanishing outside `B` that is either identically
zero or strictly positive on `B` whenever `B` is preconnected. -/
theorem exists_harmonic_density_of_weakly_harmonic_measure {B : Set ℂ} (hB : IsOpen B)
    (κ : Measure ℂ) (hκ_comp : ∀ K : Set ℂ, IsCompact K → K ⊆ B → κ K < ⊤)
    (h_harm : ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ B → ∫ z in B, Δ ψ z ∂κ = 0) :
    ∃ h : ℂ → ℝ, Measurable h ∧ ContDiffOn ℝ (⊤ : ℕ∞) h B ∧ HarmonicOnNhd h B ∧
      (∀ w : ℂ, 0 ≤ h w) ∧ (∀ w ∉ B, h w = 0) ∧
      (IsPreconnected B → EqOn h 0 B ∨ ∀ w ∈ B, 0 < h w) ∧
      κ.restrict B = (volume.restrict B).withDensity (fun w ↦ ENNReal.ofReal (h w)) := by
  have h_rat_diff : ∀ (c : ℚ × ℚ) (q₁ q₂ : ℚ), 0 < q₁ → q₁ < q₂ →
      closedBall (ratComplex c) (q₂ : ℝ) ⊆ B →
      ∫ b, Δ (translatedPotential (ratComplex c) q₁ q₂) b ∂κ = 0 := fun c q₁ q₂ hq₁ hq₁₂ hsub ↦ by
    have hq₁_r : 0 < (q₁ : ℝ) := by exact_mod_cast hq₁
    have hq₁₂_r : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₁₂.le
    have h_tsupp := (tsupport_translatedPotential_subset _ hq₁_r hq₁₂_r).trans hsub
    rw [← setIntegral_eq_integral_of_tsupport_subset hB.measurableSet
      ((TauCeti.tsupport_laplacian_subset _).trans h_tsupp)]
    exact h_harm _ (contDiff_translatedPotential _ hq₁_r hq₁₂_r)
      (hasCompactSupport_translatedPotential _ hq₁_r hq₁₂_r) h_tsupp
  have h_rat_bump : ∀ (c : ℚ × ℚ) (q : ℚ), 0 < q → closedBall (ratComplex c) (q : ℝ) ⊆ B →
      ∫ b, Δ (translatedBump (ratComplex c) q) b ∂κ = 0 := fun c q hq hsub ↦ by
    have hq_r : 0 < (q : ℝ) := by exact_mod_cast hq
    have h_tsupp := (tsupport_translatedBump_subset _ hq_r).trans hsub
    rw [← setIntegral_eq_integral_of_tsupport_subset hB.measurableSet
      ((TauCeti.tsupport_laplacian_subset _).trans h_tsupp)]
    exact h_harm _ (contDiff_translatedBump _ _)
      (hasCompactSupport_translatedBump _ hq_r) h_tsupp
  obtain ⟨h_cd, h_harm_B⟩ :=
    contDiffOn_and_harmonicOnNhd_weylDensity hB κ hκ_comp h_rat_diff h_rat_bump
  exact ⟨weylDensity B κ,
    measurable_of_continuousOn_zero_compl hB h_harm_B.continuousOn
      (fun _ hz ↦ weylDensity_eq_zero_of_notMem κ hz),
    h_cd, h_harm_B, weylDensity_nonneg B κ, fun _ hw ↦ weylDensity_eq_zero_of_notMem κ hw,
    fun h_conn ↦ TauCeti.eq_zero_on_or_pos_on_of_harmonicOnNhd_of_nonneg hB h_conn h_harm_B
      (fun z _ ↦ weylDensity_nonneg B κ z),
    restrict_eq_withDensity_weylDensity hB κ hκ_comp h_rat_diff h_rat_bump⟩

/-! ### Fiberwise and Flow-Box Harmonic Disintegration on `ℂ × ℂ` -/

/-- Polymorphic Bochner integration formula deduced from the lower Lebesgue disintegration
identity for a jointly measurable nonnegative leafwise density `h` on an open set `W ⊆ ℂ × ℂ`. -/
theorem integral_eq_of_fiberwise_harmonic_disintegration {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    {ν : Measure (ℂ × ℂ)} {μ : Measure ℂ} {h : ℂ → ℂ → ℝ}
    (hh_meas : Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1)) (hh_nn : ∀ α ζ : ℂ, 0 ≤ h α ζ)
    (h_lint : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂ν =
      ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W}, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ × ℂ → E) (hg : Integrable g ν) :
    ∫ p, g p ∂ν = ∫ α, (∫ ζ in {ζ : ℂ | (ζ, α) ∈ W}, h α ζ • g (ζ, α) ∂volume) ∂μ := by
  have hW_α : ∀ α : ℂ, IsOpen {ζ : ℂ | (ζ, α) ∈ W} := fun _ ↦
    hW.preimage (continuous_id.prodMk continuous_const)
  let K : ℂ → Measure (ℂ × ℂ) := fun α ↦
    ((volume.restrict {ζ : ℂ | (ζ, α) ∈ W}).withDensity
      (fun ζ ↦ ENNReal.ofReal (h α ζ))).map (fun ζ ↦ (ζ, α))
  have hh_α : ∀ α : ℂ, Measurable (fun ζ ↦ ENNReal.ofReal (h α ζ)) := fun α ↦
    (hh_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hK_lint : ∀ (f : ℂ × ℂ → ℝ≥0∞), Measurable f → ∀ α : ℂ, ∫⁻ p, f p ∂(K α) =
      ∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W}, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume := fun f hf α ↦ by
    dsimp only [K]
    rw [lintegral_map hf measurable_prodMk_right,
      lintegral_withDensity_eq_lintegral_mul _ (g := fun ζ ↦ f (ζ, α))
        (hh_α α) (hf.comp measurable_prodMk_right)]
    exact lintegral_congr fun ζ ↦ mul_comm _ _
  have hK_meas : Measurable K := by
    refine Measure.measurable_of_measurable_coe K fun s hs ↦ ?_
    have h1 : Measurable (s.indicator (1 : ℂ × ℂ → ℝ≥0∞)) := measurable_const.indicator hs
    rw [show (fun α ↦ K α s) = fun α ↦ ∫⁻ ζ, W.indicator
        (fun p ↦ s.indicator 1 p * ENNReal.ofReal (h p.2 p.1)) (ζ, α) ∂(volume : Measure ℂ) by
      ext α
      rw [← lintegral_indicator_one hs, hK_lint (s.indicator 1) h1 α,
        ← lintegral_indicator (hW_α α).measurableSet]
      exact lintegral_congr fun ζ ↦ by by_cases hζ : (ζ, α) ∈ W <;> simp [hζ]]
    exact Measurable.lintegral_prod_left'
      ((h1.mul hh_meas.ennreal_ofReal).indicator hW.measurableSet)
  have h_bind : μ.bind K = ν := Measure.ext fun s hs ↦ by
    have h1 : Measurable (s.indicator (1 : ℂ × ℂ → ℝ≥0∞)) := measurable_const.indicator hs
    rw [Measure.bind_apply hs hK_meas.aemeasurable, ← lintegral_indicator_one hs,
      h_lint (s.indicator 1) h1]
    exact lintegral_congr fun α ↦ by rw [← lintegral_indicator_one hs, hK_lint _ h1 α]
  rw [← h_bind] at hg ⊢; rw [Measure.integral_bind hK_meas.aemeasurable hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
  have h_emb : MeasurableEmbedding (fun ζ : ℂ ↦ (ζ, α)) := MeasurableEmbedding.id.prodMk_right α
  dsimp only [K]
  rw [h_emb.integral_map, integral_withDensity_eq_integral_toReal_smul (hh_α α)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun (hW_α α).measurableSet
    fun ζ _ ↦ by rw [ENNReal.toReal_ofReal (hh_nn α ζ)]

private abbrev RatTestIdx : Type := ((ℚ × ℚ) × ℚ × ℚ) ⊕ ((ℚ × ℚ) × ℚ)

private def ratTestFun : RatTestIdx → (ℂ → ℝ)
  | Sum.inl (c, q₁, q₂) => if 0 < q₁ ∧ q₁ < q₂ then translatedPotential (ratComplex c) q₁ q₂ else 0
  | Sum.inr (c, q) => if 0 < q then translatedBump (ratComplex c) q else 0

private def ratTestBall : RatTestIdx → (ℚ × ℚ) × ℝ
  | Sum.inl (c, q₁, q₂) => if 0 < q₁ ∧ q₁ < q₂ then (c, q₂) else (c, 0)
  | Sum.inr (c, q) => if 0 < q then (c, q) else (c, 0)

private lemma contDiff_and_tsupport_ratTestFun (i : RatTestIdx) :
    ContDiff ℝ (⊤ : ℕ∞) (ratTestFun i) ∧ HasCompactSupport (ratTestFun i) ∧
      tsupport (ratTestFun i) ⊆ closedBall (ratComplex (ratTestBall i).1) (ratTestBall i).2 := by
  rcases i with ⟨c, q₁, q₂⟩ | ⟨c, q⟩ <;> dsimp only [ratTestFun, ratTestBall] <;> split_ifs with h
  · have h1 : 0 < (q₁ : ℝ) := by exact_mod_cast h.1
    have h12 : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast h.2.le
    exact ⟨contDiff_translatedPotential _ h1 h12, hasCompactSupport_translatedPotential _ h1 h12,
      tsupport_translatedPotential_subset _ h1 h12⟩
  · exact ⟨contDiff_const, HasCompactSupport.zero, by rw [tsupport_zero]; exact empty_subset _⟩
  · have hq : 0 < (q : ℝ) := by exact_mod_cast h
    exact ⟨contDiff_translatedBump _ _, hasCompactSupport_translatedBump _ hq,
      tsupport_translatedBump_subset _ hq⟩
  · exact ⟨contDiff_const, HasCompactSupport.zero, by rw [tsupport_zero]; exact empty_subset _⟩

private lemma isOpen_closedBall_subset_slice {W : Set (ℂ × ℂ)} (hW : IsOpen W) (c : ℂ) (R : ℝ) :
    IsOpen {α : ℂ | closedBall c R ⊆ {ζ : ℂ | (ζ, α) ∈ W}} := by
  have _ : CompactSpace (closedBall c R) := isCompact_iff_compactSpace.mp (isCompact_closedBall c R)
  rw [show {α : ℂ | closedBall c R ⊆ {ζ : ℂ | (ζ, α) ∈ W}} =
      {α : ℂ | ∀ y : closedBall c R, (α, y.1) ∈ Prod.swap ⁻¹' W} by ext α; simp [subset_def]]
  exact TauCeti.isOpen_forall_prodMk_mem continuous_subtype_val (hW.preimage continuous_swap)

/-- **Jointly measurable fiberwise harmonic disintegration on open subsets of `ℂ × ℂ`**.
Let `ν` be a finite Borel measure supported on an open set `W ⊆ ℂ × ℂ` such that
`∫ p, χ p.2 * Δ ψ p.1 ∂ν = 0` for all smooth compactly supported functions `ψ, χ : ℂ → ℝ` with
`tsupport ψ ×ˢ tsupport χ ⊆ W`. Then `ν` disintegrates over a finite transversal Borel measure `μ`
on `ℂ` via a jointly measurable nonnegative function `h : ℂ → ℂ → ℝ` vanishing outside `W` such
that `h α` is harmonic on every horizontal slice `{ζ | (ζ, α) ∈ W}`, satisfies the strong minimum
principle dichotomy on every open preconnected subset of that slice, and reconstructs `ν` for both
nonnegative measurable and `ν`-integrable real functions. -/
theorem exists_fiberwise_harmonic_disintegration_on_open {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (ν : Measure (ℂ × ℂ)) [IsFiniteMeasure ν] (hνW : ν Wᶜ = 0)
    (h_harm : ∀ ψ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → ContDiff ℝ (⊤ : ℕ∞) χ →
      HasCompactSupport ψ → HasCompactSupport χ → tsupport ψ ×ˢ tsupport χ ⊆ W →
      ∫ p, χ p.2 * Δ ψ p.1 ∂ν = 0) :
    ∃ (μ : Measure ℂ) (h : ℂ → ℂ → ℝ), IsFiniteMeasure μ ∧
      μ {α : ℂ | ¬ ∃ ζ : ℂ, (ζ, α) ∈ W} = 0 ∧
      Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1) ∧ (∀ α ζ : ℂ, 0 ≤ h α ζ) ∧
      (∀ α ζ : ℂ, (ζ, α) ∉ W → h α ζ = 0) ∧
      (∀ α : ℂ, HarmonicOnNhd (h α) {ζ : ℂ | (ζ, α) ∈ W}) ∧
      (∀ α : ℂ, ∀ U : Set ℂ, IsOpen U → IsPreconnected U →
        U ⊆ {ζ : ℂ | (ζ, α) ∈ W} → EqOn (h α) 0 U ∨ ∀ ζ ∈ U, 0 < h α ζ) ∧
      (∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂ν =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W}, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ) ∧
      (∀ g : ℂ × ℂ → ℝ, Integrable g ν → ∫ p, g p ∂ν =
        ∫ α, (∫ ζ in {ζ : ℂ | (ζ, α) ∈ W}, g (ζ, α) * h α ζ ∂volume) ∂μ) := by
  classical
  have hW_α : ∀ α : ℂ, IsOpen {ζ : ℂ | (ζ, α) ∈ W} := fun _ ↦
    hW.preimage (continuous_id.prodMk continuous_const)
  set μ₀ : Measure ℂ := ν.map Prod.snd
  have hμ₀_fin : IsFiniteMeasure μ₀ := Measure.isFiniteMeasure_map ν Prod.snd
  have hμ₀_proj : μ₀ {α : ℂ | ¬ ∃ ζ : ℂ, (ζ, α) ∈ W} = 0 := by
    rw [show {α : ℂ | ¬ ∃ ζ : ℂ, (ζ, α) ∈ W} = (Prod.snd '' W)ᶜ by ext α; simp,
      Measure.map_apply measurable_snd (isOpenMap_snd _ hW).isClosed_compl.measurableSet]
    exact measure_mono_null (t := Wᶜ) (fun p hp hpW ↦ hp ⟨p, hpW, rfl⟩) hνW
  obtain ⟨N₀, κ, hκ⟩ :=
    exists_isFiberwiseDisintegration (s := (Prod.snd : ℂ × ℂ → ℂ)) measurable_snd ν
  have _ : IsFiniteKernel κ := hκ.isFiniteKernel
  have hκ_fib : ∀ α : ℂ, κ α (Prod.snd ⁻¹' {α})ᶜ = 0 := fun α ↦ by
    by_cases hα : α ∈ N₀; · simp [hκ.apply_eq_zero_of_mem hα]
    exact hκ.fiber_compl_null_of_notMem hα
  set N_W : Set ℂ := {α : ℂ | κ α Wᶜ ≠ 0}
  have hNW_meas : MeasurableSet N_W :=
    (Kernel.measurable_coe κ hW.isClosed_compl.measurableSet)
      (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hNW_null : μ₀ N_W = 0 :=
    (lintegral_eq_zero_iff (Kernel.measurable_coe κ hW.isClosed_compl.measurableSet)).mp
      ((hκ.lintegral_apply_eq hW.isClosed_compl.measurableSet).trans hνW)
  let g : RatTestIdx → ℂ → ℝ := fun i α ↦ ∫ p, Δ (ratTestFun i) p.1 ∂(κ α)
  have hg_meas_int : ∀ i : RatTestIdx, Measurable (g i) ∧ Integrable (g i) μ₀ := fun i ↦ by
    obtain ⟨hcd, hcs, -⟩ := contDiff_and_tsupport_ratTestFun i
    have hΔ_cont : Continuous (Δ (ratTestFun i)) := (hcd.of_le (by simp)).continuous_laplacian
    obtain ⟨M, hM⟩ := hcs.laplacian.exists_bound_of_continuous hΔ_cont
    have h_sm : StronglyMeasurable (g i) :=
      ((hΔ_cont.comp continuous_fst).comp continuous_snd).stronglyMeasurable
        |>.integral_kernel_prod_right'
    exact ⟨h_sm.measurable, Integrable.of_bound h_sm.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun α ↦
        hκ.norm_integral_le ((norm_nonneg _).trans (hM 0)) (fun p ↦ hM p.1) α)⟩
  set N_harm : Set ℂ := ⋃ p : RatTestIdx × (ℚ × ℚ) × ℚ,
    if 0 < p.2.2 ∧ closedBall (ratComplex (ratTestBall p.1).1) (ratTestBall p.1).2 ×ˢ
        closedBall (ratComplex p.2.1) (p.2.2 : ℝ) ⊆ W then
      ball (ratComplex p.2.1) (p.2.2 : ℝ) ∩ {α : ℂ | g p.1 α ≠ 0} else ∅
  have hNharm_meas : MeasurableSet N_harm := MeasurableSet.iUnion fun p ↦ by
    split_ifs
    · exact isOpen_ball.measurableSet.inter
        ((hg_meas_int p.1).1 (measurableSet_singleton (0 : ℝ)).compl)
    · exact MeasurableSet.empty
  have hNharm_null : μ₀ N_harm = 0 := by
    rw [measure_iUnion_null_iff]; rintro ⟨i, d, r⟩; dsimp only; split_ifs with h_cond
    · obtain ⟨hcd_i, hcs_i, hsupp_i⟩ := contDiff_and_tsupport_ratTestFun i
      have hΔ_cont : Continuous (Δ (ratTestFun i)) := (hcd_i.of_le (by simp)).continuous_laplacian
      obtain ⟨M, hM⟩ := hcs_i.laplacian.exists_bound_of_continuous hΔ_cont
      have h_ae : ∀ᵐ α ∂μ₀, α ∈ ball (ratComplex d) (r : ℝ) → g i α = 0 :=
        isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
          ((hg_meas_int i).2.locallyIntegrable.locallyIntegrableOn _)
          fun χ hχ_cd hχ_cs hχ_sub ↦ by
            obtain ⟨Cχ, hCχ⟩ := hχ_cs.exists_bound_of_continuous hχ_cd.continuous
            have h_van := h_harm (ratTestFun i) χ hcd_i hχ_cd hcs_i hχ_cs
              ((prod_mono hsupp_i (hχ_sub.trans ball_subset_closedBall)).trans h_cond.2)
            rw [hκ.integral_eq_of_bounded (g := fun p : ℂ × ℂ ↦ χ p.2 * Δ (ratTestFun i) p.1)
              (((hχ_cd.continuous.comp continuous_snd).mul
                (hΔ_cont.comp continuous_fst)).aestronglyMeasurable)
              (C := Cχ * M) (fun p ↦ (norm_mul _ _).trans_le (mul_le_mul (hCχ p.2) (hM p.1)
                (norm_nonneg _) ((norm_nonneg _).trans (hCχ 0))))] at h_van
            rw [← h_van]; refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
            dsimp only [g]; rw [smul_eq_mul, ← integral_const_mul]
            refine integral_congr_ae (EventuallyEq.of_eq rfl |>.trans ?_); rw [EventuallyEq, ae_iff]
            refine measure_mono_null (t := (Prod.snd ⁻¹' {α})ᶜ) (fun ⟨ζ, β⟩ hp h_eq ↦ hp ?_)
              (hκ_fib α)
            dsimp only at h_eq ⊢; subst h_eq; rfl
      exact measure_mono_null (t := {α : ℂ | ¬ (α ∈ ball (ratComplex d) (r : ℝ) → g i α = 0)})
        (fun α hα h_imp ↦ hα.2 (h_imp hα.1)) (ae_iff.mp h_ae)
    · exact measure_empty
  have hg_zero_of_notMem : ∀ {α : ℂ}, α ∉ N_harm → ∀ i : RatTestIdx,
      closedBall (ratComplex (ratTestBall i).1) (ratTestBall i).2 ⊆ {ζ : ℂ | (ζ, α) ∈ W} →
      g i α = 0 := fun {α} hα i hsub ↦ by
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((isOpen_closedBall_subset_slice hW (ratComplex (ratTestBall i).1)
        (ratTestBall i).2).mem_nhds hsub)
    obtain ⟨r, hr0, hrδ⟩ := exists_rat_btwn (half_pos hδ)
    obtain ⟨d, hd⟩ := exists_ratComplex_dist_lt α hr0
    have hr : 0 < r := by exact_mod_cast hr0
    have h_prod : closedBall (ratComplex (ratTestBall i).1) (ratTestBall i).2 ×ˢ
        closedBall (ratComplex d) (r : ℝ) ⊆ W := fun ⟨z, α'⟩ ⟨hz, hα'⟩ ↦
      hδ_sub (by rw [mem_closedBall] at hα' ⊢; linarith [dist_triangle α' (ratComplex d) α]) hz
    by_contra h_ne; refine hα (mem_iUnion.mpr ⟨(i, d, r), ?_⟩)
    dsimp only; rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hr, h_prod⟩ hn]
    exact ⟨mem_ball'.mpr hd, h_ne⟩
  set N_bad : Set ℂ := N₀ ∪ N_W ∪ N_harm
  have hNbad_meas : MeasurableSet N_bad := (hκ.measurableSet.union hNW_meas).union hNharm_meas
  have hNbad_null : μ₀ N_bad = 0 :=
    measure_union_null (measure_union_null hκ.map_null hNW_null) hNharm_null
  obtain ⟨e, he⟩ := exists_surjective_nat ((ℚ × ℚ) × ℚ)
  let S : ℕ → Set (ℂ × ℂ) := fun n ↦ if 0 < (e n).2 then ball (ratComplex (e n).1) ((e n).2 : ℝ) ×ˢ
    {α : ℂ | closedBall (ratComplex (e n).1) (2 * ((e n).2 : ℝ)) ⊆ {ζ : ℂ | (ζ, α) ∈ W}} else ∅
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦ by
    dsimp only [S]; split_ifs
    · exact (isOpen_ball.prod (isOpen_closedBall_subset_slice hW _ _)).measurableSet
    · exact MeasurableSet.empty
  have hS_union : (⋃ n : ℕ, S n) = W := by
    ext ⟨ζ, α⟩; constructor
    · rintro ⟨_, ⟨n, rfl⟩, hn⟩; dsimp only [S] at hn; split_ifs at hn with hq
      · have hq_r : 0 < ((e n).2 : ℝ) := by exact_mod_cast hq
        exact hn.2 (ball_subset_closedBall (ball_subset_ball (by linarith) hn.1))
      · exact False.elim hn
    · intro hζα
      obtain ⟨R, hR, hR_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((hW_α α).mem_nhds hζα)
      obtain ⟨q, hq0, hqR⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < R / 3)
      obtain ⟨c, hc⟩ := exists_ratComplex_dist_lt ζ hq0; obtain ⟨n, hn_eq⟩ := he (c, q)
      refine mem_iUnion.mpr ⟨n, ?_⟩; dsimp only [S]
      rw [hn_eq, ite_eq_left_iff.mpr fun hn ↦ absurd (by exact_mod_cast hq0) hn]
      exact ⟨mem_ball'.mpr hc, fun z hz ↦ hR_sub (by
        rw [mem_closedBall] at hz ⊢; linarith [dist_triangle z (ratComplex c) ζ])⟩
  let D : ℕ → Set (ℂ × ℂ) := disjointed S
  have hD_meas : ∀ n : ℕ, MeasurableSet (D n) := MeasurableSet.disjointed hS_meas
  have hD_disj := disjoint_disjointed S
  have hD_union : (⋃ n : ℕ, D n) = W := iUnion_disjointed.trans hS_union
  let κ_prod : Kernel (ℂ × ℂ) (ℂ × ℂ) := κ.comap Prod.snd measurable_snd
  have _ : IsFiniteKernel κ_prod := ⟨⟨1, ENNReal.one_lt_top, fun x ↦ hκ.measure_univ_le_one x.2⟩⟩
  let F : ℕ → ℂ × ℂ → ℝ := fun n x ↦ ∫ y, radialBump ((e n).2 : ℝ) (x.1 - y.1) ∂(κ_prod x)
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦
    (((contDiff_radialBump ((e n).2 : ℝ)).continuous.comp ((continuous_fst.comp continuous_fst).sub
      (continuous_fst.comp continuous_snd))).stronglyMeasurable
      |>.integral_kernel_prod_right').measurable
  let h_good : ℂ × ℂ → ℝ := fun x ↦ ∑' n : ℕ, (D n).indicator (F n) x
  have hh_good_meas : Measurable h_good :=
    Measurable.tsum fun n ↦ (hF_meas n).indicator (hD_meas n)
  let h : ℂ → ℂ → ℝ := fun α ζ ↦ if α ∈ N_bad then 0 else h_good (ζ, α)
  have hh_joint_meas : Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1) :=
    Measurable.ite (hNbad_meas.preimage measurable_snd) measurable_const hh_good_meas
  have hh_eq_weyl : ∀ {α : ℂ}, α ∉ N_bad →
      h α = weylDensity {ζ : ℂ | (ζ, α) ∈ W} ((κ α).map Prod.fst) ∧
      HarmonicOnNhd (h α) {ζ : ℂ | (ζ, α) ∈ W} ∧
      ((κ α).map Prod.fst).restrict {ζ : ℂ | (ζ, α) ∈ W} =
        (volume.restrict {ζ : ℂ | (ζ, α) ∈ W}).withDensity (fun ζ ↦ ENNReal.ofReal (h α ζ)) :=
    fun {α} hα ↦ by
      have _ : IsFiniteMeasure ((κ α).map Prod.fst) := Measure.isFiniteMeasure_map (κ α) Prod.fst
      have h_rat_i : ∀ i : RatTestIdx,
          closedBall (ratComplex (ratTestBall i).1) (ratTestBall i).2 ⊆ {ζ : ℂ | (ζ, α) ∈ W} →
          ∫ b, Δ (ratTestFun i) b ∂((κ α).map Prod.fst) = 0 := fun i hsub ↦ by
        rw [integral_map measurable_fst.aemeasurable
          (((contDiff_and_tsupport_ratTestFun i).1.of_le
            (by simp)).continuous_laplacian.aestronglyMeasurable)]
        exact hg_zero_of_notMem (fun hm ↦ hα (Or.inr hm)) i hsub
      have h_diff : ∀ (c : ℚ × ℚ) (q₁ q₂ : ℚ), 0 < q₁ → q₁ < q₂ →
          closedBall (ratComplex c) (q₂ : ℝ) ⊆ {ζ : ℂ | (ζ, α) ∈ W} →
          ∫ b, Δ (translatedPotential (ratComplex c) q₁ q₂) b ∂((κ α).map Prod.fst) = 0 :=
        fun c q₁ q₂ hq₁ hq₁₂ hsub ↦ by
          simpa [ratTestFun, hq₁, hq₁₂] using
            h_rat_i (Sum.inl (c, q₁, q₂)) (by simpa [ratTestBall, hq₁, hq₁₂] using hsub)
      have h_bump : ∀ (c : ℚ × ℚ) (q : ℚ), 0 < q →
          closedBall (ratComplex c) (q : ℝ) ⊆ {ζ : ℂ | (ζ, α) ∈ W} →
          ∫ b, Δ (translatedBump (ratComplex c) q) b ∂((κ α).map Prod.fst) = 0 :=
        fun c q hq hsub ↦ by
          simpa [ratTestFun, hq] using
            h_rat_i (Sum.inr (c, q)) (by simpa [ratTestBall, hq] using hsub)
      have h_eq : h α = weylDensity {ζ : ℂ | (ζ, α) ∈ W} ((κ α).map Prod.fst) := funext fun ζ ↦ by
        dsimp only [h]; rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hα]
        by_cases hζW : (ζ, α) ∈ W
        · obtain ⟨n₀, hxn₀⟩ := mem_iUnion.mp (hD_union.symm ▸ hζW)
          rw [show h_good (ζ, α) = F n₀ (ζ, α) by
            dsimp only [h_good]
            rw [tsum_eq_single n₀ fun k hk ↦ indicator_of_notMem
              (Disjoint.notMem_of_mem_left (hD_disj hk.symm) hxn₀) _, indicator_of_mem hxn₀]]
          have hxn₀_S : (ζ, α) ∈ S n₀ := disjointed_subset S n₀ hxn₀
          dsimp only [S] at hxn₀_S; split_ifs at hxn₀_S with hq₀
          · have h_sub_ζ : closedBall ζ ((e n₀).2 : ℝ) ⊆ {z : ℂ | (z, α) ∈ W} := fun z hz ↦
              hxn₀_S.2 (by
                rw [mem_closedBall] at hz ⊢
                linarith [mem_ball.mp hxn₀_S.1, dist_triangle z ζ (ratComplex (e n₀).1)])
            rw [weylDensity_eq_integral_of_rat (hW_α α) ((κ α).map Prod.fst)
              (fun K _ _ ↦ measure_lt_top _ K) h_diff hq₀ h_sub_ζ,
              integral_map (f := fun b ↦ radialBump ((e n₀).2 : ℝ) (ζ - b))
                measurable_fst.aemeasurable ((contDiff_radialBump _).continuous.comp
                  (continuous_const.sub continuous_id)).aestronglyMeasurable]
            simp [F, κ_prod, Kernel.comap_apply]
          · exact False.elim hxn₀_S
        · have h_zero : ∀ k : ℕ, (D k).indicator (F k) (ζ, α) = 0 := fun k ↦
            indicator_of_notMem (fun hxk ↦ hζW (hD_union ▸ mem_iUnion.mpr ⟨k, hxk⟩)) _
          simp [h_good, h_zero,
            weylDensity_eq_zero_of_notMem (B := {z : ℂ | (z, α) ∈ W}) ((κ α).map Prod.fst) hζW]
      exact ⟨h_eq,
        h_eq ▸ (contDiffOn_and_harmonicOnNhd_weylDensity (hW_α α) ((κ α).map Prod.fst)
          (fun K _ _ ↦ measure_lt_top _ K) h_diff h_bump).2,
        h_eq ▸ restrict_eq_withDensity_weylDensity (hW_α α) ((κ α).map Prod.fst)
          (fun K _ _ ↦ measure_lt_top _ K) h_diff h_bump⟩
  have hh_nn : ∀ α ζ : ℂ, 0 ≤ h α ζ := fun α ζ ↦ by
    by_cases hα : α ∈ N_bad; · simp [h, hα]
    exact (hh_eq_weyl hα).1 ▸ weylDensity_nonneg _ _ _
  have hh_out : ∀ α ζ : ℂ, (ζ, α) ∉ W → h α ζ = 0 := fun α ζ hζ ↦ by
    by_cases hα : α ∈ N_bad; · simp [h, hα]
    exact (hh_eq_weyl hα).1 ▸ weylDensity_eq_zero_of_notMem _ hζ
  have hh_harm : ∀ α : ℂ, HarmonicOnNhd (h α) {ζ : ℂ | (ζ, α) ∈ W} := fun α ↦ by
    by_cases hα : α ∈ N_bad
    · exact (funext fun _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hα hn : h α = fun _ ↦ 0) ▸
        harmonicOnNhd_const 0
    · exact (hh_eq_weyl hα).2.1
  have h_lint : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂ν =
      ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W}, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ₀ := by
    intro f hf; rw [hκ.lintegral_eq hf]; refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hNbad_null] with α hα
    have hα_nW : κ α Wᶜ = 0 := by by_contra h_ne; exact hα (Or.inl (Or.inr h_ne))
    have hκ₁_ae : ∀ᵐ ζ ∂((κ α).map Prod.fst), ζ ∈ {ζ : ℂ | (ζ, α) ∈ W} := by
      rw [ae_iff]; change ((κ α).map Prod.fst) {ζ : ℂ | (ζ, α) ∈ W}ᶜ = 0
      rw [Measure.map_apply measurable_fst (hW_α α).isClosed_compl.measurableSet]
      refine measure_mono_null (fun ⟨z, β⟩ hp ↦ ?_) (measure_union_null (hκ_fib α) hα_nW)
      by_cases hp2 : β = α; · right; subst hp2; exact hp
      left; exact hp2
    have h_ae_p : f =ᵐ[κ α] fun p ↦ f (p.1, α) := by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (t := (Prod.snd ⁻¹' {α})ᶜ) (fun ⟨ζ, β⟩ hp h2 ↦ hp ?_) (hκ_fib α)
      dsimp only at h2 ⊢; subst h2; rfl
    rw [lintegral_congr_ae h_ae_p,
      ← lintegral_map (f := fun ζ ↦ f (ζ, α)) (hf.comp measurable_prodMk_right) measurable_fst,
      (Measure.restrict_eq_self_of_ae_mem hκ₁_ae).symm.trans (hh_eq_weyl hα).2.2,
      lintegral_withDensity_eq_lintegral_mul _
        (f := fun ζ ↦ ENNReal.ofReal (h α ζ)) (g := fun ζ ↦ f (ζ, α))
        (hh_joint_meas.comp measurable_prodMk_right).ennreal_ofReal
        (hf.comp measurable_prodMk_right)]
    exact lintegral_congr fun ζ ↦ mul_comm _ _
  refine ⟨μ₀, h, hμ₀_fin, hμ₀_proj, hh_joint_meas, hh_nn, hh_out, hh_harm,
    fun α U hU_open hU_conn hU_sub ↦ TauCeti.eq_zero_on_or_pos_on_of_harmonicOnNhd_of_nonneg
      hU_open hU_conn ((hh_harm α).mono hU_sub) (fun z _ ↦ hh_nn α z),
    h_lint, fun g hg ↦ ?_⟩
  rw [integral_eq_of_fiberwise_harmonic_disintegration hW hh_joint_meas hh_nn h_lint g hg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun α ↦
    setIntegral_congr_fun (hW_α α).measurableSet fun ζ _ ↦ by rw [smul_eq_mul, mul_comm])

private lemma setLIntegral_ball_harmonic_ofReal {B : Set ℂ} {z : ℂ} {r : ℝ}
    (hzr : closedBall z r ⊆ B) {u : ℂ → ℝ} (hu_harm : HarmonicOnNhd u B)
    (hu_nn : ∀ ζ ∈ B, 0 ≤ u ζ) :
    ∫⁻ ζ in ball z r, ENNReal.ofReal (u ζ) ∂volume = volume (ball z r) * ENNReal.ofReal (u z) := by
  have h_int : IntegrableOn u (ball z r) volume :=
    (hu_harm.continuousOn.mono hzr).integrableOn_compact
      (isCompact_closedBall z r) |>.mono_set ball_subset_closedBall
  rw [← ofReal_integral_eq_lintegral_ofReal h_int ((ae_restrict_iff' measurableSet_ball).mpr
      (Filter.Eventually.of_forall fun ζ hζ ↦ hu_nn ζ (hzr (ball_subset_closedBall hζ)))),
    (hu_harm.mono hzr).setIntegral_ball_eq, smul_eq_mul, ENNReal.ofReal_mul measureReal_nonneg,
    measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- **Uniqueness of normalized leafwise harmonic disintegrations on a flow box**.
If transversal Borel measures `μ₁, μ₂` supported on `T_dom` (with `μ₁` σ-finite) and jointly
measurable leafwise harmonic families `h₁, h₂` on `B` both normalize `hⱼ α b₀ = 1` at a basepoint
`b₀ ∈ B` and disintegrate the same Borel measure on `ℂ × ℂ`, then `μ₁ = μ₂` and `h₁ α` agrees with
`h₂ α` everywhere on `B` for `μ₁`-almost every `α`. -/
theorem unique_flowBox_harmonic_disintegration {B T_dom : Set ℂ} (hB : IsOpen B)
    (hT : MeasurableSet T_dom) {b₀ : ℂ} (hb₀ : b₀ ∈ B) {ν : Measure (ℂ × ℂ)}
    {μ₁ μ₂ : Measure ℂ} {h₁ h₂ : ℂ → ℂ → ℝ} [SigmaFinite μ₁]
    (hμ₁ : μ₁ T_domᶜ = 0) (hμ₂ : μ₂ T_domᶜ = 0)
    (hh₁_meas : Measurable (fun p : ℂ × ℂ ↦ h₁ p.2 p.1))
    (hh₂_meas : Measurable (fun p : ℂ × ℂ ↦ h₂ p.2 p.1))
    (hh₁_harm : ∀ α ∈ T_dom, HarmonicOnNhd (h₁ α) B)
    (hh₂_harm : ∀ α ∈ T_dom, HarmonicOnNhd (h₂ α) B)
    (hh₁_nn : ∀ α ∈ T_dom, ∀ ζ ∈ B, 0 ≤ h₁ α ζ) (hh₂_nn : ∀ α ∈ T_dom, ∀ ζ ∈ B, 0 ≤ h₂ α ζ)
    (hh₁_norm : ∀ α ∈ T_dom, h₁ α b₀ = 1) (hh₂_norm : ∀ α ∈ T_dom, h₂ α b₀ = 1)
    (h_dis₁ : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂ν = ∫⁻ α, (∫⁻ ζ in B, f (ζ, α) * ENNReal.ofReal (h₁ α ζ) ∂volume) ∂μ₁)
    (h_dis₂ : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂ν = ∫⁻ α, (∫⁻ ζ in B, f (ζ, α) * ENNReal.ofReal (h₂ α ζ) ∂volume) ∂μ₂) :
    μ₁ = μ₂ ∧ ∀ᵐ α ∂μ₁, EqOn (h₁ α) (h₂ α) B := by
  have h_pair_ball : ∀ {z : ℂ} {r : ℝ}, closedBall z r ⊆ B → ∀ {S : Set ℂ}, MeasurableSet S →
      S ⊆ T_dom → volume (ball z r) * ∫⁻ α in S, ENNReal.ofReal (h₁ α z) ∂μ₁ =
        volume (ball z r) * ∫⁻ α in S, ENNReal.ofReal (h₂ α z) ∂μ₂ := fun {z r} hzr {S} hS hST ↦ by
    let f : ℂ × ℂ → ℝ≥0∞ := (ball z r ×ˢ S).indicator 1
    have hf : Measurable f := measurable_const.indicator (isOpen_ball.measurableSet.prod hS)
    have h_side : ∀ (μ : Measure ℂ) (h : ℂ → ℂ → ℝ), Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1) →
        (∀ α ∈ T_dom, HarmonicOnNhd (h α) B) → (∀ α ∈ T_dom, ∀ ζ ∈ B, 0 ≤ h α ζ) →
        ∫⁻ α, (∫⁻ ζ in B, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ =
          volume (ball z r) * ∫⁻ α in S, ENNReal.ofReal (h α z) ∂μ := fun μ h hh_m hh_h hh_n ↦ by
      have h_pt : ∀ α : ℂ, (∫⁻ ζ in B, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) =
          S.indicator (fun α' ↦ volume (ball z r) * ENNReal.ofReal (h α' z)) α := fun α ↦ by
        by_cases hα : α ∈ S
        · rw [indicator_of_mem hα, lintegral_congr (g := (ball z r).indicator
              fun ζ' ↦ ENNReal.ofReal (h α ζ')) (fun ζ ↦ by
                by_cases hζ : ζ ∈ ball z r <;> simp [f, hζ, hα]),
            lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
            inter_eq_self_of_subset_left (ball_subset_closedBall.trans hzr)]
          exact setLIntegral_ball_harmonic_ofReal hzr (hh_h α (hST hα)) (hh_n α (hST hα))
        · have h0 : ∀ ζ : ℂ, f (ζ, α) * ENNReal.ofReal (h α ζ) = 0 := fun ζ ↦ by simp [f, hα]
          simp [hα, h0]
      rw [lintegral_congr h_pt, lintegral_indicator hS,
        lintegral_const_mul _ (f := fun a ↦ ENNReal.ofReal (h a z))
          (hh_m.comp measurable_prodMk_left).ennreal_ofReal]
    rw [← h_side μ₁ h₁ hh₁_meas hh₁_harm hh₁_nn, ← h_dis₁ f hf,
      h_dis₂ f hf, h_side μ₂ h₂ hh₂_meas hh₂_harm hh₂_nn]
  have hμ_eq : μ₁ = μ₂ := by
    obtain ⟨R, hR, hR_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hB.mem_nhds hb₀)
    ext A hA
    have h_inter := h_pair_ball hR_sub (hA.inter hT) inter_subset_right
    have h_eval : ∀ (μ : Measure ℂ) (h : ℂ → ℂ → ℝ), (∀ α ∈ T_dom, h α b₀ = 1) →
        ∫⁻ α in A ∩ T_dom, ENNReal.ofReal (h α b₀) ∂μ = μ (A ∩ T_dom) := fun μ h hh_n ↦ by
      rw [setLIntegral_congr_fun (hA.inter hT) fun α hα ↦ by rw [hh_n α hα.2, ENNReal.ofReal_one]]
      simp
    rw [h_eval μ₁ h₁ hh₁_norm, h_eval μ₂ h₂ hh₂_norm,
      ENNReal.mul_right_inj (measure_ball_pos volume b₀ hR).ne' measure_ball_lt_top.ne] at h_inter
    rw [← measure_inter_add_sdiff A hT, measure_mono_null (sdiff_subset_compl A T_dom) hμ₁,
      add_zero, h_inter, ← measure_inter_add_sdiff (μ := μ₂) A hT,
      measure_mono_null (sdiff_subset_compl A T_dom) hμ₂, add_zero]
  rcases hμ_eq with rfl; refine ⟨rfl, ?_⟩
  have h_rat_ae : ∀ p : (ℚ × ℚ) × ℚ, ∀ᵐ α ∂μ₁,
      α ∈ T_dom → 0 < p.2 → closedBall (ratComplex p.1) (p.2 : ℝ) ⊆ B →
        h₁ α (ratComplex p.1) = h₂ α (ratComplex p.1) := fun ⟨c, q⟩ ↦ by
    by_cases h_cond : 0 < q ∧ closedBall (ratComplex c) (q : ℝ) ⊆ B
    · have hq_r : 0 < (q : ℝ) := by exact_mod_cast h_cond.1
      set z := ratComplex c
      let u₁ : ℂ → ℝ≥0∞ := T_dom.indicator fun α ↦ ENNReal.ofReal (h₁ α z)
      let u₂ : ℂ → ℝ≥0∞ := T_dom.indicator fun α ↦ ENNReal.ofReal (h₂ α z)
      have hu_eq : u₁ =ᵐ[μ₁] u₂ :=
        ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
          ((hh₁_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.indicator hT)
          ((hh₂_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.indicator hT)
          fun A hA _ ↦ by
            have h_eq := (ENNReal.mul_right_inj (measure_ball_pos volume z hq_r).ne'
              measure_ball_lt_top.ne).mp (h_pair_ball h_cond.2 (hA.inter hT) inter_subset_right)
            dsimp only [u₁, u₂]
            rw [lintegral_indicator hT, lintegral_indicator hT, Measure.restrict_restrict hT,
              inter_comm T_dom A, h_eq]
      filter_upwards [hu_eq] with α hα hαT _ _
      have hzB : z ∈ B := h_cond.2 (mem_closedBall_self hq_r.le)
      exact (ENNReal.ofReal_eq_ofReal_iff (hh₁_nn α hαT z hzB) (hh₂_nn α hαT z hzB)).mp
        (by simpa [u₁, u₂, hαT] using hα)
    · exact Filter.Eventually.of_forall fun _ _ hq hsub ↦ False.elim (h_cond ⟨hq, hsub⟩)
  filter_upwards [ae_iff.mpr hμ₁, ae_all_iff.mpr h_rat_ae] with α hαT hα_rat ζ hζ
  obtain ⟨R, hR, hR_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hB.mem_nhds hζ)
  obtain ⟨q, hq0, hqR⟩ := exists_rat_btwn (half_pos hR)
  have hq : 0 < q := by exact_mod_cast hq0
  obtain ⟨c, hc_tend⟩ := tendsto_ratComplex_seq ζ
  have h_ev : (fun n ↦ h₁ α (ratComplex (c n))) =ᶠ[atTop] fun n ↦ h₂ α (ratComplex (c n)) := by
    filter_upwards [hc_tend.eventually (ball_mem_nhds ζ (half_pos hR))] with n hn
    refine hα_rat (c n, q) hαT hq fun z hz ↦ hR_sub ?_
    dsimp only at hz; rw [mem_closedBall] at hz ⊢
    linarith [mem_ball.mp hn, dist_triangle z (ratComplex (c n)) ζ]
  exact tendsto_nhds_unique
    (((hh₁_harm α hαT).continuousOn.continuousAt (hB.mem_nhds hζ)).tendsto.comp hc_tend)
    ((((hh₂_harm α hαT).continuousOn.continuousAt (hB.mem_nhds hζ)).tendsto.comp hc_tend).congr'
      h_ev.symm)

/-- **Berndtsson–Sibony normalized leafwise harmonic disintegration on a connected flow box**.
Let `B, T_dom ⊆ ℂ` be open sets with `B` connected and `b₀ ∈ B`, and let `ν` be a finite Borel
measure supported on `B ×ˢ T_dom` satisfying `∫ p, χ p.2 * Δ ψ p.1 ∂ν = 0` for all smooth
compactly supported test functions `ψ, χ : ℂ → ℝ` with `tsupport ψ ×ˢ tsupport χ ⊆ B ×ˢ T_dom`.
Then there exist a finite Borel measure `μ` on `ℂ` supported on `T_dom` and a jointly measurable
family `h : ℂ → ℂ → ℝ` of strictly positive harmonic functions on `B` normalized by `h α b₀ = 1`
for all `α : ℂ` that disintegrates `ν`, and `(μ, h)` is unique up to `μ`-null sets on `T_dom`. -/
theorem exists_flowBox_harmonic_disintegration {B T_dom : Set ℂ} (hB : IsOpen B)
    (hB_conn : IsConnected B) (hT : IsOpen T_dom) {b₀ : ℂ} (hb₀ : b₀ ∈ B)
    (ν : Measure (ℂ × ℂ)) [IsFiniteMeasure ν] (hν : ν (B ×ˢ T_dom)ᶜ = 0)
    (h_harm : ∀ ψ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → ContDiff ℝ (⊤ : ℕ∞) χ →
      HasCompactSupport ψ → HasCompactSupport χ → tsupport ψ ×ˢ tsupport χ ⊆ B ×ˢ T_dom →
      ∫ p, χ p.2 * Δ ψ p.1 ∂ν = 0) :
    ∃ (μ : Measure ℂ) (h : ℂ → ℂ → ℝ), IsFiniteMeasure μ ∧ μ T_domᶜ = 0 ∧
      Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1) ∧ (∀ α : ℂ, HarmonicOnNhd (h α) B) ∧
      (∀ α : ℂ, ∀ ζ ∈ B, 0 < h α ζ) ∧ (∀ α : ℂ, h α b₀ = 1) ∧
      (∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
        ∫⁻ p, f p ∂ν = ∫⁻ α, (∫⁻ ζ in B, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ) ∧
      (∀ g : ℂ × ℂ → ℝ, Integrable g ν →
        ∫ p, g p ∂ν = ∫ α, (∫ ζ in B, g (ζ, α) * h α ζ ∂volume) ∂μ) ∧
      (∀ (μ' : Measure ℂ) (h' : ℂ → ℂ → ℝ), μ' T_domᶜ = 0 →
        Measurable (fun p : ℂ × ℂ ↦ h' p.2 p.1) → (∀ α ∈ T_dom, HarmonicOnNhd (h' α) B) →
        (∀ α ∈ T_dom, ∀ ζ ∈ B, 0 ≤ h' α ζ) → (∀ α ∈ T_dom, h' α b₀ = 1) →
        (∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
          ∫⁻ p, f p ∂ν = ∫⁻ α, (∫⁻ ζ in B, f (ζ, α) * ENNReal.ofReal (h' α ζ) ∂volume) ∂μ') →
        μ' = μ ∧ ∀ᵐ α ∂μ, EqOn (h' α) (h α) B) := by
  classical
  obtain ⟨μ₀, h₀, hμ₀_fin, -, hh₀_meas, hh₀_nn, -, hh₀_harm, hh₀_dich, hh₀_lint, -⟩ :=
    exists_fiberwise_harmonic_disintegration_on_open (hB.prod hT) ν hν h_harm
  have h_slice_T : ∀ {α : ℂ}, α ∈ T_dom → {ζ : ℂ | (ζ, α) ∈ B ×ˢ T_dom} = B := fun hα ↦ by
    ext ζ; simp [hα]
  have hh₀_b₀_meas : Measurable (fun α : ℂ ↦ h₀ α b₀) :=
    hh₀_meas.comp (measurable_const.prodMk measurable_id)
  let μ : Measure ℂ := (μ₀.restrict T_dom).withDensity (fun α ↦ ENNReal.ofReal (h₀ α b₀))
  have hμ_compl : μ T_domᶜ = 0 := by
    rw [withDensity_apply _ hT.isClosed_compl.measurableSet,
      Measure.restrict_restrict hT.isClosed_compl.measurableSet,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have hμ_fin : IsFiniteMeasure μ := by
    obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hB.mem_nhds hb₀)
    have h_bound : volume (ball b₀ r) * μ Set.univ ≤ ν Set.univ := by
      dsimp only [μ]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← lintegral_const_mul _ hh₀_b₀_meas.ennreal_ofReal, ← lintegral_one,
        hh₀_lint (fun _ ↦ 1) measurable_const, ← lintegral_indicator hT.measurableSet]
      refine lintegral_mono fun α ↦ ?_
      by_cases hα : α ∈ T_dom
      · rw [indicator_of_mem hα, h_slice_T hα,
          ← setLIntegral_ball_harmonic_ofReal hr_sub (h_slice_T hα ▸ hh₀_harm α)
            (fun ζ _ ↦ hh₀_nn α ζ)]
        simpa using lintegral_mono_set (ball_subset_closedBall.trans hr_sub)
      · simp [hα]
    refine ⟨lt_top_iff_ne_top.mpr fun h_top ↦ ?_⟩
    rw [h_top, ENNReal.mul_top (measure_ball_pos volume b₀ hr).ne'] at h_bound
    exact (measure_lt_top ν Set.univ).not_ge h_bound
  let h : ℂ → ℂ → ℝ := fun α ζ ↦ if α ∈ T_dom ∧ 0 < h₀ α b₀ then (h₀ α b₀)⁻¹ * h₀ α ζ else 1
  have hh_meas : Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1) :=
    Measurable.ite ((hT.measurableSet.preimage measurable_snd).inter
      (measurableSet_lt measurable_const (hh₀_b₀_meas.comp measurable_snd)))
      (((hh₀_b₀_meas.comp measurable_snd).inv).mul hh₀_meas) measurable_const
  have hh_harm : ∀ α : ℂ, HarmonicOnNhd (h α) B := fun α ↦ by
    by_cases hc : α ∈ T_dom ∧ 0 < h₀ α b₀
    · rw [show h α = (h₀ α b₀)⁻¹ • h₀ α from
        funext fun _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hc hn]
      exact (h_slice_T hc.1 ▸ hh₀_harm α).const_smul
    · rw [show h α = fun _ ↦ 1 from funext fun _ ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp hc]
      exact harmonicOnNhd_const 1
  have hh_pos : ∀ α : ℂ, ∀ ζ ∈ B, 0 < h α ζ := fun α ζ hζ ↦ by
    dsimp only [h]; split_ifs with hc
    · rcases hh₀_dich α B hB hB_conn.isPreconnected (fun z hz ↦ ⟨hz, hc.1⟩) with h0 | hpos
      · exact False.elim (hc.2.ne' (h0 hb₀))
      · exact mul_pos (inv_pos.mpr hc.2) (hpos ζ hζ)
    · exact zero_lt_one
  have hh_norm : ∀ α : ℂ, h α b₀ = 1 := fun α ↦ by
    dsimp only [h]; split_ifs with hc; · exact inv_mul_cancel₀ hc.2.ne'
    rfl
  have hh_lint : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂ν = ∫⁻ α, (∫⁻ ζ in B, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ := by
    intro f hf
    have h_inner_meas : Measurable
        (fun α : ℂ ↦ ∫⁻ ζ in B, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) := by
      rw [show (fun α : ℂ ↦ ∫⁻ ζ in B, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) =
          fun α ↦ ∫⁻ ζ, (B ×ˢ Set.univ).indicator
            (fun p ↦ f p * ENNReal.ofReal (h p.2 p.1)) (ζ, α) ∂volume by
        ext α; rw [← lintegral_indicator hB.measurableSet]
        exact lintegral_congr fun ζ ↦ by by_cases hζ : ζ ∈ B <;> simp [hζ]]
      exact Measurable.lintegral_prod_left'
        ((hf.mul hh_meas.ennreal_ofReal).indicator (hB.measurableSet.prod MeasurableSet.univ))
    dsimp only [μ]
    rw [hh₀_lint f hf, lintegral_withDensity_eq_lintegral_mul _
      hh₀_b₀_meas.ennreal_ofReal h_inner_meas, ← lintegral_indicator hT.measurableSet]
    refine lintegral_congr fun α ↦ ?_
    by_cases hα : α ∈ T_dom
    · rw [indicator_of_mem hα, h_slice_T hα]; dsimp only [Pi.mul_apply]
      by_cases h_pos : 0 < h₀ α b₀
      · rw [← lintegral_const_mul _ (f := fun ζ ↦ f (ζ, α) * ENNReal.ofReal (h α ζ))
          ((hf.comp measurable_prodMk_right).mul
            (hh_meas.comp measurable_prodMk_right).ennreal_ofReal)]
        refine setLIntegral_congr_fun hB.measurableSet fun ζ _ ↦ ?_
        rw [show h α ζ = (h₀ α b₀)⁻¹ * h₀ α ζ from
          ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hα, h_pos⟩ hn, mul_left_comm,
          ← ENNReal.ofReal_mul h_pos.le, mul_inv_cancel_left₀ h_pos.ne']
      · have h_zero_b₀ : h₀ α b₀ = 0 := le_antisymm (not_lt.mp h_pos) (hh₀_nn α b₀)
        rcases hh₀_dich α B hB hB_conn.isPreconnected (fun z hz ↦ ⟨hz, hα⟩) with h0 | hp
        · rw [h_zero_b₀, ENNReal.ofReal_zero, zero_mul,
            setLIntegral_congr_fun (g := fun _ ↦ 0) hB.measurableSet fun ζ hζ ↦ by simp [h0 hζ]]
          simp
        · exact False.elim ((hp b₀ hb₀).ne' h_zero_b₀)
    · simp [hα]
  have hh_int : ∀ g : ℂ × ℂ → ℝ, Integrable g ν →
      ∫ p, g p ∂ν = ∫ α, (∫ ζ in B, g (ζ, α) * h α ζ ∂volume) ∂μ := fun g hg ↦ by
    have hh_nn_all : ∀ α ζ : ℂ, 0 ≤ h α ζ := fun α ζ ↦ by
      dsimp only [h]; split_ifs with hc; · exact mul_nonneg (inv_nonneg.mpr hc.2.le) (hh₀_nn α ζ)
      exact zero_le_one
    have h_univ : ∀ α : ℂ, {ζ : ℂ | (ζ, α) ∈ B ×ˢ (Set.univ : Set ℂ)} = B := fun _ ↦ by ext; simp
    rw [integral_eq_of_fiberwise_harmonic_disintegration (hB.prod isOpen_univ) hh_meas hh_nn_all
      (fun f hf ↦ by simpa [h_univ] using hh_lint f hf) g hg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun α ↦ by
      dsimp only; rw [h_univ]
      exact setIntegral_congr_fun hB.measurableSet fun _ _ ↦ by rw [smul_eq_mul, mul_comm])
  exact ⟨μ, h, hμ_fin, hμ_compl, hh_meas, hh_harm, hh_pos, hh_norm, hh_lint, hh_int,
    fun μ' h' hμ'_compl hh'_meas hh'_harm hh'_nn hh'_norm hh'_lint ↦ by
      let _ := hμ_fin
      obtain ⟨h_eq_μ, h_ae⟩ :=
        unique_flowBox_harmonic_disintegration hB hT.measurableSet hb₀ hμ_compl hμ'_compl
          hh_meas hh'_meas (fun α _ ↦ hh_harm α) hh'_harm (fun α _ ζ hζ ↦ (hh_pos α ζ hζ).le)
          hh'_nn (fun α _ ↦ hh_norm α) hh'_norm hh_lint hh'_lint
      exact ⟨h_eq_μ.symm, h_ae.mono fun _ h_eq _ hζ ↦ (h_eq hζ).symm⟩⟩

end Papers.arxiv_2011_05909
