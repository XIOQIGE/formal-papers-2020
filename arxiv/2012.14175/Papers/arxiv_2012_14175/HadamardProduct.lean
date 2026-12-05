module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Li, David Sauzin, Shanzhong Sun,
   "Hadamard Product and Resurgence Theory", arXiv:2012.14175v1, https://arxiv.org/abs/2012.14175v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hadamard Product and Shifted Formal Borel Transform

This module formalizes the analytic evaluation of complex power series on their open discs of
convergence, the circle-integral representation of `PowerSeries.hadamardMul` (Eq. `(1.7)`),
and the shifted formal Borel transform `t * R[[t]] → R[[ξ]]` and additive convolution identities
(Eq. `(1.6)`) from Section 1 of *Hadamard Product and Resurgence Theory*
(`arXiv:2012.14175v1`), reusing `PowerSeries.hadamardMul`, `PowerSeries.borelTransform`, and
`PowerSeries.mul_radius_le_radius_hadamardMul` from
`PaperLib.Combinatorics.Analytic.GeneratingSeries`.

## Main declarations

* `Papers.«arxiv-2012.14175».openDiscOfConvergence`,
  `Papers.«arxiv-2012.14175».analyticOnNhd_evalAt_openDiscOfConvergence`: open disc of
  convergence `Metric.eball (0 : ℂ) f.radius` and holomorphicity of `PowerSeries.evalAt f` on it.
* `Papers.«arxiv-2012.14175».radius_hadamardMul_pos`: positivity of the convergence radius of
  `PowerSeries.hadamardMul f g` when `0 < f.radius` and `0 < g.radius`.
* `Papers.«arxiv-2012.14175».hadamardMul_eq_intervalIntegral`,
  `Papers.«arxiv-2012.14175».hadamardMul_eq_circleIntegral`: integral representation
  Eq. `(1.7)` of the Hadamard product.
* `Papers.«arxiv-2012.14175».shiftedBorelTransform`,
  `Papers.«arxiv-2012.14175».expOneSeries`,
  `Papers.«arxiv-2012.14175».hadamardMul_shiftedBorelTransform`,
  `Papers.«arxiv-2012.14175».shiftedBorelTransform_mul_eq_integral`: shifted Borel transform
  `∑ cₙ tⁿ⁺¹ ↦ ∑ (cₙ / n!) ξⁿ` and its multiplicative and additive convolution identities.

## Source correspondence

* Section 1 (`arXiv:2012.14175v1`, lines 784–810, 978–1086): Eqs. `(1.7)` and `(1.6)`.
-/

public section

open Complex Filter MeasureTheory Metric PowerSeries Set intervalIntegral
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2012_14175

section RadiusAndDisc

/-- The open disc of convergence `{ξ : ℂ | (‖ξ‖₊ : ℝ≥0∞) < f.radius}` of a complex formal power
series `f`, realized canonically as `Metric.eball (0 : ℂ) f.radius`. -/
@[expose] noncomputable def openDiscOfConvergence (f : PowerSeries ℂ) : Set ℂ :=
  Metric.eball (0 : ℂ) f.radius

/-- Defining equality for `openDiscOfConvergence`. -/
theorem openDiscOfConvergence_def (f : PowerSeries ℂ) :
    openDiscOfConvergence f = Metric.eball (0 : ℂ) f.radius := rfl

/-- Membership characterization of `openDiscOfConvergence`. -/
@[simp, grind =]
theorem mem_openDiscOfConvergence {f : PowerSeries ℂ} {ξ : ℂ} :
    ξ ∈ openDiscOfConvergence f ↔ (‖ξ‖₊ : ℝ≥0∞) < f.radius := by
  simp [openDiscOfConvergence, Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]

/-- `openDiscOfConvergence f` equals `Metric.eball 0 f.radius`. -/
theorem openDiscOfConvergence_eq_eball (f : PowerSeries ℂ) :
    openDiscOfConvergence f = Metric.eball (0 : ℂ) f.radius := rfl

/-- The open disc of convergence is an open set in `ℂ`. -/
theorem isOpen_openDiscOfConvergence (f : PowerSeries ℂ) :
    IsOpen (openDiscOfConvergence f) :=
  Metric.isOpen_eball

/-- The open disc of convergence is convex. -/
theorem convex_openDiscOfConvergence (f : PowerSeries ℂ) :
    Convex ℝ (openDiscOfConvergence f) :=
  convex_eball 0 f.radius

/-- Zero belongs to `openDiscOfConvergence f` whenever `0 < f.radius`. -/
theorem zero_mem_openDiscOfConvergence {f : PowerSeries ℂ} (hf : 0 < f.radius) :
    (0 : ℂ) ∈ openDiscOfConvergence f := by
  simpa using hf

/-- Any series whose radius is at least `Real.toNNReal R₀` satisfies `OnOpenDisc R₀`. -/
theorem onOpenDisc_of_le_radius {f : PowerSeries ℂ} {R₀ : ℝ}
    (hR : (Real.toNNReal R₀ : ℝ≥0∞) ≤ f.radius) : f.OnOpenDisc R₀ := by
  rw [onOpenDisc_iff]
  intro r hrpos hrlt
  apply isRestricted_of_lt_radius
  have hrnn : (‖r‖₊ : ℝ≥0∞) < (Real.toNNReal R₀ : ℝ≥0∞) := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_of_nonneg hrpos.le,
      Real.coe_toNNReal _ (hrpos.trans hrlt).le]
    exact hrlt
  exact hrnn.trans_le hR

private lemma evalAt_eq_ofScalars_sum (f : PowerSeries ℂ) (ξ : ℂ) :
    f.evalAt ξ = (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f).sum ξ := by
  rw [evalAt_def, FormalMultilinearSeries.sum]
  refine tsum_congr fun n ↦ ?_
  simp [smul_eq_mul, mul_comm]

/-- `PowerSeries.evalAt f` is analytic at every point of `openDiscOfConvergence f`. -/
theorem analyticOnNhd_evalAt_openDiscOfConvergence (f : PowerSeries ℂ) :
    AnalyticOnNhd ℂ f.evalAt (openDiscOfConvergence f) := by
  have hfun : f.evalAt = (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f).sum :=
    funext (evalAt_eq_ofScalars_sum f)
  rw [hfun, openDiscOfConvergence_eq_eball, radius_eq_radius_ofScalars ℂ f]
  exact FormalMultilinearSeries.analyticOnNhd

/-- Inside `openDiscOfConvergence f`, `f.evalAt` has the formal power series expansion
`∑ n, coeff n f * ξⁿ`. -/
theorem hasSum_evalAt_of_mem_openDisc {f : PowerSeries ℂ} {ξ : ℂ}
    (hξ : ξ ∈ openDiscOfConvergence f) :
    HasSum (fun n ↦ coeff n f * ξ ^ n) (f.evalAt ξ) := by
  obtain ⟨R₀, hξR, hRf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (mem_openDiscOfConvergence.mp hξ)
  have hOn : f.OnOpenDisc R₀ := onOpenDisc_of_le_radius (by
    simpa [Real.toNNReal_coe] using hRf.le)
  have hξ_norm : ‖ξ‖ < (R₀ : ℝ) := by
    rw [← coe_nnNorm, NNReal.coe_lt_coe, ← ENNReal.coe_lt_coe]
    exact hξR
  simpa [smul_eq_mul] using hOn.hasSum_evalAt hξ_norm

/-- Inside `openDiscOfConvergence f`, the weighted coefficient norms `‖coeff n f‖ * ‖ξ‖ ^ n`
are summable. -/
theorem summable_norm_coeff_mul_pow_of_mem_openDisc {f : PowerSeries ℂ} {ξ : ℂ}
    (hξ : ξ ∈ openDiscOfConvergence f) :
    Summable fun n ↦ ‖coeff n f‖ * ‖ξ‖ ^ n := by
  obtain ⟨R₀, hξR, hRf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (mem_openDiscOfConvergence.mp hξ)
  have hOn : f.OnOpenDisc R₀ := onOpenDisc_of_le_radius (by
    simpa [Real.toNNReal_coe] using hRf.le)
  have hξ_norm : |‖ξ‖| < (R₀ : ℝ) := by
    rw [abs_norm, ← coe_nnNorm, NNReal.coe_lt_coe, ← ENNReal.coe_lt_coe]
    exact hξR
  exact hOn.summable_norm_coeff_mul_pow hξ_norm

/-- If `f` and `g` have positive radii of convergence, then `PowerSeries.hadamardMul f g` also has
positive radius of convergence. -/
theorem radius_hadamardMul_pos {f g : PowerSeries ℂ} (hf : 0 < f.radius) (hg : 0 < g.radius) :
    0 < (hadamardMul f g).radius :=
  (ENNReal.mul_pos hf.ne' hg.ne').trans_le (mul_radius_le_radius_hadamardMul f g)

end RadiusAndDisc

section IntegralRepresentation

private lemma intervalIntegral_exp_two_pi_I_int (k : ℤ) :
    ∫ s in (0 : ℝ)..1, Complex.exp (2 * π * I * k * s) = if k = 0 then (1 : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hk0 : (2 * π * I * (k : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero, hk]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (2 * π * I * k)⁻¹ * Complex.exp (2 * π * I * k * t))
          (Complex.exp (2 * π * I * k * s)) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * π * I * (k : ℂ) * t) (2 * π * I * k) s := by
        simpa [Complex.ofRealCLM_apply] using
          Complex.ofRealCLM.hasDerivAt.const_mul (2 * π * I * k)
      have hexp := (Complex.hasDerivAt_exp _).comp s hlin
      exact (hexp.const_mul (2 * π * I * (k : ℂ))⁻¹).congr_deriv (by field_simp [hk0])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hper : Complex.exp (2 * π * I * (k : ℂ)) = 1 := by
      have harg : 2 * π * I * (k : ℂ) = (k : ℤ) * (2 * π * I) := by ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hper]

private lemma intervalIntegral_circle_monomial {ρ : ℝ} (hρ : 0 < ρ) (ξ : ℂ) (n m : ℕ) :
    ∫ s in (0 : ℝ)..1,
      ((ρ : ℂ) * Complex.exp (2 * π * I * s)) ^ n *
        (ξ / ((ρ : ℂ) * Complex.exp (2 * π * I * s))) ^ m =
      if n = m then ξ ^ n else 0 := by
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
  have hfun : (fun s : ℝ ↦ ((ρ : ℂ) * Complex.exp (2 * π * I * s)) ^ n *
      (ξ / ((ρ : ℂ) * Complex.exp (2 * π * I * s))) ^ m) =
      fun s : ℝ ↦ ((ρ : ℂ) ^ n * ξ ^ m / (ρ : ℂ) ^ m) *
        Complex.exp (2 * π * I * (((n : ℤ) - (m : ℤ)) : ℂ) * s) := by
    ext s
    have hexp_ne : Complex.exp (2 * π * I * s) ≠ 0 := Complex.exp_ne_zero _
    rw [mul_pow, div_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have harg : (2 * π * I * (((n : ℤ) - (m : ℤ)) : ℂ) * s) =
        (n : ℂ) * (2 * π * I * s) - (m : ℂ) * (2 * π * I * s) := by
      push_cast; ring
    rw [harg, Complex.exp_sub]
    field_simp [hρc, hexp_ne]
  rw [hfun, intervalIntegral.integral_const_mul]
  have hinter := intervalIntegral_exp_two_pi_I_int ((n : ℤ) - (m : ℤ))
  have hcast : ((n : ℤ) - (m : ℤ) : ℂ) = (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) := by push_cast; rfl
  rw [hcast]
  change ((ρ : ℂ) ^ n * ξ ^ m / (ρ : ℂ) ^ m) *
      (∫ s in (0 : ℝ)..1, Complex.exp (2 * π * I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * s)) = _
  rw [hinter]
  by_cases hnm : n = m
  · subst hnm
    simp [hρc]
  · have hk : (n : ℤ) - (m : ℤ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hnm)
    simp [hk, hnm]

/-- **Interval-integral representation of the Hadamard product**: for `0 < ρ < R_f` and
`‖ξ‖ < ρ * R_g`,
`(f ⊙ g)(ξ) = ∫ s in 0..1, f(ρ e^{2πis}) * g(ξ / (ρ e^{2πis}))`. -/
theorem hadamardMul_eq_intervalIntegral {f g : PowerSeries ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hρf : (Real.toNNReal ρ : ℝ≥0∞) < f.radius) {ξ : ℂ}
    (hξg : (‖ξ‖₊ : ℝ≥0∞) < (Real.toNNReal ρ : ℝ≥0∞) * g.radius) :
    (hadamardMul f g).evalAt ξ =
      ∫ s in (0 : ℝ)..1,
        f.evalAt (ρ * Complex.exp (2 * π * I * s)) *
          g.evalAt (ξ / (ρ * Complex.exp (2 * π * I * s))) := by
  let ζ : ℝ → ℂ := fun s ↦ (ρ : ℂ) * Complex.exp (2 * π * I * s)
  have hζ_ne (s : ℝ) : ζ s ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)
  have hζ_norm (s : ℝ) : ‖ζ s‖ = ρ := by
    have hexp : ‖Complex.exp (2 * π * I * s)‖ = 1 := by
      rw [show (2 * π * I * (s : ℂ)) = ((2 * π * s : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [ζ, Real.norm_of_nonneg hρ.le, hexp]
  have hζ_nnnorm (s : ℝ) : ‖ζ s‖₊ = Real.toNNReal ρ := by
    ext; simp [hζ_norm s, Real.coe_toNNReal ρ hρ.le]
  have hζ_disc (s : ℝ) : ζ s ∈ openDiscOfConvergence f := by
    rw [mem_openDiscOfConvergence, hζ_nnnorm s]
    exact hρf
  have hquot_disc : ξ / (ρ : ℂ) ∈ openDiscOfConvergence g := by
    rw [mem_openDiscOfConvergence]
    have hρ_pos_nn : (0 : ℝ≥0) < Real.toNNReal ρ := Real.toNNReal_pos.mpr hρ
    have hquot_nn : ‖ξ / (ρ : ℂ)‖₊ = ‖ξ‖₊ / Real.toNNReal ρ := by
      ext
      simp [Real.norm_of_nonneg hρ.le, Real.coe_toNNReal ρ hρ.le]
    rw [hquot_nn, ENNReal.coe_div hρ_pos_nn.ne',
      ENNReal.div_lt_iff (Or.inl (ENNReal.coe_ne_zero.mpr hρ_pos_nn.ne'))
        (Or.inl ENNReal.coe_ne_top)]
    simpa [mul_comm] using hξg
  have hquot_s_disc (s : ℝ) : ξ / ζ s ∈ openDiscOfConvergence g := by
    rw [mem_openDiscOfConvergence]
    have hnorm_eq : ‖ξ / ζ s‖₊ = ‖ξ / (ρ : ℂ)‖₊ := by
      ext; simp [hζ_norm s, Real.norm_of_nonneg hρ.le]
    rw [hnorm_eq]
    exact mem_openDiscOfConvergence.mp hquot_disc
  have hf_sum (s : ℝ) : HasSum (fun n ↦ coeff n f * (ζ s) ^ n) (f.evalAt (ζ s)) :=
    hasSum_evalAt_of_mem_openDisc (hζ_disc s)
  have hg_sum (s : ℝ) :
      HasSum (fun m ↦ coeff m g * (ξ / ζ s) ^ m) (g.evalAt (ξ / ζ s)) :=
    hasSum_evalAt_of_mem_openDisc (hquot_s_disc s)
  have hf_cont : Continuous (fun s : ℝ ↦ f.evalAt (ζ s)) := by
    have hζ_cont : Continuous ζ := by unfold ζ; fun_prop
    exact (analyticOnNhd_evalAt_openDiscOfConvergence f).continuousOn.comp_continuous
      hζ_cont hζ_disc
  have hq_cont : Continuous (fun s : ℝ ↦ ξ / ζ s) :=
    continuous_const.div (by unfold ζ; fun_prop) hζ_ne
  obtain ⟨M_f, hM_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
  have hM_f_nn : 0 ≤ M_f := (norm_nonneg _).trans (hM_f 0 ⟨le_rfl, zero_le_one⟩)
  have h_outer :
      HasSum (fun m : ℕ ↦ ∫ s in (0 : ℝ)..1, f.evalAt (ζ s) * (coeff m g * (ξ / ζ s) ^ m))
        (∫ s in (0 : ℝ)..1, f.evalAt (ζ s) * g.evalAt (ξ / ζ s)) := by
    let c_out : ℕ → ℝ := fun m ↦ M_f * (‖coeff m g‖ * ‖ξ / (ρ : ℂ)‖ ^ m)
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ ↦ c_out m)
      (fun m ↦ (hf_cont.mul (Continuous.const_mul (hq_cont.pow m) _)).aestronglyMeasurable)
      (fun m ↦ Eventually.of_forall fun s hs ↦ ?_)
      (Eventually.of_forall fun _ _ ↦
        (summable_norm_coeff_mul_pow_of_mem_openDisc hquot_disc).mul_left M_f)
      intervalIntegrable_const
      (Eventually.of_forall fun s _ ↦ (hg_sum s).mul_left (f.evalAt (ζ s)))
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hs)
    have hnorm_q : ‖ξ / ζ s‖ = ‖ξ / (ρ : ℂ)‖ := by
      simp [hζ_norm s, Real.norm_of_nonneg hρ.le]
    calc
      ‖f.evalAt (ζ s) * (coeff m g * (ξ / ζ s) ^ m)‖
        = ‖f.evalAt (ζ s)‖ * (‖coeff m g‖ * ‖ξ / ζ s‖ ^ m) := by simp [norm_pow]
      _ ≤ M_f * (‖coeff m g‖ * ‖ξ / (ρ : ℂ)‖ ^ m) := by
        rw [hnorm_q]
        exact mul_le_mul_of_nonneg_right (hM_f s hs') (by positivity)
  have h_inner (m : ℕ) :
      HasSum (fun n : ℕ ↦ ∫ s in (0 : ℝ)..1, (coeff n f * (ζ s) ^ n) * (coeff m g * (ξ / ζ s) ^ m))
        (∫ s in (0 : ℝ)..1, f.evalAt (ζ s) * (coeff m g * (ξ / ζ s) ^ m)) := by
    let c_in : ℕ → ℝ := fun n ↦ (‖coeff n f‖ * ρ ^ n) * (‖coeff m g‖ * ‖ξ / (ρ : ℂ)‖ ^ m)
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ c_in n)
      (fun n ↦ ((Continuous.const_mul ((by unfold ζ; fun_prop : Continuous ζ).pow n) _).mul
        (Continuous.const_mul (hq_cont.pow m) _)).aestronglyMeasurable)
      (fun n ↦ Eventually.of_forall fun s _ ↦ ?_)
      (Eventually.of_forall fun _ _ ↦ by
        have hs0 := summable_norm_coeff_mul_pow_of_mem_openDisc (hζ_disc 0)
        rw [hζ_norm 0] at hs0
        exact hs0.mul_right _)
      intervalIntegrable_const
      (Eventually.of_forall fun s _ ↦ (hf_sum s).mul_right _)
    have hnorm_q : ‖ξ / ζ s‖ = ‖ξ‖ / ρ := by
      simp [hζ_norm s]
    simp [c_in, norm_pow, hζ_norm s, abs_of_pos hρ]
  have h_eval_inner (m : ℕ) :
      ∫ s in (0 : ℝ)..1, f.evalAt (ζ s) * (coeff m g * (ξ / ζ s) ^ m) =
        coeff m (hadamardMul f g) * ξ ^ m := by
    have hsum := (h_inner m).tsum_eq.symm
    have hterm (n : ℕ) :
        ∫ s in (0 : ℝ)..1, (coeff n f * (ζ s) ^ n) * (coeff m g * (ξ / ζ s) ^ m) =
          if n = m then coeff m f * coeff m g * ξ ^ m else 0 := by
      have hrw : (fun s : ℝ ↦ (coeff n f * (ζ s) ^ n) * (coeff m g * (ξ / ζ s) ^ m)) =
          fun s : ℝ ↦ (coeff n f * coeff m g) * ((ζ s) ^ n * (ξ / ζ s) ^ m) := by
        ext s; ring
      rw [hrw, intervalIntegral.integral_const_mul, intervalIntegral_circle_monomial hρ ξ n m]
      split_ifs with hnm
      · subst hnm; ring
      · simp
    simp_rw [hterm] at hsum
    rw [hsum, tsum_ite_eq]
    simp
  have hfg_disc : ξ ∈ openDiscOfConvergence (hadamardMul f g) := by
    rw [mem_openDiscOfConvergence]
    exact hξg.trans_le ((mul_le_mul_left hρf.le g.radius).trans
      (mul_radius_le_radius_hadamardMul f g))
  have h_outer' :
      HasSum (fun m ↦ coeff m (hadamardMul f g) * ξ ^ m)
        (∫ s in (0 : ℝ)..1, f.evalAt (ζ s) * g.evalAt (ξ / ζ s)) := by
    refine h_outer.congr_fun fun m ↦ ?_
    exact (h_eval_inner m).symm
  exact (hasSum_evalAt_of_mem_openDisc hfg_disc).unique h_outer'

/-- **Circle-integral representation of the Hadamard product** (Eq. `(1.7)`): for
`0 < ρ < R_f` and `‖ξ‖ < ρ * R_g`,
`(f ⊙ g)(ξ) = (2 * π * I)⁻¹ * ∮ ζ in C(0, ρ), f(ζ) * g(ξ / ζ) * ζ⁻¹`. -/
theorem hadamardMul_eq_circleIntegral {f g : PowerSeries ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hρf : (Real.toNNReal ρ : ℝ≥0∞) < f.radius) {ξ : ℂ}
    (hξg : (‖ξ‖₊ : ℝ≥0∞) < (Real.toNNReal ρ : ℝ≥0∞) * g.radius) :
    (hadamardMul f g).evalAt ξ =
      (2 * π * I : ℂ)⁻¹ *
        ∮ ζ in C(0, ρ), f.evalAt ζ * g.evalAt (ξ / ζ) * ζ⁻¹ := by
  rw [hadamardMul_eq_intervalIntegral hρ hρf hξg, circleIntegral]
  simp_rw [smul_eq_mul]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ deriv (circleMap 0 ρ) θ *
      (f.evalAt (circleMap 0 ρ θ) * g.evalAt (ξ / circleMap 0 ρ θ) * (circleMap 0 ρ θ)⁻¹))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * π) Real.two_pi_pos.ne'
  simp only [mul_zero, mul_one] at hsub
  have hsub' : ∫ θ in (0 : ℝ)..2 * π,
      deriv (circleMap 0 ρ) θ *
        (f.evalAt (circleMap 0 ρ θ) * g.evalAt (ξ / circleMap 0 ρ θ) * (circleMap 0 ρ θ)⁻¹) =
      (2 * π : ℂ) * ∫ s in (0 : ℝ)..1,
        deriv (circleMap 0 ρ) (2 * π * s) *
          (f.evalAt (circleMap 0 ρ (2 * π * s)) * g.evalAt (ξ / circleMap 0 ρ (2 * π * s)) *
            (circleMap 0 ρ (2 * π * s))⁻¹) := by
    have h1 := congrArg ((2 * π : ℝ) • ·) hsub
    rw [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul] at h1
    simpa [Complex.real_smul] using h1.symm
  rw [hsub', ← mul_assoc, ← intervalIntegral.integral_const_mul]
  symm
  congr 1; ext s
  have hcm : circleMap 0 ρ (2 * π * s) = (ρ : ℂ) * Complex.exp (2 * π * I * s) := by
    simp only [circleMap, zero_add]
    congr 2; push_cast; ring
  have hderiv : deriv (circleMap 0 ρ) (2 * π * s) =
      (ρ : ℂ) * Complex.exp (2 * π * I * s) * I := by
    rw [deriv_circleMap, hcm]
  have hne : (ρ : ℂ) * Complex.exp (2 * π * I * s) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
  rw [hcm, hderiv]
  field_simp [Real.pi_ne_zero, I_ne_zero, hne, hρc]

end IntegralRepresentation

section BorelTransform

/-- The shifted formal Borel transform `ℬ(∑ cₙ tⁿ⁺¹) = ∑ (cₙ / n!) ξⁿ` from `t * R[[t]]` to
`R[[ξ]]`, obtained by applying `PowerSeries.borelTransform` to the coefficient-shifted series
`mk fun n ↦ coeff (n + 1) f`. -/
@[expose] noncomputable def shiftedBorelTransform {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) : PowerSeries R :=
  borelTransform (mk fun n ↦ coeff (n + 1) f)

/-- Defining equation for `shiftedBorelTransform`. -/
theorem shiftedBorelTransform_def {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) :
    shiftedBorelTransform f = borelTransform (mk fun n ↦ coeff (n + 1) f) := rfl

/-- The `n`-th coefficient of `shiftedBorelTransform f` equals
`algebraMap ℚ R (1 / n!) * coeff (n + 1) f`. -/
@[simp, grind =]
theorem coeff_shiftedBorelTransform {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (n : ℕ) :
    coeff n (shiftedBorelTransform f) =
      algebraMap ℚ R (1 / n.factorial) * coeff (n + 1) f := by
  rw [shiftedBorelTransform_def, coeff_borelTransform, coeff_mk]

private lemma algebraMap_inv_factorial_eq {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    algebraMap ℚ R (1 / n.factorial) = (Nat.factorial n : R)⁻¹ := by
  rw [one_div, map_inv₀, map_natCast]

/-- The shifted exponential series `e₁(t) = t * exp(t) = ∑ tⁿ⁺¹ / n!`. -/
@[expose] noncomputable def expOneSeries (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  X * PowerSeries.exp R

/-- Defining equation for `expOneSeries`. -/
theorem expOneSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    expOneSeries R = X * PowerSeries.exp R := rfl

/-- The constant coefficient of `expOneSeries R` is `0`. -/
@[simp]
theorem coeff_zero_expOneSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    coeff 0 (expOneSeries R) = 0 := by
  simp [expOneSeries]

/-- The `(n + 1)`-st coefficient of `expOneSeries R` is `algebraMap ℚ R (1 / n!)`. -/
@[simp]
theorem coeff_succ_expOneSeries (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    coeff (n + 1) (expOneSeries R) = algebraMap ℚ R (1 / n.factorial) := by
  simp [expOneSeries, ← egf_const_one]

/-- Expressing `shiftedBorelTransform` as the Hadamard product of `PowerSeries.exp R` with the
shifted series `mk (fun n ↦ coeff (n + 1) f)`. -/
theorem shiftedBorelTransform_eq_hadamardMul_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) :
    shiftedBorelTransform f =
      hadamardMul (PowerSeries.exp R) (mk fun n ↦ coeff (n + 1) f) := by
  rw [shiftedBorelTransform_def, borelTransform_eq_hadamardMul_exp, hadamardMul_comm]

/-- Multiplicativity of `shiftedBorelTransform` under `e₁ ⊙ ·`:
`ℬ(f₁) ⊙ ℬ(f₂) = ℬ(e₁ ⊙ f₁ ⊙ f₂)`. -/
theorem hadamardMul_shiftedBorelTransform {R : Type*} [CommRing R] [Algebra ℚ R]
    (f₁ f₂ : PowerSeries R) :
    hadamardMul (shiftedBorelTransform f₁) (shiftedBorelTransform f₂) =
      shiftedBorelTransform (hadamardMul (expOneSeries R) (hadamardMul f₁ f₂)) := by
  ext n
  simp only [coeff_hadamardMul, coeff_shiftedBorelTransform, coeff_succ_expOneSeries]
  ring

private lemma intervalIntegral_pow_mul_one_sub_pow (k j : ℕ) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ k * (1 - (t : ℂ)) ^ j =
      ((Nat.factorial k : ℂ) * (Nat.factorial j : ℂ)) / (Nat.factorial (k + j + 1) : ℂ) := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ -((1 - (r : ℂ)) ^ (j + 1)) / ((j + 1 : ℕ) : ℂ))
          ((1 - (t : ℂ)) ^ j) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ (1 - (r : ℂ))) (-1 : ℂ) t := by
        simpa using ((hasDerivAt_const (t : ℂ) (1 : ℂ)).sub (hasDerivAt_id (t : ℂ))).comp_ofReal
      have hpow := h1.pow (j + 1)
      have hdiv := (hpow.neg).div_const ((j + 1 : ℕ) : ℂ)
      have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      refine hdiv.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hfj : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [Nat.factorial_succ]
    simp only [ofReal_one, sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, neg_zero, zero_div, ofReal_zero, sub_zero, one_pow, zero_sub,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hne, hfj]
  | succ k ih =>
    have hderiv_prod : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ (k + 1) * (1 - (r : ℂ)) ^ (j + 1))
          (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k * (1 - (t : ℂ)) ^ (j + 1) -
            ((j + 1 : ℕ) : ℂ) * (t : ℂ) ^ (k + 1) * (1 - (t : ℂ)) ^ j) t := fun t _ ↦ by
      have hu : HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) t := by
        simpa using ((hasDerivAt_id (t : ℂ)).pow (k + 1)).comp_ofReal
      have h1 : HasDerivAt (fun r : ℝ ↦ (1 - (r : ℂ))) (-1 : ℂ) t := by
        simpa using ((hasDerivAt_const (t : ℂ) (1 : ℂ)).sub (hasDerivAt_id (t : ℂ))).comp_ofReal
      have hv : HasDerivAt (fun r : ℝ ↦ (1 - (r : ℂ)) ^ (j + 1))
          (-(((j + 1 : ℕ) : ℂ) * (1 - (t : ℂ)) ^ j)) t := by
        have h := h1.pow (j + 1)
        simp only [Nat.add_sub_cancel] at h
        exact h.congr_deriv (by ring)
      exact (hu.mul hv).congr_deriv (by ring)
    have hint_diff := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    simp only [ofReal_one, sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, mul_zero, ofReal_zero, zero_mul, sub_self] at hint_diff
    have hint1 :
        Continuous (fun t : ℝ ↦ ((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k * (1 - (t : ℂ)) ^ (j + 1)) := by
      fun_prop
    have hint2 :
        Continuous (fun t : ℝ ↦ ((j + 1 : ℕ) : ℂ) * (t : ℂ) ^ (k + 1) * (1 - (t : ℂ)) ^ j) := by
      fun_prop
    rw [intervalIntegral.integral_sub (hint1.intervalIntegrable 0 1) (hint2.intervalIntegrable 0 1),
      sub_eq_zero] at hint_diff
    have hsplit1 : ∫ t in (0 : ℝ)..1,
        ((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k * (1 - (t : ℂ)) ^ (j + 1) =
        ((k + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ k * (1 - (t : ℂ)) ^ (j + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    have hsplit2 : ∫ t in (0 : ℝ)..1,
        ((j + 1 : ℕ) : ℂ) * (t : ℂ) ^ (k + 1) * (1 - (t : ℂ)) ^ j =
        ((j + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (k + 1) * (1 - (t : ℂ)) ^ j := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    rw [hsplit1, hsplit2] at hint_diff
    have hj_ne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hibp' : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (k + 1) * (1 - (t : ℂ)) ^ j =
        (((k + 1 : ℕ) : ℂ) / ((j + 1 : ℕ) : ℂ)) *
          ∫ t in (0 : ℝ)..1, (t : ℂ) ^ k * (1 - (t : ℂ)) ^ (j + 1) := by
      rw [div_mul_eq_mul_div, eq_div_iff hj_ne]
      simpa [mul_comm] using hint_diff.symm
    rw [hibp', ih (j + 1)]
    have hfac_k : (Nat.factorial (k + 1) : ℂ) = ((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_j : (Nat.factorial (j + 1) : ℂ) = ((j + 1 : ℕ) : ℂ) * (Nat.factorial j : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hkj : k + (j + 1) + 1 = k + 1 + j + 1 := by omega
    rw [hkj, hfac_k, hfac_j]
    field_simp [hj_ne]

/-- **Additive convolution identity (Eq. `(1.6)`)**: for `f₁, f₂ ∈ t * ℂ[[t]]` whose
shifted Borel transforms `ℬ f₁` and `ℬ f₂` have convergence radii exceeding `‖ξ‖`,
`ℬ(f₁ * f₂)(ξ) = ∫ t in 0..1, (ℬ f₁)(t * ξ) * (ℬ f₂)((1 - t) * ξ) * ξ`. -/
theorem shiftedBorelTransform_mul_eq_integral {f₁ f₂ : PowerSeries ℂ}
    (hf₁0 : coeff 0 f₁ = 0) (hf₂0 : coeff 0 f₂ = 0) {ξ : ℂ}
    (hξ₁ : ξ ∈ openDiscOfConvergence (shiftedBorelTransform f₁))
    (hξ₂ : ξ ∈ openDiscOfConvergence (shiftedBorelTransform f₂)) :
    (shiftedBorelTransform (f₁ * f₂)).evalAt ξ =
      ∫ t in (0 : ℝ)..1,
        (shiftedBorelTransform f₁).evalAt (t * ξ) *
          (shiftedBorelTransform f₂).evalAt ((1 - t) * ξ) * ξ := by
  let b₁ := shiftedBorelTransform f₁
  let b₂ := shiftedBorelTransform f₂
  have hb₁_disc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * ξ ∈ openDiscOfConvergence b₁ := by
    rw [mem_openDiscOfConvergence] at hξ₁ ⊢
    have hle : (‖(t : ℂ) * ξ‖₊ : ℝ≥0∞) ≤ (‖ξ‖₊ : ℝ≥0∞) := by
      rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact hle.trans_lt hξ₁
  have hb₂_disc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((1 - t : ℝ) : ℂ) * ξ ∈ openDiscOfConvergence b₂ := by
    rw [mem_openDiscOfConvergence] at hξ₂ ⊢
    have hle : (‖((1 - t : ℝ) : ℂ) * ξ‖₊ : ℝ≥0∞) ≤ (‖ξ‖₊ : ℝ≥0∞) := by
      rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
    exact hle.trans_lt hξ₂
  have hb₁_cont : ContinuousOn (fun t : ℝ ↦ b₁.evalAt ((t : ℂ) * ξ)) (Icc 0 1) := by
    refine (analyticOnNhd_evalAt_openDiscOfConvergence b₁).continuousOn.comp ?_ hb₁_disc
    exact (Complex.continuous_ofReal.mul continuous_const).continuousOn
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hb₁_cont
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, zero_le_one⟩)
  have h_outer :
      HasSum (fun j : ℕ ↦ ∫ t in (0 : ℝ)..1,
          b₁.evalAt ((t : ℂ) * ξ) * (coeff j b₂ * (((1 - t : ℝ) : ℂ) * ξ) ^ j) * ξ)
        (∫ t in (0 : ℝ)..1, b₁.evalAt ((t : ℂ) * ξ) * b₂.evalAt ((1 - (t : ℂ)) * ξ) * ξ) := by
    let c_out : ℕ → ℝ := fun j ↦ M₁ * (‖coeff j b₂‖ * ‖ξ‖ ^ j) * ‖ξ‖
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ ↦ c_out j)
      (fun j ↦ (hb₁_cont.mul (Continuous.continuousOn (by fun_prop)) |>.mul
        continuousOn_const).aestronglyMeasurable measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl))
      (fun j ↦ Eventually.of_forall fun t ht ↦ ?_)
      (Eventually.of_forall fun _ _ ↦
        ((summable_norm_coeff_mul_pow_of_mem_openDisc hξ₂).mul_left M₁).mul_right ‖ξ‖)
      intervalIntegrable_const
      (Eventually.of_forall fun t ht ↦ ?_)
    · have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at ht)
      have h1t : ‖((1 - t : ℝ) : ℂ) * ξ‖ ≤ ‖ξ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht'.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht'.1])
      calc
        ‖b₁.evalAt ((t : ℂ) * ξ) * (coeff j b₂ * (((1 - t : ℝ) : ℂ) * ξ) ^ j) * ξ‖
          = ‖b₁.evalAt ((t : ℂ) * ξ)‖ * (‖coeff j b₂‖ * ‖((1 - t : ℝ) : ℂ) * ξ‖ ^ j) * ‖ξ‖ := by
            simp [norm_pow]
        _ ≤ M₁ * (‖coeff j b₂‖ * ‖ξ‖ ^ j) * ‖ξ‖ := by
          gcongr
          exact hM₁ t ht'
    · have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at ht)
      have hsum := ((hasSum_evalAt_of_mem_openDisc (hb₂_disc t ht')).mul_left
        (b₁.evalAt ((t : ℂ) * ξ))).mul_right ξ
      simpa only [ofReal_sub, ofReal_one] using hsum
  have h_inner (j : ℕ) :
      HasSum (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1,
          (coeff k b₁ * ((t : ℂ) * ξ) ^ k) * (coeff j b₂ * (((1 - t : ℝ) : ℂ) * ξ) ^ j) * ξ)
        (∫ t in (0 : ℝ)..1,
          b₁.evalAt ((t : ℂ) * ξ) * (coeff j b₂ * (((1 - t : ℝ) : ℂ) * ξ) ^ j) * ξ) := by
    let c_in : ℕ → ℝ := fun k ↦ (‖coeff k b₁‖ * ‖ξ‖ ^ k) * (‖coeff j b₂‖ * ‖ξ‖ ^ j) * ‖ξ‖
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ ↦ c_in k)
      (fun k ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun k ↦ Eventually.of_forall fun t ht ↦ ?_)
      (Eventually.of_forall fun _ _ ↦
        ((summable_norm_coeff_mul_pow_of_mem_openDisc hξ₁).mul_right _).mul_right _)
      intervalIntegrable_const
      (Eventually.of_forall fun t ht ↦ ?_)
    · have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at ht)
      have ht_le : ‖(t : ℂ) * ξ‖ ≤ ‖ξ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht'.2
      have h1t_le : ‖((1 - t : ℝ) : ℂ) * ξ‖ ≤ ‖ξ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht'.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht'.1])
      calc
        ‖(coeff k b₁ * ((t : ℂ) * ξ) ^ k) * (coeff j b₂ * (((1 - t : ℝ) : ℂ) * ξ) ^ j) * ξ‖
          = (‖coeff k b₁‖ * ‖(t : ℂ) * ξ‖ ^ k) *
              (‖coeff j b₂‖ * ‖((1 - t : ℝ) : ℂ) * ξ‖ ^ j) * ‖ξ‖ := by
            simp [norm_pow]
        _ ≤ (‖coeff k b₁‖ * ‖ξ‖ ^ k) * (‖coeff j b₂‖ * ‖ξ‖ ^ j) * ‖ξ‖ := by gcongr
    · have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at ht)
      exact (((hasSum_evalAt_of_mem_openDisc (hb₁_disc t ht')).mul_right _).mul_right ξ)
  have hterm (j k : ℕ) :
      ∫ t in (0 : ℝ)..1,
          (coeff k b₁ * ((t : ℂ) * ξ) ^ k) * (coeff j b₂ * (((1 - t : ℝ) : ℂ) * ξ) ^ j) * ξ =
        (coeff (k + 1) f₁ * coeff (j + 1) f₂ / (Nat.factorial (k + j + 1) : ℂ)) *
          ξ ^ (k + j + 1) := by
    have hrw : (fun t : ℝ ↦
        (coeff k b₁ * ((t : ℂ) * ξ) ^ k) * (coeff j b₂ * (((1 - t : ℝ) : ℂ) * ξ) ^ j) * ξ) =
        fun t : ℝ ↦ (coeff k b₁ * coeff j b₂ * ξ ^ (k + j + 1)) *
          ((t : ℂ) ^ k * (1 - (t : ℂ)) ^ j) := by
      ext t
      have h1t : (((1 - t : ℝ) : ℂ) * ξ) ^ j = (1 - (t : ℂ)) ^ j * ξ ^ j := by
        rw [ofReal_sub, ofReal_one, mul_pow]
      rw [h1t, mul_pow]
      ring
    rw [hrw, intervalIntegral.integral_const_mul, intervalIntegral_pow_mul_one_sub_pow k j]
    simp only [b₁, b₂, coeff_shiftedBorelTransform, algebraMap_inv_factorial_eq]
    have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfj : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hfk, hfj]
  have h_summable_prod :
      Summable fun p : ℕ × ℕ ↦
        (coeff (p.2 + 1) f₁ * coeff (p.1 + 1) f₂ / (Nat.factorial (p.2 + p.1 + 1) : ℂ)) *
          ξ ^ (p.2 + p.1 + 1) := by
    have h_dom : Summable fun p : ℕ × ℕ ↦
        (‖coeff p.2 b₁‖ * ‖ξ‖ ^ p.2) * (‖coeff p.1 b₂‖ * ‖ξ‖ ^ p.1) * ‖ξ‖ :=
      ((summable_norm_coeff_mul_pow_of_mem_openDisc hξ₁).mul_of_nonneg
        (summable_norm_coeff_mul_pow_of_mem_openDisc hξ₂)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)).prod_symm.mul_right ‖ξ‖
    refine h_dom.of_norm_bounded fun p ↦ ?_
    have hnorm_fac : ‖((Nat.factorial p.2 : ℂ) * (Nat.factorial p.1 : ℂ)) /
        (Nat.factorial (p.2 + p.1 + 1) : ℂ)‖ ≤ 1 := by
      have hpos : (0 : ℝ) < (Nat.factorial (p.2 + p.1 + 1) : ℝ) := by positivity
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
        div_le_one hpos]
      have hch : (p.2 + p.1).choose p.2 * (Nat.factorial p.2 * Nat.factorial p.1) =
          Nat.factorial (p.2 + p.1) := by
        rw [← mul_assoc]
        simpa [Nat.add_sub_cancel_left] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p.2 p.1)
      have hpos_ch : 0 < (p.2 + p.1).choose p.2 := Nat.choose_pos (Nat.le_add_right p.2 p.1)
      have hle_sum : Nat.factorial p.2 * Nat.factorial p.1 ≤ Nat.factorial (p.2 + p.1) := by
        nlinarith [hch]
      exact_mod_cast hle_sum.trans (Nat.factorial_le (by omega))
    calc
      ‖(coeff (p.2 + 1) f₁ * coeff (p.1 + 1) f₂ / (Nat.factorial (p.2 + p.1 + 1) : ℂ)) *
          ξ ^ (p.2 + p.1 + 1)‖
        = ‖coeff p.2 b₁‖ * ‖coeff p.1 b₂‖ * ‖ξ‖ ^ (p.2 + p.1 + 1) *
            ‖((Nat.factorial p.2 : ℂ) * (Nat.factorial p.1 : ℂ)) /
              (Nat.factorial (p.2 + p.1 + 1) : ℂ)‖ := by
          simp only [b₁, b₂, coeff_shiftedBorelTransform, algebraMap_inv_factorial_eq, norm_div,
            norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
          have hfk : (Nat.factorial p.2 : ℝ) ≠ 0 := by positivity
          have hfj : (Nat.factorial p.1 : ℝ) ≠ 0 := by positivity
          field_simp [hfk, hfj]
      _ ≤ ‖coeff p.2 b₁‖ * ‖coeff p.1 b₂‖ * ‖ξ‖ ^ (p.2 + p.1 + 1) * 1 := by gcongr
      _ = (‖coeff p.2 b₁‖ * ‖ξ‖ ^ p.2) * (‖coeff p.1 b₂‖ * ‖ξ‖ ^ p.1) * ‖ξ‖ := by
          rw [mul_one, pow_succ, pow_add]; ring
  have h_double :
      ∫ t in (0 : ℝ)..1, b₁.evalAt ((t : ℂ) * ξ) * b₂.evalAt ((1 - (t : ℂ)) * ξ) * ξ =
        ∑' p : ℕ × ℕ,
          (coeff (p.2 + 1) f₁ * coeff (p.1 + 1) f₂ / (Nat.factorial (p.2 + p.1 + 1) : ℂ)) *
            ξ ^ (p.2 + p.1 + 1) := by
    rw [← h_outer.tsum_eq]
    have hterm_outer (j : ℕ) :
        ∫ t in (0 : ℝ)..1,
            b₁.evalAt ((t : ℂ) * ξ) * (coeff j b₂ * (((1 - t : ℝ) : ℂ) * ξ) ^ j) * ξ =
          ∑' k : ℕ, (coeff (k + 1) f₁ * coeff (j + 1) f₂ /
              (Nat.factorial (k + j + 1) : ℂ)) * ξ ^ (k + j + 1) := by
      rw [← (h_inner j).tsum_eq]
      exact tsum_congr fun k ↦ hterm j k
    simp_rw [hterm_outer]
    exact h_summable_prod.tsum_prod.symm
  have h_fiber :
      (∑' p : ℕ × ℕ,
          (coeff (p.2 + 1) f₁ * coeff (p.1 + 1) f₂ / (Nat.factorial (p.2 + p.1 + 1) : ℂ)) *
            ξ ^ (p.2 + p.1 + 1)) =
        ∑' n : ℕ, coeff n (shiftedBorelTransform (f₁ * f₂)) * ξ ^ n := by
    let g : ℕ × ℕ → ℂ := fun p ↦
      (coeff (p.2 + 1) f₁ * coeff (p.1 + 1) f₂ / (Nat.factorial (p.2 + p.1 + 1) : ℂ)) *
        ξ ^ (p.2 + p.1 + 1)
    have h_m (m : ℕ) :
        (∑' p : (fun p : ℕ × ℕ ↦ p.2 + p.1) ⁻¹' {m}, g p) =
          coeff (m + 1) (shiftedBorelTransform (f₁ * f₂)) * ξ ^ (m + 1) := by
      let e : Finset.antidiagonal m ≃ (fun p : ℕ × ℕ ↦ p.2 + p.1) ⁻¹' {m} :=
        { toFun := fun x ↦
            ⟨(x.1.2, x.1.1), by simpa [add_comm] using Finset.mem_antidiagonal.mp x.2⟩
          invFun := fun p ↦ ⟨(p.1.2, p.1.1), Finset.mem_antidiagonal.mpr p.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      rw [← e.tsum_eq, tsum_fintype]
      have hsum_anti :
          (∑ x : Finset.antidiagonal m, g (e x)) =
            (∑ x ∈ Finset.antidiagonal (m + 2), coeff x.1 f₁ * coeff x.2 f₂) /
              (Nat.factorial (m + 1) : ℂ) * ξ ^ (m + 1) := by
        have hanti2 :
            ∑ x ∈ Finset.antidiagonal (m + 2), coeff x.1 f₁ * coeff x.2 f₂ =
              ∑ x ∈ Finset.antidiagonal m, coeff (x.1 + 1) f₁ * coeff (x.2 + 1) f₂ := by
          rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
          simp only [hf₁0, hf₂0, zero_mul, mul_zero, zero_add]
        rw [hanti2, Finset.sum_div, Finset.sum_mul,
          ← Finset.sum_coe_sort (Finset.antidiagonal m) fun x ↦
            coeff (x.1 + 1) f₁ * coeff (x.2 + 1) f₂ / (Nat.factorial (m + 1) : ℂ) * ξ ^ (m + 1)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hxm : x.1.1 + x.1.2 = m := Finset.mem_antidiagonal.mp x.2
        simp [g, e, hxm]
      rw [hsum_anti, coeff_shiftedBorelTransform, algebraMap_inv_factorial_eq,
        PowerSeries.coeff_mul]
      ring
    have h_m_hasSum :
        HasSum (fun m : ℕ ↦ coeff (m + 1) (shiftedBorelTransform (f₁ * f₂)) * ξ ^ (m + 1))
          (∑' p : ℕ × ℕ, g p) := by
      have hs := h_summable_prod.hasSum.tsum_fiberwise (fun p : ℕ × ℕ ↦ p.2 + p.1)
      exact hs.congr_fun fun m ↦ (h_m m).symm
    have h0 : coeff 0 (shiftedBorelTransform (f₁ * f₂)) * ξ ^ 0 = 0 := by
      rw [coeff_shiftedBorelTransform, PowerSeries.coeff_mul]
      simp [Finset.Nat.antidiagonal_succ, hf₁0, hf₂0]
    have hs_all : Summable fun n : ℕ ↦ coeff n (shiftedBorelTransform (f₁ * f₂)) * ξ ^ n :=
      (summable_nat_add_iff 1).mp h_m_hasSum.summable
    rw [hs_all.tsum_eq_zero_add, h0, zero_add, h_m_hasSum.tsum_eq]
  have hb_sum :
      (shiftedBorelTransform (f₁ * f₂)).evalAt ξ =
        ∑' n : ℕ, coeff n (shiftedBorelTransform (f₁ * f₂)) * ξ ^ n := by
    rw [evalAt_def]
    exact tsum_congr fun n ↦ by simp [smul_eq_mul, mul_comm]
  rw [h_double, h_fiber, ← hb_sum]

end BorelTransform

end Papers.arxiv_2012_14175
