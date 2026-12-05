module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel L. Schiff, "The Arithmetic Fourier
   Transform", arXiv:2012.06963, https://arxiv.org/abs/2012.06963v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.Complex.DiskSpace.RadialLipschitz
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2012_06963.AnalyticHardyAFT
public import Papers.arxiv_2012_06963.HardyErrorBounds
public import Papers.arxiv_2012_06963.Sampling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Hardy–Littlewood Radial Lipschitz Proof of Hardy $H^1$ AFT and Shifted-Spectrum Remark

Formalizes Section 6 (second half, `main.tex` lines 589–627,
`arXiv:2012.06963`) in Lean under standard axioms:

1. **Hardy–Littlewood radial Lipschitz transfer & eq. (14)**: uniform radial derivative Lipschitz
   bounds on `Complex.DiskHardySpace 1` and uniform `O(k^{-2} n^{-2})` sampling bounds on
   `r ∈ Set.Ioc 0 1` (`radialBoundarySlice_samplingAvgC_le`, `radial_open_disk_samplingAvgC_le`).
2. **Second proof of Theorem 6 (`r → 1⁻`)**: `theorem6_hardy_one_aft_via_radial` and
   `theorem6_hardy_one_aft_angular_via_radial` via `corollary1_analytic_open_disk_aft_tsum`.
3. **Section 6 shifted-spectrum remark**: explicit counterexample for unsubtracted
   `g(z) = z^k f(z)` (`remark_section6_unshifted_counterexample`) and sharp repair for
   `z^k f(z) - c_{-k}` (`shifted_spectrum_hardy_one_lift`, `theorem6_shifted_spectrum_aft`).
4. **Joint intended-domain witness**: `witness_monomial_two_radial_aft` on `monomial 1 2`.

## Source correspondence (`main.tex`, `arXiv:2012.06963`)

- Lines 589–600: `hardy_one_radialDerivExt_lipschitz`, `hardy_one_radialDerivExt_lipschitz_angular`,
  `exists_uniform_lipschitz_deriv_radial_slice`, `radialBoundarySlice_samplingAvgC_le`,
  `radial_open_disk_samplingAvgC_le`.
- Lines 602–622: `theorem6_hardy_one_aft_via_radial`, `theorem6_hardy_one_aft_angular_via_radial`.
- Line 626 (Remark): `remark_section6_unshifted_counterexample`, `shifted_spectrum_hardy_one_lift`,
  `theorem6_shifted_spectrum_aft`.

## Formalization Notes

- Section 6 Remark (line 626 of `main.tex`, `arXiv:2012.06963`): claims applying Theorem 6 to
  `g(z) = z^k f(z)` gives similar formulae for `c_n`, `n ≥ -k`, when `c_n = 0` for `n < -k`
  (`k > 0`). When `c_{-k} ≠ 0`, `g` has nonzero mean `c_0(g) = c_{-k}`, its unsubtracted AFT
  series diverges for `n > -k`, and `n = -k` (`n + k = 0`) is outside the `1`-based AFT index
  range; subtracting `c_{-k}` repairs the formula for `n > -k`.
-/

public section

namespace Papers.arxiv_2012_06963

open Complex Filter Finset MeasureTheory Metric Real Set Topology PolydiscHardyCore
open scoped ArithmeticFunction.Moebius ENNReal NNReal

/-- Local `Fact (1 ≤ (1 : ℝ))` instance for `Complex.DiskHardySpace 1` inside this module. -/
local instance instFactOneLeOneRealRadial : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩

/-! ### Section 6 (Second Half): Radial Lipschitz Transfer and Eq. (14) -/

/-- Unified circle slice parametrized by `t ∈ ℝ` for radius `r ∈ (0, 1]` and boundary trace `F`:
equals `f (r * exp (2π i t))` when `r < 1` and `F t` otherwise. -/
noncomputable def radialBoundarySlice (f : ℂ → ℂ) (F : ℝ → ℂ) (r t : ℝ) : ℂ :=
  if r < 1 then f ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) else F t

/-- Definitional unfolding of `radialBoundarySlice`. -/
theorem radialBoundarySlice_def (f : ℂ → ℂ) (F : ℝ → ℂ) (r t : ℝ) :
    radialBoundarySlice f F r t =
      if r < 1 then f ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) else F t := by
  rfl

/-- Evaluation of `radialBoundarySlice` strictly inside the unit disk (`r < 1`). -/
@[simp, grind =]
theorem radialBoundarySlice_of_lt_one (f : ℂ → ℂ) (F : ℝ → ℂ) {r : ℝ} (hr : r < 1) (t : ℝ) :
    radialBoundarySlice f F r t =
      f ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) := by
  simp [radialBoundarySlice_def, hr]

/-- Evaluation of `radialBoundarySlice` on the boundary circle (`r = 1`). -/
@[simp, grind =]
theorem radialBoundarySlice_one (f : ℂ → ℂ) (F : ℝ → ℂ) (t : ℝ) :
    radialBoundarySlice f F 1 t = F t := by simp [radialBoundarySlice_def]

/-- Periodicity of `radialBoundarySlice f F r` for any `1`-periodic boundary trace `F`. -/
theorem periodic_radialBoundarySlice (f : ℂ → ℂ) {F : ℝ → ℂ} (hper : Function.Periodic F 1)
    (r : ℝ) : Function.Periodic (radialBoundarySlice f F r) 1 := fun t ↦ by
  by_cases hr : r < 1
  · simp only [radialBoundarySlice_of_lt_one f F hr]; congr 2
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((t + 1 : ℝ) : ℂ) = 2 * Real.pi * Complex.I * t +
        2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I,
      mul_one]
  · simp only [radialBoundarySlice_def, hr, ↓reduceIte]; exact hper t

private lemma lipschitzWith_of_norm_deriv_sub_le' {F : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|) :
    LipschitzWith (Real.toNNReal C) (deriv F) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro t₁ t₂
  rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal C hC]; exact hLip t₁ t₂

private lemma norm_exp_two_pi_I_mul (a : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) =
      ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_ofReal_mul_exp_two_pi_I {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖(r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, norm_exp_two_pi_I_mul, mul_one]

private lemma hasDerivAt_exp_two_pi_mul_I_mul (k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)))
      ((2 * Real.pi * Complex.I * (k : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) t :=
  ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
    (2 * Real.pi * Complex.I * (k : ℂ))).cexp.congr_deriv (by simp; ring)

private lemma norm_exp_two_pi_mul_I_sub_le (k : ℝ) (hk : 0 ≤ k) (t₁ t₂ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t₁ : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t₂ : ℂ))‖ ≤
      (2 * Real.pi * k) * |t₁ - t₂| := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (hasDerivAt_exp_two_pi_mul_I_mul k s).differentiableAt) (fun s _ ↦ by
      rw [(hasDerivAt_exp_two_pi_mul_I_mul k s).deriv, norm_mul,
        show ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))‖ = 1 from by
          simpa [mul_assoc] using norm_exp_two_pi_I_mul (k * s),
        mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hk]) (mem_univ t₂) (mem_univ t₁)

private lemma continuousOn_tsum_pow {a : ℕ → ℂ} (ha : Summable (fun m ↦ ‖a m‖)) :
    ContinuousOn (fun z : ℂ ↦ ∑' m : ℕ, a m * z ^ m) (Metric.closedBall (0 : ℂ) 1) :=
  continuousOn_tsum (fun m ↦ (continuous_const.mul (continuous_id.pow m)).continuousOn) ha
    fun m z hz ↦ (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz)))

/-- Hardy–Littlewood radial Lipschitz estimate on `Complex.DiskHardySpace.radialDerivExt` for all
`r ∈ Set.Ioc (0 : ℝ) 1` and `φ₁ φ₂ : AddCircle (1 : ℝ)`. -/
theorem hardy_one_radialDerivExt_lipschitz {f : Complex.DiskHardySpace 1} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift) :
    ∃ C_HL : ℝ, 0 < C_HL ∧ ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ φ₁ φ₂ : AddCircle (1 : ℝ),
      ‖Complex.DiskHardySpace.radialDerivExt f hper r φ₁ -
          Complex.DiskHardySpace.radialDerivExt f hper r φ₂‖ ≤
        C_HL * ‖(r : ℂ) * circleChar φ₁ - (r : ℂ) * circleChar φ₂‖ :=
  have hlip := lipschitzWith_of_norm_deriv_sub_le' hC hLip
  Complex.DiskHardySpace.exists_lipschitz_radialDerivExt_Ioc hper hdiff hlip.continuous hlip f hb

/-- Angular `2π`-parametrized Hardy–Littlewood radial Lipschitz bound on `Set.Ioc (0 : ℝ) 1`. -/
theorem hardy_one_radialDerivExt_lipschitz_angular {f : Complex.DiskHardySpace 1} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift) :
    ∃ C_HL : ℝ, 0 < C_HL ∧ ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ θ₁ θ₂ : ℝ,
      ‖Complex.DiskHardySpace.radialDerivExt f hper r
            ((θ₁ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) -
          Complex.DiskHardySpace.radialDerivExt f hper r
            ((θ₂ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))‖ ≤
        C_HL * ‖(r : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)) -
          (r : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ))‖ := by
  obtain ⟨C_HL, hpos, hbd⟩ := hardy_one_radialDerivExt_lipschitz hper hdiff hC hLip hb
  have hchar (θ : ℝ) : circleChar ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [circleChar_coe_real]; congr 1; push_cast; field_simp [Real.pi_ne_zero]
  refine ⟨C_HL, hpos, fun r hr θ₁ θ₂ ↦ ?_⟩
  simpa only [hchar] using hbd r hr
    ((θ₁ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
    ((θ₂ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))

private lemma hasDerivAt_radial_slice_fun {f : Complex.DiskHardySpace 1} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))))
      ((2 * Real.pi * Complex.I) *
        ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) *
        deriv f ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) t := by
  let w : ℝ → ℂ := fun s ↦ (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
  have hw_der : HasDerivAt w ((2 * Real.pi * Complex.I) * w t) t :=
    ((hasDerivAt_exp_two_pi_mul_I_mul 1 t).const_mul (r : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only [w]; simp) |>.congr_deriv
      (by dsimp only [w]; simp; ring)
  have hf_at := f.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr ((norm_ofReal_mul_exp_two_pi_I hr0 t).trans_lt hr1)))
  refine ((hf_at.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hw_der).congr_deriv ?_
  change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f (w t)))
      ((2 * Real.pi * Complex.I) * w t) = 2 * Real.pi * Complex.I * w t * deriv f (w t)
  simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]

/-- Uniform radial Lipschitz bound for `t ↦ d/dt [f (r e^{2π i t})]` across `r ∈ Set.Ico 0 1`.
-/
theorem exists_uniform_lipschitz_deriv_radial_slice {f : Complex.DiskHardySpace 1} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ r ∈ Set.Ico (0 : ℝ) 1,
      Differentiable ℝ (fun t : ℝ ↦
          f ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) ∧
        ∀ t₁ t₂ : ℝ,
          ‖deriv (fun t : ℝ ↦ f ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) t₁ -
              deriv (fun t : ℝ ↦ f ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))))
                t₂‖ ≤
            C' * |t₁ - t₂| := by
  have hlip := lipschitzWith_of_norm_deriv_sub_le' hC hLip
  obtain ⟨C_HL, hHL_pos, hHL⟩ :=
    Complex.DiskHardySpace.exists_lipschitz_deriv_radial hper hdiff hlip.continuous hlip f hb
  obtain ⟨M₀, _, hM₀⟩ := Complex.DiskHardySpace.norm_deriv_apply_le hper hdiff hlip.continuous f hb
  refine ⟨(2 * Real.pi) ^ 2 * (C_HL + M₀), by positivity, fun r hr ↦
    ⟨fun t ↦ (hasDerivAt_radial_slice_fun hr.1 hr.2 t).differentiableAt, fun t₁ t₂ ↦ ?_⟩⟩
  rw [(hasDerivAt_radial_slice_fun hr.1 hr.2 t₁).deriv,
    (hasDerivAt_radial_slice_fun hr.1 hr.2 t₂).deriv]
  let w : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  have hw_diff : ‖w t₁ - w t₂‖ ≤ (2 * Real.pi) * |t₁ - t₂| := by
    dsimp only [w]; rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact (mul_le_mul_of_nonneg_right hr.2.le (norm_nonneg _)).trans
      (by simpa using norm_exp_two_pi_mul_I_sub_le 1 zero_le_one t₁ t₂)
  have hderiv_diff : ‖deriv f (w t₁) - deriv f (w t₂)‖ ≤ C_HL * ‖w t₁ - w t₂‖ := by
    simpa only [w, circleChar_coe_real] using
      hHL r hr.1 hr.2 (t₁ : AddCircle (1 : ℝ)) (t₂ : AddCircle (1 : ℝ))
  have h2pi : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [show (2 * Real.pi * Complex.I * w t₁ * deriv f (w t₁)) -
      (2 * Real.pi * Complex.I * w t₂ * deriv f (w t₂)) = (2 * Real.pi * Complex.I) *
        (w t₁ * (deriv f (w t₁) - deriv f (w t₂)) + (w t₁ - w t₂) * deriv f (w t₂)) by ring,
    norm_mul, h2pi]
  have hw1 : ‖w t₁‖ ≤ 1 := (norm_ofReal_mul_exp_two_pi_I hr.1 t₁).trans_le hr.2.le
  have hw2 : w t₂ ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr ((norm_ofReal_mul_exp_two_pi_I hr.1 t₂).trans_lt hr.2)
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_mul _ _).trans_le (mul_le_mul hw1 (hderiv_diff.trans
      (mul_le_mul_of_nonneg_left hw_diff hHL_pos.le)) (norm_nonneg _) zero_le_one))
    ((norm_mul _ _).trans_le (mul_le_mul hw_diff (hM₀ (w t₂) hw2) (norm_nonneg _)
      (by positivity))))) Real.two_pi_pos.le).trans_eq (by ring)

private lemma integral_radial_slice_eq_zero {f : Complex.DiskHardySpace 1}
    (hzero : Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..1, f ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) = 0 := by
  have hf0 : f 0 = 0 := by
    simpa [hzero] using (Complex.DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv 1 0 f).symm
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [hf0]
  · have hdiff_dil : DifferentiableOn ℂ (fun z : ℂ ↦ f ((r : ℂ) * z)) (Metric.ball (0 : ℂ) r⁻¹) :=
      f.differentiableOn.comp (differentiable_const _ |>.mul differentiable_id).differentiableOn
        fun z hz ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
          exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr_pos).trans_eq
            (mul_inv_cancel₀ hr_pos.ne')
    have hcmv := cauchy_mean_value_unit_circle ((one_lt_inv₀ hr_pos).mpr hr1) hdiff_dil
    simp only [mul_zero, hf0] at hcmv
    have hint_2pi :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = 0 :=
      mul_left_cancel₀ (by simp [Real.pi_ne_zero] : (2 * Real.pi : ℂ)⁻¹ ≠ 0)
        (by rw [hcmv, mul_zero])
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
      (a := (0 : ℝ)) (b := (1 : ℝ)) Real.two_pi_pos.ne'
    simp only [mul_zero, mul_one, hint_2pi, smul_zero] at hcomp
    rw [intervalIntegral.integral_congr (fun t _ ↦
      show f ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) =
        f ((r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))) from by
          congr 3; push_cast; ring), hcomp]

/-- Uniform $O(k^{-2} n^{-2})$ sampling error estimate across all `r ∈ Set.Ioc 0 1` for a Hardy
$H^1$ function with zero mean and Lipschitz-derivative boundary trace. -/
theorem radialBoundarySlice_samplingAvgC_le {f : Complex.DiskHardySpace 1} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift)
    (hzero : Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0) :
    ∃ C_unif : ℝ, 0 < C_unif ∧ ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ k n : ℕ+,
      ‖samplingAvgC (radialBoundarySlice f F r) ((k : ℕ) * (n : ℕ)) 0‖ ≤
        C_unif / ((k : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
  obtain ⟨C', hC'_pos, hslice⟩ := exists_uniform_lipschitz_deriv_radial_slice hper hdiff hC hLip hb
  refine ⟨max (C' / 12) (C / 12), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun r hr k n ↦ ?_⟩
  have hkn : 1 ≤ (k : ℕ) * (n : ℕ) := Nat.mul_pos k.2 n.2
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · have hprop := proposition1_samplingAvgC_error_sharp hper hdiff hC hLip hkn 0
    rw [(taylorCoeffCLM_zero_eq_zero_iff_integral_eq_zero hper hb).mp hzero,
      zero_sub, norm_neg] at hprop
    rw [show samplingAvgC (radialBoundarySlice f F 1) ((k : ℕ) * (n : ℕ)) 0 =
        samplingAvgC F ((k : ℕ) * (n : ℕ)) 0 by simp [samplingAvgC_def]]
    exact (hprop.trans_eq (by push_cast; ring)).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  · obtain ⟨hdiff_r, hLip_r⟩ := hslice r ⟨hr.1.le, hr1⟩
    let Fr : ℝ → ℂ := fun t ↦ f ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))
    have hprop := proposition1_samplingAvgC_error_sharp (fun t ↦ by
      simpa [Fr, radialBoundarySlice_of_lt_one f F hr1] using
        periodic_radialBoundarySlice f hper r t)
      hdiff_r hC'_pos.le hLip_r hkn 0
    rw [integral_radial_slice_eq_zero hzero hr.1.le hr1, zero_sub, norm_neg] at hprop
    rw [show samplingAvgC (radialBoundarySlice f F r) ((k : ℕ) * (n : ℕ)) 0 =
        samplingAvgC Fr ((k : ℕ) * (n : ℕ)) 0 by
      simp only [samplingAvgC_def, radialBoundarySlice_of_lt_one f F hr1]; rfl]
    exact (hprop.trans_eq (by push_cast; ring)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Explicit open-disk circle sampling bound for `0 < r < 1`. -/
theorem radial_open_disk_samplingAvgC_le {f : Complex.DiskHardySpace 1} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift)
    (hzero : Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0) :
    ∃ C_unif : ℝ, 0 < C_unif ∧ ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k n : ℕ+,
      ‖(((k : ℕ) * (n : ℕ) : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          f ((r : ℂ) * Complex.exp (Complex.I *
            (2 * Real.pi * (m : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ)))))‖ ≤
        C_unif / ((k : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
  obtain ⟨C_unif, hpos, hbd⟩ := radialBoundarySlice_samplingAvgC_le hper hdiff hC hLip hb hzero
  refine ⟨C_unif, hpos, fun r hr k n ↦ le_trans (le_of_eq (congrArg norm ?_))
    (hbd r ⟨hr.1, hr.2.le⟩ k n)⟩
  rw [samplingAvgC_def]; simp only [zero_add, radialBoundarySlice_of_lt_one f F hr.2]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by congr 3; push_cast; ring

/-! ### Section 6 (Second Half): Second Proof of Theorem 6 via Corollary 1 and `r → 1⁻` -/

private lemma tendsto_finset_sum' {ι α β : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {l : Filter β} (s : Finset ι) {f : ι → β → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tsum_pnat_tail_le_of_inv_sq {a : ℕ+ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ k : ℕ+, ‖a k‖ ≤ M * ((k : ℝ) ^ 2)⁻¹) {N : ℕ} (hN : 1 ≤ N) :
    Summable a ∧
      ‖(∑' k : ℕ+, a k) - ∑ k ∈ Finset.Icc 1 N, (if hk : 1 ≤ k then a ⟨k, hk⟩ else 0)‖ ≤
        M / (N : ℝ) := by
  have hp2 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using Real.summable_one_div_nat_pow.mpr one_lt_two
  have ha_sum : Summable a := Summable.of_norm
    (((hp2.comp_injective PNat.coe_injective).mul_left M).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) ha)
  let aNat : ℕ → ℂ := fun k ↦ if hk : 1 ≤ k then a ⟨k, hk⟩ else 0
  let e : ℕ ≃ ℕ+ := ⟨fun j ↦ ⟨j + 1, Nat.succ_pos j⟩, fun k ↦ (k : ℕ) - 1,
    fun _ ↦ by simp, fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2)⟩
  have haNat_succ (j : ℕ) : aNat (j + 1) = a (e j) := dite_eq_left (Nat.succ_pos j)
  have hsplit := (((Equiv.summable_iff e).mpr ha_sum).congr fun j ↦
    (haNat_succ j).symm).sum_add_tsum_nat_add N
  rw [← show (∑' k : ℕ+, a k) = ∑' j : ℕ, aNat (j + 1) by
    rw [← Equiv.tsum_eq e a]; exact tsum_congr fun j ↦ (haNat_succ j).symm,
    sum_range_succ_eq_sum_Icc aNat N] at hsplit
  have hmaj : Summable (fun j : ℕ ↦ M * ((((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹)) :=
    (((summable_nat_add_iff (N + 1)).mpr hp2).congr fun j ↦ by rw [Nat.add_assoc]).mul_left M
  have hterm_le (j : ℕ) : ‖aNat (j + N + 1)‖ ≤ M * ((((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have hk : 1 ≤ j + N + 1 := by omega
    rw [show aNat (j + N + 1) = a ⟨j + N + 1, hk⟩ from dite_eq_left hk]; exact ha _
  have htail_norm : Summable (fun j : ℕ ↦ ‖aNat (j + N + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
  refine ⟨ha_sum, ?_⟩
  rw [show (∑' k : ℕ+, a k) - ∑ k ∈ Finset.Icc 1 N, aNat k = ∑' j : ℕ, aNat (j + N + 1) by
    rw [← hsplit, add_sub_cancel_left]]
  refine (norm_tsum_le_tsum_norm htail_norm).trans
    ((htail_norm.tsum_le_tsum hterm_le hmaj).trans ?_)
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (tsum_inv_sq_tail_le hN) hM).trans_eq (mul_one_div M (N : ℝ))

private lemma tendsto_radial_slice_pointwise {f : Complex.DiskHardySpace 1} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift) (t : ℝ) :
    Tendsto (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))))
      (𝓝[<] (1 : ℝ)) (𝓝 (F t)) := by
  have hlipF := lipschitzWith_of_norm_deriv_sub_le' hC hLip
  have hcoeff_sum : Summable (fun m : ℕ ↦ ‖Complex.DiskHardySpace.taylorCoeffCLM 1 m f‖) := by
    obtain ⟨C_d, _, hC_d⟩ := Complex.DiskHardySpace.exists_norm_taylorCoeffCLM_le_div_sq
      hper hdiff hlipF.continuous hlipF f hb
    rw [← summable_nat_add_iff 1]
    exact (((summable_nat_add_iff 1).mpr (by
        simpa only [one_div] using Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left
      C_d).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
      simpa only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hC_d (m + 1) (by omega)
  let G_disk : ℂ → ℂ := fun z ↦ ∑' m : ℕ, Complex.DiskHardySpace.taylorCoeffCLM 1 m f * z ^ m
  let z_bd : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  have hG_bd : G_disk z_bd = F t := by
    rw [← (Complex.DiskHardySpace.hasSum_taylorCoeffCLM_mul_exp_of_boundary_deriv
      hper hdiff hlipF.continuous hlipF f hb t).tsum_eq]
    exact tsum_congr fun m ↦ by dsimp only [z_bd]; rw [← Complex.exp_nat_mul]; congr 2; ring
  have hG_lim : Tendsto (fun r : ℝ ↦ G_disk ((r : ℂ) * z_bd)) (𝓝[<] (1 : ℝ)) (𝓝 (F t)) :=
    hG_bd ▸ ((continuousOn_tsum_pow hcoeff_sum) z_bd
      (by rw [mem_closedBall_zero_iff, norm_exp_two_pi_I_mul])).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [Complex.ofReal_one, one_mul] using ((Complex.continuous_ofReal.tendsto
          (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))).mul_const z_bd)
        (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
            rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
              norm_exp_two_pi_I_mul, mul_one]; exact hr.2.le))
  refine hG_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (Complex.DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow f (by
    rw [mem_ball_zero_iff]; exact (norm_ofReal_mul_exp_two_pi_I hr.1.le t).trans_lt hr.2)).tsum_eq

/-- Radial second proof of the Hardy $H^1$ Arithmetic Fourier Transform formula via open-disk
dilations and the boundary limit `r → 1⁻`. -/
theorem theorem6_hardy_one_aft_via_radial {f : Complex.DiskHardySpace 1} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift)
    (hzero : Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0) (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦
      ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) *
        ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          F ((m : ℝ) / (((k : ℕ) : ℝ) * ((n : ℕ) : ℝ))))
      (Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f) := by
  let b : ℝ → ℕ+ → ℂ := fun r k ↦ (ArithmeticFunction.moebius (k : ℕ) : ℂ) *
    samplingAvgC (radialBoundarySlice f F r) ((k : ℕ) * (n : ℕ)) 0
  have hb_one (k : ℕ+) : b 1 k = ((ArithmeticFunction.moebius (k : ℕ) : ℂ) /
      (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) * ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
        F ((m : ℝ) / (((k : ℕ) : ℝ) * ((n : ℕ) : ℝ))) := by
    dsimp only [b]; rw [samplingAvgC_def]; simp only [zero_add, radialBoundarySlice_one]
    push_cast; ring
  obtain ⟨C_unif, _, hbd⟩ := radialBoundarySlice_samplingAvgC_le hper hdiff hC hLip hb hzero
  have hb_bd {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ+) :
      ‖b r k‖ ≤ (C_unif / (n : ℝ) ^ 2) * (((k : ℝ) ^ 2)⁻¹) := by
    have hmu : |(ArithmeticFunction.moebius (k : ℕ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (k : ℕ))
    dsimp only [b]; rw [norm_mul, Complex.norm_intCast]
    exact (mul_le_mul hmu (hbd r hr k n) (norm_nonneg _) zero_le_one).trans_eq (by ring)
  obtain ⟨ha_sum, _⟩ := tsum_pnat_tail_le_of_inv_sq (by positivity)
    (hb_bd ⟨zero_lt_one, le_rfl⟩) le_rfl
  set S : ℂ := ∑' k : ℕ+, b 1 k; set c_n : ℂ := Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f
  have hc_eq : c_n = S := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_; rw [dist_eq_norm]
    let M_tail : ℝ := (2 ^ (n : ℕ) + 1) * (C_unif / (n : ℝ) ^ 2)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * M_tail / ε)
    set N : ℕ := max N₀ 1; have hN_pos : 1 ≤ N := le_max_right N₀ 1
    have htail_lt : M_tail / (N : ℝ) < ε / 2 := (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by
      linarith [(div_lt_iff₀ hε).mp (hN₀.trans_le (Nat.cast_le.mpr (le_max_left N₀ 1)))])
    let sumFin : ℝ → ℂ := fun r ↦ ∑ k ∈ Finset.Icc 1 N, if hk : 1 ≤ k then b r ⟨k, hk⟩ else 0
    let Φ : ℝ → ℂ := fun r ↦ ((r : ℂ)⁻¹ ^ (n : ℕ)) * sumFin r
    have hsum_tend : Tendsto sumFin (𝓝[<] (1 : ℝ)) (𝓝 (sumFin 1)) := by
      refine tendsto_finset_sum' _ fun k _ ↦ ?_
      by_cases hk : 1 ≤ k
      · simp only [hk, ↓reduceDIte, b, samplingAvgC_def, zero_add, radialBoundarySlice_one]
        refine Tendsto.const_mul _ (Tendsto.const_mul _ (tendsto_finset_sum' _ fun m _ ↦ ?_))
        have hpt := tendsto_radial_slice_pointwise hper hdiff hC hLip hb
          ((m : ℝ) / ((k : ℝ) * ((n : ℕ) : ℝ)))
        rw [show (k : ℝ) * ((n : ℕ) : ℝ) = ((k * (n : ℕ) : ℕ) : ℝ) by push_cast; rfl] at hpt
        refine hpt.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        rw [radialBoundarySlice_of_lt_one f F hr.2]; rfl
      · simp [hk]
    have hΦ_tend : Tendsto Φ (𝓝[<] (1 : ℝ)) (𝓝 (sumFin 1)) := by
      have hpow : Tendsto (fun r : ℝ ↦ ((r : ℂ)⁻¹ ^ (n : ℕ))) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
        simpa only [Complex.ofReal_one, inv_one, one_pow] using
          (((Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
            (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))).inv₀ one_ne_zero).pow (n : ℕ)
      simpa only [Φ, one_mul] using hpow.mul hsum_tend
    obtain ⟨r, hr_fin_lt, hr_int⟩ := ((Metric.tendsto_nhds.mp hΦ_tend (ε / 2) (half_pos hε)).and
      (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))).exists
    have hr0 : 0 < r := by linarith [hr_int.1]
    have hr1 : r < 1 := hr_int.2
    obtain ⟨_, ha_tail_le⟩ := tsum_pnat_tail_le_of_inv_sq (by positivity)
      (hb_bd ⟨zero_lt_one, le_rfl⟩) hN_pos
    obtain ⟨_, hb_tail_le⟩ := tsum_pnat_tail_le_of_inv_sq (by positivity)
      (hb_bd ⟨hr0, hr1.le⟩) hN_pos
    have hcor1 := corollary1_analytic_open_disk_aft_tsum f.differentiableOn (by
      simpa [hzero] using (Complex.DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv 1 0 f).symm)
      hr0 hr1 n
    rw [show analyticTaylorCoeff f (n : ℕ) = c_n by
      dsimp only [c_n]
      rw [analyticTaylorCoeff_apply, Complex.DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv]]
      at hcor1
    have hcor1' : c_n = ((r : ℂ)⁻¹ ^ (n : ℕ)) * ∑' k : ℕ+, b r k := by
      rw [hcor1]; congr 1; refine tsum_congr fun k ↦ ?_
      dsimp only [b]; rw [samplingAvgC_def]
      simp only [zero_add, radialBoundarySlice_of_lt_one f F hr1]
      push_cast; rw [div_eq_mul_inv, mul_assoc]
      congr 2; exact Finset.sum_congr rfl fun m _ ↦ by congr 3; ring
    have hpow_le : ‖(r : ℂ)⁻¹ ^ (n : ℕ)‖ ≤ (2 : ℝ) ^ (n : ℕ) := by
      rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hr0.le)
        ((inv_le_iff_one_le_mul₀ hr0).mpr (by linarith [hr_int.1])) (n : ℕ)
    have htail_bd : ‖((r : ℂ)⁻¹ ^ (n : ℕ)) * ((∑' k : ℕ+, b r k) - sumFin r) - (S - sumFin 1)‖ ≤
        M_tail / (N : ℝ) := ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul hpow_le hb_tail_le (norm_nonneg _) (by positivity))) ha_tail_le)).trans_eq
      (by dsimp only [M_tail]; ring)
    rw [dist_eq_norm] at hr_fin_lt
    calc ‖c_n - S‖ ≤ ‖Φ r - sumFin 1‖ +
          ‖((r : ℂ)⁻¹ ^ (n : ℕ)) * ((∑' k : ℕ+, b r k) - sumFin r) - (S - sumFin 1)‖ := by
          rw [show c_n - S = (Φ r - sumFin 1) + (((r : ℂ)⁻¹ ^ (n : ℕ)) *
            ((∑' k : ℕ+, b r k) - sumFin r) - (S - sumFin 1)) by dsimp only [Φ]; rw [hcor1']; ring]
          exact norm_add_le _ _
      _ ≤ ε / 2 + M_tail / (N : ℝ) := add_le_add hr_fin_lt.le htail_bd
      _ ≤ ε / 2 + ε / 2 := add_le_add le_rfl htail_lt.le
      _ = ε := add_halves ε
  rw [hc_eq]; exact ha_sum.hasSum.congr_fun fun k ↦ (hb_one k).symm

/-- Angular `2π`-periodic Hardy $H^1$ AFT formula proved via `theorem6_hardy_one_aft_via_radial`.
-/
theorem theorem6_hardy_one_aft_angular_via_radial {f : Complex.DiskHardySpace 1} {G : ℝ → ℂ}
    (hperG : Function.Periodic G (2 * Real.pi)) (hdiffG : Differentiable ℝ G)
    {C : ℝ} (hC : 0 ≤ C) (hLipG : ∀ θ₁ θ₂ : ℝ, ‖deriv G θ₁ - deriv G θ₂‖ ≤ C * |θ₁ - θ₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      (show Function.Periodic (fun t : ℝ ↦ G (2 * Real.pi * t)) 1 from fun t ↦ by
        dsimp only; rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring]
        exact hperG _).lift)
    (hzero : Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0) (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦
      ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) *
        ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          G (2 * Real.pi * (m : ℝ) / (((k : ℕ) : ℝ) * ((n : ℕ) : ℝ))))
      (Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f) := by
  let F : ℝ → ℂ := fun t ↦ G (2 * Real.pi * t)
  have hperF : Function.Periodic F 1 := fun t ↦ by
    dsimp only [F]; rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring]
    exact hperG _
  have hderF (t : ℝ) : HasDerivAt F ((2 * Real.pi : ℂ) * deriv G (2 * Real.pi * t)) t :=
    ((hdiffG (2 * Real.pi * t)).hasDerivAt.scomp t
      (by simpa using (hasDerivAt_id t).const_mul (2 * Real.pi))).congr_deriv
      (by rw [Complex.real_smul]; push_cast; ring)
  have hLipF (t₁ t₂ : ℝ) : ‖deriv F t₁ - deriv F t₂‖ ≤ ((2 * Real.pi) ^ 2 * C) * |t₁ - t₂| := by
    rw [(hderF t₁).deriv, (hderF t₂).deriv, ← mul_sub, norm_mul,
      show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
    exact (mul_le_mul_of_nonneg_left (hLipG _ _) Real.two_pi_pos.le).trans_eq (by
      rw [show 2 * Real.pi * t₁ - 2 * Real.pi * t₂ = (2 * Real.pi) * (t₁ - t₂) by ring,
        abs_mul, abs_of_pos Real.two_pi_pos]; ring)
  refine (theorem6_hardy_one_aft_via_radial hperF (fun t ↦ (hderF t).differentiableAt)
    (by positivity) hLipF hb hzero n).congr_fun fun k ↦ ?_
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [F]; rw [mul_div_assoc]

/-! ### Section 6 (Second Half): Shifted-Spectrum Remark Counterexample and Repaired Theorem -/

private lemma fourierCoeff_periodic_lift_eq_intervalIntegral' {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (k : ℤ) :
    fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) k =
      ∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * F t := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [fourierCoeff_eq_intervalIntegral _ k 0]; simp only [zero_add, one_div, inv_one, one_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Function.Periodic.lift_coe, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one]
  congr 2; push_cast; ring

private lemma fourierCoeff_lift_eq_on {φ : ℝ → ℂ} (hφ : Function.Periodic φ 1) (m : ℤ) :
    fourierCoeff (hφ.lift : AddCircle (1 : ℝ) → ℂ) m = fourierCoeffOn zero_lt_one φ m := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [fourierCoeff_eq_intervalIntegral _ m 0, fourierCoeffOn_eq_integral (f := φ) m zero_lt_one]
  simp only [zero_add, sub_zero, one_div, inv_one, one_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Function.Periodic.lift_coe]; simp only [smul_eq_mul, fourier_coe_apply, sub_zero]

private lemma integral_exp_two_pi_mul_I_int (m : ℤ) :
    (∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) =
      if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp
  · let α : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hα : α ≠ 0 := by dsimp only [α]; simp [Real.pi_ne_zero, Complex.I_ne_zero, hm]
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ α⁻¹ * Complex.exp (α * s))
        (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) t := fun t _ ↦
      (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α).cexp.const_mul α⁻¹).congr_deriv (by
        dsimp only [α]; simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; field_simp [hα])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Continuous.intervalIntegrable (by fun_prop) 0 1), Complex.ofReal_one, Complex.ofReal_zero,
      show Complex.exp (α * 1) = 1 from by
        dsimp only [α]; rw [mul_one, mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I m,
      mul_zero, Complex.exp_zero, mul_one, sub_self]

/-- Explicit counterexample to the unsubtracted shifted-spectrum claim:
for `F(t) = exp (-2π i t)` and `k = 1`, `F` has `1`-periodic Lipschitz derivative and vanishing
Fourier coefficients `c_m = 0` for `m < -1` (and `c_0 = 0`), yet `g(t) = exp (2π i t) F(t) = 1`
has nonzero mean `1` and its unsubtracted AFT series at `n = 0` (`n + k = 1`) has `j`-th term
`μ(j)`, which is not summable and whose partial sums diverge. -/
theorem remark_section6_unshifted_counterexample :
    let F : ℝ → ℂ := fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))
    let k : ℕ := 1
    let gUnsub : ℝ → ℂ := fun t ↦
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * F t
    ∃ (hper : Function.Periodic F 1) (C : ℝ),
      0 ≤ C ∧ Differentiable ℝ F ∧
      (∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|) ∧
      (∀ m : ℤ, m < -(k : ℤ) →
        fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) m = 0) ∧
      fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) 0 = 0 ∧
      fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) (-(k : ℤ)) = 1 ∧
      (∫ t in (0 : ℝ)..1, gUnsub t = 1) ∧
      (∀ j : ℕ+,
        ((ArithmeticFunction.moebius (j : ℕ) : ℂ) / (((j : ℕ) : ℂ) * ((1 : ℕ) : ℂ))) *
          ∑ m ∈ Finset.Icc 1 ((j : ℕ) * 1),
            gUnsub ((m : ℝ) / (((j : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) =
          (ArithmeticFunction.moebius (j : ℕ) : ℂ)) ∧
      ¬ Summable (fun j : ℕ+ ↦
        ((ArithmeticFunction.moebius (j : ℕ) : ℂ) / (((j : ℕ) : ℂ) * ((1 : ℕ) : ℂ))) *
          ∑ m ∈ Finset.Icc 1 ((j : ℕ) * 1),
            gUnsub ((m : ℝ) / (((j : ℕ) : ℝ) * ((1 : ℕ) : ℝ)))) ∧
      ¬ ∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius j : ℂ) / ((j : ℂ) * ((1 : ℕ) : ℂ))) *
          ∑ m ∈ Finset.Icc 1 (j * 1),
            gUnsub ((m : ℝ) / ((j : ℝ) * ((1 : ℕ) : ℝ)))) atTop (𝓝 L) := by
  intro F k gUnsub
  have hper : Function.Periodic F 1 := fun t ↦ by
    dsimp only [F]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((t + 1 : ℝ) : ℂ) = -2 * Real.pi * Complex.I * t +
        ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let α : ℂ := -2 * Real.pi * Complex.I
  have hder (t : ℝ) : HasDerivAt F (α * F t) t :=
    ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α).cexp.congr_deriv
      (by dsimp only [F, α]; simp; ring)
  have hα_norm : ‖α‖ = 2 * Real.pi := by
    dsimp only [α]; rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hLip (t₁ t₂ : ℝ) : ‖deriv F t₁ - deriv F t₂‖ ≤ (2 * Real.pi) ^ 2 * |t₁ - t₂| := by
    simp only [(hder _).deriv, ← Real.norm_eq_abs]
    refine convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ ((hder t).const_mul α).differentiableAt) (fun t _ ↦ ?_)
      (mem_univ t₂) (mem_univ t₁)
    rw [((hder t).const_mul α).deriv, norm_mul α, norm_mul α, hα_norm,
      show ‖F t‖ = 1 from by simpa [F, mul_assoc] using norm_exp_two_pi_I_mul (-t), mul_one, sq]
  have hfc (m : ℤ) : fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) m =
      if m + 1 = 0 then 1 else 0 := by
    rw [fourierCoeff_periodic_lift_eq_intervalIntegral' hper m, intervalIntegral.integral_congr
      (fun t _ ↦ show Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * F t =
          Complex.exp (2 * Real.pi * Complex.I * ((-(m + 1) : ℤ) : ℂ) * (t : ℂ)) from by
          dsimp only [F]; rw [← Complex.exp_add]; congr 1; push_cast; ring),
      integral_exp_two_pi_mul_I_int (-(m + 1))]
    split_ifs <;> first | rfl | omega
  have hgUnsub_eq (t : ℝ) : gUnsub t = 1 := by
    dsimp only [gUnsub, F, k]; rw [← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I *
        (1 : ℕ) * (t : ℂ) + -2 * Real.pi * Complex.I * t = 0 by push_cast; ring, Complex.exp_zero]
  let term : ℕ → ℂ := fun j ↦ ((ArithmeticFunction.moebius j : ℂ) / ((j : ℂ) * ((1 : ℕ) : ℂ))) *
    ∑ m ∈ Finset.Icc 1 (j * 1), gUnsub ((m : ℝ) / ((j : ℝ) * ((1 : ℕ) : ℝ)))
  have hterm_eq (j : ℕ) (hj : 1 ≤ j) : term j = (ArithmeticFunction.moebius j : ℂ) := by
    dsimp only [term]; simp_rw [hgUnsub_eq, Finset.sum_const, Nat.card_Icc, mul_one,
      show j + 1 - 1 = j by omega, nsmul_eq_mul, mul_one]
    simp [Nat.cast_ne_zero.mpr (by omega : j ≠ 0)]
  have hno_part : ¬ ∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 N, term j) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩; let S : ℕ → ℂ := fun N ↦ ∑ j ∈ Finset.Icc 1 N, term j
    have hdiff_tend : Tendsto (fun N : ℕ ↦ S (N + 1) - S N) atTop (𝓝 0) := by
      simpa only [S, Function.comp_def, sub_self] using
        (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff_tend (1 / 2) (by norm_num)
    obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (max (N + 1) 2)
    have hp1 : 1 ≤ p := le_trans (by norm_num) ((le_max_right _ _).trans hNp)
    have hp_diff := hN (p - 1) (by omega); rw [Nat.sub_add_cancel hp1, dist_zero_right] at hp_diff
    have hS_step : S p - S (p - 1) = (ArithmeticFunction.moebius p : ℂ) := by
      dsimp only [S]
      rw [show Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (fun hm ↦ by simp only [Finset.mem_Icc] at hm; omega),
        add_sub_cancel_right]; exact hterm_eq p hp1
    rw [hS_step, ArithmeticFunction.moebius_apply_prime hp] at hp_diff; norm_num at hp_diff
  have hno_sum : ¬ Summable (fun j : ℕ+ ↦ term (j : ℕ)) := fun hsum ↦
    let e : ℕ ≃ ℕ+ := ⟨fun j ↦ ⟨j + 1, Nat.succ_pos j⟩, fun m ↦ (m : ℕ) - 1,
      fun _ ↦ by simp, fun m ↦ Subtype.ext (Nat.sub_add_cancel m.2)⟩
    hno_part ⟨_, ((Equiv.summable_iff e).mpr hsum).hasSum.tendsto_sum_nat.congr
      (sum_range_succ_eq_sum_Icc term)⟩
  refine ⟨hper, (2 * Real.pi) ^ 2, by positivity, fun t ↦ (hder t).differentiableAt, hLip,
    fun m hm ↦ by rw [hfc m, ite_eq_right_iff]; intro h; omega, by rw [hfc 0]; norm_num,
    by rw [hfc (-(k : ℤ))]; simp [k], by simp_rw [hgUnsub_eq]; simp,
    fun j ↦ hterm_eq (j : ℕ) j.2, hno_sum, hno_part⟩

private lemma deriv_shifted_lipschitz {k : ℕ} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|) (cNegK : ℂ) :
    let G : ℝ → ℂ := fun t ↦
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * F t - cNegK
    ∃ C_G : ℝ, 0 ≤ C_G ∧ Differentiable ℝ G ∧
      ∀ t₁ t₂ : ℝ, ‖deriv G t₁ - deriv G t₂‖ ≤ C_G * |t₁ - t₂| := by
  intro G
  have hlipF := lipschitzWith_of_norm_deriv_sub_le' hC hLip
  obtain ⟨M_F_raw, hM_F_raw⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hdiff.continuous.continuousOn
  obtain ⟨M_dF_raw, hM_dF_raw⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hlipF.continuous.continuousOn
  have hbound_per {φ : ℝ → ℂ} (hφ : Function.Periodic φ 1) {B : ℝ}
      (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ t‖ ≤ B) (t : ℝ) : ‖φ t‖ ≤ max B 0 := by
    have hpt : φ t = φ (Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      simpa only [zsmul_eq_mul, mul_one] using hφ.zsmul ⌊t⌋ (Int.fract t)
    rw [hpt]
    exact (hB _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans (le_max_left _ _)
  let M_F : ℝ := max M_F_raw 0; let M_dF : ℝ := max M_dF_raw 0
  have hM_F (t : ℝ) : ‖F t‖ ≤ M_F := hbound_per hper hM_F_raw t
  have hM_dF (t : ℝ) : ‖deriv F t‖ ≤ M_dF :=
    hbound_per (fun s ↦ by rw [← deriv_comp_add_const F 1, hper.funext]) hM_dF_raw t
  have hF_lip (t₁ t₂ : ℝ) : ‖F t₁ - F t₂‖ ≤ M_dF * |t₁ - t₂| := by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hdiff t).hasDerivAt.differentiableAt) (fun t _ ↦ hM_dF t)
      (mem_univ t₂) (mem_univ t₁)
  let α : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
  let E : ℝ → ℂ := fun t ↦ Complex.exp (α * (t : ℂ))
  have hE_der (t : ℝ) : HasDerivAt E (α * E t) t :=
    (hasDerivAt_exp_two_pi_mul_I_mul (k : ℝ) t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only [E, α]; push_cast; rfl) |>.congr_deriv
      (by dsimp only [E, α]; push_cast; rfl)
  have hG_der (t : ℝ) : HasDerivAt G (α * E t * F t + E t * deriv F t) t :=
    ((hE_der t).mul (hdiff t).hasDerivAt).sub_const cNegK
  let C_G : ℝ := (2 * Real.pi * (k : ℝ)) ^ 2 * M_F + 2 * (2 * Real.pi * (k : ℝ)) * M_dF + C
  refine ⟨C_G, by positivity, fun t ↦ (hG_der t).differentiableAt, fun t₁ t₂ ↦ ?_⟩
  rw [(hG_der t₁).deriv, (hG_der t₂).deriv]
  have hE_norm (t : ℝ) : ‖E t‖ = 1 := by
    simpa only [E, α, mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul] using
      norm_exp_two_pi_I_mul ((k : ℝ) * t)
  have hE_sub : ‖E t₁ - E t₂‖ ≤ (2 * Real.pi * (k : ℝ)) * |t₁ - t₂| := by
    simpa only [E, α, Complex.ofReal_natCast] using
      norm_exp_two_pi_mul_I_sub_le (k : ℝ) (Nat.cast_nonneg k) t₁ t₂
  have hα_norm : ‖α‖ = 2 * Real.pi * (k : ℝ) := by
    dsimp only [α]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
  rw [show (α * E t₁ * F t₁ + E t₁ * deriv F t₁) - (α * E t₂ * F t₂ + E t₂ * deriv F t₂) =
      α * ((E t₁ - E t₂) * F t₁ + E t₂ * (F t₁ - F t₂)) +
        ((E t₁ - E t₂) * deriv F t₁ + E t₂ * (deriv F t₁ - deriv F t₂)) by ring]
  have h1 : ‖α * ((E t₁ - E t₂) * F t₁ + E t₂ * (F t₁ - F t₂))‖ ≤ (2 * Real.pi * (k : ℝ)) *
      ((2 * Real.pi * (k : ℝ) * |t₁ - t₂|) * M_F + M_dF * |t₁ - t₂|) := by
    rw [norm_mul, hα_norm]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul hE_sub (hM_F t₁) (norm_nonneg _) (by positivity))
      (by rw [norm_mul, hE_norm]; simpa using hF_lip t₁ t₂))) (by positivity)
  have h2 : ‖(E t₁ - E t₂) * deriv F t₁ + E t₂ * (deriv F t₁ - deriv F t₂)‖ ≤
      (2 * Real.pi * (k : ℝ) * |t₁ - t₂|) * M_dF + C * |t₁ - t₂| :=
    (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul hE_sub (hM_dF t₁) (norm_nonneg _) (by positivity))
      (by rw [norm_mul, hE_norm]; simpa using hLip t₁ t₂))
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp only [C_G]; ring)

private lemma summable_norm_fourierCoeff_of_C1 {G : ℝ → ℂ}
    (hper : Function.Periodic G 1) (hdiff : Differentiable ℝ G) (hcont_dG : Continuous (deriv G)) :
    Summable (fun m : ℤ ↦ ‖fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) m‖) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hper_dG : Function.Periodic (deriv G) 1 := fun s ↦ by
    rw [← deriv_comp_add_const G 1, hper.funext]
  let dG_cm : C(AddCircle (1 : ℝ), ℂ) := ⟨hper_dG.lift, hcont_dG.quotient_liftOn' _⟩
  let dG_lp : Lp ℂ 2 AddCircle.haarAddCircle :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ dG_cm
  have hdG_eq (m : ℤ) : fourierCoeff (dG_lp : AddCircle (1 : ℝ) → ℂ) m =
      fourierCoeffOn zero_lt_one (deriv G) m := by
    rw [congrFun (fourierCoeff_congr_ae (T := (1 : ℝ))
        (ContinuousMap.coeFn_toLp (p := 2) AddCircle.haarAddCircle (𝕜 := ℂ) dG_cm)) m]
    exact fourierCoeff_lift_eq_on hper_dG m
  have hp2 : Summable (fun m : ℤ ↦ ((m : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using Real.summable_one_div_int_pow.mpr one_lt_two
  have hmaj : Summable (fun m : ℤ ↦ (if m = 0 then ‖fourierCoeff (hper.lift :
      AddCircle (1 : ℝ) → ℂ) 0‖ else 0) + (2 * Real.pi)⁻¹ *
        ((((m : ℝ) ^ 2)⁻¹ + ‖fourierCoeff (dG_lp : AddCircle (1 : ℝ) → ℂ) m‖ ^ 2) / 2)) :=
    (hasSum_ite_eq 0 ‖fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) 0‖).summable.add
      ((hp2.add (hasSum_sq_fourierCoeff dG_lp).summable).div_const 2 |>.mul_left (2 * Real.pi)⁻¹)
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm; simp only [↓reduceIte, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, inv_zero, zero_add]; exact le_add_of_nonneg_right (by positivity)
  · have hibp := fourierCoeffOn_of_hasDerivAt zero_lt_one hm (fun t _ ↦ (hdiff t).hasDerivAt)
      (hcont_dG.intervalIntegrable 0 1)
    have hG10 : G 1 - G 0 = 0 := sub_eq_zero.mpr (by simpa only [zero_add] using hper 0)
    rw [hG10, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul,
      one_div] at hibp
    have hnorm : ‖fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) m‖ =
        (2 * Real.pi)⁻¹ * (|(m : ℝ)|⁻¹ * ‖fourierCoeff (dG_lp : AddCircle (1 : ℝ) → ℂ) m‖) := by
      rw [fourierCoeff_lift_eq_on hper m, hibp, hdG_eq, norm_mul, norm_inv, norm_mul, norm_mul,
        norm_mul, norm_neg, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
        mul_inv, mul_assoc]
    have h2 := two_mul_le_add_sq |(m : ℝ)|⁻¹ ‖fourierCoeff (dG_lp : AddCircle (1 : ℝ) → ℂ) m‖
    rw [inv_pow, sq_abs] at h2
    rw [hnorm, ite_eq_right_iff.mpr fun h ↦ absurd h hm, zero_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma boundaryLp_ae_eq_circle_of_continuousOn' {p : ℝ} [Fact (1 ≤ p)]
    (f : Complex.DiskHardySpace p) {G : ℂ → ℂ}
    (hG_cont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1))
    (hG_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z = f z) :
    (Complex.DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ G (circleChar θ) := by
  let g_cm : C(AddCircle (1 : ℝ), ℂ) := ⟨fun ψ ↦ G (circleChar ψ),
    hG_cont.comp_continuous continuous_circleChar fun ψ ↦ by
      rw [mem_closedBall_zero_iff, norm_circleChar]⟩
  let g_lp : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
    ContinuousMap.toLp (ENNReal.ofReal p) unitCircleMeasure ℂ g_cm
  have htend_g : Tendsto (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then
      Complex.DiskHardySpace.radialSliceLp p r hr.1 hr.2 f else 0) (𝓝[<] (1 : ℝ)) (𝓝 g_lp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, _, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hG_cont)
      (ε / 2) (half_pos hε)
    filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (by linarith : 1 - δ < 1))] with r hr
    have hr0 : 0 ≤ r := le_trans (le_max_left 0 (1 - δ)) hr.1.le; have hr1 : r < 1 := hr.2
    have h1r_lt : 1 - r < δ := by linarith [le_max_right 0 (1 - δ), hr.1]
    rw [dite_eq_left ⟨hr0, hr1⟩, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
    let rLp := Complex.DiskHardySpace.radialSliceLp p r hr0 hr1 f
    have hae_sub : ((rLp - g_lp : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        fun ψ ↦ f ((r : ℂ) * circleChar ψ) - g_cm ψ := by
      filter_upwards [Lp.coeFn_sub rLp g_lp, Complex.DiskHardySpace.radialSliceLp_ae_eq r hr0 hr1 f,
        ContinuousMap.coeFn_toLp (p := ENNReal.ofReal p) unitCircleMeasure (𝕜 := ℂ) g_cm]
        with ψ h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
    have hpt (ψ : AddCircle (1 : ℝ)) : ‖f ((r : ℂ) * circleChar ψ) - g_cm ψ‖ ≤ ε / 2 := by
      have hrz : (r : ℂ) * circleChar ψ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          norm_circleChar, mul_one]; exact hr1
      have hdist : dist ((r : ℂ) * circleChar ψ) (circleChar ψ) < δ := by
        rw [dist_eq_norm, show (r : ℂ) * circleChar ψ - circleChar ψ = ((r - 1 : ℝ) : ℂ) *
            circleChar ψ by push_cast; ring, norm_mul, Complex.norm_real,
          Real.norm_of_nonpos (sub_nonpos.mpr hr1.le), norm_circleChar, mul_one]; linarith
      rw [← hG_eq _ hrz]; change ‖G ((r : ℂ) * circleChar ψ) - G (circleChar ψ)‖ ≤ ε / 2
      rw [← dist_eq_norm]
      exact (hδ _ (Metric.ball_subset_closedBall hrz) _
        (by rw [mem_closedBall_zero_iff, norm_circleChar]) hdist).le
    rw [Lp.norm_def, eLpNorm_congr_ae hae_sub]
    have hle := MeasureTheory.eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p)
      ((Lp.aestronglyMeasurable _).congr hae_sub) (Eventually.of_forall hpt)
    rw [measure_univ, ENNReal.one_rpow, one_mul] at hle
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)).trans_lt (half_lt_self hε)
  rw [tendsto_nhds_unique (Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp p f) htend_g]
  exact ContinuousMap.coeFn_toLp (p := ENNReal.ofReal p) unitCircleMeasure (𝕜 := ℂ) g_cm

/-- Construction of a Hardy space function `g : Complex.DiskHardySpace 1` representing the
mean-zero shifted boundary trace `G(t) = exp (2π i k t) * F t - c_{-k}` whenever `F` has
`1`-periodic Lipschitz derivative and `c_m(F) = 0` for `m < -k`. -/
theorem shifted_spectrum_hardy_one_lift {k : ℕ} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|)
    (hvanish : ∀ m : ℤ, m < -(k : ℤ) →
      fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) m = 0) :
    let cNegK : ℂ := fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) (-(k : ℤ))
    let G : ℝ → ℂ := fun t ↦
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * F t - cNegK
    ∃ (g : Complex.DiskHardySpace 1) (hperG : Function.Periodic G 1) (C_G : ℝ),
      0 ≤ C_G ∧ Differentiable ℝ G ∧
      (∀ t₁ t₂ : ℝ, ‖deriv G t₁ - deriv G t₂‖ ≤ C_G * |t₁ - t₂|) ∧
      ((Complex.DiskHardySpace.boundaryLp 1 g : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        hperG.lift) ∧
      Complex.DiskHardySpace.taylorCoeffCLM 1 0 g = 0 ∧
      ∀ m : ℕ+, Complex.DiskHardySpace.taylorCoeffCLM 1 (m : ℕ) g =
        fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) ((m : ℤ) - (k : ℤ)) := by
  intro cNegK G
  have hperG : Function.Periodic G 1 := fun t ↦ by
    dsimp only [G]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((t + 1 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * k * t + ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hper t]
  obtain ⟨C_G, hC_G, hdiffG, hLipG⟩ := deriv_shifted_lipschitz (k := k) hper hdiff hC hLip cNegK
  let cG : ℤ → ℂ := fourierCoeff (hperG.lift : AddCircle (1 : ℝ) → ℂ)
  let cF : ℤ → ℂ := fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ)
  have hfc_G (m : ℤ) : cG m = cF (m - (k : ℤ)) - if m = 0 then cNegK else 0 := by
    dsimp only [cG, cF]; rw [fourierCoeff_periodic_lift_eq_intervalIntegral' hperG m,
      fourierCoeff_periodic_lift_eq_intervalIntegral' hper (m - (k : ℤ))]
    have hsplit (t : ℝ) : Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * G t =
        Complex.exp (-2 * Real.pi * Complex.I * ((m - (k : ℤ) : ℤ) : ℂ) * (t : ℂ)) * F t -
          cNegK * Complex.exp (2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (t : ℂ)) := by
      dsimp only [G]; rw [mul_sub, ← mul_assoc, ← Complex.exp_add]; congr 1
      · congr 2; push_cast; ring
      · rw [mul_comm _ cNegK]; congr 2; push_cast; ring
    have hcont1 : Continuous fun t : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * ((m - (k : ℤ) : ℤ) : ℂ) * (t : ℂ)) * F t :=
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * ((m - (k : ℤ) : ℤ) : ℂ) * (t : ℂ))).mul
        hdiff.continuous
    have hcont2 : Continuous fun t : ℝ ↦
        cNegK * Complex.exp (2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (t : ℂ)) := by fun_prop
    rw [intervalIntegral.integral_congr fun t _ ↦ hsplit t,
      intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, integral_exp_two_pi_mul_I_int (-m)]
    by_cases hm0 : m = 0
    · subst hm0; simp [cNegK]
    · have hm_neg : -m ≠ 0 := by omega
      simp [hm0, hm_neg]
  have hfc_G_nonpos (m : ℤ) (hm : m ≤ 0) : cG m = 0 := by
    rw [hfc_G m]; rcases eq_or_lt_of_le hm with rfl | hlt
    · simp [cNegK, cF]
    · simp only [hlt.ne, ↓reduceIte, sub_zero]; exact hvanish (m - (k : ℤ)) (by omega)
  have hc_int_norm : Summable (fun m : ℤ ↦ ‖cG m‖) := summable_norm_fourierCoeff_of_C1
    hperG hdiffG (lipschitzWith_of_norm_deriv_sub_le' hC_G hLipG).continuous
  have hc_nat_norm : Summable (fun m : ℕ ↦ ‖cG (m : ℤ)‖) :=
    hc_int_norm.comp_injective Int.ofNat_injective
  let termH : ℕ → Complex.DiskHardySpace 1 := fun m ↦
    cG (m : ℤ) • Complex.DiskHardySpace.monomial 1 m
  have htermH_sum : Summable termH := Summable.of_norm (hc_nat_norm.congr fun m ↦ by
    simp [termH, norm_smul, Complex.DiskHardySpace.norm_monomial])
  let g : Complex.DiskHardySpace 1 := ∑' m : ℕ, termH m
  let H_disk : ℂ → ℂ := fun z ↦ ∑' m : ℕ, cG (m : ℤ) * z ^ m
  have hH_eq_g : ∀ z ∈ Metric.ball (0 : ℂ) 1, H_disk z = g z := fun z hz ↦ by
    rw [show g z = Complex.DiskHardySpace.evalCLM 1 z hz (∑' m : ℕ, termH m) from rfl,
      (Complex.DiskHardySpace.evalCLM 1 z hz).map_tsum htermH_sum]
    exact tsum_congr fun m ↦ by
      rw [show termH m = _ from rfl, map_smul, Complex.DiskHardySpace.evalCLM_apply,
        Complex.DiskHardySpace.monomial_apply_of_mem m hz, smul_eq_mul]
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hG_fourier := hasSum_fourier_series_of_summable (T := (1 : ℝ))
    (f := (⟨hperG.lift, hdiffG.continuous.quotient_liftOn' _⟩ : C(AddCircle (1 : ℝ), ℂ)))
    (Summable.of_norm hc_int_norm)
  have hH_eq_lift (θ : AddCircle (1 : ℝ)) : H_disk (circleChar θ) = hperG.lift θ := by
    have hθ : HasSum (fun m : ℤ ↦ cG m * circleChar θ ^ m) (hperG.lift θ) :=
      ((ContinuousMap.evalCLM ℂ θ).hasSum hG_fourier).congr_fun fun m ↦ by
        rw [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
          ← circleChar_zpow m θ]; rfl
    have hsupp : ∀ m : ℤ, m ∉ Set.range Int.ofNat → cG m * circleChar θ ^ m = 0 := fun m hm ↦ by
      have hm_lt : m < 0 := by
        by_contra hge; exact hm ⟨Int.toNat m, by change (Int.toNat m : ℤ) = m; omega⟩
      rw [hfc_G_nonpos m hm_lt.le, zero_mul]
    exact ((Int.ofNat_injective.hasSum_iff hsupp).mpr hθ).tsum_eq
  have hb_g : (Complex.DiskHardySpace.boundaryLp 1 g : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hperG.lift :=
    (boundaryLp_ae_eq_circle_of_continuousOn' g (continuousOn_tsum_pow hc_nat_norm) hH_eq_g).trans
      (Eventually.of_forall hH_eq_lift)
  have hcoeff_g (m : ℕ) : Complex.DiskHardySpace.taylorCoeffCLM 1 m g = cG (m : ℤ) := by
    rw [(Complex.DiskHardySpace.taylorCoeffCLM 1 m).map_tsum htermH_sum]
    have hterm (j : ℕ) : Complex.DiskHardySpace.taylorCoeffCLM 1 m (termH j) =
        if j = m then cG (m : ℤ) else 0 := by
      rw [show termH j = _ from rfl, map_smul, Complex.DiskHardySpace.taylorCoeffCLM_monomial,
        smul_eq_mul]
      by_cases hjm : j = m
      · subst hjm; simp
      · have hmj : m ≠ j := fun h ↦ hjm h.symm; simp [hjm, hmj]
    simp_rw [hterm, tsum_ite_eq]
  refine ⟨g, hperG, C_G, hC_G, hdiffG, hLipG, hb_g, ?_, fun m ↦ ?_⟩
  · rw [hcoeff_g 0]; exact hfc_G_nonpos 0 le_rfl
  · rw [hcoeff_g (m : ℕ), hfc_G (m : ℤ)]; simp [cF]

/-- Sharp repaired shifted-spectrum Hardy $H^1$ AFT theorem: if `F` is `1`-periodic with
Lipschitz derivative and vanishing Fourier coefficients `c_n(F) = 0` for `n < -k`, then
`c_{-k}(F)` equals the boundary integral `∫_0^1 e^{2π i k t} F(t) dt`, and every mode
`c_n(F)` for `n > -k` is recovered by the AFT applied to `e^{2π i k t} F(t) - c_{-k}`. -/
theorem theorem6_shifted_spectrum_aft {k : ℕ} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|)
    (hvanish : ∀ m : ℤ, m < -(k : ℤ) →
      fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) m = 0) :
    (fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) (-(k : ℤ)) =
      ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * F t) ∧
    (∀ n : ℤ, -(k : ℤ) < n →
      let m : ℕ := (n + (k : ℤ)).toNat
      HasSum (fun j : ℕ+ ↦
        ((ArithmeticFunction.moebius (j : ℕ) : ℂ) / (((j : ℕ) : ℂ) * (m : ℂ))) *
          ∑ r ∈ Finset.Icc 1 ((j : ℕ) * m),
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
                ((r : ℂ) / (((j : ℕ) : ℂ) * (m : ℂ)))) *
              F ((r : ℝ) / (((j : ℝ) * (m : ℝ)))) -
              fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) (-(k : ℤ))))
        (fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) n)) := by
  let cNegK : ℂ := fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) (-(k : ℤ))
  let G : ℝ → ℂ := fun t ↦
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * F t - cNegK
  obtain ⟨g, hperG, C_G, hC_G, hdiffG, hLipG, hb_g, hzero_g, hcoeff_g⟩ :=
    shifted_spectrum_hardy_one_lift (k := k) hper hdiff hC hLip hvanish
  constructor
  · rw [fourierCoeff_periodic_lift_eq_intervalIntegral' hper (-(k : ℤ))]
    exact intervalIntegral.integral_congr fun t _ ↦ by congr 2; push_cast; ring
  · intro n hn m
    let mPos : ℕ+ := ⟨m, by dsimp only [m]; omega⟩
    have hm_eq : ((mPos : ℕ) : ℤ) - (k : ℤ) = n := by
      change (m : ℤ) - (k : ℤ) = n; dsimp only [m]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have hthm := theorem6_hardy_one_aft_via_radial hperG hdiffG hC_G hLipG hb_g hzero_g mPos
    rw [hcoeff_g mPos, hm_eq] at hthm
    exact hthm.congr_fun fun j ↦ by
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [G, cNegK, mPos]; push_cast; rfl

/-! ### Section 6 (Second Half): Joint Intended-Domain Witness on `monomial 1 2` -/

/-- Joint intended-domain witness verifying all standing hypotheses and conclusions of the
Hardy–Littlewood radial Lipschitz bound, uniform `O(k^{-2} n^{-2})` sampling bound, radial proof
of the Hardy $H^1$ AFT, and sharp truncation error bound on `Complex.DiskHardySpace.monomial 1 2`.
-/
theorem witness_monomial_two_radial_aft :
    let f : Complex.DiskHardySpace 1 := Complex.DiskHardySpace.monomial 1 2
    let F : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (2 : ℂ) * (t : ℂ))
    ∃ (hper : Function.Periodic F 1) (C : ℝ),
      0 ≤ C ∧ Differentiable ℝ F ∧
      (∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|) ∧
      ((Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        hper.lift) ∧
      Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0 ∧
      Complex.DiskHardySpace.taylorCoeffCLM 1 2 f = 1 ∧
      (∃ C_unif : ℝ, 0 < C_unif ∧ ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ k n : ℕ+,
        ‖samplingAvgC (radialBoundarySlice f F r) ((k : ℕ) * (n : ℕ)) 0‖ ≤
          C_unif / ((k : ℝ) ^ 2 * (n : ℝ) ^ 2)) ∧
      HasSum (fun k : ℕ+ ↦
        ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((2 : ℕ) : ℂ))) *
          ∑ m ∈ Finset.Icc 1 ((k : ℕ) * 2),
            F ((m : ℝ) / (((k : ℕ) : ℝ) * ((2 : ℕ) : ℝ)))) 1 ∧
      (∀ N : ℕ, 1 ≤ N →
        ‖1 - ∑ k ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius k : ℂ) / ((k : ℂ) * ((2 : ℕ) : ℂ))) *
            ∑ m ∈ Finset.Icc 1 (k * 2),
              F ((m : ℝ) / ((k : ℝ) * ((2 : ℕ) : ℝ)))‖ ≤
          C / (12 * (2 : ℝ) ^ 2 * (N : ℝ))) := by
  intro f F
  obtain ⟨hper, K, hdiff, _, hlip, hb, _⟩ := Complex.DiskHardySpace.witness_monomial_two 1
  have hLip (t₁ t₂ : ℝ) : ‖deriv F t₁ - deriv F t₂‖ ≤ (K : ℝ) * |t₁ - t₂| := by
    dsimp only [F]; simpa only [dist_eq_norm, Real.dist_eq, Real.norm_eq_abs] using
      hlip.dist_le_mul t₁ t₂
  have hzero : Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0 := by
    dsimp only [f]; rw [Complex.DiskHardySpace.taylorCoeffCLM_monomial]; norm_num
  have htwo : Complex.DiskHardySpace.taylorCoeffCLM 1 2 f = 1 := by
    dsimp only [f]; rw [Complex.DiskHardySpace.taylorCoeffCLM_monomial]; norm_num
  refine ⟨hper, (K : ℝ), K.coe_nonneg, hdiff, hLip, hb, hzero, htwo,
    radialBoundarySlice_samplingAvgC_le hper hdiff K.coe_nonneg hLip hb hzero, ?_, fun N hN ↦ ?_⟩
  · have h := theorem6_hardy_one_aft_via_radial hper hdiff K.coe_nonneg hLip hb hzero 2
    change HasSum _ (Complex.DiskHardySpace.taylorCoeffCLM 1 2 f) at h; rwa [htwo] at h
  · have hbnd := corollary3_hardy_one_aft_error_sharp hper hdiff K.coe_nonneg hLip hb hzero 2 hN
    change ‖Complex.DiskHardySpace.taylorCoeffCLM 1 2 f - _‖ ≤ _ at hbnd; rwa [htwo] at hbnd

end Papers.arxiv_2012_06963
