module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Avitabile, J. L. Davis, K. C. A.
   Wedgwood, "Bump attractors and waves in networks of leaky integrate-and-fire neurons",
   arXiv:2009.07960 (v2), https://arxiv.org/abs/2009.07960. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_07960.Defs
public import Papers.arxiv_2009_07960.Linearization
public import Papers.arxiv_2009_07960.Stability
public import Papers.arxiv_2009_07960.Witnesses
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples for Linearisation and Oscillatory Mode Stability

Closed-form Laplace and Evans-matrix evaluations for exponential post-synaptic potentials and
compiling counterexamples on genuine travelling-wave witnesses (`arXiv:2009.07960v2`,
`da-jd-kw-SIREV.tex`):
1. `erratum_linearVM_missing_expT_counterexample`: on `tw2_isTravellingWave`, `linearVMOp`
   annihilates `expMode Φ hlam` at a real Evans root `lam ∈ (-1/2, -1/5)`, whereas
   `printedLinearVMFun` is nonzero at `(0, 0)` for every nonzero `Φ ∈ ker(D - M(lam))`.
2. `erratum_linearVM_unbounded_not_isBigO_sq`: on `tw1_isTravellingWave` (`η = 3/4`), the
   unbounded weighted perturbation `φ(y) = (-exp((3/4) y)) ∈ C_{3/4}(ℝ, ℝ)` has second-order
   Taylor remainder at `(0, 0)` that is not `O(ε²)` as `ε → 0`.
3. `erratum_stability_phase_counterexample`: on `mexicanHat_tw1_isTravellingWave`, `evansFun` has a
   complex root `lam ∈ strip (-(29/10)) 0` (`lam.re < 0`, `lam.im ≠ 0`), and `realExpMode ![I]`
   lies in `ker(linearVMOp)` yet violates linear and asymptotic linear stability.
-/

public section

namespace Papers.arxiv_2009_07960

open Filter MeasureTheory Set Topology

/-! ### Exact `psiKernel` and complex Laplace integrals for `p(t) = exp(-t)` -/

private lemma deriv_expPostSynaptic_one (s : ℝ) :
    deriv (expPostSynaptic 1) s = -Real.exp (-s) := by
  have heq : expPostSynaptic 1 = fun t : ℝ ↦ Real.exp (-t) := by ext t; simp [expPostSynaptic_def]
  rw [heq]; exact (by simpa using (hasDerivAt_neg s).exp : HasDerivAt _ _ s).deriv

/-- For `β = 1` and `c = 1`, `ψ_{ij}(y) = 1 + (T_j - T_i) - y` for all `y : ℝ`. -/
theorem psiKernel_expPostSynaptic_one {m : ℕ} (T : Fin m → ℝ) (i j : Fin m) (y : ℝ) :
    psiKernel (expPostSynaptic 1) 1 T i j y = 1 + (T j - T i) - y := by
  rw [psiKernel_def, expPostSynaptic_def]
  have hcongr : ∀ s : ℝ, Real.exp s * deriv (expPostSynaptic 1) s = -1 := fun s ↦ by
    rw [deriv_expPostSynaptic_one, mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [div_one, one_mul, mul_zero, Real.exp_zero, hcongr, intervalIntegral.integral_const,
    smul_eq_mul]; ring

private lemma integrableOn_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ y * Real.exp (-a * y)) (Set.Ioi (0 : ℝ)) volume := by
  refine ((integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul (2 / a)).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (Set.mem_Ioi.mp hy).le (Real.exp_pos _).le)]
  have hy_le : y ≤ (2 / a) * Real.exp ((a / 2) * y) := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp ((a / 2) * y)] : (a / 2) * y ≤ Real.exp ((a / 2) * y))
      (by positivity : 0 ≤ 2 / a)
    linarith [show (2 / a) * ((a / 2) * y) = y by field_simp [ha.ne']]
  linarith [mul_le_mul_of_nonneg_right hy_le (Real.exp_pos (-a * y)).le,
    show (2 / a) * Real.exp ((a / 2) * y) * Real.exp (-a * y) = (2 / a) * Real.exp (-(a / 2) * y)
      by rw [mul_assoc, ← Real.exp_add]; congr 2; ring]

private lemma integrableOn_cexp_neg_mul_Ioi {α : ℂ} (hα : 0 < α.re) :
    IntegrableOn (fun y : ℝ ↦ Complex.exp (-α * (y : ℂ))) (Set.Ioi (0 : ℝ)) volume := by
  refine (integrableOn_exp_mul_Ioi (by linarith : -α.re < 0) 0).mono'
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
  rw [Complex.norm_exp, show (-α * (y : ℂ)).re = -α.re * y by simp [Complex.mul_re, Complex.neg_re]]

private lemma integrableOn_mul_cexp_neg_mul_Ioi {α : ℂ} (hα : 0 < α.re) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) * Complex.exp (-α * (y : ℂ))) (Set.Ioi (0 : ℝ)) volume := by
  refine (integrableOn_mul_exp_neg_Ioi hα).mono'
    ((Complex.continuous_ofReal.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Set.mem_Ioi.mp hy).le, Complex.norm_exp,
    show (-α * (y : ℂ)).re = -α.re * y by simp [Complex.mul_re, Complex.neg_re]]

private lemma tendsto_pow_mul_cexp_atTop {α : ℂ} (hα : 0 < α.re) (k : ℕ) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) ^ k * Complex.exp (-α * (y : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hreal : Tendsto (fun y : ℝ ↦ y ^ k * Real.exp (-α.re * y)) atTop (𝓝 0) := by
    have hcomp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (Tendsto.const_mul_atTop hα tendsto_id)).const_mul ((α.re) ^ k)⁻¹
    rw [mul_zero] at hcomp; refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y _
    dsimp only [Function.comp_apply, id_eq]; rw [mul_pow, neg_mul]
    linear_combination y ^ k * Real.exp (-(α.re * y)) * inv_mul_cancel₀ (pow_ne_zero k hα.ne')
  have habs_real : Tendsto (fun y : ℝ ↦ |y| ^ k * Real.exp (-α.re * y)) atTop (𝓝 0) := by
    simpa [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)] using hreal.abs
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) habs_real
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    show (-α * (y : ℂ)).re = -α.re * y by simp [Complex.mul_re, Complex.neg_re]]

/-- Complex Laplace integral `∫_0^∞ exp(-α y) dy = 1 / α` for `Re α > 0`. -/
theorem integral_Ioi_cexp_neg_mul {α : ℂ} (hα : 0 < α.re) :
    ∫ y in Set.Ioi (0 : ℝ), Complex.exp (-α * (y : ℂ)) = 1 / α := by
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  let F : ℝ → ℂ := fun y ↦ -(Complex.exp (-α * (y : ℂ)) / α)
  have hderiv : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (-α * (y : ℂ))) y := fun y _ ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ -α * (t : ℂ)) (-α * 1) y :=
      Complex.ofRealCLM.hasDerivAt.const_mul (-α)
    exact ((h2.cexp.div_const α).neg).congr_deriv (by field_simp [hα_ne])
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_cexp_neg_mul_Ioi hα)
    (by simpa [F] using ((tendsto_pow_mul_cexp_atTop hα 0).div_const α).neg)]; simp [F, one_div]

/-- Complex Laplace integral `∫_0^∞ y exp(-α y) dy = 1 / α^2` for `Re α > 0`. -/
theorem integral_Ioi_mul_cexp_neg_mul {α : ℂ} (hα : 0 < α.re) :
    ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) * Complex.exp (-α * (y : ℂ)) = 1 / α ^ 2 := by
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  let F : ℝ → ℂ := fun y ↦ -((α * (y : ℂ) + 1) * Complex.exp (-α * (y : ℂ)) / α ^ 2)
  have hderiv : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt F ((y : ℂ) * Complex.exp (-α * (y : ℂ))) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ α * (t : ℂ) + 1) α y := by
      simpa using (h1.const_mul α).add_const (1 : ℂ)
    exact (((hlin.mul ((h1.const_mul (-α)).cexp)).div_const (α ^ 2)).neg).congr_deriv
      (by field_simp [hα_ne]; ring)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsum := (((tendsto_pow_mul_cexp_atTop hα 1).const_mul α).add
      (tendsto_pow_mul_cexp_atTop hα 0)).div_const (α ^ 2) |>.neg
    simp only [mul_zero, add_zero, zero_div, neg_zero] at hsum
    exact hsum.congr fun y ↦ by dsimp only [F]; congr 2; simp [pow_one]; ring
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_mul_cexp_neg_mul_Ioi hα) htend]; simp [F, one_div]

private lemma cexp_exp_one_sub_eq {b y : ℝ} (hy : 0 < y) (z : ℂ) :
    Complex.exp (-(z + 1) * (y : ℂ)) * ((Real.exp (-b * |y|) * (1 - y) : ℝ) : ℂ) =
      Complex.exp (-(z + (b : ℂ) + 1) * (y : ℂ)) -
        (y : ℂ) * Complex.exp (-(z + (b : ℂ) + 1) * (y : ℂ)) := by
  rw [abs_of_pos hy, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub,
    Complex.ofReal_one, ← mul_assoc, ← Complex.exp_add,
    show -(z + 1) * (y : ℂ) + ((-b * y : ℝ) : ℂ) = -(z + (b : ℂ) + 1) * (y : ℂ) by push_cast; ring]
  ring

/-- Combined Laplace integral `∫_0^∞ exp(-(z+1) y) exp(-b|y|) (1 - y) dy = (z + b)/(z + b + 1)^2`
whenever `Re(z + b + 1) > 0`. -/
theorem integral_Ioi_cexp_exp_one_sub {b : ℝ} {z : ℂ} (hz : 0 < (z + (b : ℂ) + 1).re) :
    ∫ y in Set.Ioi (0 : ℝ),
      Complex.exp (-(z + 1) * (y : ℂ)) * ((Real.exp (-b * |y|) * (1 - y) : ℝ) : ℂ) =
      (z + (b : ℂ)) / (z + (b : ℂ) + 1) ^ 2 := by
  set α : ℂ := z + (b : ℂ) + 1
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hz
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ hy ↦ cexp_exp_one_sub_eq (Set.mem_Ioi.mp hy) z,
    integral_sub (integrableOn_cexp_neg_mul_Ioi hz) (integrableOn_mul_cexp_neg_mul_Ioi hz),
    integral_Ioi_cexp_neg_mul hz, integral_Ioi_mul_cexp_neg_mul hz]
  field_simp [hα_ne]; dsimp only [α]; ring

private lemma integrableOn_cexp_exp_one_sub {b : ℝ} {z : ℂ} (hz : 0 < (z + (b : ℂ) + 1).re) :
    IntegrableOn (fun y : ℝ ↦
      Complex.exp (-(z + 1) * (y : ℂ)) * ((Real.exp (-b * |y|) * (1 - y) : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) volume :=
  ((integrableOn_cexp_neg_mul_Ioi hz).sub (integrableOn_mul_cexp_neg_mul_Ioi hz)).congr_fun
    (fun _ hy ↦ (cexp_exp_one_sub_eq (Set.mem_Ioi.mp hy) z).symm) measurableSet_Ioi

/-! ### Closed-form Evans matrix entries and Counterexample #3 on `TW_2` -/

private lemma tw2Times_zero : tw2Times 0 = 0 := by simp [tw2Times_def]
private lemma tw2Times_one : tw2Times 1 = 4 := by simp [tw2Times_def]

private lemma evansMatrix_tw2_diag_entry (i : Fin 2) {z : ℂ} (hz : -2 < z.re) :
    evansMatrix tw2Kernel tw2Potential 1 tw2Times z i i =
      ((1 / 10 : ℝ) : ℂ) * ((z + 1) / (z + 2) ^ 2) := by
  rw [evansMatrix_apply]
  simp only [sub_self, Real.exp_zero, Complex.ofReal_one, lt_self_iff_false, ↓reduceIte, zero_add,
    one_div, inv_one, mul_zero, one_mul]
  have hcongr : ∫ y in Set.Ioi (0 : ℝ),
        Complex.exp (-(z + 1) * (y : ℂ)) *
          ((tw2Kernel y * psiKernel tw2Potential 1 tw2Times i i y : ℝ) : ℂ) =
      ∫ y in Set.Ioi (0 : ℝ), ((1 / 10 : ℝ) : ℂ) *
        (Complex.exp (-(z + 1) * (y : ℂ)) * ((Real.exp (-1 * |y|) * (1 - y) : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hpsi : psiKernel tw2Potential 1 tw2Times i i y = 1 - y := by
      rw [tw2Potential_def, psiKernel_expPostSynaptic_one tw2Times i i y]; ring
    rw [hpsi, tw2Kernel_def, expKernel_def]; push_cast; ring
  have hz' : 0 < (z + ((1 : ℝ) : ℂ) + 1).re := by simp; linarith
  rw [hcongr, integral_const_mul, integral_Ioi_cexp_exp_one_sub hz']; push_cast; ring_nf

/-- Closed-form `(0, 0)` entry of `evansMatrix` for `tw2_isTravellingWave` (`Re z > -2`). -/
theorem evansMatrix_tw2_00 {z : ℂ} (hz : -2 < z.re) :
    evansMatrix tw2Kernel tw2Potential 1 tw2Times z 0 0 =
      ((1 / 10 : ℝ) : ℂ) * ((z + 1) / (z + 2) ^ 2) := evansMatrix_tw2_diag_entry 0 hz

/-- Closed-form `(1, 1)` entry of `evansMatrix` for `tw2_isTravellingWave` (`Re z > -2`). -/
theorem evansMatrix_tw2_11 {z : ℂ} (hz : -2 < z.re) :
    evansMatrix tw2Kernel tw2Potential 1 tw2Times z 1 1 =
      ((1 / 10 : ℝ) : ℂ) * ((z + 1) / (z + 2) ^ 2) := evansMatrix_tw2_diag_entry 1 hz

private lemma real_integral_Ioi_exp_one_sub {x : ℝ} (hx : -2 < x) :
    ((∫ u in Set.Ioi (0 : ℝ), Real.exp (-(x + 2) * u) * (1 - u) : ℝ) : ℂ) =
      ((x : ℂ) + 1) / ((x : ℂ) + 2) ^ 2 := by
  refine integral_ofReal.symm.trans ((setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_).trans
    (by have hz' : 0 < ((x : ℂ) + ((1 : ℝ) : ℂ) + 1).re := by simp; linarith
        rw [integral_Ioi_cexp_exp_one_sub hz']; push_cast; ring))
  change ((Real.exp (-(x + 2) * u) * (1 - u) : ℝ) : ℂ) =
    Complex.exp (-((x : ℂ) + 1) * (u : ℂ)) * ((Real.exp (-1 * |u|) * (1 - u) : ℝ) : ℂ)
  rw [abs_of_pos (Set.mem_Ioi.mp hu)]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Closed-form `(0, 1)` entry of `evansMatrix` for `tw2_isTravellingWave` at real `x > -2`. -/
theorem evansMatrix_tw2_01 {x : ℝ} (hx : -2 < x) :
    evansMatrix tw2Kernel tw2Potential 1 tw2Times (x : ℂ) 0 1 =
      ((1 / 10 : ℝ) : ℂ) * (Real.exp (-4 * (x + 1)) : ℂ) * (((x : ℂ) + 1) / ((x : ℂ) + 2) ^ 2) := by
  rw [evansMatrix_apply, tw2Times_zero, tw2Times_one]
  have hnotlt : ¬ ((1 : Fin 2) < 0) := by decide
  simp only [sub_zero, hnotlt, ↓reduceIte, zero_add, one_div, inv_one, Complex.ofReal_one, one_mul]
  have hreal_int : ∫ y in Set.Ioi (4 : ℝ),
        Complex.exp (-((x : ℂ) + 1) * (y : ℂ)) *
          ((tw2Kernel y * psiKernel tw2Potential 1 tw2Times 0 1 y : ℝ) : ℂ) =
      ((∫ y in Set.Ioi (4 : ℝ), (1 / 10 : ℝ) * Real.exp (-4 * (x + 2)) *
        (Real.exp (-(x + 2) * (y - 4)) * (1 - (y - 4))) : ℝ) : ℂ) := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_).trans integral_ofReal
    have hy4 : 4 < y := Set.mem_Ioi.mp hy
    have hpsi : psiKernel tw2Potential 1 tw2Times 0 1 y = 5 - y := by
      rw [tw2Potential_def, psiKernel_expPostSynaptic_one tw2Times 0 1 y,
        tw2Times_zero, tw2Times_one]; ring
    have hexp_c : Complex.exp (-((x : ℂ) + 1) * (y : ℂ)) = ((Real.exp (-(x + 1) * y) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    change Complex.exp (-((x : ℂ) + 1) * (y : ℂ)) *
        ((tw2Kernel y * psiKernel tw2Potential 1 tw2Times 0 1 y : ℝ) : ℂ) =
      ((1 / 10 * Real.exp (-4 * (x + 2)) * (Real.exp (-(x + 2) * (y - 4)) * (1 - (y - 4))) : ℝ) : ℂ)
    rw [hexp_c, hpsi, tw2Kernel_def, expKernel_def, abs_of_pos (by linarith : 0 < y)]
    simp only [zero_mul, sub_zero, ← Complex.ofReal_mul]; congr 1
    rw [show Real.exp (-(x + 1) * y) * (1 / 10 * Real.exp (-1 * y) * (5 - y)) =
        1 / 10 * (Real.exp (-(x + 1) * y) * Real.exp (-1 * y)) * (1 - (y - 4)) by ring,
      ← Real.exp_add,
      show 1 / 10 * Real.exp (-4 * (x + 2)) * (Real.exp (-(x + 2) * (y - 4)) * (1 - (y - 4))) =
        1 / 10 * (Real.exp (-4 * (x + 2)) * Real.exp (-(x + 2) * (y - 4))) * (1 - (y - 4)) by ring,
      ← Real.exp_add]; congr 3; ring
  have hshift : ∫ y in Set.Ioi (4 : ℝ), Real.exp (-(x + 2) * (y - 4)) * (1 - (y - 4)) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(x + 2) * u) * (1 - u) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self
        ((Set.Ioi (0 : ℝ)).indicator fun u ↦ Real.exp (-(x + 2) * u) * (1 - u)) (-4)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    by_cases hy : 4 < y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy),
        Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : 0 < y + -4)), sub_eq_add_neg]
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hy),
        Set.indicator_of_notMem (by simp only [Set.mem_Ioi]; linarith)]
  rw [hreal_int, integral_const_mul, hshift, Complex.ofReal_mul, real_integral_Ioi_exp_one_sub hx]
  have hexp4 : (Real.exp (4 : ℝ) : ℂ) * ((1 / 10 * Real.exp (-4 * (x + 2)) : ℝ) : ℂ) =
      ((1 / 10 : ℝ) : ℂ) * (Real.exp (-4 * (x + 1)) : ℂ) := by
    rw [Complex.ofReal_mul, ← mul_assoc, mul_comm (Real.exp 4 : ℂ), mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add, show 4 + -4 * (x + 2) = -4 * (x + 1) by ring]
  rw [← mul_assoc, hexp4]; push_cast; ring

private lemma integrableOn_tw2_10 {x : ℝ} (hx : -2 < x) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(x + 1) * y) * (Real.exp (-|y|) * (-3 - y)))
      (Set.Ioi (-4 : ℝ)) volume := by
  rw [(Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (-4 : ℝ) ≤ 0)).symm]
  refine IntegrableOn.union
    ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ?_
  have hsub : IntegrableOn
      (fun y : ℝ ↦ -3 * Real.exp (-(x + 2) * y) - y * Real.exp (-(x + 2) * y)) (Set.Ioi 0) volume :=
    ((integrableOn_exp_mul_Ioi (by linarith : -(x + 2) < 0) 0).const_mul (-3)).sub
      (integrableOn_mul_exp_neg_Ioi (by linarith : 0 < x + 2))
  refine hsub.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi; dsimp only
  rw [abs_of_pos (Set.mem_Ioi.mp hy)]
  have hexp : Real.exp (-(x + 1) * y) * Real.exp (-y) = Real.exp (-(x + 2) * y) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (3 + y) * hexp

private lemma evansMatrix_tw2_10_split {x : ℝ} (hx : -2 < x) :
    evansMatrix tw2Kernel tw2Potential 1 tw2Times (x : ℂ) 1 0 =
      ((Real.exp (-4) * (1 + (1 / 10) *
        ((∫ y in (-4 : ℝ)..0, Real.exp (-x * y) * (-3 - y)) +
          ((-3 * x - 7) / (x + 2) ^ 2))) : ℝ) : ℂ) := by
  rw [evansMatrix_apply, tw2Times_zero, tw2Times_one]
  have hlt : (0 : Fin 2) < 1 := by decide
  simp only [zero_sub, hlt, ↓reduceIte, one_div, inv_one, Complex.ofReal_one, one_mul]
  have hint_eq : ∫ y in Set.Ioi (-4 : ℝ), Complex.exp (-((x : ℂ) + 1) * (y : ℂ)) *
        ((tw2Kernel y * psiKernel tw2Potential 1 tw2Times 1 0 y : ℝ) : ℂ) =
      (((1 / 10 : ℝ) * ∫ y in Set.Ioi (-4 : ℝ),
        Real.exp (-(x + 1) * y) * (Real.exp (-|y|) * (-3 - y)) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine (setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_).trans integral_ofReal
    have hpsi : psiKernel tw2Potential 1 tw2Times 1 0 y = -3 - y := by
      rw [tw2Potential_def, psiKernel_expPostSynaptic_one tw2Times 1 0 y,
        tw2Times_zero, tw2Times_one]; ring
    have hexp_c : Complex.exp (-((x : ℂ) + 1) * (y : ℂ)) = ((Real.exp (-(x + 1) * y) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    change Complex.exp (-((x : ℂ) + 1) * (y : ℂ)) *
        ((tw2Kernel y * psiKernel tw2Potential 1 tw2Times 1 0 y : ℝ) : ℂ) =
      ((1 / 10 * (Real.exp (-(x + 1) * y) * (Real.exp (-|y|) * (-3 - y))) : ℝ) : ℂ)
    rw [hexp_c, hpsi, tw2Kernel_def, expKernel_def]
    simp only [neg_one_mul, zero_mul, sub_zero, ← Complex.ofReal_mul]; congr 1; ring
  have hunion : ∫ y in Set.Ioi (-4 : ℝ), Real.exp (-(x + 1) * y) * (Real.exp (-|y|) * (-3 - y)) =
      (∫ y in (-4 : ℝ)..0, Real.exp (-x * y) * (-3 - y)) +
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(x + 2) * y) * (-3 - y) := by
    have hdisj : Disjoint (Set.Ioc (-4 : ℝ) 0) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
    have hint := integrableOn_tw2_10 hx
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (-4 : ℝ) ≤ 0),
      setIntegral_union hdisj measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set (Set.Ioi_subset_Ioi (by norm_num : (-4 : ℝ) ≤ 0)))]
    congr 1
    · rw [intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 0)]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      rw [abs_of_nonpos hy.2, neg_neg, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    · refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [abs_of_pos (Set.mem_Ioi.mp hy), ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have htail : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(x + 2) * y) * (-3 - y) =
      (-3 * x - 7) / (x + 2) ^ 2 := by
    refine Complex.ofReal_injective (integral_ofReal.symm.trans ?_)
    set α : ℂ := (x : ℂ) + 2
    have hα : 0 < α.re := by simp [α]; linarith
    have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
    calc ∫ y in Set.Ioi (0 : ℝ), ((Real.exp (-(x + 2) * y) * (-3 - y) : ℝ) : ℂ)
        = ∫ y in Set.Ioi (0 : ℝ),
            ((-3 : ℂ) * Complex.exp (-α * (y : ℂ)) - (y : ℂ) * Complex.exp (-α * (y : ℂ))) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
          rw [Complex.ofReal_mul, Complex.ofReal_exp,
            show ((-(x + 2) * y : ℝ) : ℂ) = -α * (y : ℂ) by dsimp only [α]; push_cast; ring]
          push_cast; ring
      _ = (((-3 * x - 7) / (x + 2) ^ 2 : ℝ) : ℂ) := by
          rw [integral_sub ((integrableOn_cexp_neg_mul_Ioi hα).const_mul (-3 : ℂ))
              (integrableOn_mul_cexp_neg_mul_Ioi hα),
            integral_const_mul, integral_Ioi_cexp_neg_mul hα, integral_Ioi_mul_cexp_neg_mul hα]
          dsimp only [α] at hα_ne ⊢; push_cast; field_simp [hα_ne]; ring
  rw [hint_eq, hunion, htail]; push_cast; ring

/-- Exact `(1, 0)` entry of `evansMatrix` for `tw2_isTravellingWave` at `z = 0`. -/
theorem evansMatrix_tw2_10_zero :
    evansMatrix tw2Kernel tw2Potential 1 tw2Times 0 1 0 =
      (((17 / 40 : ℝ) * Real.exp (-4) : ℝ) : ℂ) := by
  have h := evansMatrix_tw2_10_split (x := 0) (by norm_num)
  simp only [Complex.ofReal_zero] at h; rw [h]
  have hderiv : ∀ y ∈ Set.uIcc (-4 : ℝ) 0,
      HasDerivAt (fun t : ℝ ↦ -3 * t - t ^ 2 / 2) (-3 - y) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -3 * t) (-3) y := by
      simpa using (hasDerivAt_id y).const_mul (-3)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
    exact h1.sub h2
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable (-4) 0)]; congr 1; norm_num; ring

private lemma intervalIntegral_exp_linear_neg_four {k : ℝ} (hk : k ≠ 0) :
    ∫ y in (-4 : ℝ)..0, Real.exp (k * y) * (-3 - y) =
      (-3 * k + 1 - (k + 1) * Real.exp (-4 * k)) / k ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ ((-3 - t) * k + 1) * Real.exp (k * t) / k ^ 2
  have hderiv : ∀ y ∈ Set.uIcc (-4 : ℝ) 0, HasDerivAt F (Real.exp (k * y) * (-3 - y)) y :=
    fun y _ ↦ by
      have hp : HasDerivAt (fun t : ℝ ↦ (-3 - t) * k + 1) (-k) y := by
        have hsub : HasDerivAt (fun t : ℝ ↦ -3 - t) (-1) y := by
          simpa using (hasDerivAt_id y).const_sub (-3)
        convert (hsub.mul_const k).add_const 1 using 1; ring
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (k * t)) (Real.exp (k * y) * k) y :=
        (by simpa using (hasDerivAt_id y).const_mul k : HasDerivAt (fun t ↦ k * t) k y).exp
      convert ((hp.mul he).div_const (k ^ 2)) using 1; field_simp [hk]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable (-4) 0)]
  dsimp only [F]; rw [mul_zero, Real.exp_zero, show k * -4 = -4 * k by ring]; field_simp [hk]; ring

/-- Exact `(1, 0)` entry of `evansMatrix` for `tw2_isTravellingWave` at `z = -1 / 5`. -/
theorem evansMatrix_tw2_10_neg_one_fifth :
    evansMatrix tw2Kernel tw2Potential 1 tw2Times ((-1 / 5 : ℝ) : ℂ) 1 0 =
      ((Real.exp (-4) * (1 + (1 / 10) * (10 - 30 * Real.exp (-4 / 5) - 160 / 81)) : ℝ) : ℂ) := by
  rw [evansMatrix_tw2_10_split (x := -1 / 5) (by norm_num),
    show (∫ y in (-4 : ℝ)..0, Real.exp (-(-1 / 5) * y) * (-3 - y)) =
      ∫ y in (-4 : ℝ)..0, Real.exp ((1 / 5) * y) * (-3 - y) from
      intervalIntegral.integral_congr fun _ _ ↦ by ring_nf,
    intervalIntegral_exp_linear_neg_four (k := 1 / 5) (by norm_num)]; congr 1; norm_num; ring_nf

/-- Exact `(1, 0)` entry of `evansMatrix` for `tw2_isTravellingWave` at `z = -1 / 2`. -/
theorem evansMatrix_tw2_10_neg_half :
    evansMatrix tw2Kernel tw2Potential 1 tw2Times ((-1 / 2 : ℝ) : ℂ) 1 0 =
      ((Real.exp (-4) * (1 + (1 / 10) * (-2 - 6 * Real.exp (-2) - 22 / 9)) : ℝ) : ℂ) := by
  rw [evansMatrix_tw2_10_split (x := -1 / 2) (by norm_num),
    show (∫ y in (-4 : ℝ)..0, Real.exp (-(-1 / 2) * y) * (-3 - y)) =
      ∫ y in (-4 : ℝ)..0, Real.exp ((1 / 2) * y) * (-3 - y) from
      intervalIntegral.integral_congr fun _ _ ↦ by ring_nf,
    intervalIntegral_exp_linear_neg_four (k := 1 / 2) (by norm_num)]; congr 1; norm_num; ring_nf

private noncomputable def tw2EvansReal (x : ℝ) : ℝ :=
  ((1 + Real.exp (-4)) / 40 - (1 / 10) * ((x + 1) / (x + 2) ^ 2)) *
    ((1 + 17 * Real.exp (-4)) / 40 - (1 / 10) * ((x + 1) / (x + 2) ^ 2)) -
  ((1 / 10) * Real.exp (-4 * (x + 1)) * ((x + 1) / (x + 2) ^ 2)) *
    (Real.exp (-4) * (1 + (1 / 10) *
      ((∫ y in (-4 : ℝ)..0, Real.exp (-x * y) * (-3 - y)) + ((-3 * x - 7) / (x + 2) ^ 2))))

private lemma evansFun_tw2_expand {x : ℝ} (hx : -2 < x) :
    evansFun tw2Kernel tw2Potential 1 tw2Times (x : ℂ) =
      ((((1 + Real.exp (-4)) / 40 - (1 / 10) * ((x + 1) / (x + 2) ^ 2)) *
        ((1 + 17 * Real.exp (-4)) / 40 - (1 / 10) * ((x + 1) / (x + 2) ^ 2)) : ℝ) : ℂ) -
      (((1 / 10) * Real.exp (-4 * (x + 1)) * ((x + 1) / (x + 2) ^ 2) : ℝ) : ℂ) *
        evansMatrix tw2Kernel tw2Potential 1 tw2Times (x : ℂ) 1 0 := by
  rw [evansFun_def, Matrix.det_fin_two]; simp only [Matrix.sub_apply]
  have hd00 : evansDiag tw2Kernel tw2Potential 1 tw2Times 0 0 =
      (((1 + Real.exp (-4)) / 40 : ℝ) : ℂ) := by
    rw [evansDiag_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Fin.sum_univ_two]
    have h01 := evansMatrix_tw2_01 (x := 0) (by norm_num); simp only [Complex.ofReal_zero] at h01
    rw [evansMatrix_tw2_00 (z := 0) (by norm_num), h01]; push_cast; norm_num; ring
  have hd11 : evansDiag tw2Kernel tw2Potential 1 tw2Times 1 1 =
      (((1 + 17 * Real.exp (-4)) / 40 : ℝ) : ℂ) := by
    rw [evansDiag_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Fin.sum_univ_two,
      evansMatrix_tw2_10_zero, evansMatrix_tw2_11 (z := 0) (by norm_num)]; push_cast; norm_num; ring
  have hd01 : evansDiag tw2Kernel tw2Potential 1 tw2Times 0 1 = 0 := by
    rw [evansDiag_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have hd10 : evansDiag tw2Kernel tw2Potential 1 tw2Times 1 0 = 0 := by
    rw [evansDiag_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have hz : -2 < (x : ℂ).re := by simpa using hx
  rw [hd00, hd11, hd01, hd10, evansMatrix_tw2_00 hz, evansMatrix_tw2_11 hz, evansMatrix_tw2_01 hx]
  push_cast; ring

private lemma evansFun_tw2_ofReal {x : ℝ} (hx : -2 < x) :
    evansFun tw2Kernel tw2Potential 1 tw2Times (x : ℂ) = (tw2EvansReal x : ℂ) := by
  rw [evansFun_tw2_expand hx, evansMatrix_tw2_10_split hx]; unfold tw2EvansReal; push_cast; ring

private lemma continuousOn_tw2EvansReal :
    ContinuousOn tw2EvansReal (Set.Icc (-1 / 2 : ℝ) (-1 / 5)) := by
  let g : ℝ → ℝ := fun x ↦ ∫ y in (-4 : ℝ)..0, Real.exp (-x * y) * (-3 - y)
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]; intro x₀
    simp only [g, intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 0)]
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun _ : ℝ ↦ 7 * Real.exp (4 * (|x₀| + 1)))
      (Filter.Eventually.of_forall fun x ↦
        ((by fun_prop : Continuous (fun y : ℝ ↦ Real.exp (-x * y) * (-3 - y))).continuousOn
          |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable)
      ?_ (integrableOn_const (by simp))
      (Filter.Eventually.of_forall fun y ↦ (by fun_prop : Continuous _).continuousAt)
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    have hx_le : |x| ≤ |x₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx; linarith [abs_sub_abs_le_abs_sub x x₀]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y ⟨hy1, hy2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs_y : |y| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hexp_le : Real.exp (-x * y) ≤ Real.exp (4 * (|x₀| + 1)) := Real.exp_le_exp.mpr (by
      nlinarith [show -x * y ≤ |x| * |y| by simpa [abs_mul, abs_neg] using le_abs_self (-x * y),
        abs_nonneg x, abs_nonneg y])
    linarith [mul_le_mul hexp_le (abs_le.mpr ⟨by linarith, by linarith⟩ : |-3 - y| ≤ 7)
      (abs_nonneg _) (Real.exp_pos _).le]
  intro x hx; have hd : (x + 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hx.1])
  change ContinuousWithinAt (fun x : ℝ ↦
    ((1 + Real.exp (-4)) / 40 - (1 / 10) * ((x + 1) / (x + 2) ^ 2)) *
      ((1 + 17 * Real.exp (-4)) / 40 - (1 / 10) * ((x + 1) / (x + 2) ^ 2)) -
    ((1 / 10) * Real.exp (-4 * (x + 1)) * ((x + 1) / (x + 2) ^ 2)) *
      (Real.exp (-4) * (1 + (1 / 10) * (g x + ((-3 * x - 7) / (x + 2) ^ 2))))) _ x
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hd))

private lemma exp_neg_four_bounds :
    (183 / 10000 : ℝ) < Real.exp (-4) ∧ Real.exp (-4) < 184 / 10000 := by
  have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h4_low : (10000 / 184 : ℝ) < Real.exp 4 := by
    rw [hpow]; linarith [pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : 4 ≠ 0),
      show (10000 / 184 : ℝ) < (2.7182818283 : ℝ) ^ 4 by norm_num]
  have h4_high : Real.exp 4 < 10000 / 183 := by
    rw [hpow]
    linarith [pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0),
      show (2.7182818286 : ℝ) ^ 4 < (10000 / 183 : ℝ) by norm_num]
  rw [Real.exp_neg]
  exact ⟨(lt_inv_comm₀ (by norm_num) (Real.exp_pos 4)).mpr (by linarith),
    (inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)).mpr (by linarith)⟩

private lemma tw2EvansReal_neg_one_fifth_lt_zero : tw2EvansReal (-1 / 5) < 0 := by
  have hval : tw2EvansReal (-1 / 5) =
      ((1 + Real.exp (-4)) / 40 - 2 / 81) * ((1 + 17 * Real.exp (-4)) / 40 - 2 / 81) -
        ((2 / 81) * Real.exp (-16 / 5)) *
          (Real.exp (-4) * (1 + (1 / 10) * (10 - 30 * Real.exp (-4 / 5) - 160 / 81))) := by
    refine Complex.ofReal_injective ((evansFun_tw2_ofReal (by norm_num)).symm.trans ?_)
    rw [evansFun_tw2_expand (by norm_num), evansMatrix_tw2_10_neg_one_fifth,
      show Real.exp (-4 * (-1 / 5 + 1)) = Real.exp (-16 / 5) by congr 1; norm_num]
    push_cast; ring_nf
  rw [hval]; rcases exp_neg_four_bounds with ⟨he4_lo, he4_hi⟩
  have he45_lo : (2225 / 1000 : ℝ) < Real.exp (4 / 5) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have he_neg45_hi : Real.exp (-4 / 5) < 45 / 100 := by
    rw [show (-4 / 5 : ℝ) = -(4 / 5) by ring, Real.exp_neg]
    exact (inv_lt_comm₀ (Real.exp_pos (4 / 5)) (by norm_num)).mpr (by linarith)
  have he_neg165_lo : (407 / 10000 : ℝ) < Real.exp (-16 / 5) := by
    rw [show Real.exp (-16 / 5) = Real.exp (-4) * Real.exp (4 / 5) by
      rw [← Real.exp_add]; congr 1; ring]; nlinarith
  have hprod1 : ((1 + Real.exp (-4)) / 40 - 2 / 81) * ((1 + 17 * Real.exp (-4)) / 40 - 2 / 81) <
      65 / 10000000 := by nlinarith
  have hg1 : (10 / 10000 : ℝ) < (2 / 81) * Real.exp (-16 / 5) := by linarith
  have hg2 : (82 / 10000 : ℝ) <
      Real.exp (-4) * (1 + (1 / 10) * (10 - 30 * Real.exp (-4 / 5) - 160 / 81)) := by nlinarith
  nlinarith

private lemma tw2EvansReal_neg_half_gt_zero : 0 < tw2EvansReal (-1 / 2) := by
  have hval : tw2EvansReal (-1 / 2) =
      ((1 + Real.exp (-4)) / 40 - 1 / 45) * ((1 + 17 * Real.exp (-4)) / 40 - 1 / 45) -
        ((1 / 45) * Real.exp (-2)) *
          (Real.exp (-4) * (1 + (1 / 10) * (-2 - 6 * Real.exp (-2) - 22 / 9))) := by
    refine Complex.ofReal_injective ((evansFun_tw2_ofReal (by norm_num)).symm.trans ?_)
    rw [evansFun_tw2_expand (by norm_num), evansMatrix_tw2_10_neg_half,
      show Real.exp (-4 * (-1 / 2 + 1)) = Real.exp (-2) by congr 1; norm_num]; push_cast; ring_nf
  rw [hval]; rcases exp_neg_four_bounds with ⟨he4_lo, he4_hi⟩
  have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2_low : (738 / 100 : ℝ) < Real.exp 2 := by rw [hpow]; nlinarith [Real.exp_one_gt_d9]
  have h2_high : Real.exp 2 < 740 / 100 := by
    rw [hpow]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have he2_lo : (135 / 1000 : ℝ) < Real.exp (-2) := by
    rw [Real.exp_neg]; exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos 2)).mpr (by linarith)
  have he2_hi : Real.exp (-2) < 136 / 1000 := by
    rw [Real.exp_neg]; exact (inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by linarith)
  have hprod1 : (30 / 1000000 : ℝ) <
      ((1 + Real.exp (-4)) / 40 - 1 / 45) * ((1 + 17 * Real.exp (-4)) / 40 - 1 / 45) := by nlinarith
  have hg1 : 0 < (1 / 45) * Real.exp (-2) := by positivity
  have hg2_hi : Real.exp (-4) * (1 + (1 / 10) * (-2 - 6 * Real.exp (-2) - 22 / 9)) <
      90 / 10000 := by nlinarith [Real.exp_pos (-4 : ℝ)]
  nlinarith

private lemma integrableOn_tw2_00_integrand {z : ℂ} (hz : -2 < z.re) :
    IntegrableOn (fun y : ℝ ↦ Complex.exp (-(z + ((1 / 1 : ℝ) : ℂ)) * (y : ℂ)) *
        ((tw2Kernel y * psiKernel tw2Potential 1 tw2Times 0 0 y : ℝ) : ℂ)) (Set.Ioi 0) volume := by
  have hz' : 0 < (z + ((1 : ℝ) : ℂ) + 1).re := by simp; linarith
  have hcmul : IntegrableOn (fun y : ℝ ↦ ((1 / 10 : ℝ) : ℂ) *
      (Complex.exp (-(z + 1) * (y : ℂ)) * ((Real.exp (-1 * |y|) * (1 - y) : ℝ) : ℂ)))
      (Set.Ioi 0) volume := (integrableOn_cexp_exp_one_sub hz').const_mul ((1 / 10 : ℝ) : ℂ)
  refine hcmul.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi; dsimp only
  have hpsi : psiKernel tw2Potential 1 tw2Times 0 0 y = 1 - y := by
    rw [tw2Potential_def, psiKernel_expPostSynaptic_one tw2Times 0 0 y, tw2Times_zero]; ring
  rw [hpsi, tw2Kernel_def, expKernel_def]
  simp only [one_div, inv_one, zero_mul, sub_zero]; push_cast; ring

private lemma printedLinearVMFun_tw2_expMode_zero_zero
    {r : ℝ} (hr : r ∈ Set.Ioo (-1 / 2 : ℝ) (-1 / 5))
    (hlam : (r : ℂ) ∈ strip (-(1 / 2 : ℝ)) (1 / 2)) {Φ : Fin 2 → ℂ}
    (hker : (evansDiag tw2Kernel tw2Potential 1 tw2Times -
      evansMatrix tw2Kernel tw2Potential 1 tw2Times (r : ℂ)).mulVec Φ = 0) :
    printedLinearVMFun tw2Kernel tw2Potential 1 tw2Times (expMode Φ hlam) 0 0 =
      ((1 - Real.exp (-4) : ℝ) : ℂ) * (evansMatrix tw2Kernel tw2Potential 1 tw2Times 0 0 0 -
        evansMatrix tw2Kernel tw2Potential 1 tw2Times (r : ℂ) 0 0) * Φ 0 := by
  have hlin0 : linearVMFun tw2Kernel tw2Potential 1 tw2Times (expMode Φ hlam) 0 0 = 0 := by
    rw [← linearVMOp_apply couplingHyp_tw2 zero_lt_one, linearVMOp_expMode]; simp [hker]
  rw [linearVMFun_def, Fin.sum_univ_two] at hlin0; rw [printedLinearVMFun_def, Fin.sum_univ_two]
  simp only [tw2Times_zero, tw2Times_one, sub_self, sub_zero, Real.exp_zero, Complex.ofReal_one,
    one_mul, lt_irrefl (0 : Fin 2), show ¬ ((1 : Fin 2) < 0) by decide, ↓reduceIte,
    zero_add] at hlin0 ⊢
  set I0 : ℂ := ∫ y in Set.Ioi (0 : ℝ),
    ((Real.exp (-(y / 1)) * tw2Kernel y * psiKernel tw2Potential 1 tw2Times 0 0 y : ℝ) : ℂ) *
      (expMode Φ hlam 0 0 - expMode Φ hlam (0 - y) 0)
  set I1 : ℂ := ∫ y in Set.Ioi (4 : ℝ),
    ((Real.exp (-(y / 1)) * tw2Kernel y * psiKernel tw2Potential 1 tw2Times 0 1 y : ℝ) : ℂ) *
      (expMode Φ hlam 0 0 - expMode Φ hlam (0 - y) 1)
  have hI0 : I0 = (evansMatrix tw2Kernel tw2Potential 1 tw2Times 0 0 0 -
      evansMatrix tw2Kernel tw2Potential 1 tw2Times (r : ℂ) 0 0) * Φ 0 := by
    have hcongr : I0 = ∫ y in Set.Ioi (0 : ℝ),
        ((Complex.exp (-(0 + ((1 / 1 : ℝ) : ℂ)) * (y : ℂ)) *
            ((tw2Kernel y * psiKernel tw2Potential 1 tw2Times 0 0 y : ℝ) : ℂ)) * Φ 0 -
          (Complex.exp (-((r : ℂ) + ((1 / 1 : ℝ) : ℂ)) * (y : ℂ)) *
            ((tw2Kernel y * psiKernel tw2Potential 1 tw2Times 0 0 y : ℝ) : ℂ)) * Φ 0) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
      simp only [expMode_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul, zero_sub, Complex.ofReal_neg, div_one, zero_add,
        Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_one, neg_one_mul]
      rw [show Complex.exp (-((r : ℂ) + 1) * (y : ℂ)) =
          Complex.exp (-(y : ℂ)) * Complex.exp ((r : ℂ) * -(y : ℂ)) by
        rw [← Complex.exp_add]; congr 1; ring]; ring
    rw [hcongr, integral_sub
        ((integrableOn_tw2_00_integrand (z := 0) (by norm_num)).mul_const (Φ 0))
        ((integrableOn_tw2_00_integrand (z := (r : ℂ)) (by simp; linarith [hr.1])).mul_const (Φ 0)),
      integral_mul_const, integral_mul_const, evansMatrix_apply, evansMatrix_apply]
    simp [tw2Times_zero, sub_mul]
  have hexp_inv : (Real.exp (-4 : ℝ) : ℂ) * (Real.exp (4 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have hrel : I0 + I1 = ((1 - Real.exp (-4) : ℝ) : ℂ) * I0 := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    refine mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos 4).ne') ?_
    calc (I0 + I1) * (Real.exp (4 : ℝ) : ℂ)
        = (I0 + (Real.exp (4 : ℝ) : ℂ) * I1) + ((Real.exp (4 : ℝ) : ℂ) - 1) * I0 := by ring
      _ = (1 - (Real.exp (-4 : ℝ) : ℂ)) * I0 * (Real.exp (4 : ℝ) : ℂ) := by
            rw [hlin0, zero_add]; linear_combination I0 * hexp_inv
  change I0 + I1 = _; rw [hrel, hI0, mul_assoc]

/-- **Counterexample #3 (Lemma D.1 missing `exp(T_j - T_i)` factor)**:
on `tw2_isTravellingWave`, there exists a root `lam ∈ strip (-(1/2)) (1/2)` of `evansFun`
(`lam.im = 0`, `lam.re ∈ (-1/2, -1/5)`) such that `linearVMOp` annihilates `expMode Φ hlam` for
every `Φ ∈ ker(D - M(lam))`, whereas `printedLinearVMFun` is nonzero at `(0, 0)` for every nonzero
`Φ ∈ ker(D - M(lam))`. -/
theorem erratum_linearVM_missing_expT_counterexample :
    IsTravellingWave tw2Kernel tw2Potential tw2Input 1 tw2Times
        (voltageMapping tw2Kernel tw2Potential tw2Input (twFiringFun 1 tw2Times)) ∧
    ∃ (lam : ℂ) (hlam : lam ∈ strip (-(1 / 2 : ℝ)) (1 / 2)),
      lam.im = 0 ∧ lam.re ∈ Set.Ioo (-1 / 2 : ℝ) (-1 / 5) ∧
      evansFun tw2Kernel tw2Potential 1 tw2Times lam = 0 ∧
      (∃ Φ : Fin 2 → ℂ, Φ ≠ 0 ∧ (evansDiag tw2Kernel tw2Potential 1 tw2Times -
          evansMatrix tw2Kernel tw2Potential 1 tw2Times lam).mulVec Φ = 0) ∧
      (∀ Φ : Fin 2 → ℂ, (evansDiag tw2Kernel tw2Potential 1 tw2Times -
          evansMatrix tw2Kernel tw2Potential 1 tw2Times lam).mulVec Φ = 0 →
        linearVMOp couplingHyp_tw2 zero_lt_one tw2Times (expMode Φ hlam) = 0) ∧
      (∀ Φ : Fin 2 → ℂ, Φ ≠ 0 → (evansDiag tw2Kernel tw2Potential 1 tw2Times -
          evansMatrix tw2Kernel tw2Potential 1 tw2Times lam).mulVec Φ = 0 →
        printedLinearVMFun tw2Kernel tw2Potential 1 tw2Times (expMode Φ hlam) 0 0 ≠ 0) := by
  refine ⟨tw2_isTravellingWave, ?_⟩
  rcases intermediate_value_Ioo' (a := (-1 / 2 : ℝ)) (b := (-1 / 5 : ℝ)) (by norm_num)
      continuousOn_tw2EvansReal ⟨tw2EvansReal_neg_one_fifth_lt_zero, tw2EvansReal_neg_half_gt_zero⟩
    with ⟨r, hr, hr0⟩
  have hlam : (r : ℂ) ∈ strip (-(1 / 2 : ℝ)) (1 / 2) := by
    rw [mem_strip_iff]; simp only [Complex.ofReal_re]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hev0 : evansFun tw2Kernel tw2Potential 1 tw2Times (r : ℂ) = 0 := by
    rw [evansFun_tw2_ofReal (by linarith [hr.1]), hr0, Complex.ofReal_zero]
  rcases twStability_part1 couplingHyp_tw2 zero_lt_one tw2Times hlam hev0 with
    ⟨_, Φ₀, hΦ₀_ne, hΦ₀_ker, _, _⟩
  refine ⟨(r : ℂ), hlam, Complex.ofReal_im r, by simpa using hr, hev0, ⟨Φ₀, hΦ₀_ne, hΦ₀_ker⟩,
    fun Φ hker ↦ ?_, fun Φ hΦ_ne hker ↦ ?_⟩
  · ext x i; rw [linearVMOp_expMode, hker, smul_zero, ExpWeightedMap.zero_apply]
  · rw [printedLinearVMFun_tw2_expMode_zero_zero hr hlam hker]
    have hexp4_lt : Real.exp (-4 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h1 : ((1 - Real.exp (-4) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hr1 : 0 < r + 1 := by linarith [hr.1]
    have hr2_pos : 0 < r + 2 := by linarith [hr.1]
    have h2 : evansMatrix tw2Kernel tw2Potential 1 tw2Times 0 0 0 -
        evansMatrix tw2Kernel tw2Potential 1 tw2Times (r : ℂ) 0 0 ≠ 0 := by
      rw [evansMatrix_tw2_00 (by norm_num), evansMatrix_tw2_00 (by simp; linarith [hr.1])]
      have hr2 : ((r : ℂ) + 2) ≠ 0 := by simpa using (Complex.ofReal_ne_zero.mpr hr2_pos.ne')
      rw [show ((1 / 10 : ℝ) : ℂ) * (((0 : ℂ) + 1) / ((0 : ℂ) + 2) ^ 2) -
          ((1 / 10 : ℝ) : ℂ) * (((r : ℂ) + 1) / ((r : ℂ) + 2) ^ 2) =
          ((r ^ 2 / (40 * (r + 2) ^ 2) : ℝ) : ℂ) by push_cast; field_simp [hr2]; ring]
      exact Complex.ofReal_ne_zero.mpr
        (div_ne_zero (pow_ne_zero 2 (by linarith [hr.2])) (by positivity))
    have h3 : Φ 0 ≠ 0 := fun hΦ0 ↦ by
      have hΦ1_ne : Φ 1 ≠ 0 := fun hΦ1 ↦ hΦ_ne (funext fun i ↦ by fin_cases i <;> assumption)
      have hrow0 := congr_fun hker 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, hΦ0, mul_zero,
        zero_add, Pi.zero_apply] at hrow0
      rw [evansDiag_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
        zero_sub, neg_mul, neg_eq_zero, mul_eq_zero] at hrow0
      have hm01_ne : evansMatrix tw2Kernel tw2Potential 1 tw2Times (r : ℂ) 0 1 ≠ 0 := by
        rw [evansMatrix_tw2_01 (by linarith [hr.1]),
          show ((1 / 10 : ℝ) : ℂ) * (Real.exp (-4 * (r + 1)) : ℂ) *
              (((r : ℂ) + 1) / ((r : ℂ) + 2) ^ 2) =
              (((1 / 10) * Real.exp (-4 * (r + 1)) * ((r + 1) / (r + 2) ^ 2) : ℝ) : ℂ) by
            push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      exact hrow0.elim hm01_ne hΦ1_ne
    exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-! ### Closed-form Mexican-hat Evans function and Counterexample #4 -/

private lemma evansMatrix_mexicanHat_00 {z : ℂ} (hz : -4 < z.re) :
    evansMatrix mexicanHatKernel mexicanHatPotential 1 mexicanHatTimes z 0 0 =
      ((3 / 20 : ℝ) : ℂ) * ((z + 4) / (z + 5) ^ 2) -
        ((2 / 25 : ℝ) : ℂ) * ((z + 3) / (z + 4) ^ 2) := by
  have hm0 : mexicanHatTimes 0 = 0 := by simp [mexicanHatTimes_def]
  rw [evansMatrix_apply, hm0]
  simp only [sub_self, Real.exp_zero, Complex.ofReal_one, lt_self_iff_false, ↓reduceIte, zero_add,
    one_div, inv_one, mul_zero, one_mul]
  have hz4 : 0 < (z + ((4 : ℝ) : ℂ) + 1).re := by simp; linarith
  have hz3 : 0 < (z + ((3 : ℝ) : ℂ) + 1).re := by simp; linarith
  have hcongr : ∫ y in Set.Ioi (0 : ℝ), Complex.exp (-(z + 1) * (y : ℂ)) *
        ((mexicanHatKernel y * psiKernel mexicanHatPotential 1 mexicanHatTimes 0 0 y : ℝ) : ℂ) =
      ∫ y in Set.Ioi (0 : ℝ), (((3 / 20 : ℝ) : ℂ) *
          (Complex.exp (-(z + 1) * (y : ℂ)) * ((Real.exp (-4 * |y|) * (1 - y) : ℝ) : ℂ)) -
        ((2 / 25 : ℝ) : ℂ) *
          (Complex.exp (-(z + 1) * (y : ℂ)) * ((Real.exp (-3 * |y|) * (1 - y) : ℝ) : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hpsi : psiKernel mexicanHatPotential 1 mexicanHatTimes 0 0 y = 1 - y := by
      rw [mexicanHatPotential_def, psiKernel_expPostSynaptic_one mexicanHatTimes 0 0 y, hm0]; ring
    rw [hpsi, mexicanHatKernel_def, expKernel_def]; push_cast; ring
  rw [hcongr, integral_sub ((integrableOn_cexp_exp_one_sub hz4).const_mul _)
      ((integrableOn_cexp_exp_one_sub hz3).const_mul _), integral_const_mul, integral_const_mul,
    integral_Ioi_cexp_exp_one_sub hz4, integral_Ioi_cexp_exp_one_sub hz3]; push_cast; ring_nf

/-- Exact rational closed form of `evansFun` for `mexicanHat_tw1_isTravellingWave` across
`strip (-(29 / 10)) (29 / 10)`. -/
theorem evansFun_mexicanHat_eq {z : ℂ} (hz : z ∈ strip (-(29 / 10 : ℝ)) (29 / 10)) :
    evansFun mexicanHatKernel mexicanHatPotential 1 mexicanHatTimes z =
      (1 / 1000 : ℂ) * z * (9 * z ^ 3 + 92 * z ^ 2 + 329 * z + 440) /
        ((z + 5) ^ 2 * (z + 4) ^ 2) := by
  rw [mem_strip_iff] at hz
  rw [evansFun_def, Matrix.det_fin_one, Matrix.sub_apply, evansDiag_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Fin.sum_univ_one,
    evansMatrix_mexicanHat_00 (by norm_num), evansMatrix_mexicanHat_00 (by linarith [hz.1])]
  have hz5 : z + 5 ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0; simp at hre; linarith [hz.1]
  have hz4 : z + 4 ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0; simp at hre; linarith [hz.1]
  push_cast; field_simp [hz5, hz4]; ring

/-- **Counterexample #4 (Lemma D.4 Part 3 vs Definition D.3 for non-real roots)**:
on `mexicanHat_tw1_isTravellingWave`, there exist a complex root `lam ∈ strip (-(29 / 10)) 0` of
`evansFun` (`lam.re < 0`, `lam.im ≠ 0`) and a nonzero `Φ ∈ ker(D - M(lam))` such that
`realExpMode Φ hlam_strip ∈ ker(linearVMOp)` satisfies neither `IsLinearlyStableTo` nor
`IsAsymptoticallyLinearlyStableTo`. -/
theorem erratum_stability_phase_counterexample :
    IsTravellingWave mexicanHatKernel mexicanHatPotential mexicanHatInput 1 mexicanHatTimes
        (voltageMapping mexicanHatKernel mexicanHatPotential mexicanHatInput
          (twFiringFun 1 mexicanHatTimes)) ∧
    ∃ (lam : ℂ) (hlam : lam ∈ strip (-(29 / 10 : ℝ)) 0) (Φ : Fin 1 → ℂ),
      let hlam_strip := mem_strip_of_mem_strip_zero (by norm_num : (0 : ℝ) ≤ 29 / 10) hlam
      lam.re < 0 ∧ lam.im ≠ 0 ∧ Φ ≠ 0 ∧
      (evansDiag mexicanHatKernel mexicanHatPotential 1 mexicanHatTimes -
        evansMatrix mexicanHatKernel mexicanHatPotential 1 mexicanHatTimes lam).mulVec Φ = 0 ∧
      evansFun mexicanHatKernel mexicanHatPotential 1 mexicanHatTimes lam = 0 ∧
      linearVMOp couplingHyp_mexicanHat zero_lt_one mexicanHatTimes
        (realExpMode Φ hlam_strip) = 0 ∧
      ¬ IsLinearlyStableTo couplingHyp_mexicanHat zero_lt_one mexicanHatTimes
        (realExpMode Φ hlam_strip) ∧
      ¬ IsAsymptoticallyLinearlyStableTo couplingHyp_mexicanHat zero_lt_one mexicanHatTimes
        (realExpMode Φ hlam_strip) := by
  refine ⟨mexicanHat_tw1_isTravellingWave, ?_⟩
  let q : ℝ → ℝ := fun r ↦ 9 * r ^ 3 + 92 * r ^ 2 + 329 * r + 440
  rcases intermediate_value_Ioo (a := (-5 : ℝ)) (b := (-9 / 2 : ℝ)) (by norm_num)
      (by fun_prop : Continuous q).continuousOn (by dsimp only [q]; norm_num : (0 : ℝ) ∈ _)
    with ⟨r, hr, hqr⟩
  dsimp only [q] at hqr; let μ : ℝ := -(92 + 9 * r) / 18
  have hdisc_pos : 0 < 243 * r ^ 2 + 1656 * r + 3380 := by linarith [sq_nonneg (27 * r + 92)]
  let ω : ℝ := Real.sqrt (243 * r ^ 2 + 1656 * r + 3380) / 18
  have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr hdisc_pos) (by norm_num)
  let lam : ℂ := ⟨μ, ω⟩
  have hμ_lt : μ < 0 := by dsimp only [μ]; linarith [hr.1]
  have hlam : lam ∈ strip (-(29 / 10 : ℝ)) 0 := by
    rw [mem_strip_iff]; exact ⟨by simp only [lam, μ]; linarith [hr.2], hμ_lt.le⟩
  let hlam_strip : lam ∈ strip (-(29 / 10 : ℝ)) (29 / 10) :=
    mem_strip_of_mem_strip_zero (by norm_num : (0 : ℝ) ≤ 29 / 10) hlam
  have hquad_lam : 9 * lam ^ 2 + (92 + 9 * (r : ℂ)) * lam +
      (9 * (r : ℂ) ^ 2 + 92 * (r : ℂ) + 329) = 0 := by
    have hsq_ω : ω ^ 2 = (243 * r ^ 2 + 1656 * r + 3380) / 324 := by
      dsimp only [ω]; rw [div_pow, Real.sq_sqrt hdisc_pos.le]; norm_num
    apply Complex.ext
    · simp only [lam, pow_two, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.add_im]
      dsimp only [μ]; linear_combination -9 * hsq_ω
    · simp only [lam, pow_two, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_im, Complex.add_re]
      dsimp only [μ]; ring
  have hcubic_lam : 9 * lam ^ 3 + 92 * lam ^ 2 + 329 * lam + 440 = 0 := by
    linear_combination (lam - (r : ℂ)) * hquad_lam +
      (by exact_mod_cast hqr : (9 * (r : ℂ) ^ 3 + 92 * (r : ℂ) ^ 2 + 329 * (r : ℂ) + 440 : ℂ) = 0)
  have hev_lam : evansFun mexicanHatKernel mexicanHatPotential 1 mexicanHatTimes lam = 0 := by
    rw [evansFun_mexicanHat_eq hlam_strip, hcubic_lam, mul_zero, zero_div]
  let Φ : Fin 1 → ℂ := ![Complex.I]
  have hΦ_ne : Φ ≠ 0 := fun h0 ↦ Complex.I_ne_zero (by simpa [Φ] using congr_fun h0 0)
  have hker : (evansDiag mexicanHatKernel mexicanHatPotential 1 mexicanHatTimes -
      evansMatrix mexicanHatKernel mexicanHatPotential 1 mexicanHatTimes lam).mulVec Φ = 0 := by
    have hdet := hev_lam; rw [evansFun_def, Matrix.det_fin_one] at hdet; ext i
    rw [Subsingleton.elim i 0, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hdet, zero_mul]; rfl
  have hLφ := (realExpMode_bound_and_tendsto couplingHyp_mexicanHat zero_lt_one (by omega)
      mexicanHatTimes hlam hμ_lt hker).1
  have hnot_stable : ¬ IsLinearlyStableTo couplingHyp_mexicanHat zero_lt_one mexicanHatTimes
      (realExpMode Φ hlam_strip) := by
    rw [isLinearlyStableTo_iff]; rintro ⟨_, hstab⟩
    have hm0 : mexicanHatTimes 0 = 0 := by simp [mexicanHatTimes_def]
    let xstar : ℝ := Real.pi / (2 * ω)
    have hxstar_pos : 0 < xstar := div_pos Real.pi_pos (by positivity)
    let ε₀ : ℝ := 2 * Real.exp (μ * xstar)
    have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
    rcases hstab ε₀ hε₀_pos with ⟨δ, hδ_pos, hδ⟩
    have hinit0 : ‖realExpMode Φ hlam_strip (-1 * mexicanHatTimes 0) 0‖ = 0 := by
      rw [hm0, mul_zero, realExpMode_eq_two_re]; simp [Φ]
    have hlt_xstar := hδ 0 (by rw [hinit0]; exact hδ_pos) xstar
      (by rw [hm0, mul_zero]; exact hxstar_pos)
    have hnorm_xstar : ‖realExpMode Φ hlam_strip xstar 0‖ = ε₀ := by
      rw [realExpMode_eq_two_re]
      have hlam_mul : lam * (xstar : ℂ) = ((μ * xstar : ℝ) : ℂ) +
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext; · simp [lam]
        · simp only [lam, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
            Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add]
          dsimp only [xstar]; field_simp [hω_pos.ne']
      have hexp_i : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
      have hprod : Φ 0 * Complex.exp (lam * (xstar : ℂ)) = -((Real.exp (μ * xstar) : ℝ) : ℂ) := by
        rw [hlam_mul, Complex.exp_add, hexp_i, ← Complex.ofReal_exp, show Φ 0 = Complex.I from rfl,
          ← mul_assoc, mul_comm Complex.I (Real.exp (μ * xstar) : ℂ), mul_assoc, Complex.I_mul_I]
        ring
      rw [hprod, Complex.neg_re, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
        show 2 * -Real.exp (μ * xstar) = -ε₀ by dsimp only [ε₀]; ring, abs_neg, abs_of_pos hε₀_pos]
    exact lt_irrefl ε₀ (hnorm_xstar ▸ hlt_xstar)
  exact ⟨lam, hlam, Φ, hμ_lt, hω_pos.ne', hΦ_ne, hker, hev_lam, hLφ, hnot_stable,
    fun ha ↦ hnot_stable ((isAsymptoticallyLinearlyStableTo_iff _ _ _ _).mp ha).1⟩

/-! ### Unbounded `C_η` perturbation counterexample for Lemma D.1 Part 2 (`O(ε^2)`) -/

private lemma synapticResponse_tw1Potential_eq (a : ℝ) :
    synapticResponse tw1Potential a = max a 0 * Real.exp (-a) := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha, tw1Potential_def, synapticResponse_of_nonneg _ ha]
    have hcongr : ∀ s : ℝ, Real.exp s * expPostSynaptic 1 s = 1 := fun s ↦ by
      rw [expPostSynaptic_def, neg_one_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp [hcongr]; ring
  · have hle : a ≤ 0 := (not_le.mp ha).le
    rw [max_eq_right hle, zero_mul, synapticResponse_of_nonpos _ hle]

private lemma synapticResponse_tw1Potential_nonneg (a : ℝ) :
    0 ≤ synapticResponse tw1Potential a := by
  rw [synapticResponse_tw1Potential_eq]; positivity

private lemma synapticResponse_tw1Potential_le_one (a : ℝ) :
    synapticResponse tw1Potential a ≤ 1 := by
  rw [synapticResponse_tw1Potential_eq]
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
    have hle : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    calc a * Real.exp (-a) ≤ Real.exp a * Real.exp (-a) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos (-a)).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · rw [max_eq_right (not_le.mp ha).le, zero_mul]; exact zero_le_one

private lemma integrable_tw1_synaptic {u : ℝ → ℝ} (hu : Continuous u) (t : ℝ) :
    Integrable (fun y : ℝ ↦
      tw1Kernel (0 - y) * synapticResponse tw1Potential (t - u y)) volume := by
  have hcont : Continuous (fun y : ℝ ↦
      tw1Kernel (0 - y) * synapticResponse tw1Potential (t - u y)) := by
    have hg : Continuous (synapticResponse tw1Potential) := by
      simp only [funext synapticResponse_tw1Potential_eq]
      exact (continuous_id.max continuous_const).mul (Real.continuous_exp.comp continuous_neg)
    exact (couplingHyp_tw1.w_cont.comp (continuous_const.sub continuous_id)).mul
      (hg.comp (continuous_const.sub hu))
  refine (couplingHyp_tw1.w_abs_integrable.comp_sub_left 0).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (synapticResponse_tw1Potential_nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (synapticResponse_tw1Potential_le_one _)

/-- **Counterexample #4 (Lemma D.1 Part 2 unbounded perturbation fails `O(ε²)`)**:
on `tw1_isTravellingWave` (`w(x) = (1/5) exp(-|x|)`, `p(t) = exp(-t)`, `I = 19/20`, `c = 1`,
`T = ![0]`, satisfying `CouplingHyp` with `η = 3/4`), there exists an unbounded perturbation
`φ ∈ ExpWeightedMap (3 / 4) (Fin 1 → ℝ)` (`φ(y) = (-exp((3 / 4) * y))`) such that the
second-order linearisation remainder at `(x, i) = (0, 0)` is not `O(ε²)` as `ε → 0`. -/
theorem erratum_linearVM_unbounded_not_isBigO_sq :
    IsTravellingWave tw1Kernel tw1Potential tw1Input 1 tw1Times
        (voltageMapping tw1Kernel tw1Potential tw1Input (twFiringFun 1 tw1Times)) ∧
    CouplingHyp tw1Kernel tw1Potential (3 / 4) ∧
    ∃ φ : ExpWeightedMap (3 / 4 : ℝ) (Fin 1 → ℝ),
      ¬ ((fun ε : ℝ ↦
        voltageMapping tw1Kernel tw1Potential tw1Input
            (fun y j ↦ twFiringFun 1 tw1Times y j + ε * φ y j)
            (0, twFiringFun 1 tw1Times 0 0 + ε * φ 0 0) -
        voltageMapping tw1Kernel tw1Potential tw1Input (twFiringFun 1 tw1Times)
            (0, twFiringFun 1 tw1Times 0 0) -
        ε * linearVMFunReal tw1Kernel tw1Potential 1 tw1Times φ 0 0)
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2)) := by
  have h34 : CouplingHyp tw1Kernel tw1Potential (3 / 4) := by
    rw [tw1Kernel_def, tw1Potential_def]
    exact couplingHyp_expKernel_expPostSynaptic
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨tw1_isTravellingWave, h34, ?_⟩
  let φ : ExpWeightedMap (3 / 4 : ℝ) (Fin 1 → ℝ) :=
    ExpWeightedMap.mkOfBound (fun y _ ↦ -Real.exp ((3 / 4) * y))
      (continuous_pi fun _ ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg)
      1 (fun y ↦ by
        have hn : ‖(fun _ : Fin 1 ↦ -Real.exp ((3 / 4) * y))‖ ≤ Real.exp ((3 / 4) * y) :=
          (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun _ ↦ by
            rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(3 / 4) * |y|) * ‖(fun _ : Fin 1 ↦ -Real.exp ((3 / 4) * y))‖
            ≤ Real.exp (-(3 / 4) * |y|) * Real.exp ((3 / 4) * y) :=
              mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
          _ = Real.exp ((3 / 4) * (y - |y|)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith [le_abs_self y])
          _ = 1 := Real.exp_zero)
  let φ_bdd : ExpWeightedMap (3 / 4 : ℝ) (Fin 1 → ℝ) :=
    ExpWeightedMap.mkOfBound (fun y _ ↦ -Real.exp ((3 / 4) * min y 0))
      (continuous_pi fun _ ↦
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.min continuous_const))).neg)
      1 (fun y ↦ by
        have hn : ‖(fun _ : Fin 1 ↦ -Real.exp ((3 / 4) * min y 0))‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by
            rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (by linarith [min_le_right y 0])
        have he : Real.exp (-(3 / 4) * |y|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg y])
        nlinarith [norm_nonneg (fun _ : Fin 1 ↦ -Real.exp ((3 / 4) * min y 0)),
          Real.exp_pos (-(3 / 4) * |y|)])
  refine ⟨φ, fun hO ↦ ?_⟩
  have hφ_apply : ∀ y : ℝ, φ y 0 = -Real.exp ((3 / 4) * y) := fun y ↦ by
    dsimp only [φ]; rw [ExpWeightedMap.mkOfBound_apply]
  have hφb_apply : ∀ y : ℝ, φ_bdd y 0 = -Real.exp ((3 / 4) * min y 0) := fun y ↦ by
    dsimp only [φ_bdd]; rw [ExpWeightedMap.mkOfBound_apply]
  have hbdd : ∃ M : ℝ, ∀ y : ℝ, ‖φ_bdd y‖ ≤ M :=
    ⟨1, fun y ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      rw [Subsingleton.elim i 0, hφb_apply, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [min_le_right y 0])⟩
  have hO_bdd := voltageMapping_perturb_isBigO_sq_of_bounded (I := tw1Input) (T := tw1Times)
    h34 zero_lt_one (fun i j hij ↦ (lt_irrefl i (Subsingleton.elim i j ▸ hij)).elim)
    φ_bdd hbdd 0 0
  have hlin_eq : linearVMFunReal tw1Kernel tw1Potential 1 tw1Times φ 0 0 =
      linearVMFunReal tw1Kernel tw1Potential 1 tw1Times φ_bdd 0 0 := by
    rw [linearVMFunReal_def, linearVMFunReal_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [lt_irrefl, ↓reduceIte, zero_add, tw1Times_def, Matrix.cons_val_zero, sub_self,
      mul_zero, Real.exp_zero, one_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 - y ≤ 0 := by linarith [Set.mem_Ioi.mp hy]
    rw [hφ_apply, hφ_apply, hφb_apply, hφb_apply, min_eq_left le_rfl, min_eq_left hy0]
  have hdiff_eq : ∀ ε : ℝ,
      (voltageMapping tw1Kernel tw1Potential tw1Input
            (fun y j ↦ twFiringFun 1 tw1Times y j + ε * φ y j)
            (0, twFiringFun 1 tw1Times 0 0 + ε * φ 0 0) -
        voltageMapping tw1Kernel tw1Potential tw1Input (twFiringFun 1 tw1Times)
            (0, twFiringFun 1 tw1Times 0 0) -
        ε * linearVMFunReal tw1Kernel tw1Potential 1 tw1Times φ 0 0) -
      (voltageMapping tw1Kernel tw1Potential tw1Input
            (fun y j ↦ twFiringFun 1 tw1Times y j + ε * φ_bdd y j)
            (0, twFiringFun 1 tw1Times 0 0 + ε * φ_bdd 0 0) -
        voltageMapping tw1Kernel tw1Potential tw1Input (twFiringFun 1 tw1Times)
            (0, twFiringFun 1 tw1Times 0 0) -
        ε * linearVMFunReal tw1Kernel tw1Potential 1 tw1Times φ_bdd 0 0) =
      ∫ y in Set.Ioi (0 : ℝ), (1 / 5 : ℝ) * Real.exp (-y) *
        synapticResponse tw1Potential (-y + ε * (Real.exp ((3 / 4) * y) - 1)) := fun ε ↦ by
    have hreset : ∀ u : ℝ → ℝ, resetOp u (0, u 0) = 0 := fun u ↦ by
      rw [resetOp_def, sub_self, heaviside_zero, mul_zero]
    have htw0 : ∀ y : ℝ, twFiringFun 1 tw1Times y 0 = y := fun y ↦ by
      rw [twFiringFun_def, tw1Times_def]; simp
    have hu1 : Continuous (fun y : ℝ ↦ twFiringFun 1 tw1Times y 0 + ε * φ y 0) :=
      ((continuous_apply 0).comp (continuous_twFiringFun 1 tw1Times)).add
        (continuous_const.mul ((continuous_apply 0).comp (map_continuous φ)))
    have hu2 : Continuous (fun y : ℝ ↦ twFiringFun 1 tw1Times y 0 + ε * φ_bdd y 0) :=
      ((continuous_apply 0).comp (continuous_twFiringFun 1 tw1Times)).add
        (continuous_const.mul ((continuous_apply 0).comp (map_continuous φ_bdd)))
    rw [hlin_eq, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      voltageMapping_def, voltageMapping_def, Fin.sum_univ_one, Fin.sum_univ_one,
      hreset, hreset, add_zero, add_zero, add_sub_add_left_eq_sub,
      synapticOp_eq_integral_synapticResponse couplingHyp_tw1 hu1,
      synapticOp_eq_integral_synapticResponse couplingHyp_tw1 hu2,
      ← integral_sub (integrable_tw1_synaptic hu1 _) (integrable_tw1_synaptic hu2 _),
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy), tw1Kernel_def, expKernel_def, zero_sub,
        abs_neg, abs_of_pos hy, htw0, htw0, hφ_apply, hφ_apply, hφb_apply, hφb_apply,
        min_eq_right le_rfl, min_eq_right hy.le]
      have harg2 :
          (0 + ε * -Real.exp ((3 / 4) * 0)) - (y + ε * -Real.exp ((3 / 4) * 0)) = -y := by
        ring
      rw [harg2, synapticResponse_of_nonpos tw1Potential (a := -y) (by linarith)]
      simp only [neg_one_mul, zero_mul, mul_zero, sub_zero, Real.exp_zero]
      congr 2; ring
    · have hle : y ≤ 0 := not_lt.mp hy
      rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hy),
        hφ_apply, hφ_apply, hφb_apply, hφb_apply, min_eq_left le_rfl, min_eq_left hle, sub_self]
  have hO_tail : (fun ε : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), (1 / 5 : ℝ) * Real.exp (-y) *
      synapticResponse tw1Potential (-y + ε * (Real.exp ((3 / 4) * y) - 1)))
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
    have hsub := hO.sub hO_bdd
    refine hsub.congr' (Filter.Eventually.of_forall fun ε ↦ hdiff_eq ε) Filter.EventuallyEq.rfl
  rw [Asymptotics.isBigO_iff] at hO_tail
  rcases hO_tail with ⟨C, hC⟩
  rw [Metric.eventually_nhds_iff] at hC
  rcases hC with ⟨r, hr_pos, hr⟩
  set C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hC_le : C ≤ C' := le_max_left C 0
  set u : ℝ := max 10 (max (8 / r) (16000 * (C' + 1) * Real.exp 5))
  have hu8 : 10 ≤ u := le_max_left _ _
  have hu_pos : 0 < u := by linarith
  have hu_r : 8 / r ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have hu_C : 16000 * (C' + 1) * Real.exp 5 ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  set ε : ℝ := (u + 2) * Real.exp (-(3 / 4) * u)
  have hε_pos : 0 < ε := by positivity
  have hpow2 : ((3 / 4) * u) ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp ((3 / 4) * u) :=
    Real.pow_div_factorial_le_exp ((3 / 4) * u) (by positivity) 2
  have hexp34_ge : 9 * u ^ 2 / 32 ≤ Real.exp ((3 / 4) * u) := by
    norm_num [Nat.factorial] at hpow2; linarith
  have hε_lt_half : ε < 1 / 2 := by
    have hden : 2 * (u + 2) < Real.exp ((3 / 4) * u) := by nlinarith
    have hmul := mul_lt_mul_of_pos_right hden (Real.exp_pos (-(3 / 4) * u))
    rw [mul_assoc, ← Real.exp_add,
      show (3 / 4) * u + -(3 / 4) * u = 0 by ring, Real.exp_zero] at hmul
    dsimp only [ε]; linarith
  have hε_lt_r : |ε| < r := by
    rw [abs_of_pos hε_pos]
    have hbound : (u + 2) * 32 < 9 * u ^ 2 * r := by
      have hru : 8 ≤ u * r := (div_le_iff₀ hr_pos).mp hu_r
      nlinarith
    have hlt : u + 2 < r * Real.exp ((3 / 4) * u) := by
      linarith [mul_le_mul_of_nonneg_right hexp34_ge hr_pos.le]
    have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-(3 / 4) * u))
    rw [mul_assoc, ← Real.exp_add, show (3 / 4) * u + -(3 / 4) * u = 0 by ring, Real.exp_zero,
      mul_one] at hmul
    exact hmul
  have hupper : (∫ y in Set.Ioi (0 : ℝ), (1 / 5 : ℝ) * Real.exp (-y) *
      synapticResponse tw1Potential (-y + ε * (Real.exp ((3 / 4) * y) - 1))) ≤ C' * ε ^ 2 := by
    have hdist : dist ε 0 < r := by rwa [Real.dist_eq, sub_zero]
    have hle := hr hdist
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)] at hle
    exact (le_abs_self _).trans (hle.trans (mul_le_mul_of_nonneg_right hC_le (sq_nonneg ε)))
  set δ : ℝ := 1 / (u + 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 10 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set f : ℝ → ℝ := fun y ↦ (1 / 5 : ℝ) * Real.exp (-y) *
    synapticResponse tw1Potential (-y + ε * (Real.exp ((3 / 4) * y) - 1))
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
    have hf_cont : Continuous f := by
      have hg : Continuous (synapticResponse tw1Potential) := by
        simp only [funext synapticResponse_tw1Potential_eq]
        exact (continuous_id.max continuous_const).mul (Real.continuous_exp.comp continuous_neg)
      dsimp only [f]
      exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul
        (hg.comp (continuous_neg.add (continuous_const.mul
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const))))
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (1 / 5)).mono'
      hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5),
      abs_of_pos (Real.exp_pos (-y)), abs_of_nonneg (synapticResponse_tw1Potential_nonneg _),
      neg_one_mul]
    exact mul_le_of_le_one_right (by positivity) (synapticResponse_tw1Potential_le_one _)
  have hsub_Ioc : Set.Ioc u (u + δ) ⊆ Set.Ioi (0 : ℝ) := fun y hy ↦
    Set.mem_Ioi.mpr (lt_trans hu_pos hy.1)
  have hlower_sub : ∫ y in Set.Ioc u (u + δ), f y ≤ ∫ y in Set.Ioi (0 : ℝ), f y :=
    setIntegral_mono_set hf_int
      (Filter.Eventually.of_forall fun y ↦
        mul_nonneg (by positivity) (synapticResponse_tw1Potential_nonneg _))
      (Filter.Eventually.of_forall hsub_Ioc)
  have hpt_lower : ∀ y ∈ Set.Ioc u (u + δ),
      (1 / 5 : ℝ) * Real.exp (-5) * Real.exp (-u) ≤ f y := fun y ⟨hy1, hy2⟩ ↦ by
    set s : ℝ := -y + ε * (Real.exp ((3 / 4) * y) - 1)
    have hs_ge : 1 ≤ s := by
      have hexp_ge : Real.exp ((3 / 4) * u) ≤ Real.exp ((3 / 4) * y) :=
        Real.exp_le_exp.mpr (by linarith)
      have hprod : u + 2 ≤ ε * Real.exp ((3 / 4) * y) := by
        calc u + 2 = ε * Real.exp ((3 / 4) * u) := by
              dsimp only [ε]; rw [mul_assoc, ← Real.exp_add,
                show -(3 / 4) * u + (3 / 4) * u = 0 by ring, Real.exp_zero, mul_one]
          _ ≤ ε * Real.exp ((3 / 4) * y) := mul_le_mul_of_nonneg_left hexp_ge hε_pos.le
      dsimp only [s]; linarith
    have hs_le : s ≤ 4 := by
      set t : ℝ := (3 / 4) * (y - u)
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have ht_le : t ≤ 3 / (4 * (u + 2)) := by
        dsimp only [t]
        calc (3 / 4 : ℝ) * (y - u) ≤ (3 / 4) * (1 / (u + 2)) := by linarith
          _ = 3 / (4 * (u + 2)) := by rw [div_mul_div_comm, mul_one]
      have ht_half : t ≤ 1 / 2 := ht_le.trans (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
      have hexp_t : Real.exp t ≤ 1 + 2 * t := by
        have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
        have h2 : (1 : ℝ) ≤ (1 - t) * (1 + 2 * t) := by nlinarith
        have h3 : (1 : ℝ) ≤ Real.exp (-t) * (1 + 2 * t) :=
          h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
        have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos t).le
        rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h4
        exact h4
      have hprod_le : ε * Real.exp ((3 / 4) * y) ≤ u + 7 / 2 := by
        have heq : ε * Real.exp ((3 / 4) * y) = (u + 2) * Real.exp t := by
          dsimp only [ε, t]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [heq]
        calc (u + 2) * Real.exp t ≤ (u + 2) * (1 + 2 * t) :=
              mul_le_mul_of_nonneg_left hexp_t (by positivity)
          _ ≤ (u + 2) * (1 + 2 * (3 / (4 * (u + 2)))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = u + 7 / 2 := by field_simp [show u + 2 ≠ 0 by linarith]; ring
      dsimp only [s]; linarith
    have hg_ge : Real.exp (-4) ≤ synapticResponse tw1Potential s := by
      rw [synapticResponse_tw1Potential_eq, max_eq_left (by linarith)]
      have he4 : Real.exp (-4) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [Real.exp_pos (-4 : ℝ), Real.exp_pos (-s)]
    have hexp_y : Real.exp (-1) * Real.exp (-u) ≤ Real.exp (-y) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    dsimp only [f]
    calc (1 / 5 : ℝ) * Real.exp (-5) * Real.exp (-u)
        = (1 / 5 : ℝ) * (Real.exp (-1) * Real.exp (-u)) * Real.exp (-4) := by
          rw [show Real.exp (-5 : ℝ) = Real.exp (-1) * Real.exp (-4) by
            rw [← Real.exp_add]; norm_num]; ring
      _ ≤ (1 / 5 : ℝ) * Real.exp (-y) * synapticResponse tw1Potential s := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_y (by norm_num)) hg_ge
            (Real.exp_pos _).le (by positivity)
  have hlower : (1 / 5 : ℝ) * Real.exp (-5) * Real.exp (-u) / (u + 2) ≤
      ∫ y in Set.Ioi (0 : ℝ), f y := by
    have hmono : ∫ _ in Set.Ioc u (u + δ), ((1 / 5 : ℝ) * Real.exp (-5) * Real.exp (-u)) ≤
        ∫ y in Set.Ioc u (u + δ), f y :=
      setIntegral_mono_on (integrableOn_const (by simp)) (hf_int.mono_set hsub_Ioc)
        measurableSet_Ioc hpt_lower
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), add_sub_cancel_left] at hmono
    calc (1 / 5 : ℝ) * Real.exp (-5) * Real.exp (-u) / (u + 2)
        = δ * ((1 / 5 : ℝ) * Real.exp (-5) * Real.exp (-u)) := by dsimp only [δ]; ring
      _ ≤ ∫ y in Set.Ioi (0 : ℝ), f y := hmono.trans hlower_sub
  have hpow4 : ((1 / 2) * u) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp ((1 / 2) * u) :=
    Real.pow_div_factorial_le_exp ((1 / 2) * u) (by positivity) 4
  have hexp12_ge : u ^ 4 / 384 ≤ Real.exp ((1 / 2) * u) := by
    norm_num [Nat.factorial] at hpow4; linarith
  have hstrict : C' * (u + 2) ^ 3 < (1 / 5 : ℝ) * Real.exp (-5) * Real.exp ((1 / 2) * u) := by
    have hu_cube : (u + 2) ^ 3 ≤ 8 * u ^ 3 := by nlinarith
    have hmul1 : C' * (u + 2) ^ 3 ≤ 8 * C' * u ^ 3 := by nlinarith
    have hmul2 : 8 * C' * u ^ 3 < (1 / 5 : ℝ) * Real.exp (-5) * (u ^ 4 / 384) := by
      have he5_mul : Real.exp (-5 : ℝ) * Real.exp 5 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h1 : 1920 * (8 * C') < Real.exp (-5) * u := by
        have hstep : 16000 * (C' + 1) ≤ Real.exp (-5) * u := by
          have := mul_le_mul_of_nonneg_left hu_C (Real.exp_pos (-5 : ℝ)).le
          linarith [show Real.exp (-5) * (16000 * (C' + 1) * Real.exp 5) = 16000 * (C' + 1) by
            linear_combination (16000 * (C' + 1)) * he5_mul]
        linarith
      nlinarith [pow_pos hu_pos 3]
    have hmul3 : (1 / 5 : ℝ) * Real.exp (-5) * (u ^ 4 / 384) ≤
        (1 / 5 : ℝ) * Real.exp (-5) * Real.exp ((1 / 2) * u) :=
      mul_le_mul_of_nonneg_left hexp12_ge (by positivity)
    linarith
  have hcontra : C' * ε ^ 2 < (1 / 5 : ℝ) * Real.exp (-5) * Real.exp (-u) / (u + 2) := by
    have hscale := mul_lt_mul_of_pos_right hstrict
      (div_pos (Real.exp_pos (-(3 / 2) * u)) (by positivity : 0 < u + 2))
    have hlhs : C' * (u + 2) ^ 3 * (Real.exp (-(3 / 2) * u) / (u + 2)) = C' * ε ^ 2 := by
      dsimp only [ε]
      rw [mul_pow, ← Real.exp_nat_mul,
        show (2 : ℕ) * (-(3 / 4) * u) = -(3 / 2) * u by push_cast; ring]
      field_simp [show u + 2 ≠ 0 by linarith]
    have hrhs : (1 / 5 : ℝ) * Real.exp (-5) * Real.exp ((1 / 2) * u) *
        (Real.exp (-(3 / 2) * u) / (u + 2)) =
        (1 / 5 : ℝ) * Real.exp (-5) * Real.exp (-u) / (u + 2) := by
      rw [mul_div_assoc', mul_assoc ((1 / 5 : ℝ) * Real.exp (-5)), ← Real.exp_add,
        show (1 / 2) * u + -(3 / 2) * u = -u by ring]
    rwa [hlhs, hrhs] at hscale
  linarith

end Papers.arxiv_2009_07960
