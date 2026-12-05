module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin-Wei Huang, Ricky T. Q. Chen, Christos
   Tsirigotis, Aaron Courville, "Convex Potential Flows: Universal Probability Distributions
   with Optimal Transport and Convex Optimization", arXiv:2012.05942 (v1),
   https://arxiv.org/abs/2012.05942. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2012_05942.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Softplus-Type Activations from Mean-Zero Probability Densities (`arXiv:2012.05942v1`)

Complete formalization of Appendix A (`appendix/softplus.tex`) of `arXiv:2012.05942v1` under
standard Lean axioms: mean-zero probability densities, ReLU convolution representations,
cumulative distribution function integrals, softplus-type verification, higher-order regularity
and sharpness, and the closed-form Logistic, Laplace, and Gaussian softplus families.

## Main declarations

- `Papers.arxiv_2012_05942.IsMeanZeroPdf`: predicate characterizing a Lebesgue probability
  density `p : ℝ → ℝ` with finite vanishing first moment (`0 ≤ p`, `Integrable p`, `∫ p = 1`,
  `Integrable (y ↦ y * p y)`, and `∫ y, y * p y = 0`), bridged to `Measure.withDensity`.
- `Papers.arxiv_2012_05942.softplusConv` and `Papers.arxiv_2012_05942.densityCdf`:
  convolution `s(x) = ∫ y, Real.relu (x - y) * p y` (bridged unconditionally to
  `MeasureTheory.convolution`) and distribution function `F_p(x) = ∫ y in Iic x, p y` (bridged to
  `ProbabilityTheory.cdf`).
- `Papers.arxiv_2012_05942.tendsto_mul_densityCdf_atBot`,
  `Papers.arxiv_2012_05942.softplusConv_eq_mul_densityCdf_add_integral_Ioi`,
  `Papers.arxiv_2012_05942.softplusConv_eq_integral_Iic_densityCdf`,
  `Papers.arxiv_2012_05942.hasDerivAt_softplusConv`, and
  `Papers.arxiv_2012_05942.isSoftplusType_softplusConv`: full chain of reasoning showing that
  every mean-zero probability density `p` produces a `C^1` softplus-type activation
  `s(x) = ∫_{-∞}^x F_p(y) dy`.
- `Papers.arxiv_2012_05942.contDiff_two_softplusConv`,
  `Papers.arxiv_2012_05942.differentiable_deriv_softplusConv`, and
  `Papers.arxiv_2012_05942.uniformSymPdf`: sharp twice-differentiability under `Continuous p`
  paired with a discontinuous mean-zero uniform density counterexample on `[-1, 1]` whose ReLU
  convolution fails twice differentiability at `x = 1`.
- `Papers.arxiv_2012_05942.logisticPdf`, `Papers.arxiv_2012_05942.laplacePdf`, and
  `Papers.arxiv_2012_05942.gaussianPdf`: closed-form softplus convolutions and regularity for
  the Logistic, Laplace, and Gaussian densities.

## Source correspondence

- `appendix/softplus.tex`, Proposition 1 & proof (`eq:softplus_first`, `eq:softplus_second`,
  lines 19–61): `IsMeanZeroPdf`, `softplusConv`, `densityCdf`, `tendsto_mul_densityCdf_atBot`,
  `tendsto_mul_one_sub_densityCdf_atTop`, `softplusConv_eq_integral_max`,
  `softplusConv_eq_mul_densityCdf_add_integral_Ioi`, `hasDerivAt_softplusConv`,
  `softplusConv_eq_integral_Iic_densityCdf`, `integral_Iic_densityCdf_eq_mul_add_integral_Ioi`,
  `isSoftplusType_softplusConv`, `contDiff_two_softplusConv`,
  `differentiable_deriv_softplusConv`.
- `appendix/softplus.tex`, Table 1 (`tab:softplus`, lines 64–84): `logisticPdf`,
  `softplusConv_logisticPdf`, `laplacePdf`, `softplusConv_laplacePdf`, `gaussianPdf`,
  `softplusConv_gaussianPdf_eq_erf`, `softplusConv_gaussianPdf_eq_intervalIntegral`.

## Formalization Notes

In `appendix/softplus.tex`, Proposition 1 (lines 19–23, 48) states for an arbitrary probability
density function `p` of a mean-zero random variable that `s := p * r` is "at least twice
differentiable", arguing on line 48 that "Twice differentiability follows from the
differentiability of `F_p`." All softplus-type conclusions (`IsSoftplusType (softplusConv p)`,
`s(x) = ∫_{-∞}^x F_p(y) dy`, and continuous first derivative `s' = F_p`) hold unconditionally for
every `L^1` mean-zero density `p`. However, for a discontinuous `L^1` density `p`, the cumulative
distribution function `F_p` need not be differentiable everywhere: for the symmetric uniform
density `uniformSymPdf = (1/2) 1_{[-1, 1]}` (`isMeanZeroPdf_uniformSymPdf`), `s' = F_p` has left
derivative `1/2` and right derivative `0` at `x = 1`
(`not_differentiableAt_deriv_softplusConv_uniformSymPdf_one`). Adding `Continuous p` (or pointwise
`ContinuousAt p x`, satisfied by all smooth densities and every entry of Table 1) restores global
`C^2` regularity (`contDiff_two_softplusConv`, `differentiable_deriv_softplusConv`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2012_05942

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Convolution ENNReal NNReal

/-! ### 1. Mean-Zero Densities, ReLU Convolution, and Cumulative Distribution Function -/

/-- Predicate stating that `p : ℝ → ℝ` is a nonnegative Lebesgue probability density function with
finite vanishing first moment (`∫ y, p y = 1` and `∫ y, y * p y = 0`). -/
def IsMeanZeroPdf (p : ℝ → ℝ) : Prop :=
  (∀ y : ℝ, 0 ≤ p y) ∧ Integrable p volume ∧ (∫ y : ℝ, p y = 1) ∧
    Integrable (fun y : ℝ ↦ y * p y) volume ∧ (∫ y : ℝ, y * p y = 0)

theorem isMeanZeroPdf_def (p : ℝ → ℝ) :
    IsMeanZeroPdf p = ((∀ y : ℝ, 0 ≤ p y) ∧ Integrable p volume ∧ (∫ y : ℝ, p y = 1) ∧
      Integrable (fun y : ℝ ↦ y * p y) volume ∧ (∫ y : ℝ, y * p y = 0)) := by rfl

@[simp, grind =]
theorem isMeanZeroPdf_iff (p : ℝ → ℝ) :
    IsMeanZeroPdf p ↔ (∀ y : ℝ, 0 ≤ p y) ∧ Integrable p volume ∧ (∫ y : ℝ, p y = 1) ∧
      Integrable (fun y : ℝ ↦ y * p y) volume ∧ (∫ y : ℝ, y * p y = 0) := Iff.rfl

theorem IsMeanZeroPdf.nonneg {p : ℝ → ℝ} (hp : IsMeanZeroPdf p) (y : ℝ) : 0 ≤ p y := hp.1 y

theorem IsMeanZeroPdf.integrable {p : ℝ → ℝ} (hp : IsMeanZeroPdf p) : Integrable p volume := hp.2.1

theorem IsMeanZeroPdf.integral_eq_one {p : ℝ → ℝ} (hp : IsMeanZeroPdf p) : ∫ y : ℝ, p y = 1 :=
  hp.2.2.1

theorem IsMeanZeroPdf.integrable_mul_id {p : ℝ → ℝ} (hp : IsMeanZeroPdf p) :
    Integrable (fun y : ℝ ↦ y * p y) volume := hp.2.2.2.1

theorem IsMeanZeroPdf.integral_mul_id_eq_zero {p : ℝ → ℝ} (hp : IsMeanZeroPdf p) :
    ∫ y : ℝ, y * p y = 0 := hp.2.2.2.2

/-- Any nonnegative integrable density `p` with `∫ p = 1` induces a probability measure on `ℝ` via
`volume.withDensity`. -/
theorem isProbabilityMeasure_withDensity_of_pdf {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hp_one : ∫ y : ℝ, p y = 1) :
    IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (p y)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp_int (Eventually.of_forall hp_nonneg), hp_one,
    ENNReal.ofReal_one]

/-- Every `IsMeanZeroPdf` induces a probability measure via `volume.withDensity`. -/
theorem IsMeanZeroPdf.isProbabilityMeasure_withDensity {p : ℝ → ℝ} (hp : IsMeanZeroPdf p) :
    IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (p y)) :=
  isProbabilityMeasure_withDensity_of_pdf hp.nonneg hp.integrable hp.integral_eq_one

/-- The probability measure induced by `IsMeanZeroPdf p` has mean zero. -/
theorem IsMeanZeroPdf.integral_id_withDensity_eq_zero {p : ℝ → ℝ} (hp : IsMeanZeroPdf p) :
    ∫ y : ℝ, y ∂(volume.withDensity fun y ↦ ENNReal.ofReal (p y)) = 0 := by
  have hmeas : AEMeasurable (fun y : ℝ ↦ ENNReal.ofReal (p y)) volume :=
    hp.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ y : ℝ ∂volume, ENNReal.ofReal (p y) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
  have heq : (fun y : ℝ ↦ (ENNReal.ofReal (p y)).toReal • y) = fun y : ℝ ↦ y * p y := by
    ext y; rw [ENNReal.toReal_ofReal (hp.nonneg y), smul_eq_mul, mul_comm]
  rw [heq, hp.integral_mul_id_eq_zero]

/-- ReLU convolution `s(x) = ∫ y, Real.relu (x - y) * p y` associated with a scalar density `p`. -/
noncomputable def softplusConv (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, Real.relu (x - y) * p y

theorem softplusConv_def (p : ℝ → ℝ) :
    softplusConv p = fun x : ℝ ↦ ∫ y : ℝ, Real.relu (x - y) * p y := by rfl

@[simp, grind =]
theorem softplusConv_apply (p : ℝ → ℝ) (x : ℝ) :
    softplusConv p x = ∫ y : ℝ, Real.relu (x - y) * p y := by rfl

private lemma mul_flip_eq :
    (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ :=
  ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ mul_comm b a

/-- `softplusConv p` agrees identically with `MeasureTheory.convolution` with `Real.relu` on the
left. -/
theorem softplusConv_eq_convolution_relu_left (p : ℝ → ℝ) (x : ℝ) :
    softplusConv p x = (Real.relu ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] p) x := by
  rw [softplusConv_apply, MeasureTheory.convolution_mul_swap]

/-- `softplusConv p` agrees identically with `MeasureTheory.convolution` `p ⋆ Real.relu`. -/
theorem softplusConv_eq_convolution_relu_right (p : ℝ → ℝ) (x : ℝ) :
    softplusConv p x = (p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Real.relu) x := by
  rw [softplusConv_eq_convolution_relu_left, MeasureTheory.convolution_symm _ mul_flip_eq]

/-- Integrability of `y ↦ Real.relu (x - y) * p y` whenever `p` and `y ↦ y * p y` are integrable. -/
theorem integrable_relu_sub_mul {p : ℝ → ℝ} (hp_int : Integrable p volume)
    (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦ Real.relu (x - y) * p y) volume := by
  have hdom : Integrable (fun y : ℝ ↦ |x| * |p y| + |y * p y|) volume :=
    (hp_int.norm.const_mul |x|).add hmean_int.norm
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Real.relu (x - y)) volume :=
    (Real.continuous_relu.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine hdom.mono' (hmeas.mul hp_int.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.relu_nonneg _), abs_mul]
  calc Real.relu (x - y) * |p y|
      ≤ |x - y| * |p y| := mul_le_mul_of_nonneg_right (Real.relu_le_abs _) (abs_nonneg _)
    _ ≤ (|x| + |y|) * |p y| := by
        gcongr; simpa [sub_eq_add_neg] using abs_add_le x (-y)
    _ = |x| * |p y| + |y| * |p y| := add_mul |x| |y| |p y|

/-- Existence of the convolution `p ⋆ Real.relu` everywhere on `ℝ` when `p` and `y ↦ y * p y` are
integrable. -/
theorem convolutionExists_softplusConv {p : ℝ → ℝ} (hp_int : Integrable p volume)
    (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume) :
    ConvolutionExists p Real.relu (ContinuousLinearMap.mul ℝ ℝ) volume := fun x ↦ by
  rw [← mul_flip_eq, convolutionExistsAt_flip, convolutionExistsAt_iff_integrable_swap]
  exact integrable_relu_sub_mul hp_int hmean_int x

/-- Cumulative distribution function `F_p(x) = ∫ y in (-∞, x], p y` of a scalar density `p`. -/
noncomputable def densityCdf (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Iic x, p y

theorem densityCdf_def (p : ℝ → ℝ) :
    densityCdf p = fun x : ℝ ↦ ∫ y in Set.Iic x, p y := by rfl

@[simp, grind =]
theorem densityCdf_apply (p : ℝ → ℝ) (x : ℝ) :
    densityCdf p x = ∫ y in Set.Iic x, p y := by rfl

/-- For any nonnegative integrable density `p` with `∫ p = 1`, `densityCdf p` coincides with
`ProbabilityTheory.cdf` of the induced measure `volume.withDensity (ENNReal.ofReal ∘ p)`. -/
theorem densityCdf_eq_cdf {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y) (hp_int : Integrable p volume)
    (hp_one : ∫ y : ℝ, p y = 1) (x : ℝ) :
    densityCdf p x =
      ProbabilityTheory.cdf (volume.withDensity fun y ↦ ENNReal.ofReal (p y)) x := by
  let μ := volume.withDensity fun y ↦ ENNReal.ofReal (p y)
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_of_pdf hp_nonneg hp_int hp_one
  rw [ProbabilityTheory.cdf_eq_real (μ := μ) x, Measure.real,
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn (Eventually.of_forall hp_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun y _ ↦ hp_nonneg y),
    densityCdf_apply]

theorem densityCdf_nonneg {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y) (x : ℝ) :
    0 ≤ densityCdf p x :=
  setIntegral_nonneg measurableSet_Iic fun y _ ↦ hp_nonneg y

theorem monotone_densityCdf {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) : Monotone (densityCdf p) := fun _ _ hab ↦
  setIntegral_mono_set hp_int.integrableOn (Eventually.of_forall hp_nonneg)
    (Iic_subset_Iic.mpr hab).eventuallySubset

theorem one_sub_densityCdf_eq_integral_Ioi {p : ℝ → ℝ} (hp_int : Integrable p volume)
    (hp_one : ∫ y : ℝ, p y = 1) (x : ℝ) :
    1 - densityCdf p x = ∫ y in Set.Ioi x, p y := by
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := x)
    hp_int.integrableOn hp_int.integrableOn
  rw [hp_one] at hsum; rw [densityCdf_apply]; linarith

theorem densityCdf_le_one {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y) (hp_int : Integrable p volume)
    (hp_one : ∫ y : ℝ, p y = 1) (x : ℝ) : densityCdf p x ≤ 1 := by
  have htail : 0 ≤ ∫ y in Set.Ioi x, p y :=
    setIntegral_nonneg measurableSet_Ioi fun y _ ↦ hp_nonneg y
  linarith [one_sub_densityCdf_eq_integral_Ioi hp_int hp_one x]

theorem densityCdf_sub_eq_intervalIntegral {p : ℝ → ℝ} (hp_int : Integrable p volume)
    (a b : ℝ) : densityCdf p b - densityCdf p a = ∫ y in a..b, p y := by
  simpa [densityCdf_apply] using
    intervalIntegral.integral_Iic_sub_Iic (a := a) (b := b) hp_int.integrableOn hp_int.integrableOn

/-- For every Lebesgue-integrable function `p : ℝ → ℝ`, `densityCdf p` is continuous everywhere on
`ℝ`. -/
theorem continuous_densityCdf {p : ℝ → ℝ} (hp_int : Integrable p volume) :
    Continuous (densityCdf p) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h_ind : densityCdf p = fun t : ℝ ↦ ∫ y : ℝ, (Set.Iic t).indicator p y := by
    ext t; rw [densityCdf_apply, ← integral_indicator measurableSet_Iic]
  rw [ContinuousAt, h_ind]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖p y‖)
    (Eventually.of_forall fun _ ↦ hp_int.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self p y)
    hp_int.norm ?_
  have hne : ∀ᵐ y : ℝ ∂volume, y ≠ x := by rw [ae_iff]; simp
  filter_upwards [hne] with y hy
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [lt_mem_nhds hlt] with t ht
    rw [indicator_of_mem (mem_Iic.mpr hlt.le), indicator_of_mem (mem_Iic.mpr ht.le)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [gt_mem_nhds hgt] with t ht
    rw [indicator_of_notMem (not_le.mpr hgt), indicator_of_notMem (not_le.mpr ht)]

private lemma tendsto_setIntegral_Iic_zero {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun x : ℝ ↦ ∫ y in Set.Iic x, f y) atBot (𝓝 0) := by
  have hind : (fun x : ℝ ↦ ∫ y in Set.Iic x, f y) =
      fun x : ℝ ↦ ∫ y : ℝ, (Set.Iic x).indicator f y :=
    funext fun _ ↦ (integral_indicator measurableSet_Iic).symm
  rw [hind, ← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
    (Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self f y)
    hf.norm (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_lt_atBot y] with x hx
  rw [indicator_of_notMem (not_le.mpr hx)]

private lemma tendsto_setIntegral_Ioi_zero {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioi x, f y) atTop (𝓝 0) := by
  have hind : (fun x : ℝ ↦ ∫ y in Set.Ioi x, f y) =
      fun x : ℝ ↦ ∫ y : ℝ, (Set.Ioi x).indicator f y :=
    funext fun _ ↦ (integral_indicator measurableSet_Ioi).symm
  rw [hind, ← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
    (Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self f y)
    hf.norm (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop y] with x hx
  rw [indicator_of_notMem (not_lt.mpr hx)]

theorem tendsto_densityCdf_atBot {p : ℝ → ℝ} (hp_int : Integrable p volume) :
    Tendsto (densityCdf p) atBot (𝓝 0) := by
  rw [densityCdf_def]
  exact tendsto_setIntegral_Iic_zero hp_int

theorem tendsto_densityCdf_atTop {p : ℝ → ℝ} (hp_int : Integrable p volume)
    (hp_one : ∫ y : ℝ, p y = 1) : Tendsto (densityCdf p) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 - ∫ y in Set.Ioi x, p y) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_setIntegral_Ioi_zero hp_int)
  rw [sub_zero] at h1
  exact h1.congr fun x ↦ by linarith [one_sub_densityCdf_eq_integral_Ioi hp_int hp_one x]

/-! ### 2. Tail Limits, Convolution Representations, and Softplus-Type Theorem -/

/-- Dominated-convergence vanishing of the lower first-moment tail `∫_{(-∞, x]} y p(y) dy → 0` as
`x → -∞`. -/
theorem tendsto_integral_Iic_mul_atBot {p : ℝ → ℝ}
    (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume) :
    Tendsto (fun x : ℝ ↦ ∫ y in Set.Iic x, y * p y) atBot (𝓝 0) :=
  tendsto_setIntegral_Iic_zero hmean_int

/-- Dominated-convergence vanishing of the upper first-moment tail `∫_{(x, ∞)} y p(y) dy → 0` as
`x → +∞`. -/
theorem tendsto_integral_Ioi_mul_atTop {p : ℝ → ℝ}
    (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume) :
    Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioi x, y * p y) atTop (𝓝 0) :=
  tendsto_setIntegral_Ioi_zero hmean_int

/-- Pointwise sandwich `∫_{(-∞, x]} y p(y) dy ≤ x F_p(x) ≤ 0` for `x ≤ 0`. -/
theorem integral_Iic_mul_le_mul_densityCdf_of_nonpos {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume)
    {x : ℝ} (hx : x ≤ 0) :
    (∫ y in Set.Iic x, y * p y) ≤ x * densityCdf p x ∧ x * densityCdf p x ≤ 0 := by
  refine ⟨?_, mul_nonpos_of_nonpos_of_nonneg hx (densityCdf_nonneg hp_nonneg x)⟩
  rw [densityCdf_apply, ← integral_const_mul]
  exact setIntegral_mono_on hmean_int.integrableOn (hp_int.const_mul x).integrableOn
    measurableSet_Iic fun y hy ↦ mul_le_mul_of_nonneg_right hy (hp_nonneg y)

/-- Vanishing of `x * F_p(x)` as `x → -∞` for any nonnegative integrable `p` with integrable first
moment. -/
theorem tendsto_mul_densityCdf_atBot {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume) :
    Tendsto (fun x : ℝ ↦ x * densityCdf p x) atBot (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_integral_Iic_mul_atBot hmean_int)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact (integral_Iic_mul_le_mul_densityCdf_of_nonpos hp_nonneg hp_int hmean_int hx).1
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact (integral_Iic_mul_le_mul_densityCdf_of_nonpos hp_nonneg hp_int hmean_int hx).2

/-- Vanishing of `x * (1 - F_p(x))` as `x → +∞` for any nonnegative probability density `p` with
integrable first moment. -/
theorem tendsto_mul_one_sub_densityCdf_atTop {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hp_one : ∫ y : ℝ, p y = 1)
    (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume) :
    Tendsto (fun x : ℝ ↦ x * (1 - densityCdf p x)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_integral_Ioi_mul_atTop hmean_int) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg hx (sub_nonneg.mpr (densityCdf_le_one hp_nonneg hp_int hp_one x))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    rw [one_sub_densityCdf_eq_integral_Ioi hp_int hp_one x, ← integral_const_mul]
    exact setIntegral_mono_on (hp_int.const_mul x).integrableOn hmean_int.integrableOn
      measurableSet_Ioi fun y hy ↦ mul_le_mul_of_nonneg_right (le_of_lt hy) (hp_nonneg y)

/-- General decomposition `s(x) = x F_p(x) - ∫_{(-∞, x]} y p(y) dy` without assuming zero mean. -/
theorem softplusConv_eq_mul_densityCdf_sub_integral_Iic {p : ℝ → ℝ}
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume)
    (x : ℝ) :
    softplusConv p x = x * densityCdf p x - ∫ y in Set.Iic x, y * p y := by
  have hint := integrable_relu_sub_mul hp_int hmean_int x
  rw [softplusConv_apply,
    ← intervalIntegral.integral_Iic_add_Ioi (b := x) hint.integrableOn hint.integrableOn]
  have hIoi : ∫ y in Set.Ioi x, Real.relu (x - y) * p y = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      rw [Real.relu_of_nonpos (by linarith [mem_Ioi.mp hy]), zero_mul]
  have hIic : ∫ y in Set.Iic x, Real.relu (x - y) * p y =
      ∫ y in Set.Iic x, (x * p y - y * p y) :=
    setIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
      rw [Real.relu_of_nonneg (sub_nonneg.mpr hy), sub_mul]
  rw [hIoi, add_zero, hIic, integral_sub (hp_int.const_mul x).integrableOn hmean_int.integrableOn,
    integral_const_mul, densityCdf_apply]

/-- Mean-zero expectation identity `s(x) = ∫ y, max x y * p y`. -/
theorem softplusConv_eq_integral_max {p : ℝ → ℝ} (hp_int : Integrable p volume)
    (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume) (hmean_zero : ∫ y : ℝ, y * p y = 0)
    (x : ℝ) : softplusConv p x = ∫ y : ℝ, max x y * p y := by
  have hpt : (fun y : ℝ ↦ max x y * p y) = fun y : ℝ ↦ Real.relu (x - y) * p y + y * p y := by
    ext y
    have hmax : max x y = Real.relu (x - y) + y := by
      rw [Real.relu_def]
      rcases le_total y x with hyx | hxy
      · rw [max_eq_left hyx, max_eq_right (sub_nonneg.mpr hyx), sub_add_cancel]
      · rw [max_eq_right hxy, max_eq_left (sub_nonpos.mpr hxy), zero_add]
    rw [hmax, add_mul]
  rw [hpt, integral_add (integrable_relu_sub_mul hp_int hmean_int x) hmean_int,
    hmean_zero, add_zero, softplusConv_apply]

/-- Decomposition `s(x) = x F_p(x) + ∫_{(x, ∞)} y p(y) dy` when `∫ y, y * p y = 0`. -/
theorem softplusConv_eq_mul_densityCdf_add_integral_Ioi {p : ℝ → ℝ}
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume)
    (hmean_zero : ∫ y : ℝ, y * p y = 0) (x : ℝ) :
    softplusConv p x = x * densityCdf p x + ∫ y in Set.Ioi x, y * p y := by
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := x)
    hmean_int.integrableOn hmean_int.integrableOn
  rw [hmean_zero] at hsplit
  rw [softplusConv_eq_mul_densityCdf_sub_integral_Iic hp_int hmean_int x]; linarith

private lemma relu_sub_relu_bounds {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    (Set.Iic a).indicator (fun _ ↦ b - a) y ≤ Real.relu (b - y) - Real.relu (a - y) ∧
      Real.relu (b - y) - Real.relu (a - y) ≤ (Set.Iic b).indicator (fun _ ↦ b - a) y := by
  by_cases hya : y ≤ a
  · have hyb : y ≤ b := hya.trans hab
    rw [indicator_of_mem (mem_Iic.mpr hya), indicator_of_mem (mem_Iic.mpr hyb),
      Real.relu_of_nonneg (sub_nonneg.mpr hyb), Real.relu_of_nonneg (sub_nonneg.mpr hya)]
    constructor <;> linarith
  · push Not at hya
    rw [indicator_of_notMem (not_le.mpr hya), Real.relu_of_nonpos (x := a - y) (by linarith),
      sub_zero]
    by_cases hyb : y ≤ b
    · rw [indicator_of_mem (mem_Iic.mpr hyb), Real.relu_of_nonneg (sub_nonneg.mpr hyb)]
      exact ⟨sub_nonneg.mpr hyb, by linarith⟩
    · push Not at hyb
      rw [indicator_of_notMem (not_le.mpr hyb), Real.relu_of_nonpos (x := b - y) (by linarith)]
      exact ⟨le_rfl, le_rfl⟩

private lemma softplusConv_sub_bounds {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume)
    {a b : ℝ} (hab : a ≤ b) :
    (b - a) * densityCdf p a ≤ softplusConv p b - softplusConv p a ∧
      softplusConv p b - softplusConv p a ≤ (b - a) * densityCdf p b := by
  have hint_a := integrable_relu_sub_mul hp_int hmean_int a
  have hint_b := integrable_relu_sub_mul hp_int hmean_int b
  have hdiff : softplusConv p b - softplusConv p a =
      ∫ y : ℝ, (Real.relu (b - y) - Real.relu (a - y)) * p y := by
    simp_rw [sub_mul]; rw [integral_sub hint_b hint_a, ← softplusConv_apply, ← softplusConv_apply]
  have hind_eq : ∀ c : ℝ, (fun y : ℝ ↦ (Set.Iic c).indicator (fun _ ↦ b - a) y * p y) =
      (Set.Iic c).indicator (fun y ↦ (b - a) * p y) := fun c ↦ by
    ext y; by_cases hy : y ∈ Set.Iic c <;> simp [hy]
  have hind_int : ∀ c : ℝ,
      Integrable (fun y : ℝ ↦ (Set.Iic c).indicator (fun _ ↦ b - a) y * p y) volume := fun c ↦ by
    rw [hind_eq c]; exact (hp_int.const_mul (b - a)).indicator measurableSet_Iic
  have hind_val : ∀ c : ℝ,
      ∫ y : ℝ, (Set.Iic c).indicator (fun _ ↦ b - a) y * p y = (b - a) * densityCdf p c :=
    fun c ↦ by
      rw [hind_eq c, integral_indicator measurableSet_Iic, integral_const_mul, densityCdf_apply]
  have hint_mid : Integrable (fun y : ℝ ↦ (Real.relu (b - y) - Real.relu (a - y)) * p y) volume :=
    (hint_b.sub hint_a).congr (Eventually.of_forall fun y ↦ by dsimp; ring)
  rw [hdiff, ← hind_val a, ← hind_val b]
  exact ⟨integral_mono (hind_int a) hint_mid fun y ↦
      mul_le_mul_of_nonneg_right (relu_sub_relu_bounds hab y).1 (hp_nonneg y),
    integral_mono hint_mid (hind_int b) fun y ↦
      mul_le_mul_of_nonneg_right (relu_sub_relu_bounds hab y).2 (hp_nonneg y)⟩

private lemma slope_softplusConv_bounds {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume)
    {x t : ℝ} (hne : t ≠ x) :
    min (densityCdf p x) (densityCdf p t) ≤ slope (softplusConv p) x t ∧
      slope (softplusConv p) x t ≤ max (densityCdf p x) (densityCdf p t) := by
  have hgt_case : ∀ {u v : ℝ}, u < v →
      min (densityCdf p u) (densityCdf p v) ≤ slope (softplusConv p) u v ∧
        slope (softplusConv p) u v ≤ max (densityCdf p u) (densityCdf p v) := by
    intro u v huv
    have hb := softplusConv_sub_bounds hp_nonneg hp_int hmean_int huv.le
    have hpos : 0 < v - u := sub_pos.mpr huv
    rw [slope_def_field]
    refine ⟨(min_le_left _ _).trans ?_, ?_⟩
    · rw [le_div_iff₀ hpos]; linarith [hb.1]
    · refine (?_ : _ ≤ densityCdf p v).trans (le_max_right _ _)
      rw [div_le_iff₀ hpos]; linarith [hb.2]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [slope_comm, min_comm, max_comm]; exact hgt_case hlt
  · exact hgt_case hgt

/-- For every nonnegative integrable `p : ℝ → ℝ` with integrable first moment, `softplusConv p` is
everywhere differentiable with `HasDerivAt (softplusConv p) (densityCdf p x) x`. -/
theorem hasDerivAt_softplusConv {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume)
    (x : ℝ) : HasDerivAt (softplusConv p) (densityCdf p x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hF_tend : Tendsto (densityCdf p) (𝓝[≠] x) (𝓝 (densityCdf p x)) :=
    (continuous_densityCdf hp_int).continuousAt.mono_left nhdsWithin_le_nhds
  have hmin : Tendsto (fun t ↦ min (densityCdf p x) (densityCdf p t)) (𝓝[≠] x)
      (𝓝 (densityCdf p x)) := by
    have h := (tendsto_const_nhds (x := densityCdf p x)).min hF_tend
    rwa [min_self] at h
  have hmax : Tendsto (fun t ↦ max (densityCdf p x) (densityCdf p t)) (𝓝[≠] x)
      (𝓝 (densityCdf p x)) := by
    have h := (tendsto_const_nhds (x := densityCdf p x)).max hF_tend
    rwa [max_self] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (slope_softplusConv_bounds hp_nonneg hp_int hmean_int (mem_compl_singleton_iff.mp ht)).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (slope_softplusConv_bounds hp_nonneg hp_int hmean_int (mem_compl_singleton_iff.mp ht)).2

/-- The first derivative of `softplusConv p` equals `densityCdf p` everywhere on `ℝ`. -/
theorem deriv_softplusConv {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume) :
    deriv (softplusConv p) = densityCdf p :=
  funext fun x ↦ (hasDerivAt_softplusConv hp_nonneg hp_int hmean_int x).deriv

/-- `softplusConv p` is continuously differentiable (`ContDiff ℝ 1`) on `ℝ` for every nonnegative
integrable `p` with integrable first moment. -/
theorem contDiff_one_softplusConv {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume) :
    ContDiff ℝ 1 (softplusConv p) := by
  rw [contDiff_one_iff_deriv, deriv_softplusConv hp_nonneg hp_int hmean_int]
  exact ⟨fun x ↦ (hasDerivAt_softplusConv hp_nonneg hp_int hmean_int x).differentiableAt,
    continuous_densityCdf hp_int⟩

/-- `softplusConv p x` tends to `0` as `x → -∞`. -/
theorem tendsto_softplusConv_atBot {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume) :
    Tendsto (softplusConv p) atBot (𝓝 0) := by
  have h := (tendsto_mul_densityCdf_atBot hp_nonneg hp_int hmean_int).sub
    (tendsto_integral_Iic_mul_atBot hmean_int)
  rw [sub_zero] at h
  exact h.congr fun x ↦ (softplusConv_eq_mul_densityCdf_sub_integral_Iic hp_int hmean_int x).symm

/-- `densityCdf p` is integrable on `(-∞, x]` for every `x : ℝ`. -/
theorem integrableOn_densityCdf_Iic {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume)
    (x : ℝ) : IntegrableOn (densityCdf p) (Set.Iic x) volume := by
  have hcont_F : Continuous (densityCdf p) := continuous_densityCdf hp_int
  have hlim : Tendsto (fun a : ℝ ↦ softplusConv p x - softplusConv p a) atBot
      (𝓝 (softplusConv p x - 0)) :=
    tendsto_const_nhds.sub (tendsto_softplusConv_atBot hp_nonneg hp_int hmean_int)
  rw [sub_zero] at hlim
  refine integrableOn_Iic_of_intervalIntegral_norm_tendsto (softplusConv p x) x
    (fun _ ↦ hcont_F.integrableOn_Ioc) tendsto_id (hlim.congr' ?_)
  filter_upwards [eventually_le_atBot x] with a _
  dsimp only [id]
  have hnorm : ∫ y in a..x, ‖densityCdf p y‖ = ∫ y in a..x, densityCdf p y :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (densityCdf_nonneg hp_nonneg y)]
  rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_softplusConv hp_nonneg hp_int hmean_int y)
    (hcont_F.intervalIntegrable a x)]

/-- Cumulative distribution integral representation `s(x) = ∫_{(-∞, x]} F_p(y) dy`. -/
theorem softplusConv_eq_integral_Iic_densityCdf {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume)
    (x : ℝ) : softplusConv p x = ∫ y in Set.Iic x, densityCdf p y := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun y _ ↦ hasDerivAt_softplusConv hp_nonneg hp_int hmean_int y)
    (integrableOn_densityCdf_Iic hp_nonneg hp_int hmean_int x)
    (tendsto_softplusConv_atBot hp_nonneg hp_int hmean_int)
  rw [sub_zero] at h; exact h.symm

/-- Integration-by-parts identity `∫_{(-∞, x]} F_p(y) dy = x F_p(x) + ∫_{(x, ∞)} y p(y) dy` for
a mean-zero probability density `p`. -/
theorem integral_Iic_densityCdf_eq_mul_add_integral_Ioi {p : ℝ → ℝ} (hp : IsMeanZeroPdf p)
    (x : ℝ) :
    ∫ y in Set.Iic x, densityCdf p y = x * densityCdf p x + ∫ y in Set.Ioi x, y * p y := by
  rw [← softplusConv_eq_integral_Iic_densityCdf hp.nonneg hp.integrable hp.integrable_mul_id x,
    softplusConv_eq_mul_densityCdf_add_integral_Ioi hp.integrable hp.integrable_mul_id
      hp.integral_mul_id_eq_zero x]

/-- Jensen lower bound `Real.relu x ≤ softplusConv p x` for any mean-zero probability density
`p`. -/
theorem relu_le_softplusConv {p : ℝ → ℝ} (hp : IsMeanZeroPdf p) (x : ℝ) :
    Real.relu x ≤ softplusConv p x := by
  rw [Real.relu_def]
  refine max_le ?_ ?_
  · rw [softplusConv_apply]
    exact integral_nonneg fun y ↦ mul_nonneg (Real.relu_nonneg _) (hp.nonneg y)
  · have hlin : ∫ y : ℝ, (x - y) * p y = x := by
      simp_rw [sub_mul]
      rw [integral_sub (hp.integrable.const_mul x) hp.integrable_mul_id, integral_const_mul,
        hp.integral_eq_one, hp.integral_mul_id_eq_zero, mul_one, sub_zero]
    calc x = ∫ y : ℝ, (x - y) * p y := hlin.symm
      _ ≤ ∫ y : ℝ, Real.relu (x - y) * p y :=
          integral_mono (((hp.integrable.const_mul x).sub hp.integrable_mul_id).congr
            (Eventually.of_forall fun y ↦ (sub_mul x y (p y)).symm))
            (integrable_relu_sub_mul hp.integrable hp.integrable_mul_id x)
            fun y ↦ mul_le_mul_of_nonneg_right (Real.le_relu (x - y)) (hp.nonneg y)
      _ = softplusConv p x := (softplusConv_apply p x).symm

/-- Convexity of `softplusConv p` on `ℝ`, following from monotonicity of its derivative
`densityCdf p`. -/
theorem convexOn_softplusConv {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume) :
    ConvexOn ℝ Set.univ (softplusConv p) := by
  have hdiff : Differentiable ℝ (softplusConv p) := fun x ↦
    (hasDerivAt_softplusConv hp_nonneg hp_int hmean_int x).differentiableAt
  have hmono : Monotone (deriv (softplusConv p)) := by
    rw [deriv_softplusConv hp_nonneg hp_int hmean_int]; exact monotone_densityCdf hp_nonneg hp_int
  exact hmono.convexOn_univ_of_deriv hdiff

/-- Every mean-zero Lebesgue probability density `p` produces a softplus-type activation
`softplusConv p`. -/
theorem isSoftplusType_softplusConv {p : ℝ → ℝ} (hp : IsMeanZeroPdf p) :
    IsSoftplusType (softplusConv p) := by
  rw [isSoftplusType_iff]
  refine ⟨relu_le_softplusConv hp,
    convexOn_softplusConv hp.nonneg hp.integrable hp.integrable_mul_id, ?_, ?_⟩
  · have hbot : Tendsto (fun x : ℝ ↦ |softplusConv p x|) atBot (𝓝 |0|) :=
      (tendsto_softplusConv_atBot hp.nonneg hp.integrable hp.integrable_mul_id).abs
    rw [abs_zero] at hbot
    refine hbot.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    rw [Real.relu_of_nonpos hx, sub_zero]
  · have hdiff_top : Tendsto
        (fun x : ℝ ↦ -(x * (1 - densityCdf p x)) + ∫ y in Set.Ioi x, y * p y)
        atTop (𝓝 (-0 + 0)) :=
      (tendsto_mul_one_sub_densityCdf_atTop hp.nonneg hp.integrable hp.integral_eq_one
        hp.integrable_mul_id).neg.add (tendsto_integral_Ioi_mul_atTop hp.integrable_mul_id)
    have habs : Tendsto
        (fun x : ℝ ↦ |-(x * (1 - densityCdf p x)) + ∫ y in Set.Ioi x, y * p y|) atTop (𝓝 0) := by
      simpa using hdiff_top.abs
    refine habs.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.relu_of_nonneg hx, softplusConv_eq_mul_densityCdf_add_integral_Ioi
      hp.integrable hp.integrable_mul_id hp.integral_mul_id_eq_zero x]
    congr 1; ring

/-! ### 3. Twice Differentiability Under Continuous Density and `L^1` Counterexample -/

/-- Fundamental theorem of calculus for `densityCdf p` at any continuity point `x` of an
integrable function `p`. -/
theorem hasDerivAt_densityCdf_of_continuousAt {p : ℝ → ℝ} (hp_int : Integrable p volume)
    {x : ℝ} (hcont : ContinuousAt p x) : HasDerivAt (densityCdf p) (p x) x := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht hne ↦ ?_⟩
  rw [mem_compl_singleton_iff] at hne
  have hsub_ne : t - x ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < |t - x| := abs_pos.mpr hsub_ne
  have hsl : slope (densityCdf p) x t - p x = (t - x)⁻¹ * ∫ y in x..t, (p y - p x) := by
    rw [slope_def_field, densityCdf_sub_eq_intervalIntegral hp_int x t,
      intervalIntegral.integral_sub hp_int.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp
  rw [Real.dist_eq, hsl, abs_mul, abs_inv]
  have hbound : ‖∫ y in x..t, (p y - p x)‖ ≤ ε / 2 * |t - x| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
      rw [Set.mem_uIoc] at hy
      have hydist : dist y x < δ := by
        rw [Real.dist_eq, abs_lt] at ht ⊢
        rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> constructor <;> linarith
      simpa [Real.dist_eq] using (hball hydist).le
  rw [Real.norm_eq_abs] at hbound
  calc |t - x|⁻¹ * |∫ y in x..t, (p y - p x)|
      ≤ |t - x|⁻¹ * (ε / 2 * |t - x|) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Pointwise second derivative `HasDerivAt (deriv (softplusConv p)) (p x) x` at any continuity
point `x` of `p`. -/
theorem hasDerivAt_deriv_softplusConv_of_continuousAt {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume)
    {x : ℝ} (hcont : ContinuousAt p x) : HasDerivAt (deriv (softplusConv p)) (p x) x := by
  rw [deriv_softplusConv hp_nonneg hp_int hmean_int]
  exact hasDerivAt_densityCdf_of_continuousAt hp_int hcont

/-- Pointwise differentiability of `deriv (softplusConv p)` at any continuity point `x` of `p`. -/
theorem differentiableAt_deriv_softplusConv_of_continuousAt {p : ℝ → ℝ}
    (hp_nonneg : ∀ y, 0 ≤ p y) (hp_int : Integrable p volume)
    (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume) {x : ℝ} (hcont : ContinuousAt p x) :
    DifferentiableAt ℝ (deriv (softplusConv p)) x :=
  (hasDerivAt_deriv_softplusConv_of_continuousAt hp_nonneg hp_int hmean_int hcont).differentiableAt

/-- Sharp repaired regularity theorem: when `p` is continuous on `ℝ`, `softplusConv p` is `C^2`
everywhere on `ℝ` (`ContDiff ℝ 2 (softplusConv p)`). -/
theorem contDiff_two_softplusConv {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume)
    (hp_cont : Continuous p) : ContDiff ℝ 2 (softplusConv p) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_softplusConv hp_nonneg hp_int hmean_int x).differentiableAt,
    by simp, ?_⟩
  rw [deriv_softplusConv hp_nonneg hp_int hmean_int, contDiff_one_iff_deriv]
  have hder : ∀ x : ℝ, HasDerivAt (densityCdf p) (p x) x := fun x ↦
    hasDerivAt_densityCdf_of_continuousAt hp_int (hp_cont.continuousAt (x := x))
  refine ⟨fun x ↦ (hder x).differentiableAt, ?_⟩
  have heq : deriv (densityCdf p) = p := funext fun x ↦ (hder x).deriv
  rwa [heq]

/-- When `p` is continuous on `ℝ`, `softplusConv p` is twice differentiable everywhere on `ℝ`
(`Differentiable ℝ (deriv (softplusConv p))`). -/
theorem differentiable_deriv_softplusConv {p : ℝ → ℝ} (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p volume) (hmean_int : Integrable (fun y : ℝ ↦ y * p y) volume)
    (hp_cont : Continuous p) : Differentiable ℝ (deriv (softplusConv p)) := fun x ↦
  differentiableAt_deriv_softplusConv_of_continuousAt hp_nonneg hp_int hmean_int
    (hp_cont.continuousAt (x := x))

/-- Symmetric uniform probability density `(1 / 2) * 1_{[-1, 1]}` on `ℝ`, used as a genuine
mean-zero `L^1` counterexample to global twice differentiability without continuity of `p`. -/
noncomputable def uniformSymPdf (y : ℝ) : ℝ :=
  if y ∈ Set.Icc (-1 : ℝ) 1 then (1 / 2 : ℝ) else 0

theorem uniformSymPdf_def :
    uniformSymPdf = fun y : ℝ ↦ if y ∈ Set.Icc (-1 : ℝ) 1 then (1 / 2 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem uniformSymPdf_apply (y : ℝ) :
    uniformSymPdf y = if y ∈ Set.Icc (-1 : ℝ) 1 then (1 / 2 : ℝ) else 0 := by rfl

private lemma uniformSymPdf_eq_indicator :
    uniformSymPdf = (Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ (1 / 2 : ℝ) := by
  ext y; simp [uniformSymPdf_apply, Set.indicator_apply]

/-- `uniformSymPdf` satisfies all hypotheses of a mean-zero probability density
(`IsMeanZeroPdf`). -/
theorem isMeanZeroPdf_uniformSymPdf : IsMeanZeroPdf uniformSymPdf := by
  rw [isMeanZeroPdf_iff]
  have hint : Integrable uniformSymPdf volume := by
    rw [uniformSymPdf_eq_indicator, integrable_indicator_iff measurableSet_Icc]
    exact continuous_const.integrableOn_Icc
  have hmul_eq : (fun y : ℝ ↦ y * uniformSymPdf y) =
      (Set.Icc (-1 : ℝ) 1).indicator fun y ↦ y * (1 / 2 : ℝ) := by
    ext y; by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1 <;> simp [uniformSymPdf_apply, hy]
  have hmul_int : Integrable (fun y : ℝ ↦ y * uniformSymPdf y) volume := by
    rw [hmul_eq, integrable_indicator_iff measurableSet_Icc]
    exact (continuous_id.mul continuous_const).integrableOn_Icc
  refine ⟨fun y ↦ by rw [uniformSymPdf_apply]; split_ifs <;> positivity, hint, ?_, hmul_int, ?_⟩
  · rw [uniformSymPdf_eq_indicator, integral_indicator measurableSet_Icc, setIntegral_const,
      Measure.real, Real.volume_Icc, smul_eq_mul]
    norm_num
  · have hodd : ∀ y : ℝ, (-y) * uniformSymPdf (-y) = -(y * uniformSymPdf y) := fun y ↦ by
      have hmem : -y ∈ Set.Icc (-1 : ℝ) 1 ↔ y ∈ Set.Icc (-1 : ℝ) 1 := by
        simp only [mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      simp only [uniformSymPdf_apply, hmem]; ring
    have hneg := integral_neg_eq_self (f := fun y : ℝ ↦ y * uniformSymPdf y) (μ := volume)
    simp_rw [hodd, integral_neg] at hneg; linarith

/-- Even though `uniformSymPdf` is discontinuous, `softplusConv uniformSymPdf` is still a valid
softplus-type activation function. -/
theorem isSoftplusType_softplusConv_uniformSymPdf :
    IsSoftplusType (softplusConv uniformSymPdf) :=
  isSoftplusType_softplusConv isMeanZeroPdf_uniformSymPdf

private lemma densityCdf_uniformSymPdf_of_mem {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    densityCdf uniformSymPdf x = (x + 1) / 2 := by
  have hinter : Set.Icc (-1 : ℝ) 1 ∩ Set.Iic x = Set.Icc (-1 : ℝ) x := by
    ext y; simp only [mem_inter_iff, mem_Icc, mem_Iic]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hx.2⟩, h2⟩⟩
  rw [densityCdf_apply, uniformSymPdf_eq_indicator, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, hinter, setIntegral_const, Measure.real,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hx.1]), smul_eq_mul]
  ring

private lemma densityCdf_uniformSymPdf_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    densityCdf uniformSymPdf x = 1 := by
  have hinter : Set.Icc (-1 : ℝ) 1 ∩ Set.Iic x = Set.Icc (-1 : ℝ) 1 := by
    ext y; simp only [mem_inter_iff, mem_Icc, mem_Iic]
    exact ⟨fun h ↦ h.1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h2.trans hx⟩⟩
  rw [densityCdf_apply, uniformSymPdf_eq_indicator, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, hinter, setIntegral_const, Measure.real,
    Real.volume_Icc, smul_eq_mul]
  norm_num

/-- Genuine-carrier counterexample: `softplusConv uniformSymPdf` is not twice differentiable at
`x = 1`, even though `uniformSymPdf` satisfies `IsMeanZeroPdf`. -/
theorem not_differentiableAt_deriv_softplusConv_uniformSymPdf_one :
    ¬ DifferentiableAt ℝ (deriv (softplusConv uniformSymPdf)) 1 := by
  have hp := isMeanZeroPdf_uniformSymPdf
  rw [deriv_softplusConv hp.nonneg hp.integrable hp.integrable_mul_id]
  intro hdiff
  have hLR := hasDerivAt_iff_tendsto_slope_left_right.mp hdiff.hasDerivAt
  have hleft : Tendsto (slope (densityCdf uniformSymPdf) 1) (𝓝[<] 1) (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
    have hne : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
    rw [slope_def_field, densityCdf_uniformSymPdf_of_mem ⟨ht.1.le, ht.2.le⟩,
      densityCdf_uniformSymPdf_of_one_le le_rfl]
    field_simp; ring
  have hright : Tendsto (slope (densityCdf uniformSymPdf) 1) (𝓝[>] 1) (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, densityCdf_uniformSymPdf_of_one_le (le_of_lt ht),
      densityCdf_uniformSymPdf_of_one_le le_rfl, sub_self, zero_div]
  have heq1 : deriv (densityCdf uniformSymPdf) 1 = 1 / 2 := tendsto_nhds_unique hLR.1 hleft
  have heq0 : deriv (densityCdf uniformSymPdf) 1 = 0 := tendsto_nhds_unique hLR.2 hright
  linarith

/-- `softplusConv uniformSymPdf` is not twice differentiable on `ℝ`. -/
theorem not_differentiable_deriv_softplusConv_uniformSymPdf :
    ¬ Differentiable ℝ (deriv (softplusConv uniformSymPdf)) := fun h ↦
  not_differentiableAt_deriv_softplusConv_uniformSymPdf_one (h 1)

/-- `softplusConv uniformSymPdf` does not belong to `C^2(ℝ)`. -/
theorem not_contDiff_two_softplusConv_uniformSymPdf :
    ¬ ContDiff ℝ 2 (softplusConv uniformSymPdf) := by
  intro h
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv,
    contDiff_one_iff_deriv] at h
  exact not_differentiable_deriv_softplusConv_uniformSymPdf h.2.2.1

/-! ### 4. Closed-Form Softplus Families (Logistic, Laplace, and Gaussian) -/

/-- Standard mean-zero logistic probability density `p(x) = exp(-x) / (1 + exp(-x))^2`. -/
noncomputable def logisticPdf (x : ℝ) : ℝ :=
  Real.exp (-x) / (1 + Real.exp (-x)) ^ 2

theorem logisticPdf_def :
    logisticPdf = fun x : ℝ ↦ Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 := by rfl

@[simp, grind =]
theorem logisticPdf_apply (x : ℝ) :
    logisticPdf x = Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 := by rfl

/-- `logisticPdf` agrees identically with `TauCeti.Probability.logisticPDFReal 0 1`. -/
theorem logisticPdf_eq_logisticPDFReal :
    logisticPdf = TauCeti.Probability.logisticPDFReal 0 1 := by
  ext x; rw [logisticPdf_apply, TauCeti.Probability.logisticPDFReal_of_pos zero_lt_one 0 x]; simp

theorem continuous_logisticPdf : Continuous logisticPdf := by
  rw [logisticPdf_def]
  exact (Real.continuous_exp.comp continuous_neg).div
    ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).pow 2)
    fun x ↦ pow_ne_zero 2 (by positivity)

private lemma logisticPdf_even (x : ℝ) : logisticPdf (-x) = logisticPdf x := by
  rw [logisticPdf_apply, logisticPdf_apply, neg_neg]
  have hpos : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hid : 1 + Real.exp x = Real.exp x * (1 + Real.exp (-x)) := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  have hexp : Real.exp x = Real.exp x ^ 2 * Real.exp (-x) := by
    rw [sq, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hid, mul_pow]
  have hnum : Real.exp x / (Real.exp x ^ 2 * (1 + Real.exp (-x)) ^ 2) =
      (Real.exp x ^ 2 * Real.exp (-x)) / (Real.exp x ^ 2 * (1 + Real.exp (-x)) ^ 2) := by
    rw [← hexp]
  rw [hnum, mul_div_mul_left _ _ (pow_ne_zero 2 hpos)]

/-- `logisticPdf` is a mean-zero probability density function. -/
theorem isMeanZeroPdf_logisticPdf : IsMeanZeroPdf logisticPdf := by
  rw [isMeanZeroPdf_iff]
  have hint : Integrable logisticPdf volume := by
    rw [logisticPdf_eq_logisticPDFReal]; exact TauCeti.Probability.integrable_logisticPDFReal 0 1
  have hmul_int : Integrable (fun y : ℝ ↦ y * logisticPdf y) volume := by
    have hlap : Integrable (fun y : ℝ ↦ TauCeti.Probability.laplacePDFReal 0 1 y • y) volume :=
      (TauCeti.Probability.integrable_laplaceMeasure_iff 0 1).mp
        (TauCeti.Probability.integrable_id_laplaceMeasure (b := 1) 0)
    refine (hlap.norm.const_mul 2).mono'
      (continuous_id.mul continuous_logisticPdf).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    have hle_exp : logisticPdf y ≤ Real.exp (-|y|) := by
      have habs : logisticPdf y = logisticPdf |y| := by
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]
        · rw [abs_of_nonpos hy, logisticPdf_even]
      rw [habs, logisticPdf_apply]
      exact div_le_self (Real.exp_pos _).le (by nlinarith [Real.exp_pos (-|y|)])
    have hnneg : 0 ≤ logisticPdf y := by rw [logisticPdf_apply]; positivity
    have hlap_pos : 0 ≤ (2 * (1 : ℝ))⁻¹ * Real.exp (-|y|) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnneg, Real.norm_eq_abs, smul_eq_mul,
      TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one 0 y, sub_zero, div_one, abs_mul,
      abs_of_nonneg hlap_pos]
    calc |y| * logisticPdf y
        ≤ |y| * Real.exp (-|y|) := mul_le_mul_of_nonneg_left hle_exp (abs_nonneg y)
      _ = 2 * ((2 * (1 : ℝ))⁻¹ * Real.exp (-|y|) * |y|) := by ring
  refine ⟨fun y ↦ by rw [logisticPdf_apply]; positivity, hint, ?_, hmul_int, ?_⟩
  · have hder : ∀ y : ℝ, HasDerivAt Real.sigmoid (logisticPdf y) y := fun y ↦ by
      simpa [logisticPdf_eq_logisticPDFReal] using
        TauCeti.Probability.hasDerivAt_sigmoid_logisticPDFReal zero_lt_one 0 y
    simpa using integral_of_hasDerivAt_of_tendsto hder hint
      Real.tendsto_sigmoid_atBot Real.tendsto_sigmoid_atTop
  · have hodd : ∀ y : ℝ, (-y) * logisticPdf (-y) = -(y * logisticPdf y) := fun y ↦ by
      rw [logisticPdf_even]; ring
    have hneg := integral_neg_eq_self (f := fun y : ℝ ↦ y * logisticPdf y) (μ := volume)
    simp_rw [hodd, integral_neg] at hneg; linarith

/-- Convolving `Real.relu` with the standard logistic density recovers `Real.softplus`
(`log (1 + exp x)`). -/
theorem softplusConv_logisticPdf (x : ℝ) :
    softplusConv logisticPdf x = Real.softplus x := by
  have hp := isMeanZeroPdf_logisticPdf
  rw [softplusConv_eq_integral_Iic_densityCdf hp.nonneg hp.integrable hp.integrable_mul_id x]
  have hcdf : densityCdf logisticPdf = Real.sigmoid := by
    ext y
    simpa [densityCdf_apply, logisticPdf_eq_logisticPDFReal] using
      TauCeti.Probability.integral_logisticPDFReal_Iic zero_lt_one 0 y
  have hder : ∀ y ∈ Set.Iic x, HasDerivAt Real.softplus (Real.sigmoid y) y := fun y _ ↦ by
    have hfun : Real.softplus = fun z ↦ Real.log (1 + Real.exp z) := funext Real.softplus_def
    rw [hfun]; exact Real.hasDerivAt_log_one_add_exp y
  rw [hcdf, integral_Iic_of_hasDerivAt_of_tendsto' hder
    (hcdf ▸ integrableOn_densityCdf_Iic hp.nonneg hp.integrable hp.integrable_mul_id x)
    Real.tendsto_softplus_atBot, sub_zero]

theorem isSoftplusType_softplusConv_logisticPdf :
    IsSoftplusType (softplusConv logisticPdf) :=
  isSoftplusType_softplusConv isMeanZeroPdf_logisticPdf

theorem contDiff_two_softplusConv_logisticPdf :
    ContDiff ℝ 2 (softplusConv logisticPdf) :=
  contDiff_two_softplusConv isMeanZeroPdf_logisticPdf.nonneg isMeanZeroPdf_logisticPdf.integrable
    isMeanZeroPdf_logisticPdf.integrable_mul_id continuous_logisticPdf

/-- Standard mean-zero Laplace probability density `p(x) = exp(-|x|) / 2`. -/
noncomputable def laplacePdf (x : ℝ) : ℝ :=
  Real.exp (-|x|) / 2

theorem laplacePdf_def : laplacePdf = fun x : ℝ ↦ Real.exp (-|x|) / 2 := by rfl

@[simp, grind =]
theorem laplacePdf_apply (x : ℝ) : laplacePdf x = Real.exp (-|x|) / 2 := by rfl

/-- `laplacePdf` agrees identically with `TauCeti.Probability.laplacePDFReal 0 1`. -/
theorem laplacePdf_eq_laplacePDFReal :
    laplacePdf = TauCeti.Probability.laplacePDFReal 0 1 := by
  ext x
  rw [laplacePdf_apply, TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one 0 x]
  simp only [sub_zero, div_one]; ring

theorem continuous_laplacePdf : Continuous laplacePdf := by
  rw [laplacePdf_def]; exact (Real.continuous_exp.comp continuous_abs.neg).div_const 2

/-- `laplacePdf` is a mean-zero probability density function. -/
theorem isMeanZeroPdf_laplacePdf : IsMeanZeroPdf laplacePdf := by
  rw [isMeanZeroPdf_iff]
  have hint : Integrable laplacePdf volume := by
    rw [laplacePdf_eq_laplacePDFReal]; exact TauCeti.Probability.integrable_laplacePDFReal 0
  have hmul_eq : (fun y : ℝ ↦ y * laplacePdf y) =
      fun y : ℝ ↦ TauCeti.Probability.laplacePDFReal 0 1 y • y := by
    ext y; rw [← congr_fun laplacePdf_eq_laplacePDFReal y, smul_eq_mul, mul_comm]
  have hmul_int : Integrable (fun y : ℝ ↦ y * laplacePdf y) volume := by
    rw [hmul_eq, ← TauCeti.Probability.integrable_laplaceMeasure_iff 0 1]
    exact TauCeti.Probability.integrable_id_laplaceMeasure (b := 1) 0
  refine ⟨fun y ↦ by rw [laplacePdf_apply]; positivity, hint, ?_, hmul_int, ?_⟩
  · rw [laplacePdf_eq_laplacePDFReal]
    exact TauCeti.Probability.integral_laplacePDFReal zero_lt_one 0
  · rw [hmul_eq, ← TauCeti.Probability.integral_laplaceMeasure_eq 0 1 (fun y : ℝ ↦ y)]
    exact TauCeti.Probability.integral_id_laplaceMeasure zero_lt_one 0

private lemma densityCdf_laplacePdf_apply (y : ℝ) :
    densityCdf laplacePdf y =
      if y < 0 then Real.exp y / 2 else 1 - Real.exp (-y) / 2 := by
  rw [densityCdf_apply, laplacePdf_eq_laplacePDFReal]
  split_ifs with hy
  · simpa using TauCeti.Probability.integral_laplacePDFReal_Iic zero_lt_one hy.le
  · push Not at hy
    have hsum := intervalIntegral.integral_Iic_add_Ioi (b := y)
      (TauCeti.Probability.integrable_laplacePDFReal (b := 1) 0).integrableOn
      (TauCeti.Probability.integrable_laplacePDFReal (b := 1) 0).integrableOn
    rw [TauCeti.Probability.integral_laplacePDFReal zero_lt_one 0,
      TauCeti.Probability.integral_laplacePDFReal_Ioi zero_lt_one hy] at hsum
    simp only [sub_zero, div_one] at hsum; linarith

private lemma hasDerivAt_laplaceSoftplus_formula (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.relu t + Real.exp (-|t|) / 2)
      (densityCdf laplacePdf y) y := by
  have hrhs_deriv : ∀ z : ℝ,
      HasDerivAt (fun t : ℝ ↦ t + Real.exp (-t) / 2) (1 - Real.exp (-z) / 2) z := fun z ↦ by
    have h := (hasDerivAt_id z).add
      (((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).div_const 2)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have heq : (fun t : ℝ ↦ Real.relu t + Real.exp (-|t|) / 2) =ᶠ[𝓝 y]
        fun t : ℝ ↦ Real.exp t / 2 := by
      filter_upwards [gt_mem_nhds hy] with t ht
      rw [Real.relu_of_nonpos ht.le, abs_of_neg ht, neg_neg, zero_add]
    rw [densityCdf_laplacePdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    exact ((Real.hasDerivAt_exp y).div_const 2).congr_of_eventuallyEq heq
  · rw [densityCdf_laplacePdf_apply, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl 0 h).elim,
      neg_zero, Real.exp_zero]
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp t / 2) (1 - 1 / 2) 0 :=
        ((Real.hasDerivAt_exp 0).div_const 2).congr_deriv (by norm_num)
      refine (hasDerivAt_iff_tendsto_slope_left_right.mp hexp_d).1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_Iio] at ht
      simp [slope_def_field, Real.relu_of_nonpos ht.le, abs_of_neg ht]
    · have hrhs_d : HasDerivAt (fun t : ℝ ↦ t + Real.exp (-t) / 2) (1 - 1 / 2) 0 :=
        (hrhs_deriv 0).congr_deriv (by norm_num)
      refine (hasDerivAt_iff_tendsto_slope_left_right.mp hrhs_d).2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_Ioi] at ht
      simp [slope_def_field, Real.relu_of_nonneg ht.le, abs_of_pos ht]
  · have heq : (fun t : ℝ ↦ Real.relu t + Real.exp (-|t|) / 2) =ᶠ[𝓝 y]
        fun t : ℝ ↦ t + Real.exp (-t) / 2 := by
      filter_upwards [lt_mem_nhds hy] with t ht
      rw [Real.relu_of_nonneg ht.le, abs_of_pos ht]
    rw [densityCdf_laplacePdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy.le)]
    exact (hrhs_deriv y).congr_of_eventuallyEq heq

/-- Closed-form Laplace softplus identity
`softplusConv laplacePdf x = Real.relu x + exp(-|x|) / 2`. -/
theorem softplusConv_laplacePdf (x : ℝ) :
    softplusConv laplacePdf x = Real.relu x + Real.exp (-|x|) / 2 := by
  have hp := isMeanZeroPdf_laplacePdf
  rw [softplusConv_eq_integral_Iic_densityCdf hp.nonneg hp.integrable hp.integrable_mul_id x]
  have hbot : Tendsto (fun t : ℝ ↦ Real.relu t + Real.exp (-|t|) / 2) atBot (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp t / 2) atBot (𝓝 (0 / 2)) :=
      Real.tendsto_exp_atBot.div_const 2
    rw [zero_div] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    rw [Real.relu_of_nonpos ht.le, abs_of_neg ht, neg_neg, zero_add]
  rw [integral_Iic_of_hasDerivAt_of_tendsto'
    (fun y _ ↦ hasDerivAt_laplaceSoftplus_formula y)
    (integrableOn_densityCdf_Iic hp.nonneg hp.integrable hp.integrable_mul_id x) hbot, sub_zero]

theorem isSoftplusType_softplusConv_laplacePdf :
    IsSoftplusType (softplusConv laplacePdf) :=
  isSoftplusType_softplusConv isMeanZeroPdf_laplacePdf

theorem contDiff_two_softplusConv_laplacePdf :
    ContDiff ℝ 2 (softplusConv laplacePdf) :=
  contDiff_two_softplusConv isMeanZeroPdf_laplacePdf.nonneg isMeanZeroPdf_laplacePdf.integrable
    isMeanZeroPdf_laplacePdf.integrable_mul_id continuous_laplacePdf

/-- Standard mean-zero Gaussian probability density `p(x) = exp(-x^2 / 2) / √(2 π)`. -/
noncomputable def gaussianPdf (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)

theorem gaussianPdf_def :
    gaussianPdf = fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by rfl

@[simp, grind =]
theorem gaussianPdf_apply (x : ℝ) :
    gaussianPdf x = Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by rfl

/-- `gaussianPdf` agrees identically with `ProbabilityTheory.gaussianPDFReal 0 1`. -/
theorem gaussianPdf_eq_gaussianPDFReal :
    gaussianPdf = ProbabilityTheory.gaussianPDFReal 0 1 := by
  ext x; rw [gaussianPdf_apply, ProbabilityTheory.gaussianPDFReal_def]; simp [div_eq_inv_mul]

theorem continuous_gaussianPdf : Continuous gaussianPdf := by
  rw [gaussianPdf_def]
  exact (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)).div_const _

private lemma hasDerivAt_neg_gaussianPdf (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -gaussianPdf t) (y * gaussianPdf y) y := by
  have hsq : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-y) y :=
    ((((hasDerivAt_pow 2 y).neg).div_const 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hexp := (((Real.hasDerivAt_exp (-y ^ 2 / 2)).comp y hsq).div_const
    (Real.sqrt (2 * Real.pi))).neg
  refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp; rw [gaussianPdf_apply]
  · rw [gaussianPdf_apply]; ring

private lemma tendsto_gaussianPdf_atTop : Tendsto gaussianPdf atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hsq : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp h1).atBot_div_const zero_lt_two
  have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi))
      atTop (𝓝 (0 / Real.sqrt (2 * Real.pi))) :=
    (Real.tendsto_exp_atBot.comp hsq).div_const _
  rwa [zero_div, ← gaussianPdf_def] at h0

/-- `gaussianPdf` is a mean-zero probability density function. -/
theorem isMeanZeroPdf_gaussianPdf : IsMeanZeroPdf gaussianPdf := by
  rw [isMeanZeroPdf_iff]
  have hint : Integrable gaussianPdf volume := by
    rw [gaussianPdf_eq_gaussianPDFReal]; exact ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hlim0 : Tendsto (fun t : ℝ ↦ -gaussianPdf t) atTop (𝓝 0) := by
    simpa using tendsto_gaussianPdf_atTop.neg
  have hIoi : IntegrableOn (fun y : ℝ ↦ y * gaussianPdf y) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (fun y _ ↦ hasDerivAt_neg_gaussianPdf y)
      (fun y hy ↦ mul_nonneg (le_of_lt hy) (by rw [gaussianPdf_apply]; positivity)) hlim0
  have hIic : IntegrableOn (fun y : ℝ ↦ y * gaussianPdf y) (Set.Iic 0) volume := by
    rw [integrableOn_Iic_iff_integrableOn_Iio, ← integrable_indicator_iff measurableSet_Iio]
    have hpos_ind : Integrable ((Set.Ioi (0 : ℝ)).indicator fun y ↦ y * gaussianPdf y) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
    refine hpos_ind.comp_neg.neg.congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y < 0
    · have hny : 0 < -y := neg_pos.mpr hy
      simp only [Pi.neg_apply, indicator_of_mem (mem_Ioi.mpr hny),
        indicator_of_mem (mem_Iio.mpr hy), gaussianPdf_apply, neg_sq]
      ring
    · have hny : -y ∉ Set.Ioi (0 : ℝ) := fun h ↦ hy (neg_pos.mp h)
      have hy' : y ∉ Set.Iio (0 : ℝ) := hy
      simp [indicator_of_notMem hny, indicator_of_notMem hy']
  have hmul_int : Integrable (fun y : ℝ ↦ y * gaussianPdf y) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi
  refine ⟨fun y ↦ by rw [gaussianPdf_apply]; positivity, hint, ?_, hmul_int, ?_⟩
  · rw [gaussianPdf_eq_gaussianPDFReal]
    exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
  · exact integral_eq_zero_of_hasDerivAt_of_integrable hasDerivAt_neg_gaussianPdf hmul_int hint.neg

theorem isSoftplusType_softplusConv_gaussianPdf :
    IsSoftplusType (softplusConv gaussianPdf) :=
  isSoftplusType_softplusConv isMeanZeroPdf_gaussianPdf

theorem contDiff_two_softplusConv_gaussianPdf :
    ContDiff ℝ 2 (softplusConv gaussianPdf) :=
  contDiff_two_softplusConv isMeanZeroPdf_gaussianPdf.nonneg isMeanZeroPdf_gaussianPdf.integrable
    isMeanZeroPdf_gaussianPdf.integrable_mul_id continuous_gaussianPdf

private lemma densityCdf_gaussianPdf_eq_erf (x : ℝ) :
    densityCdf gaussianPdf x = (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2 := by
  have hp := isMeanZeroPdf_gaussianPdf
  have hder : ∀ y ∈ Set.Iic x,
      HasDerivAt (fun t : ℝ ↦ (1 + TauCeti.Real.erf (t / Real.sqrt 2)) / 2)
        (gaussianPdf y) y := fun y _ ↦ by
    have h1 := (TauCeti.Real.hasDerivAt_erf (y / Real.sqrt 2)).comp y
      ((hasDerivAt_id y).div_const (Real.sqrt 2))
    have h2 := ((hasDerivAt_const y (1 : ℝ)).add h1).div_const 2
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    have hsq : -(y / Real.sqrt 2) ^ 2 = -y ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; ring
    rw [gaussianPdf_apply, hsq, Real.sqrt_mul zero_le_two Real.pi]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp; ring
  have hbot : Tendsto (fun t : ℝ ↦ (1 + TauCeti.Real.erf (t / Real.sqrt 2)) / 2)
      atBot (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ t / Real.sqrt 2) atBot atBot :=
      tendsto_id.atBot_div_const (Real.sqrt_pos.mpr zero_lt_two)
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (TauCeti.Real.tendsto_erf_atBot.comp hdiv)).div_const 2
    simpa using h
  rw [densityCdf_apply,
    integral_Iic_of_hasDerivAt_of_tendsto' hder hp.integrable.integrableOn hbot, sub_zero]

/-- Closed-form Gaussian softplus formula in terms of `TauCeti.Real.erf`. -/
theorem softplusConv_gaussianPdf_eq_erf (x : ℝ) :
    softplusConv gaussianPdf x =
      (Real.sqrt (Real.pi / 2) * x * TauCeti.Real.erf (x / Real.sqrt 2) +
        Real.exp (-x ^ 2 / 2) + Real.sqrt (Real.pi / 2) * x) / Real.sqrt (2 * Real.pi) := by
  have hp := isMeanZeroPdf_gaussianPdf
  let H : ℝ → ℝ := fun t ↦ t * (1 + TauCeti.Real.erf (t / Real.sqrt 2)) / 2 + gaussianPdf t
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (densityCdf gaussianPdf t) t := fun t ↦ by
    have herf := (TauCeti.Real.hasDerivAt_erf (t / Real.sqrt 2)).comp t
      ((hasDerivAt_id t).div_const (Real.sqrt 2))
    have hprod := ((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).add herf)).div_const 2
    have hg : HasDerivAt gaussianPdf (-(t * gaussianPdf t)) t :=
      ((hasDerivAt_neg_gaussianPdf t).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp; ring)
    have hsum := hprod.add hg
    rw [densityCdf_gaussianPdf_eq_erf t]
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [Pi.add_apply, Function.comp_apply, id_eq]
    have hcancel : t * (0 + 2 / Real.sqrt Real.pi *
        Real.exp (-(t / Real.sqrt 2) ^ 2) * (1 / Real.sqrt 2)) / 2 = t * gaussianPdf t := by
      have hsq : -(t / Real.sqrt 2) ^ 2 = -t ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt zero_le_two]; ring
      rw [gaussianPdf_apply, hsq, Real.sqrt_mul zero_le_two Real.pi]
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp; ring
    linarith [hcancel]
  have hdiff_zero : ∀ t : ℝ, deriv (fun u ↦ softplusConv gaussianPdf u - H u) t = 0 := fun t ↦ by
    have hd := (hasDerivAt_softplusConv hp.nonneg hp.integrable hp.integrable_mul_id t).sub
      (hH_deriv t)
    rw [sub_self] at hd; exact hd.deriv
  have hdiff_fn : Differentiable ℝ (fun u ↦ softplusConv gaussianPdf u - H u) := fun t ↦
    ((hasDerivAt_softplusConv hp.nonneg hp.integrable hp.integrable_mul_id t).sub
      (hH_deriv t)).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff_fn hdiff_zero x 0
  have hlim0 : Tendsto (fun t : ℝ ↦ -gaussianPdf t) atTop (𝓝 0) := by
    simpa using tendsto_gaussianPdf_atTop.neg
  have h0_conv : softplusConv gaussianPdf 0 = gaussianPdf 0 := by
    rw [softplusConv_eq_mul_densityCdf_add_integral_Ioi hp.integrable hp.integrable_mul_id
      hp.integral_mul_id_eq_zero 0, zero_mul, zero_add,
      integral_Ioi_of_hasDerivAt_of_nonneg' (fun y _ ↦ hasDerivAt_neg_gaussianPdf y)
        (fun y hy ↦ mul_nonneg (le_of_lt hy) (hp.nonneg y)) hlim0]
    ring
  have h0_H : H 0 = gaussianPdf 0 := by simp [H]
  have hHx : softplusConv gaussianPdf x = H x := by linarith
  rw [hHx]; dsimp only [H]
  rw [gaussianPdf_apply, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two Real.pi]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp; ring_nf; rw [Real.sq_sqrt zero_le_two]; ring

/-- Closed-form Gaussian softplus formula written with the explicit error-function interval
integral. -/
theorem softplusConv_gaussianPdf_eq_intervalIntegral (x : ℝ) :
    softplusConv gaussianPdf x =
      (x * (∫ t in (0 : ℝ)..(x / Real.sqrt 2), (2 / Real.sqrt Real.pi) * Real.exp (-t ^ 2)) +
        Real.exp (-x ^ 2 / 2) * Real.sqrt (2 / Real.pi) + x) / 2 := by
  rw [softplusConv_gaussianPdf_eq_erf x]
  set I : ℝ := TauCeti.Real.erf (x / Real.sqrt 2)
  set E : ℝ := Real.exp (-x ^ 2 / 2)
  have hI : I = ∫ t in (0 : ℝ)..(x / Real.sqrt 2),
      (2 / Real.sqrt Real.pi) * Real.exp (-t ^ 2) := by
    rw [intervalIntegral.integral_const_mul, ← TauCeti.Real.erf_def]
  rw [← hI, Real.sqrt_div Real.pi_pos.le, Real.sqrt_div zero_le_two,
    Real.sqrt_mul zero_le_two Real.pi]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [h2sq]
  linear_combination (Real.sqrt Real.pi * x * (I + 1)) * h2sq.symm + E * h2cube.symm

end Papers.arxiv_2012_05942
