module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Alexey A. Naumov, and
Vladimir V. Ulyanov, "Two-sided inequalities for the density function's maximum of weighted sum
of chi-square variables", arXiv:2012.10747 (v1, 2020-12-19), https://arxiv.org/abs/2012.10747.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2012_10747.WeightedChiSqDefs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Explicit Density Formulas and Convolution Representations for Weighted Chi-Squared Sums

Explicit probability density formulas, two-weight convolution identities, density-supremum
evaluations, general `2 ≤ n` essential-supremum finiteness, and the rescaled half-line convolution
representation for weighted sums of shifted and centered squared standard normal random variables
from Sergey G. Bobkov, Alexey A. Naumov, and Vladimir V. Ulyanov, *Two-sided inequalities for the
density function's maximum of weighted sum of chi-square variables*
(`BNU_Arxiv_2020.tex`, `arXiv:2012.10747v1`).

## Main declarations

* `ProbabilityTheory.noncentralSqGaussianPDFReal`,
  `ProbabilityTheory.noncentralSqGaussianPDFReal_def`,
  `ProbabilityTheory.noncentralSqGaussianPDFReal_of_pos`,
  `ProbabilityTheory.noncentralSqGaussianPDFReal_of_nonpos`,
  `ProbabilityTheory.noncentralSqGaussianPDFReal_nonneg`,
  `ProbabilityTheory.measurable_noncentralSqGaussianPDFReal`,
  `ProbabilityTheory.noncentralSqGaussianPDFReal_le_inv_sqrt`,
  `ProbabilityTheory.hasLaw_map_sub_sq_withDensity`,
  `ProbabilityTheory.integrable_noncentralSqGaussianPDFReal`,
  `ProbabilityTheory.integral_noncentralSqGaussianPDFReal_eq_one`,
  `ProbabilityTheory.hasLaw_const_mul_sub_sq_withDensity`:
  explicit folded-and-squared Gaussian density of `(Z - b) ^ 2` and `c * (Z - b) ^ 2`.
* `ProbabilityTheory.centralOneWeightPDFReal`, `ProbabilityTheory.centralOneWeightPDFReal_def`,
  `ProbabilityTheory.centralOneWeightPDFReal_of_pos`,
  `ProbabilityTheory.centralOneWeightPDFReal_of_nonpos`,
  `ProbabilityTheory.centralOneWeightPDFReal_nonneg`,
  `ProbabilityTheory.measurable_centralOneWeightPDFReal`,
  `ProbabilityTheory.continuousOn_centralOneWeightPDFReal_Ioi`,
  `ProbabilityTheory.hasLaw_central_one_withDensity`,
  `ProbabilityTheory.integrable_centralOneWeightPDFReal`,
  `ProbabilityTheory.densityEssSup_central_one_eq_top`:
  single-weight centered density of `λ Z²` and divergence of its essential supremum `M(λ Z²) = ∞`.
* `ProbabilityTheory.integral_inv_sqrt_one_sub_mul_eq_pi`,
  `ProbabilityTheory.twoWeightCentralPDFReal`, `ProbabilityTheory.twoWeightCentralPDFReal_def`,
  `ProbabilityTheory.twoWeightCentralPDFReal_of_pos`,
  `ProbabilityTheory.twoWeightCentralPDFReal_of_nonpos`,
  `ProbabilityTheory.twoWeightCentralPDFReal_nonneg`,
  `ProbabilityTheory.hasLaw_central_two_withDensity`,
  `ProbabilityTheory.continuousOn_twoWeightCentralPDFReal_Ioi`,
  `ProbabilityTheory.twoWeightCentralPDFReal_le`,
  `ProbabilityTheory.densityEssSup_central_two`,
  `ProbabilityTheory.densityMax_central_two`,
  `ProbabilityTheory.central_two_bounds`:
  exact `Beta(1/2, 1/2)` integral `π`, two-weight centered convolution density, exact maximum
  `(2 √(λ₁ λ₂))⁻¹`, and sharp `(A₁ A₂)^{-1/4}` bounds for `n = 2`.
* `ProbabilityTheory.densityEssSup_noncentral_two_le`,
  `ProbabilityTheory.densityEssSup_weightedChiSq_le_pair`,
  `ProbabilityTheory.densityEssSup_weightedChiSq_ne_top`:
  noncentral two-weight essential-supremum bound `(2 √(λ₁ λ₂))⁻¹` and finiteness of
  `densityEssSup (P.map (weightedChiSq Z lam a))` for all `2 ≤ n` and arbitrary shifts.
* `ProbabilityTheory.convLowPDFReal`, `ProbabilityTheory.convLowPDFReal_def`,
  `ProbabilityTheory.convLowPDFReal_of_pos`, `ProbabilityTheory.convLowPDFReal_of_nonpos`,
  `ProbabilityTheory.convLowPDFReal_nonneg`,
  `ProbabilityTheory.hasLaw_convLow_withDensity`,
  `ProbabilityTheory.continuousOn_convLowPDFReal_Ioi`,
  `ProbabilityTheory.densityEssSup_convLow_eq`,
  `ProbabilityTheory.densityEssSup_convLow_ne_top`,
  `ProbabilityTheory.convLowPDFReal_le_densityMax`,
  `ProbabilityTheory.densityMax_convLow_le_of_forall_le`:
  rescaled half-line convolution density `p(x √A₂)` for `λ₀ Z₀² + √A₂ ξ`, continuity on `(0, ∞)`,
  and upper/lower bridges to `densityEssSup` and `densityMax`.

## Source correspondence

* `BNU_Arxiv_2020.tex` (`arXiv:2012.10747v1`):
  - Section 4 (`\label{1}`, lines 427–436): single-weight centered density and `M(λ₁ Z₁²) = ∞`
    (`ProbabilityTheory.centralOneWeightPDFReal`,
    `ProbabilityTheory.hasLaw_central_one_withDensity`,
    `ProbabilityTheory.densityEssSup_central_one_eq_top`), together with the shifted single-weight
    density (`ProbabilityTheory.noncentralSqGaussianPDFReal`,
    `ProbabilityTheory.hasLaw_const_mul_sub_sq_withDensity`).
  - Section 4 (`\label{conv}`, lines 437–454 and 481–490): two-weight centered convolution formula,
    exact maximum `(2 √(λ₁ λ₂))⁻¹`, two-sided `(A₁ A₂)^{-1/4}` bounds, and general `2 ≤ n`
    boundedness (`ProbabilityTheory.integral_inv_sqrt_one_sub_mul_eq_pi`,
    `ProbabilityTheory.twoWeightCentralPDFReal`, `ProbabilityTheory.hasLaw_central_two_withDensity`,
    `ProbabilityTheory.densityMax_central_two`, `ProbabilityTheory.central_two_bounds`,
    `ProbabilityTheory.densityEssSup_noncentral_two_le`,
    `ProbabilityTheory.densityEssSup_weightedChiSq_ne_top`).
  - Section 4 (`\label{convlow}`, lines 495–518 and 558–577): rescaled half-line convolution
    representation `p(x √A₂)` and pointwise supremum characterization
    (`ProbabilityTheory.convLowPDFReal`, `ProbabilityTheory.hasLaw_convLow_withDensity`,
    `ProbabilityTheory.continuousOn_convLowPDFReal_Ioi`,
    `ProbabilityTheory.densityEssSup_convLow_eq`,
    `ProbabilityTheory.convLowPDFReal_le_densityMax`,
    `ProbabilityTheory.densityMax_convLow_le_of_forall_le`).

## Formalization notes

* In Section 4 (`BNU_Arxiv_2020.tex`, `arXiv:2012.10747v1`,
  line 431), the displayed `n = 1` density writes `(2π λ₁)^{-1/2} e^{-x/(2λ₁)}` with the factor `x`
  omitted under the square root; differentiating `F(x)` on line 430 and the unboundedness near `0`
  stated on line 434 use `(2π λ₁ x)^{-1/2} e^{-x/(2λ₁)}` (as in lines 440 and 505), which is what
  `Papers.«arxiv_2012_10747».centralOneWeightPDFReal` formalizes.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology Interval

namespace Papers.«arxiv_2012_10747»

/-! ### Shifted and centered single-weight squared-Gaussian densities -/

private lemma map_const_mul_withDensity_ofReal {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (g y)).map (fun y ↦ c * y) =
      volume.withDensity fun x ↦ ENNReal.ofReal (c⁻¹ * g (c⁻¹ * x)) := by
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')
  have hfn : (fun y : ℝ ↦ c * y) = fun y ↦ 0 + A y := by ext y; simp [A]
  have hAlin : (A : ℝ →ₗ[ℝ] ℝ) = c • LinearMap.id := by ext; simp [A]
  have hdet : LinearMap.det (A : ℝ →ₗ[ℝ] ℝ) = c := by
    rw [hAlin, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  have hAsymm : ∀ x : ℝ, A.symm x = c⁻¹ * x := fun x ↦ by
    have h := A.apply_symm_apply x
    simp only [A, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_mk0, smul_eq_mul] at h
    exact (eq_inv_mul_iff_mul_eq₀ hc.ne').mpr h
  rw [hfn, Measure.map_affine_withDensity volume A 0]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hdet, sub_zero, hAsymm x, abs_of_pos (inv_pos.mpr hc),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]

private lemma aemeasurable_of_map_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} {f : ℝ → ℝ≥0∞} (h : P.map ξ = volume.withDensity f) :
    AEMeasurable ξ P := by
  by_contra hnot
  have hdirac := Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero P)
  have h1 : (P.map ξ) {Classical.ofNonempty} = 1 := by
    rw [hdirac, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  have h0 : (P.map ξ) {Classical.ofNonempty} = 0 := by
    rw [h]
    exact withDensity_absolutelyContinuous volume f (measure_singleton _)
  exact one_ne_zero (h1.symm.trans h0)

/-- Explicit Lebesgue probability density function of `(Z - b) ^ 2` for `Z ~ N(0, 1)`. -/
noncomputable def noncentralSqGaussianPDFReal (b x : ℝ) : ℝ :=
  if 0 < x then
    (2 * Real.sqrt (2 * Real.pi * x))⁻¹ *
      (Real.exp (-(Real.sqrt x + b) ^ 2 / 2) + Real.exp (-(-Real.sqrt x + b) ^ 2 / 2))
  else 0

/-- Unfolding formula for `ProbabilityTheory.noncentralSqGaussianPDFReal`. -/
theorem noncentralSqGaussianPDFReal_def (b x : ℝ) :
    noncentralSqGaussianPDFReal b x =
      if 0 < x then
        (2 * Real.sqrt (2 * Real.pi * x))⁻¹ *
          (Real.exp (-(Real.sqrt x + b) ^ 2 / 2) + Real.exp (-(-Real.sqrt x + b) ^ 2 / 2))
      else 0 :=
  rfl

/-- Positive-argument evaluation of `ProbabilityTheory.noncentralSqGaussianPDFReal`. -/
theorem noncentralSqGaussianPDFReal_of_pos (b : ℝ) {x : ℝ} (hx : 0 < x) :
    noncentralSqGaussianPDFReal b x =
      (2 * Real.sqrt (2 * Real.pi * x))⁻¹ *
        (Real.exp (-(Real.sqrt x + b) ^ 2 / 2) + Real.exp (-(-Real.sqrt x + b) ^ 2 / 2)) := by
  rw [noncentralSqGaussianPDFReal_def, ite_eq_left hx]

@[simp, grind =]
theorem noncentralSqGaussianPDFReal_of_nonpos {b x : ℝ} (hx : x ≤ 0) :
    noncentralSqGaussianPDFReal b x = 0 := by
  rw [noncentralSqGaussianPDFReal_def, ite_eq_right (not_lt.mpr hx)]

/-- `ProbabilityTheory.noncentralSqGaussianPDFReal` is everywhere nonnegative. -/
theorem noncentralSqGaussianPDFReal_nonneg (b x : ℝ) :
    0 ≤ noncentralSqGaussianPDFReal b x := by
  rw [noncentralSqGaussianPDFReal_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- `ProbabilityTheory.noncentralSqGaussianPDFReal b` is Borel measurable. -/
@[fun_prop]
theorem measurable_noncentralSqGaussianPDFReal (b : ℝ) :
    Measurable (noncentralSqGaussianPDFReal b) := by
  unfold noncentralSqGaussianPDFReal
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Pointwise upper bound `noncentralSqGaussianPDFReal b x ≤ (√(2π x))⁻¹` on `(0, ∞)`. -/
theorem noncentralSqGaussianPDFReal_le_inv_sqrt (b x : ℝ) :
    noncentralSqGaussianPDFReal b x ≤
      if 0 < x then (Real.sqrt (2 * Real.pi * x))⁻¹ else 0 := by
  rw [noncentralSqGaussianPDFReal_def]
  split_ifs with hx
  · have he₁ : Real.exp (-(Real.sqrt x + b) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (Real.sqrt x + b)])
    have he₂ : Real.exp (-(-Real.sqrt x + b) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (-Real.sqrt x + b)])
    calc
      (2 * Real.sqrt (2 * Real.pi * x))⁻¹ *
          (Real.exp (-(Real.sqrt x + b) ^ 2 / 2) + Real.exp (-(-Real.sqrt x + b) ^ 2 / 2))
          ≤ (2 * Real.sqrt (2 * Real.pi * x))⁻¹ * 2 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (Real.sqrt (2 * Real.pi * x))⁻¹ := by rw [mul_inv]; ring
  · exact le_rfl

/-- Under `gaussianReal 0 1`, the map `z ↦ (z - b) ^ 2` has Lebesgue density
`ProbabilityTheory.noncentralSqGaussianPDFReal b`. -/
theorem hasLaw_map_sub_sq_withDensity (b : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ (z - b) ^ 2) =
      volume.withDensity fun x ↦ ENNReal.ofReal (noncentralSqGaussianPDFReal b x) := by
  have hsub_map : (gaussianReal 0 1).map (fun z : ℝ ↦ z - b) = gaussianReal (-b) 1 := by
    simpa only [id_eq, zero_sub] using
      (gaussianReal_sub_const (HasLaw.id (μ := gaussianReal 0 1)) b).map_eq
  have hcomp :
      (fun z : ℝ ↦ (z - b) ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ (|·|) ∘ fun z : ℝ ↦ z - b := by
    ext z; simp [sq_abs]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), hsub_map,
    gaussianReal_of_var_ne_zero (-b) one_ne_zero,
    TauCeti.Probability.map_abs_withDensity (measurable_gaussianPDF (-b) 1),
    withDensity_indicator measurableSet_Ioi]
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (noncentralSqGaussianPDFReal b x)
  have hweight :
      (fun t : ℝ ↦ gaussianPDF (-b) 1 t + gaussianPDF (-b) 1 (-t)) =ᵐ[volume.restrict (Ioi 0)]
        fun t ↦ ENNReal.ofReal (2 * t) * f (t ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have h2t_nn : 0 ≤ 2 * t := by positivity
    dsimp only [gaussianPDF, f]
    rw [← ENNReal.ofReal_add (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul h2t_nn]
    congr 1
    simp_rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_neg_eq_add]
    rw [noncentralSqGaussianPDFReal_of_pos b (sq_pos_of_pos ht_pos),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq ht_pos.le]
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  rw [withDensity_congr_ae hweight, TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi f,
    ← withDensity_indicator measurableSet_Ioi]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ioi (0 : ℝ)
  · exact Set.indicator_of_mem hx f
  · simp [f, Set.indicator_of_notMem hx, noncentralSqGaussianPDFReal_of_nonpos (not_lt.mp hx)]

private lemma lintegral_noncentralSqGaussianPDFReal_eq_one (b : ℝ) :
    ∫⁻ x, ENNReal.ofReal (noncentralSqGaussianPDFReal b x) ∂volume = 1 := by
  have huniv : ((gaussianReal 0 1).map (fun z : ℝ ↦ (z - b) ^ 2)) Set.univ = 1 := measure_univ
  rwa [hasLaw_map_sub_sq_withDensity b, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv

/-- `ProbabilityTheory.noncentralSqGaussianPDFReal b` is Lebesgue integrable on `ℝ`. -/
theorem integrable_noncentralSqGaussianPDFReal (b : ℝ) :
    Integrable (noncentralSqGaussianPDFReal b) volume := by
  refine ⟨(measurable_noncentralSqGaussianPDFReal b).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (noncentralSqGaussianPDFReal_nonneg b)),
    lintegral_noncentralSqGaussianPDFReal_eq_one b]
  exact ENNReal.one_lt_top

/-- `ProbabilityTheory.noncentralSqGaussianPDFReal b` integrates to `1` over `ℝ`. -/
theorem integral_noncentralSqGaussianPDFReal_eq_one (b : ℝ) :
    ∫ x, noncentralSqGaussianPDFReal b x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (noncentralSqGaussianPDFReal_nonneg b))
      (measurable_noncentralSqGaussianPDFReal b).aestronglyMeasurable,
    lintegral_noncentralSqGaussianPDFReal_eq_one b, ENNReal.toReal_one]

/-- Explicit Lebesgue density of `c * (Z - b) ^ 2` for `0 < c` and a standard Gaussian `Z`. -/
theorem hasLaw_const_mul_sub_sq_withDensity {c : ℝ} (hc : 0 < c) (b : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P.map (fun ω ↦ c * (Z ω - b) ^ 2) =
      volume.withDensity fun x ↦
        ENNReal.ofReal (c⁻¹ * noncentralSqGaussianPDFReal b (c⁻¹ * x)) := by
  have hfn :
      (fun ω ↦ c * (Z ω - b) ^ 2) = ((fun y : ℝ ↦ c * y) ∘ fun z : ℝ ↦ (z - b) ^ 2) ∘ Z := rfl
  rw [hfn, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable, hZ.map_eq,
    ← Measure.map_map (by fun_prop) (by fun_prop), hasLaw_map_sub_sq_withDensity b,
    map_const_mul_withDensity_ofReal hc]

/-- Centered single-weight chi-square density `(√(2π λ x))⁻¹ * exp(-x / (2 λ))` on `(0, ∞)`. -/
noncomputable def centralOneWeightPDFReal (lam x : ℝ) : ℝ :=
  if 0 < x then (Real.sqrt (2 * Real.pi * lam * x))⁻¹ * Real.exp (-x / (2 * lam)) else 0

/-- Unfolding formula for `ProbabilityTheory.centralOneWeightPDFReal`. -/
theorem centralOneWeightPDFReal_def (lam x : ℝ) :
    centralOneWeightPDFReal lam x =
      if 0 < x then (Real.sqrt (2 * Real.pi * lam * x))⁻¹ * Real.exp (-x / (2 * lam)) else 0 :=
  rfl

/-- Positive-argument evaluation of `ProbabilityTheory.centralOneWeightPDFReal`. -/
theorem centralOneWeightPDFReal_of_pos (lam : ℝ) {x : ℝ} (hx : 0 < x) :
    centralOneWeightPDFReal lam x =
      (Real.sqrt (2 * Real.pi * lam * x))⁻¹ * Real.exp (-x / (2 * lam)) := by
  rw [centralOneWeightPDFReal_def, ite_eq_left hx]

@[simp, grind =]
theorem centralOneWeightPDFReal_of_nonpos {lam x : ℝ} (hx : x ≤ 0) :
    centralOneWeightPDFReal lam x = 0 := by
  rw [centralOneWeightPDFReal_def, ite_eq_right (not_lt.mpr hx)]

/-- `ProbabilityTheory.centralOneWeightPDFReal` is everywhere nonnegative. -/
theorem centralOneWeightPDFReal_nonneg (lam x : ℝ) : 0 ≤ centralOneWeightPDFReal lam x := by
  rw [centralOneWeightPDFReal_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- `ProbabilityTheory.centralOneWeightPDFReal lam` is Borel measurable. -/
@[fun_prop]
theorem measurable_centralOneWeightPDFReal (lam : ℝ) :
    Measurable (centralOneWeightPDFReal lam) := by
  unfold centralOneWeightPDFReal
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- `ProbabilityTheory.centralOneWeightPDFReal lam` is continuous on `(0, ∞)`. -/
theorem continuousOn_centralOneWeightPDFReal_Ioi (lam : ℝ) :
    ContinuousOn (centralOneWeightPDFReal lam) (Set.Ioi 0) := by
  rcases lt_or_ge 0 lam with hlam | hlam
  · refine ContinuousOn.congr ?_ fun x hx ↦ centralOneWeightPDFReal_of_pos lam hx
    refine ContinuousOn.mul ?_ (by fun_prop)
    refine ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    have hnp : 2 * Real.pi * lam * x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlam) hx_pos.le
    rw [centralOneWeightPDFReal_of_pos lam hx_pos, Real.sqrt_eq_zero_of_nonpos hnp, inv_zero,
      zero_mul]

private lemma inv_mul_noncentralSqGaussianPDFReal_zero {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    lam⁻¹ * noncentralSqGaussianPDFReal 0 (lam⁻¹ * x) = centralOneWeightPDFReal lam x := by
  by_cases hx : 0 < x
  · have hlx : 0 < lam⁻¹ * x := mul_pos (inv_pos.mpr hlam) hx
    rw [noncentralSqGaussianPDFReal_of_pos 0 hlx, centralOneWeightPDFReal_of_pos lam hx]
    have hsq : Real.sqrt (lam⁻¹ * x) ^ 2 = lam⁻¹ * x := Real.sq_sqrt hlx.le
    have hrad :
        lam * Real.sqrt (2 * Real.pi * (lam⁻¹ * x)) = Real.sqrt (2 * Real.pi * lam * x) := by
      calc
        lam * Real.sqrt (2 * Real.pi * (lam⁻¹ * x))
            = Real.sqrt (lam ^ 2) * Real.sqrt (2 * Real.pi * (lam⁻¹ * x)) := by
              rw [Real.sqrt_sq hlam.le]
        _ = Real.sqrt (lam ^ 2 * (2 * Real.pi * (lam⁻¹ * x))) :=
              (Real.sqrt_mul (sq_nonneg lam) _).symm
        _ = Real.sqrt (2 * Real.pi * lam * x) := by
              congr 1; have := hlam.ne'; field_simp
    have hexp : -(lam⁻¹ * x) / 2 = -x / (2 * lam) := by have := hlam.ne'; field_simp
    simp only [add_zero, neg_sq, hsq, hexp]
    rw [← hrad]
    ring_nf
  · have hx_le : x ≤ 0 := not_lt.mp hx
    have hlx_le : lam⁻¹ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hlam.le) hx_le
    simp [hx_le, hlx_le]

/-- Explicit Lebesgue density of `lam * Z ^ 2` for `0 < lam` and `Z ~ N(0, 1)`. -/
theorem hasLaw_central_one_withDensity {lam : ℝ} (hlam : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P.map (fun ω ↦ lam * Z ω ^ 2) =
      volume.withDensity fun x ↦ ENNReal.ofReal (centralOneWeightPDFReal lam x) := by
  simpa only [sub_zero, inv_mul_noncentralSqGaussianPDFReal_zero hlam] using
    hasLaw_const_mul_sub_sq_withDensity hlam 0 hZ

/-- For `0 < lam`, `ProbabilityTheory.centralOneWeightPDFReal lam` is Lebesgue integrable on `ℝ`. -/
theorem integrable_centralOneWeightPDFReal {lam : ℝ} (hlam : 0 < lam) :
    Integrable (centralOneWeightPDFReal lam) volume := by
  have heq : centralOneWeightPDFReal lam =
      fun x ↦ lam⁻¹ * noncentralSqGaussianPDFReal 0 (lam⁻¹ * x) :=
    funext fun x ↦ (inv_mul_noncentralSqGaussianPDFReal_zero hlam x).symm
  rw [heq]
  exact ((integrable_noncentralSqGaussianPDFReal 0).comp_mul_left'
    (inv_ne_zero hlam.ne')).const_mul lam⁻¹

/-- For a single positive weight `0 < lam` and `Z ~ N(0, 1)`, the essential density supremum of
`lam * Z ^ 2` is `⊤` since the density diverges as `x → 0+`. -/
theorem densityEssSup_central_one_eq_top {lam : ℝ} (hlam : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    densityEssSup (P.map (fun ω ↦ lam * Z ω ^ 2)) = ⊤ := by
  rw [hasLaw_central_one_withDensity hlam hZ,
    densityEssSup_withDensity_of_continuousOn_Ioi (continuousOn_centralOneWeightPDFReal_Ioi lam)
      (centralOneWeightPDFReal_nonneg lam) fun _ hx ↦ centralOneWeightPDFReal_of_nonpos hx]
  by_contra hne
  set S := ⨆ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (centralOneWeightPDFReal lam x)
  let B : ℝ := max S.toReal 1 + 1
  have hB_pos : 0 < B := by positivity
  let x₀ : ℝ := min (2 * lam) ((2 * Real.pi * lam * (B * Real.exp 1) ^ 2)⁻¹)
  have hx₀_pos : 0 < x₀ := lt_min (by positivity) (by positivity)
  have hexp : Real.exp (-1) ≤ Real.exp (-x₀ / (2 * lam)) := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * lam)]
    linarith [min_le_left (2 * lam) ((2 * Real.pi * lam * (B * Real.exp 1) ^ 2)⁻¹)]
  have hrad_le : Real.sqrt (2 * Real.pi * lam * x₀) ≤ (B * Real.exp 1)⁻¹ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hmul : 2 * Real.pi * lam * x₀ ≤
        2 * Real.pi * lam * (2 * Real.pi * lam * (B * Real.exp 1) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    refine hmul.trans_eq ?_
    have hc_ne : 2 * Real.pi * lam ≠ 0 := by positivity
    have hb_ne : B * Real.exp 1 ≠ 0 := by positivity
    field_simp
  have hinv_ge : B * Real.exp 1 ≤ (Real.sqrt (2 * Real.pi * lam * x₀))⁻¹ :=
    (le_inv_comm₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))).mpr hrad_le
  have hval_ge : B ≤ centralOneWeightPDFReal lam x₀ := by
    rw [centralOneWeightPDFReal_of_pos lam hx₀_pos]
    calc
      B = B * Real.exp 1 * Real.exp (-1) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ (Real.sqrt (2 * Real.pi * lam * x₀))⁻¹ * Real.exp (-x₀ / (2 * lam)) :=
          mul_le_mul hinv_ge hexp (by positivity) (by positivity)
  have hle_S : ENNReal.ofReal B ≤ S :=
    (ENNReal.ofReal_le_ofReal hval_ge).trans
      (le_biSup (fun x ↦ ENNReal.ofReal (centralOneWeightPDFReal lam x))
        (Set.mem_Ioi.mpr hx₀_pos))
  have hB_le : B ≤ S.toReal := by
    simpa only [ENNReal.toReal_ofReal hB_pos.le] using ENNReal.toReal_mono hne hle_S
  linarith [le_max_left S.toReal 1]

/-! ### Exact `n = 2` convolution formula and `2 ≤ n` density-supremum finiteness -/

private lemma lintegral_inv_sqrt_one_sub_mul_Ioc :
    ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((Real.sqrt ((1 - t) * t))⁻¹) ∂volume =
      ENNReal.ofReal Real.pi := by
  let s : Set ℝ := Set.Ioo 0 (Real.pi / 2)
  let φ : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2
  let φ' : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ * Real.cos θ
  have himage : φ '' s = Set.Ioo (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hsin_lt : Real.sin θ < 1 := by
        calc
          Real.sin θ < Real.sin (Real.pi / 2) :=
            Real.strictMonoOn_sin ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
              ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2
          _ = 1 := Real.sin_pi_div_two
      exact ⟨sq_pos_of_pos hsin_pos, by nlinarith⟩
    · rintro ⟨ht₀, ht₁⟩
      have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht₀
      have hrt_lt : Real.sqrt t < 1 := by rwa [Real.sqrt_lt' zero_lt_one, one_pow]
      refine ⟨Real.arcsin (Real.sqrt t), ⟨Real.arcsin_pos.mpr hrt_pos,
        Real.arcsin_lt_pi_div_two.mpr hrt_lt⟩, ?_⟩
      dsimp [φ]
      rw [Real.sin_arcsin (by linarith) hrt_lt.le, Real.sq_sqrt ht₀.le]
  have hinj : InjOn φ s := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hs₁ : 0 < Real.sin θ₁ :=
      Real.sin_pos_of_pos_of_lt_pi hθ₁.1 (by linarith [hθ₁.2, Real.pi_pos])
    have hs₂ : 0 < Real.sin θ₂ :=
      Real.sin_pos_of_pos_of_lt_pi hθ₂.1 (by linarith [hθ₂.2, Real.pi_pos])
    have hsq : Real.sin θ₁ ^ 2 = Real.sin θ₂ ^ 2 := heq
    exact Real.strictMonoOn_sin.injOn ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2.le⟩
      ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2.le⟩ (by nlinarith)
  have hderiv : ∀ θ ∈ s, HasDerivWithinAt φ (φ' θ) s θ := fun θ _ ↦ by
    have hd : HasDerivAt φ (φ' θ) θ := by
      convert (Real.hasDerivAt_sin θ).pow 2 using 1
      simp [φ']
    exact hd.hasDerivWithinAt
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← himage,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  have hcongr :
      (fun θ : ℝ ↦ ENNReal.ofReal |φ' θ| * ENNReal.ofReal ((Real.sqrt ((1 - φ θ) * φ θ))⁻¹)) =ᵐ[
        volume.restrict s] fun _ ↦ ENNReal.ofReal 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hφ'_pos : 0 < φ' θ := by dsimp [φ']; positivity
    have hrad : Real.sqrt ((1 - φ θ) * φ θ) = Real.cos θ * Real.sin θ := by
      have h1 : 1 - φ θ = Real.cos θ ^ 2 := by
        dsimp [φ]; linarith [Real.sin_sq_add_cos_sq θ]
      have hsq : (1 - φ θ) * φ θ = (Real.cos θ * Real.sin θ) ^ 2 := by
        dsimp [φ] at h1 ⊢; rw [h1]; ring
      rw [hsq, Real.sqrt_sq (mul_pos hcos_pos hsin_pos).le]
    rw [abs_of_pos hφ'_pos, hrad, ← ENNReal.ofReal_mul hφ'_pos.le]
    congr 1
    dsimp [φ']
    have hs_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
    have hc_ne : Real.cos θ ≠ 0 := hcos_pos.ne'
    field_simp
  rw [lintegral_congr_ae hcongr, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  ring

private lemma integrableOn_inv_sqrt_one_sub_mul_Ioc :
    IntegrableOn (fun t : ℝ ↦ (Real.sqrt ((1 - t) * t))⁻¹) (Set.Ioc 0 1) volume := by
  refine ⟨(by fun_prop : Measurable fun t : ℝ ↦ (Real.sqrt ((1 - t) * t))⁻¹).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity),
    lintegral_inv_sqrt_one_sub_mul_Ioc]
  exact ENNReal.ofReal_lt_top

private lemma intervalIntegrable_inv_sqrt_one_sub_mul :
    IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt ((1 - t) * t))⁻¹) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    integrableOn_inv_sqrt_one_sub_mul_Ioc

/-- Exact `Beta(1/2, 1/2)` Euler integral `∫ t in 0..1, (√((1 - t) * t))⁻¹ = π`. -/
theorem integral_inv_sqrt_one_sub_mul_eq_pi :
    ∫ t in (0 : ℝ)..1, (Real.sqrt ((1 - t) * t))⁻¹ = Real.pi := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
      integrableOn_inv_sqrt_one_sub_mul_Ioc.aestronglyMeasurable,
    lintegral_inv_sqrt_one_sub_mul_Ioc, ENNReal.toReal_ofReal Real.pi_pos.le]

private lemma sqrt_twoWeight_mul {lam₁ lam₂ x t : ℝ} (hl₁ : 0 < lam₁) (hl₂ : 0 < lam₂)
    (hx : 0 < x) (ht₁ : t < 1) :
    Real.sqrt (2 * Real.pi * lam₁ * (x - x * t)) * Real.sqrt (2 * Real.pi * lam₂ * (x * t)) =
      2 * Real.pi * x * Real.sqrt (lam₁ * lam₂) * Real.sqrt ((1 - t) * t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  have hx1t_nn : 0 ≤ 2 * Real.pi * lam₁ * (x - x * t) := by
    have : x - x * t = x * (1 - t) := by ring
    rw [this]
    positivity
  rw [← Real.sqrt_mul hx1t_nn]
  have hprod :
      2 * Real.pi * lam₁ * (x - x * t) * (2 * Real.pi * lam₂ * (x * t)) =
        (2 * Real.pi * x) ^ 2 * ((lam₁ * lam₂) * ((1 - t) * t)) := by ring
  rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity)]
  ring

/-- Centered two-weight chi-square density on `(0, ∞)` represented as a `[0, 1]` Euler integral. -/
noncomputable def twoWeightCentralPDFReal (lam₁ lam₂ x : ℝ) : ℝ :=
  if 0 < x then
    (2 * Real.pi * Real.sqrt (lam₁ * lam₂))⁻¹ *
      ∫ t in (0 : ℝ)..1,
        (Real.sqrt ((1 - t) * t))⁻¹ * Real.exp (-(x / 2) * ((1 - t) / lam₁ + t / lam₂))
  else 0

/-- Unfolding formula for `ProbabilityTheory.twoWeightCentralPDFReal`. -/
theorem twoWeightCentralPDFReal_def (lam₁ lam₂ x : ℝ) :
    twoWeightCentralPDFReal lam₁ lam₂ x =
      if 0 < x then
        (2 * Real.pi * Real.sqrt (lam₁ * lam₂))⁻¹ *
          ∫ t in (0 : ℝ)..1,
            (Real.sqrt ((1 - t) * t))⁻¹ * Real.exp (-(x / 2) * ((1 - t) / lam₁ + t / lam₂))
      else 0 :=
  rfl

/-- Positive-argument evaluation of `ProbabilityTheory.twoWeightCentralPDFReal`. -/
theorem twoWeightCentralPDFReal_of_pos (lam₁ lam₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    twoWeightCentralPDFReal lam₁ lam₂ x =
      (2 * Real.pi * Real.sqrt (lam₁ * lam₂))⁻¹ *
        ∫ t in (0 : ℝ)..1,
          (Real.sqrt ((1 - t) * t))⁻¹ * Real.exp (-(x / 2) * ((1 - t) / lam₁ + t / lam₂)) := by
  rw [twoWeightCentralPDFReal_def, ite_eq_left hx]

@[simp, grind =]
theorem twoWeightCentralPDFReal_of_nonpos {lam₁ lam₂ x : ℝ} (hx : x ≤ 0) :
    twoWeightCentralPDFReal lam₁ lam₂ x = 0 := by
  rw [twoWeightCentralPDFReal_def, ite_eq_right (not_lt.mpr hx)]

/-- `ProbabilityTheory.twoWeightCentralPDFReal` is everywhere nonnegative. -/
theorem twoWeightCentralPDFReal_nonneg (lam₁ lam₂ x : ℝ) :
    0 ≤ twoWeightCentralPDFReal lam₁ lam₂ x := by
  rw [twoWeightCentralPDFReal_def]
  split_ifs
  · refine mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ by positivity)
  · exact le_rfl

/-- Convolution density formula for `lam₁ * Z₁ ^ 2 + lam₂ * Z₂ ^ 2` with independent standard
Gaussian variables `Z₁, Z₂` and positive weights `0 < lam₁`, `0 < lam₂`. -/
theorem hasLaw_central_two_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : Ω → ℝ} (h12 : IndepFun Z₁ Z₂ P)
    (hZ₁ : HasLaw Z₁ (gaussianReal 0 1) P) (hZ₂ : HasLaw Z₂ (gaussianReal 0 1) P)
    {lam₁ lam₂ : ℝ} (hl₁ : 0 < lam₁) (hl₂ : 0 < lam₂) :
    P.map (fun ω ↦ lam₁ * Z₁ ω ^ 2 + lam₂ * Z₂ ω ^ 2) =
      volume.withDensity fun x ↦ ENNReal.ofReal (twoWeightCentralPDFReal lam₁ lam₂ x) := by
  have : IsProbabilityMeasure P := hZ₁.isProbabilityMeasure
  let X₁ : Ω → ℝ := fun ω ↦ lam₁ * Z₁ ω ^ 2
  let X₂ : Ω → ℝ := fun ω ↦ lam₂ * Z₂ ω ^ 2
  have hind : IndepFun X₁ X₂ P :=
    h12.comp (φ := fun z ↦ lam₁ * z ^ 2) (ψ := fun z ↦ lam₂ * z ^ 2)
      (by fun_prop) (by fun_prop)
  have hX₁ : AEMeasurable X₁ P := (hZ₁.aemeasurable.pow_const 2).const_mul lam₁
  have hX₂ : AEMeasurable X₂ P := (hZ₂.aemeasurable.pow_const 2).const_mul lam₂
  change P.map (X₁ + X₂) = _
  rw [hind.map_add_eq_map_conv_map₀ hX₁ hX₂,
    hasLaw_central_one_withDensity hl₁ hZ₁, hasLaw_central_one_withDensity hl₂ hZ₂,
    conv_withDensity_ofReal_Ioi_eq
      (measurable_centralOneWeightPDFReal lam₁).aemeasurable
      (measurable_centralOneWeightPDFReal lam₂).aemeasurable
      (centralOneWeightPDFReal_nonneg lam₁) (centralOneWeightPDFReal_nonneg lam₂)
      (integrable_centralOneWeightPDFReal hl₁) (integrable_centralOneWeightPDFReal hl₂)
      ((ae_restrict_mem measurableSet_Iic).mono fun _ hx ↦ centralOneWeightPDFReal_of_nonpos hx)
      ((ae_restrict_mem measurableSet_Iic).mono fun _ hx ↦ centralOneWeightPDFReal_of_nonpos hx)]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, twoWeightCentralPDFReal_of_pos lam₁ lam₂ hx]
    have hmul :
        (∫ y in (0 : ℝ)..x,
            centralOneWeightPDFReal lam₁ (x - y) * centralOneWeightPDFReal lam₂ y) =
          x * ∫ t in (0 : ℝ)..1,
            centralOneWeightPDFReal lam₁ (x - x * t) * centralOneWeightPDFReal lam₂ (x * t) := by
      simpa only [mul_zero, mul_one, smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_mul_left
          (fun y ↦ centralOneWeightPDFReal lam₁ (x - y) * centralOneWeightPDFReal lam₂ y) x
          (a := (0 : ℝ)) (b := 1)).symm
    rw [hmul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rcases ht.2.eq_or_lt with rfl | ht₁
    · simp
    · have ht₀ : 0 < t := ht.1
      have h1t : 0 < 1 - t := sub_pos.mpr ht₁
      have hx1 : 0 < x - x * t := by nlinarith
      have hx2 : 0 < x * t := mul_pos hx ht₀
      rw [centralOneWeightPDFReal_of_pos lam₁ hx1, centralOneWeightPDFReal_of_pos lam₂ hx2]
      have hexp :
          Real.exp (-(x - x * t) / (2 * lam₁)) * Real.exp (-(x * t) / (2 * lam₂)) =
            Real.exp (-(x / 2) * ((1 - t) / lam₁ + t / lam₂)) := by
        rw [← Real.exp_add]
        congr 1
        have hl₁_ne : lam₁ ≠ 0 := hl₁.ne'
        have hl₂_ne : lam₂ ≠ 0 := hl₂.ne'
        field_simp
        ring
      have h_rearrange :
          x * ((Real.sqrt (2 * Real.pi * lam₁ * (x - x * t)))⁻¹ *
              Real.exp (-(x - x * t) / (2 * lam₁)) *
              ((Real.sqrt (2 * Real.pi * lam₂ * (x * t)))⁻¹ * Real.exp (-(x * t) / (2 * lam₂)))) =
            x * (Real.sqrt (2 * Real.pi * lam₁ * (x - x * t)) *
              Real.sqrt (2 * Real.pi * lam₂ * (x * t)))⁻¹ *
              (Real.exp (-(x - x * t) / (2 * lam₁)) * Real.exp (-(x * t) / (2 * lam₂))) := by
        rw [mul_inv]; ring
      rw [h_rearrange, sqrt_twoWeight_mul hl₁ hl₂ hx ht₁, hexp]
      have hx_ne : x ≠ 0 := hx.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hl_ne : Real.sqrt (lam₁ * lam₂) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have ht_ne : Real.sqrt ((1 - t) * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
  · rw [ite_eq_right hx, twoWeightCentralPDFReal_of_nonpos (not_lt.mp hx)]

private lemma continuousOn_twoWeightIntegral_Ici {lam₁ lam₂ : ℝ} (hl₁ : 0 < lam₁)
    (hl₂ : 0 < lam₂) :
    ContinuousOn
      (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1,
        (Real.sqrt ((1 - t) * t))⁻¹ * Real.exp (-(x / 2) * ((1 - t) / lam₁ + t / lam₂)))
      (Set.Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine intervalIntegral.continuous_of_dominated_interval
    (bound := fun t : ℝ ↦ (Real.sqrt ((1 - t) * t))⁻¹) ?_ ?_
    intervalIntegrable_inv_sqrt_one_sub_mul ?_
  · intro x
    exact (by fun_prop : Measurable fun t : ℝ ↦
      (Real.sqrt ((1 - t) * t))⁻¹ *
        Real.exp (-((x : ℝ) / 2) * ((1 - t) / lam₁ + t / lam₂))).aestronglyMeasurable
  · intro x
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hx_nn : 0 ≤ (x : ℝ) := x.2
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have ht_nn : 0 ≤ t := ht.1.le
    have hrate_nn : 0 ≤ (1 - t) / lam₁ + t / lam₂ := by positivity
    have hexp_le : Real.exp (-((x : ℝ) / 2) * ((1 - t) / lam₁ + t / lam₂)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hexp_le
  · filter_upwards with t _
    fun_prop

/-- For `0 < lam₁` and `0 < lam₂`, `ProbabilityTheory.twoWeightCentralPDFReal lam₁ lam₂` is
continuous on `(0, ∞)`. -/
theorem continuousOn_twoWeightCentralPDFReal_Ioi {lam₁ lam₂ : ℝ} (hl₁ : 0 < lam₁)
    (hl₂ : 0 < lam₂) :
    ContinuousOn (twoWeightCentralPDFReal lam₁ lam₂) (Set.Ioi 0) := by
  refine ContinuousOn.congr ?_ fun x hx ↦ twoWeightCentralPDFReal_of_pos lam₁ lam₂ hx
  exact continuousOn_const.mul
    ((continuousOn_twoWeightIntegral_Ici hl₁ hl₂).mono Set.Ioi_subset_Ici_self)

private lemma intervalIntegrable_twoWeightIntegrand {lam₁ lam₂ x : ℝ} (hl₁ : 0 < lam₁)
    (hl₂ : 0 < lam₂) (hx : 0 ≤ x) :
    IntervalIntegrable
      (fun t : ℝ ↦ (Real.sqrt ((1 - t) * t))⁻¹ * Real.exp (-(x / 2) * ((1 - t) / lam₁ + t / lam₂)))
      volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine integrableOn_inv_sqrt_one_sub_mul_Ioc.mono'
    (by fun_prop : Measurable fun t : ℝ ↦
      (Real.sqrt ((1 - t) * t))⁻¹ *
        Real.exp (-(x / 2) * ((1 - t) / lam₁ + t / lam₂))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ht_nn : 0 ≤ t := ht.1.le
  have hrate : 0 ≤ (1 - t) / lam₁ + t / lam₂ := by positivity
  have hexp_le : Real.exp (-(x / 2) * ((1 - t) / lam₁ + t / lam₂)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hexp_le

/-- Pointwise upper bound `twoWeightCentralPDFReal lam₁ lam₂ x ≤ (2 * √(lam₁ * lam₂))⁻¹` for
positive weights `0 < lam₁`, `0 < lam₂`. -/
theorem twoWeightCentralPDFReal_le {lam₁ lam₂ : ℝ} (hl₁ : 0 < lam₁) (hl₂ : 0 < lam₂) (x : ℝ) :
    twoWeightCentralPDFReal lam₁ lam₂ x ≤ (2 * Real.sqrt (lam₁ * lam₂))⁻¹ := by
  by_cases hx : 0 < x
  · rw [twoWeightCentralPDFReal_of_pos lam₁ lam₂ hx]
    have hint_le :
        (∫ t in (0 : ℝ)..1,
            (Real.sqrt ((1 - t) * t))⁻¹ * Real.exp (-(x / 2) * ((1 - t) / lam₁ + t / lam₂))) ≤
          Real.pi := by
      rw [← integral_inv_sqrt_one_sub_mul_eq_pi]
      refine intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_twoWeightIntegrand hl₁ hl₂ hx.le)
        intervalIntegrable_inv_sqrt_one_sub_mul fun t ht ↦ ?_
      have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have ht_nn : 0 ≤ t := ht.1
      have hrate : 0 ≤ (1 - t) / lam₁ + t / lam₂ := by positivity
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))
    calc
      (2 * Real.pi * Real.sqrt (lam₁ * lam₂))⁻¹ *
          ∫ t in (0 : ℝ)..1,
            (Real.sqrt ((1 - t) * t))⁻¹ * Real.exp (-(x / 2) * ((1 - t) / lam₁ + t / lam₂))
          ≤ (2 * Real.pi * Real.sqrt (lam₁ * lam₂))⁻¹ * Real.pi :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (2 * Real.sqrt (lam₁ * lam₂))⁻¹ := by have := Real.pi_pos.ne'; field_simp
  · rw [twoWeightCentralPDFReal_of_nonpos (not_lt.mp hx)]
    positivity

/-- Exact essential density supremum in `ℝ≥0∞` for `lam₁ * Z₁ ^ 2 + lam₂ * Z₂ ^ 2`. -/
theorem densityEssSup_central_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : Ω → ℝ} (h12 : IndepFun Z₁ Z₂ P)
    (hZ₁ : HasLaw Z₁ (gaussianReal 0 1) P) (hZ₂ : HasLaw Z₂ (gaussianReal 0 1) P)
    {lam₁ lam₂ : ℝ} (hl₁ : 0 < lam₁) (hl₂ : 0 < lam₂) :
    densityEssSup (P.map (fun ω ↦ lam₁ * Z₁ ω ^ 2 + lam₂ * Z₂ ω ^ 2)) =
      ENNReal.ofReal ((2 * Real.sqrt (lam₁ * lam₂))⁻¹) := by
  rw [hasLaw_central_two_withDensity h12 hZ₁ hZ₂ hl₁ hl₂,
    densityEssSup_withDensity_of_continuousOn_Ioi
      (continuousOn_twoWeightCentralPDFReal_Ioi hl₁ hl₂)
      (twoWeightCentralPDFReal_nonneg lam₁ lam₂)
      fun _ hx ↦ twoWeightCentralPDFReal_of_nonpos hx]
  refine le_antisymm
    (iSup₂_le fun x _ ↦ ENNReal.ofReal_le_ofReal (twoWeightCentralPDFReal_le hl₁ hl₂ x)) ?_
  have htend_int :
      Tendsto
        (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1,
          (Real.sqrt ((1 - t) * t))⁻¹ * Real.exp (-(x / 2) * ((1 - t) / lam₁ + t / lam₂)))
        (𝓝[>] 0) (𝓝 Real.pi) := by
    have h0 :
        (∫ t in (0 : ℝ)..1,
            (Real.sqrt ((1 - t) * t))⁻¹ *
              Real.exp (-((0 : ℝ) / 2) * ((1 - t) / lam₁ + t / lam₂))) = Real.pi := by
      simpa using integral_inv_sqrt_one_sub_mul_eq_pi
    rw [← h0]
    exact tendsto_nhdsWithin_mono_left Set.Ioi_subset_Ici_self
      ((continuousOn_twoWeightIntegral_Ici hl₁ hl₂).continuousWithinAt (Set.mem_Ici.mpr le_rfl))
  have htend_pdf :
      Tendsto (twoWeightCentralPDFReal lam₁ lam₂) (𝓝[>] 0)
        (𝓝 ((2 * Real.sqrt (lam₁ * lam₂))⁻¹)) := by
    have hlim : (2 * Real.pi * Real.sqrt (lam₁ * lam₂))⁻¹ * Real.pi =
        (2 * Real.sqrt (lam₁ * lam₂))⁻¹ := by have := Real.pi_pos.ne'; field_simp
    rw [← hlim]
    refine (tendsto_const_nhds.mul htend_int).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (twoWeightCentralPDFReal_of_pos lam₁ lam₂ hx).symm
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp htend_pdf) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact le_biSup (fun z ↦ ENNReal.ofReal (twoWeightCentralPDFReal lam₁ lam₂ z)) hx

/-- Exact real essential density maximum `(2 * √(lam₁ * lam₂))⁻¹` for
`lam₁ * Z₁ ^ 2 + lam₂ * Z₂ ^ 2`. -/
theorem densityMax_central_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : Ω → ℝ} (h12 : IndepFun Z₁ Z₂ P)
    (hZ₁ : HasLaw Z₁ (gaussianReal 0 1) P) (hZ₂ : HasLaw Z₂ (gaussianReal 0 1) P)
    {lam₁ lam₂ : ℝ} (hl₁ : 0 < lam₁) (hl₂ : 0 < lam₂) :
    densityMax (P.map (fun ω ↦ lam₁ * Z₁ ω ^ 2 + lam₂ * Z₂ ω ^ 2)) =
      (2 * Real.sqrt (lam₁ * lam₂))⁻¹ := by
  rw [densityMax_def, densityEssSup_central_two h12 hZ₁ hZ₂ hl₁ hl₂,
    ENNReal.toReal_ofReal (by positivity)]

/-- Sharp two-sided bounds relating `(2 * √(lam₁ * lam₂))⁻¹` to
`((lam₁ ^ 2 + lam₂ ^ 2) * lam₂ ^ 2) ^ (-1/4)` for ordered positive weights `0 < lam₂ ≤ lam₁`. -/
theorem central_two_bounds {lam₁ lam₂ : ℝ} (hl₂ : 0 < lam₂) (hle : lam₂ ≤ lam₁) :
    1 / 2 * ((lam₁ ^ 2 + lam₂ ^ 2) * lam₂ ^ 2) ^ (-(1 / 4 : ℝ)) ≤
        (2 * Real.sqrt (lam₁ * lam₂))⁻¹ ∧
      (2 * Real.sqrt (lam₁ * lam₂))⁻¹ ≤
        2 ^ (-(3 / 4 : ℝ)) * ((lam₁ ^ 2 + lam₂ ^ 2) * lam₂ ^ 2) ^ (-(1 / 4 : ℝ)) := by
  have hl₁ : 0 < lam₁ := lt_of_lt_of_le hl₂ hle
  set A1 : ℝ := lam₁ ^ 2 + lam₂ ^ 2
  set A2 : ℝ := lam₂ ^ 2
  have hprod_pos : 0 < lam₁ * lam₂ := mul_pos hl₁ hl₂
  have hsq_pos : 0 < lam₁ ^ 2 * lam₂ ^ 2 := by positivity
  have hA12_pos : 0 < A1 * A2 := by positivity
  have hsqrt_eq :
      (2 * Real.sqrt (lam₁ * lam₂))⁻¹ = 1 / 2 * (lam₁ ^ 2 * lam₂ ^ 2) ^ (-(1 / 4 : ℝ)) := by
    have hpow4 : (lam₁ ^ 2 * lam₂ ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt (lam₁ * lam₂) := by
      have hsq : lam₁ ^ 2 * lam₂ ^ 2 = (lam₁ * lam₂) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
      rw [hsq, ← Real.rpow_mul hprod_pos.le, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
        Real.sqrt_eq_rpow]
    rw [Real.rpow_neg hsq_pos.le, hpow4, mul_inv]
    ring
  rw [hsqrt_eq]
  constructor
  · have hle_base : lam₁ ^ 2 * lam₂ ^ 2 ≤ A1 * A2 := by dsimp [A1, A2]; nlinarith [sq_nonneg lam₂]
    have hrpow : (lam₁ ^ 2 * lam₂ ^ 2) ^ (1 / 4 : ℝ) ≤ (A1 * A2) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hsq_pos.le hle_base (by norm_num)
    have hinv : (A1 * A2) ^ (-(1 / 4 : ℝ)) ≤ (lam₁ ^ 2 * lam₂ ^ 2) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hA12_pos.le, Real.rpow_neg hsq_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hsq_pos _) hrpow
    exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  · have hle_base : A1 * A2 ≤ 2 * (lam₁ ^ 2 * lam₂ ^ 2) := by
      dsimp [A1, A2]
      have hsq : lam₂ ^ 2 ≤ lam₁ ^ 2 := by nlinarith
      nlinarith [sq_nonneg lam₂]
    have hrpow :
        (A1 * A2) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) * (lam₁ ^ 2 * lam₂ ^ 2) ^ (1 / 4 : ℝ) := by
      rw [← Real.mul_rpow zero_le_two hsq_pos.le]
      exact Real.rpow_le_rpow hA12_pos.le hle_base (by norm_num)
    have hinv :
        (2 ^ (1 / 4 : ℝ))⁻¹ * (lam₁ ^ 2 * lam₂ ^ 2) ^ (-(1 / 4 : ℝ)) ≤
          (A1 * A2) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hsq_pos.le, Real.rpow_neg hA12_pos.le, ← mul_inv]
      exact inv_anti₀ (Real.rpow_pos_of_pos hA12_pos _) hrpow
    have hmul :=
      mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ 2 ^ (-(3 / 4 : ℝ)) by positivity)
    refine le_trans ?_ hmul
    rw [← mul_assoc]
    have hc : (1 / 2 : ℝ) = 2 ^ (-(3 / 4 : ℝ)) * (2 ^ (1 / 4 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
      norm_num
    rw [← hc]

/-- For independent standard Gaussians `Z₁, Z₂`, positive weights `0 < lam₁`, `0 < lam₂`, and
arbitrary shifts `a₁, a₂ : ℝ`, the essential density supremum of
`lam₁ * (Z₁ - a₁) ^ 2 + lam₂ * (Z₂ - a₂) ^ 2` is at most `(2 * √(lam₁ * lam₂))⁻¹`. -/
theorem densityEssSup_noncentral_two_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : Ω → ℝ} (h12 : IndepFun Z₁ Z₂ P)
    (hZ₁ : HasLaw Z₁ (gaussianReal 0 1) P) (hZ₂ : HasLaw Z₂ (gaussianReal 0 1) P)
    {lam₁ lam₂ : ℝ} (hl₁ : 0 < lam₁) (hl₂ : 0 < lam₂) (a₁ a₂ : ℝ) :
    densityEssSup (P.map (fun ω ↦ lam₁ * (Z₁ ω - a₁) ^ 2 + lam₂ * (Z₂ ω - a₂) ^ 2)) ≤
      ENNReal.ofReal ((2 * Real.sqrt (lam₁ * lam₂))⁻¹) := by
  have : IsProbabilityMeasure P := hZ₁.isProbabilityMeasure
  let X₁ : Ω → ℝ := fun ω ↦ lam₁ * (Z₁ ω - a₁) ^ 2
  let X₂ : Ω → ℝ := fun ω ↦ lam₂ * (Z₂ ω - a₂) ^ 2
  let p₁ : ℝ → ℝ := fun x ↦ lam₁⁻¹ * noncentralSqGaussianPDFReal a₁ (lam₁⁻¹ * x)
  let p₂ : ℝ → ℝ := fun x ↦ lam₂⁻¹ * noncentralSqGaussianPDFReal a₂ (lam₂⁻¹ * x)
  have hind : IndepFun X₁ X₂ P :=
    h12.comp (φ := fun z ↦ lam₁ * (z - a₁) ^ 2) (ψ := fun z ↦ lam₂ * (z - a₂) ^ 2)
      (by fun_prop) (by fun_prop)
  have hX₁ : AEMeasurable X₁ P := ((hZ₁.aemeasurable.sub_const a₁).pow_const 2).const_mul lam₁
  have hX₂ : AEMeasurable X₂ P := ((hZ₂.aemeasurable.sub_const a₂).pow_const 2).const_mul lam₂
  have hp₁_meas : Measurable p₁ := by dsimp [p₁]; fun_prop
  have hp₂_meas : Measurable p₂ := by dsimp [p₂]; fun_prop
  have hp₁_nn : ∀ x, 0 ≤ p₁ x := fun _ ↦
    mul_nonneg (inv_nonneg.mpr hl₁.le) (noncentralSqGaussianPDFReal_nonneg a₁ _)
  have hp₂_nn : ∀ x, 0 ≤ p₂ x := fun _ ↦
    mul_nonneg (inv_nonneg.mpr hl₂.le) (noncentralSqGaussianPDFReal_nonneg a₂ _)
  have hp₁_int : Integrable p₁ volume :=
    ((integrable_noncentralSqGaussianPDFReal a₁).comp_mul_left' (inv_ne_zero hl₁.ne')).const_mul
      lam₁⁻¹
  have hp₂_int : Integrable p₂ volume :=
    ((integrable_noncentralSqGaussianPDFReal a₂).comp_mul_left' (inv_ne_zero hl₂.ne')).const_mul
      lam₂⁻¹
  have hp₁_zero : ∀ᵐ x ∂volume.restrict (Set.Iic 0), p₁ x = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp [p₁, noncentralSqGaussianPDFReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hl₁.le) hx)]
  have hp₂_zero : ∀ᵐ x ∂volume.restrict (Set.Iic 0), p₂ x = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp [p₂, noncentralSqGaussianPDFReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hl₂.le) hx)]
  change densityEssSup (P.map (X₁ + X₂)) ≤ _
  rw [hind.map_add_eq_map_conv_map₀ hX₁ hX₂,
    hasLaw_const_mul_sub_sq_withDensity hl₁ a₁ hZ₁,
    hasLaw_const_mul_sub_sq_withDensity hl₂ a₂ hZ₂,
    conv_withDensity_ofReal_Ioi_eq hp₁_meas.aemeasurable hp₂_meas.aemeasurable hp₁_nn hp₂_nn
      hp₁_int hp₂_int hp₁_zero hp₂_zero]
  refine densityEssSup_withDensity_ofReal_le (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    have hsub :
        (∫ y in (0 : ℝ)..x, p₁ (x - y) * p₂ y) =
          x * ∫ t in (0 : ℝ)..1, p₁ (x - x * t) * p₂ (x * t) := by
      simpa only [mul_zero, mul_one, smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_mul_left
          (fun y ↦ p₁ (x - y) * p₂ y) x (a := (0 : ℝ)) (b := 1)).symm
    rw [hsub]
    let dom : ℝ → ℝ := fun t ↦
      (2 * Real.pi * x * Real.sqrt (lam₁ * lam₂))⁻¹ * (Real.sqrt ((1 - t) * t))⁻¹
    have hpt_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, p₁ (x - x * t) * p₂ (x * t) ≤ dom t := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht₀
      · simp [p₂, dom]
      rcases ht.2.eq_or_lt with rfl | ht₁
      · simp [p₁, dom]
      have h1t : 0 < 1 - t := sub_pos.mpr ht₁
      have hu₁ : 0 < lam₁⁻¹ * (x - x * t) := mul_pos (inv_pos.mpr hl₁) (by nlinarith)
      have hu₂ : 0 < lam₂⁻¹ * (x * t) := mul_pos (inv_pos.mpr hl₂) (mul_pos hx ht₀)
      have hb₁ :
          p₁ (x - x * t) ≤ lam₁⁻¹ * (Real.sqrt (2 * Real.pi * (lam₁⁻¹ * (x - x * t))))⁻¹ := by
        have h := noncentralSqGaussianPDFReal_le_inv_sqrt a₁ (lam₁⁻¹ * (x - x * t))
        rw [ite_eq_left hu₁] at h
        exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hl₁.le)
      have hb₂ : p₂ (x * t) ≤ lam₂⁻¹ * (Real.sqrt (2 * Real.pi * (lam₂⁻¹ * (x * t))))⁻¹ := by
        have h := noncentralSqGaussianPDFReal_le_inv_sqrt a₂ (lam₂⁻¹ * (x * t))
        rw [ite_eq_left hu₂] at h
        exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hl₂.le)
      refine (mul_le_mul hb₁ hb₂ (hp₂_nn _) (by positivity)).trans_eq ?_
      have hrad₁ :
          lam₁ * Real.sqrt (2 * Real.pi * (lam₁⁻¹ * (x - x * t))) =
            Real.sqrt (2 * Real.pi * lam₁ * (x - x * t)) := by
        calc
          lam₁ * Real.sqrt (2 * Real.pi * (lam₁⁻¹ * (x - x * t)))
              = Real.sqrt (lam₁ ^ 2) * Real.sqrt (2 * Real.pi * (lam₁⁻¹ * (x - x * t))) := by
                rw [Real.sqrt_sq hl₁.le]
          _ = Real.sqrt (lam₁ ^ 2 * (2 * Real.pi * (lam₁⁻¹ * (x - x * t)))) :=
                (Real.sqrt_mul (sq_nonneg lam₁) _).symm
          _ = Real.sqrt (2 * Real.pi * lam₁ * (x - x * t)) := by
                congr 1; have := hl₁.ne'; field_simp
      have hrad₂ :
          lam₂ * Real.sqrt (2 * Real.pi * (lam₂⁻¹ * (x * t))) =
            Real.sqrt (2 * Real.pi * lam₂ * (x * t)) := by
        calc
          lam₂ * Real.sqrt (2 * Real.pi * (lam₂⁻¹ * (x * t)))
              = Real.sqrt (lam₂ ^ 2) * Real.sqrt (2 * Real.pi * (lam₂⁻¹ * (x * t))) := by
                rw [Real.sqrt_sq hl₂.le]
          _ = Real.sqrt (lam₂ ^ 2 * (2 * Real.pi * (lam₂⁻¹ * (x * t)))) :=
                (Real.sqrt_mul (sq_nonneg lam₂) _).symm
          _ = Real.sqrt (2 * Real.pi * lam₂ * (x * t)) := by
                congr 1; have := hl₂.ne'; field_simp
      dsimp [dom]
      calc
        lam₁⁻¹ * (Real.sqrt (2 * Real.pi * (lam₁⁻¹ * (x - x * t))))⁻¹ *
            (lam₂⁻¹ * (Real.sqrt (2 * Real.pi * (lam₂⁻¹ * (x * t))))⁻¹)
            = (lam₁ * Real.sqrt (2 * Real.pi * (lam₁⁻¹ * (x - x * t))))⁻¹ *
                (lam₂ * Real.sqrt (2 * Real.pi * (lam₂⁻¹ * (x * t))))⁻¹ := by
              rw [mul_inv, mul_inv]
        _ = (Real.sqrt (2 * Real.pi * lam₁ * (x - x * t)) *
              Real.sqrt (2 * Real.pi * lam₂ * (x * t)))⁻¹ := by
            rw [hrad₁, hrad₂, mul_inv]
        _ = (2 * Real.pi * x * Real.sqrt (lam₁ * lam₂))⁻¹ * (Real.sqrt ((1 - t) * t))⁻¹ := by
            rw [sqrt_twoWeight_mul hl₁ hl₂ hx ht₁, mul_inv]
    have hdom_int : IntervalIntegrable dom volume 0 1 :=
      intervalIntegrable_inv_sqrt_one_sub_mul.const_mul _
    have hint_lhs : IntervalIntegrable (fun t ↦ p₁ (x - x * t) * p₂ (x * t)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hdom_int).mono'
        (by fun_prop : Measurable fun t ↦ p₁ (x - x * t) * p₂ (x * t)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (hp₁_nn _) (hp₂_nn _))]
      exact hpt_le t ⟨ht.1.le, ht.2⟩
    have hint_mono :
        (∫ t in (0 : ℝ)..1, p₁ (x - x * t) * p₂ (x * t)) ≤ ∫ t in (0 : ℝ)..1, dom t :=
      intervalIntegral.integral_mono_on zero_le_one hint_lhs hdom_int hpt_le
    have hdom_val :
        ∫ t in (0 : ℝ)..1, dom t = (2 * x * Real.sqrt (lam₁ * lam₂))⁻¹ := by
      dsimp [dom]
      rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_one_sub_mul_eq_pi]
      have := Real.pi_pos.ne'
      field_simp
    calc
      x * ∫ t in (0 : ℝ)..1, p₁ (x - x * t) * p₂ (x * t)
          ≤ x * ∫ t in (0 : ℝ)..1, dom t := mul_le_mul_of_nonneg_left hint_mono hx.le
      _ = x * (2 * x * Real.sqrt (lam₁ * lam₂))⁻¹ := by rw [hdom_val]
      _ = (2 * Real.sqrt (lam₁ * lam₂))⁻¹ := by have := hx.ne'; field_simp
  · rw [ite_eq_right hx]
    positivity

/-- Monotonicity of `densityEssSup` projecting a weighted chi-square sum onto any two distinct
coordinates `i ≠ j`. -/
theorem densityEssSup_weightedChiSq_le_pair {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hpos : ∀ k, 0 < lam k) (a : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    densityEssSup (P.map (weightedChiSq Z lam a)) ≤
      densityEssSup (P.map (fun ω ↦ lam i * (Z i ω - a i) ^ 2 + lam j * (Z j ω - a j) ^ 2)) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let T : Fin n → Ω → ℝ := fun k ω ↦ lam k * (Z k ω - a k) ^ 2
  have hT_meas : ∀ k, AEMeasurable (T k) P := fun k ↦
    (((hlaw k).aemeasurable.sub_const (a k)).pow_const 2).const_mul (lam k)
  have hT_indep : iIndepFun T P := by
    change iIndepFun (fun k ↦ (fun x : ℝ ↦ lam k * (x - a k) ^ 2) ∘ Z k) P
    exact hindep.comp (fun k x ↦ lam k * (x - a k) ^ 2) (fun _ ↦ by fun_prop)
  have hTi_pdf : HasPDF (T i) P := hasPDF_const_mul_sub_sq (hlaw i) (hpos i).ne' (a i)
  have hTij_pdf : HasPDF (T i + T j) P :=
    (hT_indep.indepFun hij).hasPDF_add_left (hT_meas j)
  have hstep : ∀ s : Finset (Fin n), i ∉ s → j ∉ s →
      HasPDF ((T i + T j) + ∑ k ∈ s, T k) P ∧
        densityEssSup (P.map ((T i + T j) + ∑ k ∈ s, T k)) ≤
          densityEssSup (P.map (T i + T j)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _ _
      refine ⟨?_, ?_⟩
      · simpa using hTij_pdf
      · simp
    | @insert m s hm ih =>
      intro hi_ins hj_ins
      have hi_s : i ∉ s := fun h ↦ hi_ins (Finset.mem_insert_of_mem h)
      have hj_s : j ∉ s := fun h ↦ hj_ins (Finset.mem_insert_of_mem h)
      have hmi : m ≠ i := fun h ↦ hi_ins (h ▸ Finset.mem_insert_self m s)
      have hmj : m ≠ j := fun h ↦ hj_ins (h ▸ Finset.mem_insert_self m s)
      obtain ⟨hpdf_s, hle_s⟩ := ih hi_s hj_s
      let U : Finset (Fin n) := insert i (insert j s)
      have hi_js : i ∉ insert j s := by simp [hij, hi_s]
      have hm_U : m ∉ U := by simp [U, hmi, hmj, hm]
      have hsum_U : ∑ k ∈ U, T k = (T i + T j) + ∑ k ∈ s, T k := by
        rw [Finset.sum_insert hi_js, Finset.sum_insert hj_s, add_assoc]
      have hpdf_U : HasPDF (∑ k ∈ U, T k) P := hsum_U.symm ▸ hpdf_s
      have hind_Um : IndepFun (∑ k ∈ U, T k) (T m) P :=
        hT_indep.indepFun_finsetSum_of_notMem₀ hT_meas hm_U
      have hadd_eq :
          (∑ k ∈ U, T k) + T m = (T i + T j) + ∑ k ∈ insert m s, T k := by
        rw [hsum_U, Finset.sum_insert hm]
        ext ω
        simp only [Pi.add_apply, Finset.sum_apply]
        ring
      refine ⟨hadd_eq ▸ hind_Um.hasPDF_add_left (hT_meas m), ?_⟩
      rw [← hadd_eq]
      exact (hind_Um.densityEssSup_add_le_left (hT_meas m)).trans (hsum_U ▸ hle_s)
  let R : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hi_R : i ∉ R := fun h ↦
    Finset.notMem_erase i Finset.univ (Finset.mem_of_mem_erase h)
  have hj_R : j ∉ R := Finset.notMem_erase j _
  have hj_ei : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hfull : (T i + T j) + ∑ k ∈ R, T k = weightedChiSq Z lam a := by
    ext ω
    simp only [Pi.add_apply, Finset.sum_apply, weightedChiSq_apply]
    have h₁ := Finset.add_sum_erase Finset.univ (fun k ↦ T k ω) (Finset.mem_univ i)
    have h₂ := Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ T k ω) hj_ei
    dsimp [R, T] at h₁ h₂ ⊢
    linarith
  rw [← hfull]
  exact (hstep R hi_R hj_R).2

/-- For `2 ≤ n`, independent standard Gaussian variables `Z`, strictly positive weights `lam`, and
arbitrary shifts `a`, the essential density supremum of `weightedChiSq Z lam a` is finite. -/
theorem densityEssSup_weightedChiSq_ne_top {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P)
    {lam : Fin n → ℝ} (hpos : ∀ k, 0 < lam k) (a : Fin n → ℝ) :
    densityEssSup (P.map (weightedChiSq Z lam a)) ≠ ⊤ := by
  let k₀ : Fin n := ⟨0, by omega⟩
  let k₁ : Fin n := ⟨1, by omega⟩
  have hk01 : k₀ ≠ k₁ := Fin.ne_of_val_ne zero_ne_one
  have hle₁ := densityEssSup_weightedChiSq_le_pair hindep hlaw hpos a hk01
  have hle₂ := densityEssSup_noncentral_two_le (hindep.indepFun hk01) (hlaw k₀) (hlaw k₁)
    (hpos k₀) (hpos k₁) (a k₀) (a k₁)
  exact ((hle₁.trans hle₂).trans_lt ENNReal.ofReal_lt_top).ne

/-! ### Rescaled half-line convolution representation for `n ≥ 3` -/

/-- Rescaled half-line convolution density `p(x * √A₂)` for `lam₀ * Z₀ ^ 2 + √A₂ * ξ` when `ξ` has
Lebesgue density `q` supported on `(0, ∞)`. -/
noncomputable def convLowPDFReal (lam₀ A₂ : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then
    (Real.sqrt (2 * Real.pi * lam₀))⁻¹ * A₂ ^ (-(1 / 4 : ℝ)) *
      ∫ y in (0 : ℝ)..x,
        (Real.sqrt (x - y))⁻¹ * Real.exp (-(x - y) * Real.sqrt A₂ / (2 * lam₀)) * q y
  else 0

/-- Unfolding formula for `ProbabilityTheory.convLowPDFReal`. -/
theorem convLowPDFReal_def (lam₀ A₂ : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    convLowPDFReal lam₀ A₂ q x =
      if 0 < x then
        (Real.sqrt (2 * Real.pi * lam₀))⁻¹ * A₂ ^ (-(1 / 4 : ℝ)) *
          ∫ y in (0 : ℝ)..x,
            (Real.sqrt (x - y))⁻¹ * Real.exp (-(x - y) * Real.sqrt A₂ / (2 * lam₀)) * q y
      else 0 :=
  rfl

/-- Positive-argument evaluation of `ProbabilityTheory.convLowPDFReal`. -/
theorem convLowPDFReal_of_pos (lam₀ A₂ : ℝ) (q : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    convLowPDFReal lam₀ A₂ q x =
      (Real.sqrt (2 * Real.pi * lam₀))⁻¹ * A₂ ^ (-(1 / 4 : ℝ)) *
        ∫ y in (0 : ℝ)..x,
          (Real.sqrt (x - y))⁻¹ * Real.exp (-(x - y) * Real.sqrt A₂ / (2 * lam₀)) * q y := by
  rw [convLowPDFReal_def, ite_eq_left hx]

@[simp, grind =]
theorem convLowPDFReal_of_nonpos {lam₀ A₂ : ℝ} {q : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) :
    convLowPDFReal lam₀ A₂ q x = 0 := by
  rw [convLowPDFReal_def, ite_eq_right (not_lt.mpr hx)]

/-- For `0 ≤ A₂` and a nonnegative function `q`, `ProbabilityTheory.convLowPDFReal lam₀ A₂ q` is
everywhere nonnegative. -/
theorem convLowPDFReal_nonneg (lam₀ : ℝ) {A₂ : ℝ} (hA₂ : 0 ≤ A₂) {q : ℝ → ℝ}
    (hq_nn : ∀ y, 0 ≤ q y) (x : ℝ) :
    0 ≤ convLowPDFReal lam₀ A₂ q x := by
  rw [convLowPDFReal_def]
  split_ifs with hx
  · refine mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hA₂ _))
      (intervalIntegral.integral_nonneg hx.le fun y _ ↦ mul_nonneg (by positivity) (hq_nn y))
  · exact le_rfl

/-- Rescaled half-line convolution density representation for `lam₀ * Z₀ ^ 2 + √A₂ * ξ` when `q` is
continuous on `ℝ`, nonnegative, and vanishes on `(-∞, 0]`. -/
theorem hasLaw_convLow_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam₀ A₂ : ℝ} (hl0 : 0 < lam₀) (hA2 : 0 < A₂)
    {Z₀ ξ : Ω → ℝ} (hZξ : IndepFun Z₀ ξ P) (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P)
    {q : ℝ → ℝ} (hq_law : P.map ξ = volume.withDensity fun y ↦ ENNReal.ofReal (q y))
    (hq_cont : Continuous q) (hq_nn : ∀ y, 0 ≤ q y) (hq_zero : ∀ y ≤ 0, q y = 0) :
    P.map (fun ω ↦ lam₀ * Z₀ ω ^ 2 + Real.sqrt A₂ * ξ ω) =
      volume.withDensity fun z ↦ ENNReal.ofReal (convLowPDFReal lam₀ A₂ q (z / Real.sqrt A₂)) := by
  have : IsProbabilityMeasure P := hZ₀.isProbabilityMeasure
  have hsqrt_pos : 0 < Real.sqrt A₂ := Real.sqrt_pos.mpr hA2
  have hξ : AEMeasurable ξ P := aemeasurable_of_map_eq_withDensity hq_law
  have hq_int : Integrable q volume := by
    refine ⟨hq_cont.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hq_nn)]
    have huniv : (P.map ξ) Set.univ = 1 := measure_univ
    rw [hq_law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    exact huniv ▸ ENNReal.one_lt_top
  let q_sc : ℝ → ℝ := fun u ↦ (Real.sqrt A₂)⁻¹ * q ((Real.sqrt A₂)⁻¹ * u)
  have hmap_sc :
      P.map (fun ω ↦ Real.sqrt A₂ * ξ ω) =
        volume.withDensity fun u ↦ ENNReal.ofReal (q_sc u) := by
    have hfn : (fun ω ↦ Real.sqrt A₂ * ξ ω) = (fun y : ℝ ↦ Real.sqrt A₂ * y) ∘ ξ := rfl
    rw [hfn, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hξ, hq_law,
      map_const_mul_withDensity_ofReal hsqrt_pos]
  let X₀ : Ω → ℝ := fun ω ↦ lam₀ * Z₀ ω ^ 2
  let Y₀ : Ω → ℝ := fun ω ↦ Real.sqrt A₂ * ξ ω
  have hind : IndepFun X₀ Y₀ P :=
    hZξ.comp (φ := fun z ↦ lam₀ * z ^ 2) (ψ := fun y ↦ Real.sqrt A₂ * y)
      (by fun_prop) (by fun_prop)
  have hX₀ : AEMeasurable X₀ P := (hZ₀.aemeasurable.pow_const 2).const_mul lam₀
  have hY₀ : AEMeasurable Y₀ P := hξ.const_mul (Real.sqrt A₂)
  have hq_sc_meas : Measurable q_sc := by dsimp [q_sc]; fun_prop
  have hq_sc_nn : ∀ u, 0 ≤ q_sc u := fun _ ↦
    mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) (hq_nn _)
  have hq_sc_int : Integrable q_sc volume :=
    (hq_int.comp_mul_left' (inv_ne_zero hsqrt_pos.ne')).const_mul (Real.sqrt A₂)⁻¹
  have hq_sc_zero : ∀ᵐ u ∂volume.restrict (Set.Iic 0), q_sc u = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    simp [q_sc, hq_zero _ (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hsqrt_pos.le) hu)]
  change P.map (X₀ + Y₀) = _
  rw [hind.map_add_eq_map_conv_map₀ hX₀ hY₀, hasLaw_central_one_withDensity hl0 hZ₀, hmap_sc,
    conv_withDensity_ofReal_Ioi_eq
      (measurable_centralOneWeightPDFReal lam₀).aemeasurable hq_sc_meas.aemeasurable
      (centralOneWeightPDFReal_nonneg lam₀) hq_sc_nn
      (integrable_centralOneWeightPDFReal hl0) hq_sc_int
      ((ae_restrict_mem measurableSet_Iic).mono fun _ hx ↦ centralOneWeightPDFReal_of_nonpos hx)
      hq_sc_zero]
  refine withDensity_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  congr 1
  by_cases hz : 0 < z
  · have hx : 0 < z / Real.sqrt A₂ := div_pos hz hsqrt_pos
    rw [ite_eq_left hz, convLowPDFReal_of_pos lam₀ A₂ q hx]
    have hz_eq : Real.sqrt A₂ * (z / Real.sqrt A₂) = z := mul_div_cancel₀ z hsqrt_pos.ne'
    have hsub :
        (∫ u in (0 : ℝ)..z, centralOneWeightPDFReal lam₀ (z - u) * q_sc u) =
          Real.sqrt A₂ * ∫ y in (0 : ℝ)..(z / Real.sqrt A₂),
            centralOneWeightPDFReal lam₀ (z - Real.sqrt A₂ * y) * q_sc (Real.sqrt A₂ * y) := by
      simpa only [mul_zero, hz_eq, smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_mul_left
          (fun u ↦ centralOneWeightPDFReal lam₀ (z - u) * q_sc u) (Real.sqrt A₂)
          (a := (0 : ℝ)) (b := z / Real.sqrt A₂)).symm
    rw [hsub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy
    rw [Set.uIoc_of_le hx.le] at hy
    rcases hy.2.eq_or_lt with rfl | hy_lt
    · simp [hz_eq]
    · have hdiff_pos : 0 < z / Real.sqrt A₂ - y := sub_pos.mpr hy_lt
      have hzu_eq : z - Real.sqrt A₂ * y = Real.sqrt A₂ * (z / Real.sqrt A₂ - y) := by
        rw [mul_sub, hz_eq]
      have hzu_pos : 0 < z - Real.sqrt A₂ * y := hzu_eq ▸ mul_pos hsqrt_pos hdiff_pos
      rw [centralOneWeightPDFReal_of_pos lam₀ hzu_pos]
      dsimp [q_sc]
      have hy_cancel : (Real.sqrt A₂)⁻¹ * (Real.sqrt A₂ * y) = y :=
        inv_mul_cancel_left₀ hsqrt_pos.ne' y
      have hA4 : (Real.sqrt (Real.sqrt A₂))⁻¹ = A₂ ^ (-(1 / 4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hA2.le,
          show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, Real.rpow_neg hA2.le]
      have hrad :
          (Real.sqrt (2 * Real.pi * lam₀ * (z - Real.sqrt A₂ * y)))⁻¹ =
            (Real.sqrt (2 * Real.pi * lam₀))⁻¹ * A₂ ^ (-(1 / 4 : ℝ)) *
              (Real.sqrt (z / Real.sqrt A₂ - y))⁻¹ := by
        rw [hzu_eq, ← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          mul_inv, mul_inv, hA4]
      have hexp :
          -(z - Real.sqrt A₂ * y) / (2 * lam₀) =
            -(z / Real.sqrt A₂ - y) * Real.sqrt A₂ / (2 * lam₀) := by rw [hzu_eq]; ring
      rw [hy_cancel, hrad, hexp]
      have := hsqrt_pos.ne'
      field_simp
  · rw [ite_eq_right hz,
      convLowPDFReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hz) hsqrt_pos.le)]

private lemma convLowPDFReal_eq_unit_integral (lam₀ A₂ : ℝ) (q : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    convLowPDFReal lam₀ A₂ q x =
      (Real.sqrt (2 * Real.pi * lam₀))⁻¹ * A₂ ^ (-(1 / 4 : ℝ)) * Real.sqrt x *
        ∫ t in (0 : ℝ)..1,
          (Real.sqrt t)⁻¹ * Real.exp (-(x * t) * Real.sqrt A₂ / (2 * lam₀)) * q (x - x * t) := by
  rw [convLowPDFReal_of_pos lam₀ A₂ q hx]
  have hsub :
      (∫ y in (0 : ℝ)..x,
          (Real.sqrt (x - y))⁻¹ * Real.exp (-(x - y) * Real.sqrt A₂ / (2 * lam₀)) * q y) =
        x * ∫ t in (0 : ℝ)..1,
          (Real.sqrt (x - (x - x * t)))⁻¹ *
            Real.exp (-(x - (x - x * t)) * Real.sqrt A₂ / (2 * lam₀)) * q (x - x * t) := by
    simpa only [mul_one, sub_self, mul_zero, sub_zero, smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_sub_mul
        (fun y ↦ (Real.sqrt (x - y))⁻¹ * Real.exp (-(x - y) * Real.sqrt A₂ / (2 * lam₀)) * q y)
        x x (a := (0 : ℝ)) (b := 1)).symm
  rw [hsub, mul_assoc ((Real.sqrt (2 * Real.pi * lam₀))⁻¹ * A₂ ^ (-(1 / 4 : ℝ))) (Real.sqrt x)]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hdiff : x - (x - x * t) = x * t := by ring
  rw [hdiff, Real.sqrt_mul hx.le, mul_inv]
  have hx_sq : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by
    calc
      x * (Real.sqrt x)⁻¹ = (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by
        rw [Real.mul_self_sqrt hx.le]
      _ = Real.sqrt x := mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hx).ne' _
  calc
    x * ((Real.sqrt x)⁻¹ * (Real.sqrt t)⁻¹ *
        Real.exp (-(x * t) * Real.sqrt A₂ / (2 * lam₀)) * q (x - x * t))
        = (x * (Real.sqrt x)⁻¹) *
            ((Real.sqrt t)⁻¹ * Real.exp (-(x * t) * Real.sqrt A₂ / (2 * lam₀)) *
              q (x - x * t)) := by ring
    _ = Real.sqrt x *
          ((Real.sqrt t)⁻¹ * Real.exp (-(x * t) * Real.sqrt A₂ / (2 * lam₀)) *
            q (x - x * t)) := by rw [hx_sq]

private lemma intervalIntegrable_inv_sqrt_zero_one :
    IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt t)⁻¹) volume 0 1 := by
  have hrpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
  refine hrpow.congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]

/-- Continuity of `ProbabilityTheory.convLowPDFReal lam₀ A₂ q` on `(0, ∞)` when `q` is continuous
on `ℝ`. -/
theorem continuousOn_convLowPDFReal_Ioi {lam₀ A₂ : ℝ} {q : ℝ → ℝ} (hq_cont : Continuous q) :
    ContinuousOn (convLowPDFReal lam₀ A₂ q) (Set.Ioi 0) := by
  intro x₀ hx₀
  have hx₀_pos : 0 < x₀ := hx₀
  let B : ℝ := x₀ + 1
  have hK : IsCompact (Set.Icc (0 : ℝ) B ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  let G : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-(p.1 * p.2) * Real.sqrt A₂ / (2 * lam₀)) * q (p.1 - p.1 * p.2)
  have hG_cont : Continuous G := by dsimp [G]; fun_prop
  obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_norm.comp hG_cont).continuousOn
  let F : ℝ → ℝ → ℝ := fun x t ↦
    (Real.sqrt t)⁻¹ * Real.exp (-(x * t) * Real.sqrt A₂ / (2 * lam₀)) * q (x - x * t)
  have hU_mem : Set.Ioo (0 : ℝ) B ∈ 𝓝 x₀ := Ioo_mem_nhds hx₀_pos (by dsimp [B]; linarith)
  have hint_cont : ContinuousAt (fun x ↦ ∫ t in (0 : ℝ)..1, F x t) x₀ := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun t : ℝ ↦ M * (Real.sqrt t)⁻¹) ?_ ?_
      (intervalIntegrable_inv_sqrt_zero_one.const_mul M) ?_
    · exact Eventually.of_forall fun x ↦ (by fun_prop : Measurable (F x)).aestronglyMeasurable
    · filter_upwards [hU_mem] with x hx
      filter_upwards with t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hmem_K : (x, t) ∈ Set.Icc (0 : ℝ) B ×ˢ Set.Icc (0 : ℝ) 1 :=
        ⟨⟨hx.1.le, hx.2.le⟩, ⟨ht.1.le, ht.2⟩⟩
      have hG_le : ‖G (x, t)‖ ≤ M := hM ⟨(x, t), hmem_K, rfl⟩
      have hrt_nn : 0 ≤ (Real.sqrt t)⁻¹ := by positivity
      have hFG : F x t = (Real.sqrt t)⁻¹ * G (x, t) := by dsimp [F, G]; ring
      calc
        ‖F x t‖ = (Real.sqrt t)⁻¹ * ‖G (x, t)‖ := by
          rw [hFG, norm_mul, Real.norm_of_nonneg hrt_nn]
        _ ≤ (Real.sqrt t)⁻¹ * M := mul_le_mul_of_nonneg_left hG_le hrt_nn
        _ = M * (Real.sqrt t)⁻¹ := mul_comm _ _
    · filter_upwards with t _
      exact (by fun_prop : Continuous fun x : ℝ ↦ F x t).continuousAt
  have hprod_cont :
      ContinuousAt
        (fun x : ℝ ↦
          (Real.sqrt (2 * Real.pi * lam₀))⁻¹ * A₂ ^ (-(1 / 4 : ℝ)) * Real.sqrt x *
            ∫ t in (0 : ℝ)..1, F x t) x₀ :=
    ((by fun_prop :
      Continuous fun x : ℝ ↦
        (Real.sqrt (2 * Real.pi * lam₀))⁻¹ * A₂ ^ (-(1 / 4 : ℝ)) * Real.sqrt x).continuousAt).mul
      hint_cont
  have heq_nhds :
      convLowPDFReal lam₀ A₂ q =ᶠ[𝓝 x₀] fun x ↦
        (Real.sqrt (2 * Real.pi * lam₀))⁻¹ * A₂ ^ (-(1 / 4 : ℝ)) * Real.sqrt x *
          ∫ t in (0 : ℝ)..1, F x t := by
    filter_upwards [hU_mem] with x hx
    exact convLowPDFReal_eq_unit_integral lam₀ A₂ q hx.1
  exact (hprod_cont.congr heq_nhds.symm).continuousWithinAt

/-- Pointwise half-line supremum formula for `densityEssSup` of `lam₀ * Z₀ ^ 2 + √A₂ * ξ` when
`q` is continuous on `ℝ`, nonnegative, and vanishes on `(-∞, 0]`. -/
theorem densityEssSup_convLow_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam₀ A₂ : ℝ} (hl0 : 0 < lam₀) (hA2 : 0 < A₂)
    {Z₀ ξ : Ω → ℝ} (hZξ : IndepFun Z₀ ξ P) (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P)
    {q : ℝ → ℝ} (hq_law : P.map ξ = volume.withDensity fun y ↦ ENNReal.ofReal (q y))
    (hq_cont : Continuous q) (hq_nn : ∀ y, 0 ≤ q y) (hq_zero : ∀ y ≤ 0, q y = 0) :
    densityEssSup (P.map (fun ω ↦ lam₀ * Z₀ ω ^ 2 + Real.sqrt A₂ * ξ ω)) =
      ⨆ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (convLowPDFReal lam₀ A₂ q x) := by
  have hsqrt_pos : 0 < Real.sqrt A₂ := Real.sqrt_pos.mpr hA2
  rw [hasLaw_convLow_withDensity hl0 hA2 hZξ hZ₀ hq_law hq_cont hq_nn hq_zero]
  have hp_cont : ContinuousOn (fun z : ℝ ↦ convLowPDFReal lam₀ A₂ q (z / Real.sqrt A₂))
      (Set.Ioi 0) :=
    (continuousOn_convLowPDFReal_Ioi hq_cont).comp (by fun_prop) fun z hz ↦ div_pos hz hsqrt_pos
  have hp_nn : ∀ z : ℝ, 0 ≤ convLowPDFReal lam₀ A₂ q (z / Real.sqrt A₂) :=
    fun _ ↦ convLowPDFReal_nonneg lam₀ hA2.le hq_nn _
  have hp_zero : ∀ z ≤ (0 : ℝ), convLowPDFReal lam₀ A₂ q (z / Real.sqrt A₂) = 0 := fun z hz ↦
    convLowPDFReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hz hsqrt_pos.le)
  rw [densityEssSup_withDensity_of_continuousOn_Ioi hp_cont hp_nn hp_zero]
  refine le_antisymm
    (iSup₂_le fun z hz ↦
      le_biSup (fun x ↦ ENNReal.ofReal (convLowPDFReal lam₀ A₂ q x))
        (Set.mem_Ioi.mpr (div_pos hz hsqrt_pos)))
    (iSup₂_le fun x hx ↦ ?_)
  have hz_pos : 0 < x * Real.sqrt A₂ := mul_pos hx hsqrt_pos
  have hcancel : x * Real.sqrt A₂ / Real.sqrt A₂ = x := mul_div_cancel_right₀ x hsqrt_pos.ne'
  simpa only [hcancel] using
    le_biSup (fun z ↦ ENNReal.ofReal (convLowPDFReal lam₀ A₂ q (z / Real.sqrt A₂)))
      (Set.mem_Ioi.mpr hz_pos)

/-- When `q` is bounded above, `lam₀ * Z₀ ^ 2 + √A₂ * ξ` has finite essential density supremum. -/
theorem densityEssSup_convLow_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (lam₀ : ℝ) {A₂ : ℝ} (hA2 : 0 < A₂)
    {Z₀ ξ : Ω → ℝ} (hZξ : IndepFun Z₀ ξ P) (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P)
    {q : ℝ → ℝ} (hq_law : P.map ξ = volume.withDensity fun y ↦ ENNReal.ofReal (q y))
    (hq_bdd : ∃ C, ∀ y, q y ≤ C) :
    densityEssSup (P.map (fun ω ↦ lam₀ * Z₀ ω ^ 2 + Real.sqrt A₂ * ξ ω)) ≠ ⊤ := by
  have : IsProbabilityMeasure P := hZ₀.isProbabilityMeasure
  have hsqrt_pos : 0 < Real.sqrt A₂ := Real.sqrt_pos.mpr hA2
  have hξ : AEMeasurable ξ P := aemeasurable_of_map_eq_withDensity hq_law
  obtain ⟨C, hC⟩ := hq_bdd
  have hξ_fin : densityEssSup (P.map ξ) ≠ ⊤ := by
    rw [hq_law]
    exact ((densityEssSup_withDensity_ofReal_le (Eventually.of_forall hC)).trans_lt
      ENNReal.ofReal_lt_top).ne
  have hY_fin : densityEssSup (P.map (fun ω ↦ Real.sqrt A₂ * ξ ω)) ≠ ⊤ := by
    have hfn : (fun ω ↦ Real.sqrt A₂ * ξ ω) = (fun y : ℝ ↦ Real.sqrt A₂ * y) ∘ ξ := rfl
    rw [hfn, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hξ, densityEssSup_map_const_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hξ_fin
  have hY_pdf : HasPDF (fun ω ↦ Real.sqrt A₂ * ξ ω) P := by
    rw [Real.hasPDF_iff_of_aemeasurable (hξ.const_mul (Real.sqrt A₂))]
    have hξ_ac : P.map ξ ≪ volume := hq_law ▸ withDensity_absolutelyContinuous _ _
    have hfn : (fun ω ↦ Real.sqrt A₂ * ξ ω) = (fun y : ℝ ↦ Real.sqrt A₂ * y) ∘ ξ := rfl
    rw [hfn, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hξ]
    have hqmp : QuasiMeasurePreserving (fun y : ℝ ↦ Real.sqrt A₂ * y) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hsqrt_pos.ne'
    exact (Measure.AbsolutelyContinuous.map hξ_ac (by fun_prop)).trans hqmp.absolutelyContinuous
  have hind : IndepFun (fun ω ↦ lam₀ * Z₀ ω ^ 2) (fun ω ↦ Real.sqrt A₂ * ξ ω) P :=
    hZξ.comp (φ := fun z ↦ lam₀ * z ^ 2) (ψ := fun y ↦ Real.sqrt A₂ * y)
      (by fun_prop) (by fun_prop)
  exact ne_top_of_le_ne_top hY_fin
    (hind.densityEssSup_add_le_right ((hZ₀.aemeasurable.pow_const 2).const_mul lam₀))

/-- Lower bound `convLowPDFReal lam₀ A₂ q x ≤ densityMax (...)` at any `0 < x` when `q` is
continuous on `ℝ` and `densityEssSup` is finite. -/
theorem convLowPDFReal_le_densityMax {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam₀ A₂ : ℝ} (hl0 : 0 < lam₀) (hA2 : 0 < A₂)
    {Z₀ ξ : Ω → ℝ} (hZξ : IndepFun Z₀ ξ P) (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P)
    {q : ℝ → ℝ} (hq_law : P.map ξ = volume.withDensity fun y ↦ ENNReal.ofReal (q y))
    (hq_cont : Continuous q) (hq_nn : ∀ y, 0 ≤ q y) (hq_zero : ∀ y ≤ 0, q y = 0)
    (hfin : densityEssSup (P.map (fun ω ↦ lam₀ * Z₀ ω ^ 2 + Real.sqrt A₂ * ξ ω)) ≠ ⊤)
    {x : ℝ} (hx : 0 < x) :
    convLowPDFReal lam₀ A₂ q x ≤
      densityMax (P.map (fun ω ↦ lam₀ * Z₀ ω ^ 2 + Real.sqrt A₂ * ξ ω)) := by
  have hle_ess :
      ENNReal.ofReal (convLowPDFReal lam₀ A₂ q x) ≤
        densityEssSup (P.map (fun ω ↦ lam₀ * Z₀ ω ^ 2 + Real.sqrt A₂ * ξ ω)) := by
    rw [densityEssSup_convLow_eq hl0 hA2 hZξ hZ₀ hq_law hq_cont hq_nn hq_zero]
    exact le_biSup (fun y ↦ ENNReal.ofReal (convLowPDFReal lam₀ A₂ q y)) (Set.mem_Ioi.mpr hx)
  rw [densityMax_def, ← ENNReal.toReal_ofReal (convLowPDFReal_nonneg lam₀ hA2.le hq_nn x)]
  exact ENNReal.toReal_mono hfin hle_ess

/-- Upper bound `densityMax (...) ≤ M` from a uniform upper bound `convLowPDFReal lam₀ A₂ q x ≤ M`
for `0 < x`. -/
theorem densityMax_convLow_le_of_forall_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam₀ A₂ : ℝ} (hl0 : 0 < lam₀) (hA2 : 0 < A₂)
    {Z₀ ξ : Ω → ℝ} (hZξ : IndepFun Z₀ ξ P) (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P)
    {q : ℝ → ℝ} (hq_law : P.map ξ = volume.withDensity fun y ↦ ENNReal.ofReal (q y))
    (hq_cont : Continuous q) (hq_nn : ∀ y, 0 ≤ q y) (hq_zero : ∀ y ≤ 0, q y = 0)
    {M : ℝ} (hM : 0 ≤ M) (hle : ∀ x > 0, convLowPDFReal lam₀ A₂ q x ≤ M) :
    densityMax (P.map (fun ω ↦ lam₀ * Z₀ ω ^ 2 + Real.sqrt A₂ * ξ ω)) ≤ M := by
  have hsqrt_pos : 0 < Real.sqrt A₂ := Real.sqrt_pos.mpr hA2
  rw [hasLaw_convLow_withDensity hl0 hA2 hZξ hZ₀ hq_law hq_cont hq_nn hq_zero]
  refine densityMax_withDensity_ofReal_le (Eventually.of_forall fun z ↦ ?_) hM
  by_cases hz : 0 < z
  · exact hle (z / Real.sqrt A₂) (div_pos hz hsqrt_pos)
  · rw [convLowPDFReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hz) hsqrt_pos.le)]
    exact hM

end Papers.«arxiv_2012_10747»
