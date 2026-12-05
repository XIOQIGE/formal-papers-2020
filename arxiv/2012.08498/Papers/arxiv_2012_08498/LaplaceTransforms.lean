module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George P. Yanev, "Exponential and
   Hypoexponential Distributions: Some Characterizations", arXiv:2012.08498 (v1),
   https://arxiv.org/abs/2012.08498, DOI: https://doi.org/10.3390/math8122207. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Hypoexponential.Basic
import TauCeti.Probability.Distributions.Hypoexponential.PDF
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Laplace Transform, Analytic Continuation, and Uniqueness Bridges

This module establishes the Laplace-transform infrastructure for nonnegative real random
variables satisfying Cramér's condition, connecting densities, survival functions, analytic
continuation on an open half-line, uniqueness via Laplace determinacy on `ℝ≥0`, and the
distinct-rate hypoexponential density formula.

## Main definitions

* `Papers.«arxiv-2012.08498».CramersCondition`: two-sided exponential integrability in an open
  neighborhood of the origin.
* `Papers.«arxiv-2012.08498».laplaceTransform`: the Laplace transform `t ↦ mgf X ℙ (-t)`.

## Main results

* `Papers.«arxiv-2012.08498».analyticOnNhd_laplaceTransform_Ioi`: analyticity of the Laplace
  transform of an almost surely nonnegative random variable on `(-t₀, ∞)`.
* `Papers.«arxiv-2012.08498».neg_deriv_laplaceTransform_zero_pos`: strict positivity of the mean
  `-φ'(0)` for a nonnegative random variable admitting a density on `[0, ∞)`.
* `Papers.«arxiv-2012.08498».laplaceTransform_sum_const_mul`: factorization of the Laplace
  transform of a linear combination of independent identically distributed random variables.
* `Papers.«arxiv-2012.08498».laplaceTransform_eq_integral_density`: representation of the Laplace
  transform via the density integral over `(0, ∞)`.
* `Papers.«arxiv-2012.08498».integral_exp_neg_mul_scale_density`: scaling identity for Laplace
  integrals of rescaled densities.
* `Papers.«arxiv-2012.08498».integral_exp_neg_mul_survival`: Fubini/Tonelli identity expressing
  the Laplace transform of the survival function `1 - F` as `(1 - φ(s)) / s`.
* `Papers.«arxiv-2012.08498».hasLaw_expMeasure_of_inv_laplaceTransform_eventuallyEq`: analytic
  continuation and Laplace-determinacy uniqueness identifying an exponential law from the local
  reciprocal transform `1 / φ(t) = 1 + r⁻¹ t`.
* `Papers.«arxiv-2012.08498».hasLaw_sum_const_mul_expMeasure_withDensity`: distinct-rate
  hypoexponential density for positive-weight linear combinations of i.i.d. exponential variables.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_08498

/-- Cramér's condition for a real random variable `X` under `P`: there exists `t₀ > 0` such that
`exp (-t * X)` is integrable for all `t ∈ (-t₀, t₀)`. -/
def CramersCondition {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ t₀ > 0, ∀ t ∈ Set.Ioo (-t₀) t₀, Integrable (fun ω => Real.exp (-t * X ω)) P

/-- Unfolding characterization of `CramersCondition`. -/
theorem cramersCondition_iff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) :
    CramersCondition X P ↔
      ∃ t₀ > 0, ∀ t ∈ Set.Ioo (-t₀) t₀, Integrable (fun ω => Real.exp (-t * X ω)) P :=
  Iff.rfl

/-- Under Cramér's condition, `0` lies in the interior of the exponential integrability domain
`integrableExpSet X P`. -/
theorem zero_mem_interior_integrableExpSet_of_cramersCondition
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    (hX : CramersCondition X P) :
    (0 : ℝ) ∈ interior (integrableExpSet X P) := by
  obtain ⟨t₀, ht₀, hint⟩ := hX
  refine mem_interior.mpr ⟨Set.Ioo (-t₀) t₀, ?_, isOpen_Ioo, ⟨neg_lt_zero.mpr ht₀, ht₀⟩⟩
  intro u hu
  have hneg_u : -u ∈ Set.Ioo (-t₀) t₀ := ⟨neg_lt_neg hu.2, neg_lt.mp hu.1⟩
  simpa [integrableExpSet] using hint (-u) hneg_u

/-- The Laplace transform `t ↦ 𝔼[exp (-t * X)]` of a real random variable `X` under `P`. -/
def laplaceTransform {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) : ℝ :=
  mgf X P (-t)

/-- Unfolding identity for `laplaceTransform`. -/
theorem laplaceTransform_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (t : ℝ) :
    laplaceTransform X P t = mgf X P (-t) := by
  unfold laplaceTransform
  rfl

/-- The Laplace transform of a random variable under a probability measure equals `1` at `0`. -/
@[simp]
theorem laplaceTransform_zero {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    laplaceTransform X P 0 = 1 := by
  simp [laplaceTransform_def]

/-- The Laplace transform is everywhere nonnegative. -/
theorem laplaceTransform_nonneg {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (t : ℝ) :
    0 ≤ laplaceTransform X P t :=
  mgf_nonneg

/-- For an almost surely nonnegative random variable satisfying exponential integrability on
`(-t₀, t₀)` with `0 < t₀`, the Laplace transform is real-analytic on `(-t₀, ∞)`. -/
theorem analyticOnNhd_laplaceTransform_Ioi
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hint : ∀ t ∈ Set.Ioo (-t₀) t₀, Integrable (fun ω => Real.exp (-t * X ω)) P) :
    AnalyticOnNhd ℝ (laplaceTransform X P) (Set.Ioi (-t₀)) := by
  have hhalf : Integrable (fun ω => Real.exp (-(t₀ / 2) * X ω)) P :=
    hint (t₀ / 2) ⟨by linarith, by linarith⟩
  have hX_meas : AEMeasurable X P := by
    have hlog : AEMeasurable (fun ω => Real.log (Real.exp (-(t₀ / 2) * X ω))) P :=
      Real.measurable_log.comp_aemeasurable hhalf.aemeasurable
    have hmul : AEMeasurable (fun ω => -(t₀ / 2) * X ω) P := by
      simpa only [Real.log_exp] using hlog
    have hscale : AEMeasurable (fun ω => (-(t₀ / 2))⁻¹ * (-(t₀ / 2) * X ω)) P :=
      (measurable_const_mul (-(t₀ / 2))⁻¹).comp_aemeasurable hmul
    have hc : -(t₀ / 2) ≠ 0 := by linarith
    simpa only [inv_mul_cancel_left₀ hc] using hscale
  have hsub : Set.Iio t₀ ⊆ interior (integrableExpSet X P) := by
    refine interior_maximal (fun u hu => ?_) isOpen_Iio
    rcases le_or_gt u 0 with hu0 | hu0
    · refine Integrable.mono' (integrable_const (1 : ℝ))
        (Real.measurable_exp.comp_aemeasurable (hX_meas.const_mul u)).aestronglyMeasurable ?_
      filter_upwards [hX_nonneg] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg hu0 hω
    · have hneg_u : -u ∈ Set.Ioo (-t₀) t₀ := ⟨neg_lt_neg hu, by linarith⟩
      simpa [integrableExpSet] using hint (-u) hneg_u
  intro t ht
  have hneg_t : -t ∈ interior (integrableExpSet X P) := hsub (neg_lt.mp ht)
  exact (analyticAt_mgf hneg_t).comp (analyticAt_neg.mpr analyticAt_id)

/-- If `X` satisfies Cramér's condition and has a density supported on `[0, ∞)` under a probability
measure, then its expectation `-deriv (laplaceTransform X P) 0` is strictly positive. -/
theorem neg_deriv_laplaceTransform_zero_pos
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hCramer : CramersCondition X P) {f : ℝ → ℝ} (hf : Measurable f)
    (hX : HasLaw X (volume.withDensity fun x => ENNReal.ofReal (if 0 ≤ x then f x else 0)) P) :
    0 < -deriv (laplaceTransform X P) 0 := by
  have h0_int : (0 : ℝ) ∈ interior (integrableExpSet X P) :=
    zero_mem_interior_integrableExpSet_of_cramersCondition hCramer
  have hderiv : deriv (laplaceTransform X P) 0 = -∫ ω, X ω ∂P := by
    have h0_deriv : HasDerivAt (mgf X P) (∫ ω, X ω ∂P) (-0) := by
      simpa using hasDerivAt_mgf h0_int
    have hcomp : HasDerivAt (mgf X P ∘ Neg.neg) (-∫ ω, X ω ∂P) 0 := by
      simpa using h0_deriv.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    exact hcomp.deriv
  rw [hderiv, neg_neg]
  set ρ : ℝ → ℝ := fun x => if 0 ≤ x then f x else 0
  set μX : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (ρ x))
  have hρ_meas : Measurable ρ := Measurable.ite measurableSet_Ici hf measurable_const
  have hμX_Iio : μX (Set.Iio 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio,
      setLIntegral_congr_fun measurableSet_Iio (g := fun _ => (0 : ℝ≥0∞))]
    · simp
    · intro x hx
      simp [ρ, not_le.mpr hx]
  have hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω := by
    refine (hX.ae_iff measurableSet_Ici.mem).2 ?_
    have hset : {a : ℝ | a ∉ Set.Ici 0} = Set.Iio 0 := by
      ext x
      simp
    rw [ae_iff, hset]
    exact hμX_Iio
  have hX_int : Integrable X P :=
    memLp_one_iff_integrable.mp (memLp_of_mem_interior_integrableExpSet h0_int 1)
  have h_nonneg_int : 0 ≤ ∫ ω, X ω ∂P := integral_nonneg_of_ae hX_nonneg
  refine lt_of_le_of_ne h_nonneg_int (fun hzero => ?_)
  have hX_ae_zero : X =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hX_nonneg hX_int).mp hzero.symm
  have hmap_dirac : P.map X = Measure.dirac 0 := by
    rw [Measure.map_congr hX_ae_zero]
    change P.map (fun _ => (0 : ℝ)) = Measure.dirac 0
    rw [Measure.map_const, measure_univ, one_smul]
  have hdirac_eq : μX = Measure.dirac 0 := hX.map_eq.symm.trans hmap_dirac
  have hzero_mass : μX {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0)]
    exact setLIntegral_measure_zero _ _ (measure_singleton 0)
  have hone_mass : (Measure.dirac (0 : ℝ)) {0} = 1 := by simp
  rw [hdirac_eq, hone_mass] at hzero_mass
  exact one_ne_zero hzero_mass

/-- The Laplace transform of a finite linear combination of independent identically distributed
random variables factorizes as the product of scaled Laplace transforms. -/
theorem laplaceTransform_sum_const_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {X₀ : Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) X₀ P P) (μ : Fin n → ℝ) (t : ℝ) :
    laplaceTransform (fun ω => ∑ i : Fin n, μ i * X i ω) P t =
      ∏ i : Fin n, laplaceTransform X₀ P (μ i * t) := by
  rw [laplaceTransform_def]
  have hindep_scaled : iIndepFun (fun i ω => μ i * X i ω) P :=
    hindep.comp (fun i x => μ i * x) (fun i => measurable_const_mul (μ i))
  have hmeas_scaled : ∀ i, AEMeasurable (fun ω => μ i * X i ω) P :=
    fun i => (hident i).aemeasurable_fst.const_mul (μ i)
  have hsum_eq : (fun ω => ∑ i : Fin n, μ i * X i ω) = ∑ i : Fin n, fun ω => μ i * X i ω := by
    ext ω
    simp
  rw [hsum_eq, hindep_scaled.mgf_sum₀ hmeas_scaled Finset.univ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mgf_const_mul, mgf_congr_of_identDistrib (X i) X₀ (hident i), mul_neg,
    ← laplaceTransform_def]

/-- For a random variable whose law has density `g` on `[0, ∞)` and `0` on `(-∞, 0)`, its
Laplace transform at `t ≥ 0` equals `∫ x in Ioi 0, exp (-t * x) * g x`. -/
theorem laplaceTransform_eq_integral_density
    {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg : Measurable g) (hg_nn : ∀ x, 0 ≤ x → 0 ≤ g x)
    (hY : HasLaw Y (volume.withDensity fun x => ENNReal.ofReal (if 0 ≤ x then g x else 0)) P)
    {t : ℝ} (ht : 0 ≤ t) :
    laplaceTransform Y P t = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * g x := by
  set ρ : ℝ → ℝ := fun x => if 0 ≤ x then g x else 0
  have hρ_meas : Measurable ρ := Measurable.ite measurableSet_Ici hg measurable_const
  have hρ_nn : ∀ x, 0 ≤ ρ x := by
    intro x
    dsimp [ρ]
    split_ifs with hx
    · exact hg_nn x hx
    · exact le_rfl
  have hprob_dens : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (ρ x)) := by
    rw [← hY.map_eq]
    exact ⟨by rw [Measure.map_apply_of_aemeasurable hY.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hρ_int : Integrable ρ volume :=
    TauCeti.Probability.integrable_of_eq_withDensity rfl hρ_meas.aemeasurable (ae_of_all _ hρ_nn)
  have hint_prod : Integrable (fun x => ρ x * Real.exp (-t * x)) volume := by
    refine Integrable.mono' hρ_int
      (hρ_meas.mul (Real.measurable_exp.comp (measurable_const_mul (-t)))).aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn x), abs_of_pos (Real.exp_pos _)]
    by_cases hx : 0 ≤ x
    · have hexp_le : Real.exp (-t * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx)
      nlinarith [hρ_nn x]
    · simp [ρ, hx]
  have hcompl_zero : ∫ x in (Set.Ioi (0 : ℝ))ᶜ, ρ x * Real.exp (-t * x) = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx hmem
    have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp hmem) hx
    simp [ρ, not_le.mpr hlt]
  calc
    laplaceTransform Y P t = ∫ ω, Real.exp (-t * Y ω) ∂P := rfl
    _ = ∫ x, Real.exp (-t * x) ∂(P.map Y) :=
      (integral_map hY.aemeasurable
        (Real.measurable_exp.comp (measurable_const_mul (-t))).aestronglyMeasurable).symm
    _ = ∫ x, Real.exp (-t * x) ∂(volume.withDensity fun x => ENNReal.ofReal (ρ x)) := by
      rw [hY.map_eq]
    _ = ∫ x, ρ x * Real.exp (-t * x) := by
      simpa [smul_eq_mul] using
        TauCeti.Probability.integral_withDensity_ofReal hρ_meas.aemeasurable
          (ae_of_all _ hρ_nn) (fun x => Real.exp (-t * x))
    _ = (∫ x in Set.Ioi (0 : ℝ), ρ x * Real.exp (-t * x)) +
          ∫ x in (Set.Ioi (0 : ℝ))ᶜ, ρ x * Real.exp (-t * x) :=
      (integral_add_compl measurableSet_Ioi hint_prod).symm
    _ = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * g x := by
      rw [hcompl_zero, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      simp [ρ, le_of_lt hx, mul_comm]

/-- Change of variables `x = c * u` in the Laplace integral of a rescaled density on `(0, ∞)`. -/
theorem integral_exp_neg_mul_scale_density
    {c t : ℝ} (hc : 0 < c) {h : ℝ → ℝ} :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * ((1 / c) * h (x / c)) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(t * c) * u) * h u := by
  have hscale :=
    integral_comp_mul_left_Ioi' (fun x : ℝ => Real.exp (-t * x) * ((1 / c) * h (x / c))) 0 hc
  simp only [mul_zero, smul_eq_mul] at hscale
  rw [← hscale, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [mul_div_cancel_left₀ u hc.ne']
  have hcancel : c * ((1 / c) * h u) = h u := by
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  calc
    c * (Real.exp (-t * (c * u)) * ((1 / c) * h u)) =
        Real.exp (-t * (c * u)) * (c * ((1 / c) * h u)) := by ring
    _ = Real.exp (-(t * c) * u) * h u := by rw [hcancel]; ring_nf

/-- Survival-function Laplace transform identity (integration by parts / Fubini): for an almost
surely nonnegative random variable `X` and `0 < s`,
`∫ u in Ioi 0, exp (-s * u) * (1 - cdf (P.map X) u) = (1 - laplaceTransform X P s) / s`. -/
theorem integral_exp_neg_mul_survival
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (hX_meas : AEMeasurable X P) {s : ℝ} (hs : 0 < s) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-s * u) * (1 - cdf (P.map X) u) =
      (1 - laplaceTransform X P s) / s := by
  set μ : Measure ℝ := P.map X
  have hprob_μ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX_meas MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hμ_nonneg : ∀ᵐ x ∂μ, 0 ≤ x :=
    (ae_map_iff hX_meas measurableSet_Ici).2 hX_nonneg
  have hsurv_eq : ∀ u : ℝ, ENNReal.ofReal (1 - cdf μ u) = μ (Set.Ioi u) := by
    intro u
    rw [cdf_eq_real μ u, ← compl_Iic, measureReal_def,
      measure_compl measurableSet_Iic (measure_ne_top μ _), measure_univ,
      ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hmeas_lhs :
      AEStronglyMeasurable (fun u : ℝ => Real.exp (-s * u) * (1 - cdf μ u))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((Real.measurable_exp.comp (measurable_const_mul (-s))).mul
      (measurable_const.sub (monotone_cdf μ).measurable)).aestronglyMeasurable
  have hnonneg_lhs :
      0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun u : ℝ => Real.exp (-s * u) * (1 - cdf μ u) :=
    ae_of_all _ fun u => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (cdf_le_one μ u))
  have hjoint_meas :
      Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (-s * p.1)) *
          (Set.Ioi p.1).indicator (fun _ => (1 : ℝ≥0∞)) p.2) := by
    have hind_eq :
        (fun p : ℝ × ℝ =>
          ENNReal.ofReal (Real.exp (-s * p.1)) *
            (Set.Ioi p.1).indicator (fun _ => (1 : ℝ≥0∞)) p.2) =
          fun p : ℝ × ℝ =>
            ENNReal.ofReal (Real.exp (-s * p.1)) *
              {p : ℝ × ℝ | p.1 < p.2}.indicator (fun _ => (1 : ℝ≥0∞)) p := by
      ext ⟨u, x⟩
      by_cases hux : u < x <;> simp [hux]
    rw [hind_eq]
    refine Measurable.mul ?_
      (measurable_const.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet)
    exact (Real.measurable_exp.comp
      ((measurable_const_mul (-s)).comp measurable_fst)).ennreal_ofReal
  have hinner : ∀ x : ℝ, 0 ≤ x →
      (∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-s * u)) *
          (Set.Ioi u).indicator (fun _ => (1 : ℝ≥0∞)) x) =
        ENNReal.ofReal ((1 - Real.exp (-s * x)) / s) := by
    intro x hx
    have hsplit :
        (∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-s * u)) *
            (Set.Ioi u).indicator (fun _ => (1 : ℝ≥0∞)) x) =
          ∫⁻ u in Set.Ioo (0 : ℝ) x, ENNReal.ofReal (Real.exp (-s * u)) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun u => ?_
      by_cases hu : 0 < u
      · by_cases hux : u < x
        · have hmem : u ∈ Set.Ioo (0 : ℝ) x := ⟨hu, hux⟩
          simp [hu, hux, hmem]
        · have hmem : u ∉ Set.Ioo (0 : ℝ) x := fun h => hux h.2
          simp [hu, hux, hmem]
      · have hmem : u ∉ Set.Ioo (0 : ℝ) x := fun h => hu h.1
        simp [hu, hmem]
    rw [hsplit]
    have hanti := lintegral_exponentialPDF_eq_antiDeriv hs x
    have hIcc_Ioo :
        ∫⁻ u in Set.Icc (0 : ℝ) x, exponentialPDF s u =
          ∫⁻ u in Set.Ioo (0 : ℝ) x, exponentialPDF s u := by
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae ?_
      have h0 : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := (volume : Measure ℝ).ae_ne 0
      have hx_ne : ∀ᵐ u ∂volume, u ≠ x := (volume : Measure ℝ).ae_ne x
      filter_upwards [h0, hx_ne] with u hu0 hux
      by_cases hmem : u ∈ Set.Ioo 0 x
      · simp [hmem, Set.Ioo_subset_Icc_self hmem]
      · have hnot : u ∉ Set.Icc 0 x := fun h =>
          hmem ⟨lt_of_le_of_ne h.1 hu0.symm, lt_of_le_of_ne h.2 hux⟩
        simp [hmem, hnot]
    rw [lintegral_Iic_eq_lintegral_Iio_add_Icc _ hx,
      lintegral_exponentialPDF_of_nonpos (le_refl 0), zero_add,
      hIcc_Ioo, ite_eq_left hx] at hanti
    have hmeas_exp : Measurable (fun u : ℝ => Real.exp (-s * u)) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_id)
    have hscale_pdf :
        ∫⁻ u in Set.Ioo (0 : ℝ) x, exponentialPDF s u =
          ENNReal.ofReal s * ∫⁻ u in Set.Ioo (0 : ℝ) x, ENNReal.ofReal (Real.exp (-s * u)) := by
      rw [← lintegral_const_mul _ hmeas_exp.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      rw [exponentialPDF_of_nonneg hu.1.le, ENNReal.ofReal_mul hs.le, neg_mul]
    rw [hscale_pdf] at hanti
    have hs_ne0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
    have hs_netop : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdiv :
        ∫⁻ u in Set.Ioo (0 : ℝ) x, ENNReal.ofReal (Real.exp (-s * u)) =
          ENNReal.ofReal (1 - Real.exp (-s * x)) / ENNReal.ofReal s := by
      have hanti' :
          (∫⁻ u in Set.Ioo (0 : ℝ) x, ENNReal.ofReal (Real.exp (-s * u))) * ENNReal.ofReal s =
            ENNReal.ofReal (1 - Real.exp (-s * x)) := by
        simpa [mul_comm] using hanti
      rw [← hanti', ENNReal.mul_div_cancel_right hs_ne0 hs_netop]
    rw [hdiv, ENNReal.ofReal_div_of_pos hs]
  have houter_nonneg : ∀ᵐ x ∂μ, 0 ≤ (1 - Real.exp (-s * x)) / s := by
    filter_upwards [hμ_nonneg] with x hx
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hs.le
  have houter_meas : AEStronglyMeasurable (fun x : ℝ => (1 - Real.exp (-s * x)) / s) μ :=
    ((measurable_const.sub (Real.measurable_exp.comp (measurable_const_mul (-s)))).div_const
      s).aestronglyMeasurable
  have houter_int : Integrable (fun x : ℝ => (1 - Real.exp (-s * x)) / s) μ := by
    refine Integrable.mono' (integrable_const (1 / s)) houter_meas ?_
    filter_upwards [hμ_nonneg] with x hx
    have hnn : 0 ≤ (1 - Real.exp (-s * x)) / s :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hs.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hs.le
  have hF : AEMeasurable
      (Function.uncurry fun x y =>
        ENNReal.ofReal (Real.exp (-s * x)) * (Set.Ioi x).indicator (fun _ => (1 : ℝ≥0∞)) y)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) :=
    hjoint_meas.aemeasurable
  have hlhs_eq :
      (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * x) * (1 - cdf μ x))) =
        ∫⁻ x in Set.Ioi (0 : ℝ),
          ∫⁻ y, ENNReal.ofReal (Real.exp (-s * x)) *
            (Set.Ioi x).indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hsurv_eq x,
      ← one_mul (μ (Set.Ioi x)),
      ← lintegral_indicator_const measurableSet_Ioi (1 : ℝ≥0∞),
      ← lintegral_const_mul _ (measurable_const.indicator measurableSet_Ioi)]
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg_lhs hmeas_lhs,
    hlhs_eq, lintegral_lintegral_swap hF,
    lintegral_congr_ae (hμ_nonneg.mono fun y hy => hinner y hy),
    ← integral_eq_lintegral_of_nonneg_ae houter_nonneg houter_meas]
  have hint_exp : Integrable (fun x : ℝ => Real.exp (-s * x)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.measurable_exp.comp (measurable_const_mul (-s))).aestronglyMeasurable ?_
    filter_upwards [hμ_nonneg] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_sub (integrable_const (1 : ℝ)) hint_exp,
    integral_const, probReal_univ, one_smul]
  have hmgf : ∫ x, Real.exp (-s * x) ∂μ = laplaceTransform X P s := by
    change mgf id (P.map X) (-s) = mgf X P (-s)
    rw [mgf_id_map hX_meas]
  rw [hmgf]

/-- If a nonnegative random variable `X` satisfies Cramér's condition and
`(laplaceTransform X P t)⁻¹` coincides with `1 + r⁻¹ * t` (`0 < r`) on a neighborhood of `0`,
then `X` has law `expMeasure r`. -/
theorem hasLaw_expMeasure_of_inv_laplaceTransform_eventuallyEq
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) (hX_meas : AEMeasurable X P)
    (hCramer : CramersCondition X P) {r : ℝ} (hr : 0 < r)
    (heq_inv : ∀ᶠ t in 𝓝 (0 : ℝ), (laplaceTransform X P t)⁻¹ = 1 + r⁻¹ * t) :
    HasLaw X (expMeasure r) P := by
  obtain ⟨t₀, ht₀, hint⟩ := hCramer
  set a : ℝ := min t₀ r
  have ha : 0 < a := lt_min ht₀ hr
  set U : Set ℝ := Set.Ioi (-a)
  have hU_sub : U ⊆ Set.Ioi (-t₀) := Set.Ioi_subset_Ioi (neg_le_neg (min_le_left t₀ r))
  have hL_an : AnalyticOnNhd ℝ (laplaceTransform X P) U :=
    (analyticOnNhd_laplaceTransform_Ioi hX_nonneg ht₀ hint).mono hU_sub
  set g : ℝ → ℝ := fun t => r / (r + t)
  have hg_an : AnalyticOnNhd ℝ g U := by
    intro t ht
    have hrt_pos : 0 < r + t := by
      have : -r ≤ -a := neg_le_neg (min_le_right t₀ r)
      linarith [mem_Ioi.mp ht]
    exact analyticAt_const.div (analyticAt_const.add analyticAt_id) hrt_pos.ne'
  have h_ev : laplaceTransform X P =ᶠ[𝓝 (0 : ℝ)] g := by
    have hrt_nhd : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < r + t :=
      (continuous_const.add continuous_id).isOpen_preimage (Set.Ioi 0) isOpen_Ioi |>.mem_nhds
        (by simpa using hr)
    filter_upwards [heq_inv, hrt_nhd] with t ht_inv hrt
    have h1_ne : 1 + r⁻¹ * t ≠ 0 := by
      have : 1 + r⁻¹ * t = (r + t) / r := by field_simp [hr.ne']
      rw [this]
      exact (div_pos hrt hr).ne'
    calc
      laplaceTransform X P t = ((laplaceTransform X P t)⁻¹)⁻¹ := (inv_inv _).symm
      _ = (1 + r⁻¹ * t)⁻¹ := by rw [ht_inv]
      _ = r / (r + t) := by field_simp [hr.ne', hrt.ne']
  have h_eqOn : Set.EqOn (laplaceTransform X P) g U :=
    hL_an.eqOn_of_preconnected_of_eventuallyEq hg_an (convex_Ioi (-a)).isPreconnected
      (by rw [mem_Ioi]; linarith) h_ev
  have h_laplace_nonneg : ∀ t : ℝ, 0 ≤ t →
      ∫ ω, Real.exp (-t * X ω) ∂P = ∫ x, Real.exp (-t * x) ∂(expMeasure r) := by
    intro t ht
    have htU : t ∈ U := by
      rw [mem_Ioi]
      linarith
    have hL_t : laplaceTransform X P t = r / (r + t) := h_eqOn htU
    have hexp_t : mgf id (expMeasure r) (-t) = r / (r + t) := by
      rw [TauCeti.Probability.mgf_id_expMeasure hr (by linarith : -t < r)]
      ring_nf
    exact hL_t.trans hexp_t.symm
  have h_prob_exp : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  set μ₁ : Measure ℝ≥0 := P.map (fun ω => Real.toNNReal (X ω))
  set μ₂ : Measure ℝ≥0 := (expMeasure r).map Real.toNNReal
  have hX_nnreal_meas : AEMeasurable (fun ω => Real.toNNReal (X ω)) P :=
    measurable_real_toNNReal.comp_aemeasurable hX_meas
  have h_prob_μ₁ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX_nnreal_meas MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have h_prob_μ₂ : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable measurable_real_toNNReal.aemeasurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcoe_meas : Measurable (NNReal.toReal : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  have hμ₁_eq_μ₂ : μ₁ = μ₂ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht => ?_
    have hmeas_exp : AEStronglyMeasurable (fun y : ℝ≥0 => Real.exp (-t * (y : ℝ))) μ₁ :=
      (Real.measurable_exp.comp
        ((measurable_const_mul (-t)).comp hcoe_meas)).aestronglyMeasurable
    have hmeas_exp₂ : AEStronglyMeasurable (fun y : ℝ≥0 => Real.exp (-t * (y : ℝ))) μ₂ :=
      (Real.measurable_exp.comp
        ((measurable_const_mul (-t)).comp hcoe_meas)).aestronglyMeasurable
    rw [integral_map hX_nnreal_meas hmeas_exp,
      integral_map measurable_real_toNNReal.aemeasurable hmeas_exp₂]
    have hlhs :
        (∫ ω, Real.exp (-t * (Real.toNNReal (X ω) : ℝ)) ∂P) = ∫ ω, Real.exp (-t * X ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hX_nonneg] with ω hω
      rw [Real.coe_toNNReal _ hω]
    have hrhs :
        (∫ x, Real.exp (-t * (Real.toNNReal x : ℝ)) ∂(expMeasure r)) =
          ∫ x, Real.exp (-t * x) ∂(expMeasure r) := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
      rw [Real.coe_toNNReal _ hx.le]
    rw [hlhs, hrhs]
    exact h_laplace_nonneg t ht
  have hmap_eq : P.map X = expMeasure r := by
    have h1 : μ₁.map NNReal.toReal = P.map X := by
      change (P.map (fun ω => Real.toNNReal (X ω))).map NNReal.toReal = P.map X
      rw [AEMeasurable.map_map_of_aemeasurable hcoe_meas.aemeasurable hX_nnreal_meas]
      refine Measure.map_congr ?_
      filter_upwards [hX_nonneg] with ω hω
      exact Real.coe_toNNReal _ hω
    have h2 : μ₂.map NNReal.toReal = expMeasure r := by
      change ((expMeasure r).map Real.toNNReal).map NNReal.toReal = expMeasure r
      rw [AEMeasurable.map_map_of_aemeasurable hcoe_meas.aemeasurable
        measurable_real_toNNReal.aemeasurable]
      have hid : (expMeasure r).map (NNReal.toReal ∘ Real.toNNReal) = (expMeasure r).map id := by
        refine Measure.map_congr ?_
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
        exact Real.coe_toNNReal _ hx.le
      rw [hid, Measure.map_id]
    rw [← h1, ← h2, hμ₁_eq_μ₂]
  exact ⟨hX_meas, hmap_eq⟩

/-- Converse / hypoexponential density identity: for `1 ≤ n`, independent exponential variables
`X₁, …, Xₙ` with common positive rate `r`, and pairwise distinct positive weights `μ₁, …, μₙ`,
the linear combination `∑ᵢ μᵢ Xᵢ` has the distinct-rate hypoexponential density. -/
theorem hasLaw_sum_const_mul_expMeasure_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) {r : ℝ} (hr : 0 < r)
    (hX : ∀ i : Fin n, HasLaw (X i) (expMeasure r) P)
    {μ : Fin n → ℝ} (hμ_pos : ∀ i : Fin n, 0 < μ i) (hμ_inj : Function.Injective μ) :
    HasLaw (fun ω => ∑ i : Fin n, μ i * X i ω)
      (volume.withDensity fun x => ENNReal.ofReal
        (if 0 ≤ x then
          ∑ j : Fin n,
            ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
              exponentialPDFReal r (x / μ j)
        else 0)) P := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  set lam : Fin n → ℝ := fun i => r / μ i
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i => div_pos hr (hμ_pos i)
  have hlam_inj : Function.Injective lam := by
    intro i j hij
    have hmul : r * μ j = r * μ i := (div_eq_div_iff (hμ_pos i).ne' (hμ_pos j).ne').mp hij
    exact hμ_inj (mul_left_cancel₀ hr.ne' hmul.symm)
  have hindep_scaled : iIndepFun (fun i ω => μ i * X i ω) P :=
    hindep.comp (fun i x => μ i * x) (fun i => measurable_const_mul (μ i))
  have hX_scaled : ∀ i : Fin n, HasLaw (fun ω => μ i * X i ω) (expMeasure (lam i)) P := by
    intro i
    have hmap := (hasLaw_map (measurable_const_mul (μ i)).aemeasurable).comp (hX i)
    rwa [TauCeti.Probability.expMeasure_map_const_mul (hμ_pos i)] at hmap
  have hlaw_hypo :
      HasLaw (fun ω => ∑ i : Fin n, μ i * X i ω)
        (TauCeti.Probability.hypoexponentialMeasure lam) P := by
    have hsum := hindep_scaled.hasLaw_sum_hypoexponentialMeasure hX_scaled
    simpa [Finset.sum_apply] using hsum
  rw [TauCeti.Probability.hypoexponentialMeasure_eq_withDensity lam] at hlaw_hypo
  have hdens_ae :
      TauCeti.Probability.hypoexponentialPDF lam =ᵐ[volume]
        fun x => ENNReal.ofReal
          (if 0 ≤ x then
            ∑ j : Fin n,
              ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
                exponentialPDFReal r (x / μ j)
          else 0) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
    rcases hx.lt_or_gt with hx_neg | hx_pos
    · rw [TauCeti.Probability.hypoexponentialPDF_eq_ofReal,
        TauCeti.Probability.hypoexponentialPDFReal_of_nonpos _ hx_neg.le,
        ite_eq_right (not_le.mpr hx_neg), ENNReal.ofReal_zero]
    · rw [TauCeti.Probability.hypoexponentialPDF_eq_ofReal,
        TauCeti.Probability.hypoexponentialPDFReal_of_injective hlam_pos hlam_inj hx_pos,
        ite_eq_left hx_pos.le]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hμj_ne : μ j ≠ 0 := (hμ_pos j).ne'
      have hx_div : 0 ≤ x / μ j := div_nonneg hx_pos.le (hμ_pos j).le
      have hpdf_j : exponentialPDFReal r (x / μ j) = r * Real.exp (-(lam j * x)) := by
        simp only [exponentialPDFReal, gammaPDFReal, Real.rpow_one, Real.Gamma_one, div_one,
          sub_self, Real.rpow_zero, mul_one, ite_eq_left hx_div, lam]
        congr 2
        ring
      have hprod_j :
          (∏ i ∈ Finset.univ.erase j, lam i / (lam i - lam j)) =
            ∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        have hμi_ne : μ i ≠ 0 := (hμ_pos i).ne'
        have hdiff_ne : μ j - μ i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hμ_inj h.symm))
        dsimp [lam]
        field_simp [hr.ne', hμi_ne, hμj_ne, hdiff_ne]
      rw [hpdf_j, hprod_j]
      dsimp [lam]
      field_simp [hμj_ne]
  exact ⟨hlaw_hypo.aemeasurable, hlaw_hypo.map_eq.trans (withDensity_congr_ae hdens_ae)⟩

end Papers.arxiv_2012_08498
