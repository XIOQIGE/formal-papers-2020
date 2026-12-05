module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Jiawei Zhang, "Online
   Resource Allocation with Stochastic Resource Consumption", arXiv:2012.07933v2,
   https://arxiv.org/abs/2012.07933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# Typical-Class Regularity Conditions and CDF-Moment Ratio Bounds

This module formalizes the regularity conditions for size distributions and the resulting
CDF-to-first-moment ratio bounds for `arXiv:2012.07933`.

## Main declarations

* `Papers.«arxiv-2012.07933».IsTypicalClass`: regularity predicate bundling the typical-class
  scaling condition near `0`, continuous Lebesgue density on `(0, ωbar]`, and monotonicity of
  `w ↦ w ^ 3 * f w` on `(0, ωbar)`.
* `Papers.«arxiv-2012.07933».IsTypicalClass.behavior_at_zero_Ioc`,
  `Papers.«arxiv-2012.07933».IsTypicalClass.cube_mul_density_mono_Ioc`: boundary extensions to
  `(0, ωbar]` by continuity.
* `Papers.«arxiv-2012.07933».IsTypicalClass.cdf_eq_intervalIntegral_density`,
  `Papers.«arxiv-2012.07933».IsTypicalClass.setIntegral_Ioc_eq_intervalIntegral_mul_density`,
  `Papers.«arxiv-2012.07933».IsTypicalClass.hasDerivAt_cdf`: integral and derivative identities
  relating `ProbabilityTheory.cdf μ` and the density `f` on `[0, ωbar]`.
* `Papers.«arxiv-2012.07933».IsTypicalClass.cdf_pos_of_cdf_ωbar_pos`,
  `Papers.«arxiv-2012.07933».IsTypicalClass.density_pos_of_cdf_ωbar_pos`: strict positivity of the
  CDF and density on `(0, ωbar]` when `0 < ProbabilityTheory.cdf μ ωbar`.
* `Papers.«arxiv-2012.07933».typicalM1`, `Papers.«arxiv-2012.07933».typicalM2`,
  `Papers.«arxiv-2012.07933».typicalM`, `Papers.«arxiv-2012.07933».typicalM1_mul_integral_le`,
  `Papers.«arxiv-2012.07933».mul_cdf_le_typicalM2_mul_integral`,
  `Papers.«arxiv-2012.07933».one_lt_typicalM`,
  `Papers.«arxiv-2012.07933».typical_ratio_bound`: explicit constants and CDF-to-first-moment
  ratio bounds under the zero-scaling condition.
* `Papers.«arxiv-2012.07933».isTypicalClass_uniformUnit`: concrete benchmark witness for the
  standard uniform distribution on `(0, 1]`.

## Source correspondence

* Section 3.2, Assumption 2 in `arXiv:2012.07933v2`:
  `Papers.«arxiv-2012.07933».IsTypicalClass`.
* Section 3.2 & Appendix C, Lemma 4 in `arXiv:2012.07933v2`:
  `Papers.«arxiv-2012.07933».typicalM1`, `Papers.«arxiv-2012.07933».typicalM2`,
  `Papers.«arxiv-2012.07933».typicalM`, `Papers.«arxiv-2012.07933».typicalM1_mul_integral_le`,
  `Papers.«arxiv-2012.07933».mul_cdf_le_typicalM2_mul_integral`,
  `Papers.«arxiv-2012.07933».one_lt_typicalM`,
  `Papers.«arxiv-2012.07933».typical_ratio_bound`.

## Formalization Notes

None for the formalized statements; the proof of Lemma 4 (Appendix C) in the source paper writes
`1 - γ₁` in place of `1 - 1 / γ₁` in the expression for `M₂`, which is corrected in
`Papers.«arxiv-2012.07933».typicalM2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2012_07933

/-! ### Typical-class regularity conditions -/

/-- Regularity assumptions for a nonnegative size probability measure `μ` with density `f` on
`(0, ωbar]` and scaling constants `0 < lam < 1 < gam1 < gam2`. -/
structure IsTypicalClass (μ : Measure ℝ) (f : ℝ → ℝ) (ωbar lam gam1 gam2 : ℝ) : Prop where
  /-- Upper cutoff `ωbar` of the regularity interval `(0, ωbar]` is strictly positive. -/
  ωbar_pos : 0 < ωbar
  /-- Scaling ratio `lam` is strictly positive. -/
  lam_pos : 0 < lam
  /-- Scaling ratio `lam` is strictly less than `1`. -/
  lam_lt_one : lam < 1
  /-- Lower CDF scaling factor `gam1` is strictly greater than `1`. -/
  one_lt_gam1 : 1 < gam1
  /-- Upper CDF scaling factor `gam2` strictly exceeds `gam1`. -/
  gam1_lt_gam2 : gam1 < gam2
  /-- `μ` is a probability measure on `ℝ`. -/
  prob : IsProbabilityMeasure μ
  /-- `μ` assigns zero mass to the nonpositive half-line `(-∞, 0]`. -/
  nonpos_zero : μ (Set.Iic 0) = 0
  /-- The cumulative distribution function of `μ` is continuous on `ℝ`. -/
  cdf_continuous : Continuous (ProbabilityTheory.cdf μ)
  /-- The density `f` is nonnegative on `(0, ωbar]`. -/
  density_nonneg : ∀ w ∈ Set.Ioc 0 ωbar, 0 ≤ f w
  /-- The density `f` is continuous on `(0, ωbar]`. -/
  density_continuousOn : ContinuousOn f (Set.Ioc 0 ωbar)
  /-- Restricted to `(0, ωbar]`, `μ` has Lebesgue density `f`. -/
  withDensity_eq :
    μ.restrict (Set.Ioc 0 ωbar) =
      (MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).restrict
        (Set.Ioc 0 ωbar)
  /-- Two-sided scaling inequality near `0` for `cdf μ` on `(0, ωbar)`. -/
  behavior_at_zero :
    ∀ w ∈ Set.Ioo 0 ωbar,
      gam1 * ProbabilityTheory.cdf μ (lam * w) ≤ ProbabilityTheory.cdf μ w ∧
        ProbabilityTheory.cdf μ w ≤ gam2 * ProbabilityTheory.cdf μ (lam * w)
  /-- The weighted density `w ↦ w ^ 3 * f w` is non-decreasing on `(0, ωbar)`. -/
  cube_mul_density_mono : MonotoneOn (fun w ↦ w ^ 3 * f w) (Set.Ioo 0 ωbar)

private lemma cdf_eq_zero_of_nonpos_aux {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iic 0) = 0) {x : ℝ} (hx : x ≤ 0) :
    ProbabilityTheory.cdf μ x = 0 := by
  rw [ProbabilityTheory.cdf_eq_real, MeasureTheory.measureReal_eq_zero_iff]
  exact measure_mono_null (Set.Iic_subset_Iic.mpr hx) h0

private lemma behavior_at_zero_left_Ioc_aux {μ : Measure ℝ} {ωbar lam gam1 : ℝ}
    (hωbar : 0 < ωbar) (hcdf : Continuous (ProbabilityTheory.cdf μ))
    (hbz :
      ∀ w ∈ Set.Ioo 0 ωbar,
        gam1 * ProbabilityTheory.cdf μ (lam * w) ≤ ProbabilityTheory.cdf μ w) :
    ∀ w ∈ Set.Ioc 0 ωbar,
      gam1 * ProbabilityTheory.cdf μ (lam * w) ≤ ProbabilityTheory.cdf μ w := by
  intro w hw
  rcases hw.2.lt_or_eq with hlt | heq
  · exact hbz w ⟨hw.1, hlt⟩
  · subst heq
    have hmem : Set.Ioo 0 w ∈ 𝓝[<] w := Ioo_mem_nhdsLT hωbar
    have hlow : Tendsto (fun u ↦ gam1 * ProbabilityTheory.cdf μ (lam * u))
        (𝓝[<] w) (𝓝 (gam1 * ProbabilityTheory.cdf μ (lam * w))) :=
      ((continuous_const.mul (hcdf.comp (continuous_const.mul continuous_id))).tendsto
        w).mono_left nhdsWithin_le_nhds
    have hmid : Tendsto (ProbabilityTheory.cdf μ) (𝓝[<] w)
        (𝓝 (ProbabilityTheory.cdf μ w)) :=
      (hcdf.tendsto w).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlow hmid (eventually_of_mem hmem fun u hu ↦ hbz u hu)

private lemma behavior_at_zero_Ioc_aux {μ : Measure ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hωbar : 0 < ωbar) (hcdf : Continuous (ProbabilityTheory.cdf μ))
    (hbz :
      ∀ w ∈ Set.Ioo 0 ωbar,
        gam1 * ProbabilityTheory.cdf μ (lam * w) ≤ ProbabilityTheory.cdf μ w ∧
          ProbabilityTheory.cdf μ w ≤ gam2 * ProbabilityTheory.cdf μ (lam * w)) :
    ∀ w ∈ Set.Ioc 0 ωbar,
      gam1 * ProbabilityTheory.cdf μ (lam * w) ≤ ProbabilityTheory.cdf μ w ∧
        ProbabilityTheory.cdf μ w ≤ gam2 * ProbabilityTheory.cdf μ (lam * w) := by
  intro w hw
  refine ⟨behavior_at_zero_left_Ioc_aux hωbar hcdf (fun u hu ↦ (hbz u hu).1) w hw, ?_⟩
  rcases hw.2.lt_or_eq with hlt | heq
  · exact (hbz w ⟨hw.1, hlt⟩).2
  · subst heq
    have hmem : Set.Ioo 0 w ∈ 𝓝[<] w := Ioo_mem_nhdsLT hωbar
    have hmid : Tendsto (ProbabilityTheory.cdf μ) (𝓝[<] w)
        (𝓝 (ProbabilityTheory.cdf μ w)) :=
      (hcdf.tendsto w).mono_left nhdsWithin_le_nhds
    have hupp : Tendsto (fun u ↦ gam2 * ProbabilityTheory.cdf μ (lam * u))
        (𝓝[<] w) (𝓝 (gam2 * ProbabilityTheory.cdf μ (lam * w))) :=
      ((continuous_const.mul (hcdf.comp (continuous_const.mul continuous_id))).tendsto
        w).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hmid hupp (eventually_of_mem hmem fun u hu ↦ (hbz u hu).2)

private lemma cdf_pos_of_cdf_ωbar_pos_aux {μ : Measure ℝ}
    {ωbar lam gam1 gam2 : ℝ} (hωbar : 0 < ωbar) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hcdf : Continuous (ProbabilityTheory.cdf μ))
    (hbz :
      ∀ w ∈ Set.Ioo 0 ωbar,
        gam1 * ProbabilityTheory.cdf μ (lam * w) ≤ ProbabilityTheory.cdf μ w ∧
          ProbabilityTheory.cdf μ w ≤ gam2 * ProbabilityTheory.cdf μ (lam * w))
    (hω : 0 < ProbabilityTheory.cdf μ ωbar) :
    ∀ w > 0, 0 < ProbabilityTheory.cdf μ w := by
  have hbzIoc := behavior_at_zero_Ioc_aux hωbar hcdf hbz
  intro w hw
  rcases le_or_gt ωbar w with hle | hlt
  · exact hω.trans_le (ProbabilityTheory.monotone_cdf μ hle)
  · by_contra hle0
    have hzero : ProbabilityTheory.cdf μ w = 0 :=
      le_antisymm (not_lt.mp hle0) (ProbabilityTheory.cdf_nonneg μ w)
    have hstep : ∀ k : ℕ, ∀ u ∈ Set.Ioc 0 ωbar, lam ^ k * u ≤ w →
        ProbabilityTheory.cdf μ u = 0 := by
      intro k
      induction k with
      | zero =>
          intro u _ huw
          rw [pow_zero, one_mul] at huw
          exact le_antisymm ((ProbabilityTheory.monotone_cdf μ huw).trans_eq hzero)
            (ProbabilityTheory.cdf_nonneg μ u)
      | succ k ih =>
          intro u hu huw
          have hlamu_pos : 0 < lam * u := mul_pos hlam0 hu.1
          have hlamu_le : lam * u ≤ ωbar :=
            (mul_le_of_le_one_left hu.1.le hlam1.le).trans hu.2
          have hlamu_zero : ProbabilityTheory.cdf μ (lam * u) = 0 := by
            apply ih (lam * u) ⟨hlamu_pos, hlamu_le⟩
            calc
              lam ^ k * (lam * u) = lam ^ (k + 1) * u := by rw [pow_succ]; ring
              _ ≤ w := huw
          have hupp : ProbabilityTheory.cdf μ u ≤ gam2 * ProbabilityTheory.cdf μ (lam * u) :=
            (hbzIoc u hu).2
          rw [hlamu_zero, mul_zero] at hupp
          exact le_antisymm hupp (ProbabilityTheory.cdf_nonneg μ u)
    have htend : Tendsto (fun k : ℕ ↦ lam ^ k * ωbar) atTop (𝓝 (0 * ωbar)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).mul_const ωbar
    rw [zero_mul] at htend
    obtain ⟨k, hk⟩ := (htend.eventually (eventually_lt_nhds hw)).exists
    have hω_zero : ProbabilityTheory.cdf μ ωbar = 0 :=
      hstep k ωbar ⟨hωbar, le_rfl⟩ hk.le
    exact hω.ne' hω_zero

namespace IsTypicalClass

variable {μ : Measure ℝ} {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}

/-- Under `IsTypicalClass`, `cdf μ x = 0` for all `x ≤ 0`. -/
theorem cdf_eq_zero_of_nonpos (h : IsTypicalClass μ f ωbar lam gam1 gam2)
    {x : ℝ} (hx : x ≤ 0) : ProbabilityTheory.cdf μ x = 0 := by
  have := h.prob
  exact cdf_eq_zero_of_nonpos_aux h.nonpos_zero hx

/-- Extension of the zero-scaling condition `behavior_at_zero` from `(0, ωbar)` to `(0, ωbar]` by
continuity of `ProbabilityTheory.cdf μ`. -/
theorem behavior_at_zero_Ioc (h : IsTypicalClass μ f ωbar lam gam1 gam2) :
    ∀ w ∈ Set.Ioc 0 ωbar,
      gam1 * ProbabilityTheory.cdf μ (lam * w) ≤ ProbabilityTheory.cdf μ w ∧
        ProbabilityTheory.cdf μ w ≤ gam2 * ProbabilityTheory.cdf μ (lam * w) :=
  behavior_at_zero_Ioc_aux h.ωbar_pos h.cdf_continuous h.behavior_at_zero

/-- Extension of the monotonicity of `w ↦ w ^ 3 * f w` from `(0, ωbar)` to `(0, ωbar]` by
continuity of `f` on `(0, ωbar]`. -/
theorem cube_mul_density_mono_Ioc (h : IsTypicalClass μ f ωbar lam gam1 gam2) :
    MonotoneOn (fun w ↦ w ^ 3 * f w) (Set.Ioc 0 ωbar) := by
  intro w₁ hw₁ w₂ hw₂ hw₁₂
  rcases hw₂.2.lt_or_eq with hlt₂ | heq₂
  · exact h.cube_mul_density_mono ⟨hw₁.1, hw₁₂.trans_lt hlt₂⟩ ⟨hw₂.1, hlt₂⟩ hw₁₂
  · rcases hw₁₂.eq_or_lt with rfl | hlt₁
    · exact le_rfl
    · subst heq₂
      have hg_cont : ContinuousOn (fun w ↦ w ^ 3 * f w) (Set.Ioc 0 w₂) :=
        (continuous_pow 3).continuousOn.mul h.density_continuousOn
      have hg_within : ContinuousWithinAt (fun w ↦ w ^ 3 * f w) (Set.Ioc 0 w₂) w₂ :=
        hg_cont.continuousWithinAt ⟨hw₂.1, le_rfl⟩
      have hsub : 𝓝[<] w₂ ≤ 𝓝[Set.Ioc 0 w₂] w₂ :=
        le_inf nhdsWithin_le_nhds
          (le_principal_iff.mpr
            (eventually_of_mem (Ioo_mem_nhdsLT hw₂.1) Ioo_subset_Ioc_self))
      have htend : Tendsto (fun w ↦ w ^ 3 * f w) (𝓝[<] w₂) (𝓝 (w₂ ^ 3 * f w₂)) :=
        hg_within.tendsto.mono_left hsub
      refine ge_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsLT hlt₁) fun u hu ↦ ?_)
      exact h.cube_mul_density_mono ⟨hw₁.1, hlt₁⟩ ⟨hw₁.1.trans hu.1, hu.2⟩ hu.1.le

/-- The density `f` is Lebesgue integrable on `(a, b]` for every `0 ≤ a` and `b ≤ ωbar`. -/
theorem integrableOn_density_Ioc (h : IsTypicalClass μ f ωbar lam gam1 gam2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ ωbar) :
    IntegrableOn f (Set.Ioc a b) MeasureTheory.volume := by
  have := h.prob
  have hsub : Set.Ioc a b ⊆ Set.Ioc 0 ωbar := Set.Ioc_subset_Ioc ha hb
  have haesm : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioc a b)) :=
    (h.density_continuousOn.mono hsub).aestronglyMeasurable measurableSet_Ioc
  have hfin : HasFiniteIntegral f (MeasureTheory.volume.restrict (Set.Ioc a b)) := by
    rw [HasFiniteIntegral]
    have hcongr :
        ∫⁻ x in Set.Ioc a b, ‖f x‖ₑ ∂MeasureTheory.volume =
          ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (f x) ∂MeasureTheory.volume := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      exact Real.eNorm_of_nonneg (h.density_nonneg x (hsub hx))
    have hmeas_eq :
        (MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (Set.Ioc a b) =
          μ (Set.Ioc a b) := by
      have h1 :
          (MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (Set.Ioc a b) =
            ((MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).restrict
              (Set.Ioc 0 ωbar)) (Set.Ioc a b) := by
        rw [Measure.restrict_apply' measurableSet_Ioc, inter_eq_left.mpr hsub]
      rw [h1, ← h.withDensity_eq, Measure.restrict_apply' measurableSet_Ioc,
        inter_eq_left.mpr hsub]
    rw [hcongr, ← withDensity_apply _ measurableSet_Ioc, hmeas_eq]
    exact measure_lt_top μ (Set.Ioc a b)
  exact ⟨haesm, hfin⟩

/-- The density `f` is interval integrable on `a..b` for every `0 ≤ a ≤ b ≤ ωbar`. -/
theorem intervalIntegrable_density (h : IsTypicalClass μ f ωbar lam gam1 gam2)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ωbar) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (h.integrableOn_density_Ioc ha hb)

/-- On `[0, ωbar]`, `ProbabilityTheory.cdf μ x` equals the interval integral
`∫ u in (0 : ℝ)..x, f u`. -/
theorem cdf_eq_intervalIntegral_density (h : IsTypicalClass μ f ωbar lam gam1 gam2) :
    ∀ x ∈ Set.Icc 0 ωbar, ProbabilityTheory.cdf μ x = ∫ u in (0 : ℝ)..x, f u := by
  intro x hx
  have := h.prob
  have hsub : Set.Ioc 0 x ⊆ Set.Ioc 0 ωbar := Set.Ioc_subset_Ioc_right hx.2
  have hint : IntegrableOn f (Set.Ioc 0 x) MeasureTheory.volume :=
    h.integrableOn_density_Ioc le_rfl hx.2
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 x)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ h.density_nonneg u (hsub hu)
  have hreal :
      μ.real (Set.Ioc 0 x) =
        (MeasureTheory.volume.withDensity (fun y ↦ ENNReal.ofReal (f y))).real (Set.Ioc 0 x) := by
    have h1 :
        μ (Set.Ioc 0 x) =
          (MeasureTheory.volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) (Set.Ioc 0 x) := by
      have hL : μ (Set.Ioc 0 x) = (μ.restrict (Set.Ioc 0 ωbar)) (Set.Ioc 0 x) := by
        rw [Measure.restrict_apply' measurableSet_Ioc, inter_eq_left.mpr hsub]
      have hR :
          (MeasureTheory.volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) (Set.Ioc 0 x) =
            ((MeasureTheory.volume.withDensity (fun y ↦ ENNReal.ofReal (f y))).restrict
              (Set.Ioc 0 ωbar)) (Set.Ioc 0 x) := by
        rw [Measure.restrict_apply' measurableSet_Ioc, inter_eq_left.mpr hsub]
      rw [hL, h.withDensity_eq, ← hR]
    rw [measureReal_def, measureReal_def, h1]
  calc
    ProbabilityTheory.cdf μ x = ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf μ 0 := by
      rw [h.cdf_eq_zero_of_nonpos le_rfl, sub_zero]
    _ = μ.real (Set.Ioc 0 x) := (Measure.measureReal_Ioc_eq_cdf_sub μ hx.1).symm
    _ = (MeasureTheory.volume.withDensity (fun y ↦ ENNReal.ofReal (f y))).real (Set.Ioc 0 x) :=
      hreal
    _ = ∫ u in Set.Ioc 0 x, f u ∂MeasureTheory.volume :=
      TauCeti.Probability.measureReal_withDensity_ofReal hnn measurableSet_Ioc
        hint.aestronglyMeasurable.aemeasurable
    _ = ∫ u in (0 : ℝ)..x, f u := (intervalIntegral.integral_of_le hx.1).symm

/-- For `0 ≤ a ≤ b ≤ ωbar` and any function `g` continuous on `[a, b]`, the weighted product
`u ↦ g u * f u` is interval integrable on `a..b`. -/
theorem intervalIntegrable_mul_density (h : IsTypicalClass μ f ωbar lam gam1 gam2)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ωbar) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun u ↦ g u * f u) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hsub : Set.Ioc a b ⊆ Set.Ioc 0 ωbar := Set.Ioc_subset_Ioc ha hb
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have haesm : AEStronglyMeasurable (fun u ↦ g u * f u)
      (MeasureTheory.volume.restrict (Set.Ioc a b)) :=
    ((hg.mono Ioc_subset_Icc_self).mul (h.density_continuousOn.mono hsub)).aestronglyMeasurable
      measurableSet_Ioc
  have hbound :
      ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioc a b), ‖g u * f u‖ ≤ C * f u := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_
    have hf0 : 0 ≤ f u := h.density_nonneg u (hsub hu)
    rw [norm_mul, Real.norm_of_nonneg hf0]
    exact mul_le_mul_of_nonneg_right (hC u (Ioc_subset_Icc_self hu)) hf0
  exact ((h.integrableOn_density_Ioc ha hb).integrable.const_mul C).mono' haesm hbound

private lemma setIntegral_Ioc_eq_intervalIntegral_mul_density_aux
    (h : IsTypicalClass μ f ωbar lam gam1 gam2)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ωbar) (g : ℝ → ℝ) :
    ∫ u in Set.Ioc a b, g u ∂μ = ∫ u in a..b, g u * f u := by
  have hsub : Set.Ioc a b ⊆ Set.Ioc 0 ωbar := Set.Ioc_subset_Ioc ha hb
  have hrestr :
      μ.restrict (Set.Ioc a b) =
        (MeasureTheory.volume.restrict (Set.Ioc a b)).withDensity
          (fun x ↦ ENNReal.ofReal (f x)) := by
    rw [← Measure.restrict_restrict_of_subset hsub, h.withDensity_eq,
      Measure.restrict_restrict_of_subset hsub, restrict_withDensity measurableSet_Ioc]
  have hf_meas : AEMeasurable f (MeasureTheory.volume.restrict (Set.Ioc a b)) :=
    (h.density_continuousOn.mono hsub).aemeasurable measurableSet_Ioc
  have hf_nn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc a b)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ h.density_nonneg u (hsub hu)
  rw [hrestr, TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn,
    intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- For `0 ≤ a ≤ b ≤ ωbar` and any `g` continuous on `[a, b]`, integration against `μ` on `(a, b]`
equals the Lebesgue interval integral of `g * f` over `a..b`. -/
theorem setIntegral_Ioc_eq_intervalIntegral_mul_density
    (h : IsTypicalClass μ f ωbar lam gam1 gam2) :
    ∀ a b, 0 ≤ a → a ≤ b → b ≤ ωbar → ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc a b) →
      ∫ u in Set.Ioc a b, g u ∂μ = ∫ u in a..b, g u * f u :=
  fun a b ha hab hb g _ ↦
    h.setIntegral_Ioc_eq_intervalIntegral_mul_density_aux a b ha hab hb g

/-- On `(0, ωbar)`, the cumulative distribution function `ProbabilityTheory.cdf μ` has derivative
`f w` at every point `w`. -/
theorem hasDerivAt_cdf (h : IsTypicalClass μ f ωbar lam gam1 gam2)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 ωbar) :
    HasDerivAt (ProbabilityTheory.cdf μ) (f w) w := by
  have hint : IntervalIntegrable f MeasureTheory.volume 0 w :=
    h.intervalIntegrable_density le_rfl hw.1.le hw.2.le
  have hmeas : StronglyMeasurableAtFilter f (𝓝 w) MeasureTheory.volume :=
    (h.density_continuousOn.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter
      isOpen_Ioo w hw
  have hcont : ContinuousAt f w :=
    (h.density_continuousOn.mono Ioo_subset_Ioc_self).continuousAt (Ioo_mem_nhds hw.1 hw.2)
  have hderiv : HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, f u) (f w) w :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  refine hderiv.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hw.1 hw.2) fun x hx ↦ ?_)
  exact h.cdf_eq_intervalIntegral_density x ⟨hx.1.le, hx.2.le⟩

/-- If `0 < ProbabilityTheory.cdf μ ωbar`, then `0 < ProbabilityTheory.cdf μ w` for all `w > 0`.
-/
theorem cdf_pos_of_cdf_ωbar_pos (h : IsTypicalClass μ f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf μ ωbar) :
    ∀ w > 0, 0 < ProbabilityTheory.cdf μ w := by
  have := h.prob
  exact cdf_pos_of_cdf_ωbar_pos_aux h.ωbar_pos h.lam_pos h.lam_lt_one h.cdf_continuous
    h.behavior_at_zero hω

/-- If `0 < ProbabilityTheory.cdf μ ωbar`, then the density `f` is strictly positive everywhere on
`(0, ωbar]`. -/
theorem density_pos_of_cdf_ωbar_pos (h : IsTypicalClass μ f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf μ ωbar) :
    ∀ w ∈ Set.Ioc 0 ωbar, 0 < f w := by
  intro w hw
  have hnn : 0 ≤ f w := h.density_nonneg w hw
  by_contra hle
  have hfw0 : f w = 0 := le_antisymm (not_lt.mp hle) hnn
  have hzero_on : ∀ u ∈ Set.Ioc 0 w, f u = 0 := by
    intro u hu
    have hu_mem : u ∈ Set.Ioc 0 ωbar := ⟨hu.1, hu.2.trans hw.2⟩
    have hmono := h.cube_mul_density_mono_Ioc hu_mem hw hu.2
    dsimp only at hmono
    rw [hfw0, mul_zero] at hmono
    have hu3 : 0 < u ^ 3 := pow_pos hu.1 3
    have hfu_le : f u ≤ 0 := nonpos_of_mul_nonpos_right hmono hu3
    exact le_antisymm hfu_le (h.density_nonneg u hu_mem)
  have hcdf0 : ProbabilityTheory.cdf μ w = 0 := by
    rw [h.cdf_eq_intervalIntegral_density w ⟨hw.1.le, hw.2⟩,
      intervalIntegral.integral_of_le hw.1.le]
    rw [setIntegral_congr_fun measurableSet_Ioc hzero_on, integral_zero]
  have hcdf_pos : 0 < ProbabilityTheory.cdf μ w := h.cdf_pos_of_cdf_ωbar_pos hω w hw.1
  exact hcdf_pos.ne' hcdf0

end IsTypicalClass

/-! ### Constants and CDF-to-first-moment ratio bounds -/

/-- Lower ratio constant `M₁ = (γ₁ γ₂ - λ γ₂) / (γ₁ (γ₂ - 1))` bounding
`w F(w) / ∫₀^w u dF(u)` from below. -/
@[expose] noncomputable def typicalM1 (lam gam1 gam2 : ℝ) : ℝ :=
  (gam1 * gam2 - lam * gam2) / (gam1 * (gam2 - 1))

/-- Unfolding formula for `typicalM1`. -/
theorem typicalM1_def (lam gam1 gam2 : ℝ) :
    typicalM1 lam gam1 gam2 = (gam1 * gam2 - lam * gam2) / (gam1 * (gam2 - 1)) :=
  rfl

/-- Upper ratio constant `M₂ = 1 / (λ (1 - 1 / γ₁))` bounding `w F(w) / ∫₀^w u dF(u)` from above.
-/
@[expose] noncomputable def typicalM2 (lam gam1 : ℝ) : ℝ :=
  1 / (lam * (1 - 1 / gam1))

/-- Unfolding formula for `typicalM2`. -/
theorem typicalM2_def (lam gam1 : ℝ) :
    typicalM2 lam gam1 = 1 / (lam * (1 - 1 / gam1)) :=
  rfl

/-- The lower ratio constant `typicalM1` is strictly positive whenever
`0 < lam < 1 < gam1 < gam2`. -/
theorem typicalM1_pos {lam gam1 gam2 : ℝ} (hlam1 : lam < 1) (hgam1 : 1 < gam1)
    (hgam2 : gam1 < gam2) : 0 < typicalM1 lam gam1 gam2 := by
  rw [typicalM1_def]
  have hnum : 0 < gam1 * gam2 - lam * gam2 := by
    have : lam < gam1 := hlam1.trans hgam1
    nlinarith [show 0 < gam2 by linarith]
  have hden : 0 < gam1 * (gam2 - 1) := by nlinarith
  exact div_pos hnum hden

/-- The upper ratio constant `typicalM2` is strictly greater than `1` whenever
`0 < lam < 1 < gam1`. -/
theorem one_lt_typicalM2 {lam gam1 : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hgam1 : 1 < gam1) : 1 < typicalM2 lam gam1 := by
  rw [typicalM2_def, one_div]
  have h1 : 0 < 1 - 1 / gam1 := sub_pos.mpr ((div_lt_one (by linarith)).mpr hgam1)
  have h2 : 1 - 1 / gam1 < 1 := by
    have : 0 < 1 / gam1 := div_pos zero_lt_one (by linarith)
    linarith
  have hden_pos : 0 < lam * (1 - 1 / gam1) := mul_pos hlam0 h1
  have hden_lt : lam * (1 - 1 / gam1) < 1 := by nlinarith
  exact (one_lt_inv₀ hden_pos).mpr hden_lt

/-- Strict ordering `typicalM1 < typicalM2` for all parameters `0 < lam < 1 < gam1 < gam2`. -/
theorem typicalM1_lt_typicalM2 {lam gam1 gam2 : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hgam1 : 1 < gam1) (hgam2 : gam1 < gam2) :
    typicalM1 lam gam1 gam2 < typicalM2 lam gam1 := by
  rw [typicalM1_def, typicalM2_def]
  have hg1 : 0 < gam1 := by linarith
  have hg2 : 1 < gam2 := hgam1.trans hgam2
  have hden1 : 0 < gam1 * (gam2 - 1) := mul_pos hg1 (sub_pos.mpr hg2)
  have hden2 : 0 < lam * (1 - 1 / gam1) :=
    mul_pos hlam0 (sub_pos.mpr ((div_lt_one hg1).mpr hgam1))
  rw [div_lt_div_iff₀ hden1 hden2, one_mul]
  have h1 : lam * (gam1 - lam) < gam1 := by
    have : 0 < gam1 - lam := by linarith
    nlinarith
  have h2 : (gam1 - 1) * gam2 < gam1 * (gam2 - 1) := by nlinarith
  have h3 : 0 < (gam1 - 1) * gam2 := by nlinarith
  have h4 : 0 < lam * (gam1 - lam) := by
    have : 0 < gam1 - lam := by linarith
    exact mul_pos hlam0 this
  have hprod : lam * (gam1 - lam) * ((gam1 - 1) * gam2) < gam1 * (gam1 * (gam2 - 1)) :=
    mul_lt_mul'' h1 h2 h4.le h3.le
  calc
    (gam1 * gam2 - lam * gam2) * (lam * (1 - 1 / gam1))
        = (lam * (gam1 - lam) * ((gam1 - 1) * gam2)) / gam1 := by field_simp
    _ < (gam1 * (gam1 * (gam2 - 1))) / gam1 := div_lt_div_of_pos_right hprod hg1
    _ = gam1 * (gam2 - 1) := by field_simp

/-- Weak ordering `typicalM1 ≤ typicalM2` for all parameters `0 < lam < 1 < gam1 < gam2`. -/
theorem typicalM1_le_typicalM2 {lam gam1 gam2 : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hgam1 : 1 < gam1) (hgam2 : gam1 < gam2) :
    typicalM1 lam gam1 gam2 ≤ typicalM2 lam gam1 :=
  (typicalM1_lt_typicalM2 hlam0 hlam1 hgam1 hgam2).le

private lemma exists_nat_typicalM2_le {lam gam1 gam2 : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hgam1 : 1 < gam1) (hgam2 : gam1 < gam2) :
    ∃ l : ℕ, 1 ≤ l ∧ typicalM2 lam gam1 ≤ typicalM1 lam gam1 gam2 / lam ^ l := by
  have hM1 : 0 < typicalM1 lam gam1 gam2 := typicalM1_pos hlam1 hgam1 hgam2
  have hinv : 1 < 1 / lam := (one_lt_div hlam0).mpr hlam1
  have htend : Tendsto (fun l : ℕ ↦ typicalM1 lam gam1 gam2 * (1 / lam) ^ l) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hinv).const_mul_atTop hM1
  obtain ⟨N, hN⟩ := (htend.eventually_ge_atTop (typicalM2 lam gam1)).exists_forall_of_atTop
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  have hle := hN (max N 1) (le_max_left N 1)
  simpa only [one_div, inv_pow, ← div_eq_mul_inv] using hle

private noncomputable def typicalStep (lam gam1 gam2 : ℝ) : ℕ := by
  classical
  exact Nat.find (p := fun l : ℕ ↦ 1 ≤ l ∧
    ((0 < lam ∧ lam < 1 ∧ 1 < gam1 ∧ gam1 < gam2) →
      typicalM2 lam gam1 ≤ typicalM1 lam gam1 gam2 / lam ^ l)) <| by
    by_cases h : 0 < lam ∧ lam < 1 ∧ 1 < gam1 ∧ gam1 < gam2
    · obtain ⟨l, hl1, hl2⟩ := exists_nat_typicalM2_le h.1 h.2.1 h.2.2.1 h.2.2.2
      exact ⟨l, hl1, fun _ ↦ hl2⟩
    · exact ⟨1, le_rfl, fun h' ↦ absurd h' h⟩

private lemma one_le_typicalStep (lam gam1 gam2 : ℝ) : 1 ≤ typicalStep lam gam1 gam2 := by
  classical
  have hspec := Nat.find_spec (p := fun l : ℕ ↦ 1 ≤ l ∧
    ((0 < lam ∧ lam < 1 ∧ 1 < gam1 ∧ gam1 < gam2) →
      typicalM2 lam gam1 ≤ typicalM1 lam gam1 gam2 / lam ^ l))
    (by
      by_cases h : 0 < lam ∧ lam < 1 ∧ 1 < gam1 ∧ gam1 < gam2
      · obtain ⟨l, hl1, hl2⟩ := exists_nat_typicalM2_le h.1 h.2.1 h.2.2.1 h.2.2.2
        exact ⟨l, hl1, fun _ ↦ hl2⟩
      · exact ⟨1, le_rfl, fun h' ↦ absurd h' h⟩)
  exact hspec.1

private lemma typicalM2_le_typicalM1_div_lam_pow {lam gam1 gam2 : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hgam1 : 1 < gam1) (hgam2 : gam1 < gam2) :
    typicalM2 lam gam1 ≤ typicalM1 lam gam1 gam2 / lam ^ typicalStep lam gam1 gam2 := by
  classical
  have hspec := Nat.find_spec (p := fun l : ℕ ↦ 1 ≤ l ∧
    ((0 < lam ∧ lam < 1 ∧ 1 < gam1 ∧ gam1 < gam2) →
      typicalM2 lam gam1 ≤ typicalM1 lam gam1 gam2 / lam ^ l))
    (by
      by_cases h : 0 < lam ∧ lam < 1 ∧ 1 < gam1 ∧ gam1 < gam2
      · obtain ⟨l, hl1, hl2⟩ := exists_nat_typicalM2_le h.1 h.2.1 h.2.2.1 h.2.2.2
        exact ⟨l, hl1, fun _ ↦ hl2⟩
      · exact ⟨1, le_rfl, fun h' ↦ absurd h' h⟩)
  exact hspec.2 ⟨hlam0, hlam1, hgam1, hgam2⟩

/-- Combined interval ratio constant `M = max (1 / λ^l) M₂`, where `l ≥ 1` is the least positive
integer satisfying `M₂ ≤ M₁ / λ^l`. -/
noncomputable def typicalM (lam gam1 gam2 : ℝ) : ℝ :=
  max (1 / lam ^ typicalStep lam gam1 gam2) (typicalM2 lam gam1)

/-- The combined ratio constant `typicalM` is strictly greater than `1` whenever
`0 < lam < 1 < gam1`. -/
theorem one_lt_typicalM {lam gam1 gam2 : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hgam1 : 1 < gam1) : 1 < typicalM lam gam1 gam2 :=
  lt_max_of_lt_right (one_lt_typicalM2 hlam0 hlam1 hgam1)

/-- Lower bound `typicalM2 ≤ typicalM` by definition of `typicalM`. -/
theorem typicalM2_le_typicalM (lam gam1 gam2 : ℝ) :
    typicalM2 lam gam1 ≤ typicalM lam gam1 gam2 :=
  le_max_right _ _

private lemma inv_lam_pow_le_typicalM (lam gam1 gam2 : ℝ) :
    1 / lam ^ typicalStep lam gam1 gam2 ≤ typicalM lam gam1 gam2 :=
  le_max_left _ _

private lemma integral_Ioc_id_nonneg (μ : Measure ℝ) {a b : ℝ} (ha : 0 ≤ a) :
    0 ≤ ∫ u in Set.Ioc a b, u ∂μ :=
  setIntegral_nonneg measurableSet_Ioc fun _ hu ↦ ha.trans hu.1.le

private lemma integral_Ioc_id_split {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ u in Set.Ioc a c, u ∂μ =
      ∫ u in Set.Ioc a b, u ∂μ + ∫ u in Set.Ioc b c, u ∂μ := by
  have hi₁ : IntervalIntegrable (fun u : ℝ ↦ u) μ a b := continuous_id.intervalIntegrable a b
  have hi₂ : IntervalIntegrable (fun u : ℝ ↦ u) μ b c := continuous_id.intervalIntegrable b c
  rw [← intervalIntegral.integral_of_le (hab.trans hbc),
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc]
  exact (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂).symm

/-- Lower ratio bound: for any continuous probability law on `(0, ∞)` satisfying the zero-scaling
lower and upper bounds on `(0, ωbar)`, `typicalM1 * ∫_{(0, w]} u dμ ≤ w * cdf μ w` for all
`w ∈ (0, ωbar]`. -/
theorem typicalM1_mul_integral_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ωbar lam gam1 gam2 : ℝ} (hωbar : 0 < ωbar) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hgam1 : 1 < gam1) (hgam2 : gam1 < gam2) (hcdf : Continuous (ProbabilityTheory.cdf μ))
    (hbz :
      ∀ w ∈ Set.Ioo 0 ωbar,
        gam1 * ProbabilityTheory.cdf μ (lam * w) ≤ ProbabilityTheory.cdf μ w ∧
          ProbabilityTheory.cdf μ w ≤ gam2 * ProbabilityTheory.cdf μ (lam * w))
    {w : ℝ} (hw : w ∈ Set.Ioc 0 ωbar) :
    typicalM1 lam gam1 gam2 * ∫ u in Set.Ioc 0 w, u ∂μ ≤ w * ProbabilityTheory.cdf μ w := by
  have hbzIoc := behavior_at_zero_Ioc_aux hωbar hcdf hbz
  let a : ℕ → ℝ := fun k ↦ lam ^ k * w
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ mul_pos (pow_pos hlam0 k) hw.1
  have ha_le : ∀ k : ℕ, a k ≤ w := fun k ↦
    mul_le_of_le_one_left hw.1.le (pow_le_one₀ hlam0.le hlam1.le)
  have ha_mem : ∀ k : ℕ, a k ∈ Set.Ioc 0 ωbar := fun k ↦ ⟨ha_pos k, (ha_le k).trans hw.2⟩
  have ha_succ : ∀ k : ℕ, a (k + 1) = lam * a k := fun k ↦ by
    dsimp [a]; rw [pow_succ]; ring
  have ha_step_le : ∀ k : ℕ, a (k + 1) ≤ a k := fun k ↦ by
    rw [ha_succ k]; exact mul_le_of_le_one_left (ha_pos k).le hlam1.le
  have hcdf_pow :
      ∀ k : ℕ, gam1 ^ k * ProbabilityTheory.cdf μ (a k) ≤ ProbabilityTheory.cdf μ w := by
    intro k
    induction k with
    | zero => simp [a]
    | succ k ih =>
        calc
          gam1 ^ (k + 1) * ProbabilityTheory.cdf μ (a (k + 1))
              = gam1 ^ k * (gam1 * ProbabilityTheory.cdf μ (lam * a k)) := by
                rw [ha_succ k, pow_succ]; ring
          _ ≤ gam1 ^ k * ProbabilityTheory.cdf μ (a k) :=
            mul_le_mul_of_nonneg_left (hbzIoc (a k) (ha_mem k)).1
              (pow_nonneg (by linarith) k)
          _ ≤ ProbabilityTheory.cdf μ w := ih
  have hg1_pos : 0 < gam1 := by linarith
  have hg2_pos : 0 < gam2 := by linarith
  have hstep_int : ∀ k : ℕ,
      ∫ u in Set.Ioc (a (k + 1)) (a k), u ∂μ ≤
        (1 - 1 / gam2) * (w * ProbabilityTheory.cdf μ w) * (lam / gam1) ^ k := by
    intro k
    have hint_id : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioc (a (k + 1)) (a k)) μ :=
      continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_c : IntegrableOn (fun _ : ℝ ↦ a k) (Set.Ioc (a (k + 1)) (a k)) μ :=
      integrableOn_const
    have hmono :
        ∫ u in Set.Ioc (a (k + 1)) (a k), u ∂μ ≤
          ∫ _ in Set.Ioc (a (k + 1)) (a k), a k ∂μ :=
      setIntegral_mono_on hint_id hint_c measurableSet_Ioc fun _ hu ↦ hu.2
    have hconst :
        ∫ _ in Set.Ioc (a (k + 1)) (a k), a k ∂μ =
          (ProbabilityTheory.cdf μ (a k) - ProbabilityTheory.cdf μ (a (k + 1))) * a k := by
      rw [setIntegral_const, smul_eq_mul, Measure.measureReal_Ioc_eq_cdf_sub μ (ha_step_le k)]
    have hdiff :
        ProbabilityTheory.cdf μ (a k) - ProbabilityTheory.cdf μ (a (k + 1)) ≤
          (1 - 1 / gam2) * ProbabilityTheory.cdf μ (a k) := by
      have hupp : ProbabilityTheory.cdf μ (a k) ≤ gam2 * ProbabilityTheory.cdf μ (a (k + 1)) := by
        rw [ha_succ k]; exact (hbzIoc (a k) (ha_mem k)).2
      have hdiv : ProbabilityTheory.cdf μ (a k) / gam2 ≤ ProbabilityTheory.cdf μ (a (k + 1)) :=
        (div_le_iff₀' hg2_pos).mpr hupp
      linarith [show (1 - 1 / gam2) * ProbabilityTheory.cdf μ (a k) =
        ProbabilityTheory.cdf μ (a k) - ProbabilityTheory.cdf μ (a k) / gam2 by ring]
    have hpow_le : ProbabilityTheory.cdf μ (a k) ≤ ProbabilityTheory.cdf μ w / gam1 ^ k :=
      (le_div_iff₀' (pow_pos hg1_pos k)).mpr (hcdf_pow k)
    have h1g2 : 0 ≤ 1 - 1 / gam2 := sub_nonneg.mpr ((div_le_one hg2_pos).mpr (by linarith))
    calc
      ∫ u in Set.Ioc (a (k + 1)) (a k), u ∂μ
          ≤ (ProbabilityTheory.cdf μ (a k) - ProbabilityTheory.cdf μ (a (k + 1))) * a k :=
        hmono.trans_eq hconst
      _ ≤ ((1 - 1 / gam2) * ProbabilityTheory.cdf μ (a k)) * a k :=
        mul_le_mul_of_nonneg_right hdiff (ha_pos k).le
      _ ≤ ((1 - 1 / gam2) * (ProbabilityTheory.cdf μ w / gam1 ^ k)) * a k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le h1g2) (ha_pos k).le
      _ = (1 - 1 / gam2) * (w * ProbabilityTheory.cdf μ w) * (lam / gam1) ^ k := by
        dsimp [a]; rw [div_pow]; ring
  have htele : ∀ N : ℕ,
      ∫ u in Set.Ioc (a N) w, u ∂μ =
        ∑ k ∈ Finset.range N, ∫ u in Set.Ioc (a (k + 1)) (a k), u ∂μ := by
    intro N
    induction N with
    | zero => simp [a]
    | succ N ih =>
        rw [Finset.sum_range_succ, ← ih,
          integral_Ioc_id_split (ha_step_le N) (ha_le N), add_comm]
  have hr_nonneg : 0 ≤ lam / gam1 := div_nonneg hlam0.le hg1_pos.le
  have hr_lt_one : lam / gam1 < 1 := (div_lt_one hg1_pos).mpr (hlam1.trans hgam1)
  have htail_bound : ∀ N : ℕ,
      ∫ u in Set.Ioc 0 w, u ∂μ ≤
        ((1 - 1 / gam2) / (1 - lam / gam1)) * (w * ProbabilityTheory.cdf μ w) + a N := by
    intro N
    have hsplit := integral_Ioc_id_split (μ := μ) (ha_pos N).le (ha_le N)
    have hint_tail : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioc 0 (a N)) μ :=
      continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_c : IntegrableOn (fun _ : ℝ ↦ a N) (Set.Ioc 0 (a N)) μ := integrableOn_const
    have hhead : ∫ u in Set.Ioc 0 (a N), u ∂μ ≤ a N := by
      calc
        ∫ u in Set.Ioc 0 (a N), u ∂μ ≤ ∫ _ in Set.Ioc 0 (a N), a N ∂μ :=
          setIntegral_mono_on hint_tail hint_c measurableSet_Ioc fun _ hu ↦ hu.2
        _ = μ.real (Set.Ioc 0 (a N)) * a N := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * a N :=
          mul_le_mul_of_nonneg_right
            ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) (ha_pos N).le
        _ = a N := one_mul _
    have hsum_le :
        ∑ k ∈ Finset.range N, (lam / gam1) ^ k ≤ 1 / (1 - lam / gam1) := by
      rw [geom_sum_eq hr_lt_one.ne]
      have hnum_le : 1 - (lam / gam1) ^ N ≤ 1 := sub_le_self 1 (pow_nonneg hr_nonneg N)
      have h1r : 0 < 1 - lam / gam1 := sub_pos.mpr hr_lt_one
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right hnum_le h1r.le
    have hC0 : 0 ≤ (1 - 1 / gam2) * (w * ProbabilityTheory.cdf μ w) :=
      mul_nonneg (sub_nonneg.mpr ((div_le_one hg2_pos).mpr (by linarith)))
        (mul_nonneg hw.1.le (ProbabilityTheory.cdf_nonneg μ w))
    have hbody :
        ∫ u in Set.Ioc (a N) w, u ∂μ ≤
          ((1 - 1 / gam2) / (1 - lam / gam1)) * (w * ProbabilityTheory.cdf μ w) := by
      rw [htele N]
      calc
        ∑ k ∈ Finset.range N, ∫ u in Set.Ioc (a (k + 1)) (a k), u ∂μ
            ≤ ∑ k ∈ Finset.range N,
                ((1 - 1 / gam2) * (w * ProbabilityTheory.cdf μ w)) * (lam / gam1) ^ k :=
          Finset.sum_le_sum fun k _ ↦ hstep_int k
        _ = ((1 - 1 / gam2) * (w * ProbabilityTheory.cdf μ w)) *
              ∑ k ∈ Finset.range N, (lam / gam1) ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ ((1 - 1 / gam2) * (w * ProbabilityTheory.cdf μ w)) * (1 / (1 - lam / gam1)) :=
          mul_le_mul_of_nonneg_left hsum_le hC0
        _ = ((1 - 1 / gam2) / (1 - lam / gam1)) * (w * ProbabilityTheory.cdf μ w) := by ring
    linarith
  have htend : Tendsto (fun N : ℕ ↦
      ((1 - 1 / gam2) / (1 - lam / gam1)) * (w * ProbabilityTheory.cdf μ w) + a N)
      atTop (𝓝 (((1 - 1 / gam2) / (1 - lam / gam1)) * (w * ProbabilityTheory.cdf μ w))) := by
    have ha_tend : Tendsto a atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).mul_const w
    simpa only [add_zero] using tendsto_const_nhds.add ha_tend
  have hlim :
      ∫ u in Set.Ioc 0 w, u ∂μ ≤
        ((1 - 1 / gam2) / (1 - lam / gam1)) * (w * ProbabilityTheory.cdf μ w) :=
    ge_of_tendsto htend (Eventually.of_forall htail_bound)
  have hM1_pos : 0 < typicalM1 lam gam1 gam2 := typicalM1_pos hlam1 hgam1 hgam2
  have hmul_id :
      typicalM1 lam gam1 gam2 * ((1 - 1 / gam2) / (1 - lam / gam1)) = 1 := by
    rw [typicalM1_def]
    have hg2_sub : gam2 - 1 ≠ 0 := by linarith
    have hg1_lam : gam1 - lam ≠ 0 := by linarith
    field_simp
  calc
    typicalM1 lam gam1 gam2 * ∫ u in Set.Ioc 0 w, u ∂μ
        ≤ typicalM1 lam gam1 gam2 *
            (((1 - 1 / gam2) / (1 - lam / gam1)) * (w * ProbabilityTheory.cdf μ w)) :=
      mul_le_mul_of_nonneg_left hlim hM1_pos.le
    _ = (typicalM1 lam gam1 gam2 * ((1 - 1 / gam2) / (1 - lam / gam1))) *
          (w * ProbabilityTheory.cdf μ w) := by ring
    _ = w * ProbabilityTheory.cdf μ w := by rw [hmul_id, one_mul]

/-- Upper ratio bound: for any continuous probability law satisfying `gam1 * cdf μ (lam * w) ≤
cdf μ w` on `(0, ωbar)`, `w * cdf μ w ≤ typicalM2 lam gam1 * ∫_{(0, w]} u dμ` for all
`w ∈ (0, ωbar]`. -/
theorem mul_cdf_le_typicalM2_mul_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ωbar lam gam1 : ℝ} (hωbar : 0 < ωbar) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hgam1 : 1 < gam1) (hcdf : Continuous (ProbabilityTheory.cdf μ))
    (hbz :
      ∀ w ∈ Set.Ioo 0 ωbar,
        gam1 * ProbabilityTheory.cdf μ (lam * w) ≤ ProbabilityTheory.cdf μ w)
    {w : ℝ} (hw : w ∈ Set.Ioc 0 ωbar) :
    w * ProbabilityTheory.cdf μ w ≤ typicalM2 lam gam1 * ∫ u in Set.Ioc 0 w, u ∂μ := by
  have hbzIoc := behavior_at_zero_left_Ioc_aux hωbar hcdf hbz
  have hlw_pos : 0 < lam * w := mul_pos hlam0 hw.1
  have hlw_le : lam * w ≤ w := mul_le_of_le_one_left hw.1.le hlam1.le
  have hg1_pos : 0 < gam1 := by linarith
  have hdiff :
      (1 - 1 / gam1) * ProbabilityTheory.cdf μ w ≤
        ProbabilityTheory.cdf μ w - ProbabilityTheory.cdf μ (lam * w) := by
    have hdiv : ProbabilityTheory.cdf μ (lam * w) ≤ ProbabilityTheory.cdf μ w / gam1 :=
      (le_div_iff₀' hg1_pos).mpr (hbzIoc w hw)
    linarith [show (1 - 1 / gam1) * ProbabilityTheory.cdf μ w =
      ProbabilityTheory.cdf μ w - ProbabilityTheory.cdf μ w / gam1 by ring]
  have hint_c : IntegrableOn (fun _ : ℝ ↦ lam * w) (Set.Ioc (lam * w) w) μ := integrableOn_const
  have hint_id : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioc (lam * w) w) μ :=
    continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_full : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioc 0 w) μ :=
    continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono_int :
      (lam * w) * (ProbabilityTheory.cdf μ w - ProbabilityTheory.cdf μ (lam * w)) ≤
        ∫ u in Set.Ioc 0 w, u ∂μ := by
    calc
      (lam * w) * (ProbabilityTheory.cdf μ w - ProbabilityTheory.cdf μ (lam * w))
          = μ.real (Set.Ioc (lam * w) w) * (lam * w) := by
            rw [Measure.measureReal_Ioc_eq_cdf_sub μ hlw_le, mul_comm]
      _ = ∫ _ in Set.Ioc (lam * w) w, lam * w ∂μ := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ u in Set.Ioc (lam * w) w, u ∂μ :=
        setIntegral_mono_on hint_c hint_id measurableSet_Ioc fun _ hu ↦ hu.1.le
      _ ≤ ∫ u in Set.Ioc 0 w, u ∂μ :=
        setIntegral_mono_set hint_full
          (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hu ↦ hu.1.le)
          (Eventually.of_forall (Set.Ioc_subset_Ioc_left hlw_pos.le))
  have hden_pos : 0 < lam * (1 - 1 / gam1) :=
    mul_pos hlam0 (sub_pos.mpr ((div_lt_one hg1_pos).mpr hgam1))
  have hprod : lam * (1 - 1 / gam1) * (w * ProbabilityTheory.cdf μ w) ≤
      ∫ u in Set.Ioc 0 w, u ∂μ := by
    calc
      lam * (1 - 1 / gam1) * (w * ProbabilityTheory.cdf μ w)
          = (lam * w) * ((1 - 1 / gam1) * ProbabilityTheory.cdf μ w) := by ring
      _ ≤ (lam * w) * (ProbabilityTheory.cdf μ w - ProbabilityTheory.cdf μ (lam * w)) :=
        mul_le_mul_of_nonneg_left hdiff hlw_pos.le
      _ ≤ ∫ u in Set.Ioc 0 w, u ∂μ := hmono_int
  rw [typicalM2_def, one_div]
  calc
    w * ProbabilityTheory.cdf μ w
        = (lam * (1 - 1 / gam1))⁻¹ *
            (lam * (1 - 1 / gam1) * (w * ProbabilityTheory.cdf μ w)) := by
          field_simp
    _ ≤ (lam * (1 - 1 / gam1))⁻¹ * ∫ u in Set.Ioc 0 w, u ∂μ :=
      mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hden_pos.le)

/-- **Interval CDF-to-first-moment ratio bound**: for any continuous probability law on `(0, ∞)`
satisfying the two-sided zero-scaling condition on `(0, ωbar)` and any `0 ≤ w₁ ≤ w₂ ≤ ωbar`,
`w₂ * (cdf μ w₂ - cdf μ w₁) ≤ typicalM lam gam1 gam2 * ∫ u in Set.Ioc w₁ w₂, u ∂μ`. -/
theorem typical_ratio_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ωbar lam gam1 gam2 : ℝ} (hωbar : 0 < ωbar) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hgam1 : 1 < gam1) (hgam2 : gam1 < gam2) (h0 : μ (Set.Iic 0) = 0)
    (hcdf : Continuous (ProbabilityTheory.cdf μ))
    (hbz :
      ∀ w ∈ Set.Ioo 0 ωbar,
        gam1 * ProbabilityTheory.cdf μ (lam * w) ≤ ProbabilityTheory.cdf μ w ∧
          ProbabilityTheory.cdf μ w ≤ gam2 * ProbabilityTheory.cdf μ (lam * w))
    {w₁ w₂ : ℝ} (hw1 : 0 ≤ w₁) (hw12 : w₁ ≤ w₂) (hw2 : w₂ ≤ ωbar) :
    w₂ * (ProbabilityTheory.cdf μ w₂ - ProbabilityTheory.cdf μ w₁) ≤
      typicalM lam gam1 gam2 * ∫ u in Set.Ioc w₁ w₂, u ∂μ := by
  rcases hw1.eq_or_lt with rfl | hw1_pos
  · rw [cdf_eq_zero_of_nonpos_aux h0 le_rfl, sub_zero]
    rcases hw12.eq_or_lt with rfl | hw2_pos
    · simp [cdf_eq_zero_of_nonpos_aux h0 le_rfl]
    · have hM2 := mul_cdf_le_typicalM2_mul_integral hωbar hlam0 hlam1 hgam1 hcdf
        (fun u hu ↦ (hbz u hu).1) ⟨hw2_pos, hw2⟩
      exact hM2.trans (mul_le_mul_of_nonneg_right (typicalM2_le_typicalM lam gam1 gam2)
        (integral_Ioc_id_nonneg μ le_rfl))
  · let l := typicalStep lam gam1 gam2
    have hlam_pow_pos : 0 < lam ^ l := pow_pos hlam0 l
    have hM_ge_inv : 1 / lam ^ l ≤ typicalM lam gam1 gam2 := inv_lam_pow_le_typicalM lam gam1 gam2
    have hM_ge_M2 : typicalM2 lam gam1 ≤ typicalM lam gam1 gam2 :=
      typicalM2_le_typicalM lam gam1 gam2
    have hint_nn : 0 ≤ ∫ u in Set.Ioc w₁ w₂, u ∂μ := integral_Ioc_id_nonneg μ hw1
    by_cases hcase : lam ^ l * w₂ ≤ w₁
    · have hw2_le : w₂ ≤ (1 / lam ^ l) * w₁ := by
        calc
          w₂ = (1 / lam ^ l) * (lam ^ l * w₂) := by field_simp
          _ ≤ (1 / lam ^ l) * w₁ := mul_le_mul_of_nonneg_left hcase (by positivity)
      have hdiff_nn : 0 ≤ ProbabilityTheory.cdf μ w₂ - ProbabilityTheory.cdf μ w₁ :=
        sub_nonneg.mpr (ProbabilityTheory.monotone_cdf μ hw12)
      have hint_c : IntegrableOn (fun _ : ℝ ↦ w₁) (Set.Ioc w₁ w₂) μ := integrableOn_const
      have hint_id : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioc w₁ w₂) μ :=
        continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hw1_le_int :
          w₁ * (ProbabilityTheory.cdf μ w₂ - ProbabilityTheory.cdf μ w₁) ≤
            ∫ u in Set.Ioc w₁ w₂, u ∂μ := by
        calc
          w₁ * (ProbabilityTheory.cdf μ w₂ - ProbabilityTheory.cdf μ w₁)
              = μ.real (Set.Ioc w₁ w₂) * w₁ := by
                rw [Measure.measureReal_Ioc_eq_cdf_sub μ hw12, mul_comm]
          _ = ∫ _ in Set.Ioc w₁ w₂, w₁ ∂μ := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ u in Set.Ioc w₁ w₂, u ∂μ :=
            setIntegral_mono_on hint_c hint_id measurableSet_Ioc fun _ hu ↦ hu.1.le
      calc
        w₂ * (ProbabilityTheory.cdf μ w₂ - ProbabilityTheory.cdf μ w₁)
            ≤ ((1 / lam ^ l) * w₁) *
                (ProbabilityTheory.cdf μ w₂ - ProbabilityTheory.cdf μ w₁) :=
          mul_le_mul_of_nonneg_right hw2_le hdiff_nn
        _ = (1 / lam ^ l) *
              (w₁ * (ProbabilityTheory.cdf μ w₂ - ProbabilityTheory.cdf μ w₁)) := by ring
        _ ≤ (1 / lam ^ l) * ∫ u in Set.Ioc w₁ w₂, u ∂μ :=
          mul_le_mul_of_nonneg_left hw1_le_int (by positivity)
        _ ≤ typicalM lam gam1 gam2 * ∫ u in Set.Ioc w₁ w₂, u ∂μ :=
          mul_le_mul_of_nonneg_right hM_ge_inv hint_nn
    · have hlt : w₁ < lam ^ l * w₂ := not_le.mp hcase
      have hw1_mem : w₁ ∈ Set.Ioc 0 ωbar := ⟨hw1_pos, hw12.trans hw2⟩
      have hw2_mem : w₂ ∈ Set.Ioc 0 ωbar := ⟨hw1_pos.trans_le hw12, hw2⟩
      have h1 :
          typicalM1 lam gam1 gam2 * ∫ u in Set.Ioc 0 w₁, u ∂μ ≤
            w₁ * ProbabilityTheory.cdf μ w₁ :=
        typicalM1_mul_integral_le hωbar hlam0 hlam1 hgam1 hgam2 hcdf hbz hw1_mem
      have h1_scaled :
          typicalM2 lam gam1 * ∫ u in Set.Ioc 0 w₁, u ∂μ ≤
            w₂ * ProbabilityTheory.cdf μ w₁ := by
        have hstep_le :
            typicalM2 lam gam1 ≤ typicalM1 lam gam1 gam2 / lam ^ l :=
          typicalM2_le_typicalM1_div_lam_pow hlam0 hlam1 hgam1 hgam2
        have hint01_nn : 0 ≤ ∫ u in Set.Ioc 0 w₁, u ∂μ := integral_Ioc_id_nonneg μ le_rfl
        calc
          typicalM2 lam gam1 * ∫ u in Set.Ioc 0 w₁, u ∂μ
              ≤ (typicalM1 lam gam1 gam2 / lam ^ l) * ∫ u in Set.Ioc 0 w₁, u ∂μ :=
            mul_le_mul_of_nonneg_right hstep_le hint01_nn
          _ = (typicalM1 lam gam1 gam2 * ∫ u in Set.Ioc 0 w₁, u ∂μ) / lam ^ l := by ring
          _ ≤ (w₁ * ProbabilityTheory.cdf μ w₁) / lam ^ l :=
            div_le_div_of_nonneg_right h1 hlam_pow_pos.le
          _ ≤ ((lam ^ l * w₂) * ProbabilityTheory.cdf μ w₁) / lam ^ l :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlt.le (ProbabilityTheory.cdf_nonneg μ w₁))
              hlam_pow_pos.le
          _ = w₂ * ProbabilityTheory.cdf μ w₁ := by field_simp
      have h2 :
          w₂ * ProbabilityTheory.cdf μ w₂ ≤
            typicalM2 lam gam1 * ∫ u in Set.Ioc 0 w₂, u ∂μ :=
        mul_cdf_le_typicalM2_mul_integral hωbar hlam0 hlam1 hgam1 hcdf
          (fun u hu ↦ (hbz u hu).1) hw2_mem
      have hsplit := integral_Ioc_id_split (μ := μ) hw1 hw12
      have hbound_M2 :
          w₂ * (ProbabilityTheory.cdf μ w₂ - ProbabilityTheory.cdf μ w₁) ≤
            typicalM2 lam gam1 * ∫ u in Set.Ioc w₁ w₂, u ∂μ := by
        calc
          w₂ * (ProbabilityTheory.cdf μ w₂ - ProbabilityTheory.cdf μ w₁)
              = w₂ * ProbabilityTheory.cdf μ w₂ - w₂ * ProbabilityTheory.cdf μ w₁ := by ring
          _ ≤ typicalM2 lam gam1 * ∫ u in Set.Ioc 0 w₂, u ∂μ -
                typicalM2 lam gam1 * ∫ u in Set.Ioc 0 w₁, u ∂μ := sub_le_sub h2 h1_scaled
          _ = typicalM2 lam gam1 * ∫ u in Set.Ioc w₁ w₂, u ∂μ := by rw [hsplit]; ring
      exact hbound_M2.trans (mul_le_mul_of_nonneg_right hM_ge_M2 hint_nn)

/-- Quotient form of the interval CDF-to-first-moment ratio bound. -/
theorem typical_div_integral_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ωbar lam gam1 gam2 : ℝ} (hωbar : 0 < ωbar) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hgam1 : 1 < gam1) (hgam2 : gam1 < gam2) (h0 : μ (Set.Iic 0) = 0)
    (hcdf : Continuous (ProbabilityTheory.cdf μ))
    (hbz :
      ∀ w ∈ Set.Ioo 0 ωbar,
        gam1 * ProbabilityTheory.cdf μ (lam * w) ≤ ProbabilityTheory.cdf μ w ∧
          ProbabilityTheory.cdf μ w ≤ gam2 * ProbabilityTheory.cdf μ (lam * w))
    {w₁ w₂ : ℝ} (hw1 : 0 ≤ w₁) (hw12 : w₁ ≤ w₂) (hw2 : w₂ ≤ ωbar) :
    w₂ * (ProbabilityTheory.cdf μ w₂ - ProbabilityTheory.cdf μ w₁) /
        ∫ u in Set.Ioc w₁ w₂, u ∂μ ≤
      typicalM lam gam1 gam2 := by
  refine div_le_of_le_mul₀ (integral_Ioc_id_nonneg μ hw1)
    (zero_le_one.trans (one_lt_typicalM hlam0 hlam1 hgam1).le) ?_
  exact typical_ratio_bound hωbar hlam0 hlam1 hgam1 hgam2 h0 hcdf hbz hw1 hw12 hw2

namespace IsTypicalClass

variable {μ : Measure ℝ} {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}

/-- Lower CDF-to-first-moment ratio bound under `IsTypicalClass`. -/
theorem typicalM1_mul_integral_le (h : IsTypicalClass μ f ωbar lam gam1 gam2)
    {w : ℝ} (hw : w ∈ Set.Ioc 0 ωbar) :
    typicalM1 lam gam1 gam2 * ∫ u in Set.Ioc 0 w, u ∂μ ≤ w * ProbabilityTheory.cdf μ w := by
  have := h.prob
  exact Papers.arxiv_2012_07933.typicalM1_mul_integral_le h.ωbar_pos h.lam_pos h.lam_lt_one
    h.one_lt_gam1 h.gam1_lt_gam2 h.cdf_continuous h.behavior_at_zero hw

/-- Upper CDF-to-first-moment ratio bound under `IsTypicalClass`. -/
theorem mul_cdf_le_typicalM2_mul_integral (h : IsTypicalClass μ f ωbar lam gam1 gam2)
    {w : ℝ} (hw : w ∈ Set.Ioc 0 ωbar) :
    w * ProbabilityTheory.cdf μ w ≤ typicalM2 lam gam1 * ∫ u in Set.Ioc 0 w, u ∂μ := by
  have := h.prob
  exact Papers.arxiv_2012_07933.mul_cdf_le_typicalM2_mul_integral h.ωbar_pos h.lam_pos
    h.lam_lt_one h.one_lt_gam1 h.cdf_continuous (fun u hu ↦ (h.behavior_at_zero u hu).1) hw

/-- Interval CDF-to-first-moment ratio bound under `IsTypicalClass`. -/
theorem typical_ratio_bound (h : IsTypicalClass μ f ωbar lam gam1 gam2)
    {w₁ w₂ : ℝ} (hw1 : 0 ≤ w₁) (hw12 : w₁ ≤ w₂) (hw2 : w₂ ≤ ωbar) :
    w₂ * (ProbabilityTheory.cdf μ w₂ - ProbabilityTheory.cdf μ w₁) ≤
      typicalM lam gam1 gam2 * ∫ u in Set.Ioc w₁ w₂, u ∂μ := by
  have := h.prob
  exact Papers.arxiv_2012_07933.typical_ratio_bound h.ωbar_pos h.lam_pos h.lam_lt_one
    h.one_lt_gam1 h.gam1_lt_gam2 h.nonpos_zero h.cdf_continuous h.behavior_at_zero hw1 hw12 hw2

/-- Strict positivity of the truncated first moment `∫_{(0, w]} u dμ` on `(0, ωbar]` when
`0 < ProbabilityTheory.cdf μ ωbar`. -/
theorem integral_Ioc_id_pos_of_cdf_ωbar_pos (h : IsTypicalClass μ f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf μ ωbar) {w : ℝ} (hw : w ∈ Set.Ioc 0 ωbar) :
    0 < ∫ u in Set.Ioc 0 w, u ∂μ := by
  have hcdf_pos : 0 < ProbabilityTheory.cdf μ w := h.cdf_pos_of_cdf_ωbar_pos hω w hw.1
  have hM2_pos : 0 < typicalM2 lam gam1 :=
    zero_lt_one.trans (one_lt_typicalM2 h.lam_pos h.lam_lt_one h.one_lt_gam1)
  have hbound := h.mul_cdf_le_typicalM2_mul_integral hw
  have hlhs : 0 < w * ProbabilityTheory.cdf μ w := mul_pos hw.1 hcdf_pos
  exact pos_of_mul_pos_right (hlhs.trans_le hbound) hM2_pos.le

end IsTypicalClass

/-! ### Benchmark witness -/

/-- The standard uniform law on `(0, 1]` satisfies `IsTypicalClass` with `ωbar = 1`, `lam = 1 / 2`,
`gam1 = 3 / 2`, and `gam2 = 3`. -/
theorem isTypicalClass_uniformUnit :
    IsTypicalClass (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformPDFReal 0 1) 1 (1 / 2) (3 / 2) 3 where
  ωbar_pos := zero_lt_one
  lam_pos := by norm_num
  lam_lt_one := by norm_num
  one_lt_gam1 := by norm_num
  gam1_lt_gam2 := by norm_num
  prob := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  nonpos_zero := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hinter : Set.Iic (0 : ℝ) ∩ Set.Ioc 0 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx h0
      linarith
    rw [hinter, measure_empty, mul_zero]
  cdf_continuous := by
    have hfun :
        ⇑(ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 1)) =
          fun x : ℝ ↦ max 0 (min 1 x) := by
      ext x
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one x]
      split_ifs with h0 h1
      · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
      · rw [min_eq_left h1, max_eq_right zero_le_one]
      · have hx0 : 0 < x := lt_of_not_ge h0
        have hx1 : x < 1 := lt_of_not_ge h1
        rw [min_eq_right hx1.le, max_eq_right hx0.le, sub_zero, sub_zero, div_one]
    rw [continuous_iff_continuousAt]
    intro x
    have hcont : Continuous (fun y : ℝ ↦ max 0 (min 1 y)) :=
      continuous_const.max (continuous_const.min continuous_id)
    rw [← hfun] at hcont
    exact hcont.continuousAt
  density_nonneg w hw := by
    rw [TauCeti.Probability.uniformPDFReal_of_mem hw, sub_zero, inv_one]
    norm_num
  density_continuousOn := by
    refine (continuousOn_const (c := (1 : ℝ))).congr fun w hw ↦ ?_
    rw [TauCeti.Probability.uniformPDFReal_of_mem hw, sub_zero, inv_one]
  withDensity_eq := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    congr 2
    ext x
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x
  behavior_at_zero w hw := by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one w,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one (1 / 2 * w)]
    have h0w : ¬w ≤ 0 := not_le.mpr hw.1
    have h1w : ¬1 ≤ w := not_le.mpr hw.2
    have h0hw : ¬(1 / 2 * w ≤ 0) := not_le.mpr (by linarith [hw.1])
    have h1hw : ¬(1 ≤ 1 / 2 * w) := not_le.mpr (by linarith [hw.2])
    simp only [h0w, h1w, h0hw, h1hw, ↓reduceIte, sub_zero, div_one]
    constructor <;> linarith [hw.1]
  cube_mul_density_mono := by
    intro w₁ hw₁ w₂ hw₂ hw₁₂
    have h1 : TauCeti.Probability.uniformPDFReal 0 1 w₁ = 1 := by
      rw [TauCeti.Probability.uniformPDFReal_of_mem ⟨hw₁.1, hw₁.2.le⟩, sub_zero, inv_one]
    have h2 : TauCeti.Probability.uniformPDFReal 0 1 w₂ = 1 := by
      rw [TauCeti.Probability.uniformPDFReal_of_mem ⟨hw₂.1, hw₂.2.le⟩, sub_zero, inv_one]
    simp only [h1, h2, mul_one]
    exact pow_le_pow_left₀ hw₁.1.le hw₁₂ 3

/-- The standard uniform benchmark witness satisfies `0 < ProbabilityTheory.cdf μ ωbar`. -/
theorem cdf_uniformUnit_one_pos :
    0 < ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 1) 1 := by
  rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1]
  norm_num

end Papers.arxiv_2012_07933
