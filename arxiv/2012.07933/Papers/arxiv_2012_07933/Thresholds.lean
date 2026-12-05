module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Jiawei Zhang, "Online
   Resource Allocation with Stochastic Resource Consumption", arXiv:2012.07933,
   https://arxiv.org/abs/2012.07933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF

/-!
# Threshold Inversion for Stochastic Resource Consumption

This module develops the general integral-inversion machinery used to define the adaptive
thresholds in the prophet linear-programming upper bounds of Jiang and Zhang (`arXiv:2012.07933`).

## Main declarations

* `intSize μ x`: the truncated first moment `∫ u in Set.Ioc 0 x, u ∂μ`.
* `cdfExt μ z`: extension of `ProbabilityTheory.cdf μ` to `ℝ≥0∞` with `cdfExt μ ⊤ = 1`.
* `thresholdFun μ y`: generalized inverse `⨅ (x : ℝ≥0) (_ : y ≤ intSize μ x), (x : ℝ≥0∞)`.
* `intSize_thresholdFun_eq`: exact inversion `intSize μ (thresholdFun μ y).toReal = y` when
  `cdf μ` is continuous and `thresholdFun μ y < ⊤`.
* `continuousOn_cdfExt_thresholdFun`: continuity of `y ↦ cdfExt μ (thresholdFun μ y)` on
  `[0, ∞)` even across flat intervals of `cdf μ`.
* `measureReal_threshold_Ioc` and `setIntegral_thresholdFun_diff`: measure and truncated moment
  formulas over threshold intervals `{u | a < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ b}`.

## Source correspondence

* Equation `\eqref{up2}` (`\mu^{ii_j}_t(\tilde{c}_i)`) and Equation `\eqref{TR2}`
  (`\mu(\mathbf{c})`) in `arXiv:2012.07933` define thresholds by inverting `∫_0^μ u dF_i(u)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_07933

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

section IntSize

/-- Truncated first moment `∫ u in Set.Ioc 0 x, u ∂μ` of a real measure `μ` up to `x`. -/
@[expose] noncomputable def intSize (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ u in Set.Ioc 0 x, u ∂μ

lemma intSize_def (μ : Measure ℝ) (x : ℝ) :
    intSize μ x = ∫ u in Set.Ioc 0 x, u ∂μ := rfl

/-- For `x ≤ 0`, the truncated first moment `intSize μ x` vanishes. -/
@[simp]
theorem intSize_of_nonpos (μ : Measure ℝ) {x : ℝ} (hx : x ≤ 0) :
    intSize μ x = 0 := by
  simp [intSize, Set.Ioc_eq_empty (not_lt.mpr hx)]

/-- The truncated first moment `intSize μ x` is always nonnegative. -/
theorem intSize_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ intSize μ x :=
  setIntegral_nonneg measurableSet_Ioc fun _ hu ↦ hu.1.le

private lemma integrableOn_id_Ioc_interval (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    IntegrableOn id (Set.Ioc a b) μ :=
  (continuousOn_id.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

/-- Under a finite measure `μ`, the identity is integrable on `Set.Ioc 0 x`. -/
theorem integrableOn_id_Ioc (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    IntegrableOn id (Set.Ioc 0 x) μ :=
  integrableOn_id_Ioc_interval μ 0 x

/-- Under a finite measure `μ`, `intSize μ` is monotone on `ℝ`. -/
theorem intSize_mono (μ : Measure ℝ) [IsFiniteMeasure μ] : Monotone (intSize μ) := by
  intro a b hab
  refine setIntegral_mono_set (integrableOn_id_Ioc μ b) ?_ ?_
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ hu ↦ hu.1.le
  · exact Eventually.of_forall (Set.Ioc_subset_Ioc_right hab)

private lemma intSize_sub_intSize (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    intSize μ b - intSize μ a = ∫ u in Set.Ioc a b, u ∂μ := by
  have hunion : Set.Ioc 0 a ∪ Set.Ioc a b = Set.Ioc 0 b := Set.Ioc_union_Ioc_eq_Ioc ha hab
  have hdisj : Disjoint (Set.Ioc 0 a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
  have hint := setIntegral_union hdisj measurableSet_Ioc
    (integrableOn_id_Ioc μ a) (integrableOn_id_Ioc_interval μ a b)
  rw [hunion] at hint
  change intSize μ b = intSize μ a + ∫ u in Set.Ioc a b, u ∂μ at hint
  linarith

private lemma measureReal_Ioc_eq_cdf_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ}
    (hab : a ≤ b) :
    μ.real (Set.Ioc a b) = cdf μ b - cdf μ a := by
  have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.Iic_disjoint_Ioc le_rfl
  have hm := measureReal_union hdisj measurableSet_Ioc (measure_ne_top μ _) (measure_ne_top μ _)
  rw [hunion, ← cdf_eq_real μ b, ← cdf_eq_real μ a] at hm
  linarith

private lemma intSize_sub_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    intSize μ b - intSize μ a ≤ b * (cdf μ b - cdf μ a) := by
  rw [intSize_sub_intSize μ ha hab, ← measureReal_Ioc_eq_cdf_sub μ hab]
  have hle : ∫ u in Set.Ioc a b, u ∂μ ≤ ∫ _ in Set.Ioc a b, b ∂μ := by
    refine setIntegral_mono_on (integrableOn_id_Ioc_interval μ a b)
      (integrableOn_const (measure_ne_top μ _)) measurableSet_Ioc ?_
    intro u hu
    exact hu.2
  simpa [smul_eq_mul, mul_comm] using hle

/-- For `0 ≤ x` and a probability measure `μ`, `intSize μ x ≤ x * cdf μ x`. -/
theorem intSize_le_mul_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] {x : ℝ} (hx : 0 ≤ x) :
    intSize μ x ≤ x * cdf μ x := by
  have hle : intSize μ x ≤ ∫ _ in Set.Ioc 0 x, x ∂μ := by
    refine setIntegral_mono_on (integrableOn_id_Ioc μ x)
      (integrableOn_const (measure_ne_top μ _)) measurableSet_Ioc ?_
    intro u hu
    exact hu.2
  have hconst : ∫ _ in Set.Ioc 0 x, x ∂μ = x * μ.real (Set.Ioc 0 x) := by
    simp [smul_eq_mul, mul_comm]
  have hmeas : μ.real (Set.Ioc 0 x) ≤ cdf μ x := by
    rw [cdf_eq_real μ x]
    exact measureReal_mono Set.Ioc_subset_Iic_self
  exact hle.trans (hconst.le.trans (mul_le_mul_of_nonneg_left hmeas hx))

/-- If `cdf μ` is continuous for a probability measure `μ`, then `intSize μ` is continuous on
`Set.Ici 0`. -/
theorem continuousOn_intSize (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ)) :
    ContinuousOn (intSize μ) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  have hy0 : 0 ≤ y := hy
  have hy1 : 0 < y + 1 := by linarith
  obtain ⟨δ₁, hδ₁, hcdf⟩ :=
    Metric.continuousAt_iff.mp (hc.continuousAt (x := y)) (ε / (y + 1)) (div_pos hε hy1)
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun x hx hxy ↦ ?_⟩
  have hx0 : 0 ≤ x := hx
  have hxy₁ : dist x y < δ₁ := hxy.trans_le (min_le_left _ _)
  have hxy1 : dist x y < 1 := hxy.trans_le (min_le_right _ _)
  have hcdf_dist : dist (cdf μ x) (cdf μ y) < ε / (y + 1) := hcdf hxy₁
  rcases le_total x y with hle | hle
  · have hsub := intSize_sub_le μ hx0 hle
    have hcdf_nonneg : 0 ≤ cdf μ y - cdf μ x := sub_nonneg.mpr (monotone_cdf μ hle)
    have hsub_nonneg : 0 ≤ intSize μ y - intSize μ x := sub_nonneg.mpr (intSize_mono μ hle)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hsub_nonneg]
    have hy_le : y * (cdf μ y - cdf μ x) ≤ (y + 1) * dist (cdf μ x) (cdf μ y) := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hcdf_nonneg]
      exact mul_le_mul_of_nonneg_right (by linarith) hcdf_nonneg
    calc
      intSize μ y - intSize μ x ≤ y * (cdf μ y - cdf μ x) := hsub
      _ ≤ (y + 1) * dist (cdf μ x) (cdf μ y) := hy_le
      _ < (y + 1) * (ε / (y + 1)) := mul_lt_mul_of_pos_left hcdf_dist hy1
      _ = ε := mul_div_cancel₀ ε hy1.ne'
  · have hsub := intSize_sub_le μ hy0 hle
    have hcdf_nonneg : 0 ≤ cdf μ x - cdf μ y := sub_nonneg.mpr (monotone_cdf μ hle)
    have hsub_nonneg : 0 ≤ intSize μ x - intSize μ y := sub_nonneg.mpr (intSize_mono μ hle)
    rw [Real.dist_eq, abs_of_nonneg hsub_nonneg]
    have hx_le_y1 : x ≤ y + 1 := by
      have := (abs_lt.mp hxy1).2
      linarith
    have hx_le : x * (cdf μ x - cdf μ y) ≤ (y + 1) * dist (cdf μ x) (cdf μ y) := by
      rw [Real.dist_eq, abs_of_nonneg hcdf_nonneg]
      exact mul_le_mul_of_nonneg_right hx_le_y1 hcdf_nonneg
    calc
      intSize μ x - intSize μ y ≤ x * (cdf μ x - cdf μ y) := hsub
      _ ≤ (y + 1) * dist (cdf μ x) (cdf μ y) := hx_le
      _ < (y + 1) * (ε / (y + 1)) := mul_lt_mul_of_pos_left hcdf_dist hy1
      _ = ε := mul_div_cancel₀ ε hy1.ne'

/-- On `[0, ∞)`, `intSize μ a = intSize μ b` holds if and only if `cdf μ a = cdf μ b`. -/
theorem intSize_eq_intSize_iff_cdf_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    intSize μ a = intSize μ b ↔ cdf μ a = cdf μ b := by
  constructor
  · intro heq
    have hint0 : ∫ u in Set.Ioc a b, u ∂μ = 0 := by
      rw [← intSize_sub_intSize μ ha hab, heq, sub_self]
    have hnonneg : 0 ≤ᵐ[μ.restrict (Set.Ioc a b)] id :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun _ hu ↦ ha.trans hu.1.le
    have hae0 : id =ᵐ[μ.restrict (Set.Ioc a b)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae hnonneg
        (integrableOn_id_Ioc_interval μ a b)).mp hint0
    have hmem : ∀ᵐ u ∂(μ.restrict (Set.Ioc a b)), u ∈ Set.Ioc a b :=
      ae_restrict_mem measurableSet_Ioc
    have hfalse : ∀ᵐ _ ∂(μ.restrict (Set.Ioc a b)), False := by
      filter_upwards [hae0, hmem] with u hu0 humem
      have hu_pos : 0 < u := lt_of_le_of_lt ha humem.1
      exact hu_pos.ne' hu0
    have hnull_univ : (μ.restrict (Set.Ioc a b)) Set.univ = 0 := by
      simpa using ae_iff.mp hfalse
    have hnull : μ (Set.Ioc a b) = 0 := by
      simpa [Measure.restrict_apply_univ] using hnull_univ
    have hm : μ.real (Set.Ioc a b) = 0 := by simp [measureReal_def, hnull]
    rw [measureReal_Ioc_eq_cdf_sub μ hab] at hm
    linarith
  · intro hcdf
    have hle1 : intSize μ a ≤ intSize μ b := intSize_mono μ hab
    have hle2 : intSize μ b - intSize μ a ≤ 0 := by
      calc
        intSize μ b - intSize μ a ≤ b * (cdf μ b - cdf μ a) := intSize_sub_le μ ha hab
        _ = 0 := by rw [hcdf, sub_self, mul_zero]
    linarith

end IntSize

section CdfExt

/-- Extension of `ProbabilityTheory.cdf μ` to `ℝ≥0∞`, taking value `1` at `⊤`. -/
@[expose] noncomputable def cdfExt (μ : Measure ℝ) (z : ℝ≥0∞) : ℝ :=
  if z = ⊤ then 1 else cdf μ z.toReal

lemma cdfExt_def (μ : Measure ℝ) (z : ℝ≥0∞) :
    cdfExt μ z = if z = ⊤ then 1 else cdf μ z.toReal := rfl

@[simp]
theorem cdfExt_top (μ : Measure ℝ) : cdfExt μ ⊤ = 1 := by
  simp [cdfExt]

/-- Evaluation of `cdfExt μ` at a nonnegative real coerced into `ℝ≥0∞`. -/
theorem cdfExt_coe (μ : Measure ℝ) (x : ℝ≥0) :
    cdfExt μ (x : ℝ≥0∞) = cdf μ (x : ℝ) := by
  simp [cdfExt]

/-- Evaluation of `cdfExt μ` at `ENNReal.ofReal x` for `0 ≤ x`. -/
theorem cdfExt_ofReal (μ : Measure ℝ) {x : ℝ} (hx : 0 ≤ x) :
    cdfExt μ (ENNReal.ofReal x) = cdf μ x := by
  simp [cdfExt, ENNReal.toReal_ofReal hx]

/-- If `μ (Set.Iic 0) = 0` for a probability measure `μ`, then `cdfExt μ 0 = 0`. -/
theorem cdfExt_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : μ (Set.Iic 0) = 0) :
    cdfExt μ 0 = 0 := by
  simp [cdfExt, cdf_eq_real, measureReal_def, h0]

/-- `cdfExt μ` is nonnegative everywhere. -/
theorem cdfExt_nonneg (μ : Measure ℝ) (z : ℝ≥0∞) : 0 ≤ cdfExt μ z := by
  by_cases hz : z = ⊤
  · simp [hz, cdfExt]
  · simp [hz, cdfExt, cdf_nonneg]

/-- `cdfExt μ` is bounded above by `1` everywhere. -/
theorem cdfExt_le_one (μ : Measure ℝ) (z : ℝ≥0∞) : cdfExt μ z ≤ 1 := by
  by_cases hz : z = ⊤
  · simp [hz, cdfExt]
  · simp [hz, cdfExt, cdf_le_one]

/-- `cdfExt μ` is monotone on `ℝ≥0∞`. -/
theorem cdfExt_mono (μ : Measure ℝ) : Monotone (cdfExt μ) := by
  intro a b hab
  by_cases hb : b = ⊤
  · subst hb
    rw [cdfExt_top]
    exact cdfExt_le_one μ a
  · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    simp only [cdfExt, ha, hb, ↓reduceIte]
    exact monotone_cdf μ (ENNReal.toReal_mono hb hab)

end CdfExt

section ThresholdFun

/-- Generalized inverse of `intSize μ`: for `y : ℝ`, the infimum in `ℝ≥0∞` of all `x : ℝ≥0`
satisfying `y ≤ intSize μ x`. -/
@[expose] noncomputable def thresholdFun (μ : Measure ℝ) (y : ℝ) : ℝ≥0∞ :=
  ⨅ (x : ℝ≥0) (_ : y ≤ intSize μ (x : ℝ)), (x : ℝ≥0∞)

lemma thresholdFun_def (μ : Measure ℝ) (y : ℝ) :
    thresholdFun μ y = ⨅ (x : ℝ≥0) (_ : y ≤ intSize μ (x : ℝ)), (x : ℝ≥0∞) := rfl

/-- `thresholdFun μ` is monotone on `ℝ`. -/
theorem thresholdFun_mono (μ : Measure ℝ) : Monotone (thresholdFun μ) := by
  intro y₁ y₂ hy
  refine le_iInf₂ fun x hx ↦ ?_
  exact iInf₂_le x (hy.trans hx)

/-- For `y ≤ 0`, `thresholdFun μ y = 0`. -/
@[simp]
theorem thresholdFun_of_nonpos (μ : Measure ℝ) {y : ℝ} (hy : y ≤ 0) :
    thresholdFun μ y = 0 := by
  refine le_antisymm ?_ bot_le
  have h0 : y ≤ intSize μ ((0 : ℝ≥0) : ℝ) := by simpa using hy
  have hle : thresholdFun μ y ≤ ((0 : ℝ≥0) : ℝ≥0∞) := by
    rw [thresholdFun_def]
    exact iInf₂_le (0 : ℝ≥0) h0
  simpa using hle

/-- `thresholdFun μ y = ⊤` if and only if `intSize μ x < y` for all `x : ℝ≥0`. -/
theorem thresholdFun_eq_top_iff (μ : Measure ℝ) (y : ℝ) :
    thresholdFun μ y = ⊤ ↔ ∀ x : ℝ≥0, intSize μ (x : ℝ) < y := by
  constructor
  · intro htop x
    by_contra hle
    push Not at hle
    have hlt : thresholdFun μ y < ⊤ := (iInf₂_le x hle).trans_lt ENNReal.coe_lt_top
    exact hlt.ne htop
  · intro hlt
    rw [thresholdFun_def]
    refine iInf_eq_top.mpr fun x ↦ ?_
    refine iInf_eq_top.mpr fun hx ↦ ?_
    exact absurd hx (hlt x).not_ge

/-- If `0 ≤ x` and `y ≤ intSize μ x`, then `thresholdFun μ y ≤ ENNReal.ofReal x`. -/
theorem thresholdFun_le_of_le_intSize (μ : Measure ℝ) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : y ≤ intSize μ x) :
    thresholdFun μ y ≤ ENNReal.ofReal x := by
  let x₀ : ℝ≥0 := ⟨x, hx⟩
  have hle : y ≤ intSize μ (x₀ : ℝ) := hxy
  have hle_coe : thresholdFun μ y ≤ (x₀ : ℝ≥0∞) := by
    rw [thresholdFun_def]
    exact iInf₂_le x₀ hle
  rw [ENNReal.ofReal_eq_coe_nnreal hx]
  exact hle_coe

/-- If `0 ≤ x` and `y < intSize μ x`, then `thresholdFun μ y < ⊤`. -/
theorem thresholdFun_lt_top_of_lt_intSize (μ : Measure ℝ) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : y < intSize μ x) :
    thresholdFun μ y < ⊤ :=
  (thresholdFun_le_of_le_intSize μ hx hxy.le).trans_lt ENNReal.ofReal_lt_top

/-- Exact threshold inversion: under a probability measure `μ` with continuous `cdf μ`, if
`0 ≤ y` and `thresholdFun μ y < ⊤`, then `intSize μ (thresholdFun μ y).toReal = y`. -/
theorem intSize_thresholdFun_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ)) {y : ℝ} (hy : 0 ≤ y) (htop : thresholdFun μ y < ⊤) :
    intSize μ (thresholdFun μ y).toReal = y := by
  set z := thresholdFun μ y
  set t := z.toReal
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hzt : ENNReal.ofReal t = z := ENNReal.ofReal_toReal htop.ne
  have hcont := continuousOn_intSize μ hc
  have hle_y : y ≤ intSize μ t := by
    have hseq : ∀ n : ℕ, y ≤ intSize μ (t + 1 / (n + 1 : ℝ)) := by
      intro n
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have hlt_z : z < ENNReal.ofReal (t + 1 / (n + 1 : ℝ)) := by
        rw [← hzt]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have hex : ∃ x : ℝ≥0, y ≤ intSize μ (x : ℝ) ∧ (x : ℝ) < t + 1 / (n + 1 : ℝ) := by
        by_contra hno
        push Not at hno
        have hbound : ENNReal.ofReal (t + 1 / (n + 1 : ℝ)) ≤ z := by
          refine le_iInf₂ fun x hx ↦ ?_
          rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
          exact hno x hx
        exact hlt_z.not_ge hbound
      obtain ⟨x, hx_int, hx_lt⟩ := hex
      exact hx_int.trans (intSize_mono μ hx_lt.le)
    have htend : Tendsto (fun n : ℕ ↦ t + 1 / (n + 1 : ℝ)) atTop (𝓝[Set.Ici 0] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (tendsto_const_nhds (x := t)).add h0
      · exact Set.mem_Ici.mpr (by positivity)
    exact ge_of_tendsto ((hcont t ht0).tendsto.comp htend) (Eventually.of_forall hseq)
  have hy_le : intSize μ t ≤ y := by
    by_contra hlt
    push Not at hlt
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
      · have : intSize μ t = 0 := by rw [← ht_zero, intSize_of_nonpos μ le_rfl]
        linarith
      · exact ht_pos
    have hcont_t := (hcont t ht0).tendsto
    rw [Metric.tendsto_nhdsWithin_nhds] at hcont_t
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_t (intSize μ t - y) (sub_pos.mpr hlt)
    set s := max 0 (t - min (δ / 2) (t / 2))
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs_lt : s < t := by
      refine max_lt ht_pos ?_
      have : 0 < min (δ / 2) (t / 2) := lt_min (half_pos hδ_pos) (half_pos ht_pos)
      linarith
    have hdist_st : dist s t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt), neg_sub]
      have h1 : t - min (δ / 2) (t / 2) ≤ s := le_max_right _ _
      have h2 : min (δ / 2) (t / 2) ≤ δ / 2 := min_le_left _ _
      linarith
    have hdist_int := hδ hs0 hdist_st
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (intSize_mono μ hs_lt.le))]
      at hdist_int
    have hy_le_s : y ≤ intSize μ s := by linarith
    have hle_z : z ≤ ENNReal.ofReal s := thresholdFun_le_of_le_intSize μ hs0 hy_le_s
    have hlt_z : ENNReal.ofReal s < z := by
      rw [← hzt]
      exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr hs_lt
    exact hlt_z.not_ge hle_z
  exact le_antisymm hy_le hle_y

/-- If `0 ≤ x`, `0 ≤ y`, and `ENNReal.ofReal x ≤ thresholdFun μ y`, then `intSize μ x ≤ y`
(when `cdf μ` is continuous for a probability measure `μ`). -/
theorem intSize_le_of_le_thresholdFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ)) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ENNReal.ofReal x ≤ thresholdFun μ y) :
    intSize μ x ≤ y := by
  by_cases htop : thresholdFun μ y = ⊤
  · have hlt := (thresholdFun_eq_top_iff μ y).mp htop ⟨x, hx⟩
    exact hlt.le
  · have hx_le : x ≤ (thresholdFun μ y).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal htop).mp h
    have hinv := intSize_thresholdFun_eq μ hc hy (lt_top_iff_ne_top.mpr htop)
    exact (intSize_mono μ hx_le).trans hinv.le

/-- If `intSize μ x < y` for a finite measure `μ`, then `ENNReal.ofReal x ≤ thresholdFun μ y`. -/
theorem le_thresholdFun_of_intSize_lt (μ : Measure ℝ) [IsFiniteMeasure μ] {x y : ℝ}
    (h : intSize μ x < y) :
    ENNReal.ofReal x ≤ thresholdFun μ y := by
  refine le_iInf₂ fun r hr ↦ ?_
  have hr_gt : x < (r : ℝ) := by
    by_contra hle
    push Not at hle
    have := intSize_mono μ hle
    linarith
  exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mpr hr_gt.le

/-- If `0 ≤ x` and `intSize μ x < y` for a probability measure `μ` with continuous `cdf μ`, then
`ENNReal.ofReal x < thresholdFun μ y`. -/
theorem lt_thresholdFun_of_intSize_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ)) {x y : ℝ} (hx : 0 ≤ x) (h : intSize μ x < y) :
    ENNReal.ofReal x < thresholdFun μ y := by
  by_contra hle
  push Not at hle
  have htop : thresholdFun μ y < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
  have hy0 : 0 ≤ y := (intSize_nonneg μ x).trans h.le
  have htoReal : (thresholdFun μ y).toReal ≤ x := ENNReal.toReal_le_of_le_ofReal hx hle
  have heq := intSize_thresholdFun_eq μ hc hy0 htop
  have hmono := intSize_mono μ htoReal
  linarith

/-- If `thresholdFun μ y = ⊤`, then `cdfExt μ (thresholdFun μ y) = 1`. -/
theorem cdfExt_thresholdFun_eq_one_of_eq_top (μ : Measure ℝ) {y : ℝ}
    (h : thresholdFun μ y = ⊤) :
    cdfExt μ (thresholdFun μ y) = 1 := by
  simp [h]

/-- As `y → ∞`, `thresholdFun μ y → ⊤` in `ℝ≥0∞`. -/
theorem tendsto_thresholdFun_atTop (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (thresholdFun μ) atTop (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro r
  rw [eventually_atTop]
  refine ⟨intSize μ ((r + 1 : ℝ≥0) : ℝ) + 1, fun y hy ↦ ?_⟩
  have hlt : intSize μ ((r + 1 : ℝ≥0) : ℝ) < y := by linarith
  have hle := le_thresholdFun_of_intSize_lt μ hlt
  have hcoe : ((r + 1 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((r + 1 : ℝ≥0) : ℝ) := by
    rw [ENNReal.ofReal_coe_nnreal]
  have hlt_coe : (r : ℝ≥0∞) < ((r + 1 : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast lt_add_one r
  exact hlt_coe.trans_le (hcoe ▸ hle)

/-- As `y → ∞`, `cdfExt μ (thresholdFun μ y) → 1`. -/
theorem tendsto_cdfExt_thresholdFun_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun y ↦ cdfExt μ (thresholdFun μ y)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htop := tendsto_cdf_atTop μ
  rw [Metric.tendsto_atTop] at htop
  obtain ⟨R, hR⟩ := htop (ε / 2) (half_pos hε)
  set R₀ := max R 0
  have hR₀_nonneg : 0 ≤ R₀ := le_max_right R 0
  have hR₀_ge : R ≤ R₀ := le_max_left R 0
  have hcdf_R₀ : 1 - ε / 2 < cdf μ R₀ := by
    have := hR R₀ hR₀_ge
    rw [Real.dist_eq, abs_sub_lt_iff] at this
    linarith
  refine ⟨intSize μ R₀ + 1, fun y hy ↦ ?_⟩
  have hle := le_thresholdFun_of_intSize_lt μ (by linarith : intSize μ R₀ < y)
  have hmono := cdfExt_mono μ hle
  rw [cdfExt_ofReal μ hR₀_nonneg] at hmono
  have hle1 := cdfExt_le_one μ (thresholdFun μ y)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Under a probability measure `μ` with continuous `cdf μ`, `y ↦ cdfExt μ (thresholdFun μ y)` is
continuous on `Set.Ici 0`. -/
theorem continuousOn_cdfExt_thresholdFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ)) :
    ContinuousOn (fun y ↦ cdfExt μ (thresholdFun μ y)) (Set.Ici 0) := by
  set g : ℝ → ℝ := fun y ↦ cdfExt μ (thresholdFun μ y)
  have hg_mono : Monotone g := (cdfExt_mono μ).comp (thresholdFun_mono μ)
  rw [Metric.continuousOn_iff]
  intro y₀ hy₀ ε hε
  have hy₀_nonneg : 0 ≤ y₀ := hy₀
  have hleft : ∃ δL > 0, ∀ y ∈ Set.Ici 0, y ≤ y₀ → y₀ - y < δL → g y₀ - g y < ε := by
    by_cases hy₀_pos : 0 < y₀
    · by_cases htop : thresholdFun μ y₀ = ⊤
      · have htop_cdf := tendsto_cdf_atTop μ
        rw [Metric.tendsto_atTop] at htop_cdf
        obtain ⟨R, hR⟩ := htop_cdf (ε / 2) (half_pos hε)
        set R₀ := max R 0
        have hR₀_nonneg : 0 ≤ R₀ := le_max_right R 0
        have hcdf_R₀ : 1 - ε / 2 < cdf μ R₀ := by
          have := hR R₀ (le_max_left R 0)
          rw [Real.dist_eq, abs_sub_lt_iff] at this
          linarith
        have hy₁_lt : intSize μ R₀ < y₀ := (thresholdFun_eq_top_iff μ y₀).mp htop ⟨R₀, hR₀_nonneg⟩
        refine ⟨y₀ - intSize μ R₀, sub_pos.mpr hy₁_lt, fun y _ _ hdist ↦ ?_⟩
        have hy₁_lt_y : intSize μ R₀ < y := by linarith
        have hle := le_thresholdFun_of_intSize_lt μ hy₁_lt_y
        have hmono := cdfExt_mono μ hle
        rw [cdfExt_ofReal μ hR₀_nonneg] at hmono
        have hg_y₀ : g y₀ = 1 := cdfExt_thresholdFun_eq_one_of_eq_top μ htop
        linarith
      · have htop_lt : thresholdFun μ y₀ < ⊤ := lt_top_iff_ne_top.mpr htop
        set t := (thresholdFun μ y₀).toReal
        have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
        have hzt : ENNReal.ofReal t = thresholdFun μ y₀ := ENNReal.ofReal_toReal htop
        have hint_t : intSize μ t = y₀ := intSize_thresholdFun_eq μ hc hy₀_nonneg htop_lt
        have ht_pos : 0 < t := by
          rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
          · have : intSize μ t = 0 := by rw [← ht_zero, intSize_of_nonpos μ le_rfl]
            linarith
          · exact ht_pos
        obtain ⟨η, hη_pos, hη⟩ :=
          Metric.continuousAt_iff.mp (hc.continuousAt (x := t)) (ε / 2) (half_pos hε)
        set t₁ := max 0 (t - min (η / 2) (t / 2))
        have ht₁_nonneg : 0 ≤ t₁ := le_max_left _ _
        have ht₁_lt : t₁ < t := by
          refine max_lt ht_pos ?_
          have : 0 < min (η / 2) (t / 2) := lt_min (half_pos hη_pos) (half_pos ht_pos)
          linarith
        have hdist_t₁ : dist t₁ t < η := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt), neg_sub]
          have h1 : t - min (η / 2) (t / 2) ≤ t₁ := le_max_right _ _
          have h2 : min (η / 2) (t / 2) ≤ η / 2 := min_le_left _ _
          linarith
        have hcdf_t₁ : cdf μ t - ε / 2 < cdf μ t₁ := by
          have := hη hdist_t₁
          rw [Real.dist_eq, abs_sub_lt_iff] at this
          linarith
        have hy₁_lt : intSize μ t₁ < y₀ := by
          by_contra hle
          push Not at hle
          have := thresholdFun_le_of_le_intSize μ ht₁_nonneg hle
          have hlt : ENNReal.ofReal t₁ < thresholdFun μ y₀ := by
            rw [← hzt]
            exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr ht₁_lt
          exact hlt.not_ge this
        refine ⟨y₀ - intSize μ t₁, sub_pos.mpr hy₁_lt, fun y _ _ hdist ↦ ?_⟩
        have hy₁_lt_y : intSize μ t₁ < y := by linarith
        have hle := le_thresholdFun_of_intSize_lt μ hy₁_lt_y
        have hmono := cdfExt_mono μ hle
        rw [cdfExt_ofReal μ ht₁_nonneg] at hmono
        have hg_y₀ : g y₀ = cdf μ t := by
          change cdfExt μ (thresholdFun μ y₀) = cdf μ t
          rw [← hzt, cdfExt_ofReal μ ht0]
        linarith
    · have hy₀_zero : y₀ = 0 := le_antisymm (not_lt.mp hy₀_pos) hy₀_nonneg
      refine ⟨1, zero_lt_one, fun y hy hy_le _ ↦ ?_⟩
      have : y = y₀ := le_antisymm hy_le (hy₀_zero ▸ hy)
      rw [this, sub_self]
      exact hε
  have hright : ∃ δR > 0, ∀ y ∈ Set.Ici 0, y₀ ≤ y → y - y₀ < δR → g y - g y₀ < ε := by
    by_cases htop : thresholdFun μ y₀ = ⊤
    · refine ⟨1, zero_lt_one, fun y _ hy _ ↦ ?_⟩
      have htop_y : thresholdFun μ y = ⊤ :=
        top_le_iff.mp (htop ▸ thresholdFun_mono μ hy)
      have hg_y₀ : g y₀ = 1 := cdfExt_thresholdFun_eq_one_of_eq_top μ htop
      have hg_y : g y = 1 := cdfExt_thresholdFun_eq_one_of_eq_top μ htop_y
      rw [hg_y, hg_y₀, sub_self]
      exact hε
    · have htop_lt : thresholdFun μ y₀ < ⊤ := lt_top_iff_ne_top.mpr htop
      set t := (thresholdFun μ y₀).toReal
      have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
      have hzt : ENNReal.ofReal t = thresholdFun μ y₀ := ENNReal.ofReal_toReal htop
      have hint_t : intSize μ t = y₀ := intSize_thresholdFun_eq μ hc hy₀_nonneg htop_lt
      have hg_y₀ : g y₀ = cdf μ t := by
        change cdfExt μ (thresholdFun μ y₀) = cdf μ t
        rw [← hzt, cdfExt_ofReal μ ht0]
      by_cases htop1 : 1 < cdf μ t + ε
      · refine ⟨1, zero_lt_one, fun y _ _ _ ↦ ?_⟩
        have hle1 : g y ≤ 1 := cdfExt_le_one μ (thresholdFun μ y)
        linarith
      · have hcdf_lt_one : cdf μ t < 1 := by linarith
        set A : Set ℝ := Set.Ici t ∩ (cdf μ) ⁻¹' {cdf μ t}
        have hA_ne : A.Nonempty := ⟨t, ⟨le_rfl, rfl⟩⟩
        have hA_closed : IsClosed A := isClosed_Ici.inter (isClosed_singleton.preimage hc)
        have hA_bdd : BddAbove A := by
          have hex : ∃ R, cdf μ t < cdf μ R :=
            ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hcdf_lt_one)).exists
          obtain ⟨R, hR⟩ := hex
          refine ⟨R, fun x hx ↦ ?_⟩
          by_contra hlt
          push Not at hlt
          have hmono := monotone_cdf μ hlt.le
          have hxeq : cdf μ x = cdf μ t := hx.2
          linarith
        set tStar := sSup A
        have htStar_mem : tStar ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
        have ht_le_tStar : t ≤ tStar := htStar_mem.1
        have hcdf_tStar : cdf μ tStar = cdf μ t := htStar_mem.2
        obtain ⟨η, hη_pos, hη⟩ :=
          Metric.continuousAt_iff.mp (hc.continuousAt (x := tStar)) (ε / 2) (half_pos hε)
        set t₂ := tStar + η / 2
        have htStar_lt_t₂ : tStar < t₂ := lt_add_of_pos_right tStar (half_pos hη_pos)
        have ht₂_nonneg : 0 ≤ t₂ := ht0.trans (ht_le_tStar.trans htStar_lt_t₂.le)
        have hcdf_t₂_lt : cdf μ t₂ < cdf μ t + ε / 2 := by
          have hdist : dist t₂ tStar < η := by
            rw [Real.dist_eq, show t₂ - tStar = η / 2 by ring, abs_of_pos (half_pos hη_pos)]
            exact half_lt_self hη_pos
          have := hη hdist
          rw [Real.dist_eq, hcdf_tStar, abs_sub_lt_iff] at this
          linarith
        have hcdf_t_lt_t₂ : cdf μ t < cdf μ t₂ := by
          have hmono := monotone_cdf μ (ht_le_tStar.trans htStar_lt_t₂.le)
          refine lt_of_le_of_ne hmono ?_
          intro heq
          have ht₂_mem : t₂ ∈ A := ⟨ht_le_tStar.trans htStar_lt_t₂.le, heq.symm⟩
          have hle_sup := le_csSup hA_bdd ht₂_mem
          have hlt_sup : tStar < t₂ := htStar_lt_t₂
          linarith
        have hy₀_lt_y₂ : y₀ < intSize μ t₂ := by
          have hmono := intSize_mono μ (ht_le_tStar.trans htStar_lt_t₂.le)
          rw [hint_t] at hmono
          refine lt_of_le_of_ne hmono ?_
          intro heq
          have heq' : intSize μ t = intSize μ t₂ := hint_t.trans heq
          have := (intSize_eq_intSize_iff_cdf_eq μ ht0 (ht_le_tStar.trans htStar_lt_t₂.le)).mp heq'
          linarith
        refine ⟨intSize μ t₂ - y₀, sub_pos.mpr hy₀_lt_y₂, fun y _ _ hdist ↦ ?_⟩
        have hy_lt : y < intSize μ t₂ := by linarith
        have hle := thresholdFun_le_of_le_intSize μ ht₂_nonneg hy_lt.le
        have hmono := cdfExt_mono μ hle
        rw [cdfExt_ofReal μ ht₂_nonneg] at hmono
        linarith
  obtain ⟨δL, hδL_pos, hL⟩ := hleft
  obtain ⟨δR, hδR_pos, hR⟩ := hright
  refine ⟨min δL δR, lt_min hδL_pos hδR_pos, fun y hy hdist ↦ ?_⟩
  rcases le_total y y₀ with hy_le | hy_ge
  · have hsub_nonneg : 0 ≤ g y₀ - g y := sub_nonneg.mpr (hg_mono hy_le)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hsub_nonneg]
    have hdist' : y₀ - y < δL := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy_le)] at hdist
      exact hdist.trans_le (min_le_left _ _)
    exact hL y hy hy_le hdist'
  · have hsub_nonneg : 0 ≤ g y - g y₀ := sub_nonneg.mpr (hg_mono hy_ge)
    rw [Real.dist_eq, abs_of_nonneg hsub_nonneg]
    have hdist' : y - y₀ < δR := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_ge)] at hdist
      exact hdist.trans_le (min_le_right _ _)
    exact hR y hy hy_ge hdist'

end ThresholdFun

section ThresholdInterval

/-- Characterization of the threshold-interval predicate
`a < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ b` for `a b : ℝ≥0∞` and `u : ℝ`. -/
theorem mem_Ioc_thresholdFun_iff (a b : ℝ≥0∞) (u : ℝ) :
    (a < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ b) ↔
      (a ≠ ⊤ ∧ a.toReal < u) ∧ (b = ⊤ ∨ u ≤ b.toReal) := by
  constructor
  · rintro ⟨ha, hb⟩
    have ha_top : a ≠ ⊤ := (ha.trans_le le_top).ne
    have hpos : 0 < u := by
      have : (0 : ℝ≥0∞) < ENNReal.ofReal u := (bot_le : (0 : ℝ≥0∞) ≤ a).trans_lt ha
      exact ENNReal.ofReal_pos.mp this
    have ha_real : a.toReal < u := by
      conv_lhs at ha => rw [← ENNReal.ofReal_toReal ha_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp ha
    refine ⟨⟨ha_top, ha_real⟩, ?_⟩
    by_cases hb_top : b = ⊤
    · exact Or.inl hb_top
    · exact Or.inr ((ENNReal.ofReal_le_iff_le_toReal hb_top).mp hb)
  · rintro ⟨⟨ha_top, ha_real⟩, hb⟩
    have hpos : 0 < u := lt_of_le_of_lt ENNReal.toReal_nonneg ha_real
    have ha : a < ENNReal.ofReal u := by
      rw [← ENNReal.ofReal_toReal ha_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr ha_real
    refine ⟨ha, ?_⟩
    rcases hb with rfl | hb_real
    · exact le_top
    · exact ENNReal.ofReal_le_of_le_toReal hb_real

/-- When `a ≤ b` and `b ≠ ⊤` in `ℝ≥0∞`, the threshold interval
`{u | a < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ b}` equals `Set.Ioc a.toReal b.toReal`. -/
theorem setOf_lt_ofReal_le_eq_Ioc {a b : ℝ≥0∞} (hab : a ≤ b) (hb : b ≠ ⊤) :
    {u : ℝ | a < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ b} = Set.Ioc a.toReal b.toReal := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
  ext u
  rw [Set.mem_ofPred_eq, mem_Ioc_thresholdFun_iff, Set.mem_Ioc]
  simp [ha, hb]

/-- When `a ≠ ⊤` in `ℝ≥0∞`, the upper threshold interval
`{u | a < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ ⊤}` equals `Set.Ioi a.toReal`. -/
theorem setOf_lt_ofReal_le_top_eq_Ioi {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    {u : ℝ | a < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ ⊤} = Set.Ioi a.toReal := by
  ext u
  rw [Set.mem_ofPred_eq, mem_Ioc_thresholdFun_iff, Set.mem_Ioi]
  simp [ha]

/-- For `a ≤ b` in `ℝ≥0∞` and a probability measure `μ`, the `μ`-measure of the threshold interval
`{u | a < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ b}` equals `cdfExt μ b - cdfExt μ a`. -/
theorem measureReal_threshold_Ioc (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ≥0∞}
    (hab : a ≤ b) :
    μ.real {u : ℝ | a < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ b} = cdfExt μ b - cdfExt μ a := by
  by_cases hb : b = ⊤
  · subst hb
    by_cases ha : a = ⊤
    · subst ha
      simp
    · rw [setOf_lt_ofReal_le_top_eq_Ioi ha, cdfExt_top, cdfExt_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      have hcompl : (Set.Ioi a.toReal)ᶜ = Set.Iic a.toReal := Set.compl_Ioi
      have hm := measureReal_compl (μ := μ) (measurableSet_Ioi (a := a.toReal))
      rw [hcompl, ← cdf_eq_real μ a.toReal] at hm
      have huniv : μ.real Set.univ = 1 := by simp [measureReal_def]
      linarith
  · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    rw [setOf_lt_ofReal_le_eq_Ioc hab hb, measureReal_Ioc_eq_cdf_sub μ (ENNReal.toReal_mono hb hab)]
    simp [cdfExt, ha, hb]

/-- For `a = 0` and `μ (Set.Iic 0) = 0`, the measure of `{u | 0 ≤ u ∧ ENNReal.ofReal u ≤ b}`
equals `cdfExt μ b`. -/
theorem measureReal_threshold_Iic_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iic 0) = 0) (b : ℝ≥0∞) :
    μ.real {u : ℝ | 0 ≤ u ∧ ENNReal.ofReal u ≤ b} = cdfExt μ b := by
  have hdiff : {u : ℝ | 0 ≤ u ∧ ENNReal.ofReal u ≤ b} =
      ({0} ∩ {u : ℝ | ENNReal.ofReal u ≤ b}) ∪
        {u : ℝ | (0 : ℝ≥0∞) < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ b} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff,
      ENNReal.ofReal_pos]
    constructor
    · rintro ⟨hu, hub⟩
      rcases eq_or_lt_of_le hu with rfl | hpos
      · exact Or.inl ⟨rfl, hub⟩
      · exact Or.inr ⟨hpos, hub⟩
    · rintro (⟨rfl, hub⟩ | ⟨hpos, hub⟩)
      · exact ⟨le_rfl, hub⟩
      · exact ⟨hpos.le, hub⟩
  have hnull : μ ({0} ∩ {u : ℝ | ENNReal.ofReal u ≤ b}) = 0 := by
    refine measure_mono_null (Set.inter_subset_left.trans ?_) h0
    simp
  have hnull_real : μ.real ({0} ∩ {u : ℝ | ENNReal.ofReal u ≤ b}) = 0 := by
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hmeas_union :
      μ.real {u : ℝ | 0 ≤ u ∧ ENNReal.ofReal u ≤ b} =
        μ.real {u : ℝ | (0 : ℝ≥0∞) < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ b} := by
    rw [hdiff]
    refine le_antisymm ?_ (measureReal_mono Set.subset_union_right)
    exact (measureReal_union_le _ _).trans_eq (by rw [hnull_real, zero_add])
  rw [hmeas_union, measureReal_threshold_Ioc μ (zero_le : (0 : ℝ≥0∞) ≤ b), cdfExt_zero μ h0,
    sub_zero]

/-- For `a ≤ b < ⊤` in `ℝ≥0∞` and a finite measure `μ`, the integral of `u` over the threshold
interval `{u | a < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ b}` equals
`intSize μ b.toReal - intSize μ a.toReal`. -/
theorem setIntegral_thresholdFun_diff (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ≥0∞}
    (hab : a ≤ b) (hb : b < ⊤) :
    ∫ u in {u : ℝ | a < ENNReal.ofReal u ∧ ENNReal.ofReal u ≤ b}, u ∂μ =
      intSize μ b.toReal - intSize μ a.toReal := by
  rw [setOf_lt_ofReal_le_eq_Ioc hab hb.ne,
    intSize_sub_intSize μ ENNReal.toReal_nonneg (ENNReal.toReal_mono hb.ne hab)]

end ThresholdInterval

end Papers.arxiv_2012_07933

end
