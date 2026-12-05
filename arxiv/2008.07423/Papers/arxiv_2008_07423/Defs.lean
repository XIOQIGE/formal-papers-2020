module

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.CDF

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Past Lifetime Entropy, Varentropy, and Reversed Hazard Rate Definitions

Core definitions, canonical measure-theoretic and survival-analysis bridges, and fundamental
integral representations for past lifetime entropy, past varentropy, residual entropy and
varentropy, reversed hazard rate, cumulative reversed hazard rate, generalized reversed hazard
rate, mean inactivity time, and variance inactivity time, formalizing Section 1 (Equations
(1.1)–(1.6)), Section 2 (Equations (2.3)–(2.4), (2.7)), and Section 3 (unnumbered variance
inactivity time $(\sigma^2(t))^*$) of F. Buono and M. Longobardi, *Varentropy of past lifetimes*
(`arXiv:2008.07423v1`, CC0 1.0, `main.tex`).

## Main declarations

- **Canonical carrier bridge**: `lifetimeMeasure`, `pastCdf`, `pastSurvival`, `pastPdf`,
  `inactivityPdf`, `residualPdf`, `isProbabilityMeasure_lifetimeMeasure`,
  `cdf_lifetimeMeasure_eq_pastCdf`, `survivalFun_lifetimeMeasure_eq_pastSurvival`,
  `pastCdf_nonneg`, `pastCdf_le_one`, `monotoneOn_pastCdf`, `continuous_pastCdf`,
  `tendsto_pastCdf_atTop`.
- **Information and reliability functionals**: `pastEntropy`, `pastVarentropy`, `residualEntropy`,
  `residualVarentropy`, `revHazardRate`, `cumRevHazardRate`, `genRevHazardRate`,
  `meanInactivityTime`, `varInactivityTime`, together with `*_def` and `*_apply` API lemmas.
- **Equivalent representations and basic properties**: `genRevHazardRate_zero`,
  `pastEntropy_eq_inactivityEntropy`, `pastVarentropy_eq_inactivityVarentropy`,
  `pastEntropy_eq_neg_cumRevHazard_sub`, `pastEntropy_eq_one_sub_integral_log_revHazard`,
  `pastVarentropy_eq_sub_sq`, `pastVarentropy_nonneg`, `meanInactivityTime_eq_div_integral_sub`,
  `meanInactivityTime_eq_inactivity_expectation`, `varInactivityTime_eq_inactivity_variance`.

## Formalization notes

The definitions and core identities formalized here match `arXiv:2008.07423v1` directly (see
`README.md` `## Formalization Notes` for notes on Section 2 Example 1 and Section 3 Theorem 3).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2008_07423

/-! ### 1. Canonical carrier bridge and reliability functionals -/

@[expose] section CoreDefinitions

/-- Lebesgue measure weighted by the nonnegative part `ENNReal.ofReal (f x)` of `f : ℝ → ℝ`. -/
noncomputable def lifetimeMeasure (f : ℝ → ℝ) : Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Definitional expansion of `lifetimeMeasure`. -/
theorem lifetimeMeasure_def (f : ℝ → ℝ) :
    lifetimeMeasure f = MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := rfl

/-- Evaluation lemma for `lifetimeMeasure`. -/
@[simp, grind =]
theorem lifetimeMeasure_apply (f : ℝ → ℝ) :
    lifetimeMeasure f = MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := rfl

/-- Cumulative distribution function $F(t) = \int_0^t f(x)\,\mathrm{d}x$ for a lifetime density
`f` supported on $(0, \infty)$. -/
noncomputable def pastCdf (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, f x

/-- Definitional expansion of `pastCdf`. -/
theorem pastCdf_def (f : ℝ → ℝ) (t : ℝ) : pastCdf f t = ∫ x in (0 : ℝ)..t, f x := rfl

/-- Evaluation lemma for `pastCdf`. -/
@[simp, grind =]
theorem pastCdf_apply (f : ℝ → ℝ) (t : ℝ) : pastCdf f t = ∫ x in (0 : ℝ)..t, f x := rfl

/-- Survival function $\overline{F}(t) = 1 - F(t)$ expressed via `pastCdf`. -/
noncomputable def pastSurvival (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - pastCdf f t

/-- Definitional expansion of `pastSurvival`. -/
theorem pastSurvival_def (f : ℝ → ℝ) (t : ℝ) : pastSurvival f t = 1 - pastCdf f t := rfl

/-- Evaluation lemma for `pastSurvival`. -/
@[simp, grind =]
theorem pastSurvival_apply (f : ℝ → ℝ) (t : ℝ) : pastSurvival f t = 1 - pastCdf f t := rfl

/-- Probability density function $f_{_t X}(x) = f(x) / F(t)$ of the past lifetime
${}_t X = (X \mid X \le t)$. -/
noncomputable def pastPdf (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  f x / pastCdf f t

/-- Definitional expansion of `pastPdf`. -/
theorem pastPdf_def (f : ℝ → ℝ) (t x : ℝ) : pastPdf f t x = f x / pastCdf f t := rfl

/-- Evaluation lemma for `pastPdf`. -/
@[simp, grind =]
theorem pastPdf_apply (f : ℝ → ℝ) (t x : ℝ) : pastPdf f t x = f x / pastCdf f t := rfl

/-- Probability density function $f_{(t)}(x) = f(t - x) / F(t)$ of the inactivity time
$X_{(t)} = (t - X \mid X \le t)$. -/
noncomputable def inactivityPdf (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  f (t - x) / pastCdf f t

/-- Definitional expansion of `inactivityPdf`. -/
theorem inactivityPdf_def (f : ℝ → ℝ) (t x : ℝ) :
    inactivityPdf f t x = f (t - x) / pastCdf f t := rfl

/-- Evaluation lemma for `inactivityPdf`. -/
@[simp, grind =]
theorem inactivityPdf_apply (f : ℝ → ℝ) (t x : ℝ) :
    inactivityPdf f t x = f (t - x) / pastCdf f t := rfl

/-- Probability density function $f_{X_t}(x) = f(x + t) / \overline{F}(t)$ of the residual
lifetime $X_t = (X - t \mid X \ge t)$. -/
noncomputable def residualPdf (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  f (x + t) / pastSurvival f t

/-- Definitional expansion of `residualPdf`. -/
theorem residualPdf_def (f : ℝ → ℝ) (t x : ℝ) :
    residualPdf f t x = f (x + t) / pastSurvival f t := rfl

/-- Evaluation lemma for `residualPdf`. -/
@[simp, grind =]
theorem residualPdf_apply (f : ℝ → ℝ) (t x : ℝ) :
    residualPdf f t x = f (x + t) / pastSurvival f t := rfl

/-- Past entropy $H({}_t X) = -\int_0^t \frac{f(x)}{F(t)} \log \frac{f(x)}{F(t)}\,\mathrm{d}x$
(`main.tex` Eq. (1.1)). -/
noncomputable def pastEntropy (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -∫ x in (0 : ℝ)..t, (f x / pastCdf f t) * Real.log (f x / pastCdf f t)

/-- Definitional expansion of `pastEntropy`. -/
theorem pastEntropy_def (f : ℝ → ℝ) (t : ℝ) :
    pastEntropy f t = -∫ x in (0 : ℝ)..t, (f x / pastCdf f t) * Real.log (f x / pastCdf f t) := rfl

/-- Evaluation lemma for `pastEntropy`. -/
@[simp, grind =]
theorem pastEntropy_apply (f : ℝ → ℝ) (t : ℝ) :
    pastEntropy f t = -∫ x in (0 : ℝ)..t, (f x / pastCdf f t) * Real.log (f x / pastCdf f t) := rfl

/-- Past varentropy
$V({}_t X) = \int_0^t \frac{f(x)}{F(t)} \left[\log \frac{f(x)}{F(t)}\right]^2 \mathrm{d}x -
[H({}_t X)]^2$ (`main.tex` Eq. (2.3)). -/
noncomputable def pastVarentropy (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..t, (f x / pastCdf f t) * (Real.log (f x / pastCdf f t)) ^ 2) -
    (pastEntropy f t) ^ 2

/-- Definitional expansion of `pastVarentropy`. -/
theorem pastVarentropy_def (f : ℝ → ℝ) (t : ℝ) :
    pastVarentropy f t =
      (∫ x in (0 : ℝ)..t, (f x / pastCdf f t) * (Real.log (f x / pastCdf f t)) ^ 2) -
        (pastEntropy f t) ^ 2 := rfl

/-- Evaluation lemma for `pastVarentropy`. -/
@[simp, grind =]
theorem pastVarentropy_apply (f : ℝ → ℝ) (t : ℝ) :
    pastVarentropy f t =
      (∫ x in (0 : ℝ)..t, (f x / pastCdf f t) * (Real.log (f x / pastCdf f t)) ^ 2) -
        (pastEntropy f t) ^ 2 := rfl

/-- Residual entropy
$H(X_t) = -\int_t^{+\infty} \frac{f(x)}{\overline{F}(t)}
\log \frac{f(x)}{\overline{F}(t)}\,\mathrm{d}x$. -/
noncomputable def residualEntropy (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -∫ x in Set.Ioi t, (f x / pastSurvival f t) * Real.log (f x / pastSurvival f t)

/-- Definitional expansion of `residualEntropy`. -/
theorem residualEntropy_def (f : ℝ → ℝ) (t : ℝ) :
    residualEntropy f t =
      -∫ x in Set.Ioi t, (f x / pastSurvival f t) * Real.log (f x / pastSurvival f t) := rfl

/-- Evaluation lemma for `residualEntropy`. -/
@[simp, grind =]
theorem residualEntropy_apply (f : ℝ → ℝ) (t : ℝ) :
    residualEntropy f t =
      -∫ x in Set.Ioi t, (f x / pastSurvival f t) * Real.log (f x / pastSurvival f t) := rfl

/-- Residual varentropy
$V(X_t) = \int_t^{+\infty} \frac{f(x)}{\overline{F}(t)}
\left[\log \frac{f(x)}{\overline{F}(t)}\right]^2 \mathrm{d}x - [H(X_t)]^2$. -/
noncomputable def residualVarentropy (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in Set.Ioi t, (f x / pastSurvival f t) * (Real.log (f x / pastSurvival f t)) ^ 2) -
    (residualEntropy f t) ^ 2

/-- Definitional expansion of `residualVarentropy`. -/
theorem residualVarentropy_def (f : ℝ → ℝ) (t : ℝ) :
    residualVarentropy f t =
      (∫ x in Set.Ioi t, (f x / pastSurvival f t) * (Real.log (f x / pastSurvival f t)) ^ 2) -
        (residualEntropy f t) ^ 2 := rfl

/-- Evaluation lemma for `residualVarentropy`. -/
@[simp, grind =]
theorem residualVarentropy_apply (f : ℝ → ℝ) (t : ℝ) :
    residualVarentropy f t =
      (∫ x in Set.Ioi t, (f x / pastSurvival f t) * (Real.log (f x / pastSurvival f t)) ^ 2) -
        (residualEntropy f t) ^ 2 := rfl

/-- Reversed hazard rate $q(t) = f(t) / F(t)$ (`main.tex` Eq. (1.3)). -/
noncomputable def revHazardRate (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t / pastCdf f t

/-- Definitional expansion of `revHazardRate`. -/
theorem revHazardRate_def (f : ℝ → ℝ) (t : ℝ) : revHazardRate f t = f t / pastCdf f t := rfl

/-- Evaluation lemma for `revHazardRate`. -/
@[simp, grind =]
theorem revHazardRate_apply (f : ℝ → ℝ) (t : ℝ) : revHazardRate f t = f t / pastCdf f t := rfl

/-- Cumulative reversed hazard rate $\Lambda^*(t) = -\log F(t)$ (`main.tex` Eq. (1.4)). -/
noncomputable def cumRevHazardRate (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -Real.log (pastCdf f t)

/-- Definitional expansion of `cumRevHazardRate`. -/
theorem cumRevHazardRate_def (f : ℝ → ℝ) (t : ℝ) :
    cumRevHazardRate f t = -Real.log (pastCdf f t) := rfl

/-- Evaluation lemma for `cumRevHazardRate`. -/
@[simp, grind =]
theorem cumRevHazardRate_apply (f : ℝ → ℝ) (t : ℝ) :
    cumRevHazardRate f t = -Real.log (pastCdf f t) := rfl

/-- Generalized reversed hazard rate $q_\alpha(t) = f(t) / [F(t)]^{1 - \alpha}$
(`main.tex` Eq. (2.7)). -/
noncomputable def genRevHazardRate (f : ℝ → ℝ) (α t : ℝ) : ℝ :=
  f t / (pastCdf f t) ^ (1 - α)

/-- Definitional expansion of `genRevHazardRate`. -/
theorem genRevHazardRate_def (f : ℝ → ℝ) (α t : ℝ) :
    genRevHazardRate f α t = f t / (pastCdf f t) ^ (1 - α) := rfl

/-- Evaluation lemma for `genRevHazardRate`. -/
@[simp, grind =]
theorem genRevHazardRate_apply (f : ℝ → ℝ) (α t : ℝ) :
    genRevHazardRate f α t = f t / (pastCdf f t) ^ (1 - α) := rfl

/-- Mean inactivity time $m^*(t) = \frac{1}{F(t)} \int_0^t F(x)\,\mathrm{d}x$
(`main.tex` Eq. (1.2)). -/
noncomputable def meanInactivityTime (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..t, pastCdf f x) / pastCdf f t

/-- Definitional expansion of `meanInactivityTime`. -/
theorem meanInactivityTime_def (f : ℝ → ℝ) (t : ℝ) :
    meanInactivityTime f t = (∫ x in (0 : ℝ)..t, pastCdf f x) / pastCdf f t := rfl

/-- Evaluation lemma for `meanInactivityTime`. -/
@[simp, grind =]
theorem meanInactivityTime_apply (f : ℝ → ℝ) (t : ℝ) :
    meanInactivityTime f t = (∫ x in (0 : ℝ)..t, pastCdf f x) / pastCdf f t := rfl

/-- Variance inactivity time
$(\sigma^2(t))^* = \frac{2}{F(t)} \int_0^t \mathrm{d}y \int_0^y F(x)\,\mathrm{d}x - (m^*(t))^2$
(`main.tex` Section 3). -/
noncomputable def varInactivityTime (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 / pastCdf f t) * (∫ y in (0 : ℝ)..t, ∫ x in (0 : ℝ)..y, pastCdf f x) -
    (meanInactivityTime f t) ^ 2

/-- Definitional expansion of `varInactivityTime`. -/
theorem varInactivityTime_def (f : ℝ → ℝ) (t : ℝ) :
    varInactivityTime f t =
      (2 / pastCdf f t) * (∫ y in (0 : ℝ)..t, ∫ x in (0 : ℝ)..y, pastCdf f x) -
        (meanInactivityTime f t) ^ 2 := rfl

/-- Evaluation lemma for `varInactivityTime`. -/
@[simp, grind =]
theorem varInactivityTime_apply (f : ℝ → ℝ) (t : ℝ) :
    varInactivityTime f t =
      (2 / pastCdf f t) * (∫ y in (0 : ℝ)..t, ∫ x in (0 : ℝ)..y, pastCdf f x) -
        (meanInactivityTime f t) ^ 2 := rfl

end CoreDefinitions

/-! ### 2. Canonical carrier bridge properties -/

section CarrierBridge

/-- `lifetimeMeasure f` is a probability measure whenever `f` is a Lebesgue probability density. -/
theorem isProbabilityMeasure_lifetimeMeasure {f : ℝ → ℝ}
    (hf : InformationTheory.IsProbabilityDensity f) : IsProbabilityMeasure (lifetimeMeasure f) :=
  hf.isProbabilityMeasure_withDensity

/-- `lifetimeMeasure f` assigns zero mass to any singleton `{x}`. -/
theorem lifetimeMeasure_singleton (f : ℝ → ℝ) (x : ℝ) : lifetimeMeasure f {x} = 0 := by
  rw [lifetimeMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    setLIntegral_measure_zero _ _ (by simp)]

/-- `lifetimeMeasure f` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassLifetimeMeasure (f : ℝ → ℝ) :
    NullSingletonClass (lifetimeMeasure f) :=
  ⟨fun x ↦ lifetimeMeasure_singleton f x⟩

/-- When `f` vanishes on `(-∞, 0]`, `lifetimeMeasure f` assigns zero mass to `(-∞, 0]`. -/
theorem lifetimeMeasure_Iic_zero_eq_zero {f : ℝ → ℝ} (hf0 : ∀ x ≤ 0, f x = 0) :
    lifetimeMeasure f (Set.Iic 0) = 0 := by
  rw [lifetimeMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic
      (fun x hx ↦ by simp [hf0 x hx] :
        Set.EqOn (fun x ↦ ENNReal.ofReal (f x)) (fun _ ↦ (0 : ℝ≥0∞)) (Set.Iic 0)),
    lintegral_zero]

/-- When `f` vanishes on `(-∞, 0]`, `lifetimeMeasure f` assigns zero mass to `(-∞, 0)`. -/
theorem lifetimeMeasure_Iio_zero_eq_zero {f : ℝ → ℝ} (hf0 : ∀ x ≤ 0, f x = 0) :
    lifetimeMeasure f (Set.Iio 0) = 0 :=
  measure_mono_null Set.Iio_subset_Iic_self (lifetimeMeasure_Iic_zero_eq_zero hf0)

/-- At `t = 0`, `pastCdf f 0` vanishes. -/
theorem pastCdf_zero (f : ℝ → ℝ) : pastCdf f 0 = 0 := by
  simp

/-- When `f` vanishes on `(-∞, 0]`, `pastCdf f t = 0` for every `t ≤ 0`. -/
theorem pastCdf_eq_zero_of_nonpos {f : ℝ → ℝ} (hf0 : ∀ x ≤ 0, f x = 0) {t : ℝ} (ht : t ≤ 0) :
    pastCdf f t = 0 := by
  rw [pastCdf_def, intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht,
    setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ hf0 x hx.2, integral_zero, neg_zero]

/-- `pastCdf f t + pastSurvival f t = 1` for all `t : ℝ`. -/
theorem pastCdf_add_pastSurvival (f : ℝ → ℝ) (t : ℝ) : pastCdf f t + pastSurvival f t = 1 := by
  rw [pastSurvival_def, add_sub_cancel]

/-- `1 - pastSurvival f t = pastCdf f t` for all `t : ℝ`. -/
theorem one_sub_pastSurvival (f : ℝ → ℝ) (t : ℝ) : 1 - pastSurvival f t = pastCdf f t := by
  rw [pastSurvival_def, sub_sub_cancel]

/-- Bridge between `ProbabilityTheory.cdf (lifetimeMeasure f) t` and `pastCdf f t` for `0 ≤ t`. -/
theorem cdf_lifetimeMeasure_eq_pastCdf {f : ℝ → ℝ}
    (hf : InformationTheory.IsProbabilityDensity f) (hf0 : ∀ x ≤ 0, f x = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.cdf (lifetimeMeasure f) t = pastCdf f t := by
  have _ : IsProbabilityMeasure (lifetimeMeasure f) := isProbabilityMeasure_lifetimeMeasure hf
  rw [ProbabilityTheory.cdf_eq_real, pastCdf_def, intervalIntegral.integral_of_le ht]
  have hunion : Set.Iic t = Set.Iic 0 ∪ Set.Ioc 0 t := (Set.Iic_union_Ioc_eq_Iic ht).symm
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 t) := Set.Iic_disjoint_Ioc le_rfl
  rw [hunion, measureReal_union hdisj measurableSet_Ioc,
    measureReal_def, lifetimeMeasure_Iic_zero_eq_zero hf0, ENNReal.toReal_zero, zero_add]
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) (volume.restrict (Set.Ioc 0 t)) :=
    hf.integrable.restrict.1.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ x ∂volume, x ∈ Set.Ioc 0 t → ENNReal.ofReal (f x) < ∞ :=
    ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top
  have hnull : NullMeasurableSet (Set.Ioc 0 t) volume := measurableSet_Ioc.nullMeasurableSet
  rw [lifetimeMeasure_def, withDensity_real_apply_eq_integral hmeas hlt hnull]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  exact ENNReal.toReal_ofReal (hf.nonneg x)

/-- Bridge between `ProbabilityTheory.cdf (lifetimeMeasure f) t` and `pastCdf f t` for all `t`. -/
theorem cdf_lifetimeMeasure_eq_pastCdf_all {f : ℝ → ℝ}
    (hf : InformationTheory.IsProbabilityDensity f) (hf0 : ∀ x ≤ 0, f x = 0) (t : ℝ) :
    ProbabilityTheory.cdf (lifetimeMeasure f) t = pastCdf f t := by
  by_cases ht : 0 ≤ t
  · exact cdf_lifetimeMeasure_eq_pastCdf hf hf0 ht
  · push Not at ht
    have _ : IsProbabilityMeasure (lifetimeMeasure f) := isProbabilityMeasure_lifetimeMeasure hf
    rw [pastCdf_eq_zero_of_nonpos hf0 ht.le, ProbabilityTheory.cdf_eq_real, measureReal_def]
    have hsub : Set.Iic t ⊆ Set.Iic 0 := Set.Iic_subset_Iic.mpr ht.le
    rw [measure_mono_null hsub (lifetimeMeasure_Iic_zero_eq_zero hf0), ENNReal.toReal_zero]

/-- Bridge between `ProbabilityTheory.survivalFun (lifetimeMeasure f) t` and
`pastSurvival f t` for `0 ≤ t`. -/
theorem survivalFun_lifetimeMeasure_eq_pastSurvival {f : ℝ → ℝ}
    (hf : InformationTheory.IsProbabilityDensity f) (hf0 : ∀ x ≤ 0, f x = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.survivalFun (lifetimeMeasure f) t = pastSurvival f t := by
  rw [ProbabilityTheory.survivalFun_def, cdf_lifetimeMeasure_eq_pastCdf hf hf0 ht,
    pastSurvival_def]

/-- `pastCdf f t` is everywhere nonnegative for a density `f` supported on `(0, ∞)`. -/
theorem pastCdf_nonneg {f : ℝ → ℝ} (hf : InformationTheory.IsProbabilityDensity f)
    (hf0 : ∀ x ≤ 0, f x = 0) (t : ℝ) : 0 ≤ pastCdf f t := by
  rw [← cdf_lifetimeMeasure_eq_pastCdf_all hf hf0 t]
  exact ProbabilityTheory.cdf_nonneg (lifetimeMeasure f) t

/-- `pastCdf f t` is everywhere bounded above by `1` for a density `f` supported on `(0, ∞)`. -/
theorem pastCdf_le_one {f : ℝ → ℝ} (hf : InformationTheory.IsProbabilityDensity f)
    (hf0 : ∀ x ≤ 0, f x = 0) (t : ℝ) : pastCdf f t ≤ 1 := by
  rw [← cdf_lifetimeMeasure_eq_pastCdf_all hf hf0 t]
  exact ProbabilityTheory.cdf_le_one (lifetimeMeasure f) t

/-- `pastCdf f` is monotone on `ℝ` for a density `f` supported on `(0, ∞)`. -/
theorem monotone_pastCdf {f : ℝ → ℝ} (hf : InformationTheory.IsProbabilityDensity f)
    (hf0 : ∀ x ≤ 0, f x = 0) : Monotone (pastCdf f) := by
  intro a b hab
  rw [← cdf_lifetimeMeasure_eq_pastCdf_all hf hf0 a, ← cdf_lifetimeMeasure_eq_pastCdf_all hf hf0 b]
  exact ProbabilityTheory.monotone_cdf (lifetimeMeasure f) hab

/-- `pastCdf f` is monotone on any subset `s : Set ℝ` for a density `f` supported on `(0, ∞)`. -/
theorem monotoneOn_pastCdf {f : ℝ → ℝ} (hf : InformationTheory.IsProbabilityDensity f)
    (hf0 : ∀ x ≤ 0, f x = 0) (s : Set ℝ) : MonotoneOn (pastCdf f) s :=
  (monotone_pastCdf hf hf0).monotoneOn s

/-- `pastCdf f` is continuous on `ℝ` for a density `f` supported on `(0, ∞)`. -/
theorem continuous_pastCdf {f : ℝ → ℝ} (hf : InformationTheory.IsProbabilityDensity f)
    (hf0 : ∀ x ≤ 0, f x = 0) : Continuous (pastCdf f) := by
  have _ : IsProbabilityMeasure (lifetimeMeasure f) := isProbabilityMeasure_lifetimeMeasure hf
  have heq : pastCdf f = (ProbabilityTheory.cdf (lifetimeMeasure f) : ℝ → ℝ) :=
    funext fun t ↦ (cdf_lifetimeMeasure_eq_pastCdf_all hf hf0 t).symm
  rw [heq]
  exact Measure.continuous_cdf_of_noAtoms (lifetimeMeasure f)

/-- `pastCdf f t → 1` as `t → +∞` for a density `f` supported on `(0, ∞)`. -/
theorem tendsto_pastCdf_atTop {f : ℝ → ℝ} (hf : InformationTheory.IsProbabilityDensity f)
    (hf0 : ∀ x ≤ 0, f x = 0) : Tendsto (pastCdf f) atTop (𝓝 1) := by
  have heq : pastCdf f = (ProbabilityTheory.cdf (lifetimeMeasure f) : ℝ → ℝ) :=
    funext fun t ↦ (cdf_lifetimeMeasure_eq_pastCdf_all hf hf0 t).symm
  rw [heq]
  exact ProbabilityTheory.tendsto_cdf_atTop (lifetimeMeasure f)

end CarrierBridge

/-! ### 3. Equivalent representations and basic properties -/

section Representations

/-- At $\alpha = 0$, the generalized reversed hazard rate reduces to the reversed hazard rate:
$q_0(t) = q(t)$ (`main.tex` L251). -/
theorem genRevHazardRate_zero (f : ℝ → ℝ) (t : ℝ) :
    genRevHazardRate f 0 t = revHazardRate f t := by
  rw [genRevHazardRate_def, revHazardRate_def, sub_zero, Real.rpow_one]

/-- Past entropy equals the differential entropy of the inactivity time:
$H(X_{(t)}) = H({}_t X)$ (`main.tex` L75). -/
theorem pastEntropy_eq_inactivityEntropy (f : ℝ → ℝ) (t : ℝ) :
    -∫ x in (0 : ℝ)..t, inactivityPdf f t x * Real.log (inactivityPdf f t x) = pastEntropy f t := by
  rw [pastEntropy_def]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left
    (fun y ↦ (f y / pastCdf f t) * Real.log (f y / pastCdf f t)) t (a := 0) (b := t)
  simpa [inactivityPdf_def] using h

/-- Past varentropy equals the varentropy of the inactivity time:
$V(X_{(t)}) = V({}_t X)$ (`main.tex` L148). -/
theorem pastVarentropy_eq_inactivityVarentropy (f : ℝ → ℝ) (t : ℝ) :
    (∫ x in (0 : ℝ)..t, inactivityPdf f t x * (Real.log (inactivityPdf f t x)) ^ 2) -
      (-∫ x in (0 : ℝ)..t, inactivityPdf f t x * Real.log (inactivityPdf f t x)) ^ 2 =
      pastVarentropy f t := by
  rw [pastEntropy_eq_inactivityEntropy, pastVarentropy_def]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left
    (fun y ↦ (f y / pastCdf f t) * (Real.log (f y / pastCdf f t)) ^ 2) t (a := 0) (b := t)
  simpa [inactivityPdf_def] using h

/-- Representation of past entropy via cumulative reversed hazard rate (`main.tex` Eq. (1.5)):
$H({}_t X) = -\Lambda^*(t) - \frac{1}{F(t)} \int_0^t f(x) \log f(x)\,\mathrm{d}x$. -/
theorem pastEntropy_eq_neg_cumRevHazard_sub {f : ℝ → ℝ} {t : ℝ}
    (hF : 0 < pastCdf f t) (hf_nn : ∀ x ∈ Set.uIcc 0 t, 0 ≤ f x)
    (hf_int : IntervalIntegrable f volume 0 t)
    (hlog : IntervalIntegrable (fun x ↦ f x * Real.log (f x)) volume 0 t) :
    pastEntropy f t =
      -cumRevHazardRate f t - (∫ x in (0 : ℝ)..t, f x * Real.log (f x)) / pastCdf f t := by
  have hcongr : Set.EqOn
      (fun x ↦ (f x / pastCdf f t) * Real.log (f x / pastCdf f t))
      (fun x ↦ (f x * Real.log (f x) - Real.log (pastCdf f t) * f x) / pastCdf f t)
      (Set.uIcc 0 t) := by
    intro x hx
    dsimp only
    rcases (hf_nn x hx).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.log_div hpos.ne' hF.ne']
      ring
  rw [pastEntropy_def, cumRevHazardRate_def, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_div, intervalIntegral.integral_sub hlog (hf_int.const_mul _),
    intervalIntegral.integral_const_mul, show ∫ x in (0 : ℝ)..t, f x = pastCdf f t from rfl,
    sub_div, mul_div_cancel_right₀ _ hF.ne']
  ring

/-- Representation of past entropy via reversed hazard rate (`main.tex` Eq. (1.6)):
$H({}_t X) = 1 - \frac{1}{F(t)} \int_0^t f(x) \log q(x)\,\mathrm{d}x$. -/
theorem pastEntropy_eq_one_sub_integral_log_revHazard {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf_cont : ContinuousOn f (Set.Icc 0 t))
    (hf_nn : ∀ x ∈ Set.Icc 0 t, 0 ≤ f x) (hF_pos : ∀ x ∈ Set.Ioc 0 t, 0 < pastCdf f x) :
    pastEntropy f t =
      1 - (∫ x in (0 : ℝ)..t, f x * Real.log (revHazardRate f x)) / pastCdf f t := by
  have hF_t : 0 < pastCdf f t := hF_pos t ⟨ht, le_rfl⟩
  have hf_int : IntervalIntegrable f volume 0 t := hf_cont.intervalIntegrable_of_Icc ht.le
  have hlog_cont : ContinuousOn (fun x ↦ f x * Real.log (f x)) (Set.Icc 0 t) :=
    Real.continuous_mul_log.comp_continuousOn hf_cont
  have hlog_int : IntervalIntegrable (fun x ↦ f x * Real.log (f x)) volume 0 t :=
    hlog_cont.intervalIntegrable_of_Icc ht.le
  have hF_cont : ContinuousOn (pastCdf f) (Set.Icc 0 t) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [Set.uIcc_of_le ht.le]; exact hf_cont.integrableOn_Icc)
    rwa [Set.uIcc_of_le ht.le] at h1
  let G : ℝ → ℝ := fun x ↦ pastCdf f x * Real.log (pastCdf f x) - pastCdf f x
  have hG_cont : ContinuousOn G (Set.Icc 0 t) :=
    (Real.continuous_mul_log.comp_continuousOn hF_cont).sub hF_cont
  have hG_deriv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt G (f x * Real.log (pastCdf f x)) x := by
    intro x hx
    have hFx : 0 < pastCdf f x := hF_pos x ⟨hx.1, hx.2.le⟩
    have hf_nhds : ContinuousAt f x := hf_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hF_deriv : HasDerivAt (pastCdf f) (f x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hf_int.mono_set (by
          rw [Set.uIcc_of_le ht.le, Set.uIcc_of_le hx.1.le]
          exact Set.Icc_subset_Icc_right hx.2.le))
        ((hf_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
        hf_nhds
    have h1 := hF_deriv.mul (hF_deriv.log hFx.ne')
    have h2 := h1.sub hF_deriv
    convert h2 using 1
    field_simp [hFx.ne']
    ring
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
  have hF_mono : MonotoneOn (pastCdf f) (Set.Icc 0 t) := by
    intro a ha b hb hab
    rw [pastCdf_def, pastCdf_def]
    conv_rhs =>
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
        (hf_int.mono_set (by
          rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le ht.le]
          exact Set.Icc_subset_Icc_right ha.2))
        (hf_int.mono_set (by
          rw [Set.uIcc_of_le hab, Set.uIcc_of_le ht.le]
          exact Set.Icc_subset_Icc ha.1 hb.2))]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hab
      fun x hx ↦ hf_nn x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩]
  have hlogF_int : IntervalIntegrable (fun x ↦ f x * Real.log (pastCdf f x)) volume 0 t := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr ?_
    let l : Filter (Set.Ioo (0 : ℝ) t) := Filter.comap Subtype.val (𝓝[>] (0 : ℝ))
    have hl_ne : l.NeBot := Filter.comap_neBot_iff.mpr fun s hs ↦ by
      obtain ⟨u, hu_open, hx0_u, hu_sub⟩ := mem_nhdsWithin.mp hs
      have hmem : Set.Ioo (0 : ℝ) t ∩ u ∈ 𝓝[>] (0 : ℝ) :=
        Filter.inter_mem (Ioo_mem_nhdsGT ht) (nhdsWithin_le_nhds (hu_open.mem_nhds hx0_u))
      obtain ⟨x, hx1, hx2⟩ := Filter.nonempty_of_mem hmem
      exact ⟨⟨x, hx1⟩, hu_sub ⟨hx2, hx1.1⟩⟩
    have hl_cg : l.IsCountablyGenerated := inferInstance
    refine MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded
      (l := l) (a := fun i ↦ i.1) (b := fun _ ↦ t)
      (I := 2 * |Real.log (pastCdf f t)| * pastCdf f t + 2 * B) ?_
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp Filter.tendsto_comap)
      tendsto_const_nhds ?_
    · intro i
      have hcont_i : ContinuousOn (fun x ↦ f x * Real.log (pastCdf f x)) (Set.Icc i.1 t) :=
        (hf_cont.mono (Set.Icc_subset_Icc_left i.2.1.le)).mul
          ((hF_cont.mono (Set.Icc_subset_Icc_left i.2.1.le)).log fun x hx ↦
            (hF_pos x ⟨i.2.1.trans_le hx.1, hx.2⟩).ne')
      exact (hcont_i.intervalIntegrable_of_Icc i.2.2.le).1
    · filter_upwards with i
      have hcont_i : ContinuousOn (fun x ↦ f x * Real.log (pastCdf f x)) (Set.Icc i.1 t) :=
        (hf_cont.mono (Set.Icc_subset_Icc_left i.2.1.le)).mul
          ((hF_cont.mono (Set.Icc_subset_Icc_left i.2.1.le)).log fun x hx ↦
            (hF_pos x ⟨i.2.1.trans_le hx.1, hx.2⟩).ne')
      have hint_i : IntervalIntegrable (fun x ↦ f x * Real.log (pastCdf f x)) volume i.1 t :=
        hcont_i.intervalIntegrable_of_Icc i.2.2.le
      have hftc_i : ∫ x in i.1..t, f x * Real.log (pastCdf f x) = G t - G i.1 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto i.2.2
          (fun x hx ↦ hG_deriv x ⟨i.2.1.trans hx.1, hx.2⟩) hint_i
          ((hG_cont.continuousWithinAt ⟨i.2.1.le, i.2.2.le⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Icc_mem_nhdsGT i.2.2)
              (Set.Icc_subset_Icc_left i.2.1.le)))
          ((hG_cont.continuousWithinAt (right_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsLT ht))
      have hpt : Set.EqOn (fun x ↦ ‖f x * Real.log (pastCdf f x)‖)
          (fun x ↦ f x * |Real.log (pastCdf f x)|) (Set.Ioc i.1 t) := by
        intro x hx
        dsimp only
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hf_nn x ⟨i.2.1.le.trans hx.1.le, hx.2⟩)]
      have hle_pt : ∀ x ∈ Set.Ioc i.1 t,
          f x * |Real.log (pastCdf f x)| ≤
            2 * |Real.log (pastCdf f t)| * f x - f x * Real.log (pastCdf f x) := by
        intro x hx
        have hfx : 0 ≤ f x := hf_nn x ⟨i.2.1.le.trans hx.1.le, hx.2⟩
        have hlog_le : Real.log (pastCdf f x) ≤ |Real.log (pastCdf f t)| :=
          (Real.log_le_log (hF_pos x ⟨i.2.1.trans hx.1, hx.2⟩)
            (hF_mono ⟨i.2.1.le.trans hx.1.le, hx.2⟩ (right_mem_Icc.mpr ht.le) hx.2)).trans
            (le_abs_self _)
        have habs_le : |Real.log (pastCdf f x)| ≤
            2 * |Real.log (pastCdf f t)| - Real.log (pastCdf f x) := by
          rcases le_or_gt 0 (Real.log (pastCdf f x)) with h0 | hneg
          · rw [abs_of_nonneg h0]; linarith
          · rw [abs_of_neg hneg]; linarith [abs_nonneg (Real.log (pastCdf f t))]
        calc f x * |Real.log (pastCdf f x)|
            ≤ f x * (2 * |Real.log (pastCdf f t)| - Real.log (pastCdf f x)) :=
              mul_le_mul_of_nonneg_left habs_le hfx
          _ = 2 * |Real.log (pastCdf f t)| * f x - f x * Real.log (pastCdf f x) := by ring
      have hmono := setIntegral_mono_on
        ((hcont_i.norm.intervalIntegrable_of_Icc i.2.2.le).1)
        (((hf_int.mono_set (by
          rw [Set.uIcc_of_le i.2.2.le, Set.uIcc_of_le ht.le]
          exact Set.Icc_subset_Icc_left i.2.1.le)).const_mul _).sub hint_i).1
        measurableSet_Ioc fun x hx ↦ (hpt hx).trans_le (hle_pt x hx)
      refine hmono.trans ?_
      rw [← intervalIntegral.integral_of_le i.2.2.le,
        intervalIntegral.integral_sub
          ((hf_int.mono_set (by
            rw [Set.uIcc_of_le i.2.2.le, Set.uIcc_of_le ht.le]
            exact Set.Icc_subset_Icc_left i.2.1.le)).const_mul _) hint_i,
        intervalIntegral.integral_const_mul, hftc_i]
      have hfi_le : ∫ x in i.1..t, f x ≤ pastCdf f t := by
        rw [pastCdf_def]
        conv_rhs =>
          rw [← intervalIntegral.integral_add_adjacent_intervals (b := i.1)
            (hf_int.mono_set (by
              rw [Set.uIcc_of_le i.2.1.le, Set.uIcc_of_le ht.le]
              exact Set.Icc_subset_Icc_right i.2.2.le))
            (hf_int.mono_set (by
              rw [Set.uIcc_of_le i.2.2.le, Set.uIcc_of_le ht.le]
              exact Set.Icc_subset_Icc_left i.2.1.le))]
        linarith [intervalIntegral.integral_nonneg (μ := volume) i.2.1.le
          fun x hx ↦ hf_nn x ⟨hx.1, hx.2.trans i.2.2.le⟩]
      have hGt : |G t| ≤ B := by
        simpa [Real.norm_eq_abs] using hB t (right_mem_Icc.mpr ht.le)
      have hGi : |G i.1| ≤ B := by
        simpa [Real.norm_eq_abs] using hB i.1 ⟨i.2.1.le, i.2.2.le⟩
      have hG_diff : -(G t - G i.1) ≤ 2 * B := by
        have h1 := neg_le_abs (G t - G i.1)
        have h2 : |G t - G i.1| ≤ |G t| + |G i.1| := abs_sub _ _
        linarith
      nlinarith [abs_nonneg (Real.log (pastCdf f t))]
  have hftc : ∫ x in (0 : ℝ)..t, f x * Real.log (pastCdf f x) =
      pastCdf f t * Real.log (pastCdf f t) - pastCdf f t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht hG_deriv hlogF_int
      ((hG_cont.continuousWithinAt (left_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT ht))
      ((hG_cont.continuousWithinAt (right_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLT ht))
    simpa [G, pastCdf_zero] using h
  have hcongr : Set.EqOn
      (fun x ↦ f x * Real.log (revHazardRate f x))
      (fun x ↦ f x * Real.log (f x) - f x * Real.log (pastCdf f x))
      (Set.Ioc 0 t) := by
    intro x hx
    dsimp only
    rcases (hf_nn x ⟨hx.1.le, hx.2⟩).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [revHazardRate_def, Real.log_div hpos.ne' (hF_pos x hx).ne', mul_sub]
  rw [pastEntropy_eq_neg_cumRevHazard_sub hF_t
      (fun x hx ↦ hf_nn x (by rwa [Set.uIcc_of_le ht.le] at hx))
      hf_int hlog_int,
    cumRevHazardRate_def]
  conv_rhs =>
    rw [intervalIntegral.integral_of_le ht.le,
      setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le ht.le]
  rw [intervalIntegral.integral_sub hlog_int hlogF_int, hftc, sub_div,
    sub_div, mul_div_cancel_left₀ _ hF_t.ne', div_self hF_t.ne']
  ring

/-- Representation of past varentropy via second log-density integral (`main.tex` Eq. (2.4)):
$V({}_t X) = \frac{1}{F(t)} \int_0^t f(x) (\log f(x))^2\,\mathrm{d}x
  - (\Lambda^*(t) + H({}_t X))^2$. -/
theorem pastVarentropy_eq_sub_sq {f : ℝ → ℝ} {t : ℝ}
    (hF : 0 < pastCdf f t) (hf_nn : ∀ x ∈ Set.uIcc 0 t, 0 ≤ f x)
    (hf_int : IntervalIntegrable f volume 0 t)
    (hlog1 : IntervalIntegrable (fun x ↦ f x * Real.log (f x)) volume 0 t)
    (hlog2 : IntervalIntegrable (fun x ↦ f x * (Real.log (f x)) ^ 2) volume 0 t) :
    pastVarentropy f t =
      (∫ x in (0 : ℝ)..t, f x * (Real.log (f x)) ^ 2) / pastCdf f t -
        (cumRevHazardRate f t + pastEntropy f t) ^ 2 := by
  have hcongr : Set.EqOn
      (fun x ↦ (f x / pastCdf f t) * (Real.log (f x / pastCdf f t)) ^ 2)
      (fun x ↦ (f x * (Real.log (f x)) ^ 2 -
        2 * Real.log (pastCdf f t) * (f x * Real.log (f x)) +
        (Real.log (pastCdf f t)) ^ 2 * f x) / pastCdf f t)
      (Set.uIcc 0 t) := by
    intro x hx
    dsimp only
    rcases (hf_nn x hx).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.log_div hpos.ne' hF.ne']
      ring
  have hint12 : IntervalIntegrable
      (fun x ↦ f x * (Real.log (f x)) ^ 2 - 2 * Real.log (pastCdf f t) * (f x * Real.log (f x)))
      volume 0 t := hlog2.sub (hlog1.const_mul _)
  rw [pastVarentropy_def, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_div, intervalIntegral.integral_add hint12 (hf_int.const_mul _),
    intervalIntegral.integral_sub hlog2 (hlog1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show ∫ x in (0 : ℝ)..t, f x = pastCdf f t from rfl,
    add_div, sub_div, mul_div_cancel_right₀ _ hF.ne']
  have hent := pastEntropy_eq_neg_cumRevHazard_sub hF hf_nn hf_int hlog1
  rw [cumRevHazardRate_def] at hent ⊢
  linear_combination (-2 * Real.log (pastCdf f t)) * hent

/-- Nonnegativity of past varentropy: $0 \le V({}_t X)$. -/
theorem pastVarentropy_nonneg {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hF : 0 < pastCdf f t) (hf_nn : ∀ x ∈ Set.Icc 0 t, 0 ≤ f x)
    (hf_int : IntervalIntegrable f volume 0 t)
    (hlog1 : IntervalIntegrable (fun x ↦ (f x / pastCdf f t) * Real.log (f x / pastCdf f t))
      volume 0 t)
    (hlog2 : IntervalIntegrable (fun x ↦ (f x / pastCdf f t) * (Real.log (f x / pastCdf f t)) ^ 2)
      volume 0 t) :
    0 ≤ pastVarentropy f t := by
  set m := pastEntropy f t
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..t,
      (f x / pastCdf f t) * (Real.log (f x / pastCdf f t) + m) ^ 2 := by
    refine intervalIntegral.integral_nonneg ht fun x hx ↦ ?_
    exact mul_nonneg (div_nonneg (hf_nn x hx) hF.le) (sq_nonneg _)
  have hexp : (fun x ↦ (f x / pastCdf f t) * (Real.log (f x / pastCdf f t) + m) ^ 2) =
      fun x ↦ ((f x / pastCdf f t) * (Real.log (f x / pastCdf f t)) ^ 2 +
        2 * m * ((f x / pastCdf f t) * Real.log (f x / pastCdf f t))) +
        (m ^ 2 / pastCdf f t) * f x := by
    ext x
    ring
  have hint12 : IntervalIntegrable
      (fun x ↦ (f x / pastCdf f t) * (Real.log (f x / pastCdf f t)) ^ 2 +
        2 * m * ((f x / pastCdf f t) * Real.log (f x / pastCdf f t))) volume 0 t :=
    hlog2.add (hlog1.const_mul _)
  rw [hexp, intervalIntegral.integral_add hint12 (hf_int.const_mul _),
    intervalIntegral.integral_add hlog2 (hlog1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show ∫ x in (0 : ℝ)..t, f x = pastCdf f t from rfl, div_mul_cancel₀ _ hF.ne'] at hnonneg
  have hm_eq : ∫ x in (0 : ℝ)..t, (f x / pastCdf f t) * Real.log (f x / pastCdf f t) = -m := by
    dsimp only [m]
    rw [pastEntropy_def, neg_neg]
  rw [hm_eq] at hnonneg
  rw [pastVarentropy_def]
  dsimp only [m] at hnonneg
  linarith

/-- Mean inactivity time in shifted-CDF form (`main.tex` Eq. (1.2), middle expression):
$m^*(t) = \frac{1}{F(t)} \int_0^t F(t - x)\,\mathrm{d}x$. -/
theorem meanInactivityTime_eq_div_integral_sub (f : ℝ → ℝ) (t : ℝ) :
    meanInactivityTime f t = (∫ x in (0 : ℝ)..t, pastCdf f (t - x)) / pastCdf f t := by
  rw [meanInactivityTime_def]
  congr 1
  simpa using (intervalIntegral.integral_comp_sub_left (pastCdf f) t (a := 0) (b := t)).symm

/-- Fubini identity $\int_0^t F(x)\,\mathrm{d}x = \int_0^t (t - x) f(x)\,\mathrm{d}x$
for `0 ≤ t`. -/
theorem integral_pastCdf_eq_integral_sub_mul {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hf_int : IntervalIntegrable f volume 0 t) :
    ∫ x in (0 : ℝ)..t, pastCdf f x = ∫ x in (0 : ℝ)..t, (t - x) * f x := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  have hf_on : IntegrableOn f (Set.Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hf_int
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ f p.2) (μ.prod μ) :=
    hf_on.comp_snd μ
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hind_int : Integrable (Function.uncurry fun x u ↦
      (S.indicator fun p : ℝ × ℝ ↦ f p.2) (x, u)) (μ.prod μ) :=
    hprod_int.indicator hS_meas
  have hswap := MeasureTheory.integral_integral_swap hind_int
  have hlhs : ∫ x in Set.Ioc 0 t, pastCdf f x =
      ∫ x, ∫ u, (S.indicator fun p : ℝ × ℝ ↦ f p.2) (x, u) ∂μ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [pastCdf_def, intervalIntegral.integral_of_le hx.1.le]
    have hsplit : Set.Ioc 0 x = Set.Ioc 0 t ∩ Set.Iic x := by
      ext u
      simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hx.2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hsplit, ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    simp [S, Set.indicator]
  have hrhs : ∫ u, ∫ x, (S.indicator fun p : ℝ × ℝ ↦ f p.2) (x, u) ∂μ ∂μ =
      ∫ u in Set.Ioc 0 t, (t - u) * f u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hinner : (fun x ↦ (S.indicator fun p : ℝ × ℝ ↦ f p.2) (x, u)) =
        (Set.Ici u).indicator (fun _ ↦ f u) := by
      ext x
      simp [S, Set.indicator]
    rw [hinner, integral_indicator measurableSet_Ici]
    have hinter : Set.Ioc 0 t ∩ Set.Ici u = Set.Icc u t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hu.1.trans_le h1, h2⟩, h1⟩⟩
    rw [Measure.restrict_restrict measurableSet_Ici, Set.inter_comm, hinter,
      setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2),
      smul_eq_mul]
  rw [hlhs, hswap, hrhs]

/-- Mean inactivity time as expectation of the inactivity time (`main.tex` Eq. (1.2)):
$m^*(t) = \frac{1}{F(t)} \int_0^t (t - x) f(x)\,\mathrm{d}x$. -/
theorem meanInactivityTime_eq_inactivity_expectation {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hf_int : IntervalIntegrable f volume 0 t) :
    meanInactivityTime f t = (∫ x in (0 : ℝ)..t, (t - x) * f x) / pastCdf f t := by
  rw [meanInactivityTime_def, integral_pastCdf_eq_integral_sub_mul ht hf_int]

/-- Iterated integral identity
$2 \int_0^t \left(\int_0^y F(x)\,\mathrm{d}x\right) \mathrm{d}y
  = \int_0^t (t - x)^2 f(x)\,\mathrm{d}x$ for `0 ≤ t`. -/
theorem two_mul_integral_integral_pastCdf {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hf_int : IntervalIntegrable f volume 0 t) :
    2 * (∫ y in (0 : ℝ)..t, ∫ x in (0 : ℝ)..y, pastCdf f x) =
      ∫ x in (0 : ℝ)..t, (t - x) ^ 2 * f x := by
  have hF_int : IntervalIntegrable (pastCdf f) volume 0 t := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [Set.uIcc_of_le ht]; exact hf_int.1.congr_set_ae Ioc_ae_eq_Icc.symm)
    exact h1.intervalIntegrable
  have hstep1 : ∫ y in (0 : ℝ)..t, ∫ x in (0 : ℝ)..y, pastCdf f x =
      ∫ y in (0 : ℝ)..t, (t - y) * pastCdf f y :=
    integral_pastCdf_eq_integral_sub_mul ht hF_int
  rw [hstep1, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  have hf_on : IntegrableOn f (Set.Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hf_int
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (t - p.1) * f p.2) (μ.prod μ) := by
    have h1 : Integrable (fun p : ℝ × ℝ ↦ t - p.1) (μ.prod μ) :=
      (((continuous_const.sub continuous_id).integrableOn_Ioc).comp_fst μ)
    have h2 : Integrable (fun p : ℝ × ℝ ↦ f p.2) (μ.prod μ) := hf_on.comp_snd μ
    have hbd : ∀ᵐ p ∂(μ.prod μ), ‖t - p.1‖ ≤ t := by
      have hprod_eq : μ.prod μ = (volume.prod volume).restrict (Set.Ioc 0 t ×ˢ Set.Ioc 0 t) :=
        Measure.prod_restrict (Set.Ioc 0 t) (Set.Ioc 0 t)
      rw [hprod_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hp.1.2)]
      linarith [hp.1.1]
    exact h2.bdd_mul h1.aestronglyMeasurable hbd
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hind_int : Integrable (Function.uncurry fun y x ↦
      (S.indicator fun p : ℝ × ℝ ↦ (t - p.1) * f p.2) (y, x)) (μ.prod μ) :=
    hprod_int.indicator hS_meas
  have hswap := MeasureTheory.integral_integral_swap hind_int
  have hlhs : ∫ y in Set.Ioc 0 t, (t - y) * pastCdf f y =
      ∫ y, ∫ x, (S.indicator fun p : ℝ × ℝ ↦ (t - p.1) * f p.2) (y, x) ∂μ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [pastCdf_def, intervalIntegral.integral_of_le hy.1.le, ← integral_const_mul]
    have hsplit : Set.Ioc 0 y = Set.Ioc 0 t ∩ Set.Iic y := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hy.2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hsplit, ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    simp [S, Set.indicator]
  have hrhs : ∫ x, ∫ y, (S.indicator fun p : ℝ × ℝ ↦ (t - p.1) * f p.2) (y, x) ∂μ ∂μ =
      ∫ x in Set.Ioc 0 t, ((t - x) ^ 2 / 2) * f x := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hinner : (fun y ↦ (S.indicator fun p : ℝ × ℝ ↦ (t - p.1) * f p.2) (y, x)) =
        (Set.Ici x).indicator (fun y ↦ (t - y) * f x) := by
      ext y
      simp [S, Set.indicator]
    rw [hinner, integral_indicator measurableSet_Ici]
    have hinter : Set.Ioc 0 t ∩ Set.Ici x = Set.Icc x t := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hx.1.trans_le h1, h2⟩, h1⟩⟩
    rw [Measure.restrict_restrict measurableSet_Ici, Set.inter_comm, hinter,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.2,
      intervalIntegral.integral_mul_const]
    congr 1
    have hderiv : ∀ y ∈ Set.uIcc x t,
        HasDerivAt (fun z ↦ -(t - z) ^ 2 / 2) (t - y) y := by
      intro y _
      have h1 : HasDerivAt (fun z ↦ t - z) (-1) y := (hasDerivAt_id y).const_sub t
      have h2 := h1.pow 2
      convert h2.neg.div_const 2 using 1
      ring
    have hint_ty : IntervalIntegrable (fun y ↦ t - y) volume x t :=
      (continuous_const.sub continuous_id).intervalIntegrable x t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ty]
    ring
  rw [hlhs, hswap, hrhs, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  ring

/-- Variance inactivity time as second central moment of the inactivity time (`main.tex` L374):
$(\sigma^2(t))^* = \int_0^t (x - m^*(t))^2 f_{(t)}(x)\,\mathrm{d}x$. -/
theorem varInactivityTime_eq_inactivity_variance {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hF : 0 < pastCdf f t) (hf_int : IntervalIntegrable f volume 0 t) :
    varInactivityTime f t =
      ∫ x in (0 : ℝ)..t, (x - meanInactivityTime f t) ^ 2 * inactivityPdf f t x := by
  set m := meanInactivityTime f t
  have hshift_f : IntervalIntegrable (fun x ↦ f (t - x)) volume 0 t := by
    simpa using (hf_int.comp_sub_left t).symm
  have hshift_xf : IntervalIntegrable (fun x ↦ x * f (t - x)) volume 0 t :=
    hshift_f.continuousOn_mul continuous_id.continuousOn
  have hshift_x2f : IntervalIntegrable (fun x ↦ x ^ 2 * f (t - x)) volume 0 t :=
    hshift_f.continuousOn_mul (continuous_id.pow 2).continuousOn
  have hexp : (fun x ↦ (x - m) ^ 2 * inactivityPdf f t x) =
      fun x ↦ ((1 / pastCdf f t) * (x ^ 2 * f (t - x)) -
        (2 * m / pastCdf f t) * (x * f (t - x))) + (m ^ 2 / pastCdf f t) * f (t - x) := by
    ext x
    rw [inactivityPdf_def]
    ring
  have hint12 : IntervalIntegrable
      (fun x ↦ (1 / pastCdf f t) * (x ^ 2 * f (t - x)) -
        (2 * m / pastCdf f t) * (x * f (t - x))) volume 0 t :=
    (hshift_x2f.const_mul _).sub (hshift_xf.const_mul _)
  rw [hexp, intervalIntegral.integral_add hint12 (hshift_f.const_mul _),
    intervalIntegral.integral_sub (hshift_x2f.const_mul _) (hshift_xf.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hi0 : ∫ x in (0 : ℝ)..t, f (t - x) = pastCdf f t := by
    have h := intervalIntegral.integral_comp_sub_left f t (a := 0) (b := t)
    simp only [sub_self, sub_zero] at h
    rw [h, pastCdf_def]
  have hi1 : (∫ x in (0 : ℝ)..t, x * f (t - x)) / pastCdf f t = m := by
    have h := intervalIntegral.integral_comp_sub_left (fun y ↦ (t - y) * f y) t (a := 0) (b := t)
    have hsub : (fun x ↦ (t - (t - x)) * f (t - x)) = fun x ↦ x * f (t - x) := by
      ext x; ring
    rw [hsub] at h
    simp only [sub_self, sub_zero] at h
    rw [h, ← meanInactivityTime_eq_inactivity_expectation ht hf_int]
  have hi2 : ∫ x in (0 : ℝ)..t, x ^ 2 * f (t - x) =
      2 * (∫ y in (0 : ℝ)..t, ∫ x in (0 : ℝ)..y, pastCdf f x) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun y ↦ (t - y) ^ 2 * f y) t (a := 0) (b := t)
    have hsub : (fun x ↦ (t - (t - x)) ^ 2 * f (t - x)) = fun x ↦ x ^ 2 * f (t - x) := by
      ext x; ring
    rw [hsub] at h
    simp only [sub_self, sub_zero] at h
    rw [h, ← two_mul_integral_integral_pastCdf ht hf_int]
  rw [hi0, hi2, div_mul_cancel₀ _ hF.ne', varInactivityTime_def]
  have hi1' : ∫ x in (0 : ℝ)..t, x * f (t - x) = m * pastCdf f t :=
    (div_eq_iff hF.ne').mp hi1
  rw [hi1']
  dsimp only [m]
  field_simp [hF.ne']
  ring

end Representations

end Papers.arxiv_2008_07423
