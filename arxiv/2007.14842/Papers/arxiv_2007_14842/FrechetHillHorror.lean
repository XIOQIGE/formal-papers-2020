module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlina K. Jordanova, Milan Stehlík,
   "Distribution sensitive estimators of the index of regular variation based on ratios of order
   statistics", arXiv:2007.14842v1, https://arxiv.org/abs/2007.14842, DOI:
   https://doi.org/10.1063/5.0033940. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_14842.BivariateDensity

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Independence.InfinitePi

/-!
# Fréchet and Hill-Horror Order-Statistic Tail-Index and Quantile Estimators

This module formalizes Sections 3 and 4 (Theorems 4, 5, and 6) of Pavlina K. Jordanova and
Milan Stehlík, *"Distribution sensitive estimators of the index of regular variation based on
ratios of order statistics"* (`arXiv:2007.14842v1`, AMiTaNS '20):

* `frechetScaledStatPDF` and `map_mul_frechetRatioStat` (Theorem 4(i)): exact finite-sample
  Lebesgue probability density function of `α * Q_{i,s}^{Fr*}` for i.i.d. `Fréchet(α, 0, 1)`
  observations (`i, s ≥ 2`);
* `tendsto_frechetRatioStat_ae` (Theorem 4(ii)): strong consistency `Q_{i,s}^{Fr*} → 1 / α` a.s.;
* `tendsto_frechetStarQuantileEstimator_ae` (Theorem 5): strong consistency of the extreme
  quantile estimator `(\hat{F}_{i,s,Fr}^←)^*(p) → F_X^←(p)` a.s.;
* `tendsto_hillHorrorRatioStat_ae` and `tendsto_hillHorrorStarQuantileEstimator_ae`
  (Theorem 6(i)–(ii)): strong consistency of `Q_{i,s}^{HH*}` and `(\hat{F}_{i,s,HH}^←)^*(p)`
  under `HH(α)`;
* `exists_frechet_iid_sample` and `exists_hillHorror_iid_sample`: canonical product-space
  non-vacuity witnesses showing joint satisfiability of all theorem hypotheses.

## Main declarations

* `Papers.arxiv_2007_14842.frechetScaledStatPDF`,
  `Papers.arxiv_2007_14842.frechetScaledStatPDF_def`,
  `Papers.arxiv_2007_14842.frechetScaledStatPDF_nonneg`
* `Papers.arxiv_2007_14842.map_mul_frechetRatioStat`
* `Papers.arxiv_2007_14842.tendsto_frechetRatioStat_ae`
* `Papers.arxiv_2007_14842.tendsto_frechetStarQuantileEstimator_ae`
* `Papers.arxiv_2007_14842.tendsto_hillHorrorRatioStat_ae`
* `Papers.arxiv_2007_14842.tendsto_hillHorrorStarQuantileEstimator_ae`
* `Papers.arxiv_2007_14842.exists_frechet_iid_sample`,
  `Papers.arxiv_2007_14842.exists_hillHorror_iid_sample`

## Source correspondence

Corresponds to Section 3 (`arXiv_AMITANS_2020_April.tex`, lines 156–179, Theorems 4 and 5) and
Section 4 (`arXiv_AMITANS_2020_April.tex`, lines 194–204, Theorem 6) of `arXiv:2007.14842v1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal Function NNReal

namespace Papers.arxiv_2007_14842

/-! ### 1. Exact Finite-Sample Density of `α * Q_{i,s}^{Fr*}` (Theorem 4(i)) -/

section FrechetFiniteSamplePDF

private lemma frechetShiftConst_nonneg (s : ℕ) : 0 ≤ frechetShiftConst s := by
  rcases lt_or_ge s 2 with hs | hs
  · interval_cases s
    · simp [frechetShiftConst_def]
    · simp [frechetShiftConst_def]
  · exact (frechetShiftConst_pos hs).le

private def frechetZIntegrand (i s : ℕ) (y z : ℝ) : ℝ :=
  z * Real.exp (-(i : ℝ) * z) *
    (Real.exp (-z * Real.exp (-y * frechetShiftConst s)) - Real.exp (-z)) ^
      (i * (s - 1) - 1) *
    (1 - Real.exp (-z * Real.exp (-y * frechetShiftConst s))) ^ (i - 1) *
    Real.exp (-z * Real.exp (-y * frechetShiftConst s))

private lemma frechetZIntegrand_nonneg {i s : ℕ} {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    0 ≤ frechetZIntegrand i s y z := by
  unfold frechetZIntegrand
  have hc : 0 ≤ frechetShiftConst s := frechetShiftConst_nonneg s
  have ha_le : Real.exp (-y * frechetShiftConst s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : 0 ≤ Real.exp (-z * Real.exp (-y * frechetShiftConst s)) - Real.exp (-z) := by
    rw [sub_nonneg]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h2 : 0 ≤ 1 - Real.exp (-z * Real.exp (-y * frechetShiftConst s)) := by
    rw [sub_nonneg]
    exact Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (-y * frechetShiftConst s)])
  have h3 : 0 ≤ (Real.exp (-z * Real.exp (-y * frechetShiftConst s)) - Real.exp (-z)) ^
      (i * (s - 1) - 1) := pow_nonneg h1 _
  have h4 : 0 ≤ (1 - Real.exp (-z * Real.exp (-y * frechetShiftConst s))) ^ (i - 1) :=
    pow_nonneg h2 _
  positivity

private lemma integrableOn_frechetZIntegrand {i s : ℕ} (hi : 2 ≤ i) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (frechetZIntegrand i s y) (Ioi (0 : ℝ)) := by
  have hipos : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hdom : IntegrableOn (fun z : ℝ ↦ z * Real.exp (-(i : ℝ) * z)) (Ioi (0 : ℝ)) := by
    simpa [pow_one] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hipos
  have hmeas : AEStronglyMeasurable (frechetZIntegrand i s y) (volume.restrict (Ioi (0 : ℝ))) := by
    unfold frechetZIntegrand
    fun_prop
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hz0 : 0 < z := mem_Ioi.mp hz
  rw [Real.norm_of_nonneg (frechetZIntegrand_nonneg hy hz0)]
  unfold frechetZIntegrand
  have hc : 0 ≤ frechetShiftConst s := frechetShiftConst_nonneg s
  have ha_le : Real.exp (-y * frechetShiftConst s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_le1 : Real.exp (-z * Real.exp (-y * frechetShiftConst s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (-y * frechetShiftConst s)])
  have h1_nonneg : 0 ≤ Real.exp (-z * Real.exp (-y * frechetShiftConst s)) - Real.exp (-z) := by
    rw [sub_nonneg]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h1_le1 : Real.exp (-z * Real.exp (-y * frechetShiftConst s)) - Real.exp (-z) ≤ 1 := by
    linarith [Real.exp_pos (-z)]
  have h2_nonneg : 0 ≤ 1 - Real.exp (-z * Real.exp (-y * frechetShiftConst s)) := by
    linarith
  have h2_le1 : 1 - Real.exp (-z * Real.exp (-y * frechetShiftConst s)) ≤ 1 := by
    linarith [Real.exp_pos (-z * Real.exp (-y * frechetShiftConst s))]
  have hp1 : (Real.exp (-z * Real.exp (-y * frechetShiftConst s)) - Real.exp (-z)) ^
      (i * (s - 1) - 1) ≤ 1 := pow_le_one₀ h1_nonneg h1_le1
  have hp2 : (1 - Real.exp (-z * Real.exp (-y * frechetShiftConst s))) ^ (i - 1) ≤ 1 :=
    pow_le_one₀ h2_nonneg h2_le1
  have hlead : 0 ≤ z * Real.exp (-(i : ℝ) * z) := by positivity
  calc z * Real.exp (-(i : ℝ) * z) *
        (Real.exp (-z * Real.exp (-y * frechetShiftConst s)) - Real.exp (-z)) ^
          (i * (s - 1) - 1) *
        (1 - Real.exp (-z * Real.exp (-y * frechetShiftConst s))) ^ (i - 1) *
        Real.exp (-z * Real.exp (-y * frechetShiftConst s))
      ≤ z * Real.exp (-(i : ℝ) * z) * 1 * 1 * 1 := by
        gcongr
    _ = z * Real.exp (-(i : ℝ) * z) := by ring

/-- Probability density function `f_{\alpha Q_{i,s}^{Fr*}}(y)` of `α * Q_{i,s}^{Fr*}` for
`i, s ≥ 2` and `y ∈ ℝ` (`0` for `y ≤ 0`). -/
def frechetScaledStatPDF (i s : ℕ) (y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else
    frechetShiftConst s *
      (((sampleSize i s).factorial : ℝ) /
        ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ))) *
      Real.exp (-y * frechetShiftConst s) *
      ∫ z in Set.Ioi (0 : ℝ),
        z * Real.exp (-(i : ℝ) * z) *
          (Real.exp (-z * Real.exp (-y * frechetShiftConst s)) - Real.exp (-z)) ^
            (i * (s - 1) - 1) *
          (1 - Real.exp (-z * Real.exp (-y * frechetShiftConst s))) ^ (i - 1) *
          Real.exp (-z * Real.exp (-y * frechetShiftConst s))

theorem frechetScaledStatPDF_def (i s : ℕ) (y : ℝ) :
    frechetScaledStatPDF i s y =
      if y ≤ 0 then 0 else
        frechetShiftConst s *
          (((sampleSize i s).factorial : ℝ) /
            ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ))) *
          Real.exp (-y * frechetShiftConst s) *
          ∫ z in Set.Ioi (0 : ℝ),
            z * Real.exp (-(i : ℝ) * z) *
              (Real.exp (-z * Real.exp (-y * frechetShiftConst s)) - Real.exp (-z)) ^
                (i * (s - 1) - 1) *
              (1 - Real.exp (-z * Real.exp (-y * frechetShiftConst s))) ^ (i - 1) *
              Real.exp (-z * Real.exp (-y * frechetShiftConst s)) := by
  unfold frechetScaledStatPDF; rfl

theorem frechetScaledStatPDF_nonneg (i s : ℕ) (y : ℝ) :
    0 ≤ frechetScaledStatPDF i s y := by
  rw [frechetScaledStatPDF_def]
  split_ifs with hy
  · exact le_rfl
  · push Not at hy
    have hc : 0 ≤ frechetShiftConst s := frechetShiftConst_nonneg s
    have hint : 0 ≤ ∫ z in Ioi (0 : ℝ), frechetZIntegrand i s y z := by
      refine setIntegral_nonneg measurableSet_Ioi fun z hz ↦ ?_
      exact frechetZIntegrand_nonneg hy (mem_Ioi.mp hz)
    change 0 ≤ frechetShiftConst s *
      (((sampleSize i s).factorial : ℝ) /
        ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ))) *
      Real.exp (-y * frechetShiftConst s) *
      ∫ z in Ioi (0 : ℝ), frechetZIntegrand i s y z
    positivity

private lemma frechet_ratio_quantile_simplify {α : ℝ} (hα : 0 < α) {s : ℕ}
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo u 1) :
    α * (Real.log (((-Real.log v) ^ (-(1 / α))) / ((-Real.log u) ^ (-(1 / α)))) /
      frechetShiftConst s) =
      Real.log ((-Real.log u) / (-Real.log v)) / frechetShiftConst s := by
  have hlog_u : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  have hlog_v : 0 < -Real.log v := neg_pos.mpr (Real.log_neg (hu.1.trans hv.1) hv.2)
  rw [← Real.div_rpow hlog_v.le hlog_u.le, Real.log_rpow (div_pos hlog_v hlog_u)]
  have hinv : Real.log ((-Real.log u) / (-Real.log v)) =
      -Real.log ((-Real.log v) / (-Real.log u)) := by
    rw [Real.log_div hlog_u.ne' hlog_v.ne', Real.log_div hlog_v.ne' hlog_u.ne']
    ring
  rw [hinv]
  field_simp [hα.ne']

private lemma frechet_first_subst {i s : ℕ} {A : Set ℝ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ v in Ioo u 1,
      ENNReal.ofReal (bivariateOrderStatPDF i s u v) *
        A.indicator (1 : ℝ → ℝ≥0∞)
          (Real.log ((-Real.log u) / (-Real.log v)) / frechetShiftConst s)) =
    ∫⁻ w in Ioo (0 : ℝ) (-Real.log u),
      ENNReal.ofReal (Real.exp (-w)) *
        ENNReal.ofReal (bivariateOrderStatPDF i s u (Real.exp (-w))) *
        A.indicator (1 : ℝ → ℝ≥0∞)
          (Real.log ((-Real.log u) / w) / frechetShiftConst s) := by
  let f₁ : ℝ → ℝ := fun w ↦ Real.exp (-w)
  have himg : f₁ '' Ioo (0 : ℝ) (-Real.log u) = Ioo u 1 := by
    ext v
    simp only [f₁, mem_image, mem_Ioo]
    constructor
    · rintro ⟨w, ⟨hw0, hwu⟩, rfl⟩
      refine ⟨?_, Real.exp_lt_one_iff.mpr (by linarith)⟩
      calc u = Real.exp (Real.log u) := (Real.exp_log hu.1).symm
        _ < Real.exp (-w) := Real.exp_lt_exp.mpr (by linarith)
    · rintro ⟨huv, hv1⟩
      refine ⟨-Real.log v, ⟨neg_pos.mpr (Real.log_neg (hu.1.trans huv) hv1),
        neg_lt_neg (Real.log_lt_log hu.1 huv)⟩, ?_⟩
      rw [neg_neg, Real.exp_log (hu.1.trans huv)]
  have hderiv : ∀ w ∈ Ioo (0 : ℝ) (-Real.log u),
      HasDerivWithinAt f₁ (-Real.exp (-w)) (Ioo (0 : ℝ) (-Real.log u)) w := by
    intro w _
    have hd := (hasDerivAt_neg w).exp
    simpa [f₁] using hd.hasDerivWithinAt
  have hinj : InjOn f₁ (Ioo (0 : ℝ) (-Real.log u)) :=
    (Real.exp_injective.comp neg_injective).injOn
  rw [← himg,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
  have habs : |-Real.exp (-w)| = Real.exp (-w) := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
  have hlog : -Real.log (f₁ w) = w := by
    simp [f₁, Real.log_exp]
  rw [habs, hlog, mul_assoc]

private lemma frechet_tonelli_uw {i s : ℕ} {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ w in Ioo (0 : ℝ) (-Real.log u),
      ENNReal.ofReal (Real.exp (-w)) *
        ENNReal.ofReal (bivariateOrderStatPDF i s u (Real.exp (-w))) *
        A.indicator (1 : ℝ → ℝ≥0∞)
          (Real.log ((-Real.log u) / w) / frechetShiftConst s)) =
    ∫⁻ w in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) (Real.exp (-w)),
      ENNReal.ofReal (Real.exp (-w)) *
        ENNReal.ofReal (bivariateOrderStatPDF i s u (Real.exp (-w))) *
        A.indicator (1 : ℝ → ℝ≥0∞)
          (Real.log ((-Real.log u) / w) / frechetShiftConst s) := by
  let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Real.exp (-p.2)) *
      ENNReal.ofReal (bivariateOrderStatPDF i s p.1 (Real.exp (-p.2))) *
      A.indicator (1 : ℝ → ℝ≥0∞)
        (Real.log ((-Real.log p.1) / p.2) / frechetShiftConst s)
  have hmH : Measurable H := by
    unfold H
    have hbiv : Measurable (fun p : ℝ × ℝ ↦ bivariateOrderStatPDF i s p.1 (Real.exp (-p.2))) := by
      simp_rw [bivariateOrderStatPDF_def]
      fun_prop
    exact ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (ENNReal.measurable_ofReal.comp hbiv)).mul
      ((measurable_const.indicator hA).comp (by fun_prop))
  let R : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) (-Real.log p.1)}
  have hR : MeasurableSet R :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (Real.measurable_log.comp measurable_fst).neg))
  have hR_alt : R = {p : ℝ × ℝ | p.2 ∈ Ioi (0 : ℝ) ∧ p.1 ∈ Ioo (0 : ℝ) (Real.exp (-p.2))} := by
    ext ⟨u, w⟩
    simp only [R, Set.mem_ofPred_eq, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨⟨hu0, hu1⟩, hw0, hwu⟩
      refine ⟨hw0, hu0, ?_⟩
      calc u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
        _ < Real.exp (-w) := Real.exp_lt_exp.mpr (by linarith)
    · rintro ⟨hw0, hu0, huw⟩
      have hu1 : u < 1 := lt_trans huw (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw0))
      refine ⟨⟨hu0, hu1⟩, hw0, ?_⟩
      have hlog : Real.log u < -w := (Real.log_lt_iff_lt_exp hu0).mpr huw
      linarith
  have hlhs :
      (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ w in Ioo (0 : ℝ) (-Real.log u), H (u, w)) =
        ∫⁻ p : ℝ × ℝ, R.indicator H p ∂(volume.prod volume) := by
    rw [lintegral_prod _ (hmH.indicator hR).aemeasurable]
    have hinner : ∀ u : ℝ,
        (∫⁻ w : ℝ, R.indicator H (u, w)) =
          (Ioo (0 : ℝ) 1).indicator (fun u ↦ ∫⁻ w in Ioo (0 : ℝ) (-Real.log u), H (u, w)) u := by
      intro u
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hu, ← lintegral_indicator measurableSet_Ioo]
        congr 1 with w
        by_cases hw : w ∈ Ioo (0 : ℝ) (-Real.log u)
        · rw [indicator_of_mem (show (u, w) ∈ R from ⟨hu, hw⟩), indicator_of_mem hw]
        · rw [indicator_of_notMem (show (u, w) ∉ R from fun h ↦ hw h.2), indicator_of_notMem hw]
      · rw [indicator_of_notMem hu]
        have h0 : ∀ w : ℝ, R.indicator H (u, w) = 0 := fun w ↦ by
          refine indicator_of_notMem (fun h ↦ ?_) _
          simp only [R, Set.mem_ofPred_eq] at h
          exact hu h.1
        simp_rw [h0]
        simp
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Ioo]
  have hrhs :
      (∫⁻ w in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) (Real.exp (-w)), H (u, w)) =
        ∫⁻ p : ℝ × ℝ, R.indicator H p ∂(volume.prod volume) := by
    rw [lintegral_prod_symm _ (hmH.indicator hR).aemeasurable]
    have hinner : ∀ w : ℝ,
        (∫⁻ u : ℝ, R.indicator H (u, w)) =
          (Ioi (0 : ℝ)).indicator (fun w ↦ ∫⁻ u in Ioo (0 : ℝ) (Real.exp (-w)), H (u, w)) w := by
      intro w
      by_cases hw : w ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hw, ← lintegral_indicator measurableSet_Ioo]
        congr 1 with u
        by_cases hu : u ∈ Ioo (0 : ℝ) (Real.exp (-w))
        · have hmem : (u, w) ∈ R := by rw [hR_alt]; exact ⟨hw, hu⟩
          rw [indicator_of_mem hmem, indicator_of_mem hu]
        · have hnmem : (u, w) ∉ R := by rw [hR_alt]; exact fun h ↦ hu h.2
          rw [indicator_of_notMem hnmem, indicator_of_notMem hu]
      · rw [indicator_of_notMem hw]
        have h0 : ∀ u : ℝ, R.indicator H (u, w) = 0 := fun u ↦ by
          refine indicator_of_notMem (fun h ↦ ?_) _
          rw [hR_alt] at h
          simp only [Set.mem_ofPred_eq] at h
          exact hw h.1
        simp_rw [h0]
        simp
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Ioi]
  exact hlhs.trans hrhs.symm

private lemma frechet_second_subst {i s : ℕ} (hs : 2 ≤ s) {A : Set ℝ} {w : ℝ}
    (hw : w ∈ Ioi (0 : ℝ)) :
    (∫⁻ u in Ioo (0 : ℝ) (Real.exp (-w)),
      ENNReal.ofReal (Real.exp (-w)) *
        ENNReal.ofReal (bivariateOrderStatPDF i s u (Real.exp (-w))) *
        A.indicator (1 : ℝ → ℝ≥0∞)
          (Real.log ((-Real.log u) / w) / frechetShiftConst s)) =
    ∫⁻ y in Ioi (0 : ℝ),
      ENNReal.ofReal (frechetShiftConst s * w * Real.exp (y * frechetShiftConst s) *
        Real.exp (-w * Real.exp (y * frechetShiftConst s)) * Real.exp (-w) *
        bivariateOrderStatPDF i s (Real.exp (-w * Real.exp (y * frechetShiftConst s)))
          (Real.exp (-w))) *
      A.indicator (1 : ℝ → ℝ≥0∞) y := by
  have hw0 : 0 < w := mem_Ioi.mp hw
  let c := frechetShiftConst s
  have hc : 0 < c := frechetShiftConst_pos hs
  let f₂ : ℝ → ℝ := fun y ↦ Real.exp (-w * Real.exp (y * c))
  have himg : f₂ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) (Real.exp (-w)) := by
    ext u
    simp only [f₂, mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨y, hy0, rfl⟩
      refine ⟨Real.exp_pos _, Real.exp_lt_exp.mpr ?_⟩
      have hexp1 : 1 < Real.exp (y * c) := Real.one_lt_exp_iff.mpr (mul_pos hy0 hc)
      nlinarith
    · rintro ⟨hu0, huw⟩
      have hlog_lt : Real.log u < -w := (Real.log_lt_iff_lt_exp hu0).mpr huw
      have hneglog : 0 < -Real.log u := by linarith
      have hgt1 : 1 < (-Real.log u) / w := (one_lt_div hw0).mpr (by linarith)
      let y := Real.log ((-Real.log u) / w) / c
      have hy0 : 0 < y := div_pos (Real.log_pos hgt1) hc
      refine ⟨y, hy0, ?_⟩
      have hyc : y * c = Real.log ((-Real.log u) / w) := div_mul_cancel₀ _ hc.ne'
      rw [hyc, Real.exp_log (div_pos hneglog hw0), neg_mul,
        mul_div_cancel₀ _ hw0.ne', neg_neg, Real.exp_log hu0]
  have hderiv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f₂
        (Real.exp (-w * Real.exp (y * c)) * (-w * (Real.exp (y * c) * c)))
        (Ioi (0 : ℝ)) y := by
    intro y _
    have hd1 : HasDerivAt (fun t : ℝ ↦ t * c) (1 * c) y := (hasDerivAt_id y).mul_const c
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * c)) (Real.exp (y * c) * (1 * c)) y :=
      hd1.exp
    have hd3 : HasDerivAt (fun t : ℝ ↦ -w * Real.exp (t * c))
        (-w * (Real.exp (y * c) * (1 * c))) y := hd2.const_mul (-w)
    simpa [f₂, one_mul] using hd3.exp.hasDerivWithinAt
  have hinj : InjOn f₂ (Ioi (0 : ℝ)) := by
    intro y₁ _ y₂ _ h
    have h1 := Real.exp_injective h
    have h2 : Real.exp (y₁ * c) = Real.exp (y₂ * c) := mul_left_cancel₀ (neg_ne_zero.mpr hw0.ne') h1
    exact mul_right_cancel₀ hc.ne' (Real.exp_injective h2)
  rw [← himg,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy0 : 0 < y := mem_Ioi.mp hy
  have habs :
      |Real.exp (-w * Real.exp (y * c)) * (-w * (Real.exp (y * c) * c))| =
        c * w * Real.exp (y * c) * Real.exp (-w * Real.exp (y * c)) := by
    have hrew :
        Real.exp (-w * Real.exp (y * c)) * (-w * (Real.exp (y * c) * c)) =
          -(c * w * Real.exp (y * c) * Real.exp (-w * Real.exp (y * c))) := by ring
    rw [hrew, abs_neg, abs_of_pos (by positivity)]
  have hlog : Real.log ((-Real.log (f₂ y)) / w) / c = y := by
    have h1 : -Real.log (f₂ y) = w * Real.exp (y * c) := by
      simp [f₂, Real.log_exp]
    rw [h1, mul_div_cancel_left₀ _ hw0.ne', Real.log_exp, mul_div_cancel_right₀ _ hc.ne']
  have hbiv_nn : 0 ≤ bivariateOrderStatPDF i s (f₂ y) (Real.exp (-w)) := by
    refine bivariateOrderStatPDF_nonneg i s (Real.exp_nonneg _) ?_
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw0.le))
    apply Real.exp_le_exp.mpr
    have hexp1 : 1 ≤ Real.exp (y * c) := Real.one_le_exp (by positivity)
    nlinarith
  have hcw_nn : 0 ≤ c * w * Real.exp (y * c) * Real.exp (-w * Real.exp (y * c)) := by positivity
  have hexp_nn : 0 ≤ Real.exp (-w) := Real.exp_nonneg _
  rw [habs, hlog, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul hcw_nn, ← ENNReal.ofReal_mul (mul_nonneg hcw_nn hexp_nn)]

private lemma frechet_third_subst {i s : ℕ} (hi : 2 ≤ i) (hs : 2 ≤ s) {y : ℝ}
    (hy : y ∈ Ioi (0 : ℝ)) :
    (∫⁻ w in Ioi (0 : ℝ),
      ENNReal.ofReal (frechetShiftConst s * w * Real.exp (y * frechetShiftConst s) *
        Real.exp (-w * Real.exp (y * frechetShiftConst s)) * Real.exp (-w) *
        bivariateOrderStatPDF i s (Real.exp (-w * Real.exp (y * frechetShiftConst s)))
          (Real.exp (-w)))) =
    ENNReal.ofReal (frechetScaledStatPDF i s y) := by
  let c := frechetShiftConst s
  have hc : 0 < c := frechetShiftConst_pos hs
  let a := Real.exp (-y * c)
  have ha : 0 < a := Real.exp_pos _
  let f₃ : ℝ → ℝ := fun z ↦ z * a
  have himg : f₃ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext w
    simp only [f₃, mem_image, mem_Ioi]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact mul_pos hz ha
    · intro hw; exact ⟨w / a, div_pos hw ha, div_mul_cancel₀ _ ha.ne'⟩
  have hderiv : ∀ z ∈ Ioi (0 : ℝ), HasDerivWithinAt f₃ a (Ioi (0 : ℝ)) z := by
    intro z _
    simpa [f₃] using ((hasDerivAt_id z).mul_const a).hasDerivWithinAt
  have hinj : InjOn f₃ (Ioi (0 : ℝ)) := (mul_left_injective₀ ha.ne').injOn
  rw [← himg,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  have habs : |a| = a := abs_of_pos ha
  have hexp0 : -y * c + y * c = 0 := by ring
  have hcongr : ∀ z ∈ Ioi (0 : ℝ),
      ENNReal.ofReal |a| *
        ENNReal.ofReal (c * f₃ z * Real.exp (y * c) *
          Real.exp (-f₃ z * Real.exp (y * c)) * Real.exp (-f₃ z) *
          bivariateOrderStatPDF i s (Real.exp (-f₃ z * Real.exp (y * c)))
            (Real.exp (-f₃ z))) =
      ENNReal.ofReal (c *
        (((sampleSize i s).factorial : ℝ) /
          ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ))) *
        Real.exp (-y * c) * frechetZIntegrand i s y z) := by
    intro z hz
    rw [habs, ← ENNReal.ofReal_mul ha.le]
    congr 1
    have hwa : f₃ z * Real.exp (y * c) = z := by
      dsimp only [f₃, a]
      rw [mul_assoc, ← Real.exp_add, hexp0, Real.exp_zero, mul_one]
    have hneg_wa : -f₃ z * Real.exp (y * c) = -z := by
      rw [neg_mul, hwa]
    have hpow : (Real.exp (-z)) ^ (i - 1) = Real.exp (-(((i - 1 : ℕ) : ℝ)) * z) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hexp_comb :
        Real.exp (-z) * Real.exp (-(((i - 1 : ℕ) : ℝ)) * z) = Real.exp (-(i : ℝ) * z) := by
      rw [← Real.exp_add]
      congr 1
      have hi1 : 1 ≤ i := by omega
      rw [Nat.cast_sub hi1, Nat.cast_one]
      ring
    have ha_inv : a * Real.exp (y * c) = 1 := by
      dsimp only [a]
      rw [← Real.exp_add, hexp0, Real.exp_zero]
    rw [hneg_wa, bivariateOrderStatPDF_def, hpow]
    dsimp only [f₃, frechetZIntegrand]
    calc a *
          (c * (z * a) * Real.exp (y * c) * Real.exp (-z) * Real.exp (-(z * a)) *
            (((sampleSize i s).factorial : ℝ) /
              ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ)) *
              Real.exp (-(((i - 1 : ℕ) : ℝ)) * z) *
              (Real.exp (-(z * a)) - Real.exp (-z)) ^ (i * (s - 1) - 1) *
              (1 - Real.exp (-(z * a))) ^ (i - 1)))
        = c *
            (((sampleSize i s).factorial : ℝ) /
              ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ))) *
            a * (a * Real.exp (y * c)) *
            (z * (Real.exp (-z) * Real.exp (-(((i - 1 : ℕ) : ℝ)) * z)) *
              (Real.exp (-z * a) - Real.exp (-z)) ^ (i * (s - 1) - 1) *
              (1 - Real.exp (-z * a)) ^ (i - 1) *
              Real.exp (-z * a)) := by
            have hneg : -(z * a) = -z * a := by ring
            rw [hneg]
            ring
      _ = c *
            (((sampleSize i s).factorial : ℝ) /
              ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ))) *
            Real.exp (-y * c) *
            (z * Real.exp (-(i : ℝ) * z) *
              (Real.exp (-z * Real.exp (-y * c)) - Real.exp (-z)) ^ (i * (s - 1) - 1) *
              (1 - Real.exp (-z * Real.exp (-y * c))) ^ (i - 1) *
              Real.exp (-z * Real.exp (-y * c))) := by
            rw [ha_inv, mul_one, hexp_comb]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  have hconst_nn :
      0 ≤ c *
        (((sampleSize i s).factorial : ℝ) /
          ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ))) *
        Real.exp (-y * c) := by positivity
  simp_rw [ENNReal.ofReal_mul hconst_nn]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_frechetZIntegrand hi hy)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
          exact frechetZIntegrand_nonneg hy (mem_Ioi.mp hz)),
    ← ENNReal.ofReal_mul hconst_nn, frechetScaledStatPDF_def, ite_eq_right (not_le.mpr hy)]
  rfl

/-- **Theorem 4(i)** (`arXiv:2007.14842v1`, lines 161–165):
For i.i.d. `Fréchet(α, 0, 1)` random variables (`α > 0`) and `i, s ≥ 2`, the scaled estimator
`α * Q_{i,s}^{Fr*}` has Lebesgue probability density `frechetScaledStatPDF i s`. -/
theorem map_mul_frechetRatioStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} (hα : 0 < α) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = frechetMeasure α)
    {i s : ℕ} (hi : 2 ≤ i) (hs : 2 ≤ s) :
    P.map (fun ω ↦ α * frechetRatioStat X i s ω) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (frechetScaledStatPDF i s y)) := by
  have hi1 : 1 ≤ i := by omega
  have hmeas_pref : Measurable (prefixTuple X (sampleSize i s)) := by
    have hpre : prefixTuple X (sampleSize i s) = fun ω (j : Fin (sampleSize i s)) ↦ X j.val ω := by
      ext ω j; exact prefixTuple_apply X (sampleSize i s) ω j
    rw [hpre]
    exact measurable_pi_iff.mpr fun j ↦ hmeas j.val
  have hmeas_est : Measurable (frechetRatioEstimator i s) := by
    have hfun : frechetRatioEstimator i s = fun x : Fin (sampleSize i s) → ℝ ↦
        Real.log (upperOrderStat i s x / lowerOrderStat i s x) / frechetShiftConst s := by
      ext x; rw [frechetRatioEstimator_def, logOrderStatRatio_def]
    rw [hfun]
    simp_rw [lowerOrderStat_of_valid hi1 hs, upperOrderStat_of_valid hi1 hs]
    have hm1 := TauCeti.measurable_orderStatistic (α := ℝ)
      (⟨i * s - 1, mul_sub_one_lt_sampleSize hi1 hs⟩ : Fin (sampleSize i s))
    have hm2 := TauCeti.measurable_orderStatistic (α := ℝ)
      (⟨i - 1, sub_one_lt_sampleSize hi1 hs⟩ : Fin (sampleSize i s))
    exact (Real.measurable_log.comp (hm1.div hm2)).div_const _
  have hmeas_stat : Measurable (fun ω ↦ α * frechetRatioStat X i s ω) := by
    have hfun : (fun ω ↦ α * frechetRatioStat X i s ω) =
        fun ω ↦ α * frechetRatioEstimator i s (prefixTuple X (sampleSize i s) ω) := by
      ext ω; rw [frechetRatioStat_apply]
    rw [hfun]
    exact measurable_const.mul (hmeas_est.comp hmeas_pref)
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hmeas_stat hA, MeasureTheory.withDensity_apply _ hA,
    ← lintegral_indicator_one (hmeas_stat hA), ← lintegral_indicator hA]
  let φ_est : ℝ × ℝ → ℝ := fun p ↦ α * (Real.log (p.2 / p.1) / frechetShiftConst s)
  let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦ A.indicator (1 : ℝ → ℝ≥0∞) (φ_est p)
  have hg : Measurable g :=
    (measurable_const.indicator hA).comp (by unfold φ_est; fun_prop)
  have hrew_stat :
      (∫⁻ ω, ((fun ω ↦ α * frechetRatioStat X i s ω) ⁻¹' A).indicator (1 : Ω → ℝ≥0∞) ω ∂P) =
        ∫⁻ ω, g (lowerOrderStat i s (prefixTuple X (sampleSize i s) ω),
          upperOrderStat i s (prefixTuple X (sampleSize i s) ω)) ∂P := by
    congr 1 with ω
    dsimp only [g, φ_est]
    have hiff :
        (ω ∈ (fun ω ↦ α * frechetRatioStat X i s ω) ⁻¹' A) ↔
          (α * (Real.log (upperOrderStat i s (prefixTuple X (sampleSize i s) ω) /
            lowerOrderStat i s (prefixTuple X (sampleSize i s) ω)) /
            frechetShiftConst s) ∈ A) := by
      simp only [Set.mem_preimage, frechetRatioStat_apply, frechetRatioEstimator_def,
        logOrderStatRatio_def]
    by_cases hω : α * (Real.log (upperOrderStat i s (prefixTuple X (sampleSize i s) ω) /
        lowerOrderStat i s (prefixTuple X (sampleSize i s) ω)) / frechetShiftConst s) ∈ A
    · rw [indicator_of_mem (hiff.mpr hω), indicator_of_mem hω]
      rfl
    · rw [indicator_of_notMem (mt hiff.mp hω), indicator_of_notMem hω]
  rw [hrew_stat]
  let Q : ℝ → ℝ := fun u ↦ (-Real.log u) ^ (-(1 / α))
  have hQ_meas : Measurable Q := by unfold Q; fun_prop
  have hQ_mono : MonotoneOn Q (Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    have hlog_v : 0 < -Real.log v := neg_pos.mpr (Real.log_neg hv.1 hv.2)
    have hle : -Real.log v ≤ -Real.log u := neg_le_neg (Real.log_le_log hu.1 huv)
    exact Real.rpow_le_rpow_of_nonpos hlog_v hle (neg_nonpos.mpr (one_div_nonneg.mpr hα.le))
  rw [lintegral_bivariate_quantile_orderStat hQ_meas hQ_mono
    (frechetMeasure_eq_map_uniformMeasure hα) hindep hident hmeas hlaw hi1 hs hg]
  have hstep1 :
      (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo u 1,
        ENNReal.ofReal (bivariateOrderStatPDF i s u v) * g (Q u, Q v)) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ w in Ioo (0 : ℝ) (-Real.log u),
        ENNReal.ofReal (Real.exp (-w)) *
          ENNReal.ofReal (bivariateOrderStatPDF i s u (Real.exp (-w))) *
          A.indicator (1 : ℝ → ℝ≥0∞)
            (Real.log ((-Real.log u) / w) / frechetShiftConst s) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hinner :
        (∫⁻ v in Ioo u 1, ENNReal.ofReal (bivariateOrderStatPDF i s u v) * g (Q u, Q v)) =
        ∫⁻ v in Ioo u 1, ENNReal.ofReal (bivariateOrderStatPDF i s u v) *
          A.indicator (1 : ℝ → ℝ≥0∞)
            (Real.log ((-Real.log u) / (-Real.log v)) / frechetShiftConst s) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      dsimp only [g, φ_est, Q]
      rw [frechet_ratio_quantile_simplify hα hu hv]
    rw [hinner, frechet_first_subst hu]
  rw [hstep1, frechet_tonelli_uw hA]
  have hstep2 :
      (∫⁻ w in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) (Real.exp (-w)),
        ENNReal.ofReal (Real.exp (-w)) *
          ENNReal.ofReal (bivariateOrderStatPDF i s u (Real.exp (-w))) *
          A.indicator (1 : ℝ → ℝ≥0∞)
            (Real.log ((-Real.log u) / w) / frechetShiftConst s)) =
      ∫⁻ w in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (frechetShiftConst s * w * Real.exp (y * frechetShiftConst s) *
          Real.exp (-w * Real.exp (y * frechetShiftConst s)) * Real.exp (-w) *
          bivariateOrderStatPDF i s (Real.exp (-w * Real.exp (y * frechetShiftConst s)))
            (Real.exp (-w))) *
        A.indicator (1 : ℝ → ℝ≥0∞) y := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ frechet_second_subst hs hw
  rw [hstep2]
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (frechetShiftConst s * p.1 * Real.exp (p.2 * frechetShiftConst s) *
      Real.exp (-p.1 * Real.exp (p.2 * frechetShiftConst s)) * Real.exp (-p.1) *
      bivariateOrderStatPDF i s (Real.exp (-p.1 * Real.exp (p.2 * frechetShiftConst s)))
        (Real.exp (-p.1))) *
    A.indicator (1 : ℝ → ℝ≥0∞) p.2
  have hmK : Measurable K := by
    unfold K
    have hbiv : Measurable (fun p : ℝ × ℝ ↦
        bivariateOrderStatPDF i s (Real.exp (-p.1 * Real.exp (p.2 * frechetShiftConst s)))
          (Real.exp (-p.1))) := by
      simp_rw [bivariateOrderStatPDF_def]
      fun_prop
    exact (ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
        frechetShiftConst s * p.1 * Real.exp (p.2 * frechetShiftConst s) *
          Real.exp (-p.1 * Real.exp (p.2 * frechetShiftConst s)) * Real.exp (-p.1)).mul hbiv)).mul
      ((measurable_const.indicator hA).comp measurable_snd)
  have hswap_wy :
      (∫⁻ w in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), K (w, y)) =
        ∫⁻ y in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), K (w, y) := by
    have h1 : (∫⁻ w in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), K (w, y)) =
        ∫⁻ p : ℝ × ℝ, (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator K p ∂(volume.prod volume) := by
      rw [lintegral_prod _ (hmK.indicator (measurableSet_Ioi.prod measurableSet_Ioi)).aemeasurable]
      have hinner : ∀ w : ℝ, (∫⁻ y : ℝ, (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator K (w, y)) =
          (Ioi (0 : ℝ)).indicator (fun w ↦ ∫⁻ y in Ioi (0 : ℝ), K (w, y)) w := by
        intro w
        by_cases hw : w ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hw, ← lintegral_indicator measurableSet_Ioi]
          congr 1 with y
          by_cases hy : y ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem (show (w, y) ∈ Ioi 0 ×ˢ Ioi 0 from ⟨hw, hy⟩), indicator_of_mem hy]
          · rw [indicator_of_notMem (show (w, y) ∉ Ioi 0 ×ˢ Ioi 0 from by
                intro h; simp only [Set.mem_prod] at h; exact hy h.2),
              indicator_of_notMem hy]
        · rw [indicator_of_notMem hw]
          have h0 : ∀ y : ℝ, (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator K (w, y) = 0 := fun y ↦
            indicator_of_notMem (by intro h; simp only [Set.mem_prod] at h; exact hw h.1) _
          simp_rw [h0]
          simp
      simp_rw [hinner]
      rw [lintegral_indicator measurableSet_Ioi]
    have h2 : (∫⁻ y in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), K (w, y)) =
        ∫⁻ p : ℝ × ℝ, (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator K p ∂(volume.prod volume) := by
      rw [lintegral_prod_symm _
        (hmK.indicator (measurableSet_Ioi.prod measurableSet_Ioi)).aemeasurable]
      have hinner : ∀ y : ℝ, (∫⁻ w : ℝ, (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator K (w, y)) =
          (Ioi (0 : ℝ)).indicator (fun y ↦ ∫⁻ w in Ioi (0 : ℝ), K (w, y)) y := by
        intro y
        by_cases hy : y ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hy, ← lintegral_indicator measurableSet_Ioi]
          congr 1 with w
          by_cases hw : w ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem (show (w, y) ∈ Ioi 0 ×ˢ Ioi 0 from ⟨hw, hy⟩), indicator_of_mem hw]
          · rw [indicator_of_notMem (show (w, y) ∉ Ioi 0 ×ˢ Ioi 0 from by
                intro h; simp only [Set.mem_prod] at h; exact hw h.1),
              indicator_of_notMem hw]
        · rw [indicator_of_notMem hy]
          have h0 : ∀ w : ℝ, (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator K (w, y) = 0 := fun w ↦
            indicator_of_notMem (by intro h; simp only [Set.mem_prod] at h; exact hy h.2) _
          simp_rw [h0]
          simp
      simp_rw [hinner]
      rw [lintegral_indicator measurableSet_Ioi]
    exact h1.trans h2.symm
  rw [hswap_wy]
  have hstep3 :
      (∫⁻ y in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), K (w, y)) =
        ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (frechetScaledStatPDF i s y) * A.indicator (1 : ℝ → ℝ≥0∞) y := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    dsimp only [K]
    rw [lintegral_mul_const' _ _ (by simp only [indicator]; split_ifs <;> simp),
      frechet_third_subst hi hs hy]
  rw [hstep3, ← lintegral_indicator measurableSet_Ioi]
  congr 1 with y
  by_cases hy : y ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hy]
    by_cases hyA : y ∈ A
    · rw [indicator_of_mem hyA, indicator_of_mem hyA, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hyA, indicator_of_notMem hyA, mul_zero]
  · rw [indicator_of_notMem hy]
    have hle : y ≤ 0 := not_lt.mp hy
    by_cases hyA : y ∈ A
    · rw [indicator_of_mem hyA, frechetScaledStatPDF_def, ite_eq_left hle, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hyA]

end FrechetFiniteSamplePDF

/-! ### 2. Strong Consistency in the Fréchet Case (Theorems 4(ii) and 5) -/

section FrechetStrongConsistency

/-- **Theorem 4(ii)** (`arXiv:2007.14842v1`, line 166):
For fixed `s ≥ 2` and i.i.d. `Fréchet(α, 0, 1)` random variables (`α > 0`), `Q_{i,s}^{Fr*}` is
strongly consistent for `1 / α` as `i → ∞`. -/
theorem tendsto_frechetRatioStat_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = frechetMeasure α)
    {s : ℕ} (hs : 2 ≤ s) :
    ∀ᵐ ω ∂P, Tendsto (fun i : ℕ ↦ frechetRatioStat X i s ω) atTop (𝓝 (1 / α)) := by
  have : IsProbabilityMeasure (frechetMeasure α) := isProbabilityMeasure_frechetMeasure hα
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  have hp1 : (1 : ℝ) / ((s : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos one_pos hs1_pos, (div_lt_one hs1_pos).mpr (by linarith)⟩
  have hp2 : (s : ℝ) / ((s : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hs_pos hs1_pos, (div_lt_one hs1_pos).mpr (by linarith)⟩
  have hsub : cdf (frechetMeasure α) ⁻¹' Ioo 0 1 ⊆ Ioi 0 := by
    intro x hx
    by_contra hle
    have hle' : ¬ 0 < x := hle
    rw [mem_preimage, cdf_frechetMeasure hα x, ite_eq_right hle'] at hx
    exact lt_irrefl 0 hx.1
  have hmono : StrictMonoOn (cdf (frechetMeasure α))
      (cdf (frechetMeasure α) ⁻¹' Ioo 0 1) :=
    (strictMonoOn_cdf_frechetMeasure hα).mono hsub
  have hq1_pos : 0 < (frechetMeasure α).quantile (1 / ((s : ℝ) + 1)) := by
    rw [quantile_frechetMeasure hα hp1]
    exact Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg hp1.1 hp1.2)) _
  have hq2_pos : 0 < (frechetMeasure α).quantile ((s : ℝ) / ((s : ℝ) + 1)) := by
    rw [quantile_frechetMeasure hα hp2]
    exact Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg hp2.1 hp2.2)) _
  have hlog := tendsto_logOrderStatRatio_ae (continuous_cdf_frechetMeasure hα) hmono
    hindep hident hmeas hlaw hs hq1_pos hq2_pos
  have hc_pos : 0 < frechetShiftConst s := frechetShiftConst_pos hs
  filter_upwards [hlog] with ω hω
  rw [log_quantile_ratio_frechetMeasure hα hs] at hω
  have hdiv := hω.div_const (frechetShiftConst s)
  have hlim : (frechetShiftConst s / α) / frechetShiftConst s = 1 / α := by
    field_simp [hc_pos.ne']
  rw [hlim] at hdiv
  refine hdiv.congr fun i ↦ ?_
  rw [frechetRatioStat_apply, frechetRatioEstimator_def]

/-- **Theorem 5** (`arXiv:2007.14842v1`, lines 177–178):
For fixed `s ≥ 2`, `p ∈ (0, 1)`, and i.i.d. `Fréchet(α, 0, 1)` random variables (`α > 0`), the
extreme quantile estimator `(\hat{F}_{i,s,Fr}^←)^*(p) = (-log p) ^ (-Q_{i,s}^{Fr*})` converges
almost surely to `F_X^←(p)` as `i → ∞`. -/
theorem tendsto_frechetStarQuantileEstimator_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = frechetMeasure α)
    {s : ℕ} (hs : 2 ≤ s) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun i : ℕ ↦ frechetStarQuantileEstimator i s (prefixTuple X (sampleSize i s) ω) p)
      atTop (𝓝 ((frechetMeasure α).quantile p)) := by
  have hneglog_pos : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp.1 hp.2)
  have hcont : Continuous (fun y : ℝ ↦ (-Real.log p) ^ (-y)) :=
    (Real.continuous_const_rpow hneglog_pos.ne').comp continuous_neg
  have hq : (frechetMeasure α).quantile p = (-Real.log p) ^ (-(1 / α)) :=
    quantile_frechetMeasure hα hp
  filter_upwards [tendsto_frechetRatioStat_ae hα hindep hident hmeas hlaw hs] with ω hω
  rw [hq]
  have hcomp := (hcont.tendsto (1 / α)).comp hω
  refine hcomp.congr fun i ↦ ?_
  dsimp only [Function.comp_apply]
  rw [frechetStarQuantileEstimator_def, frechetRatioStat_apply]

end FrechetStrongConsistency

/-! ### 3. Strong Consistency in the Hill-Horror Case (Theorem 6(i)–(ii)) -/

section HillHorrorStrongConsistency

/-- **Theorem 6(i)** (`arXiv:2007.14842v1`, line 202):
For fixed `s ≥ 2` and i.i.d. `HH(α)` random variables (`α > 0`), `Q_{i,s}^{HH*}` is strongly
consistent for `1 / α` as `i → ∞`. -/
theorem tendsto_hillHorrorRatioStat_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = hillHorrorMeasure α)
    {s : ℕ} (hs : 2 ≤ s) :
    ∀ᵐ ω ∂P, Tendsto (fun i : ℕ ↦ hillHorrorRatioStat X i s ω) atTop (𝓝 (1 / α)) := by
  have : IsProbabilityMeasure (hillHorrorMeasure α) := isProbabilityMeasure_hillHorrorMeasure hα
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  have hp1 : (1 : ℝ) / ((s : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos one_pos hs1_pos, (div_lt_one hs1_pos).mpr (by linarith)⟩
  have hp2 : (s : ℝ) / ((s : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hs_pos hs1_pos, (div_lt_one hs1_pos).mpr (by linarith)⟩
  obtain ⟨hcont, hstrict⟩ := continuous_and_strictMonoOn_cdf_hillHorrorMeasure hα
  have hsub : cdf (hillHorrorMeasure α) ⁻¹' Ioo 0 1 ⊆ Ioi 0 := by
    intro x hx
    by_contra hle
    have hle' : x ≤ 0 := not_lt.mp hle
    have hc0 : cdf (hillHorrorMeasure α) x = 0 := cdf_hillHorrorMeasure_of_nonpos hα hle'
    rw [mem_preimage, hc0] at hx
    exact lt_irrefl 0 hx.1
  have hmono : StrictMonoOn (cdf (hillHorrorMeasure α))
      (cdf (hillHorrorMeasure α) ⁻¹' Ioo 0 1) := hstrict.mono hsub
  have hq1_pos : 0 < (hillHorrorMeasure α).quantile (1 / ((s : ℝ) + 1)) := by
    rw [quantile_hillHorrorMeasure hα hp1, hillHorrorQuantileFun_def]
    exact div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr hp1.2) (by linarith [hp1.1])))
      (Real.rpow_pos_of_pos (sub_pos.mpr hp1.2) _)
  have hq2_pos : 0 < (hillHorrorMeasure α).quantile ((s : ℝ) / ((s : ℝ) + 1)) := by
    rw [quantile_hillHorrorMeasure hα hp2, hillHorrorQuantileFun_def]
    exact div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr hp2.2) (by linarith [hp2.1])))
      (Real.rpow_pos_of_pos (sub_pos.mpr hp2.2) _)
  have hlog := tendsto_logOrderStatRatio_ae hcont hmono hindep hident hmeas hlaw hs hq1_pos hq2_pos
  have hlogs_pos : 0 < Real.log s := Real.log_pos (by exact_mod_cast (show 1 < s by omega))
  filter_upwards [hlog] with ω hω
  rw [log_quantile_ratio_hillHorrorMeasure hα hs] at hω
  have hdiv := (hω.sub_const (frechetShiftConst s)).div_const (Real.log s)
  have hlim :
      (((1 / α) * Real.log s + frechetShiftConst s) - frechetShiftConst s) /
        Real.log s = 1 / α := by
    field_simp [hlogs_pos.ne']
    ring
  rw [hlim] at hdiv
  refine hdiv.congr fun i ↦ ?_
  rw [hillHorrorRatioStat_apply, hillHorrorRatioEstimator_def]

/-- **Theorem 6(ii)** (`arXiv:2007.14842v1`, line 203):
For fixed `s ≥ 2`, `p ∈ (0, 1)`, and i.i.d. `HH(α)` random variables (`α > 0`), the extreme
quantile estimator `(\hat{F}_{i,s,HH}^←)^*(p) = -log(1 - p) / (1 - p) ^ Q_{i,s}^{HH*}`
converges almost surely to `F_X^←(p)` as `i → ∞`. -/
theorem tendsto_hillHorrorStarQuantileEstimator_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = hillHorrorMeasure α)
    {s : ℕ} (hs : 2 ≤ s) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun i : ℕ ↦ hillHorrorStarQuantileEstimator i s (prefixTuple X (sampleSize i s) ω) p)
      atTop (𝓝 ((hillHorrorMeasure α).quantile p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hcont : Continuous (fun y : ℝ ↦ -Real.log (1 - p) / (1 - p) ^ y) :=
    continuous_const.div (Real.continuous_const_rpow h1p.ne') fun y ↦
      (Real.rpow_pos_of_pos h1p y).ne'
  have hq : (hillHorrorMeasure α).quantile p = -Real.log (1 - p) / (1 - p) ^ (1 / α) := by
    rw [quantile_hillHorrorMeasure hα hp, hillHorrorQuantileFun_def]
  filter_upwards [tendsto_hillHorrorRatioStat_ae hα hindep hident hmeas hlaw hs] with ω hω
  rw [hq]
  have hcomp := (hcont.tendsto (1 / α)).comp hω
  refine hcomp.congr fun i ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hillHorrorStarQuantileEstimator_def, hillHorrorRatioStat_apply]

end HillHorrorStrongConsistency

/-! ### 4. Canonical Product-Space Non-Vacuity Witnesses -/

section ProductSpaceWitnesses

/-- Canonical product-space i.i.d. witness on
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ frechetMeasure α))` with coordinate projections
`X j ω = ω j`, jointly satisfying all hypotheses of Theorems 4 and 5 for any `α > 0`. -/
theorem exists_frechet_iid_sample {α : ℝ} (hα : 0 < α) :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ j, IdentDistrib (X j) (X 0) P P) ∧
      (∀ j, Measurable (X j)) ∧
      P.map (X 0) = frechetMeasure α := by
  have : IsProbabilityMeasure (frechetMeasure α) := isProbabilityMeasure_frechetMeasure hα
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ frechetMeasure α
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmeas : ∀ j, Measurable (X j) := fun j ↦ measurable_pi_apply j
  have hindep : iIndepFun X P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ frechetMeasure α)
  have hlaw : ∀ j, HasLaw (X j) (frechetMeasure α) P := fun j ↦
    { aemeasurable := (hmeas j).aemeasurable
      map_eq := Measure.infinitePi_map_eval (fun _ : ℕ ↦ frechetMeasure α) j }
  exact ⟨P, X, inferInstance, hindep, fun j ↦ (hlaw j).identDistrib (hlaw 0),
    hmeas, Measure.infinitePi_map_eval (fun _ : ℕ ↦ frechetMeasure α) 0⟩

/-- Canonical product-space i.i.d. witness on
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ hillHorrorMeasure α))` with coordinate projections
`X j ω = ω j`, jointly satisfying all hypotheses of Theorem 6 for any `α > 0`. -/
theorem exists_hillHorror_iid_sample {α : ℝ} (hα : 0 < α) :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ j, IdentDistrib (X j) (X 0) P P) ∧
      (∀ j, Measurable (X j)) ∧
      P.map (X 0) = hillHorrorMeasure α := by
  have : IsProbabilityMeasure (hillHorrorMeasure α) := isProbabilityMeasure_hillHorrorMeasure hα
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ hillHorrorMeasure α
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmeas : ∀ j, Measurable (X j) := fun j ↦ measurable_pi_apply j
  have hindep : iIndepFun X P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ hillHorrorMeasure α)
  have hlaw : ∀ j, HasLaw (X j) (hillHorrorMeasure α) P := fun j ↦
    { aemeasurable := (hmeas j).aemeasurable
      map_eq := Measure.infinitePi_map_eval (fun _ : ℕ ↦ hillHorrorMeasure α) j }
  exact ⟨P, X, inferInstance, hindep, fun j ↦ (hlaw j).identDistrib (hlaw 0),
    hmeas, Measure.infinitePi_map_eval (fun _ : ℕ ↦ hillHorrorMeasure α) 0⟩

end ProductSpaceWitnesses

end Papers.arxiv_2007_14842
