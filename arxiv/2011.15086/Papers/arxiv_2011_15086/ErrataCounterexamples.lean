module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "A randomised trapezoidal
   quadrature", arXiv:2011.15086 (v3), https://arxiv.org/abs/2011.15086v3. Original paper
   copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15086.Defs
public import Papers.arxiv_2011_15086.ClassicalTrapezoidal
public import Papers.arxiv_2011_15086.Examples

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Machine-Checked Counterexamples for Statement Discrepancies

This module provides compiling counterexamples on genuine carriers backing the typographical and
notational discrepancies recorded in `README.md ## Formalization Notes` for Yue Wu,
*A randomised trapezoidal quadrature* (`arXiv:2011.15086v3`), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_15086.erratum1_sigma_one_slobodeckij_not_integrableOn`: exhibits a function
  in $W^{1, 2}(0, 1; \mathbb{R})$ whose Slobodeckij kernel at $\sigma = 1$ fails to be integrable
  on $(0, 1)^2$.
* `Papers.arxiv_2011_15086.erratum2_ctq_subinterval_prefactor_and_sign`: verifies on
  $g(t) = t^2$ with $N = 1$ that the factor $1/2$ in Eq. (7) and leading $+$ sign in Eq. (8) are
  typographical slips.
* `Papers.arxiv_2011_15086.erratum3_markov_exponent_not_summable`: exhibits a summable step-size
  sequence $h_m = (m + 2)^{-2} \in (0, 1)$ with $p = 2$ and $\epsilon = 1 / 4 \in (0, 1 / 2)$ for
  which $\sum_m h_m^{p \epsilon}$ diverges.
* `Papers.arxiv_2011_15086.erratum4_powerExample_sigma_two_invalid`: verifies that $\sigma = 2$
  lies in $(1, \frac{1}{2} + \frac{7}{4})$ yet violates the standing condition $\sigma < 2$ of
  Eq. (3)'s first-derivative Slobodeckij carrier.

## Source correspondence

* `README.md ## Formalization Notes`, Sections 1–4 (`main_v3.tex`, Sections 1, 3.1, 3.2, 3.3).

## Formalization notes

* Each theorem in this file corresponds 1-to-1 with Sections 1–4 of
  `README.md ## Formalization Notes`.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2011_15086

section ErrataCounterexamples

private theorem norm_toLp_fin1_err (x : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ x) : EuclideanSpace ℝ (Fin 1))‖ = |x| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private theorem lintegral_Ioo_of_intervalIntegral_err {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_nonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f x) (hf_int : IntervalIntegrable f volume a b) :
    ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  have h_int_Ioo : IntegrableOn f (Set.Ioo a b) volume :=
    hf_int.1.mono_set Set.Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal h_int_Ioo
      (ae_restrict_of_forall_mem measurableSet_Ioo hf_nonneg),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]

private def logDerivExample (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ if 0 < t ∧ t < 1 then t ^ (-1 / 2 : ℝ) / Real.log (2 / t) else 0)

private def logPrimExample (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  ∫ s in (0 : ℝ)..t, logDerivExample s

private theorem norm_logDerivExample_sq (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖logDerivExample t‖ ^ (2 : ℝ) = t⁻¹ / Real.log (2 / t) ^ 2 := by
  have hlog_pos : 0 < Real.log (2 / t) :=
    Real.log_pos (by rw [one_lt_div ht.1]; linarith [ht.2])
  have hval : logDerivExample t =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ t ^ (-1 / 2 : ℝ) / Real.log (2 / t)) := by
    ext i; fin_cases i; simp [logDerivExample, ht.1, ht.2]
  rw [hval, norm_toLp_fin1_err, Real.rpow_two, sq_abs, div_pow,
    ← Real.rpow_natCast (t ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul ht.1.le,
    show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private theorem hasDerivAt_inv_log_div {c t : ℝ} (hc : 0 < c) (ht0 : 0 < t) (htc : t < c) :
    HasDerivAt (fun x : ℝ ↦ (Real.log (c / x))⁻¹) (t⁻¹ / Real.log (c / t) ^ 2) t := by
  have hct_ne : (c / t : ℝ) ≠ 0 := (div_pos hc ht0).ne'
  have hlog_ne : Real.log (c / t) ≠ 0 :=
    (Real.log_pos (by rw [one_lt_div ht0]; exact htc)).ne'
  have hdiv_eq : (fun x : ℝ ↦ c / x) = fun x : ℝ ↦ c * x⁻¹ := by
    ext x; rw [div_eq_mul_inv]
  have hdiv : HasDerivAt (fun x : ℝ ↦ c / x) (c * (-1 / t ^ 2)) t := by
    rw [hdiv_eq]
    exact ((hasDerivAt_id t).inv ht0.ne').const_mul c
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (c / x)) ((c / t)⁻¹ * (c * (-1 / t ^ 2))) t :=
    (Real.hasDerivAt_log hct_ne).comp t hdiv
  refine (hlog.inv hlog_ne).congr_deriv ?_
  field_simp [hc.ne', ht0.ne', hlog_ne]

private theorem hasDerivAt_log_log_div {c t : ℝ} (hc : 0 < c) (ht0 : 0 < t) (htc : t < c) :
    HasDerivAt (fun x : ℝ ↦ Real.log (Real.log (c / x))) (-(t * Real.log (c / t))⁻¹) t := by
  have hct_ne : (c / t : ℝ) ≠ 0 := (div_pos hc ht0).ne'
  have hlog_pos : 0 < Real.log (c / t) :=
    Real.log_pos (by rw [one_lt_div ht0]; exact htc)
  have hdiv_eq : (fun x : ℝ ↦ c / x) = fun x : ℝ ↦ c * x⁻¹ := by
    ext x; rw [div_eq_mul_inv]
  have hdiv : HasDerivAt (fun x : ℝ ↦ c / x) (c * (-1 / t ^ 2)) t := by
    rw [hdiv_eq]
    exact ((hasDerivAt_id t).inv ht0.ne').const_mul c
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (c / x)) ((c / t)⁻¹ * (c * (-1 / t ^ 2))) t :=
    (Real.hasDerivAt_log hct_ne).comp t hdiv
  refine ((Real.hasDerivAt_log hlog_pos.ne').comp t hlog).congr_deriv ?_
  field_simp [hc.ne', ht0.ne', hlog_pos.ne']

private theorem intervalIntegral_norm_logDerivExample_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ t in a..1, ‖logDerivExample t‖ ^ (2 : ℝ) =
      (Real.log 2)⁻¹ - (Real.log (2 / a))⁻¹ := by
  have hcont_on : ContinuousOn (fun t ↦ t⁻¹ / Real.log (2 / t) ^ 2) (Set.Icc a 1) := by
    intro t ht
    have ht_pos : 0 < t := ha0.trans_le ht.1
    have hlog_ne : Real.log (2 / t) ≠ 0 :=
      (Real.log_pos (by rw [one_lt_div ht_pos]; linarith [ht.2])).ne'
    exact (continuousAt_id.inv₀ ht_pos.ne').div
      ((Real.continuousAt_log (div_pos zero_lt_two ht_pos).ne').comp
        (continuousAt_const.div continuousAt_id ht_pos.ne') |>.pow 2)
      (pow_ne_zero 2 hlog_ne) |>.continuousWithinAt
  have heq_int : ∫ t in a..1, ‖logDerivExample t‖ ^ (2 : ℝ) =
      ∫ t in a..1, t⁻¹ / Real.log (2 / t) ^ 2 := by
    rw [intervalIntegral.integral_of_le ha1.le, intervalIntegral.integral_of_le ha1.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      norm_logDerivExample_sq t ⟨ha0.trans ht.1, ht.2⟩
  rw [heq_int, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ by
      rw [Set.uIcc_of_le ha1.le] at ht
      exact hasDerivAt_inv_log_div zero_lt_two (ha0.trans_le ht.1) (by linarith [ht.2]))
    (hcont_on.intervalIntegrable_of_Icc ha1.le), div_one]

/-- Counterexample for `README.md ## Formalization Notes` §1: at the boundary $\sigma = 1$, there
exists a function in
$W^{1, 2}(0, 1; \mathbb{R})$ whose Slobodeckij kernel at $\sigma = 1$
(`‖g'(s) - g'(t)‖^2 / |s - t|`) is not integrable on $(0, 1)^2$. -/
theorem erratum1_sigma_one_slobodeckij_not_integrableOn :
    ∃ (g g' : ℝ → EuclideanSpace ℝ (Fin 1)),
      HasFracSobolevReg g g' 1 1 2 ∧
      ¬ IntegrableOn
        (fun q : ℝ × ℝ ↦
          ‖g' q.1 - g' q.2‖ ^ (2 : ℝ) / |q.1 - q.2| ^ (1 + (1 - 1) * (2 : ℝ)))
        (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) (volume.prod volume) := by
  have hmeas : Measurable logDerivExample := by
    have h1 : Measurable fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) / Real.log (2 / t) :=
      (measurable_id.pow_const _).div
        (Real.measurable_log.comp (measurable_const.div measurable_id))
    have hite : Measurable fun t : ℝ ↦
        if 0 < t ∧ t < 1 then t ^ (-1 / 2 : ℝ) / Real.log (2 / t) else 0 :=
      Measurable.ite (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)) h1 measurable_const
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.measurable.comp
      (Measurable.of_eval fun _ ↦ hite)
  have hsq_int :
      IntegrableOn (fun t ↦ ‖logDerivExample t‖ ^ (2 : ℝ)) (Set.Ioo 0 1) volume := by
    have hnonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ‖logDerivExample t‖ ^ (2 : ℝ) :=
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hint_lim : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (‖logDerivExample t‖ ^ (2 : ℝ)) ≤ ENNReal.ofReal (Real.log 2)⁻¹ := by
      have hmono : ∀ n : ℕ, ∫⁻ t in Set.Ioo (1 / ((n : ℝ) + 2)) 1,
          ENNReal.ofReal (‖logDerivExample t‖ ^ (2 : ℝ)) ≤ ENNReal.ofReal (Real.log 2)⁻¹ := by
        intro n
        set a : ℝ := 1 / ((n : ℝ) + 2)
        have ha0 : 0 < a := by positivity
        have ha1 : a < 1 := by rw [div_lt_one (by positivity)]; linarith
        have hcont_on : ContinuousOn (fun t ↦ t⁻¹ / Real.log (2 / t) ^ 2) (Set.Icc a 1) := by
          intro t ht
          have ht_pos : 0 < t := ha0.trans_le ht.1
          have hlog_ne : Real.log (2 / t) ≠ 0 :=
            (Real.log_pos (by rw [one_lt_div ht_pos]; linarith [ht.2])).ne'
          exact (continuousAt_id.inv₀ ht_pos.ne').div
            ((Real.continuousAt_log (div_pos zero_lt_two ht_pos).ne').comp
              (continuousAt_const.div continuousAt_id ht_pos.ne') |>.pow 2)
            (pow_ne_zero 2 hlog_ne) |>.continuousWithinAt
        have hint_ab :
            IntervalIntegrable (fun t ↦ ‖logDerivExample t‖ ^ (2 : ℝ)) volume a 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha1.le]
          refine IntegrableOn.congr_fun
            (hcont_on.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) ?_ measurableSet_Ioo
          intro t ht
          exact (norm_logDerivExample_sq t ⟨ha0.trans ht.1, ht.2⟩).symm
        rw [lintegral_Ioo_of_intervalIntegral_err ha1.le
          (fun t ht ↦ hnonneg t ⟨ha0.trans ht.1, ht.2⟩) hint_ab,
          intervalIntegral_norm_logDerivExample_sq ha0 ha1]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlog_a_pos : 0 < Real.log (2 / a) :=
          Real.log_pos (by rw [one_lt_div ha0]; linarith)
        linarith [inv_nonneg.mpr hlog_a_pos.le]
      have hunion : Set.Ioo (0 : ℝ) 1 = ⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 2)) 1 := by
        ext t; simp only [Set.mem_Ioo, Set.mem_iUnion]
        constructor
        · rintro ⟨ht0, ht1⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / t)
          refine ⟨n, ?_, ht1⟩
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (n : ℝ) * t := (div_lt_iff₀ ht0).mp hn
          nlinarith
        · rintro ⟨n, h1, h2⟩
          exact ⟨lt_trans (by positivity) h1, h2⟩
      rw [hunion]
      have hmon_sets : Monotone fun n : ℕ ↦ Set.Ioo (1 / ((n : ℝ) + 2)) 1 := by
        intro m n _
        refine Set.Ioo_subset_Ioo_left ?_
        gcongr
      set g_enn : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (‖logDerivExample t‖ ^ (2 : ℝ))
      have hind_union :
          (⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 2)) 1).indicator g_enn =
          ⨆ n : ℕ, (Set.Ioo (1 / ((n : ℝ) + 2)) 1).indicator g_enn := by
        ext t
        rw [iSup_apply]
        by_cases ht : t ∈ ⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 2)) 1
        · rw [Set.indicator_of_mem ht]
          obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp ht
          refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le' (fun _ _ ↦ le_rfl)
            (fun _ _ ↦ zero_le) t)
          calc g_enn t
              = (Set.Ioo (1 / ((n₀ : ℝ) + 2)) 1).indicator g_enn t :=
                (Set.indicator_of_mem hn₀ g_enn).symm
            _ ≤ ⨆ n : ℕ, (Set.Ioo (1 / ((n : ℝ) + 2)) 1).indicator g_enn t :=
                le_iSup (fun n : ℕ ↦ (Set.Ioo (1 / ((n : ℝ) + 2)) 1).indicator g_enn t) n₀
        · rw [Set.indicator_of_notMem ht]
          have hzero : ∀ n : ℕ, (Set.Ioo (1 / ((n : ℝ) + 2)) 1).indicator g_enn t = 0 := fun n ↦
            Set.indicator_of_notMem (fun hn ↦ ht (Set.mem_iUnion.mpr ⟨n, hn⟩)) g_enn
          simp_rw [hzero]
          simp
      rw [← lintegral_indicator (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo), hind_union]
      simp_rw [iSup_apply]
      rw [MeasureTheory.lintegral_iSup
        (fun _ ↦ (hmeas.norm.pow_const 2).ennreal_ofReal.indicator measurableSet_Ioo)
        (fun m n hmn t ↦ Set.indicator_le_indicator_of_subset (hmon_sets hmn)
          (fun _ ↦ zero_le) t)]
      simp_rw [lintegral_indicator (α := ℝ) measurableSet_Ioo]
      exact iSup_le hmono
    exact ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo hnonneg)).mpr
        (lt_of_le_of_lt hint_lim ENNReal.ofReal_lt_top)⟩
  refine ⟨logPrimExample, logDerivExample, ?_, ?_⟩
  · have hsq_int_restrict :
        Integrable (fun t ↦ ‖logDerivExample t‖ ^ (ENNReal.ofReal 2).toReal)
          (volume.restrict (Set.Ioo 0 1)) := by
      rw [ENNReal.toReal_ofReal zero_le_two]
      exact hsq_int
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hlp : MemLp logDerivExample (ENNReal.ofReal 2) (volume.restrict (Set.Ioo 0 1)) :=
      (integrable_norm_rpow_iff hmeas.aestronglyMeasurable
        (by norm_num) ENNReal.ofReal_ne_top).mp hsq_int_restrict
    have hint_ioo : IntegrableOn logDerivExample (Set.Ioo 0 1) volume :=
      hlp.integrable (by norm_num)
    have hint_g' : IntervalIntegrable logDerivExample volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_ioo
    have hint_all : Integrable logDerivExample volume := by
      rw [← integrableOn_univ, ← Set.union_compl_self (Set.Ioo (0 : ℝ) 1)]
      refine hint_ioo.union
        (IntegrableOn.congr_fun integrableOn_zero ?_ measurableSet_Ioo.compl)
      intro t ht
      ext i
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at ht
      simp only [logDerivExample, WithLp.ofLp_toLp]
      split_ifs with hcond
      · rcases ht with hle | hge <;> linarith [hcond.1, hcond.2]
      · rfl
    have hftc : ∀ a b, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
        logPrimExample b - logPrimExample a = ∫ t in a..b, logDerivExample t := by
      intro a b ha hb
      have h0a : IntervalIntegrable logDerivExample volume 0 a := hint_all.intervalIntegrable
      have hab : IntervalIntegrable logDerivExample volume a b := hint_all.intervalIntegrable
      dsimp only [logPrimExample]
      rw [← intervalIntegral.integral_add_adjacent_intervals h0a hab, add_sub_cancel_left]
    have hcont_g : ContinuousOn logPrimExample (Set.Icc 0 1) :=
      ((intervalIntegral.continuous_primitive fun a b ↦ hint_all.intervalIntegrable) 0).continuousOn
    refine ⟨zero_lt_one, le_rfl, one_lt_two, le_rfl, hcont_g, hint_g', hftc, ?_, hsq_int,
      fun h ↦ absurd h (lt_irrefl 1)⟩
    have hcont_norm : ContinuousOn (fun t ↦ ‖logPrimExample t‖ ^ (2 : ℝ)) (Set.Icc 0 1) :=
      hcont_g.norm.rpow_const fun _ _ ↦ Or.inr zero_le_two
    exact hcont_norm.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · intro hint_prod
    set K_ker : ℝ × ℝ → ℝ := fun q ↦
      ‖logDerivExample q.1 - logDerivExample q.2‖ ^ (2 : ℝ) /
        |q.1 - q.2| ^ (1 + (1 - 1) * (2 : ℝ))
    have hK_nonneg : ∀ q, 0 ≤ K_ker q := fun _ ↦
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    set B : ℝ := ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1, K_ker q
    have hB_lint : ∫⁻ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1, ENNReal.ofReal (K_ker q) =
        ENNReal.ofReal B :=
      (ofReal_integral_eq_lintegral_ofReal hint_prod
        (ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
          fun q _ ↦ hK_nonneg q)).symm
    set M : ℝ := 4 * (max B 0 + 1) + Real.log (Real.log 524288)
    set a : ℝ := 131072 * Real.exp (-Real.exp M)
    have ha0 : 0 < a := by positivity
    have hM_gt : Real.log (Real.log 524288) < M := by
      dsimp only [M]; linarith [le_max_right B 0]
    have hexpM_gt : Real.log 524288 < Real.exp M := by
      have h16 : (0 : ℝ) < Real.log 524288 := Real.log_pos (by norm_num)
      calc Real.log 524288 = Real.exp (Real.log (Real.log 524288)) := (Real.exp_log h16).symm
        _ < Real.exp M := Real.exp_lt_exp.mpr hM_gt
    have ha_lt_quarter : a < 1 / 4 := by
      have h524_lt : (524288 : ℝ) < Real.exp (Real.exp M) := by
        calc (524288 : ℝ) = Real.exp (Real.log 524288) := (Real.exp_log (by norm_num)).symm
          _ < Real.exp (Real.exp M) := Real.exp_lt_exp.mpr hexpM_gt
      dsimp only [a]
      rw [Real.exp_neg]
      have : 131072 * (Real.exp (Real.exp M))⁻¹ < 131072 * (524288 : ℝ)⁻¹ :=
        mul_lt_mul_of_pos_left (inv_strictAnti₀ (by norm_num) h524_lt) (by norm_num)
      linarith
    have h_inner_lb : ∀ s ∈ Set.Ioo a (1 / 4),
        ENNReal.ofReal ((1 / 4) / (s * Real.log (131072 / s))) ≤
          ∫⁻ t in Set.Ioo 0 (s / 65536), ENNReal.ofReal (K_ker (s, t)) := by
      intro s hs
      have hs0 : 0 < s := ha0.trans hs.1
      have hs1 : s < 1 := by linarith [hs.2]
      have hs4_pos : 0 < s / 65536 := by positivity
      have hs4_lt1 : s / 65536 < 1 := by linarith
      set G : ℝ → ℝ := fun t ↦ (1 / 4) * (t⁻¹ / Real.log (2 / t) ^ 2) / s
      have hG_nonneg : ∀ t ∈ Set.Ioo 0 (s / 65536), 0 ≤ G t := by
        intro t ht
        have := ht.1
        positivity
      have hG_int : IntervalIntegrable G volume 0 (s / 65536) := by
        have hsub_ioo : Set.Ioo (0 : ℝ) (s / 65536) ⊆ Set.Ioo 0 1 :=
          Set.Ioo_subset_Ioo_right hs4_lt1.le
        have h1 :
            IntegrableOn (fun t ↦ ‖logDerivExample t‖ ^ (2 : ℝ)) (Set.Ioo 0 (s / 65536)) volume :=
          hsq_int.mono_set hsub_ioo
        have h2 : IntegrableOn (fun t ↦ (1 / 4) * (t⁻¹ / Real.log (2 / t) ^ 2) / s)
            (Set.Ioo 0 (s / 65536)) volume := by
          refine IntegrableOn.congr_fun (h1.const_mul ((1 / 4) / s)) ?_ measurableSet_Ioo
          intro t ht
          dsimp only
          rw [norm_logDerivExample_sq t ⟨ht.1, ht.2.trans hs4_lt1⟩]
          ring
        rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hs4_pos.le]
      have h_ptwise : ∀ t ∈ Set.Ioo 0 (s / 65536), G t ≤ K_ker (s, t) := by
        intro t ht
        have ht0 : 0 < t := ht.1
        have ht_lt_s4 : t < s / 65536 := ht.2
        have ht1 : t < 1 := ht_lt_s4.trans hs4_lt1
        have hlog_t_pos : 0 < Real.log (2 / t) :=
          Real.log_pos (by rw [one_lt_div ht0]; linarith)
        have hlog_s_pos : 0 < Real.log (2 / s) :=
          Real.log_pos (by rw [one_lt_div hs0]; linarith)
        have hterm_s_le : s ^ (-1 / 2 : ℝ) / Real.log (2 / s) ≤
            (1 / 2) * (t ^ (-1 / 2 : ℝ) / Real.log (2 / t)) := by
          set u : ℝ := (s / t) ^ (1 / 4 : ℝ)
          have hu0 : 0 < u := by positivity
          have hu4 : u ^ (4 : ℝ) = s / t := by
            dsimp only [u]
            rw [← Real.rpow_mul (by positivity)]
            norm_num
          have hu_gt_16 : 16 < u := by
            have h16_4 : (16 : ℝ) ^ (4 : ℝ) = 65536 := by norm_num
            have hst_gt : (16 : ℝ) ^ (4 : ℝ) < u ^ (4 : ℝ) := by
              rw [h16_4, hu4, lt_div_iff₀ ht0]
              linarith
            by_contra hle
            push Not at hle
            exact not_lt.mpr (Real.rpow_le_rpow hu0.le hle (by norm_num)) hst_gt
          have hlog_u_lt : Real.log u < u := by
            linarith [Real.log_le_sub_one_of_pos hu0]
          have hlog_2t_lt : Real.log (2 / t) < Real.log (2 / s) + 4 * u := by
            have h2t_eq : 2 / t = (2 / s) * u ^ (4 : ℝ) := by
              rw [hu4]; field_simp [hs0.ne', ht0.ne']
            rw [h2t_eq, Real.log_mul (by positivity) (by positivity), Real.log_rpow hu0]
            linarith
          have hlog_2s_gt1 : 1 < Real.log (2 / s) := by
            have h_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
              linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
            rw [Real.exp_neg] at h_half
            have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
              rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h_half
              linarith
            have hexp1_le4 : Real.exp 1 ≤ 4 := by
              calc Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
                    rw [← Real.exp_add]; norm_num
                _ ≤ 2 * 2 := mul_self_le_mul_self (Real.exp_pos _).le hexp_half_le
                _ = 4 := by norm_num
            have h1_le_log4 : 1 ≤ Real.log 4 :=
              (Real.le_log_iff_exp_le (by norm_num)).mpr hexp1_le4
            have hlog4_lt8 : Real.log 4 < Real.log 8 :=
              Real.log_lt_log (by norm_num) (by norm_num)
            have hlog8_le : Real.log 8 ≤ Real.log (2 / s) :=
              Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hs0]; linarith [hs.2])
            linarith
          have hu2_gt : 16 < u ^ 2 := by nlinarith
          have hlog_2t_le : Real.log (2 / t) ≤ (1 / 2) * u ^ 2 * Real.log (2 / s) := by
            nlinarith
          have hu2_eq : u ^ 2 = s ^ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) := by
            dsimp only [u]
            rw [← Real.rpow_natCast ((s / t) ^ (1 / 4 : ℝ)) 2,
              ← Real.rpow_mul (by positivity),
              show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num,
              div_eq_mul_inv, Real.mul_rpow hs0.le (inv_nonneg.mpr ht0.le),
              Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le,
              show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
          have hs_cancel : s ^ (-1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) = 1 := by
            rw [← Real.rpow_add hs0, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]
          have hcross : s ^ (-1 / 2 : ℝ) * Real.log (2 / t) ≤
              ((1 / 2) * t ^ (-1 / 2 : ℝ)) * Real.log (2 / s) := by
            have hmul := mul_le_mul_of_nonneg_left hlog_2t_le (Real.rpow_nonneg hs0.le (-1 / 2 : ℝ))
            rw [hu2_eq] at hmul
            calc s ^ (-1 / 2 : ℝ) * Real.log (2 / t)
                ≤ s ^ (-1 / 2 : ℝ) * ((1 / 2) * (s ^ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) *
                    Real.log (2 / s)) := hmul
              _ = (1 / 2) * (s ^ (-1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) * t ^ (-1 / 2 : ℝ) *
                    Real.log (2 / s) := by ring
              _ = ((1 / 2) * t ^ (-1 / 2 : ℝ)) * Real.log (2 / s) := by rw [hs_cancel]; ring
          rw [← mul_div_assoc, div_le_div_iff₀ hlog_s_pos hlog_t_pos]
          exact hcross
        have ht_term_nonneg : 0 ≤ t ^ (-1 / 2 : ℝ) / Real.log (2 / t) := by positivity
        have hdiff_lb : (1 / 2) * (t ^ (-1 / 2 : ℝ) / Real.log (2 / t)) ≤
            ‖logDerivExample s - logDerivExample t‖ := by
          have hsub_eq : logDerivExample s - logDerivExample t =
              WithLp.toLp 2 (fun _ : Fin 1 ↦
                s ^ (-1 / 2 : ℝ) / Real.log (2 / s) - t ^ (-1 / 2 : ℝ) / Real.log (2 / t)) := by
            ext i; fin_cases i; simp [logDerivExample, hs0, hs1, ht0, ht1]
          rw [hsub_eq, norm_toLp_fin1_err, abs_of_nonpos (by linarith)]
          linarith
        have hnum_lb : (1 / 4) * (t⁻¹ / Real.log (2 / t) ^ 2) ≤
            ‖logDerivExample s - logDerivExample t‖ ^ (2 : ℝ) := by
          have hsq := pow_le_pow_left₀ (by positivity) hdiff_lb 2
          rw [← Real.rpow_natCast ‖logDerivExample s - logDerivExample t‖ 2] at hsq
          have hval_sq : ((1 / 2) * (t ^ (-1 / 2 : ℝ) / Real.log (2 / t))) ^ 2 =
              (1 / 4) * (t⁻¹ / Real.log (2 / t) ^ 2) := by
            rw [mul_pow, div_pow, div_pow, ← Real.rpow_natCast (t ^ (-1 / 2 : ℝ)) 2,
              ← Real.rpow_mul ht0.le, show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num,
              Real.rpow_neg_one]
            ring
          linarith
        have hden_eq : |s - t| ^ (1 + (1 - 1) * (2 : ℝ)) = s - t := by
          rw [show (1 : ℝ) + (1 - 1) * 2 = 1 by norm_num, Real.rpow_one,
            abs_of_pos (by linarith)]
        dsimp only [G, K_ker]
        rw [hden_eq]
        exact div_le_div₀ (by positivity) hnum_lb (by linarith) (by linarith)
      have hG_val : ∫ t in (0 : ℝ)..(s / 65536), G t =
          (1 / 4) / (s * Real.log (131072 / s)) := by
        have h2s4 : 2 / (s / 65536) = 131072 / s := by ring
        have h_eq_part : ∫ t in (0 : ℝ)..(s / 65536), G t =
            ((1 / 4) / s) * ∫ t in (0 : ℝ)..(s / 65536), ‖logDerivExample t‖ ^ (2 : ℝ) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hs4_pos.le] at ht
          rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
          · have h0 : logDerivExample 0 = 0 := by ext i; simp [logDerivExample]
            simp [G, h0, Real.zero_rpow two_ne_zero]
          · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
            · rw [norm_logDerivExample_sq (s / 65536) ⟨hs4_pos, hs4_lt1⟩]
              dsimp only [G]; ring
            · rw [norm_logDerivExample_sq t ⟨ht_gt, ht_lt.trans hs4_lt1⟩]
              dsimp only [G]; ring
        have h01_val : ∫ t in (0 : ℝ)..1, ‖logDerivExample t‖ ^ (2 : ℝ) = (Real.log 2)⁻¹ := by
          have hlim : Filter.Tendsto (fun n : ℕ ↦ ∫ t in (1 / ((n : ℝ) + 2))..1,
              ‖logDerivExample t‖ ^ (2 : ℝ)) Filter.atTop (nhds (Real.log 2)⁻¹) := by
            have hformula : ∀ n : ℕ, ∫ t in (1 / ((n : ℝ) + 2))..1,
                ‖logDerivExample t‖ ^ (2 : ℝ) =
                (Real.log 2)⁻¹ - (Real.log (2 * ((n : ℝ) + 2)))⁻¹ := by
              intro n
              set an : ℝ := 1 / ((n : ℝ) + 2)
              have han0 : 0 < an := by positivity
              have han1 : an < 1 := by rw [div_lt_one (by positivity)]; linarith
              rw [intervalIntegral_norm_logDerivExample_sq han0 han1,
                show 2 / an = 2 * ((n : ℝ) + 2) by dsimp [an]; field_simp]
            simp_rw [hformula]
            have h_tend_zero : Filter.Tendsto (fun n : ℕ ↦ (Real.log (2 * ((n : ℝ) + 2)))⁻¹)
                Filter.atTop (nhds 0) := by
              refine tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp ?_)
              exact Filter.Tendsto.const_mul_atTop zero_lt_two
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.sub h_tend_zero
          have hlim2 : Filter.Tendsto (fun n : ℕ ↦ ∫ t in (1 / ((n : ℝ) + 2))..1,
              ‖logDerivExample t‖ ^ (2 : ℝ)) Filter.atTop
              (nhds (∫ t in (0 : ℝ)..1, ‖logDerivExample t‖ ^ (2 : ℝ))) := by
            set f : ℝ → ℝ := fun t ↦ ‖logDerivExample t‖ ^ (2 : ℝ)
            set F : ℕ → ℝ → ℝ := fun n t ↦ (Set.Ioo (1 / ((n : ℝ) + 2)) 1).indicator f t
            have heq_Fn : ∀ n : ℕ,
                (∫ t in (1 / ((n : ℝ) + 2))..1, f t) = ∫ t in Set.Ioo 0 1, F n t := by
              intro n
              set an : ℝ := 1 / ((n : ℝ) + 2)
              have han0 : 0 < an := by positivity
              have han1 : an < 1 := by rw [div_lt_one (by positivity)]; linarith
              rw [intervalIntegral.integral_of_le han1.le,
                MeasureTheory.integral_Ioc_eq_integral_Ioo,
                ← Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_left han0.le),
                ← MeasureTheory.setIntegral_indicator measurableSet_Ioo]
            have heq_f : (∫ t in (0 : ℝ)..1, f t) = ∫ t in Set.Ioo 0 1, f t := by
              rw [intervalIntegral.integral_of_le zero_le_one,
                MeasureTheory.integral_Ioc_eq_integral_Ioo]
            simp_rw [heq_Fn]
            rw [heq_f]
            refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence f
              (Filter.Eventually.of_forall fun n ↦ hsq_int.1.indicator measurableSet_Ioo)
              (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun t ↦ by
                dsimp only [F]
                by_cases ht : t ∈ Set.Ioo (1 / ((n : ℝ) + 2)) 1
                · rw [Set.indicator_of_mem ht,
                    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
                · rw [Set.indicator_of_notMem ht, norm_zero]
                  exact Real.rpow_nonneg (norm_nonneg _) _)
              hsq_int
              ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_))
            refine tendsto_nhds_of_eventually_eq ?_
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
            refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
            have hlt : 1 / ((n : ℝ) + 2) < t := by
              rw [div_lt_iff₀ (by positivity)]
              have h1 : 1 < (n : ℝ) * t :=
                (div_lt_iff₀ ht.1).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
              nlinarith [ht.1]
            change (Set.Ioo (1 / ((n : ℝ) + 2)) 1).indicator f t = f t
            exact Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hlt, ht.2⟩) f
          exact tendsto_nhds_unique hlim2 hlim
        have hs4_1_val : ∫ t in (s / 65536)..1, ‖logDerivExample t‖ ^ (2 : ℝ) =
            (Real.log 2)⁻¹ - (Real.log (131072 / s))⁻¹ := by
          rw [intervalIntegral_norm_logDerivExample_sq hs4_pos hs4_lt1, h2s4]
        have h0s4 : ∫ t in (0 : ℝ)..(s / 65536), ‖logDerivExample t‖ ^ (2 : ℝ) =
            (Real.log (131072 / s))⁻¹ := by
          have heq1 : (∫ t in (0 : ℝ)..1, ‖logDerivExample t‖ ^ (2 : ℝ)) =
              (∫ t in (0 : ℝ)..(s / 65536), ‖logDerivExample t‖ ^ (2 : ℝ)) +
                ∫ t in (s / 65536)..1, ‖logDerivExample t‖ ^ (2 : ℝ) :=
            (intervalIntegral.integral_add_adjacent_intervals
              ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs4_pos.le).mpr
                (hsq_int.mono_set (Set.Ioo_subset_Ioo_right hs4_lt1.le)))
              ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs4_lt1.le).mpr
                (hsq_int.mono_set (Set.Ioo_subset_Ioo_left hs4_pos.le)))).symm
          linarith
        rw [h_eq_part, h0s4]
        ring
      calc ENNReal.ofReal ((1 / 4) / (s * Real.log (131072 / s)))
          = ENNReal.ofReal (∫ t in (0 : ℝ)..(s / 65536), G t) := by rw [hG_val]
        _ = ∫⁻ t in Set.Ioo 0 (s / 65536), ENNReal.ofReal (G t) :=
            (lintegral_Ioo_of_intervalIntegral_err hs4_pos.le hG_nonneg hG_int).symm
        _ ≤ ∫⁻ t in Set.Ioo 0 (s / 65536), ENNReal.ofReal (K_ker (s, t)) :=
            setLIntegral_mono' measurableSet_Ioo fun t ht ↦
              ENNReal.ofReal_le_ofReal (h_ptwise t ht)
    set R : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Ioo a (1 / 4) ∧ q.2 ∈ Set.Ioo 0 (q.1 / 65536)}
    have hR_sub : R ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1 := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      exact ⟨⟨ha0.trans hs.1, by linarith [hs.2]⟩, ⟨ht.1, by linarith [ht.2, hs.2]⟩⟩
    have hR_meas : MeasurableSet R :=
      (measurable_fst (measurableSet_Ioo (a := a) (b := 1 / 4))).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd (measurable_fst.div_const 65536)))
    have hK_meas : Measurable K_ker :=
      ((hmeas.comp continuous_fst.measurable).sub
        (hmeas.comp continuous_snd.measurable)).norm.pow_const _ |>.div
        ((continuous_fst.sub continuous_snd).abs.measurable.pow_const _)
    have h_outer_cont : ContinuousOn (fun s : ℝ ↦ (1 / 4) / (s * Real.log (131072 / s)))
        (Set.Icc a (1 / 4)) := by
      intro s hs
      have hs_pos : 0 < s := ha0.trans_le hs.1
      have hlog_ne : Real.log (131072 / s) ≠ 0 :=
        (Real.log_pos (by rw [one_lt_div hs_pos]; linarith [hs.2])).ne'
      exact continuousAt_const.div
        (continuousAt_id.mul ((Real.continuousAt_log (div_pos (by norm_num) hs_pos).ne').comp
          (continuousAt_const.div continuousAt_id hs_pos.ne')))
        (mul_ne_zero hs_pos.ne' hlog_ne) |>.continuousWithinAt
    have h_outer_val : ∫ s in a..(1 / 4), (1 / 4) / (s * Real.log (131072 / s)) =
        (1 / 4) * (M - Real.log (Real.log 524288)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ by
          rw [Set.uIcc_of_le (a := a) (b := 1 / 4) ha_lt_quarter.le] at hs
          exact (hasDerivAt_log_log_div (c := 131072) (by norm_num) (ha0.trans_le hs.1)
            (by linarith [hs.2])).const_mul (-(1 / 4)) |>.congr_deriv
            (by rw [div_eq_mul_inv]; ring))
        (h_outer_cont.intervalIntegrable_of_Icc ha_lt_quarter.le)]
      have h8half : (131072 : ℝ) / (1 / 4) = 524288 := by norm_num
      have h8a : 131072 / a = Real.exp (Real.exp M) := by
        dsimp only [a]
        rw [Real.exp_neg]
        field_simp [Real.exp_ne_zero]
      rw [h8half, h8a, Real.log_exp, Real.log_exp]
      ring
    have h_R_lb : ENNReal.ofReal ((1 / 4) * (M - Real.log (Real.log 524288))) ≤
        ∫⁻ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1, ENNReal.ofReal (K_ker q) := by
      have hind_R : ∀ q : ℝ × ℝ,
          R.indicator (fun p ↦ ENNReal.ofReal (K_ker p)) q =
            (Set.Ioo a (1 / 4)).indicator (fun s ↦
              (Set.Ioo 0 (s / 65536)).indicator (fun t ↦ ENNReal.ofReal (K_ker (s, t))) q.2)
              q.1 := by
        intro ⟨s, t⟩
        by_cases hs : s ∈ Set.Ioo a (1 / 4)
        · by_cases ht : t ∈ Set.Ioo 0 (s / 65536)
          · have hmem : (s, t) ∈ R := ⟨hs, ht⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hs, Set.indicator_of_mem ht]
          · have hnot : (s, t) ∉ R := fun h ↦ ht h.2
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hs, Set.indicator_of_notMem ht]
        · have hnot : (s, t) ∉ R := fun h ↦ hs h.1
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs]
      have hcomm_ind : ∀ x : ℝ,
          (∫⁻ y, (Set.Ioo a (1 / 4)).indicator
            (fun s ↦ (Set.Ioo 0 (s / 65536)).indicator
              (fun t ↦ ENNReal.ofReal (K_ker (s, t))) y) x) =
          (Set.Ioo a (1 / 4)).indicator
            (fun s ↦ ∫⁻ y, (Set.Ioo 0 (s / 65536)).indicator
              (fun t ↦ ENNReal.ofReal (K_ker (s, t))) y) x := by
        intro x
        by_cases hx : x ∈ Set.Ioo a (1 / 4)
        · simp only [Set.indicator_of_mem hx]
        · simp only [Set.indicator_of_notMem hx, lintegral_zero]
      calc ENNReal.ofReal ((1 / 4) * (M - Real.log (Real.log 524288)))
          = ENNReal.ofReal (∫ s in a..(1 / 4), (1 / 4) / (s * Real.log (131072 / s))) := by
              rw [h_outer_val]
        _ = ∫⁻ s in Set.Ioo a (1 / 4),
              ENNReal.ofReal ((1 / 4) / (s * Real.log (131072 / s))) :=
              (lintegral_Ioo_of_intervalIntegral_err ha_lt_quarter.le
                (fun s hs ↦ by
                  have hs_pos : 0 < s := ha0.trans hs.1
                  have hlog_pos : 0 < Real.log (131072 / s) :=
                    Real.log_pos (by rw [one_lt_div hs_pos]; linarith [hs.2])
                  positivity)
                (h_outer_cont.intervalIntegrable_of_Icc ha_lt_quarter.le)).symm
        _ ≤ ∫⁻ s in Set.Ioo a (1 / 4),
              ∫⁻ t in Set.Ioo 0 (s / 65536), ENNReal.ofReal (K_ker (s, t)) :=
              setLIntegral_mono' measurableSet_Ioo h_inner_lb
        _ = ∫⁻ q in R, ENNReal.ofReal (K_ker q) := by
              rw [← lintegral_indicator hR_meas]
              simp_rw [hind_R]
              rw [Measure.volume_eq_prod, lintegral_prod _ (by
                have hm : Measurable fun q : ℝ × ℝ ↦
                    (Set.Ioo a (1 / 4)).indicator (fun s ↦
                      (Set.Ioo 0 (s / 65536)).indicator
                        (fun t ↦ ENNReal.ofReal (K_ker (s, t))) q.2) q.1 := by
                  simp_rw [← hind_R]
                  exact hK_meas.ennreal_ofReal.indicator hR_meas
                exact hm.aemeasurable)]
              simp_rw [hcomm_ind, lintegral_indicator (α := ℝ) measurableSet_Ioo]
        _ ≤ ∫⁻ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1, ENNReal.ofReal (K_ker q) :=
              lintegral_mono_set hR_sub
    rw [hB_lint] at h_R_lb
    have hB_pos : 0 < B := by
      by_contra hB
      push Not at hB
      rw [ENNReal.ofReal_of_nonpos hB] at h_R_lb
      have hpos_lhs : (0 : ℝ) < (1 / 4) * (M - Real.log (Real.log 524288)) := by linarith
      exact not_lt.mpr h_R_lb (ENNReal.ofReal_pos.mpr hpos_lhs)
    have h_real_le : (1 / 4) * (M - Real.log (Real.log 524288)) ≤ B :=
      (ENNReal.ofReal_le_ofReal_iff hB_pos.le).mp h_R_lb
    dsimp only [M] at h_real_le
    linarith [le_max_left B 0]

/-- Counterexample for `README.md ## Formalization Notes` §2: on the quadratic polynomial
$g(t) = t^2$ on $[0, 1]$ with $N = 1$ ($h = 1$), the printed factor $1/2$ in Eq. (7) and leading
$+$ sign in Eq. (8) fail, whereas `ctqSubintervalE1` and `ctqSubintervalE2` match $I[g] - Q_1[g]$
exactly. -/
theorem erratum2_ctq_subinterval_prefactor_and_sign :
    let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t ^ 2)
    let g' : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ 2 * t)
    ctqSubintervalE1 g 1 1 0 = WithLp.toLp 2 (fun _ ↦ (1 / 12 : ℝ)) ∧
    (1 / 2 : ℝ) • ctqSubintervalE1 g 1 1 0 ≠ ctqSubintervalE1 g 1 1 0 ∧
    ctqSubintervalE2 g' 1 1 0 = WithLp.toLp 2 (fun _ ↦ (-1 / 4 : ℝ)) ∧
    exactIntegral g 1 - classicalTrapezoidal g 1 1 =
      ctqSubintervalE1 g 1 1 0 + ctqSubintervalE2 g' 1 1 0 ∧
    exactIntegral g 1 - classicalTrapezoidal g 1 1 ≠
      ctqSubintervalE1 g 1 1 0 - ctqSubintervalE2 g' 1 1 0 := by
  intro g g'
  let equiv1 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp equiv1.toContinuousLinearMap
  have hE1 : ctqSubintervalE1 g 1 1 0 = WithLp.toLp 2 (fun _ ↦ (1 / 12 : ℝ)) := by
    ext i; fin_cases i
    rw [ctqSubintervalE1_apply]
    have hnodes : gridNode 1 1 0 = 0 ∧ gridNode 1 1 1 = 1 ∧ gridMidpoint 1 1 0 = 1 / 2 := by
      simp [gridNode_apply, gridMidpoint_apply, gridStep_apply]
    rw [hnodes.1, hnodes.2.1, hnodes.2.2]
    have hint : IntervalIntegrable (fun t : ℝ ↦ g t - g (1 / 2)) volume 0 1 := by
      have hc : Continuous (fun t : ℝ ↦ g t - g (1 / 2)) :=
        (equiv1.symm.continuous.comp (continuous_pi fun _ ↦ continuous_pow 2)).sub continuous_const
      exact hc.intervalIntegrable 0 1
    have hcomm := proj0.intervalIntegral_comp_comm hint
    change proj0 (∫ t in (0 : ℝ)..1, (g t - g (1 / 2))) = 1 / 12
    rw [← hcomm]
    simp only [proj0, equiv1, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_apply, ContinuousLinearMap.proj_apply, g, WithLp.ofLp_sub,
      Pi.sub_apply]
    rw [intervalIntegral.integral_sub (continuous_pow 2 |>.intervalIntegrable 0 1)
      intervalIntegrable_const,
      integral_pow, intervalIntegral.integral_const]
    norm_num
  have hE2 : ctqSubintervalE2 g' 1 1 0 = WithLp.toLp 2 (fun _ ↦ (-1 / 4 : ℝ)) := by
    ext i; fin_cases i
    rw [ctqSubintervalE2_apply]
    have hnodes : gridNode 1 1 0 = 0 ∧ gridNode 1 1 1 = 1 ∧ gridMidpoint 1 1 0 = 1 / 2 ∧
        gridStep 1 1 = 1 := by
      simp [gridNode_apply, gridMidpoint_apply, gridStep_apply]
    rw [hnodes.1, hnodes.2.1, hnodes.2.2.1, hnodes.2.2.2]
    have hc : Continuous g' :=
      equiv1.symm.continuous.comp (continuous_pi fun _ ↦ continuous_const.mul continuous_id)
    have hcomm1 := proj0.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) (1 / 2) 0)
    have hcomm2 := proj0.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) (1 / 2) 1)
    change -(1 / 2 * (proj0 (∫ s in (1 / 2 : ℝ)..0, g' s) +
      proj0 (∫ s in (1 / 2 : ℝ)..1, g' s))) = -1 / 4
    rw [← hcomm1, ← hcomm2]
    simp only [proj0, equiv1, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_apply, ContinuousLinearMap.proj_apply, g']
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_id]
    norm_num
  have hdiff : exactIntegral g 1 - classicalTrapezoidal g 1 1 =
      WithLp.toLp 2 (fun _ ↦ (-1 / 6 : ℝ)) := by
    ext i; fin_cases i
    rw [WithLp.ofLp_sub, Pi.sub_apply, exactIntegral_apply, classicalTrapezoidal_apply]
    have hc : Continuous g :=
      equiv1.symm.continuous.comp (continuous_pi fun _ ↦ continuous_pow 2)
    have hcomm := proj0.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)
    change proj0 (∫ t in (0 : ℝ)..1, g t) -
      proj0 ((gridStep 1 1 / 2) •
        ∑ i ∈ Finset.range 1, (g (gridNode 1 1 i) + g (gridNode 1 1 (i + 1)))) = -1 / 6
    rw [← hcomm]
    simp only [proj0, equiv1, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_apply, ContinuousLinearMap.proj_apply, Finset.range_one,
      Finset.sum_singleton, gridStep_apply, gridNode_apply, g]
    rw [integral_pow]
    norm_num
  refine ⟨hE1, ?_, hE2, ?_, ?_⟩
  · intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    rw [hE1] at h0
    simp at h0
  · rw [hdiff, hE1, hE2]
    ext i; fin_cases i; simp; norm_num
  · rw [hdiff, hE1, hE2]
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    simp at h0
    norm_num at h0

/-- Counterexample for `README.md ## Formalization Notes` §3: for the summable step-size sequence
$h_m = (m + 2)^{-2} \in (0, 1)$, $p = 2$, and $\epsilon = 1 / 4 \in (0, 1 / 2)$, the Markov-bound
series $\sum_m h_m^{p \epsilon} = \sum_m (m + 2)^{-1}$ diverges. -/
theorem erratum3_markov_exponent_not_summable :
    let h : ℕ → ℝ := fun m ↦ ((m : ℝ) + 2)⁻¹ ^ (2 : ℝ)
    (∀ m, h m ∈ Set.Ioo (0 : ℝ) 1) ∧
    Summable h ∧
    (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    ¬ Summable (fun m ↦ h m ^ ((2 : ℝ) * (1 / 4 : ℝ))) := by
  intro h
  refine ⟨fun m ↦ ⟨by positivity, ?_⟩, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · have h1 : ((m : ℝ) + 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact Real.rpow_lt_one (by positivity) h1 zero_lt_two
  · have heq : h = (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) ∘ (fun m : ℕ ↦ m + 2) := by
      ext m; dsimp [h, Function.comp]; push_cast; rw [Real.inv_rpow (by positivity)]
    rw [heq]
    exact (Real.summable_nat_rpow_inv.mpr one_lt_two).comp_injective (fun a b hab ↦ by omega)
  · have heq : (fun m : ℕ ↦ h m ^ ((2 : ℝ) * (1 / 4 : ℝ))) = fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹ := by
      ext m
      dsimp [h]
      rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * ((2 : ℝ) * (1 / 4 : ℝ)) = 1 by norm_num,
        Real.rpow_one]
      push_cast; rfl
    rw [heq]
    exact fun hsum ↦ Real.not_summable_natCast_inv
      ((summable_nat_add_iff 2).mp (hsum.congr fun m ↦ by push_cast; rfl))

/-- Counterexample for `README.md ## Formalization Notes` §4: for $\gamma = 7 / 4 > 1$, the endpoint
$\sigma = 2$ lies in $(1, \frac{1}{2} + \gamma) = (1, \frac{9}{4})$ yet violates the standing
condition $\sigma < 2$ of `HasFracSobolevReg` (which follows solely from the standing $\sigma < 2$
field of Eq. (3)'s first-derivative Slobodeckij carrier and holds for $g = 0$, while $t^{7/4}$ does
belong to the higher-order Sobolev space $H^2(0, 1)$). -/
theorem erratum4_powerExample_sigma_two_invalid :
    (2 : ℝ) ∈ Set.Ioo (1 : ℝ) (1 / 2 + 7 / 4) ∧
    ¬ HasFracSobolevReg (powerExample (7 / 4)) (powerExampleDeriv (7 / 4)) 1 2 2 := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun hreg ↦ lt_irrefl (2 : ℝ) hreg.sigma_lt_two⟩

end ErrataCounterexamples

end Papers.arxiv_2011_15086
