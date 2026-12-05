module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.RandomWeakConvergence

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext

/-!
# Boundary Regime `Q = \delta_0` and Support Dichotomy (`Remark 2`)

This module formalizes the boundary weak-convergence statement for `Q = \delta_0` in Section 2.3
and `Remark 2` in Section 3.1 of Linglong Yuan, *Kingman's model with random mutation
probabilities: convergence and condensation I* (`arXiv:2001.07033`):

- `probMix`: convex mixture `(1 - b) u + b v` of two fitness distributions.
- `tendstoInDistribution_randomForwardSeq_diracZero`: Section 2.3 (`Q = \delta_0`) — when
  `Q = \delta_0` and `S_{P_0} = h` almost surely, `(P_n)_{n \ge 0}` converges in distribution to
  `(1 - \beta)\delta_h + \beta\delta_0` where `\beta \sim \mathcal{L}`.
- `randomQuenchedLimit_remark_0sq`: `Remark 2` — for `Q \neq \delta_0` and
  `h \in [S_Q, 1]`, `\mathcal{I}_{0,h}` is supported on `[0, S_Q] \cup \{h\}`, satisfies the
  zero–one dichotomy `\mathcal{I}_{0,h}(\{h\}) > 0` a.s. or `\mathcal{I}_{0,h}(\{h\}) = 0` a.s.,
  and in the latter case is supported on `[0, S_Q]` a.s. with the same distribution as
  `\mathcal{I}_{0, S_Q}`.

## Main declarations

- `Papers.arxiv_2001_07033.probMix`
- `Papers.arxiv_2001_07033.tendstoInDistribution_randomForwardSeq_diracZero`
- `Papers.arxiv_2001_07033.randomQuenchedLimit_remark_0sq`

## Source correspondence

- Section 2.3 (`Q = \delta_0` weak limit): `probMix`,
  `tendstoInDistribution_randomForwardSeq_diracZero`.
- Section 3.1 (`Remark 2`): `randomQuenchedLimit_remark_0sq`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-! ### Section 2.3 Boundary Case (`Q = \delta_0`) -/

/-- Convex mixture `(1 - b) u + b v` of two probability measures on `[0, 1]`
(`Section 2.3`, line 315). -/
def probMix (b : Fitness) (u v : FitnessLaw) : FitnessLaw :=
  ProbabilityMeasure.convexComb
    (a := ENNReal.ofReal (1 - (b : ℝ))) (b := ENNReal.ofReal (b : ℝ))
    (by
      rw [← ENNReal.ofReal_add (unitInterval.one_sub_nonneg b) (unitInterval.nonneg b),
        sub_add_cancel, ENNReal.ofReal_one])
    u v

private lemma coe_probMix (b : Fitness) (u v : FitnessLaw) :
    (probMix b u v : Measure Fitness) =
      ENNReal.ofReal (1 - (b : ℝ)) • (u : Measure Fitness) +
        ENNReal.ofReal (b : ℝ) • (v : Measure Fitness) :=
  ProbabilityMeasure.toMeasure_convexComb _ _ _

private lemma kingmanStep_diracZero_eq_probMix (b : Fitness) (u : FitnessLaw) :
    kingmanStep b (diracLaw 0) u = probMix b (sizeBiased u) (diracLaw 0) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_kingmanStep, coe_probMix]

private lemma sizeBiased_probMix_diracZero {c : Fitness} (hc : c < 1) (u : FitnessLaw) :
    sizeBiased (probMix c u (diracLaw 0)) = sizeBiased u := by
  by_cases hu0 : u = diracLaw 0
  · subst hu0
    have hpm : probMix c (diracLaw 0) (diracLaw 0) = diracLaw 0 := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_probMix, ← add_smul,
        ← ENNReal.ofReal_add (unitInterval.one_sub_nonneg c) (unitInterval.nonneg c),
        sub_add_cancel, ENNReal.ofReal_one, one_smul]
    rw [hpm]
  · have hm_pos : 0 < meanFitness u := (meanFitness_pos_iff u).mpr hu0
    have h1c_pos : 0 < 1 - (c : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hc)
    have hmean_mix : meanFitness (probMix c u (diracLaw 0)) = (1 - (c : ℝ)) * meanFitness u := by
      rw [meanFitness_def, coe_probMix,
        integral_add_measure
          ((integrable_coe_fitness u).smul_measure ENNReal.ofReal_ne_top)
          ((integrable_coe_fitness (diracLaw 0)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal h1c_pos.le, ENNReal.toReal_ofReal (unitInterval.nonneg c),
        ← meanFitness_def, ← meanFitness_def, meanFitness_diracLaw, Set.Icc.coe_zero,
        mul_zero, add_zero]
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    have hdir0 : ∫⁻ a in s, ENNReal.ofReal (a : ℝ) ∂(diracLaw 0 : Measure Fitness) = 0 :=
      le_antisymm ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq (by
        rw [coe_diracLaw,
          lintegral_dirac' (0 : Fitness) (f := fun x : Fitness ↦ ENNReal.ofReal (x : ℝ))
            (ENNReal.measurable_ofReal.comp measurable_coe_fitness),
          Set.Icc.coe_zero, ENNReal.ofReal_zero])) bot_le
    rw [coe_sizeBiased_apply (by rw [hmean_mix]; exact mul_pos h1c_pos hm_pos) hs,
      coe_sizeBiased_apply hm_pos hs, hmean_mix, coe_probMix,
      Measure.restrict_add, lintegral_add_measure,
      Measure.restrict_smul, Measure.restrict_smul,
      lintegral_smul_measure, lintegral_smul_measure,
      hdir0, smul_zero, add_zero, smul_eq_mul,
      ENNReal.ofReal_mul h1c_pos.le,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr h1c_pos).ne') (Or.inl ENNReal.ofReal_ne_top)]
    calc ((ENNReal.ofReal (1 - (c : ℝ)))⁻¹ * (ENNReal.ofReal (meanFitness u))⁻¹) *
            (ENNReal.ofReal (1 - (c : ℝ)) *
              ∫⁻ x in s, ENNReal.ofReal (x : ℝ) ∂(u : Measure Fitness))
        = ((ENNReal.ofReal (1 - (c : ℝ)))⁻¹ * ENNReal.ofReal (1 - (c : ℝ))) *
            ((ENNReal.ofReal (meanFitness u))⁻¹ *
              ∫⁻ x in s, ENNReal.ofReal (x : ℝ) ∂(u : Measure Fitness)) := by ring
      _ = 1 * _ := by
          rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h1c_pos).ne' ENNReal.ofReal_ne_top]
      _ = _ := one_mul _

private lemma forwardSeq_diracZero_succ (b : ℕ → Fitness) (hb : ∀ n, b n < 1)
    (P₀ : FitnessLaw) (n : ℕ) :
    forwardSeq b (diracLaw 0) P₀ (n + 1) =
      probMix (b (n + 1)) (powerTiltedLaw (n + 1) P₀) (diracLaw 0) := by
  induction n with
  | zero =>
      rw [forwardSeq_succ, forwardSeq_zero, kingmanStep_diracZero_eq_probMix, powerTiltedLaw_one]
  | succ m ih =>
      rw [forwardSeq_succ, ih, kingmanStep_diracZero_eq_probMix,
        sizeBiased_probMix_diracZero (hb (m + 1)), sizeBiased_powerTiltedLaw]

private lemma tendsto_powerTiltedLaw_diracLaw (u : FitnessLaw) :
    Tendsto (fun n ↦ powerTiltedLaw n u) atTop (𝓝 (diracLaw (supSupport u))) := by
  by_cases hu0 : u = diracLaw 0
  · subst hu0; simp
  · have hh_ne : supSupport u ≠ 0 := fun hs ↦ hu0 ((supSupport_eq_zero_iff u).mp hs)
    have hh_pos : 0 < (supSupport u : ℝ) := lt_of_le_of_ne (unitInterval.nonneg _)
      (Subtype.coe_ne_coe.mpr hh_ne).symm
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    rw [coe_diracLaw, integral_dirac' _ (supSupport u) f.continuous.stronglyMeasurable,
      Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (by positivity)
    let δ' : ℝ := min δ ((supSupport u : ℝ) / 2)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (by positivity)
    let a : Fitness := ⟨(supSupport u : ℝ) - δ',
      by have : δ' ≤ (supSupport u : ℝ) / 2 := min_le_right _ _; linarith,
      by linarith [unitInterval.le_one (supSupport u)]⟩
    have hah : a < supSupport u := Subtype.coe_lt_coe.mp (by dsimp [a]; linarith)
    let a' : Fitness := ⟨((a : ℝ) + (supSupport u : ℝ)) / 2,
      by linarith [unitInterval.nonneg a, unitInterval.nonneg (supSupport u)],
      by linarith [unitInterval.le_one a, unitInterval.le_one (supSupport u)]⟩
    have haa' : a < a' :=
      Subtype.coe_lt_coe.mp (by dsimp [a']; linarith [Subtype.coe_lt_coe.mpr hah])
    have ha'h : a' < supSupport u := Subtype.coe_lt_coe.mp (by
      dsimp [a']; linarith [Subtype.coe_lt_coe.mpr hah])
    have ha'_pos : 0 < (a' : ℝ) := lt_of_le_of_lt (unitInterval.nonneg a)
      (Subtype.coe_lt_coe.mpr haa')
    have hu_Ioi : 0 < (u : Measure Fitness).real (Set.Ioi a') := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨lt_supSupport_iff.mp ha'h, measure_lt_top (u : Measure Fitness) (Set.Ioi a')⟩
    have hratio_lt1 : (a : ℝ) / (a' : ℝ) < 1 :=
      (div_lt_one ha'_pos).mpr (Subtype.coe_lt_coe.mpr haa')
    have hpow_tend : Tendsto (fun n : ℕ ↦ ((a : ℝ) / (a' : ℝ)) ^ n *
        (2 * ‖f‖ / (u : Measure Fitness).real (Set.Ioi a'))) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (unitInterval.nonneg a) ha'_pos.le)
          hratio_lt1).mul_const _
    rw [Metric.tendsto_nhds] at hpow_tend
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow_tend (ε / 2) (by positivity))
    refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hm_pos : 0 < moment n u := (moment_pos_iff n (by omega) u).mpr hu0
    have hint_xf : Integrable (fun x : Fitness ↦ (x : ℝ) ^ n * f x) (u : Measure Fitness) :=
      Integrable.mono' ((integrable_pow_fitness n u).const_mul ‖f‖)
        ((measurable_coe_fitness.pow_const n).mul f.continuous.measurable).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg x.2.1 n), mul_comm]
          exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (pow_nonneg x.2.1 n))
    have hint_eq : (∫ x, f x ∂(powerTiltedLaw n u : Measure Fitness)) - f (supSupport u) =
        (moment n u)⁻¹ * ∫ x, (x : ℝ) ^ n * (f x - f (supSupport u)) ∂(u : Measure Fitness) := by
      rw [integral_powerTiltedLaw hm_pos]
      simp_rw [smul_eq_mul, mul_sub]
      rw [integral_sub hint_xf ((integrable_pow_fitness n u).mul_const (f (supSupport u))),
        integral_mul_const, ← moment_def, mul_sub, inv_mul_cancel_left₀ hm_pos.ne']
    have hmom_lb : (a' : ℝ) ^ n * (u : Measure Fitness).real (Set.Ioi a') ≤ moment n u := by
      rw [moment_def,
        ← integral_add_compl (measurableSet_Ioi (a := a')) (integrable_pow_fitness n u)]
      refine le_add_of_le_of_nonneg ?_ (setIntegral_nonneg measurableSet_Ioi.compl
        fun x _ ↦ pow_nonneg x.2.1 n)
      calc (a' : ℝ) ^ n * (u : Measure Fitness).real (Set.Ioi a')
          = ∫ _ in Set.Ioi a', (a' : ℝ) ^ n ∂(u : Measure Fitness) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Set.Ioi a', (x : ℝ) ^ n ∂(u : Measure Fitness) :=
              setIntegral_mono_on (integrable_const _).integrableOn
                (integrable_pow_fitness n u).integrableOn measurableSet_Ioi fun x hx ↦
                pow_le_pow_left₀ ha'_pos.le (le_of_lt (Subtype.coe_lt_coe.mpr hx)) n
    have hint_sub : Integrable (fun x : Fitness ↦ (x : ℝ) ^ n * (f x - f (supSupport u)))
        (u : Measure Fitness) := by
      simp_rw [mul_sub]
      exact hint_xf.sub ((integrable_pow_fitness n u).mul_const (f (supSupport u)))
    have hsplit : |∫ x, (x : ℝ) ^ n * (f x - f (supSupport u)) ∂(u : Measure Fitness)| ≤
        (a : ℝ) ^ n * (2 * ‖f‖) + (ε / 2) * moment n u := by
      rw [← integral_add_compl (measurableSet_Iic (a := a)) hint_sub]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · calc |∫ x in Set.Iic a, (x : ℝ) ^ n * (f x - f (supSupport u)) ∂(u : Measure Fitness)|
            ≤ ∫ x in Set.Iic a, |(x : ℝ) ^ n * (f x - f (supSupport u))| ∂(u : Measure Fitness) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in Set.Iic a, (a : ℝ) ^ n * (2 * ‖f‖) ∂(u : Measure Fitness) :=
              setIntegral_mono_on hint_sub.abs.integrableOn
                (integrable_const _).integrableOn measurableSet_Iic fun x hx ↦ by
                  rw [abs_mul, abs_of_nonneg (pow_nonneg x.2.1 n)]
                  have hdiff : |f x - f (supSupport u)| ≤ 2 * ‖f‖ := by
                    calc |f x - f (supSupport u)| ≤ |f x| + |f (supSupport u)| := abs_sub _ _
                      _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm x)
                            (f.norm_coe_le_norm (supSupport u))
                      _ = 2 * ‖f‖ := by ring
                  exact mul_le_mul (pow_le_pow_left₀ x.2.1 (Subtype.coe_le_coe.mpr hx) n) hdiff
                    (abs_nonneg _) (pow_nonneg (unitInterval.nonneg a) n)
          _ = ((a : ℝ) ^ n * (2 * ‖f‖)) * (u : Measure Fitness).real (Set.Iic a) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ (a : ℝ) ^ n * (2 * ‖f‖) :=
              mul_le_of_le_one_right (mul_nonneg (pow_nonneg (unitInterval.nonneg a) n)
                (by positivity)) measureReal_le_one
      · calc |∫ x in (Set.Iic a)ᶜ, (x : ℝ) ^ n * (f x - f (supSupport u)) ∂(u : Measure Fitness)|
            ≤ ∫ x in (Set.Iic a)ᶜ, |(x : ℝ) ^ n * (f x - f (supSupport u))|
                ∂(u : Measure Fitness) := abs_integral_le_integral_abs
          _ ≤ ∫ x in (Set.Iic a)ᶜ, (ε / 2) * (x : ℝ) ^ n ∂(u : Measure Fitness) := by
              refine setIntegral_mono_ae_restrict hint_sub.abs.integrableOn
                ((integrable_pow_fitness n u).const_mul (ε / 2)).integrableOn ?_
              have hmeas_c : MeasurableSet ((Set.Iic a : Set Fitness)ᶜ) := measurableSet_Iic.compl
              refine (ae_restrict_iff' hmeas_c).mpr ?_
              filter_upwards [ae_le_supSupport u] with x hx_supp hx_compl
              rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hx_compl
              have hx_le : (x : ℝ) ≤ (supSupport u : ℝ) := Subtype.coe_le_coe.mpr hx_supp
              have hx_gt : (a : ℝ) < (x : ℝ) := Subtype.coe_lt_coe.mpr hx_compl
              have hdist : dist x (supSupport u) < δ := by
                rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
                have h1 : δ' ≤ δ := min_le_left _ _
                dsimp only [a] at hx_gt
                exact ⟨by linarith, by linarith⟩
              have hf_lt : |f x - f (supSupport u)| ≤ ε / 2 := by
                simpa [Real.dist_eq] using (hδ hdist).le
              rw [abs_mul, abs_of_nonneg (pow_nonneg x.2.1 n), mul_comm]
              exact mul_le_mul_of_nonneg_right hf_lt (pow_nonneg x.2.1 n)
          _ = (ε / 2) * ∫ x in (Set.Iic a)ᶜ, (x : ℝ) ^ n ∂(u : Measure Fitness) :=
              integral_const_mul _ _
          _ ≤ (ε / 2) * moment n u := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [moment_def, ← integral_add_compl measurableSet_Iic (integrable_pow_fitness n u)]
              exact le_add_of_nonneg_left
                (setIntegral_nonneg measurableSet_Iic fun x _ ↦ pow_nonneg x.2.1 n)
    rw [Real.dist_eq, hint_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    have ha'_pow : ((a : ℝ) / (a' : ℝ)) ^ n = (a : ℝ) ^ n / (a' : ℝ) ^ n := div_pow _ _ _
    have hdiv_le : ((a : ℝ) ^ n * (2 * ‖f‖)) / moment n u ≤
        ((a : ℝ) / (a' : ℝ)) ^ n * (2 * ‖f‖ / (u : Measure Fitness).real (Set.Ioi a')) := by
      calc ((a : ℝ) ^ n * (2 * ‖f‖)) / moment n u
          ≤ ((a : ℝ) ^ n * (2 * ‖f‖)) /
              ((a' : ℝ) ^ n * (u : Measure Fitness).real (Set.Ioi a')) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (pow_nonneg (unitInterval.nonneg a) n) (by positivity))
              (mul_pos (pow_pos ha'_pos n) hu_Ioi) hmom_lb
        _ = ((a : ℝ) / (a' : ℝ)) ^ n * (2 * ‖f‖ / (u : Measure Fitness).real (Set.Ioi a')) := by
            rw [mul_div_mul_comm, ha'_pow]
    have hd := hN n hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg
      (div_nonneg (unitInterval.nonneg a) ha'_pos.le) n) (by positivity))] at hd
    calc (moment n u)⁻¹ * |∫ x, (x : ℝ) ^ n * (f x - f (supSupport u)) ∂(u : Measure Fitness)|
        ≤ (moment n u)⁻¹ * ((a : ℝ) ^ n * (2 * ‖f‖) + (ε / 2) * moment n u) :=
          mul_le_mul_of_nonneg_left hsplit (inv_nonneg.mpr hm_pos.le)
      _ = ((a : ℝ) ^ n * (2 * ‖f‖)) / moment n u + (ε / 2) * (moment n u * (moment n u)⁻¹) := by
          ring
      _ = ((a : ℝ) ^ n * (2 * ‖f‖)) / moment n u + ε / 2 := by
          rw [mul_inv_cancel₀ hm_pos.ne', mul_one]
      _ < ε / 2 + ε / 2 := add_lt_add_left (hdiv_le.trans_lt hd) (ε / 2)
      _ = ε := add_halves ε

/-- Section 2.3 (`Q = \delta_0`): when `Q = \delta_0` and `S_{P_0} = h` almost surely, `(P_n)`
converges weakly to `(1 - \beta)\delta_h + \beta\delta_0` where `\beta \sim \mathcal{L}`. -/
theorem tendstoInDistribution_randomForwardSeq_diracZero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    {P₀ : Ω → FitnessLaw} (hP₀_meas : Measurable P₀)
    {h : Fitness} (hP₀_supp : ∀ᵐ ω ∂μ, supSupport (P₀ ω) = h) :
    TendstoInDistribution (RandomForwardSeq β (diracLaw 0) P₀) atTop
      (fun ω ↦ probMix (β 1 ω) (diracLaw h) (diracLaw 0)) (fun _ ↦ μ) μ := by
  let Z : ℕ → Ω → FitnessLaw := fun n ω ↦
    probMix (β (n + 1) ω) (diracLaw h) (diracLaw 0)
  have hprobMix_cont : Continuous (fun p : Fitness × FitnessLaw ↦
      probMix p.1 p.2 (diracLaw 0)) := by
    rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
    intro f
    have heq : (fun p : Fitness × FitnessLaw ↦
        ∫ x, f x ∂(probMix p.1 p.2 (diracLaw 0) : Measure Fitness)) =
        fun p : Fitness × FitnessLaw ↦
          (1 - (p.1 : ℝ)) * (∫ x, f x ∂(p.2 : Measure Fitness)) + (p.1 : ℝ) * f 0 := by
      ext p
      rw [coe_probMix,
        integral_add_measure
          ((f.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top)
          ((f.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg _),
        ENNReal.toReal_ofReal (unitInterval.nonneg _),
        coe_diracLaw, integral_dirac' _ 0 f.continuous.stronglyMeasurable]
    rw [heq]
    exact ((continuous_const.sub (continuous_coe_fitness.comp continuous_fst)).mul
      ((ProbabilityMeasure.continuous_integral_continuousMap f).comp continuous_snd)).add
      ((continuous_coe_fitness.comp continuous_fst).mul continuous_const)
  have hZ_meas : ∀ n, Measurable (Z n) := fun n ↦
    hprobMix_cont.measurable.comp ((hβ_meas (n + 1)).prodMk measurable_const)
  have hZ_tend_law : Tendsto (fun n ↦ (probOf μ).map (Z n)) atTop
      (𝓝 ((probOf μ).map (fun ω ↦ probMix (β 1 ω) (diracLaw h) (diracLaw 0)))) := by
    have heq_map : ∀ n, (probOf μ).map (Z n) =
        (probOf μ).map (fun ω ↦ probMix (β 1 ω) (diracLaw h) (diracLaw 0)) := fun n ↦ by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [Z, ProbabilityMeasure.toMeasure_map, coe_probOf]
      have hf : (fun ω ↦ probMix (β (n + 1) ω) (diracLaw h) (diracLaw 0)) =
          (fun b : Fitness ↦ probMix b (diracLaw h) (diracLaw 0)) ∘ (β (n + 1)) := rfl
      have hf1 : (fun ω ↦ probMix (β 1 ω) (diracLaw h) (diracLaw 0)) =
          (fun b : Fitness ↦ probMix b (diracLaw h) (diracLaw 0)) ∘ (β 1) := rfl
      have hm : Measurable (fun b : Fitness ↦ probMix b (diracLaw h) (diracLaw 0)) :=
        hprobMix_cont.measurable.comp (measurable_id.prodMk measurable_const)
      rw [hf, hf1, ← Measure.map_map hm (hβ_meas (n + 1)), ← Measure.map_map hm (hβ_meas 1),
        hβ_law (n + 1), hβ_law 1]
    simp_rw [heq_map]
    exact tendsto_const_nhds
  let Z' : ℕ → Ω → FitnessLaw := fun n ω ↦
    if n = 0 then probMix (β 1 ω) (diracLaw h) (diracLaw 0) else Z (n - 1) ω
  have hZ'_meas : ∀ n, Measurable (Z' n) := fun n ↦ by
    rcases n with _ | m
    · exact hprobMix_cont.measurable.comp ((hβ_meas 1).prodMk measurable_const)
    · exact hZ_meas m
  have hZ'_tend : TendstoInDistribution Z' atTop
      (fun ω ↦ probMix (β 1 ω) (diracLaw h) (diracLaw 0)) (fun _ ↦ μ) μ := by
    refine ⟨fun n ↦ (hZ'_meas n).aemeasurable,
      (hprobMix_cont.measurable.comp ((hβ_meas 1).prodMk measurable_const)).aemeasurable, ?_⟩
    have hZ'_fn : ∀ n, Z' (n + 1) = Z n := fun n ↦ by ext ω; dsimp [Z']
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    simp_rw [hZ'_fn]
    exact hZ_tend_law
  refine tendstoInDistribution_of_tendstoInMeasure_levyProkhorovDist hZ'_tend
    (measurable_randomForwardSeq hβ_meas (diracLaw 0) hP₀_meas) ?_
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  let lpDist : FitnessLaw → FitnessLaw → ℝ := fun u v ↦
    levyProkhorovDist (u : Measure Fitness) (v : Measure Fitness)
  have hlp_cont : Continuous (fun p : FitnessLaw × FitnessLaw ↦ lpDist p.1 p.2) :=
    continuous_dist.comp
      (((LevyProkhorov.probabilityMeasureHomeomorph (Ω := Fitness)).continuous_toFun.comp
        continuous_fst).prodMk
        ((LevyProkhorov.probabilityMeasureHomeomorph (Ω := Fitness)).continuous_toFun.comp
          continuous_snd))
  have hae_lp_zero : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ lpDist
      (RandomForwardSeq β (diracLaw 0) P₀ (n + 1) ω) (Z' (n + 1) ω)) atTop (𝓝 0) := by
    filter_upwards [hP₀_supp] with ω hsupp
    have hstep : ∀ n, RandomForwardSeq β (diracLaw 0) P₀ (n + 1) ω =
        probMix (β (n + 1) ω) (powerTiltedLaw (n + 1) (P₀ ω)) (diracLaw 0) := fun n ↦ by
      rw [RandomForwardSeq_def]
      exact forwardSeq_diracZero_succ (fun m ↦ β m ω) (fun m ↦ hβ_lt _ ω) (P₀ ω) n
    let φ_lp : Fitness × FitnessLaw → ℝ := fun p ↦
      lpDist (probMix p.1 p.2 (diracLaw 0)) (probMix p.1 (diracLaw h) (diracLaw 0))
    have hφ_cont : Continuous φ_lp :=
      hlp_cont.comp ((hprobMix_cont).prodMk
        (hprobMix_cont.comp (continuous_fst.prodMk continuous_const)))
    have hφ_diag : ∀ b : Fitness, φ_lp (b, diracLaw h) = 0 := fun b ↦ by
      dsimp only [φ_lp, lpDist]
      exact levyProkhorovDist_self _
    have hpt_tend : Tendsto (fun n ↦ powerTiltedLaw (n + 1) (P₀ ω)) atTop (𝓝 (diracLaw h)) := by
      rw [← hsupp]
      exact (tendsto_powerTiltedLaw_diracLaw (P₀ ω)).comp (tendsto_add_atTop_nat 1)
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨U, V, _, hV_open, hsub_U, hsub_V, hUV_sub⟩ := generalized_tube_lemma
      (isCompact_univ (X := Fitness)) (isCompact_singleton (x := diracLaw h))
      (hφ_cont.isOpen_preimage (Metric.ball 0 δ) Metric.isOpen_ball)
      (fun p hp ↦ by
        rcases p with ⟨b, u⟩
        simp only [Set.mem_prod, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, rfl⟩
        rw [Set.mem_preimage, Metric.mem_ball, hφ_diag b, dist_self]
        exact hδ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpt_tend.eventually (hV_open.mem_nhds (hsub_V rfl)))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hball : φ_lp (β (n + 1) ω, powerTiltedLaw (n + 1) (P₀ ω)) ∈ Metric.ball 0 δ :=
      hUV_sub ⟨hsub_U (Set.mem_univ _), hN n hn⟩
    have hφ_n : φ_lp (β (n + 1) ω, powerTiltedLaw (n + 1) (P₀ ω)) =
        lpDist (RandomForwardSeq β (diracLaw 0) P₀ (n + 1) ω) (Z' (n + 1) ω) := by
      dsimp only [φ_lp, Z', Z]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [hstep n]
    rwa [Metric.mem_ball, hφ_n] at hball
  let S : ℕ → Set Ω := fun n ↦
    {ω | ε ≤ ‖levyProkhorovDist (RandomForwardSeq β (diracLaw 0) P₀ (n + 1) ω : Measure Fitness)
      (Z' (n + 1) ω : Measure Fitness) - (0 : Ω → ℝ) ω‖}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    measurableSet_le measurable_const
      ((hlp_cont.measurable.comp
        ((measurable_randomForwardSeq hβ_meas (diracLaw 0) hP₀_meas (n + 1)).prodMk
          (hZ'_meas (n + 1)))).sub measurable_const).norm
  have hreal_tend : Tendsto (fun n ↦ μ.real (S n)) atTop (𝓝 0) := by
    have heq : ∀ n, μ.real (S n) = ∫ ω, (S n).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := fun n ↦ by
      rw [integral_indicator_const (1 : ℝ) (hS_meas n), smul_eq_mul, mul_one]
    simp_rw [heq]
    rw [← integral_zero Ω ℝ]
    refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ))
      (fun n ↦ ((integrable_const (1 : ℝ)).indicator (hS_meas n)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω),
          Set.indicator_apply]
        split_ifs <;> norm_num) ?_
    filter_upwards [hae_lp_zero] with ω hω
    rw [Metric.tendsto_nhds] at hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω ε hε)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hnN ↦ ?_
    have hlt : ‖levyProkhorovDist (RandomForwardSeq β (diracLaw 0) P₀ (n + 1) ω : Measure Fitness)
        (Z' (n + 1) ω : Measure Fitness) - (0 : Ω → ℝ) ω‖ < ε := by
      simpa [Real.dist_eq, lpDist] using hN n hnN
    exact Set.indicator_of_notMem (not_le.mpr hlt) _
  have hofReal := ENNReal.tendsto_ofReal hreal_tend
  rw [ENNReal.ofReal_zero] at hofReal
  have heq_enn : (fun n ↦ ENNReal.ofReal (μ.real (S n))) = fun n ↦ μ (S n) :=
    funext fun n ↦ ENNReal.ofReal_toReal (measure_ne_top μ (S n))
  rwa [heq_enn] at hofReal

/-! ### `Remark 2` — Support and Dichotomy of `\mathcal{I}_{0,h}` -/

/-- `Remark 2` (Section 3.1): for `Q \neq \delta_0` and `h \in [S_Q, 1]`,
`\mathcal{I}_{0,h}` is supported on `[0, S_Q] \cup \{h\}`, satisfies the zero–one dichotomy
`\mathcal{I}_{0,h}(\{h\}) > 0` a.s. or `\mathcal{I}_{0,h}(\{h\}) = 0` a.s., and in the latter
case `\mathcal{I}_{0,h}` is supported on `[0, S_Q]` almost surely and has the same distribution
as `\mathcal{I}_{0, S_Q}`. -/
theorem randomQuenchedLimit_remark_0sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℕ → Ω → Fitness} {ℒ Q : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (hQ0 : Q ≠ diracLaw 0) {h : Fitness} (hQh : supSupport Q ≤ h) :
    (∀ ω, (randomQuenchedLimit β Q h 0 ω : Measure Fitness)
      (Set.Iic (supSupport Q) ∪ {h}) = 1) ∧
    ((∀ᵐ ω ∂μ, 0 < (randomQuenchedLimit β Q h 0 ω : Measure Fitness) {h}) ∨
      (∀ᵐ ω ∂μ, (randomQuenchedLimit β Q h 0 ω : Measure Fitness) {h} = 0)) ∧
    ((∀ᵐ ω ∂μ, (randomQuenchedLimit β Q h 0 ω : Measure Fitness) {h} = 0) →
      (∀ᵐ ω ∂μ, supSupport (randomQuenchedLimit β Q h 0 ω) ≤ supSupport Q) ∧
      IdentDistrib (randomQuenchedLimit β Q h 0)
        (randomQuenchedLimit β Q (supSupport Q) 0) μ μ) := by
  refine ⟨fun ω ↦ ?_,
    randomQuenchedLimit_singleton_zero_or_pos_ae hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh,
    fun hzero ↦ ?_⟩
  · have hcompl := quenchedLimit_support (fun m ↦ β m ω) Q h 0
    have huniv := measure_add_measure_compl
      (s := Set.Iic (supSupport Q) ∪ {h})
      (measurableSet_Iic.union (measurableSet_singleton h))
      (μ := (randomQuenchedLimit β Q h 0 ω : Measure Fitness))
    rw [randomQuenchedLimit_def, hcompl, add_zero, measure_univ] at huniv
    exact huniv
  · rcases eq_or_lt_of_le hQh with rfl | hQh_lt
    · exact ⟨Eventually.of_forall fun ω ↦
        randomQuenchedLimit_supSupport_le β Q le_rfl 0 ω,
        IdentDistrib.refl (measurable_randomQuenchedLimit hβ_meas Q (supSupport Q) 0).aemeasurable⟩
    · have hQ_atom : (Q : Measure Fitness) {h} = 0 :=
        measure_mono_null (fun x hx ↦ (Set.mem_Ioi (b := supSupport Q)).mpr
          (lt_of_lt_of_eq hQh_lt (Set.mem_singleton_iff.mp hx).symm))
          (supSupport_le_iff.mp le_rfl)
      have hae_eq : ∀ᵐ ω ∂μ, randomQuenchedLimit β Q h 0 ω =
          randomQuenchedLimit β Q (supSupport Q) 0 ω := by
        filter_upwards [hzero] with ω hω0
        have hG0 : quenchedMass (fun m ↦ β m ω) Q h 0 = 0 := by
          have hr := quenchedMass_eq_singleton (fun m ↦ β m ω) Q h hQ0 hQh
            (fun m ↦ hβ_lt _ ω) hQ_atom
          rw [randomQuenchedLimit_def] at hω0
          rw [hr, Measure.real, hω0, ENNReal.toReal_zero]
        exact (quenchedLimit_eq_of_quenchedMass_eq_zero (fun m ↦ β m ω) Q hQ0 le_rfl hQh_lt
          (fun m ↦ hβ_lt _ ω) hG0 0).2
      refine ⟨?_, ?_⟩
      · filter_upwards [hae_eq] with ω hω
        rw [hω]
        exact randomQuenchedLimit_supSupport_le β Q le_rfl 0 ω
      · exact ⟨(measurable_randomQuenchedLimit hβ_meas Q h 0).aemeasurable,
          (measurable_randomQuenchedLimit hβ_meas Q (supSupport Q) 0).aemeasurable,
          Measure.map_congr hae_eq⟩

end Papers.arxiv_2001_07033
