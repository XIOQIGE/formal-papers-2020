module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang,
   "Online Stochastic Optimization with Wasserstein Based Non-stationarity", arXiv:2012.06961,
   https://arxiv.org/abs/2012.06961. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06961.StaticPolicyBase

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Static Policy Minimax Lower Bound (Proposition 4, Section 6.2)

Formalizes Proposition 4 (, `claim_staticpolicy` and
`prop_staticpolicy`) from Section 6.2 and Appendix `\ref{pfprop:static}` of `arXiv:2012.06961`,
showing that any randomized static policy achieving `O(√T)` regret on the prior distribution
suffers linear `Ω(T)` regret under a `O(T^{3/4})` Wasserstein shift.

## Main declarations

* `claim_staticpolicy`
* `prop_staticpolicy`

## Source correspondence

Formalizes Proposition `\ref{prop:staticpolicy}` (Section 6.2) and Appendix `\ref{pfprop:static}`
of `arXiv:2012.06961`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_06961

/-- **Claim in the proof of Proposition 4**: if a static policy `π` has regret at most `C₁ √T`
on `staticPrior T`, then there exists `rHat ∈ [1 - a, 1]` (with `a = (4/3) W_T / T`) whose
cumulative expected action over the first `⌊3T/4⌋` periods is at most `(5/16) T`. -/
theorem claim_staticpolicy {Ω : Type*} [MeasurableSpace Ω] {C₁ : ℝ} (hC₁ : 0 < C₁)
    {T : ℕ} (hT : 0 < T)
    (ha_le : (4 / 3 : ℝ) * (4 * Real.sqrt C₁ * (T : ℝ) ^ (3 / 4 : ℝ)) / (T : ℝ) ≤ 1)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (π : StaticPolicy staticX staticG (staticCap T) (T := T) (Ω := Ω))
    (hreg : staticPubRegret staticX staticF staticG (staticCap T) (staticPrior T) ν π ≤
      C₁ * Real.sqrt T) :
    ∃ rHat : Set.Icc (0 : ℝ) 1,
      1 - (4 / 3 : ℝ) * (4 * Real.sqrt C₁ * (T : ℝ) ^ (3 / 4 : ℝ)) / (T : ℝ) ≤ rHat.1 ∧
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < (3 * T) / 4),
        (∫ ω, π.rule ω t rHat 0 ∂ν) ≤ (5 / 16 : ℝ) * (T : ℝ) := by
  have : ∀ t : Fin T, IsProbabilityMeasure (staticPrior T t) :=
    fun _ ↦ isProbabilityMeasure_staticDist staticOne
  have := isProbabilityMeasure_unifIcc01
  let W : ℝ := 4 * Real.sqrt C₁ * (T : ℝ) ^ (3 / 4 : ℝ)
  let a : ℝ := (4 / 3 : ℝ) * W / (T : ℝ)
  let N : ℕ := (3 * T) / 4
  let early : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ t.1 < N)
  let μ : Fin T → Set.Icc (0 : ℝ) 1 → ℝ := fun t θ ↦ ∫ ω, π.rule ω t θ 0 ∂ν
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hW_pos : 0 < W := by positivity
  have ha_pos : 0 < a := by positivity
  have hμ_meas : ∀ t : Fin T, Measurable (μ t) := fun t ↦ by
    have hm : StronglyMeasurable (fun p : Ω × Set.Icc (0 : ℝ) 1 ↦ π.rule p.1 t p.2 0) :=
      ((measurable_pi_apply 0).comp (π.measurable_rule t)).stronglyMeasurable
    exact hm.integral_prod_left.measurable
  have hμ_nonneg : ∀ t θ, 0 ≤ μ t θ := fun t θ ↦
    integral_nonneg fun ω ↦ (π.mem_X ω t θ).1
  have hμ_le_one : ∀ t θ, μ t θ ≤ 1 := fun t θ ↦ by
    have hm : Measurable (fun ω ↦ π.rule ω t θ 0) :=
      ((measurable_pi_apply 0).comp (π.measurable_rule t)).comp
        (measurable_id.prodMk measurable_const)
    have hint : Integrable (fun ω ↦ π.rule ω t θ 0) ν :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (π.mem_X ω t θ).1]; exact (π.mem_X ω t θ).2)
    simpa using integral_mono hint (integrable_const (1 : ℝ)) fun ω ↦ (π.mem_X ω t θ).2
  have hpt : ∀ z : Ω × (Fin T → Set.Icc (0 : ℝ) 1),
      ∑ t ∈ early, (1 - (z.2 t).1) * π.rule z.1 t (z.2 t) 0 ≤
        (N : ℝ) - policyReward staticF z.2 (staticAct staticG (staticCap T) π z.1 z.2) := by
    intro z
    have hfeas := offlineFeasible_staticAct assumptionOne_static (fun _ ↦ Nat.cast_nonneg _)
      π z.1 z.2
    have hcap : ∑ t : Fin T, staticAct staticG (staticCap T) π z.1 z.2 t 0 ≤ (N : ℝ) := by
      have h0 := hfeas.sum_g_le 0
      simp_rw [staticG_apply] at h0
      exact h0
    have hrew : policyReward staticF z.2 (staticAct staticG (staticCap T) π z.1 z.2) =
        ∑ t : Fin T, (z.2 t).1 * staticAct staticG (staticCap T) π z.1 z.2 t 0 := by
      rw [policyReward_def]
      exact Finset.sum_congr rfl fun t _ ↦ staticF_apply _ _
    have hsub : ∑ t : Fin T, (1 - (z.2 t).1) * staticAct staticG (staticCap T) π z.1 z.2 t 0 ≤
        (N : ℝ) - policyReward staticF z.2 (staticAct staticG (staticCap T) π z.1 z.2) := by
      rw [hrew]
      have hlin : ∑ t : Fin T, (1 - (z.2 t).1) * staticAct staticG (staticCap T) π z.1 z.2 t 0 =
          (∑ t : Fin T, staticAct staticG (staticCap T) π z.1 z.2 t 0) -
            ∑ t : Fin T, (z.2 t).1 * staticAct staticG (staticCap T) π z.1 z.2 t 0 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      linarith
    have hle_all : ∑ t ∈ early,
        (1 - (z.2 t).1) * staticAct staticG (staticCap T) π z.1 z.2 t 0 ≤
        ∑ t : Fin T, (1 - (z.2 t).1) * staticAct staticG (staticCap T) π z.1 z.2 t 0 :=
      Finset.sum_le_univ_sum_of_nonneg fun t ↦
        mul_nonneg (sub_nonneg.mpr (z.2 t).2.2) (hfeas.mem_X t).1
    have hearly_eq : ∑ t ∈ early, (1 - (z.2 t).1) * π.rule z.1 t (z.2 t) 0 =
        ∑ t ∈ early, (1 - (z.2 t).1) * staticAct staticG (staticCap T) π z.1 z.2 t 0 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_lt : t.1 < N := (Finset.mem_filter.mp ht).2
      have hact : staticAct staticG (staticCap T) π z.1 z.2 t = π.rule z.1 t (z.2 t) :=
        staticAct_eq_rule_of_lt_cap assumptionOne_static π z.1 z.2 fun _ ↦ by
          rw [staticCap_apply]
          exact_mod_cast (Nat.succ_le_of_lt ht_lt)
      rw [hact]
    rw [hearly_eq]
    exact hle_all.trans hsub
  have hint_rew : Integrable
      (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦
        policyReward staticF z.2 (staticAct staticG (staticCap T) π z.1 z.2))
      (ν.prod (Measure.pi (staticPrior T))) := by
    have hm : Measurable (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦
        policyReward staticF z.2 (staticAct staticG (staticCap T) π z.1 z.2)) := by
      have heq : (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦
          policyReward staticF z.2 (staticAct staticG (staticCap T) π z.1 z.2)) =
          fun z ↦ ∑ t : Fin T, (z.2 t).1 * staticAct staticG (staticCap T) π z.1 z.2 t 0 := by
        ext z; rw [policyReward_def]
        exact Finset.sum_congr rfl fun t _ ↦ staticF_apply _ _
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun t _ ↦
        (continuous_subtype_val.measurable.comp ((measurable_pi_apply t).comp measurable_snd)).mul
          ((measurable_pi_apply 0).comp (measurable_staticAct_apply assumptionOne_static π t))
    exact Integrable.of_bound hm.aestronglyMeasurable (T : ℝ) (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      exact abs_policyReward_le assumptionOne_static
        (fun t ↦ staticAct_mem_X assumptionOne_static π z.1 z.2 t))
  have hint_term : ∀ t : Fin T, Integrable
      (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦ (1 - (z.2 t).1) * π.rule z.1 t (z.2 t) 0)
      (ν.prod (Measure.pi (staticPrior T))) := fun t ↦ by
    have hm : Measurable (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦
        (1 - (z.2 t).1) * π.rule z.1 t (z.2 t) 0) :=
      (measurable_const.sub (continuous_subtype_val.measurable.comp
        ((measurable_pi_apply t).comp measurable_snd))).mul
        ((measurable_pi_apply 0).comp ((π.measurable_rule t).comp
          (measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd))))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (z.2 t).2.2),
        abs_of_nonneg (π.mem_X z.1 t (z.2 t)).1]
      simpa only [one_mul] using mul_le_mul (show 1 - (z.2 t).1 ≤ 1 by linarith [(z.2 t).2.1])
        (π.mem_X z.1 t (z.2 t)).2 (π.mem_X z.1 t (z.2 t)).1 zero_le_one)
  have hint_mono :
      ∑ t ∈ early, ∫ z, (1 - (z.2 t).1) * π.rule z.1 t (z.2 t) 0
          ∂(ν.prod (Measure.pi (staticPrior T))) ≤
        staticPubRegret staticX staticF staticG (staticCap T) (staticPrior T) ν π := by
    rw [← integral_finsetSum early fun t _ ↦ hint_term t]
    calc ∫ z, (∑ t ∈ early, (1 - (z.2 t).1) * π.rule z.1 t (z.2 t) 0)
            ∂(ν.prod (Measure.pi (staticPrior T)))
        ≤ ∫ z, ((N : ℝ) - policyReward staticF z.2 (staticAct staticG (staticCap T) π z.1 z.2))
            ∂(ν.prod (Measure.pi (staticPrior T))) :=
          integral_mono (integrable_finsetSum early fun t _ ↦ hint_term t)
            ((integrable_const (N : ℝ)).sub hint_rew) hpt
      _ = (N : ℝ) - expectedStaticReward staticX staticF staticG (staticCap T)
            (staticPrior T) ν π := by
          rw [integral_sub (integrable_const (N : ℝ)) hint_rew, integral_const, probReal_univ,
            one_smul, expectedStaticReward_def]
      _ = staticPubRegret staticX staticF staticG (staticCap T) (staticPrior T) ν π := by
          rw [staticPubRegret_def, pubVal_staticPrior T]
  have hsum_unif :
      ∑ t ∈ early, ∫ z, (1 - (z.2 t).1) * π.rule z.1 t (z.2 t) 0
          ∂(ν.prod (Measure.pi (staticPrior T))) =
        (1 / 4 : ℝ) * ∫ r in Set.Icc (0 : ℝ) 1,
          (1 - r) * (∑ t ∈ early, μ t (clamp01 r)) := by
    have hterm_eq : ∀ t : Fin T,
        ∫ z, (1 - (z.2 t).1) * π.rule z.1 t (z.2 t) 0
            ∂(ν.prod (Measure.pi (staticPrior T))) =
          (1 / 4 : ℝ) * ∫ θ, (1 - θ.1) * μ t θ ∂unifIcc01 := fun t ↦ by
      rw [integral_rule_apply_prod (staticPrior T) ν π t (fun θ ↦ 1 - θ.1)
        (measurable_const.sub continuous_subtype_val.measurable) (B := 1)
        (fun θ ↦ by rw [abs_of_nonneg (sub_nonneg.mpr θ.2.2)]; linarith [θ.2.1])]
      change ∫ θ : Set.Icc (0 : ℝ) 1, (1 - θ.1) * μ t θ ∂(staticPrior T t) = _
      rw [staticPrior_apply, integral_staticDist
        (φ := fun θ : Set.Icc (0 : ℝ) 1 ↦ (1 - θ.1) * μ t θ)
        ((measurable_const.sub continuous_subtype_val.measurable).mul (hμ_meas t)) (B := 1)
        (fun θ ↦ by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr θ.2.2), abs_of_nonneg (hμ_nonneg t θ)]
          simpa only [one_mul] using mul_le_mul (show 1 - θ.1 ≤ 1 by linarith [θ.2.1])
            (hμ_le_one t θ) (hμ_nonneg t θ) zero_le_one)]
      simp [staticOne_val]
    simp_rw [hterm_eq]
    rw [← Finset.mul_sum]
    congr 1
    have hint_u : ∀ t : Fin T, Integrable (fun θ ↦ (1 - θ.1) * μ t θ) unifIcc01 := fun t ↦
      Integrable.of_bound
        ((measurable_const.sub continuous_subtype_val.measurable).mul
          (hμ_meas t)).aestronglyMeasurable
        1 (Eventually.of_forall fun θ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr θ.2.2),
            abs_of_nonneg (hμ_nonneg t θ)]
          simpa only [one_mul] using mul_le_mul (show 1 - θ.1 ≤ 1 by linarith [θ.2.1])
            (hμ_le_one t θ) (hμ_nonneg t θ) zero_le_one)
    rw [← integral_finsetSum early fun t _ ↦ hint_u t]
    have hpull : (∫ θ : Set.Icc (0 : ℝ) 1, ∑ t ∈ early, (1 - θ.1) * μ t θ ∂unifIcc01) =
        ∫ θ : Set.Icc (0 : ℝ) 1, (1 - θ.1) * ∑ t ∈ early, μ t θ ∂unifIcc01 :=
      integral_congr_ae (Eventually.of_forall fun θ ↦ (Finset.mul_sum early _ _).symm)
    rw [hpull, integral_unifIcc01 (φ := fun θ : Set.Icc (0 : ℝ) 1 ↦ (1 - θ.1) * ∑ t ∈ early, μ t θ)
      ((measurable_const.sub continuous_subtype_val.measurable).mul
        (Finset.measurable_sum early fun t _ ↦ hμ_meas t))]
    exact setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by rw [clamp01_val_of_mem hr]
  by_contra hcontra
  push Not at hcontra
  have hsub_icc : Set.Icc (1 - a) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    intro r hr; exact ⟨by linarith [hr.1, ha_le], hr.2⟩
  have hint_full : IntegrableOn (fun r : ℝ ↦ (1 - r) * ∑ t ∈ early, μ t (clamp01 r))
      (Set.Icc (0 : ℝ) 1) volume := by
    have hm : Measurable (fun r : ℝ ↦ (1 - r) * ∑ t ∈ early, μ t (clamp01 r)) :=
      (measurable_const.sub measurable_id).mul
        (Finset.measurable_sum early fun t _ ↦ (hμ_meas t).comp continuous_clamp01.measurable)
    refine Integrable.of_bound hm.aestronglyMeasurable (T : ℝ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hsum_nn : 0 ≤ ∑ t ∈ early, μ t (clamp01 r) :=
      Finset.sum_nonneg fun t _ ↦ hμ_nonneg t _
    have hsum_le : ∑ t ∈ early, μ t (clamp01 r) ≤ (T : ℝ) := by
      calc ∑ t ∈ early, μ t (clamp01 r) ≤ ∑ _t ∈ early, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ ↦ hμ_le_one t _
        _ = (early.card : ℝ) := by simp
        _ ≤ (T : ℝ) := by
            have hc : early.card ≤ T := by
              simpa [Fintype.card_fin] using Finset.card_le_univ early
            exact_mod_cast hc
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.2), abs_of_nonneg hsum_nn]
    calc (1 - r) * ∑ t ∈ early, μ t (clamp01 r)
        ≤ 1 * ∑ t ∈ early, μ t (clamp01 r) :=
          mul_le_mul_of_nonneg_right (by linarith [hr.1]) hsum_nn
      _ ≤ (T : ℝ) := by linarith
  have hlower_set :
      ∫ r in Set.Icc (1 - a) 1, (1 - r) * ((5 / 16 : ℝ) * (T : ℝ)) ≤
        ∫ r in Set.Icc (0 : ℝ) 1, (1 - r) * ∑ t ∈ early, μ t (clamp01 r) := by
    have hstep1 :
        ∫ r in Set.Icc (1 - a) 1, (1 - r) * ((5 / 16 : ℝ) * (T : ℝ)) ≤
          ∫ r in Set.Icc (1 - a) 1, (1 - r) * ∑ t ∈ early, μ t (clamp01 r) := by
      refine setIntegral_mono_on ?_ (hint_full.mono_set hsub_icc) measurableSet_Icc fun r hr ↦ ?_
      · exact ((continuous_const.sub continuous_id).mul continuous_const).integrableOn_Icc
      · have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := hsub_icc hr
        have hgt := hcontra (clamp01 r) (by rw [clamp01_val_of_mem hr_icc]; exact hr.1)
        exact mul_le_mul_of_nonneg_left hgt.le (sub_nonneg.mpr hr.2)
    have hstep2 :
        ∫ r in Set.Icc (1 - a) 1, (1 - r) * ∑ t ∈ early, μ t (clamp01 r) ≤
          ∫ r in Set.Icc (0 : ℝ) 1, (1 - r) * ∑ t ∈ early, μ t (clamp01 r) :=
      setIntegral_mono_set hint_full (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        exact mul_nonneg (sub_nonneg.mpr hr.2) (Finset.sum_nonneg fun t _ ↦ hμ_nonneg t _))
        (Eventually.of_forall hsub_icc)
    exact hstep1.trans hstep2
  have hconst_int :
      ∫ r in Set.Icc (1 - a) 1, (1 - r) * ((5 / 16 : ℝ) * (T : ℝ)) =
        (a ^ 2 / 2) * ((5 / 16 : ℝ) * (T : ℝ)) := by
    rw [integral_mul_const, integral_Icc_one_sub ha_pos.le]
  have hcalc : (1 / 4 : ℝ) * ((a ^ 2 / 2) * ((5 / 16 : ℝ) * (T : ℝ))) =
      (10 / 9 : ℝ) * (C₁ * Real.sqrt T) := by
    have hWsq : W ^ 2 = 16 * C₁ * ((T : ℝ) * Real.sqrt T) := by
      dsimp only [W]
      have hpow : ((T : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (T : ℝ) * Real.sqrt T := by
        rw [← Real.rpow_natCast ((T : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hT_pos.le,
          Real.sqrt_eq_rpow]
        have h1 : (T : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) = (T : ℝ) ^ ((1 : ℝ) + 1 / 2) := by
          rw [Real.rpow_add hT_pos, Real.rpow_one]
        rw [h1]
        congr 1
        norm_num
      calc (4 * Real.sqrt C₁ * (T : ℝ) ^ (3 / 4 : ℝ)) ^ 2
          = 16 * (Real.sqrt C₁) ^ 2 * ((T : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by ring
        _ = 16 * C₁ * ((T : ℝ) * Real.sqrt T) := by rw [Real.sq_sqrt hC₁.le, hpow]
    dsimp only [a]
    have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
    calc (1 / 4 : ℝ) * ((((4 / 3 : ℝ) * W / (T : ℝ)) ^ 2 / 2) * ((5 / 16 : ℝ) * (T : ℝ)))
        = (5 / 72 : ℝ) * (W ^ 2 / (T : ℝ)) := by field_simp; ring
      _ = (5 / 72 : ℝ) * (16 * C₁ * ((T : ℝ) * Real.sqrt T) / (T : ℝ)) := by rw [hWsq]
      _ = (10 / 9 : ℝ) * (C₁ * Real.sqrt T) := by field_simp; ring
  have hge : (10 / 9 : ℝ) * (C₁ * Real.sqrt T) ≤
      staticPubRegret staticX staticF staticG (staticCap T) (staticPrior T) ν π := by
    rw [← hcalc, ← hconst_int]
    calc (1 / 4 : ℝ) * ∫ r in Set.Icc (1 - a) 1, (1 - r) * ((5 / 16 : ℝ) * (T : ℝ))
        ≤ (1 / 4 : ℝ) * ∫ r in Set.Icc (0 : ℝ) 1, (1 - r) * ∑ t ∈ early, μ t (clamp01 r) :=
          mul_le_mul_of_nonneg_left hlower_set (by norm_num)
      _ ≤ staticPubRegret staticX staticF staticG (staticCap T) (staticPrior T) ν π := by
          rw [← hsum_unif]; exact hint_mono
  have hpos : 0 < C₁ * Real.sqrt T := mul_pos hC₁ (Real.sqrt_pos.mpr hT_pos)
  linarith

/-- **Proposition 4 (`prop:staticpolicy`)**: for every `C₁ > 0`, there is a horizon threshold `T₀`
such that for all `T ≥ T₀` and every (possibly randomized) static policy `π` achieving
`staticPubRegret ≤ C₁ √T` on the prior `staticPrior T`, there exists a true distribution profile
`P ∈ ambiguitySetPrior (staticPrior T) (4 √C₁ · T^{3/4})` on which `π` suffers linear regret
at least `(1 / 16) · T`. -/
theorem prop_staticpolicy (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (ν : Measure Ω) [IsProbabilityMeasure ν]
      (π : StaticPolicy staticX staticG (staticCap T) (T := T) (Ω := Ω)),
      staticPubRegret staticX staticF staticG (staticCap T) (staticPrior T) ν π ≤
        C₁ * Real.sqrt T →
      ∃ P : Fin T → Measure (Set.Icc (0 : ℝ) 1),
        P ∈ ambiguitySetPrior (staticPrior T) (4 * Real.sqrt C₁ * (T : ℝ) ^ (3 / 4 : ℝ)) ∧
        (1 / 16 : ℝ) * (T : ℝ) ≤
          staticPubRegret staticX staticF staticG (staticCap T) P ν π := by
  refine ⟨max 36 (Nat.ceil (((128 / 3 : ℝ) ^ 4) * C₁ ^ 2) + 1), ?_⟩
  intro T hT Ω _ ν _ π hreg
  have hT36 : 36 ≤ T := le_trans (le_max_left _ _) hT
  have hT_pos : 0 < T := by omega
  have hTr_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  let W : ℝ := 4 * Real.sqrt C₁ * (T : ℝ) ^ (3 / 4 : ℝ)
  let a : ℝ := (4 / 3 : ℝ) * W / (T : ℝ)
  have ha_le_eighth : a ≤ 1 / 8 := by
    have hceil : ((128 / 3 : ℝ) ^ 4) * C₁ ^ 2 ≤ (T : ℝ) := by
      have h1 : Nat.ceil (((128 / 3 : ℝ) ^ 4) * C₁ ^ 2) ≤ T := by
        have := le_trans (le_max_right 36 _) hT; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hpow4 : ((128 / 3 : ℝ) * Real.sqrt C₁) ^ 4 ≤ ((T : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      have hL : ((128 / 3 : ℝ) * Real.sqrt C₁) ^ 4 = ((128 / 3 : ℝ) ^ 4) * C₁ ^ 2 := by
        calc ((128 / 3 : ℝ) * Real.sqrt C₁) ^ 4
            = (128 / 3 : ℝ) ^ 4 * ((Real.sqrt C₁) ^ 2) ^ 2 := by ring
          _ = (128 / 3 : ℝ) ^ 4 * C₁ ^ 2 := by rw [Real.sq_sqrt hC₁.le]
      have hR : ((T : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (T : ℝ) := by
        rw [← Real.rpow_natCast ((T : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hTr_pos.le]
        norm_num
      rw [hL, hR]
      exact hceil
    have hroot : (128 / 3 : ℝ) * Real.sqrt C₁ ≤ (T : ℝ) ^ (1 / 4 : ℝ) :=
      le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (Real.rpow_nonneg hTr_pos.le _) hpow4
    have hmul : (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) = (T : ℝ) := by
      rw [← Real.rpow_add hTr_pos]
      norm_num
    have hW_bound : (4 / 3 : ℝ) * W ≤ (1 / 8 : ℝ) * (T : ℝ) := by
      dsimp only [W]
      have h1 : (4 / 3 : ℝ) * (4 * Real.sqrt C₁ * (T : ℝ) ^ (3 / 4 : ℝ)) =
          (1 / 8 : ℝ) * ((128 / 3 : ℝ) * Real.sqrt C₁) * (T : ℝ) ^ (3 / 4 : ℝ) := by ring
      rw [h1]
      calc (1 / 8 : ℝ) * ((128 / 3 : ℝ) * Real.sqrt C₁) * (T : ℝ) ^ (3 / 4 : ℝ)
          ≤ (1 / 8 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) := by
            have h34_nn : 0 ≤ (T : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hTr_pos.le _
            nlinarith
        _ = (1 / 8 : ℝ) * (T : ℝ) := by
            rw [mul_assoc, mul_comm ((T : ℝ) ^ (1 / 4 : ℝ)), hmul]
    exact (div_le_iff₀ hTr_pos).mpr hW_bound
  obtain ⟨rHat, hrHat_ge, hrHat_sum⟩ :=
    claim_staticpolicy hC₁ hT_pos (ha_le_eighth.trans (by norm_num)) ν π hreg
  refine ⟨staticShifted T rHat, ?_, ?_⟩
  · refine mem_ambiguitySetPrior_iff.mpr ⟨fun _ ↦ isProbabilityMeasure_staticDist rHat, ?_⟩
    have h1r : 1 - rHat.1 ≤ a := by linarith
    calc wbdb (staticShifted T rHat) (staticPrior T)
        ≤ (3 / 4 : ℝ) * (T : ℝ) * (1 - rHat.1) := wbdb_staticShifted_le T rHat
      _ ≤ (3 / 4 : ℝ) * (T : ℝ) * a :=
          mul_le_mul_of_nonneg_left h1r (by positivity)
      _ = W := by dsimp only [a]; field_simp
  · have : ∀ t : Fin T, IsProbabilityMeasure (staticShifted T rHat t) :=
      fun _ ↦ isProbabilityMeasure_staticDist rHat
    have := isProbabilityMeasure_unifIcc01
    let N : ℕ := (3 * T) / 4
    let early : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ t.1 < N)
    let late : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ ¬ t.1 < N)
    let μ : Fin T → Set.Icc (0 : ℝ) 1 → ℝ := fun t θ ↦ ∫ ω, π.rule ω t θ 0 ∂ν
    have hμ_meas : ∀ t : Fin T, Measurable (μ t) := fun t ↦ by
      have hm : StronglyMeasurable (fun p : Ω × Set.Icc (0 : ℝ) 1 ↦ π.rule p.1 t p.2 0) :=
        ((measurable_pi_apply 0).comp (π.measurable_rule t)).stronglyMeasurable
      exact hm.integral_prod_left.measurable
    have hμ_nonneg : ∀ t θ, 0 ≤ μ t θ := fun t θ ↦ integral_nonneg fun ω ↦ (π.mem_X ω t θ).1
    have hμ_le_one : ∀ t θ, μ t θ ≤ 1 := fun t θ ↦ by
      have hm : Measurable (fun ω ↦ π.rule ω t θ 0) :=
        ((measurable_pi_apply 0).comp (π.measurable_rule t)).comp
          (measurable_id.prodMk measurable_const)
      have hint : Integrable (fun ω ↦ π.rule ω t θ 0) ν :=
        Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (π.mem_X ω t θ).1]; exact (π.mem_X ω t θ).2)
      simpa using integral_mono hint (integrable_const (1 : ℝ)) fun ω ↦ (π.mem_X ω t θ).2
    have hint_t : ∀ t : Fin T, Integrable
        (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦
          staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t))
        (ν.prod (Measure.pi (staticShifted T rHat))) := fun t ↦ by
      have hm : Measurable (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦
          staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t)) := by
        have heq : (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦
            staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t)) =
            fun z ↦ (z.2 t).1 * staticAct staticG (staticCap T) π z.1 z.2 t 0 := by
          ext z; exact staticF_apply _ _
        rw [heq]
        have h1 : Measurable (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦ (z.2 t).1) :=
          continuous_subtype_val.measurable.comp ((measurable_pi_apply t).comp measurable_snd)
        have h2 : Measurable (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦
            staticAct staticG (staticCap T) π z.1 z.2 t 0) :=
          (measurable_pi_apply 0).comp (measurable_staticAct_apply assumptionOne_static π t)
        exact h1.mul h2
      exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]
        exact assumptionOne_static.abs_f_le_one _
          (staticAct_mem_X assumptionOne_static π z.1 z.2 t) _)
    have hrew_split :
        expectedStaticReward staticX staticF staticG (staticCap T) (staticShifted T rHat) ν π =
          (∑ t ∈ early, ∫ z, staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t)
              ∂(ν.prod (Measure.pi (staticShifted T rHat)))) +
            ∑ t ∈ late, ∫ z, staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t)
              ∂(ν.prod (Measure.pi (staticShifted T rHat))) := by
      rw [expectedStaticReward_def]
      have hfun : (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦
          policyReward staticF z.2 (staticAct staticG (staticCap T) π z.1 z.2)) =
          fun z ↦ ∑ t : Fin T, staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t) := by
        ext z; rw [policyReward_def]
      rw [hfun, integral_finsetSum Finset.univ fun t _ ↦ hint_t t,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T ↦ t.1 < N)]
    have hearly_bound :
        ∑ t ∈ early, ∫ z, staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t)
            ∂(ν.prod (Measure.pi (staticShifted T rHat))) ≤ (21 / 64 : ℝ) * (T : ℝ) := by
      have hterm_le : ∀ t ∈ early,
          ∫ z, staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t)
              ∂(ν.prod (Measure.pi (staticShifted T rHat))) ≤
            (3 / 4 : ℝ) * μ t rHat + 1 / 8 := fun t ht ↦ by
        have ht_lt : t.1 < N := (Finset.mem_filter.mp ht).2
        have hcongr :
            ∫ z, staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t)
                ∂(ν.prod (Measure.pi (staticShifted T rHat))) =
              ∫ z, (z.2 t).1 * π.rule z.1 t (z.2 t) 0
                ∂(ν.prod (Measure.pi (staticShifted T rHat))) := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          have hact := staticAct_eq_rule_of_lt_cap assumptionOne_static π z.1 z.2 (t :=
            t) fun _ ↦ by
            rw [staticCap_apply]; exact_mod_cast (Nat.succ_le_of_lt ht_lt)
          rw [staticF_apply, hact]
        rw [hcongr, integral_rule_apply_prod (staticShifted T rHat) ν π t Subtype.val
          continuous_subtype_val.measurable (B := 1)
          (fun θ ↦ by rw [abs_of_nonneg θ.2.1]; exact θ.2.2)]
        change ∫ θ : Set.Icc (0 : ℝ) 1, θ.1 * μ t θ ∂(staticShifted T rHat t) ≤ _
        rw [staticShifted_apply, integral_staticDist (φ := fun θ : Set.Icc (0 : ℝ) 1 ↦ θ.1 * μ t θ)
          (continuous_subtype_val.measurable.mul (hμ_meas t)) (B := 1)
          (fun θ ↦ by
            rw [abs_mul, abs_of_nonneg θ.2.1, abs_of_nonneg (hμ_nonneg t θ)]
            simpa only [one_mul] using
              mul_le_mul θ.2.2 (hμ_le_one t θ) (hμ_nonneg t θ) (by norm_num))]
        have h1 : (3 / 4 : ℝ) * (rHat.1 * μ t rHat) ≤ (3 / 4 : ℝ) * μ t rHat :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hμ_nonneg t rHat) rHat.2.2)
            (by norm_num)
        have h2 : ∫ θ, θ.1 * μ t θ ∂unifIcc01 ≤ (1 / 2 : ℝ) := by
          rw [← integral_val_unifIcc01]
          have hint1 : Integrable (fun θ : Set.Icc (0 : ℝ) 1 ↦ θ.1 * μ t θ) unifIcc01 :=
            Integrable.of_bound
              (continuous_subtype_val.measurable.mul (hμ_meas t)).aestronglyMeasurable
              1 (Eventually.of_forall fun θ ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg θ.2.1, abs_of_nonneg (hμ_nonneg t θ)]
                simpa only [one_mul] using
                  mul_le_mul θ.2.2 (hμ_le_one t θ) (hμ_nonneg t θ) (by norm_num))
          have hint2 : Integrable (fun θ : Set.Icc (0 : ℝ) 1 ↦ θ.1) unifIcc01 :=
            Integrable.of_bound continuous_subtype_val.measurable.aestronglyMeasurable 1
              (Eventually.of_forall fun θ ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg θ.2.1]
                exact θ.2.2)
          exact integral_mono hint1 hint2 fun θ ↦ mul_le_of_le_one_right θ.2.1 (hμ_le_one t θ)
        linarith
      have hcard_early : early.card ≤ N := by
        have hsub : early.image Fin.val ⊆ Finset.range N := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
        calc early.card = (early.image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range N).card := Finset.card_le_card hsub
          _ = N := Finset.card_range N
      have hN_le : (N : ℝ) ≤ (3 / 4 : ℝ) * (T : ℝ) := by
        have h4 : (4 : ℝ) * (N : ℝ) ≤ 3 * (T : ℝ) := by exact_mod_cast Nat.mul_div_le (3 * T) 4
        linarith
      calc ∑ t ∈ early, ∫ z, staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t)
              ∂(ν.prod (Measure.pi (staticShifted T rHat)))
          ≤ ∑ t ∈ early, ((3 / 4 : ℝ) * μ t rHat + 1 / 8) :=
            Finset.sum_le_sum hterm_le
        _ = (3 / 4 : ℝ) * (∑ t ∈ early, μ t rHat) + (early.card : ℝ) * (1 / 8 : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 / 4 : ℝ) * ((5 / 16 : ℝ) * (T : ℝ)) + (N : ℝ) * (1 / 8 : ℝ) := by
            have hcr : (early.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard_early
            linarith [hrHat_sum]
        _ ≤ (21 / 64 : ℝ) * (T : ℝ) := by linarith
    have hlate_bound :
        ∑ t ∈ late, ∫ z, staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t)
            ∂(ν.prod (Measure.pi (staticShifted T rHat))) ≤
          (14 / 64 : ℝ) * (T : ℝ) + 21 / 32 := by
      have hterm_le : ∀ t : Fin T,
          ∫ z, staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t)
              ∂(ν.prod (Measure.pi (staticShifted T rHat))) ≤ (7 / 8 : ℝ) := fun t ↦ by
        have hm_val : Measurable (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦ (z.2 t).1) :=
          continuous_subtype_val.measurable.comp ((measurable_pi_apply t).comp measurable_snd)
        have hint_val : Integrable (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦ (z.2 t).1)
            (ν.prod (Measure.pi (staticShifted T rHat))) :=
          Integrable.of_bound hm_val.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (z.2 t).2.1]; exact (z.2 t).2.2)
        have hle_val : ∫ z, staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t)
            ∂(ν.prod (Measure.pi (staticShifted T rHat))) ≤
            ∫ z, (z.2 t).1 ∂(ν.prod (Measure.pi (staticShifted T rHat))) :=
          integral_mono (hint_t t) hint_val fun z ↦ by
            rw [staticF_apply]
            exact mul_le_of_le_one_right (z.2 t).2.1
              (staticAct_mem_X assumptionOne_static π z.1 z.2 t).2
        have heval : ∫ z : Ω × (Fin T → Set.Icc (0 : ℝ) 1), (z.2 t).1
            ∂(ν.prod (Measure.pi (staticShifted T rHat))) =
            ∫ θ : Set.Icc (0 : ℝ) 1, θ.1 ∂(staticDist rHat) := by
          have hproj : (ν.prod (Measure.pi (staticShifted T rHat))).map
              (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦ z.2 t) = staticDist rHat := by
            have h1 : (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦ z.2 t) =
                (fun H : Fin T → Set.Icc (0 : ℝ) 1 ↦ H t) ∘ Prod.snd := rfl
            rw [h1, ← Measure.map_map (measurable_pi_apply t) measurable_snd, Measure.map_snd_prod,
              measure_univ, one_smul, (measurePreserving_eval (staticShifted T rHat) t).map_eq,
              staticShifted_apply]
          have himap : ∫ θ : Set.Icc (0 : ℝ) 1, θ.1
              ∂((ν.prod (Measure.pi (staticShifted T rHat))).map
                (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦ z.2 t)) =
              ∫ z : Ω × (Fin T → Set.Icc (0 : ℝ) 1), (z.2 t).1
                ∂(ν.prod (Measure.pi (staticShifted T rHat))) :=
            integral_map ((measurable_pi_apply t).comp measurable_snd).aemeasurable
              continuous_subtype_val.measurable.aestronglyMeasurable
          rw [hproj] at himap
          exact himap.symm
        rw [heval, integral_staticDist continuous_subtype_val.measurable (B := 1)
          (fun θ ↦ by rw [abs_of_nonneg θ.2.1]; exact θ.2.2), integral_val_unifIcc01] at hle_val
        linarith [rHat.2.2]
      have hcard_late : late.card ≤ T - N := by
        have hN_le_T : N ≤ T := by omega
        have hearly_card : early.card = N := by
          suffices h : early.card = (Finset.univ : Finset (Fin N)).card from
            h.trans (Fintype.card_fin N)
          refine Finset.card_bij
            (fun t ht ↦ ⟨t.1, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
          · intro b _
            refine ⟨⟨b.1, Nat.lt_of_lt_of_le b.isLt hN_le_T⟩, ?_, by ext; rfl⟩
            simp [early, b.isLt]
        have htot : early.card + late.card = T := by
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
            Finset.filter_union_filter_not_eq, Finset.card_univ, Fintype.card_fin]
        omega
      have hTN : ((T - N : ℕ) : ℝ) ≤ (T : ℝ) / 4 + 3 / 4 := by
        have h4 : 3 * T ≤ 4 * N + 3 := by omega
        have hN_le_T : N ≤ T := by omega
        have hsub : ((T - N : ℕ) : ℝ) = (T : ℝ) - (N : ℝ) := Nat.cast_sub hN_le_T
        have h4r : 3 * (T : ℝ) ≤ 4 * (N : ℝ) + 3 := by exact_mod_cast h4
        linarith
      calc ∑ t ∈ late, ∫ z, staticF (staticAct staticG (staticCap T) π z.1 z.2 t) (z.2 t)
              ∂(ν.prod (Measure.pi (staticShifted T rHat)))
          ≤ ∑ _t ∈ late, (7 / 8 : ℝ) := Finset.sum_le_sum fun t _ ↦ hterm_le t
        _ = (late.card : ℝ) * (7 / 8 : ℝ) := by simp
        _ ≤ ((T - N : ℕ) : ℝ) * (7 / 8 : ℝ) := by
            have hcl : (late.card : ℝ) ≤ ((T - N : ℕ) : ℝ) := by exact_mod_cast hcard_late
            linarith
        _ ≤ ((T : ℝ) / 4 + 3 / 4) * (7 / 8 : ℝ) := by linarith
        _ = (14 / 64 : ℝ) * (T : ℝ) + 21 / 32 := by ring
    have hpub_ge : (48 / 64 : ℝ) * (T : ℝ) - (3 / 4 : ℝ) * a * (T : ℝ) - 1 ≤
        pubVal staticX staticF staticG (staticCap T) (staticShifted T rHat) := by
      have hN_ge : (3 / 4 : ℝ) * (T : ℝ) - 1 ≤ (N : ℝ) := by
        have h4 : 3 * T ≤ 4 * N + 3 := by omega
        have h4r : 3 * (T : ℝ) ≤ 4 * (N : ℝ) + 3 := by exact_mod_cast h4
        linarith
      have h1a_nn : 0 ≤ 1 - a := by linarith
      have ha_nn : 0 ≤ a := by positivity
      calc (48 / 64 : ℝ) * (T : ℝ) - (3 / 4 : ℝ) * a * (T : ℝ) - 1
          ≤ ((3 / 4 : ℝ) * (T : ℝ) - 1) * (1 - a) := by nlinarith
        _ ≤ (N : ℝ) * (1 - a) := mul_le_mul_of_nonneg_right hN_ge h1a_nn
        _ ≤ (N : ℝ) * rHat.1 := mul_le_mul_of_nonneg_left hrHat_ge (Nat.cast_nonneg N)
        _ ≤ pubVal staticX staticF staticG (staticCap T) (staticShifted T rHat) :=
            pubVal_staticShifted_ge T rHat
    rw [staticPubRegret_def, hrew_split]
    have hT36r : (36 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT36
    have haT : (3 / 4 : ℝ) * a * (T : ℝ) ≤ (6 / 64 : ℝ) * (T : ℝ) := by nlinarith
    linarith

end Papers.arxiv_2012_06961
