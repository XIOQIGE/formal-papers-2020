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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2012_07933.FiniteSupportATP1
public import Papers.arxiv_2012_07933.FiniteSupportBellman
public import Papers.arxiv_2012_07933.Problem
public import Papers.arxiv_2012_07933.ProphetBound
public import Papers.arxiv_2012_07933.Regularity
public import Papers.arxiv_2012_07933.ResourceIndepATP2
public import Papers.arxiv_2012_07933.ResourceIndepBound
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Tactic.FinCases
import Papers.arxiv_2012_07933.FiniteSupportLower
import Papers.arxiv_2012_07933.FiniteSupportRegret
import Papers.arxiv_2012_07933.ResourceIndepPolicy
import Papers.arxiv_2012_07933.ThresholdSensitivity
import Papers.arxiv_2012_07933.Thresholds

/-!
# Non-Degenerate Domain Witnesses for Sections 3 and 4

This module constructs concrete, non-degenerate `2`-resource, `2`-type instances on
`TauCeti.Probability.uniformMeasure 0 1` verifying joint satisfiability of all hypotheses of
the main theorems in Sections 3 and 4 of Jiang and Zhang (`arXiv:2012.07933`):

1. `finiteSupportBenchmarkModel`: a `FiniteRewardModel 2 2` with probabilities `(1 / 3, 2 / 3)`,
   reversed resource-reward preferences `![![4, 2], ![3, 5]]`, heterogeneous weights
   `![![1, 2], ![3, 1]]`, uniform size laws on `(0, 1]`, and capacities `c = ![1, 2]`.
2. `resourceIndepBenchmarkModel`: a `2`-resource, `2`-type `IsResourceIndep` model with
   probabilities `(1 / 2, 1 / 2)`, distinct rewards `rVal = ![1, 2]`, unit weights, uniform
   size laws on `(0, 1]`, and capacities `c = ![1, 1]`.

## Main declarations

* `finiteSupportBenchmarkModel`, `finiteSupportBenchmarkModel_def`: non-degenerate `2 × 2`
  finite-support model.
* `finiteSupportBenchmark_hypotheses`, `finiteSupportBenchmark_main_bounds`: joint verification
  of typical-class regularity, positivity, convexity, `O(n m^2 log T)` regret, `\Omega(T^{1/2})`
  offline lower bound, and asymptotic optimality.
* `resourceIndepBenchmarkModel`, `resourceIndepBenchmarkModel_def`: non-degenerate `2 × 2`
  resource-independent model.
* `resourceIndepBenchmark_hypotheses`, `resourceIndepBenchmark_main_bounds`: joint verification
  of resource independence, convexity, `O(m log T)` regret, and `\Omega(T^{1/2})` lower bound.

## Source correspondence

* Section 3 (Assumption `\ref{newassump1}`, Assumption `\ref{assumption1}`, Lemma `\ref{newlemma1}`,
  Theorem `\ref{Main3}`, Theorem `\ref{Main2}`): `finiteSupportBenchmarkModel`,
  `finiteSupportBenchmark_main_bounds`.
* Section 4 (Assumption `\ref{newassump3}`, Theorem `\ref{TRmain1}`, Lemma `\ref{aplemma2}`,
  Theorem `\ref{TRMain2}`, Theorem `\ref{Main4}`): `resourceIndepBenchmarkModel`,
  `resourceIndepBenchmark_main_bounds`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2012_07933

/-! ### Finite-support `2 × 2` benchmark witness -/

/-- Concrete non-degenerate `2`-resource, `2`-type finite-support model with probabilities
`![1 / 3, 2 / 3]`, reversed reward vectors `![![4, 2], ![3, 5]]`, heterogeneous deterministic
weights `![![1, 2], ![3, 1]]`, and `Uniform(0, 1)` scalar size distributions. -/
noncomputable def finiteSupportBenchmarkModel : FiniteRewardModel 2 2 where
  p := ![1 / 3, 2 / 3]
  r := ![![4, 2], ![3, 5]]
  b := ![![1, 2], ![3, 1]]
  sizeLaw _ := TauCeti.Probability.uniformMeasure 0 1
  p_nonneg i := by fin_cases i <;> norm_num
  p_sum_eq_one := by rw [Fin.sum_univ_two]; norm_num
  r_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  r_inj i₁ i₂ heq := by
    fin_cases i₁ <;> fin_cases i₂
    · rfl
    · exact absurd (congrFun heq 0) (by norm_num)
    · exact absurd (congrFun heq 0) (by norm_num)
    · rfl
  b_pos i j := by fin_cases i <;> fin_cases j <;> norm_num
  sizeLaw_prob _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  sizeLaw_pos _ := isTypicalClass_uniformUnit.nonpos_zero
  cdf_continuous _ := isTypicalClass_uniformUnit.cdf_continuous

/-- Unfolding lemma for `finiteSupportBenchmarkModel`. -/
theorem finiteSupportBenchmarkModel_def :
    finiteSupportBenchmarkModel =
      ({ p := ![1 / 3, 2 / 3]
         r := ![![4, 2], ![3, 5]]
         b := ![![1, 2], ![3, 1]]
         sizeLaw := fun _ ↦ TauCeti.Probability.uniformMeasure 0 1
         p_nonneg := fun i ↦ by fin_cases i <;> norm_num
         p_sum_eq_one := by rw [Fin.sum_univ_two]; norm_num
         r_nonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
         r_inj := fun i₁ i₂ heq ↦ by
           fin_cases i₁ <;> fin_cases i₂
           · rfl
           · exact absurd (congrFun heq 0) (by norm_num)
           · exact absurd (congrFun heq 0) (by norm_num)
           · rfl
         b_pos := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
         sizeLaw_prob := fun _ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
         sizeLaw_pos := fun _ ↦ isTypicalClass_uniformUnit.nonpos_zero
         cdf_continuous := fun _ ↦ isTypicalClass_uniformUnit.cdf_continuous } :
        FiniteRewardModel 2 2) :=
  (rfl)

/-- Joint verification of nonnegativity, typical-class regularity, positive `cdf` at `ωbar = 1`,
and active positive reward/capacity hypotheses for `finiteSupportBenchmarkModel` with `c = ![1, 2]`.
-/
theorem finiteSupportBenchmark_hypotheses :
    let c : Fin 2 → ℝ := ![1, 2]
    (∀ j, 0 ≤ c j) ∧
      (∀ i, IsTypicalClass (finiteSupportBenchmarkModel.sizeLaw i)
        (TauCeti.Probability.uniformPDFReal 0 1) 1 (1 / 2) (3 / 2) 3) ∧
      (∀ i, 0 < ProbabilityTheory.cdf (finiteSupportBenchmarkModel.sizeLaw i) 1) ∧
      (∃ i j, 0 < finiteSupportBenchmarkModel.p i ∧
        0 < finiteSupportBenchmarkModel.r i j ∧ 0 < c j) := by
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun _ ↦ isTypicalClass_uniformUnit,
    fun _ ↦ cdf_uniformUnit_one_pos, ⟨0, 0, ?_⟩⟩
  rw [finiteSupportBenchmarkModel_def]
  norm_num

/-- Joint non-vacuity check instantiating reciprocal threshold convexity, `O(n m^2 (log T + 1))`
`ATP₁` regret, the polynomial offline lower bound, and asymptotic optimality of `ATP₁` on
`finiteSupportBenchmarkModel` with `c = ![1, 2]`. -/
theorem finiteSupportBenchmark_main_bounds :
    let c : Fin 2 → ℝ := ![1, 2]
    (∀ (rem : ℕ), rem ≠ 0 → ∀ (cRow : Fin 2 → ℝ) (j k : Fin 2), k ≤ j →
      ConvexOn ℝ
        {x : ℝ |
          0 < subLPCapTarget finiteSupportBenchmarkModel 0 rem
              (Function.update cRow (subLPOrder finiteSupportBenchmarkModel 0 k) x) (j.1 + 1) ∧
          subLPCapTarget finiteSupportBenchmarkModel 0 rem
              (Function.update cRow (subLPOrder finiteSupportBenchmarkModel 0 k) x) (j.1 + 1) ≤
            intSize (finiteSupportBenchmarkModel.sizeLaw 0) 1}
        (fun x : ℝ ↦
          ((subLPThreshold finiteSupportBenchmarkModel 0 rem
            (Function.update cRow (subLPOrder finiteSupportBenchmarkModel 0 k) x)
            (j.1 + 1)).toReal)⁻¹)) ∧
    (∀ T : ℕ, ∃ cStar : Fin 2 → Fin 2 → ℝ,
      IsCapSplit c cStar ∧
      regret finiteSupportBenchmarkModel.arrivalMeasure c
          (atp1Policy finiteSupportBenchmarkModel cStar T) ≤
        2 * (2 : ℝ) * (2 : ℝ) ^ 2 *
          (Finset.univ.sup' ⟨(0 : Fin 2), Finset.mem_univ _⟩
            (subMaxReward finiteSupportBenchmarkModel)) *
          typicalM (1 / 2) (3 / 2) 3 * (Real.log (T : ℝ) + 1) +
        ∑ i : Fin 2, subMaxReward finiteSupportBenchmarkModel i *
          (atp1SubCutIndex finiteSupportBenchmarkModel i c 1 : ℝ)) ∧
    (∃ α C : ℝ, ∃ T₀ : ℕ, 0 < α ∧ (1 : ℝ) / 3 = (1 / 2 : ℝ) ^ α ∧ 0 < C ∧
      ∀ T : ℕ, T₀ ≤ T → C * (T : ℝ) ^ (1 / (1 + α)) ≤
        expectedOfflineVal finiteSupportBenchmarkModel.arrivalMeasure c T) ∧
    (∃ cStar : ℕ → Fin 2 → Fin 2 → ℝ,
      (∀ T, IsCapSplit c (cStar T)) ∧
      Tendsto (fun T : ℕ ↦
        expectedPolicyReward finiteSupportBenchmarkModel.arrivalMeasure
            (atp1Policy finiteSupportBenchmarkModel (cStar T) T) /
          expectedOfflineVal finiteSupportBenchmarkModel.arrivalMeasure c T)
        atTop (𝓝 1)) := by
  intro c
  obtain ⟨hc, hTyp, hω, hpos⟩ := finiteSupportBenchmark_hypotheses
  have hp0 : finiteSupportBenchmarkModel.p 0 ≠ 0 := by
    rw [finiteSupportBenchmarkModel_def]; norm_num
  refine ⟨fun rem hrem cRow j k hkj ↦
    convexOn_inv_subLPThreshold finiteSupportBenchmarkModel hp0 hrem (hTyp 0) (hω 0) cRow j k hkj,
    fun T ↦ ?_,
    finiteSupport_expectedOfflineVal_lower finiteSupportBenchmarkModel hc hTyp hω hpos,
    atp1_expectedPolicyReward_ratio_tendsto_one finiteSupportBenchmarkModel hc hTyp hω hpos⟩
  simpa using regret_atp1Policy_le_nm2 finiteSupportBenchmarkModel hc hTyp hω T

/-! ### Resource-independent `2 × 2` benchmark witness -/

/-- Reward vector `![1, 2]` for the two-type resource-independent benchmark model. -/
def resourceIndepBenchmarkRewards : Fin 2 → ℝ := ![1, 2]

/-- Concrete non-degenerate `2`-resource, `2`-type resource-independent model with probabilities
`![1 / 2, 1 / 2]`, rewards `![1, 2]`, unit resource weights, and `Uniform(0, 1)` size laws. -/
noncomputable def resourceIndepBenchmarkModel : FiniteRewardModel 2 2 where
  p := ![1 / 2, 1 / 2]
  r i _ := resourceIndepBenchmarkRewards i
  b _ _ := 1
  sizeLaw _ := TauCeti.Probability.uniformMeasure 0 1
  p_nonneg i := by fin_cases i <;> norm_num
  p_sum_eq_one := by rw [Fin.sum_univ_two]; norm_num
  r_nonneg i _ := by fin_cases i <;> norm_num [resourceIndepBenchmarkRewards]
  r_inj i₁ i₂ heq := by
    fin_cases i₁ <;> fin_cases i₂
    · rfl
    · exact absurd (congrFun heq 0) (by norm_num [resourceIndepBenchmarkRewards])
    · exact absurd (congrFun heq 0) (by norm_num [resourceIndepBenchmarkRewards])
    · rfl
  b_pos _ _ := zero_lt_one
  sizeLaw_prob _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  sizeLaw_pos _ := isTypicalClass_uniformUnit.nonpos_zero
  cdf_continuous _ := isTypicalClass_uniformUnit.cdf_continuous

/-- Unfolding lemma for `resourceIndepBenchmarkModel`. -/
theorem resourceIndepBenchmarkModel_def :
    resourceIndepBenchmarkModel =
      ({ p := ![1 / 2, 1 / 2]
         r := fun i _ ↦ resourceIndepBenchmarkRewards i
         b := fun _ _ ↦ 1
         sizeLaw := fun _ ↦ TauCeti.Probability.uniformMeasure 0 1
         p_nonneg := fun i ↦ by fin_cases i <;> norm_num
         p_sum_eq_one := by rw [Fin.sum_univ_two]; norm_num
         r_nonneg := fun i _ ↦ by fin_cases i <;> norm_num [resourceIndepBenchmarkRewards]
         r_inj := fun i₁ i₂ heq ↦ by
           fin_cases i₁ <;> fin_cases i₂
           · rfl
           · exact absurd (congrFun heq 0) (by norm_num [resourceIndepBenchmarkRewards])
           · exact absurd (congrFun heq 0) (by norm_num [resourceIndepBenchmarkRewards])
           · rfl
         b_pos := fun _ _ ↦ zero_lt_one
         sizeLaw_prob := fun _ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
         sizeLaw_pos := fun _ ↦ isTypicalClass_uniformUnit.nonpos_zero
         cdf_continuous := fun _ ↦ isTypicalClass_uniformUnit.cdf_continuous } :
        FiniteRewardModel 2 2) :=
  (rfl)

/-- `resourceIndepBenchmarkModel` satisfies `IsResourceIndep resourceIndepBenchmarkRewards`. -/
theorem isResourceIndep_resourceIndepBenchmark :
    IsResourceIndep resourceIndepBenchmarkModel resourceIndepBenchmarkRewards :=
  (isResourceIndep_iff _ _).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Joint verification of resource independence, capacity nonnegativity and positivity,
typical-class regularity, positive `cdf` at `ωbar = 1`, and active positive reward/probability
hypotheses for `resourceIndepBenchmarkModel` with `c = ![1, 1]`. -/
theorem resourceIndepBenchmark_hypotheses :
    let c : Fin 2 → ℝ := ![1, 1]
    IsResourceIndep resourceIndepBenchmarkModel resourceIndepBenchmarkRewards ∧
      (∀ j, 0 ≤ c j) ∧
      0 < ∑ j, c j ∧
      (∀ i, IsTypicalClass (resourceIndepBenchmarkModel.sizeLaw i)
        (TauCeti.Probability.uniformPDFReal 0 1) 1 (1 / 2) (3 / 2) 3) ∧
      (∀ i, 0 < ProbabilityTheory.cdf (resourceIndepBenchmarkModel.sizeLaw i) 1) ∧
      (∃ i, 0 < resourceIndepBenchmarkModel.p i ∧ 0 < resourceIndepBenchmarkRewards i) := by
  refine ⟨isResourceIndep_resourceIndepBenchmark, fun j ↦ by fin_cases j <;> norm_num, ?_,
    fun _ ↦ isTypicalClass_uniformUnit, fun _ ↦ cdf_uniformUnit_one_pos, ⟨1, ?_⟩⟩
  · rw [Fin.sum_univ_two]; norm_num
  · rw [resourceIndepBenchmarkModel_def]; norm_num [resourceIndepBenchmarkRewards]

/-- Joint non-vacuity check instantiating the resource-independent prophet upper bound,
reciprocal shared-threshold convexity, `O(m (log T + 1))` regret for `ATP₂`, and the polynomial
offline lower bound on `resourceIndepBenchmarkModel` with `c = ![1, 1]`. -/
theorem resourceIndepBenchmark_main_bounds :
    let c : Fin 2 → ℝ := ![1, 1]
    (∀ T : ℕ, expectedOfflineVal resourceIndepBenchmarkModel.arrivalMeasure c T ≤
      (T : ℝ) * ∑ i : Fin 2,
        resourceIndepBenchmarkModel.p i * resourceIndepBenchmarkRewards i *
          cdfExt (resourceIndepBenchmarkModel.sizeLaw i)
            (ENNReal.ofReal (resourceIndepBenchmarkRewards i) *
              sharedThreshold resourceIndepBenchmarkModel resourceIndepBenchmarkRewards T c)) ∧
    (∀ (rem : ℕ), rem ≠ 0 → ∀ (j : Fin 2),
      ConvexOn ℝ
        {x : ℝ |
          0 < (∑ t, Function.update c j x t) / (rem : ℝ) ∧
          (∑ t, Function.update c j x t) / (rem : ℝ) ≤
            sharedIntSize resourceIndepBenchmarkModel resourceIndepBenchmarkRewards
              (1 / maxReward resourceIndepBenchmarkRewards)}
        (fun x : ℝ ↦
          ((sharedThreshold resourceIndepBenchmarkModel resourceIndepBenchmarkRewards rem
            (Function.update c j x)).toReal)⁻¹)) ∧
    (∀ T : ℕ, regret resourceIndepBenchmarkModel.arrivalMeasure c
        (atp2Policy resourceIndepBenchmarkModel resourceIndepBenchmarkRewards T c) ≤
      (Real.log T + 1) * (2 * (2 : ℝ) * typicalM (1 / 2) (3 / 2) 3 - (2 : ℝ)) *
          maxReward resourceIndepBenchmarkRewards +
        maxReward resourceIndepBenchmarkRewards *
          (atp2CutIndex resourceIndepBenchmarkModel resourceIndepBenchmarkRewards c 1 : ℝ)) ∧
    (∃ α C : ℝ, ∃ T₀ : ℕ, 0 < α ∧ (1 : ℝ) / 3 = (1 / 2 : ℝ) ^ α ∧ 0 < C ∧
      ∀ T : ℕ, T₀ ≤ T → C * (T : ℝ) ^ (1 / (1 + α)) ≤
        expectedOfflineVal resourceIndepBenchmarkModel.arrivalMeasure c T) := by
  intro c
  obtain ⟨hr, hc, hcPos, hTyp, hω, hpos⟩ := resourceIndepBenchmark_hypotheses
  exact ⟨fun T ↦ expectedOfflineVal_le_resourceIndep_bound resourceIndepBenchmarkModel
      resourceIndepBenchmarkRewards hr c hc T,
    fun rem hrem j ↦ convexOn_inv_sharedThreshold resourceIndepBenchmarkModel
      resourceIndepBenchmarkRewards (by norm_num) hr hrem hTyp hω hpos c j,
    fun T ↦ regret_atp2Policy_le resourceIndepBenchmarkModel resourceIndepBenchmarkRewards
      hr hTyp hω hc,
    resourceIndep_expectedOfflineVal_lower (by norm_num) resourceIndepBenchmarkModel
      resourceIndepBenchmarkRewards hr hTyp hω hpos hc hcPos⟩

end Papers.arxiv_2012_07933

end
