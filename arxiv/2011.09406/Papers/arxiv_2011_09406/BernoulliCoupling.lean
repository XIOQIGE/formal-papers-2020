module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchi Chawla, Kira Goldner, Anna R.
   Karlin, J. Benjamin Miller, "Non-Adaptive Matroid Prophet Inequalities", arXiv:2011.09406,
   https://arxiv.org/abs/2011.09406. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09406.ExAnteReduction

import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Bernoulli Coupling for Lemma 1 (`main.tex:626-653`)

This module proves the exact Bernoulli coupling identity and inequality corresponding to the
second assertion of Lemma 1 (`\label{lem:reduction}`, `main.tex:626-629`): for any finite matroid
`M`, independent nonnegative integrable weights `X`, quantile-threshold family `qt`, subset `S`,
and arbitrary arrival order `order`, averaging the greedy non-adaptive threshold algorithm over
independent quantile tie-breaking choices `C ⊆ S` yields expected value at least (and equal when
`(qt e).expectedVal μ (X e) = p e * t e`) the expected value `bernoulliAlgExpectedVal M p t S order`
of the greedy algorithm on the coupled Bernoulli instance `X'`.

## Main results

* `avg_alg_realizedRule_eq`: exact expansion of the randomized quantile-threshold algorithm's
  expected value across active subsets `A ⊆ S`.
* `bernoulli_exact_coupling_ge`: exact coupling inequality
  `bernoulliAlgExpectedVal M p t S order ≤ E_C[alg M μ X (realizedRule qt S C) order]`.
* `bernoulli_exact_coupling_eq`: exact coupling equality when
  `∀ e ∈ S, (qt e).expectedVal μ (X e) = p e * t e`.
* `bernoulli_exact_coupling_continuous`: deterministic `WithTop ℝ` coupling inequality for
  atomless distributions.
-/

public section

namespace Papers.arxiv_2011_09406

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

section BernoulliCoupling

variable {E : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- Any element chosen by the indicator threshold rule on `A` must belong to `A`. -/
private lemma mem_of_mem_greedyThresholdSelect_indicator [DecidableEq E] (M : Matroid E)
    {A : Finset E} {order : List E} {e : E}
    (heI : e ∈ greedyThresholdSelect M (fun j ↦ if j ∈ A then .ge 0 else .never)
      order (fun _ ↦ 0)) : e ∈ A := by
  have he_acc0 := greedyThresholdSelect_accepts M
    (fun j ↦ if j ∈ A then .ge 0 else .never) order (fun _ ↦ 0) heI
  by_contra hnot
  simp [hnot] at he_acc0

/-- Evaluating the indicator threshold rule on nonnegative weights `t` selects the same set as
evaluating it on constant `0`. -/
private lemma greedyThresholdSelect_indicator_eq_zero [DecidableEq E] (M : Matroid E)
    {A : Finset E} {t : E → ℝ} (ht0 : ∀ e, 0 ≤ t e) (order : List E) :
    greedyThresholdSelect M (fun j ↦ if j ∈ A then .ge 0 else .never) order
        (fun j ↦ if j ∈ A then t j else 0) =
      greedyThresholdSelect M (fun j ↦ if j ∈ A then .ge 0 else .never) order (fun _ ↦ 0) := by
  refine greedyThresholdSelect_congr_accepts M _ order fun j ↦ ?_
  by_cases hj : j ∈ A
  · simp [hj, ht0 j]
  · simp [hj]

/-- Removing an element `e ∈ A` factors `p e` out of `bernoulliSubsetWeight p S A`. -/
private lemma bernoulliSubsetWeight_eq_mul_erase [DecidableEq E] (p : E → ℝ) {S A : Finset E}
    {e : E} (heA : e ∈ A) :
    bernoulliSubsetWeight p S A = p e * bernoulliSubsetWeight p (S.erase e) (A.erase e) := by
  have hprodA : ∏ j ∈ A, p j = p e * ∏ j ∈ A.erase e, p j :=
    (Finset.mul_prod_erase A p heA).symm
  have hsdiff : S \ A = S.erase e \ A.erase e := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨hxS, hxA⟩
      exact ⟨⟨fun hxe ↦ hxA (hxe ▸ heA), hxS⟩, fun h ↦ hxA h.2⟩
    · rintro ⟨⟨hne, hxS⟩, hxnot⟩
      exact ⟨hxS, fun hxA ↦ hxnot ⟨hne, hxA⟩⟩
  rw [bernoulliSubsetWeight_eq_prod, bernoulliSubsetWeight_eq_prod, hprodA, hsdiff]
  ring

/-- Expansion of `alg M μ X τ order` over all active subsets `A ⊆ S` when `τ` is supported on `S`
and `X` is mutually independent. -/
private lemma alg_eq_sum_powerset_bernoulli [Finite E] [DecidableEq E] (M : Matroid E)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_int : ∀ e, Integrable (X e) μ)
    (hX_indep : iIndepFun X μ) (τ : E → ThresholdRule) {S : Finset E}
    (hτ_supp : ∀ e ∉ S, τ e = .never) (order : List E) :
    alg M μ X τ order =
      ∑ A ∈ S.powerset,
        ∑ e ∈ greedyThresholdSelect M (fun j ↦ if j ∈ A then .ge 0 else .never)
            order (fun _ ↦ 0),
          (∫ ω, Set.indicator {ω' | (τ e).accepts (X e ω')} (X e) ω ∂μ) *
            bernoulliSubsetWeight (fun j ↦ μ.real {ω | (τ j).accepts (X j ω)})
              (S.erase e) (A.erase e) := by
  classical
  have := Fintype.ofFinite E
  let I : Finset E → Finset E := fun A ↦
    greedyThresholdSelect M (fun j ↦ if j ∈ A then .ge 0 else .never) order (fun _ ↦ 0)
  let cell : Finset E → Set Ω := fun A ↦
    ⋂ j ∈ S, if j ∈ A then {ω | (τ j).accepts (X j ω)} else {ω | ¬ (τ j).accepts (X j ω)}
  have hcell_meas : ∀ A : Finset E, MeasurableSet (cell A) := fun A ↦
    MeasurableSet.biInter S.countable_toSet fun j _ ↦ by
      split_ifs
      · exact (τ j).measurableSet_preimage (hX_meas j)
      · exact ((τ j).measurableSet_preimage (hX_meas j)).compl
  -- Pointwise decomposition of `algVal` over the partition `{cell A | A ⊆ S}`.
  have hpw : ∀ ω : Ω,
      algVal M τ order (fun j ↦ X j ω) =
        ∑ A ∈ S.powerset, ∑ e ∈ I A, (cell A).indicator (X e) ω := by
    intro ω
    let Aω : Finset E := S.filter (fun j ↦ (τ j).accepts (X j ω))
    have hAω_mem : Aω ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ S)
    have hω_in : ω ∈ cell Aω := by
      refine Set.mem_iInter₂.mpr fun j hjS ↦ ?_
      by_cases hj : (τ j).accepts (X j ω)
      · have hjA : j ∈ Aω := Finset.mem_filter.mpr ⟨hjS, hj⟩
        simpa [hjA] using hj
      · have hjA : j ∉ Aω := fun h ↦ hj (Finset.mem_filter.mp h).2
        simpa [hjA] using hj
    have hω_out : ∀ A ∈ S.powerset, A ≠ Aω → ω ∉ cell A := by
      intro A hA hne hmem
      apply hne
      have hAS : A ⊆ S := Finset.mem_powerset.mp hA
      ext j
      simp only [Aω, Finset.mem_filter]
      by_cases hjS : j ∈ S
      · have h := Set.mem_iInter₂.mp hmem j hjS
        by_cases hjA : j ∈ A
        · simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq] at h
          exact ⟨fun _ ↦ ⟨hjS, h⟩, fun _ ↦ hjA⟩
        · simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq] at h
          exact ⟨fun h1 ↦ absurd h1 hjA, fun h2 ↦ absurd h2.2 h⟩
      · exact ⟨fun h1 ↦ absurd (hAS h1) hjS, fun h2 ↦ absurd h2.1 hjS⟩
    have hsel : greedyThresholdSelect M τ order (fun j ↦ X j ω) = I Aω := by
      refine greedyThresholdSelect_congr_rule M order fun j ↦ ?_
      by_cases hjS : j ∈ S
      · by_cases hj : (τ j).accepts (X j ω)
        · have hjA : j ∈ Aω := Finset.mem_filter.mpr ⟨hjS, hj⟩
          simp only [hjA, ↓reduceIte, ThresholdRule.accepts_ge, le_refl, iff_true]
          exact hj
        · have hjA : j ∉ Aω := fun h ↦ hj (Finset.mem_filter.mp h).2
          simp only [hjA, ↓reduceIte, ThresholdRule.not_accepts_never, iff_false]
          exact hj
      · have hjA : j ∉ Aω := fun h ↦ hjS (Finset.mem_filter.mp h).1
        rw [hτ_supp j hjS]
        simp [hjA]
    rw [Finset.sum_eq_single Aω]
    · rw [algVal_eq_sum, hsel]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [Set.indicator, hω_in]
    · intro A hA hne
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      simp [Set.indicator, hω_out A hA hne]
    · intro hnot
      exact absurd hAω_mem hnot
  rw [alg_eq_integral]
  have hint_inner : ∀ A ∈ S.powerset,
      Integrable (fun ω ↦ ∑ e ∈ I A, (cell A).indicator (X e) ω) μ := fun A _ ↦
    integrable_finsetSum (I A) fun e _ ↦ (hX_int e).indicator (hcell_meas A)
  calc ∫ ω, algVal M τ order (fun j ↦ X j ω) ∂μ
      = ∫ ω, ∑ A ∈ S.powerset, ∑ e ∈ I A, (cell A).indicator (X e) ω ∂μ := by
          congr 1; funext ω; exact hpw ω
    _ = ∑ A ∈ S.powerset, ∫ ω, ∑ e ∈ I A, (cell A).indicator (X e) ω ∂μ :=
          integral_finsetSum S.powerset hint_inner
    _ = ∑ A ∈ S.powerset, ∑ e ∈ I A, ∫ ω, (cell A).indicator (X e) ω ∂μ := by
          refine Finset.sum_congr rfl fun A _ ↦
            integral_finsetSum (I A) fun e _ ↦ (hX_int e).indicator (hcell_meas A)
    _ = ∑ A ∈ S.powerset, ∑ e ∈ I A,
          (∫ ω, Set.indicator {ω' | (τ e).accepts (X e ω')} (X e) ω ∂μ) *
            bernoulliSubsetWeight (fun j ↦ μ.real {ω | (τ j).accepts (X j ω)})
              (S.erase e) (A.erase e) := by
          refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun e heI ↦ ?_
          have hAS : A ⊆ S := Finset.mem_powerset.mp hA
          have heA : e ∈ A := mem_of_mem_greedyThresholdSelect_indicator M heI
          have heS : e ∈ S := hAS heA
          let E₁ : Set Ω := {ω | (τ e).accepts (X e ω)}
          let T : Finset E := S.erase e
          let B : Finset E := A.erase e
          let E₂ : Set Ω :=
            ⋂ j ∈ T, if j ∈ B then {ω | (τ j).accepts (X j ω)} else {ω | ¬ (τ j).accepts (X j ω)}
          have hE₁_meas : MeasurableSet E₁ := (τ e).measurableSet_preimage (hX_meas e)
          have hE₂_meas : MeasurableSet E₂ :=
            MeasurableSet.biInter T.countable_toSet fun j _ ↦ by
              split_ifs
              · exact (τ j).measurableSet_preimage (hX_meas j)
              · exact ((τ j).measurableSet_preimage (hX_meas j)).compl
          have hcell_eq : cell A = E₁ ∩ E₂ := by
            ext ω
            simp only [cell, E₁, E₂, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
            constructor
            · intro h
              refine ⟨?_, fun j hjT ↦ ?_⟩
              · have := h e heS
                simpa [heA] using this
              · have hje : j ≠ e := (Finset.mem_erase.mp hjT).1
                have hjS : j ∈ S := (Finset.mem_erase.mp hjT).2
                have := h j hjS
                by_cases hjA : j ∈ A
                · have hjB : j ∈ B := Finset.mem_erase.mpr ⟨hje, hjA⟩
                  simpa [hjA, hjB] using this
                · have hjB : j ∉ B := fun hb ↦ hjA (Finset.mem_erase.mp hb).2
                  simpa [hjA, hjB] using this
            · rintro ⟨h1, h2⟩ j hjS
              by_cases hje : j = e
              · subst hje
                simpa [heA] using h1
              · have hjT : j ∈ T := Finset.mem_erase.mpr ⟨hje, hjS⟩
                have := h2 j hjT
                by_cases hjA : j ∈ A
                · have hjB : j ∈ B := Finset.mem_erase.mpr ⟨hje, hjA⟩
                  simpa [hjA, hjB] using this
                · have hjB : j ∉ B := fun hb ↦ hjA (Finset.mem_erase.mp hb).2
                  simpa [hjA, hjB] using this
          -- Factor `∫ (cell A).indicator (X e)` via independence of `X e` and `(X j)_{j ∈ T}`.
          have hind_fun : IndepFun (fun ω ↦ E₁.indicator (X e) ω)
              (fun ω ↦ E₂.indicator (1 : Ω → ℝ) ω) μ := by
            have hdisj : Disjoint ({e} : Finset E) T := by
              simp [T]
            have hind_base : IndepFun (fun ω (j : ({e} : Finset E)) ↦ X j.1 ω)
                (fun ω (j : T) ↦ X j.1 ω) μ :=
              hX_indep.indepFun_finset ({e} : Finset E) T hdisj hX_meas
            let e₀ : ({e} : Finset E) := ⟨e, Finset.mem_singleton_self e⟩
            let f₁ : (({e} : Finset E) → ℝ) → ℝ :=
              fun v ↦ Set.indicator {x : ℝ | (τ e).accepts x} id (v e₀)
            let f₂ : (T → ℝ) → ℝ :=
              fun v ↦ Set.indicator
                (⋂ j : T, if j.1 ∈ B then {w : T → ℝ | (τ j.1).accepts (w j)}
                  else {w : T → ℝ | ¬ (τ j.1).accepts (w j)}) (fun _ ↦ (1 : ℝ)) v
            have hf₁_meas : Measurable f₁ :=
              (measurable_pi_apply e₀).indicator
                ((τ e).measurableSet_accepts.preimage (measurable_pi_apply e₀))
            have hf₂_meas : Measurable f₂ := by
              refine measurable_const.indicator ?_
              refine MeasurableSet.iInter fun j ↦ ?_
              split_ifs
              · exact (τ j.1).measurableSet_accepts.preimage (measurable_pi_apply j)
              · exact ((τ j.1).measurableSet_accepts.preimage (measurable_pi_apply j)).compl
            have hcomp := hind_base.comp hf₁_meas hf₂_meas
            have h1eq : (f₁ ∘ fun ω (j : ({e} : Finset E)) ↦ X j.1 ω) =
                fun ω ↦ E₁.indicator (X e) ω := by
              funext ω
              by_cases h : (τ e).accepts (X e ω) <;> simp [f₁, e₀, E₁, Set.indicator, h]
            have h2eq : (f₂ ∘ fun ω (j : T) ↦ X j.1 ω) =
                fun ω ↦ E₂.indicator (1 : Ω → ℝ) ω := by
              funext ω
              have hiff : (fun j : T ↦ X j.1 ω) ∈
                  (⋂ j : T, if j.1 ∈ B then {w : T → ℝ | (τ j.1).accepts (w j)}
                    else {w : T → ℝ | ¬ (τ j.1).accepts (w j)}) ↔ ω ∈ E₂ := by
                simp only [E₂, Set.mem_iInter, Subtype.forall]
                refine forall₂_congr fun j _ ↦ ?_
                split_ifs <;> rfl
              by_cases h : ω ∈ E₂
              · simp only [Function.comp_apply, f₂, Set.indicator_of_mem (hiff.mpr h),
                  Set.indicator_of_mem h, Pi.one_apply]
              · simp only [Function.comp_apply, f₂, Set.indicator_of_notMem (mt hiff.mp h),
                  Set.indicator_of_notMem h]
            rwa [h1eq, h2eq] at hcomp
          have hmul_eq : (fun ω ↦ (cell A).indicator (X e) ω) =
              fun ω ↦ E₁.indicator (X e) ω * E₂.indicator (1 : Ω → ℝ) ω := by
            funext ω
            rw [hcell_eq]
            by_cases h1 : ω ∈ E₁ <;> by_cases h2 : ω ∈ E₂ <;> simp [Set.indicator, h1, h2]
          have hE₂_prob : μ.real E₂ =
              bernoulliSubsetWeight (fun j ↦ μ.real {ω | (τ j).accepts (X j ω)}) T B := by
            have hBT : B ⊆ T := Finset.erase_subset_erase e hAS
            have hmeas_comap : ∀ j ∈ T,
                MeasurableSet[MeasurableSpace.comap (X j) inferInstance]
                  (if j ∈ B then {ω | (τ j).accepts (X j ω)}
                    else {ω | ¬ (τ j).accepts (X j ω)}) := by
              intro j _
              split_ifs
              · exact ⟨{x : ℝ | (τ j).accepts x}, (τ j).measurableSet_accepts, rfl⟩
              · exact ⟨{x : ℝ | (τ j).accepts x}ᶜ, (τ j).measurableSet_accepts.compl, rfl⟩
            have hprod := hX_indep.meas_biInter (S := T) hmeas_comap
            have hreal : μ.real E₂ = ∏ j ∈ T,
                (if j ∈ B then μ.real {ω | (τ j).accepts (X j ω)}
                  else 1 - μ.real {ω | (τ j).accepts (X j ω)}) := by
              rw [Measure.real, hprod, ENNReal.toReal_prod]
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              split_ifs
              · rfl
              · rw [← Measure.real,
                  show {ω | ¬ (τ j).accepts (X j ω)} = {ω | (τ j).accepts (X j ω)}ᶜ from rfl,
                  probReal_compl_eq_one_sub ((τ j).measurableSet_preimage (hX_meas j))]
            rw [hreal]
            have hsplit : T = B ∪ (T \ B) := (Finset.union_sdiff_of_subset hBT).symm
            conv_lhs => rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
            rw [bernoulliSubsetWeight_eq_prod]
            congr 1
            · refine Finset.prod_congr rfl fun j hj ↦ by simp [hj]
            · refine Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
          have hfact := hind_fun.integral_fun_mul_eq_mul_integral
            ((hX_meas e).indicator hE₁_meas).aestronglyMeasurable
            (measurable_const.indicator hE₂_meas).aestronglyMeasurable
          rw [hmul_eq, hfact, integral_indicator_one hE₂_meas, hE₂_prob]

/-- Exact averaging formula for the randomized quantile-threshold algorithm: averaging
`alg M μ X (realizedRule qt S C) order` over independent quantile tie-breaking choices `C ⊆ S`
decouples into the expected accepted value `(qt e).expectedVal μ (X e)` times the Bernoulli
active-subset weight on `S \ {e}`. -/
theorem avg_alg_realizedRule_eq [Finite E] [DecidableEq E] (M : Matroid E)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_int : ∀ e, Integrable (X e) μ)
    (hX_indep : iIndepFun X μ) (qt : E → QuantileThreshold) (S : Finset E) (order : List E) :
    ∑ C ∈ S.powerset,
        bernoulliSubsetWeight (fun j ↦ (qt j).prob) S C *
          alg M μ X (realizedRule qt S C) order =
      ∑ A ∈ S.powerset,
        ∑ e ∈ greedyThresholdSelect M (fun j ↦ if j ∈ A then .ge 0 else .never)
            order (fun _ ↦ 0),
          (qt e).expectedVal μ (X e) *
            bernoulliSubsetWeight (fun j ↦ (qt j).acceptProb μ (X j))
              (S.erase e) (A.erase e) := by
  classical
  let γ : E → ℝ := fun j ↦ (qt j).prob
  let rPos : E → ℝ := fun j ↦ μ.real {ω | (qt j).upper.accepts (X j ω)}
  let rNeg : E → ℝ := fun j ↦ μ.real {ω | (qt j).lower.accepts (X j ω)}
  let vPos : E → ℝ := fun j ↦ ∫ ω, Set.indicator {ω' | (qt j).upper.accepts (X j ω')} (X j) ω ∂μ
  let vNeg : E → ℝ := fun j ↦ ∫ ω, Set.indicator {ω' | (qt j).lower.accepts (X j ω')} (X j) ω ∂μ
  let I : Finset E → Finset E := fun A ↦
    greedyThresholdSelect M (fun j ↦ if j ∈ A then .ge 0 else .never) order (fun _ ↦ 0)
  have hexp : ∀ C ∈ S.powerset,
      alg M μ X (realizedRule qt S C) order =
        ∑ A ∈ S.powerset, ∑ e ∈ I A,
          (∫ ω, Set.indicator {ω' | (realizedRule qt S C e).accepts (X e ω')} (X e) ω ∂μ) *
            bernoulliSubsetWeight
              (fun j ↦ μ.real {ω | (realizedRule qt S C j).accepts (X j ω)})
              (S.erase e) (A.erase e) := fun C _ ↦
    alg_eq_sum_powerset_bernoulli M hX_meas hX_int hX_indep (realizedRule qt S C)
      (fun e heS ↦ realizedRule_of_notMem qt heS) order
  rw [Finset.sum_congr rfl fun C hC ↦ by rw [hexp C hC, Finset.mul_sum]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAS : A ⊆ S := Finset.mem_powerset.mp hA
  rw [Finset.sum_congr rfl fun C _ ↦ Finset.mul_sum .., Finset.sum_comm]
  refine Finset.sum_congr rfl fun e heI ↦ ?_
  have heA : e ∈ A := mem_of_mem_greedyThresholdSelect_indicator M heI
  have heS : e ∈ S := hAS heA
  let T : Finset E := S.erase e
  let B : Finset E := A.erase e
  have hBT : B ⊆ T := Finset.erase_subset_erase e hAS
  -- Split `C ∈ S.powerset` into `e ∈ C` and `e ∉ C`.
  have hpart : ∑ C ∈ S.powerset,
        bernoulliSubsetWeight γ S C *
          ((∫ ω, Set.indicator {ω' | (realizedRule qt S C e).accepts (X e ω')} (X e) ω ∂μ) *
            bernoulliSubsetWeight
              (fun j ↦ μ.real {ω | (realizedRule qt S C j).accepts (X j ω)}) T B) =
      (∑ D ∈ T.powerset,
        bernoulliSubsetWeight γ S (insert e D) *
          (vPos e * bernoulliSubsetWeight (fun j ↦ if j ∈ D then rPos j else rNeg j) T B)) +
      (∑ D ∈ T.powerset,
        bernoulliSubsetWeight γ S D *
          (vNeg e * bernoulliSubsetWeight (fun j ↦ if j ∈ D then rPos j else rNeg j) T B)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun C ↦ e ∈ C)]
    congr 1
    · refine Finset.sum_bij (fun C _ ↦ C.erase e) ?_ ?_ ?_ ?_
      · intro C hC
        exact Finset.mem_powerset.mpr
          (Finset.erase_subset_erase e (Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1))
      · intro C₁ hC₁ C₂ hC₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hC₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hC₂).2, heq]
      · intro D hD
        have hDT : D ⊆ T := Finset.mem_powerset.mp hD
        have heD : e ∉ D := fun h ↦ (Finset.mem_erase.mp (hDT h)).1 rfl
        refine ⟨insert e D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset heS (hDT.trans (Finset.erase_subset e S))),
          Finset.mem_insert_self e D⟩, Finset.erase_insert heD⟩
      · intro C hC
        have heC : e ∈ C := (Finset.mem_filter.mp hC).2
        rw [Finset.insert_erase heC]
        congr 1
        have hrule_e : realizedRule qt S C e = (qt e).upper := realizedRule_of_mem_mem qt heS heC
        have hw_eq : bernoulliSubsetWeight
            (fun j ↦ μ.real {ω | (realizedRule qt S C j).accepts (X j ω)}) T B =
          bernoulliSubsetWeight (fun j ↦ if j ∈ C.erase e then rPos j else rNeg j) T B := by
          rw [bernoulliSubsetWeight_eq_prod, bernoulliSubsetWeight_eq_prod]
          have hpt : ∀ j ∈ T, μ.real {ω | (realizedRule qt S C j).accepts (X j ω)} =
              if j ∈ C.erase e then rPos j else rNeg j := by
            intro j hjT
            have hjne : j ≠ e := (Finset.mem_erase.mp hjT).1
            have hjS : j ∈ S := (Finset.mem_erase.mp hjT).2
            by_cases hjC : j ∈ C
            · have hjCe : j ∈ C.erase e := Finset.mem_erase.mpr ⟨hjne, hjC⟩
              rw [realizedRule_of_mem_mem qt hjS hjC]
              simp [hjCe, rPos]
            · have hjCe : j ∉ C.erase e := fun h ↦ hjC (Finset.mem_erase.mp h).2
              rw [realizedRule_of_mem_notMem qt hjS hjC]
              simp [hjCe, rNeg]
          congr 1
          · exact Finset.prod_congr rfl fun j hj ↦ hpt j (hBT hj)
          · exact Finset.prod_congr rfl fun j hj ↦ by rw [hpt j (Finset.mem_sdiff.mp hj).1]
        rw [hrule_e, hw_eq]
    · refine Finset.sum_bij (fun C _ ↦ C) ?_ ?_ ?_ ?_
      · intro C hC
        have hCS : C ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
        have heC : e ∉ C := (Finset.mem_filter.mp hC).2
        exact Finset.mem_powerset.mpr fun j hjC ↦
          Finset.mem_erase.mpr ⟨fun hje ↦ heC (hje ▸ hjC), hCS hjC⟩
      · intro _ _ _ _ heq; exact heq
      · intro D hD
        have hDT : D ⊆ T := Finset.mem_powerset.mp hD
        have heD : e ∉ D := fun h ↦ (Finset.mem_erase.mp (hDT h)).1 rfl
        exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (hDT.trans (Finset.erase_subset e S)), heD⟩, rfl⟩
      · intro C hC
        have heC : e ∉ C := (Finset.mem_filter.mp hC).2
        congr 1
        have hrule_e : realizedRule qt S C e = (qt e).lower :=
          realizedRule_of_mem_notMem qt heS heC
        have hw_eq : bernoulliSubsetWeight
            (fun j ↦ μ.real {ω | (realizedRule qt S C j).accepts (X j ω)}) T B =
          bernoulliSubsetWeight (fun j ↦ if j ∈ C then rPos j else rNeg j) T B := by
          rw [bernoulliSubsetWeight_eq_prod, bernoulliSubsetWeight_eq_prod]
          have hpt : ∀ j ∈ T, μ.real {ω | (realizedRule qt S C j).accepts (X j ω)} =
              if j ∈ C then rPos j else rNeg j := by
            intro j hjT
            have hjS : j ∈ S := (Finset.mem_erase.mp hjT).2
            by_cases hjC : j ∈ C
            · rw [realizedRule_of_mem_mem qt hjS hjC]; simp [hjC, rPos]
            · rw [realizedRule_of_mem_notMem qt hjS hjC]; simp [hjC, rNeg]
          congr 1
          · exact Finset.prod_congr rfl fun j hj ↦ hpt j (hBT hj)
          · exact Finset.prod_congr rfl fun j hj ↦ by rw [hpt j (Finset.mem_sdiff.mp hj).1]
        rw [hrule_e, hw_eq]
  rw [hpart]
  have hw_ins : ∀ D ∈ T.powerset,
      bernoulliSubsetWeight γ S (insert e D) = γ e * bernoulliSubsetWeight γ T D := by
    intro D hD
    have hDT : D ⊆ T := Finset.mem_powerset.mp hD
    have heD : e ∉ D := fun h ↦ (Finset.mem_erase.mp (hDT h)).1 rfl
    have hsdiff : S \ insert e D = T \ D := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, T, Finset.mem_erase]
      tauto
    rw [bernoulliSubsetWeight_eq_prod, bernoulliSubsetWeight_eq_prod, Finset.prod_insert heD,
      hsdiff]
    ring
  have hw_not : ∀ D ∈ T.powerset,
      bernoulliSubsetWeight γ S D = (1 - γ e) * bernoulliSubsetWeight γ T D := by
    intro D hD
    have hDT : D ⊆ T := Finset.mem_powerset.mp hD
    have heD : e ∉ D := fun h ↦ (Finset.mem_erase.mp (hDT h)).1 rfl
    have hsdiff : S \ D = insert e (T \ D) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, T, Finset.mem_erase]
      constructor
      · intro ⟨hxS, hxD⟩
        by_cases hxe : x = e
        · exact Or.inl hxe
        · exact Or.inr ⟨⟨hxe, hxS⟩, hxD⟩
      · rintro (rfl | ⟨⟨_, hxS⟩, hxD⟩)
        · exact ⟨heS, heD⟩
        · exact ⟨hxS, hxD⟩
    have he_not_sdiff : e ∉ T \ D := fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    rw [bernoulliSubsetWeight_eq_prod, bernoulliSubsetWeight_eq_prod]
    have hprod_eq : ∏ j ∈ S \ D, (1 - γ j) = (1 - γ e) * ∏ j ∈ T \ D, (1 - γ j) := by
      rw [Finset.prod_congr hsdiff (fun _ _ ↦ rfl), Finset.prod_insert he_not_sdiff]
    rw [hprod_eq]
    ring
  have hsum_ins : ∑ D ∈ T.powerset,
        bernoulliSubsetWeight γ S (insert e D) *
          (vPos e * bernoulliSubsetWeight (fun j ↦ if j ∈ D then rPos j else rNeg j) T B) =
      (γ e * vPos e) *
        ∑ D ∈ T.powerset, bernoulliSubsetWeight γ T D *
          bernoulliSubsetWeight (fun j ↦ if j ∈ D then rPos j else rNeg j) T B := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD ↦ by rw [hw_ins D hD]; ring
  have hsum_not : ∑ D ∈ T.powerset,
        bernoulliSubsetWeight γ S D *
          (vNeg e * bernoulliSubsetWeight (fun j ↦ if j ∈ D then rPos j else rNeg j) T B) =
      ((1 - γ e) * vNeg e) *
        ∑ D ∈ T.powerset, bernoulliSubsetWeight γ T D *
          bernoulliSubsetWeight (fun j ↦ if j ∈ D then rPos j else rNeg j) T B := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD ↦ by rw [hw_not D hD]; ring
  rw [hsum_ins, hsum_not, ← add_mul,
    sum_bernoulliSubsetWeight_mul_bernoulliSubsetWeight γ rPos rNeg T B hBT]
  have hv_eq : γ e * vPos e + (1 - γ e) * vNeg e = (qt e).expectedVal μ (X e) :=
    ((qt e).expectedVal_eq μ (X e)).symm
  have hp_eq : (fun j ↦ γ j * rPos j + (1 - γ j) * rNeg j) =
      fun j ↦ (qt j).acceptProb μ (X j) := by
    funext j
    exact ((qt j).acceptProb_eq μ (X j)).symm
  rw [hv_eq, hp_eq]

/-- Exact Bernoulli coupling inequality for Lemma 1 (`main.tex:626-629`): for any matroid `M`,
independent nonnegative integrable weights `X`, quantile thresholds `qt` with active probabilities
`p` and expected accepted values `≥ p e * t e` (`t ≥ 0`), any subset `S`, and ANY arrival order
`order`, the coupled randomized quantile-threshold algorithm achieves expected value at least
`bernoulliAlgExpectedVal M p t S order`. -/
theorem bernoulli_exact_coupling_ge [Finite E] [DecidableEq E] (M : Matroid E)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_int : ∀ e, Integrable (X e) μ)
    (hX_indep : iIndepFun X μ) (qt : E → QuantileThreshold) {p t : E → ℝ} (S : Finset E)
    (ht0 : ∀ e, 0 ≤ t e) (hp_acc : ∀ e, (qt e).acceptProb μ (X e) = p e)
    (ht_le : ∀ e ∈ S, p e * t e ≤ (qt e).expectedVal μ (X e)) (order : List E) :
    bernoulliAlgExpectedVal M p t S order ≤
      ∑ C ∈ S.powerset,
        bernoulliSubsetWeight (fun j ↦ (qt j).prob) S C *
          alg M μ X (realizedRule qt S C) order := by
  rw [avg_alg_realizedRule_eq M hX_meas hX_int hX_indep qt S order,
    bernoulliAlgExpectedVal_eq_sum]
  have hacc_eq : (fun j ↦ (qt j).acceptProb μ (X j)) = p := funext hp_acc
  rw [hacc_eq]
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ by
    rw [← hp_acc j]
    exact (qt j).acceptProb_nonneg μ (X j)
  have hp1 : ∀ j, p j ≤ 1 := fun j ↦ by
    rw [← hp_acc j]
    exact (qt j).acceptProb_le_one μ (X j)
  refine Finset.sum_le_sum fun A hA ↦ ?_
  have hAS : A ⊆ S := Finset.mem_powerset.mp hA
  rw [algVal_eq_sum, greedyThresholdSelect_indicator_eq_zero M ht0 order, Finset.mul_sum]
  refine Finset.sum_le_sum fun e heI ↦ ?_
  have heA : e ∈ A := mem_of_mem_greedyThresholdSelect_indicator M heI
  have heS : e ∈ S := hAS heA
  simp only [heA, ↓reduceIte]
  rw [bernoulliSubsetWeight_eq_mul_erase p heA]
  have hw0 : 0 ≤ bernoulliSubsetWeight p (S.erase e) (A.erase e) :=
    bernoulliSubsetWeight_nonneg (Finset.erase_subset_erase e hAS) (fun j _ ↦ hp0 j)
      (fun j _ ↦ hp1 j)
  have hmul := mul_le_mul_of_nonneg_right (ht_le e heS) hw0
  linarith

/-- Exact Bernoulli coupling equality when `∀ e ∈ S, (qt e).expectedVal μ (X e) = p e * t e`. -/
theorem bernoulli_exact_coupling_eq [Finite E] [DecidableEq E] (M : Matroid E)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_int : ∀ e, Integrable (X e) μ)
    (hX_indep : iIndepFun X μ) (qt : E → QuantileThreshold) {p t : E → ℝ} (S : Finset E)
    (ht0 : ∀ e, 0 ≤ t e) (hp_acc : ∀ e, (qt e).acceptProb μ (X e) = p e)
    (ht_eq : ∀ e ∈ S, (qt e).expectedVal μ (X e) = p e * t e) (order : List E) :
    ∑ C ∈ S.powerset,
        bernoulliSubsetWeight (fun j ↦ (qt j).prob) S C *
          alg M μ X (realizedRule qt S C) order =
      bernoulliAlgExpectedVal M p t S order := by
  rw [avg_alg_realizedRule_eq M hX_meas hX_int hX_indep qt S order,
    bernoulliAlgExpectedVal_eq_sum]
  have hacc_eq : (fun j ↦ (qt j).acceptProb μ (X j)) = p := funext hp_acc
  rw [hacc_eq]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAS : A ⊆ S := Finset.mem_powerset.mp hA
  rw [algVal_eq_sum, greedyThresholdSelect_indicator_eq_zero M ht0 order, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e heI ↦ ?_
  have heA : e ∈ A := mem_of_mem_greedyThresholdSelect_indicator M heI
  have heS : e ∈ S := hAS heA
  simp only [heA, ↓reduceIte]
  rw [ht_eq e heS, bernoulliSubsetWeight_eq_mul_erase p heA]
  ring

/-- Deterministic Bernoulli coupling for atomless distributions: when every `X e` has no point
masses, pure `WithTop ℝ` quantile thresholds `T_S` (equal to `⊤` outside `S`) achieve
`bernoulliAlgExpectedVal M p t S order ≤ alg M μ X (fun e ↦ ThresholdRule.ofWithTop (T_S e)) order`
for every arrival order without any tie-breaking randomization. -/
theorem bernoulli_exact_coupling_continuous [Finite E] (M : Matroid E)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_int : ∀ e, Integrable (X e) μ)
    (hX_indep : iIndepFun X μ) {T_S : E → WithTop ℝ} {p t : E → ℝ} {S : Finset E}
    (ht0 : ∀ e, 0 ≤ t e) (hT_out : ∀ e ∉ S, T_S e = ⊤)
    (hp_acc : ∀ e ∈ S, μ.real {ω | (ThresholdRule.ofWithTop (T_S e)).accepts (X e ω)} = p e)
    (ht_le : ∀ e ∈ S,
      p e * t e ≤ ∫ ω, Set.indicator {ω' | (ThresholdRule.ofWithTop (T_S e)).accepts (X e ω')}
        (X e) ω ∂μ)
    (order : List E) :
    bernoulliAlgExpectedVal M p t S order ≤
      alg M μ X (fun e ↦ ThresholdRule.ofWithTop (T_S e)) order := by
  classical
  let τ : E → ThresholdRule := fun e ↦ ThresholdRule.ofWithTop (T_S e)
  have hτ_supp : ∀ e ∉ S, τ e = .never := fun e heS ↦ by
    simp [τ, hT_out e heS]
  rw [alg_eq_sum_powerset_bernoulli M hX_meas hX_int hX_indep τ hτ_supp order,
    bernoulliAlgExpectedVal_eq_sum]
  refine Finset.sum_le_sum fun A hA ↦ ?_
  have hAS : A ⊆ S := Finset.mem_powerset.mp hA
  rw [algVal_eq_sum, greedyThresholdSelect_indicator_eq_zero M ht0 order, Finset.mul_sum]
  refine Finset.sum_le_sum fun e heI ↦ ?_
  have heA : e ∈ A := mem_of_mem_greedyThresholdSelect_indicator M heI
  have heS : e ∈ S := hAS heA
  simp only [heA, ↓reduceIte]
  have hw_eq : bernoulliSubsetWeight (fun j ↦ μ.real {ω | (τ j).accepts (X j ω)})
      (S.erase e) (A.erase e) = bernoulliSubsetWeight p (S.erase e) (A.erase e) := by
    rw [bernoulliSubsetWeight_eq_prod, bernoulliSubsetWeight_eq_prod]
    congr 1
    · exact Finset.prod_congr rfl fun j hj ↦ hp_acc j (hAS (Finset.mem_erase.mp hj).2)
    · exact Finset.prod_congr rfl fun j hj ↦ by
        rw [hp_acc j (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).2]
  rw [hw_eq, bernoulliSubsetWeight_eq_mul_erase p heA]
  have hw0 : 0 ≤ bernoulliSubsetWeight p (S.erase e) (A.erase e) :=
    bernoulliSubsetWeight_nonneg (Finset.erase_subset_erase e hAS)
      (fun j hj ↦ by
        rw [← hp_acc j (Finset.mem_erase.mp hj).2]; exact measureReal_nonneg)
      (fun j hj ↦ by
        rw [← hp_acc j (Finset.mem_erase.mp hj).2]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hmul := mul_le_mul_of_nonneg_right (ht_le e heS) hw0
  linarith

end BernoulliCoupling

end Papers.arxiv_2011_09406
