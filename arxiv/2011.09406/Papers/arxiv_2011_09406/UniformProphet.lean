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

public import Papers.arxiv_2011_09406.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Adaptive Prophet Inequalities for `k`-Uniform Matroids (Section 3)

This module formalizes the two non-adaptive `1/2`-approximation prophet inequalities for
`k`-uniform matroids (`Matroid.unifOn Set.univ k`) presented in Section 3 (`sec:motiv`,
`main.tex:519-562`) of Chawla–Goldner–Karlin–Miller (`arXiv:2011.09406`):

## Main definitions

* `activeCount`: number of items passing a uniform threshold rule `r` on a realization `x`.

## Main results

* `kUniform_alg_ge_surplus_add_threshold`: the unified surplus-plus-threshold lower bound
  `ALG ≥ p · (OPT - kT) + (1 - p) · kT`, where `p = Pr[activeCount r X < k]`.
* `kUniform_probabilistic_prophet_inequality` (`main.tex:521-530`): Samuel-Cahn-style
  probabilistic threshold (`p = 1/2`) gives `2 · ALG ≥ OPT`.
* `kUniform_half_opt_prophet_inequality` (`main.tex:553-562`): Kleinberg–Weinberg-style
  constant-fraction threshold `T = OPT / (2k)` (`k ≥ 1`) gives `2 · ALG ≥ OPT` for every
  distribution and every arrival order.
-/

public section

namespace Papers.arxiv_2011_09406

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

section UniformProphet

variable {E : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- Number of items in `E` passing the uniform threshold rule `r` on weight vector `x`. -/
noncomputable def activeCount [Fintype E] (r : ThresholdRule) (x : E → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : E ↦ r.accepts (x j))).card

/-- In `Matroid.unifOn Set.univ k`, a finset `I` is independent iff `I.card ≤ k`. -/
private lemma unifOn_univ_indep_finset_iff (k : ℕ) (I : Finset E) :
    (Matroid.unifOn (Set.univ : Set E) k).Indep (I : Set E) ↔ I.card ≤ k := by
  rw [Matroid.unifOn_indep_iff]
  simp [Set.encard_coe_eq_coe_finsetCard]

/-- On `Matroid.unifOn Set.univ k`, if `e ∈ order` is active and strictly fewer than `k` other
elements are active, then `e` is selected by `greedyThresholdSelect`. -/
private lemma mem_greedyThresholdSelect_unifOn_of_card_lt [Finite E] (k : ℕ)
    (τ : E → ThresholdRule) {order : List E} (hnodup : order.Nodup) {x : E → ℝ} {e : E}
    (he_ord : e ∈ order) (he_acc : (τ e).accepts (x e))
    (hlt : {j : E | j ≠ e ∧ (τ j).accepts (x j)}.ncard < k) :
    e ∈ greedyThresholdSelect (Matroid.unifOn (Set.univ : Set E) k) τ order x := by
  classical
  have := Fintype.ofFinite E
  refine mem_greedyThresholdSelect_of_notMem_closure (Matroid.unifOn (Set.univ : Set E) k) τ
    hnodup he_ord (by simp [Matroid.unifOn_ground]) he_acc ?_
  intro hcl
  set A : Finset E := Finset.univ.filter (fun j : E ↦ j ≠ e ∧ (τ j).accepts (x j))
  have hAeq : (A : Set E) = {j : E | j ≠ e ∧ (τ j).accepts (x j)} := by
    ext j
    simp [A]
  have hAcard : A.card < k := by
    rwa [← Set.ncard_coe_finset, hAeq]
  rw [← hAeq] at hcl
  have hA_indep : (Matroid.unifOn (Set.univ : Set E) k).Indep (A : Set E) :=
    (unifOn_univ_indep_finset_iff k A).mpr (Nat.le_of_lt hAcard)
  have heA : e ∉ (A : Set E) := by simp [A]
  have hins_indep : (Matroid.unifOn (Set.univ : Set E) k).Indep (insert e (A : Set E)) := by
    have : insert e (A : Set E) = ((insert e A : Finset E) : Set E) := by simp
    rw [this, unifOn_univ_indep_finset_iff, Finset.card_insert_of_notMem (by simpa using heA)]
    exact Nat.succ_le_of_lt hAcard
  exact ((hA_indep.insert_indep_iff_of_notMem heA).mp hins_indep).2 hcl

/-- On `Matroid.unifOn Set.univ k`, if at least `k` elements pass `r`, then
`greedyThresholdSelect` selects exactly `k` elements. -/
private lemma card_greedyThresholdSelect_unifOn_eq_of_ge [Fintype E] (k : ℕ)
    (r : ThresholdRule) {order : List E} (hmem : ∀ e : E, e ∈ order) {x : E → ℝ}
    (hge : k ≤ activeCount r x) :
    (greedyThresholdSelect (Matroid.unifOn (Set.univ : Set E) k) (fun _ ↦ r) order x).card = k := by
  classical
  set I := greedyThresholdSelect (Matroid.unifOn (Set.univ : Set E) k) (fun _ ↦ r) order x
  have hle : I.card ≤ k :=
    (unifOn_univ_indep_finset_iff k I).mp (greedyThresholdSelect_indep _ _ order x)
  by_contra hne
  have hlt : I.card < k := lt_of_le_of_ne hle hne
  set S := Finset.univ.filter (fun j : E ↦ r.accepts (x j))
  have hcard_lt : I.card < S.card := lt_of_lt_of_le hlt (by simpa [activeCount, S] using hge)
  obtain ⟨e, heS, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have he_acc : r.accepts (x e) := (Finset.mem_filter.mp heS).2
  have hins_indep : (Matroid.unifOn (Set.univ : Set E) k).Indep (insert e (I : Set E)) := by
    have : insert e (I : Set E) = ((insert e I : Finset E) : Set E) := by simp
    rw [this, unifOn_univ_indep_finset_iff]
    exact (Finset.card_insert_le e I).trans (Nat.succ_le_of_lt hlt)
  exact heI (mem_greedyThresholdSelect_of_indep_insert _ (fun _ ↦ r) (hmem e) he_acc hins_indep)

/-- Measurability of the cardinality-threshold event `{ω | #{j ∈ T | r.accepts (X j ω)} < k}`. -/
private lemma measurableSet_card_active_lt (r : ThresholdRule) {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (T : Finset E) (k : ℕ) :
    MeasurableSet {ω | ({j ∈ (T : Set E) | r.accepts (X j ω)}).ncard < k} := by
  classical
  have heq : {ω | ({j ∈ (T : Set E) | r.accepts (X j ω)}).ncard < k} =
      ⋃ A ∈ T.powerset.filter (fun A : Finset E ↦ A.card < k),
        ⋂ j ∈ T, if j ∈ A then {ω | r.accepts (X j ω)} else {ω | ¬ r.accepts (X j ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      exists_prop]
    let B : Finset E := T.filter (fun j ↦ r.accepts (X j ω))
    have hBeq : (B : Set E) = {j ∈ (T : Set E) | r.accepts (X j ω)} := by
      ext j
      simp [B]
    have hBcard : ({j ∈ (T : Set E) | r.accepts (X j ω)}).ncard = B.card := by
      rw [← hBeq, Set.ncard_coe_finset]
    rw [hBcard]
    constructor
    · intro hcard
      refine ⟨B, ⟨Finset.filter_subset _ T, hcard⟩, ?_⟩
      refine Set.mem_iInter₂.mpr fun j hjT ↦ ?_
      by_cases hacc : r.accepts (X j ω)
      · have hjB : j ∈ B := Finset.mem_filter.mpr ⟨hjT, hacc⟩
        simp only [hjB, ↓reduceIte, Set.mem_ofPred_eq]
        exact hacc
      · have hjB : j ∉ B := fun h ↦ hacc (Finset.mem_filter.mp h).2
        simp only [hjB, ↓reduceIte, Set.mem_ofPred_eq]
        exact hacc
    · rintro ⟨A, ⟨hAT, hcard⟩, hω⟩
      have hAeq : B = A := by
        ext j
        simp only [B, Finset.mem_filter]
        constructor
        · rintro ⟨hjT, hacc⟩
          by_contra hjA
          have h := Set.mem_iInter₂.mp hω j hjT
          simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq] at h
          exact h hacc
        · intro hjA
          have hjT : j ∈ T := hAT hjA
          have h := Set.mem_iInter₂.mp hω j hjT
          simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq] at h
          exact ⟨hjT, h⟩
      rwa [hAeq]
  rw [heq]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun A _ ↦
    MeasurableSet.biInter T.countable_toSet fun j _ ↦ ?_
  split_ifs
  · exact r.measurableSet_preimage (hX_meas j)
  · exact (r.measurableSet_preimage (hX_meas j)).compl

/-- Unified surplus-plus-threshold lower bound for `k`-uniform matroids (`main.tex:524-527`,
`main.tex:556-559`): for any threshold `T ≥ 0` and uniform rule `r` accepting `(T, ∞)` and
contained in `[T, ∞)`, letting `p = Pr[activeCount r X < k]`,
`ALG ≥ p · (OPT - kT) + (1 - p) · kT`. -/
theorem kUniform_alg_ge_surplus_add_threshold [Fintype E] (k : ℕ) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_nonneg : ∀ e ω, 0 ≤ X e ω)
    (hX_int : ∀ e, Integrable (X e) μ) (hX_indep : iIndepFun X μ)
    {T : ℝ} (hT : 0 ≤ T) {r : ThresholdRule}
    (hr_le : ∀ x, r.accepts x → T ≤ x) (hr_gt : ∀ x, T < x → r.accepts x)
    {order : List E} (hnodup : order.Nodup) (hmem : ∀ e : E, e ∈ order) :
    let p := μ.real {ω | activeCount r (fun e ↦ X e ω) < k}
    p * (opt (Matroid.unifOn (Set.univ : Set E) k) μ X - (k : ℝ) * T) +
        (1 - p) * ((k : ℝ) * T) ≤
      alg (Matroid.unifOn (Set.univ : Set E) k) μ X (fun _ ↦ r) order := by
  classical
  intro p
  set M := Matroid.unifOn (Set.univ : Set E) k
  set τ : E → ThresholdRule := fun _ ↦ r
  let E_all : Set Ω := {ω | activeCount r (fun e ↦ X e ω) < k}
  let E_lt : E → Set Ω := fun e ↦
    {ω | ({j ∈ ((Finset.univ.erase e : Finset E) : Set E) | r.accepts (X j ω)}).ncard < k}
  let surplus : E → Ω → ℝ := fun e ω ↦ max (X e ω - T) 0
  let ind_lt : E → Ω → ℝ := fun e ω ↦ Set.indicator (E_lt e) (1 : Ω → ℝ) ω
  let fullTerm : Ω → ℝ := Set.indicator E_allᶜ (fun _ ↦ (k : ℝ) * T)
  have hE_all_eq : E_all =
      {ω | ({j ∈ ((Finset.univ : Finset E) : Set E) | r.accepts (X j ω)}).ncard < k} := by
    ext ω
    simp only [E_all, activeCount, Set.mem_ofPred_eq]
    have hset : ({j ∈ ((Finset.univ : Finset E) : Set E) | r.accepts (X j ω)}) =
        ((Finset.univ.filter (fun j : E ↦ r.accepts (X j ω)) : Finset E) : Set E) := by
      ext j
      simp
    rw [hset, Set.ncard_coe_finset]
  have hE_all_meas : MeasurableSet E_all := by
    rw [hE_all_eq]
    exact measurableSet_card_active_lt r hX_meas Finset.univ k
  have hE_lt_meas : ∀ e : E, MeasurableSet (E_lt e) := fun e ↦
    measurableSet_card_active_lt r hX_meas (Finset.univ.erase e) k
  have hsurplus_meas : ∀ e : E, Measurable (surplus e) := fun e ↦
    ((hX_meas e).sub measurable_const).max measurable_const
  have hsurplus_nonneg : ∀ e ω, 0 ≤ surplus e ω := fun _ _ ↦ le_max_right _ _
  have hsurplus_le : ∀ e ω, surplus e ω ≤ X e ω := fun e ω ↦
    max_le (by linarith) (hX_nonneg e ω)
  have hsurplus_int : ∀ e : E, Integrable (surplus e) μ := fun e ↦
    Integrable.mono' (hX_int e) (hsurplus_meas e).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hsurplus_nonneg e ω)]
        exact hsurplus_le e ω)
  -- Step 1: Pointwise lower bound on `algVal`.
  have hpointwise : ∀ ω : Ω,
      fullTerm ω + ∑ e : E, surplus e ω * ind_lt e ω ≤ algVal M τ order (fun e ↦ X e ω) := by
    intro ω
    set I := greedyThresholdSelect M τ order (fun e ↦ X e ω)
    have hsplit : algVal M τ order (fun e ↦ X e ω) =
        (I.card : ℝ) * T + ∑ e ∈ I, surplus e ω := by
      rw [algVal_eq_sum]
      have hterm : ∀ e ∈ I, X e ω = T + surplus e ω := by
        intro e heI
        have hge : T ≤ X e ω := hr_le (X e ω) (greedyThresholdSelect_accepts M τ order _ heI)
        simp only [surplus, max_eq_left (sub_nonneg.mpr hge)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit]
    refine add_le_add ?_ ?_
    · unfold fullTerm
      by_cases hfull : ω ∈ E_allᶜ
      · rw [Set.indicator_of_mem hfull]
        have hge : k ≤ activeCount r (fun e ↦ X e ω) := by
          simpa [E_all] using hfull
        have hcard : I.card = k := card_greedyThresholdSelect_unifOn_eq_of_ge k r hmem hge
        rw [hcard]
      · rw [Set.indicator_of_notMem hfull]
        positivity
    · calc ∑ e : E, surplus e ω * ind_lt e ω
          ≤ ∑ e : E, (if e ∈ I then surplus e ω else 0) := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            split_ifs with heI
            · unfold ind_lt
              by_cases hlt : ω ∈ E_lt e <;> simp [Set.indicator, hlt, hsurplus_nonneg e ω]
            · unfold ind_lt
              by_cases hlt : ω ∈ E_lt e
              · by_cases hgt : T < X e ω
                · exfalso
                  have hlt' : {j : E | j ≠ e ∧ r.accepts (X j ω)}.ncard < k := by
                    have hfeq : {j : E | j ≠ e ∧ r.accepts (X j ω)} =
                        {j ∈ ((Finset.univ.erase e : Finset E) : Set E) | r.accepts (X j ω)} := by
                      ext j
                      simp
                    rw [hfeq]
                    exact hlt
                  exact heI (mem_greedyThresholdSelect_unifOn_of_card_lt k τ hnodup
                    (hmem e) (hr_gt _ hgt) hlt')
                · have hle : X e ω ≤ T := not_lt.mp hgt
                  have hz : surplus e ω = 0 := max_eq_right (sub_nonpos.mpr hle)
                  simp [hz]
              · simp [Set.indicator, hlt]
        _ = ∑ e ∈ I, surplus e ω := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
  -- Step 2: Integrate both sides and use independence for each term.
  have hfull_int : Integrable fullTerm μ :=
    (integrable_const ((k : ℝ) * T)).indicator hE_all_meas.compl
  have hterm_int : ∀ e : E, Integrable (fun ω ↦ surplus e ω * ind_lt e ω) μ := fun e ↦
    Integrable.mono' (hsurplus_int e)
      ((hsurplus_meas e).mul (measurable_const.indicator (hE_lt_meas e))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        unfold ind_lt
        by_cases hlt : ω ∈ E_lt e <;>
          simp [Set.indicator, hlt, Real.norm_of_nonneg (hsurplus_nonneg e ω),
            hsurplus_nonneg e ω])
  have hint_alg :
      (∫ ω, fullTerm ω ∂μ) + ∑ e : E, ∫ ω, surplus e ω * ind_lt e ω ∂μ ≤ alg M μ X τ order := by
    rw [alg_eq_integral, ← integral_finsetSum Finset.univ (fun e _ ↦ hterm_int e),
      ← integral_add hfull_int (integrable_finsetSum Finset.univ (fun e _ ↦ hterm_int e))]
    exact integral_mono
      (hfull_int.add (integrable_finsetSum Finset.univ (fun e _ ↦ hterm_int e)))
      (integrable_algVal M τ order hX_meas hX_nonneg hX_int) hpointwise
  have hfull_eq : ∫ ω, fullTerm ω ∂μ = (1 - p) * ((k : ℝ) * T) := by
    unfold fullTerm
    rw [integral_indicator_const _ hE_all_meas.compl, smul_eq_mul,
      probReal_compl_eq_one_sub hE_all_meas]
  have hindep_term : ∀ e : E,
      p * (∫ ω, surplus e ω ∂μ) ≤ ∫ ω, surplus e ω * ind_lt e ω ∂μ := by
    intro e
    let Tset : Finset E := Finset.univ.erase e
    have hindep : IndepFun (surplus e) (ind_lt e) μ := by
      have hdisj : Disjoint ({e} : Finset E) Tset := by simp [Tset]
      have hbase := hX_indep.indepFun_finset {e} Tset hdisj hX_meas
      let φ : (({e} : Finset E) → ℝ) → ℝ := fun v ↦
        max (v ⟨e, Finset.mem_singleton_self e⟩ - T) 0
      let ψ : (Tset → ℝ) → ℝ := fun v ↦
        Set.indicator
          {w : Tset → ℝ | (Tset.filter (fun j ↦ ∃ hj : j ∈ Tset, r.accepts (w ⟨j, hj⟩))).card < k}
          (1 : (Tset → ℝ) → ℝ) v
      have hφ_meas : Measurable φ :=
        ((measurable_pi_apply _).sub measurable_const).max measurable_const
      have hψ_meas : Measurable ψ := by
        have hset : MeasurableSet
            {w : Tset → ℝ |
              (Tset.filter (fun j ↦ ∃ hj : j ∈ Tset, r.accepts (w ⟨j, hj⟩))).card < k} := by
          have heq : {w : Tset → ℝ |
                (Tset.filter (fun j ↦ ∃ hj : j ∈ Tset, r.accepts (w ⟨j, hj⟩))).card < k} =
              ⋃ (A : Finset E) (_ : A ⊆ Tset ∧ A.card < k),
                ⋂ j : Tset, if j.1 ∈ A then {w : Tset → ℝ | r.accepts (w j)}
                  else {w : Tset → ℝ | ¬ r.accepts (w j)} := by
            ext w
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
            constructor
            · intro hcard
              refine ⟨Tset.filter (fun j ↦ ∃ hj : j ∈ Tset, r.accepts (w ⟨j, hj⟩)),
                ⟨Finset.filter_subset _ Tset, hcard⟩, ?_⟩
              refine Set.mem_iInter.mpr fun j ↦ ?_
              by_cases hacc : r.accepts (w j)
              · have hjA : j.1 ∈ Tset.filter (fun j ↦ ∃ hj : j ∈ Tset, r.accepts (w ⟨j, hj⟩)) :=
                  Finset.mem_filter.mpr ⟨j.2, j.2, hacc⟩
                simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq]
                exact hacc
              · have hjA : j.1 ∉ Tset.filter (fun j ↦ ∃ hj : j ∈ Tset, r.accepts (w ⟨j, hj⟩)) :=
                  fun h ↦ by
                    rcases (Finset.mem_filter.mp h).2 with ⟨_, h'⟩
                    exact hacc h'
                simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq]
                exact hacc
            · rintro ⟨A, ⟨hAT, hcard⟩, hw⟩
              have hAeq : Tset.filter (fun j ↦ ∃ hj : j ∈ Tset, r.accepts (w ⟨j, hj⟩)) = A := by
                ext j
                simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hjT, _, hacc⟩
                  by_contra hjA
                  have h := Set.mem_iInter.mp hw ⟨j, hjT⟩
                  simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq] at h
                  exact h hacc
                · intro hjA
                  have hjT : j ∈ Tset := hAT hjA
                  have h := Set.mem_iInter.mp hw ⟨j, hjT⟩
                  simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq] at h
                  exact ⟨hjT, hjT, h⟩
              rwa [hAeq]
          rw [heq]
          refine MeasurableSet.iUnion fun A ↦ MeasurableSet.iUnion fun _ ↦
            MeasurableSet.iInter fun j ↦ ?_
          split_ifs
          · exact r.measurableSet_accepts.preimage (measurable_pi_apply j)
          · exact (r.measurableSet_accepts.preimage (measurable_pi_apply j)).compl
        exact measurable_const.indicator hset
      have hcomp := hbase.comp hφ_meas hψ_meas
      have hf_eq : φ ∘ (fun ω (i : ({e} : Finset E)) ↦ X i ω) = surplus e := rfl
      have hg_eq : ψ ∘ (fun ω (i : Tset) ↦ X i ω) = ind_lt e := by
        funext ω
        simp only [Function.comp_apply, ψ, ind_lt, E_lt, Tset, Set.indicator, Pi.one_apply]
        congr 1
        refine propext ?_
        simp only [Set.mem_ofPred_eq]
        have hset : ({j ∈ ((Finset.univ.erase e : Finset E) : Set E) | r.accepts (X j ω)}) =
            ((Tset.filter (fun j ↦ ∃ hj : j ∈ Tset, r.accepts (X j ω)) : Finset E) : Set E) := by
          ext j
          simp only [Tset, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
          exact ⟨fun ⟨hj, hacc⟩ ↦ ⟨hj, hj, hacc⟩, fun ⟨hj, _, hacc⟩ ↦ ⟨hj, hacc⟩⟩
        rw [hset, Set.ncard_coe_finset]
      rwa [hf_eq, hg_eq] at hcomp
    rw [hindep.integral_fun_mul_eq_mul_integral
      (hsurplus_meas e).aestronglyMeasurable
      (measurable_const.indicator (hE_lt_meas e)).aestronglyMeasurable]
    have hind_eq : ∫ ω, ind_lt e ω ∂μ = μ.real (E_lt e) := by
      unfold ind_lt
      rw [integral_indicator_one (hE_lt_meas e)]
    rw [hind_eq, mul_comm (∫ ω, surplus e ω ∂μ)]
    have hsub : E_all ⊆ E_lt e := by
      intro ω hω
      rw [hE_all_eq, Set.mem_ofPred_eq] at hω
      refine lt_of_le_of_lt ?_ hω
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro j hj
      exact ⟨Finset.mem_univ j, hj.2⟩
    have hp_le : p ≤ μ.real (E_lt e) := measureReal_mono hsub
    exact mul_le_mul_of_nonneg_right hp_le (integral_nonneg (hsurplus_nonneg e))
  -- Step 3: Compare `∑ e, ∫ surplus e` with `opt - k * T`.
  have hopt_le : opt M μ X - (k : ℝ) * T ≤ ∑ e : E, ∫ ω, surplus e ω ∂μ := by
    have hpw : ∀ ω : Ω, optVal M (fun e ↦ X e ω) - (k : ℝ) * T ≤ ∑ e : E, surplus e ω := by
      intro ω
      obtain ⟨J, hJind, hJsum⟩ := exists_indep_sum_eq_optVal M (fun e ↦ X e ω)
      have hJcard : J.card ≤ k := (unifOn_univ_indep_finset_iff k J).mp hJind
      rw [← hJsum]
      calc (∑ e ∈ J, X e ω) - (k : ℝ) * T
          ≤ (∑ e ∈ J, X e ω) - (J.card : ℝ) * T := by
            have hck : (J.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hJcard
            nlinarith
        _ = ∑ e ∈ J, (X e ω - T) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ J, surplus e ω := Finset.sum_le_sum fun e _ ↦ le_max_left _ _
        _ ≤ ∑ e : E, surplus e ω := Finset.sum_le_univ_sum_of_nonneg (fun e ↦ hsurplus_nonneg e ω)
    have hint_opt : Integrable (fun ω ↦ optVal M (fun e ↦ X e ω) - (k : ℝ) * T) μ :=
      (integrable_optVal M hX_meas hX_nonneg hX_int).sub (integrable_const _)
    have hle := integral_mono hint_opt
      (integrable_finsetSum Finset.univ (fun e _ ↦ hsurplus_int e)) hpw
    rw [integral_sub (integrable_optVal M hX_meas hX_nonneg hX_int) (integrable_const _),
      integral_const, probReal_univ, one_smul,
      integral_finsetSum Finset.univ (fun e _ ↦ hsurplus_int e), ← opt_eq_integral] at hle
    exact hle
  -- Step 4: Combine everything.
  have hp_nonneg : 0 ≤ p := measureReal_nonneg
  have h1 : p * (opt M μ X - (k : ℝ) * T) ≤ p * ∑ e : E, ∫ ω, surplus e ω ∂μ :=
    mul_le_mul_of_nonneg_left hopt_le hp_nonneg
  have h2 : ∑ e : E, p * (∫ ω, surplus e ω ∂μ) ≤ ∑ e : E, ∫ ω, surplus e ω * ind_lt e ω ∂μ :=
    Finset.sum_le_sum fun e _ ↦ hindep_term e
  rw [Finset.mul_sum] at h1
  linarith [h1, h2, hfull_eq, hint_alg]

/-- Probabilistic non-adaptive prophet inequality for `k`-uniform matroids (extension of
Samuel-Cahn, `main.tex:521-530`): if `T ≥ 0` and uniform rule `r` (`ge T` or `gt T`) satisfy
`Pr[activeCount r X < k] = 1/2`, then `2 · ALG ≥ OPT` for every arrival order. -/
theorem kUniform_probabilistic_prophet_inequality [Fintype E] (k : ℕ) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_nonneg : ∀ e ω, 0 ≤ X e ω)
    (hX_int : ∀ e, Integrable (X e) μ) (hX_indep : iIndepFun X μ)
    {T : ℝ} (hT : 0 ≤ T) {r : ThresholdRule}
    (hr_le : ∀ x, r.accepts x → T ≤ x) (hr_gt : ∀ x, T < x → r.accepts x)
    (hp_half : μ.real {ω | activeCount r (fun e ↦ X e ω) < k} = 1 / 2)
    {order : List E} (hnodup : order.Nodup) (hmem : ∀ e : E, e ∈ order) :
    opt (Matroid.unifOn (Set.univ : Set E) k) μ X ≤
      2 * alg (Matroid.unifOn (Set.univ : Set E) k) μ X (fun _ ↦ r) order := by
  have h := kUniform_alg_ge_surplus_add_threshold k hX_meas hX_nonneg hX_int hX_indep
    hT hr_le hr_gt hnodup hmem
  dsimp only at h
  rw [hp_half] at h
  linarith

/-- Constant-fraction non-adaptive prophet inequality for `k`-uniform matroids (extension of
Kleinberg–Weinberg, `main.tex:553-562`): for `k ≥ 1`, setting the static threshold
`T = OPT / (2k)` yields `2 · ALG ≥ OPT` for all distributions and all arrival orders. -/
theorem kUniform_half_opt_prophet_inequality [Fintype E] {k : ℕ} (hk : 1 ≤ k) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_nonneg : ∀ e ω, 0 ≤ X e ω)
    (hX_int : ∀ e, Integrable (X e) μ) (hX_indep : iIndepFun X μ)
    {order : List E} (hnodup : order.Nodup) (hmem : ∀ e : E, e ∈ order) :
    let T := opt (Matroid.unifOn (Set.univ : Set E) k) μ X / (2 * (k : ℝ))
    opt (Matroid.unifOn (Set.univ : Set E) k) μ X ≤
      2 * alg (Matroid.unifOn (Set.univ : Set E) k) μ X (fun _ ↦ .ge T) order := by
  intro T
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hT_nonneg : 0 ≤ T :=
    div_nonneg (opt_nonneg _ μ X) (by positivity)
  have h := kUniform_alg_ge_surplus_add_threshold k hX_meas hX_nonneg hX_int hX_indep
    hT_nonneg (r := .ge T) (fun _ hx ↦ hx) (fun _ hx ↦ le_of_lt hx) hnodup hmem
  dsimp only at h
  have hkT : (k : ℝ) * T = opt (Matroid.unifOn (Set.univ : Set E) k) μ X / 2 := by
    simp only [T]
    field_simp
  rw [hkT] at h
  linarith

end UniformProphet

end Papers.arxiv_2011_09406
