module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Gaitonde, Eva Tardos, "Virtues of
   Patience in Strategic Queuing Systems", arXiv:2011.10205 (v1),
   https://arxiv.org/abs/2011.10205. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10205.WindowDecrease

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ConditionalProbability

/-!
# Inductive Window Age-Decrease Bounds, Window Upper Bounds, and Lumped-Group Counterexample

This module specializes the general adapted block-tail engine from
`Papers.arxiv_2011_10205.WindowDecrease` to `queueMeasure p μ lam` (Lemma C.1),
establishes the conditional and unconditional window maximum-age upper bounds
(Proposition 4.2), and constructs a genuine valid centrally feasible `2`-queue, `2`-server
counterexample refuting Proposition 4.2 when stated with the lumped terminal `algGroups`
clearance ratio `f_s ≥ 1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_10205.queueAge_window_decrease_of_card_le_minClearRatio`,
  `Papers.arxiv_2011_10205.queueAge_window_decrease_of_card_le`: inductive window age-decrease
  bound on `queueMeasure` for bounded active near-maximum queue sets.
* `Papers.arxiv_2011_10205.algGroups_eq_fullGroups_of_lt_one`,
  `Papers.arxiv_2011_10205.groupClearRatio_algGroups_lt_one_of_succ_lt`,
  `Papers.arxiv_2011_10205.algGroups_rem_nonempty_of_lt_one`,
  `Papers.arxiv_2011_10205.queueAge_max_window_upper_bound_minClearRatio_cond`,
  `Papers.arxiv_2011_10205.queueAge_max_window_upper_bound_minClearRatio`,
  `Papers.arxiv_2011_10205.queueAge_max_window_upper_bound_top_cond`,
  `Papers.arxiv_2011_10205.queueAge_max_window_upper_bound_top`,
  `Papers.arxiv_2011_10205.queueAge_max_window_upper_bound_cond`,
  `Papers.arxiv_2011_10205.queueAge_max_window_upper_bound`,
  `Papers.arxiv_2011_10205.queueAge_max_window_upper_bound_algGroups_of_lt_one`,
  `Papers.arxiv_2011_10205.queueAge_max_window_upper_bound_algGroups_of_succ_lt`: conditional and
  unconditional window upper bounds on maximum queue age growth and `algGroups` correspondence.
* `Papers.arxiv_2011_10205.exists_algGroups_terminal_lumping_upperbound_counterexample`: concrete
  valid centrally feasible `2`-queue, `2`-server system refuting the window upper bound when stated
  with the lumped terminal `algGroups` clearance ratio `f_s > minClearRatio`.

## Source correspondence

* Inductive near-maximum window decrease (`arXiv:2011.10205v1`, Lemma C.1):
  `queueAge_window_decrease_of_card_le_minClearRatio`,
  `queueAge_window_decrease_of_card_le`.
* Window upper bound on maximum ages (Proposition 4.2):
  `queueAge_max_window_upper_bound_top_cond`, `queueAge_max_window_upper_bound_top`,
  `queueAge_max_window_upper_bound_cond`, `queueAge_max_window_upper_bound`,
  `queueAge_max_window_upper_bound_algGroups_of_lt_one`,
  `queueAge_max_window_upper_bound_algGroups_of_succ_lt`.

## Source notes

* In `arXiv:2011.10205v1`, Proposition 4.2 and Lemma C.1 use `f_s` on the
  algorithm's groups `S_s` because their proofs invoke `f(I | U_{s-1}) ≥ f_s` for every nonempty
  subset `I ⊆ [n] \ U_{s-1}`. For every group of the untruncated partition `fullGroups` (and every
  group of `algGroups` with `f_s < 1`), `f_s` equals `minClearRatio`, so this inequality holds.
  However, when `algGroups` halts early at a terminal group where all subsets have clearance ratio
  at least `1`, `algGroups` lumps the remaining pool into a single set whose `clearRatio` can
  strictly exceed `minClearRatio`; using that larger lumped `f_s` makes `(1 - (1 - ε) * f_s) * w`
  strictly too negative for the bottleneck sub-queue, as shown on a valid centrally feasible
  `2`-queue, `2`-server instance in `exists_algGroups_terminal_lumping_upperbound_counterexample`.
  Stating the general group bound on `fullGroups` (and via `minClearRatio`) repairs the statement
  with no loss to downstream convergence proofs.
-/

public section

namespace Papers.arxiv_2011_10205

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Specialization to `queueMeasure p μ lam` (Lemma C.1) -/

private lemma queueAge_eq_evalAge {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    queueAge t ω i = evalAge 0 queueRoute queueCoin (fun s ω' k ↦ queueStepGap s k ω') t ω i := by
  rw [queueAge_def, evalAge_def, queueTimestamp_def]

private lemma queueMeasure_gap_lower_tail {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1)
    (hne : Nonempty (Fin n)) {δ_rel : ℝ} (hδ_rel : 0 < δ_rel) :
    ∃ C_g > 0, ∃ c_g > 0,
      ∀ (t₁ L₁ : ℕ) (i : Fin n) (E₁ : Set (QueueSampleSpace n m)),
        MeasurableSet[queueFiltration n m t₁] E₁ →
        (queueMeasure p μ lam).real (E₁ ∩ {ω | ∑ k ∈ Finset.range L₁,
          queueStepCleared (t₁ + k) ω i *
            ((queueStepGap (t₁ + k) i ω : ℝ) - (lam i)⁻¹) < -(δ_rel * (L₁ : ℝ))}) ≤
          C_g * Real.exp (-c_g * (L₁ : ℝ) ^ (1 : ℝ)) * (queueMeasure p μ lam).real E₁ := by
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr hne
  let c_g : ℝ := Finset.univ.inf' huniv_ne (fun i ↦ δ_rel ^ 2 * (lam i) ^ 2 / 2)
  have hc_g_pos : 0 < c_g := (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ by
    have := (hlam i).1; positivity
  refine ⟨1, zero_lt_one, c_g, hc_g_pos, fun t₁ L₁ i E₁ hE₁ ↦ ?_⟩
  rw [Real.rpow_one, one_mul]
  by_cases hL₁ : L₁ = 0
  · subst hL₁; simp
  · have hE₁_mΩ : MeasurableSet E₁ := (queueFiltration n m).le t₁ E₁ hE₁
    let bad : Set (QueueSampleSpace n m) := {ω | ∑ k ∈ Finset.range L₁,
      queueStepCleared (t₁ + k) ω i *
        ((queueStepGap (t₁ + k) i ω : ℝ) - (lam i)⁻¹) < -(δ_rel * (L₁ : ℝ))}
    by_cases hE₁_ne : queueMeasure p μ lam E₁ = 0
    · simp only [measureReal_def, hE₁_ne, ENNReal.toReal_zero, mul_zero,
        measure_mono_null Set.inter_subset_left hE₁_ne, le_rfl]
    · have hL₁_pos : 0 < (L₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL₁)
      have hsub : bad ⊆ {ω | ∑ k ∈ Finset.range L₁,
          queueStepCleared (t₁ + k) ω i *
            ((queueStepGap (t₁ + k) i ω : ℝ) - (lam i)⁻¹) ≤ -(δ_rel * (L₁ : ℝ))} :=
        fun _ (h : _ < _) ↦ le_of_lt h
      have hcond := measureReal_sum_queueStepCleared_mul_sub_le_neg_cond_le p μ lam
        (hlam i).1 (hlam i).2 t₁ L₁ hE₁ hE₁_ne (mul_pos hδ_rel hL₁_pos)
      have hexp_eq : -(δ_rel * (L₁ : ℝ)) ^ 2 / (2 * ((L₁ : ℝ) / (lam i) ^ 2)) =
          -(δ_rel ^ 2 * (lam i) ^ 2 / 2) * (L₁ : ℝ) := by
        have hli : lam i ≠ 0 := (hlam i).1.ne'; field_simp [hL₁_pos.ne', hli]
      have hc_le : c_g ≤ δ_rel ^ 2 * (lam i) ^ 2 / 2 := Finset.inf'_le _ (Finset.mem_univ i)
      change (queueMeasure p μ lam).real (E₁ ∩ bad) ≤ _
      rw [measureReal_inter_eq_cond_mul (queueMeasure p μ lam) hE₁_mΩ]
      exact mul_le_mul_of_nonneg_right (((measureReal_mono hsub (measure_ne_top _ _)).trans
        hcond).trans (by rw [hexp_eq]; exact Real.exp_le_exp.mpr (by nlinarith)))
        measureReal_nonneg

private lemma expectedCleared_le_card_servers {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1) (U K : Finset (Fin n)) :
    expectedCleared p μ U K ≤ (m : ℝ) := by
  rw [expectedCleared_apply]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ ?_).trans_eq (by simp)
  have h1 := Finset.prod_le_one₀ (fun i (_ : i ∈ U) ↦ one_sub_strategy_nonneg p i j)
    (fun i _ ↦ one_sub_strategy_le_one p i j)
  have h2 := Finset.prod_nonneg fun i (_ : i ∈ K) ↦ one_sub_strategy_nonneg p i j
  have h4 := sub_nonneg.mpr (Finset.prod_le_one₀
    (fun i (_ : i ∈ K) ↦ one_sub_strategy_nonneg p i j) (fun i _ ↦ one_sub_strategy_le_one p i j))
  have h5 : μ j * ∏ i ∈ U, (1 - (p i).weights j) ≤ 1 :=
    (mul_le_of_le_one_right (hμ j).1 h1).trans (hμ j).2
  nlinarith

private lemma queueMeasure_stopped_clr_lower_tail {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {U : Finset (Fin n)} (hU_compl : (Finset.univ \ U).Nonempty)
    {f_val : ℝ} (hf_nonneg : 0 ≤ f_val)
    (hf_le : f_val ≤ minClearRatio p μ lam U (Finset.univ \ U) hU_compl)
    {δ_rel : ℝ} (hδ_rel : δ_rel ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C_c > 0, ∃ c_c > 0,
      ∀ (t₁ L₁ : ℕ) (K : Finset (Fin n)), K.Nonempty → K ⊆ Finset.univ \ U →
        ∀ (E₁ : Set (QueueSampleSpace n m)), MeasurableSet[queueFiltration n m t₁] E₁ →
          (queueMeasure p μ lam).real (E₁ ∩ {ω |
            (∀ k < L₁, ∀ i ∈ K,
              queueTimestamp (t₁ + k) ω i ≤ ((t₁ + k : ℕ) : ℤ) ∧
              ∀ q ∉ U ∪ K, queueTimestamp (t₁ + k) ω q ≤ ((t₁ + k : ℕ) : ℤ) →
                queueTimestamp (t₁ + k) ω i < queueTimestamp (t₁ + k) ω q) ∧
            ∑ k ∈ Finset.range L₁, ∑ i ∈ K, queueStepCleared (t₁ + k) ω i <
              (1 - δ_rel) * (L₁ : ℝ) * f_val * arrivalSum lam K}) ≤
            C_c * Real.exp (-c_c * (L₁ : ℝ) ^ (1 : ℝ)) * (queueMeasure p μ lam).real E₁ := by
  rcases hf_nonneg.eq_or_lt with rfl | hf_pos
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t₁ L₁ K _ _ E₁ _ ↦ ?_⟩
    have hempty : {ω : QueueSampleSpace n m |
        (∀ k < L₁, ∀ i ∈ K,
          queueTimestamp (t₁ + k) ω i ≤ ((t₁ + k : ℕ) : ℤ) ∧
          ∀ q ∉ U ∪ K, queueTimestamp (t₁ + k) ω q ≤ ((t₁ + k : ℕ) : ℤ) →
            queueTimestamp (t₁ + k) ω i < queueTimestamp (t₁ + k) ω q) ∧
        ∑ k ∈ Finset.range L₁, ∑ i ∈ K, queueStepCleared (t₁ + k) ω i <
          (1 - δ_rel) * (L₁ : ℝ) * 0 * arrivalSum lam K} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h ↦
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          queueStepCleared_nonneg _ ω _).not_gt (by simpa using h.2)
    rw [hempty, Set.inter_empty, measureReal_empty]
    positivity
  · have hn_pos : 0 < n := by rcases hU_compl with ⟨q, _⟩; exact Fin.pos q
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pos⟩⟩
    let lam_min : ℝ := Finset.univ.inf' huniv_ne lam
    have hlam_min_pos : 0 < lam_min := (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ hlam i
    let M : ℝ := max (n : ℝ) (m : ℝ)
    have hM_pos : 0 < M := (Nat.cast_pos.mpr hn_pos).trans_le (le_max_left _ _)
    let c_c : ℝ := 2 * δ_rel ^ 2 * f_val ^ 2 * lam_min ^ 2 / M ^ 2
    have hc_c_pos : 0 < c_c := by have := hδ_rel.1; positivity
    refine ⟨1, zero_lt_one, c_c, hc_c_pos, fun t₁ L₁ K hK_ne hK_sub E₁ hE₁ ↦ ?_⟩
    rw [Real.rpow_one, one_mul]
    by_cases hL₁ : L₁ = 0
    · subst hL₁; simp
    · have hL₁_pos : 0 < (L₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL₁)
      let P := queueMeasure p μ lam
      let Dom : ℕ → Set (QueueSampleSpace n m) := fun k ↦
        {ω | ∀ i ∈ K, queueTimestamp (t₁ + k) ω i ≤ ((t₁ + k : ℕ) : ℤ) ∧
          ∀ q ∉ U ∪ K, queueTimestamp (t₁ + k) ω q ≤ ((t₁ + k : ℕ) : ℤ) →
            queueTimestamp (t₁ + k) ω i < queueTimestamp (t₁ + k) ω q}
      let α_K : ℝ := expectedCleared p μ U K
      let Y : ℕ → QueueSampleSpace n m → ℝ := fun k ↦
        (Dom k).piecewise (fun ω ↦ ∑ i ∈ K, queueStepCleared (t₁ + k) ω i) (fun _ ↦ α_K)
      have hα_ge : f_val * arrivalSum lam K ≤ α_K := by
        have hcr := hf_le.trans (minClearRatio_le p μ lam U (Finset.univ \ U) hU_compl hK_ne hK_sub)
        rw [clearRatio_apply] at hcr; exact (le_div_iff₀ (arrivalSum_pos hlam hK_ne)).mp hcr
      have hα_nn : 0 ≤ α_K := expectedCleared_nonneg p (fun j ↦ (hμ j).1) U K
      have hα_le_M : α_K ≤ M := (expectedCleared_le_card_servers p hμ U K).trans (le_max_right _ _)
      have hDom_m : ∀ k, MeasurableSet[queueFiltration n m (t₁ + k)] (Dom k) := fun k ↦
        measurableSet_priorityDominanceEvent (t₁ + k) U K
      have hY_meas : ∀ k < L₁, StronglyMeasurable[queueFiltration n m (t₁ + k + 1)] (Y k) :=
        fun k _ ↦ StronglyMeasurable.piecewise
          ((queueFiltration n m).mono (Nat.le_succ _) _ (hDom_m k))
          (Finset.stronglyMeasurable_fun_sum K fun i _ ↦
            stronglyMeasurable_queueStepCleared_coord (t₁ + k) i)
          stronglyMeasurable_const
      have hY_mem : ∀ k < L₁, ∀ᵐ ω ∂P, Y k ω ∈ Set.Icc 0 M := fun k _ ↦
        Filter.Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ Dom k
          · simp only [Y, Set.piecewise_eq_of_mem _ _ _ hω]
            refine ⟨Finset.sum_nonneg fun i _ ↦ queueStepCleared_nonneg _ ω i, ?_⟩
            have hle_card : ∑ i ∈ K, queueStepCleared (t₁ + k) ω i ≤ (K.card : ℝ) :=
              (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦
                queueStepCleared_le_one _ ω i).trans_eq (by simp)
            have hcard_n : (K.card : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (K.card_le_univ.trans_eq (Fintype.card_fin n))
            exact (hle_card.trans hcard_n).trans (le_max_left _ _)
          · simp only [Y, Set.piecewise_eq_of_notMem _ _ _ hω]; exact ⟨hα_nn, hα_le_M⟩
      have hY_ce : ∀ k < L₁,
          (fun _ ↦ f_val * arrivalSum lam K) ≤ᵐ[P]
            P[Y k | queueFiltration n m (t₁ + k)] := fun k _ ↦ by
        have hX_int := integrable_sum_queueStepCleared p μ lam (t₁ + k) K
        have hDom_mΩ : MeasurableSet (Dom k) := (queueFiltration n m).le _ _ (hDom_m k)
        have hY_eq : Y k = (Dom k).indicator (fun ω ↦ ∑ i ∈ K, queueStepCleared (t₁ + k) ω i) +
            (Dom k)ᶜ.indicator (fun _ ↦ α_K) := by
          ext ω; by_cases hω : ω ∈ Dom k <;> simp [Y, hω]
        rw [hY_eq]
        filter_upwards [
          condExp_add (hX_int.indicator hDom_mΩ)
            ((integrable_const α_K).indicator hDom_mΩ.compl) (queueFiltration n m (t₁ + k)),
          condExp_indicator hX_int (hDom_m k),
          condExp_indicator (integrable_const α_K) (hDom_m k).compl,
          expectedCleared_le_condExp_sum_queueStepCleared p μ lam hμ (t₁ + k) U K]
          with ω h1 h2 h3 h4
        dsimp only [P] at h2 h3 ⊢; rw [h1, Pi.add_apply, h2, h3]
        by_cases hω : ω ∈ Dom k
        · simp only [hω, notMem_compl_iff, Set.indicator_of_mem, Set.indicator_of_notMem,
            add_zero]; exact hα_ge.trans (h4 hω)
        · simp only [hω, Set.indicator_of_notMem, zero_add, mem_compl_iff, not_false_eq_true,
            Set.indicator_of_mem, condExp_const ((queueFiltration n m).le _) α_K]; exact hα_ge
      let u : ℝ := δ_rel * (L₁ : ℝ) * f_val * arrivalSum lam K
      have hu_nn : 0 ≤ u := by
        have := hδ_rel.1.le; have := arrivalSum_pos hlam hK_ne; positivity
      have hazuma := measureReal_inter_sum_le_of_condExp_ge (P := P) (ℱ := queueFiltration n m)
        hE₁ hM_pos hu_nn hY_meas hY_mem hY_ce
      have hsub : E₁ ∩ {ω | (∀ k < L₁, ω ∈ Dom k) ∧
          ∑ k ∈ Finset.range L₁, ∑ i ∈ K, queueStepCleared (t₁ + k) ω i <
            (1 - δ_rel) * (L₁ : ℝ) * f_val * arrivalSum lam K} ⊆
          E₁ ∩ {ω | ∑ k ∈ Finset.range L₁, Y k ω ≤
            (L₁ : ℝ) * (f_val * arrivalSum lam K) - u} := by
        intro ω ⟨hωE1, hdom_all, hlt⟩; refine ⟨hωE1, ?_⟩
        have hsum_eq : ∑ k ∈ Finset.range L₁, Y k ω =
            ∑ k ∈ Finset.range L₁, ∑ i ∈ K, queueStepCleared (t₁ + k) ω i :=
          Finset.sum_congr rfl fun k hk ↦
            Set.piecewise_eq_of_mem _ _ _ (hdom_all k (Finset.mem_range.mp hk))
        change ∑ k ∈ Finset.range L₁, Y k ω ≤ _; rw [hsum_eq]; dsimp only [u]; linarith
      have harr_ge : lam_min ≤ arrivalSum lam K := by
        rcases hK_ne with ⟨i₀, hi₀⟩
        exact (Finset.inf'_le lam (Finset.mem_univ i₀)).trans
          (by rw [arrivalSum_apply]; exact Finset.single_le_sum (fun i _ ↦ (hlam i).le) hi₀)
      have hexp_le : Real.exp (-2 * u ^ 2 / ((L₁ : ℝ) * M ^ 2)) ≤
          Real.exp (-c_c * (L₁ : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : lam_min ^ 2 ≤ (arrivalSum lam K) ^ 2 :=
          pow_le_pow_left₀ hlam_min_pos.le harr_ge 2
        have hnum : 2 * δ_rel ^ 2 * f_val ^ 2 * lam_min ^ 2 * (L₁ : ℝ) ^ 2 ≤ 2 * u ^ 2 := by
          dsimp only [u]; have : 0 ≤ 2 * δ_rel ^ 2 * f_val ^ 2 * (L₁ : ℝ) ^ 2 := by positivity
          nlinarith
        have hdiv : c_c * (L₁ : ℝ) ≤ 2 * u ^ 2 / ((L₁ : ℝ) * M ^ 2) := by
          dsimp only [c_c]; rw [le_div_iff₀ (by positivity : 0 < (L₁ : ℝ) * M ^ 2)]
          have heq : 2 * δ_rel ^ 2 * f_val ^ 2 * lam_min ^ 2 / M ^ 2 * (L₁ : ℝ) *
              ((L₁ : ℝ) * M ^ 2) =
              2 * δ_rel ^ 2 * f_val ^ 2 * lam_min ^ 2 * (L₁ : ℝ) ^ 2 := by
            field_simp [hM_pos.ne']
          linarith
        rw [show -2 * u ^ 2 / ((L₁ : ℝ) * M ^ 2) = -(2 * u ^ 2 / ((L₁ : ℝ) * M ^ 2)) by ring]
        linarith
      exact ((measureReal_mono hsub (measure_ne_top _ _)).trans hazuma).trans
        (mul_le_mul_of_nonneg_right hexp_le measureReal_nonneg)

/-- **Inductive near-maximum window age-decrease bound (Lemma C.1, general
`minClearRatio` form):** for any valid queuing system `(p, μ, lam)`, priority set `U` with
`(Finset.univ \ U).Nonempty`, `0 ≤ f_val ≤ minClearRatio p μ lam U (Finset.univ \ U) hU_compl`,
`1 ≤ τ`, and `ε > 0`, there exist `C₁, C₂ > 0` independent of `t` and `a` such that for
`w = a * ⌈6 / ε⌉₊ ^ (τ - 1)` and any `ℱ t`-measurable event `E₀` on which
`max_{q ∉ U} T_t^q ≥ w * f_val` and at most `τ` queues outside `U` lie within `w * f_val` of that
maximum, the failure intersection has `queueMeasure` probability at most
`C₁ * exp (-C₂ * a) * P.real E₀`. -/
theorem queueAge_window_decrease_of_card_le_minClearRatio {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {U : Finset (Fin n)} (hU_compl : (Finset.univ \ U).Nonempty)
    {f_val : ℝ} (hf_nonneg : 0 ≤ f_val)
    (hf_le : f_val ≤ minClearRatio p μ lam U (Finset.univ \ U) hU_compl)
    {τ : ℕ} (hτ : 1 ≤ τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
      let w := a * (Nat.ceil (6 / ε)) ^ (τ - 1)
      ∀ (E₀ : Set (QueueSampleSpace n m)), MeasurableSet[queueFiltration n m t] E₀ →
        (∀ ω ∈ E₀,
          (w : ℝ) * f_val ≤
            (Finset.univ \ U).sup' hU_compl (fun q ↦ queueAge t ω q) ∧
          ((Finset.univ \ U).filter (fun q ↦
            (Finset.univ \ U).sup' hU_compl (fun q' ↦ queueAge t ω q') -
              (w : ℝ) * f_val ≤ queueAge t ω q)).card ≤ τ) →
        (queueMeasure p μ lam).real (E₀ ∩ {ω | (1 - (1 - ε) * f_val) * (w : ℝ) <
          (Finset.univ \ U).sup' hU_compl (fun q ↦ queueAge (t + w) ω q) -
            (Finset.univ \ U).sup' hU_compl (fun q ↦ queueAge t ω q)}) ≤
          C₁ * Real.exp (-C₂ * (a : ℝ)) * (queueMeasure p μ lam).real E₀ := by
  have hne : Nonempty (Fin n) := by rcases hU_compl with ⟨q, _⟩; exact ⟨q⟩
  have hlam_i : ∀ i, 0 < lam i ∧ lam i ≤ 1 := fun i ↦ ⟨hvalid.lam_pos i, (hvalid.lam_lt_one i).le⟩
  have hμ_j : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1 := fun j ↦ ⟨hvalid.μ_nonneg j, hvalid.μ_le_one j⟩
  have hgap_meas : ∀ t i, Measurable[queueFiltration n m (t + 1)]
      (fun ω : QueueSampleSpace n m ↦ queueStepGap t i ω) := fun t i ↦ by
    rw [queueFiltration_apply, show (fun ω : QueueSampleSpace n m ↦ queueStepGap t i ω) =
        (fun h : Fin (t + 1) → StepOutcome n m ↦ (h (Fin.last t)).2.2 i) ∘
          queueHistory (t + 1) from by ext ω; simp]
    exact Measurable.of_discrete.comp (comap_measurable (queueHistory (t + 1)))
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ := evalAge_window_decrease_of_block_tail
    (queueMeasure p μ lam) (queueFiltration n m) 0 queueRoute queueCoin
    (fun s ω k ↦ queueStepGap s k ω) lam (fun i ↦ hvalid.lam_pos i) hU_compl hf_nonneg
    ⟨zero_lt_one, le_rfl⟩
    (fun t i ↦ by
      simpa only [← queueTimestamp_def] using
        ((continuous_apply i).comp_stronglyMeasurable
          (stronglyAdapted_queueTimestamp n m t)).measurable)
    (fun t i ↦ by
      simpa only [← queueTimestamp_def, ← queueStepCleared_def] using
        (stronglyMeasurable_queueStepCleared_coord t i).measurable)
    hgap_meas
    (fun δ_rel hδ ↦ by
      simpa only [← queueTimestamp_def, ← queueStepCleared_def] using
        queueMeasure_gap_lower_tail p μ lam hlam_i hne hδ)
    (fun δ_rel hδ ↦ by
      simpa only [← queueTimestamp_def, ← queueStepCleared_def] using
        queueMeasure_stopped_clr_lower_tail p hμ_j (fun i ↦ hvalid.lam_pos i)
          hU_compl hf_nonneg hf_le hδ)
    hτ hε
  exact ⟨C₁, hC₁, C₂, hC₂, fun t a E₀ hE₀_meas hE₀_cond ↦ by
    simpa only [← queueAge_eq_evalAge, Real.rpow_one] using hbound t a E₀ hE₀_meas
      (by simpa only [← queueAge_eq_evalAge] using hE₀_cond)⟩

/-- **Inductive near-maximum window age-decrease bound (Lemma C.1):** for any
group index `s < (fullGroups p μ lam).length`, `1 ≤ τ ≤ n`, and `ε > 0`, there exist constants
`C₁, C₂ > 0` independent of `t` and `a` such that for `w = a * ⌈6 / ε⌉₊ ^ (τ - 1)` and any
`ℱ t`-measurable event `E₀` on which `max_{q ∉ U_s} T_t^q ≥ w * f_s` and at most `τ` queues outside
`U_s` lie within `w * f_s` of that maximum, the maximum age outside `U_s` increases by more than
`(1 - (1 - ε) * f_s) * w` with probability at most `C₁ * exp (-C₂ * a) * P.real E₀`. -/
theorem queueAge_window_decrease_of_card_le {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {s : ℕ} (hs : s < (fullGroups p μ lam).length)
    {τ : ℕ} (hτ : 1 ≤ τ) (_hτ_le : τ ≤ n) {ε : ℝ} (hε : 0 < ε) :
    have hrem : (Finset.univ \ prefixUnion (fullGroups p μ lam) s).Nonempty :=
      (groupClearRatio_fullGroups_eq_minClearRatio p
        (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hs).1
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
      let w := a * (Nat.ceil (6 / ε)) ^ (τ - 1)
      let f_s := groupClearRatio p μ lam (fullGroups p μ lam) s
      ∀ (E₀ : Set (QueueSampleSpace n m)), MeasurableSet[queueFiltration n m t] E₀ →
        (∀ ω ∈ E₀,
          (w : ℝ) * f_s ≤
            (Finset.univ \ prefixUnion (fullGroups p μ lam) s).sup' hrem
              (fun q ↦ queueAge t ω q) ∧
          ((Finset.univ \ prefixUnion (fullGroups p μ lam) s).filter (fun q ↦
            (Finset.univ \ prefixUnion (fullGroups p μ lam) s).sup' hrem
              (fun q' ↦ queueAge t ω q') - (w : ℝ) * f_s ≤ queueAge t ω q)).card ≤ τ) →
        (queueMeasure p μ lam).real (E₀ ∩ {ω | (1 - (1 - ε) * f_s) * (w : ℝ) <
          (Finset.univ \ prefixUnion (fullGroups p μ lam) s).sup' hrem (queueAge (t + w) ω) -
            (Finset.univ \ prefixUnion (fullGroups p μ lam) s).sup' hrem (queueAge t ω)}) ≤
          C₁ * Real.exp (-C₂ * (a : ℝ)) * (queueMeasure p μ lam).real E₀ := by
  rcases groupClearRatio_fullGroups_eq_minClearRatio p
      (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hs with ⟨hrem, _, hf_eq⟩
  have hf_nn : 0 ≤ groupClearRatio p μ lam (fullGroups p μ lam) s := by
    rw [groupClearRatio_of_lt p μ lam _ hs]
    exact clearRatio_nonneg p (fun j ↦ hvalid.μ_nonneg j)
      (fun i ↦ (hvalid.lam_pos i).le) _ _
  exact queueAge_window_decrease_of_card_le_minClearRatio p hvalid hrem hf_nn hf_eq.le hτ hε

/-! ### Window maximum-age upper bounds (Proposition 4.2) -/

private lemma measurableSet_sup_queueAge_ge {n m : ℕ} (t : ℕ) (c : ℝ) {U : Finset (Fin n)}
    (hU_compl : (Finset.univ \ U).Nonempty) :
    MeasurableSet[queueFiltration n m t]
      {ω : QueueSampleSpace n m |
        c ≤ (Finset.univ \ U).sup' hU_compl (fun q ↦ queueAge t ω q)} :=
  measurableSet_queueFiltration_of_eq_on_history fun _ _ h ↦ by
    simp only [mem_ofPred, queueAge_def, queueTimestamp_congr_history h]

/-- **Window maximum-age upper bound (Proposition 4.2, conditional `minClearRatio`
form):** for any valid queuing system `(p, μ, lam)`, priority set `U` with `(univ \ U).Nonempty`,
`0 ≤ f_val ≤ minClearRatio p μ lam U (univ \ U)`, and `ε > 0`, there exist `C₁, C₂ > 0` such that
for `w = a * ⌈6 / ε⌉₊ ^ (n - 1)` and any `ℱ t`-measurable `E₀` on which
`max_{q ∉ U} T_t^q ≥ w * f_val`, the failure intersection has probability at most
`C₁ * exp (-C₂ * a) * P.real E₀`. -/
theorem queueAge_max_window_upper_bound_minClearRatio_cond {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {U : Finset (Fin n)} (hU_compl : (Finset.univ \ U).Nonempty)
    {f_val : ℝ} (hf_nonneg : 0 ≤ f_val)
    (hf_le : f_val ≤ minClearRatio p μ lam U (Finset.univ \ U) hU_compl)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
      let w := a * (Nat.ceil (6 / ε)) ^ (n - 1)
      ∀ (E₀ : Set (QueueSampleSpace n m)), MeasurableSet[queueFiltration n m t] E₀ →
        (∀ ω ∈ E₀,
          (w : ℝ) * f_val ≤ (Finset.univ \ U).sup' hU_compl (fun q ↦ queueAge t ω q)) →
        (queueMeasure p μ lam).real (E₀ ∩ {ω | (1 - (1 - ε) * f_val) * (w : ℝ) <
          (Finset.univ \ U).sup' hU_compl (fun q ↦ queueAge (t + w) ω q) -
            (Finset.univ \ U).sup' hU_compl (fun q ↦ queueAge t ω q)}) ≤
          C₁ * Real.exp (-C₂ * (a : ℝ)) * (queueMeasure p μ lam).real E₀ := by
  have hn_pos : 0 < n := by rcases hU_compl with ⟨q, _⟩; exact Fin.pos q
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ :=
    queueAge_window_decrease_of_card_le_minClearRatio p hvalid hU_compl hf_nonneg hf_le
      hn_pos hε
  refine ⟨C₁, hC₁, C₂, hC₂, fun t a E₀ hE₀_meas hE₀_cond ↦ hbound t a E₀ hE₀_meas fun ω hω ↦ ?_⟩
  refine ⟨hE₀_cond ω hω, ?_⟩
  exact ((Finset.card_le_card (Finset.filter_subset _ _)).trans
    (Finset.card_le_univ _)).trans_eq (Fintype.card_fin n)

/-- **Window maximum-age upper bound (Proposition 4.2, unconditional `minClearRatio`
form):** taking `E₀ = {ω | w * f_val ≤ max_{q ∉ U} T_t^q}` for `0 ≤ f_val ≤ minClearRatio`. -/
theorem queueAge_max_window_upper_bound_minClearRatio {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {U : Finset (Fin n)} (hU_compl : (Finset.univ \ U).Nonempty)
    {f_val : ℝ} (hf_nonneg : 0 ≤ f_val)
    (hf_le : f_val ≤ minClearRatio p μ lam U (Finset.univ \ U) hU_compl)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
      let w := a * (Nat.ceil (6 / ε)) ^ (n - 1)
      let E₀ : Set (QueueSampleSpace n m) :=
        {ω | (w : ℝ) * f_val ≤ (Finset.univ \ U).sup' hU_compl (fun q ↦ queueAge t ω q)}
      (queueMeasure p μ lam).real (E₀ ∩ {ω | (1 - (1 - ε) * f_val) * (w : ℝ) <
        (Finset.univ \ U).sup' hU_compl (fun q ↦ queueAge (t + w) ω q) -
          (Finset.univ \ U).sup' hU_compl (fun q ↦ queueAge t ω q)}) ≤
        C₁ * Real.exp (-C₂ * (a : ℝ)) * (queueMeasure p μ lam).real E₀ := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ :=
    queueAge_max_window_upper_bound_minClearRatio_cond p hvalid hU_compl hf_nonneg hf_le hε
  exact ⟨C₁, hC₁, C₂, hC₂, fun t a ↦
    hbound t a _ (measurableSet_sup_queueAge_ge t _ hU_compl) fun _ hω ↦ hω⟩

/-- **Window maximum-age upper bound (Proposition 4.2, conditional top-group form):**
for `0 < n` and `f₁ = clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ univ)`, any `ℱ t`-measurable
`E₀` on which `max_{q ∈ [n]} T_t^q ≥ w * f₁` fails `(1 - (1 - ε) * f₁) * w` with probability at
most `C₁ * exp (-C₂ * a) * P.real E₀`. -/
theorem queueAge_max_window_upper_bound_top_cond {n m : ℕ} (hn : 0 < n) (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {ε : ℝ} (hε : 0 < ε) :
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
      let w := a * (Nat.ceil (6 / ε)) ^ (n - 1)
      let f₁ := clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ)
      ∀ (E₀ : Set (QueueSampleSpace n m)), MeasurableSet[queueFiltration n m t] E₀ →
        (∀ ω ∈ E₀, (w : ℝ) * f₁ ≤ Finset.univ.sup' huniv (fun q ↦ queueAge t ω q)) →
        (queueMeasure p μ lam).real (E₀ ∩ {ω | (1 - (1 - ε) * f₁) * (w : ℝ) <
          Finset.univ.sup' huniv (fun q ↦ queueAge (t + w) ω q) -
            Finset.univ.sup' huniv (fun q ↦ queueAge t ω q)}) ≤
          C₁ * Real.exp (-C₂ * (a : ℝ)) * (queueMeasure p μ lam).real E₀ := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hcompl : (Finset.univ \ (∅ : Finset (Fin n))).Nonempty := by simpa using huniv
  have hf₁_nn := clearRatio_nonneg p (fun j ↦ hvalid.μ_nonneg j)
    (fun i ↦ (hvalid.lam_pos i).le) ∅ (nextBottleneckSet p μ lam ∅ Finset.univ)
  have hf₁_le : clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ) ≤
      minClearRatio p μ lam ∅ (Finset.univ \ ∅) hcompl := by
    simpa only [Finset.sdiff_empty] using (clearRatio_nextBottleneckSet_eq_minClearRatio p
      (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) ∅ huniv).le
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ :=
    queueAge_max_window_upper_bound_minClearRatio_cond p hvalid hcompl hf₁_nn hf₁_le hε
  exact ⟨C₁, hC₁, C₂, hC₂, fun t a E₀ hE₀_meas hE₀_cond ↦ by
    simpa only [Finset.sdiff_empty] using
      hbound t a E₀ hE₀_meas (by simpa only [Finset.sdiff_empty] using hE₀_cond)⟩

/-- **Window maximum-age upper bound (Proposition 4.2, unconditional top-group form):**
taking `E₀ = {ω | w * f₁ ≤ max_{q ∈ [n]} T_t^q}`. -/
theorem queueAge_max_window_upper_bound_top {n m : ℕ} (hn : 0 < n) (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {ε : ℝ} (hε : 0 < ε) :
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
      let w := a * (Nat.ceil (6 / ε)) ^ (n - 1)
      let f₁ := clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ)
      let E₀ : Set (QueueSampleSpace n m) :=
        {ω | (w : ℝ) * f₁ ≤ Finset.univ.sup' huniv (fun q ↦ queueAge t ω q)}
      (queueMeasure p μ lam).real (E₀ ∩ {ω | (1 - (1 - ε) * f₁) * (w : ℝ) <
        Finset.univ.sup' huniv (fun q ↦ queueAge (t + w) ω q) -
          Finset.univ.sup' huniv (fun q ↦ queueAge t ω q)}) ≤
        C₁ * Real.exp (-C₂ * (a : ℝ)) * (queueMeasure p μ lam).real E₀ := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hcompl : (Finset.univ \ (∅ : Finset (Fin n))).Nonempty := by simpa using huniv
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ := queueAge_max_window_upper_bound_top_cond hn p hvalid hε
  exact ⟨C₁, hC₁, C₂, hC₂, fun t a ↦ hbound t a _
    (by simpa only [Finset.sdiff_empty] using measurableSet_sup_queueAge_ge t _ hcompl)
    fun _ hω ↦ hω⟩

/-- **Window maximum-age upper bound (Proposition 4.2, conditional `fullGroups` form):**
for any group index `s < (fullGroups p μ lam).length`, `ε > 0`, and `ℱ t`-measurable `E₀` on which
`max_{q ∉ U_s} T_t^q ≥ w * f_s`, the growth `max_{q ∉ U_s} (T_{t+w}^q - T_t^q)` exceeds
`(1 - (1 - ε) * f_s) * w` on `E₀` with probability at most `C₁ * exp (-C₂ * a) * P.real E₀`. -/
theorem queueAge_max_window_upper_bound_cond {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {s : ℕ} (hs : s < (fullGroups p μ lam).length) {ε : ℝ} (hε : 0 < ε) :
    have hrem : (Finset.univ \ prefixUnion (fullGroups p μ lam) s).Nonempty :=
      (groupClearRatio_fullGroups_eq_minClearRatio p
        (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hs).1
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
      let w := a * (Nat.ceil (6 / ε)) ^ (n - 1)
      let f_s := groupClearRatio p μ lam (fullGroups p μ lam) s
      ∀ (E₀ : Set (QueueSampleSpace n m)), MeasurableSet[queueFiltration n m t] E₀ →
        (∀ ω ∈ E₀,
          (w : ℝ) * f_s ≤
            (Finset.univ \ prefixUnion (fullGroups p μ lam) s).sup' hrem
              (fun q ↦ queueAge t ω q)) →
        (queueMeasure p μ lam).real (E₀ ∩ {ω | (1 - (1 - ε) * f_s) * (w : ℝ) <
          (Finset.univ \ prefixUnion (fullGroups p μ lam) s).sup' hrem (queueAge (t + w) ω) -
            (Finset.univ \ prefixUnion (fullGroups p μ lam) s).sup' hrem (queueAge t ω)}) ≤
          C₁ * Real.exp (-C₂ * (a : ℝ)) * (queueMeasure p μ lam).real E₀ := by
  rcases groupClearRatio_fullGroups_eq_minClearRatio p
      (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hs with ⟨hrem, _, hf_eq⟩
  have hf_nn : 0 ≤ groupClearRatio p μ lam (fullGroups p μ lam) s := by
    rw [groupClearRatio_of_lt p μ lam _ hs]
    exact clearRatio_nonneg p (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ (hvalid.lam_pos i).le) _ _
  exact queueAge_max_window_upper_bound_minClearRatio_cond p hvalid hrem hf_nn hf_eq.le hε

/-- **Window maximum-age upper bound (Proposition 4.2, unconditional `fullGroups`
form):** taking `E₀ = {ω | w * f_s ≤ max_{q ∉ U_s} T_t^q}` for `s < (fullGroups p μ lam).length`. -/
theorem queueAge_max_window_upper_bound {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {s : ℕ} (hs : s < (fullGroups p μ lam).length) {ε : ℝ} (hε : 0 < ε) :
    have hrem : (Finset.univ \ prefixUnion (fullGroups p μ lam) s).Nonempty :=
      (groupClearRatio_fullGroups_eq_minClearRatio p
        (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hs).1
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
      let w := a * (Nat.ceil (6 / ε)) ^ (n - 1)
      let f_s := groupClearRatio p μ lam (fullGroups p μ lam) s
      let E₀ : Set (QueueSampleSpace n m) :=
        {ω | (w : ℝ) * f_s ≤
          (Finset.univ \ prefixUnion (fullGroups p μ lam) s).sup' hrem (queueAge t ω)}
      (queueMeasure p μ lam).real (E₀ ∩ {ω | (1 - (1 - ε) * f_s) * (w : ℝ) <
        (Finset.univ \ prefixUnion (fullGroups p μ lam) s).sup' hrem (queueAge (t + w) ω) -
          (Finset.univ \ prefixUnion (fullGroups p μ lam) s).sup' hrem (queueAge t ω)}) ≤
        C₁ * Real.exp (-C₂ * (a : ℝ)) * (queueMeasure p μ lam).real E₀ := by
  have hrem := (groupClearRatio_fullGroups_eq_minClearRatio p
    (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hs).1
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ := queueAge_max_window_upper_bound_cond p hvalid hs hε
  exact ⟨C₁, hC₁, C₂, hC₂, fun t a ↦
    hbound t a _ (measurableSet_sup_queueAge_ge t _ hrem) fun _ hω ↦ hω⟩

private lemma foldl_union_eq_union_foldl {n : ℕ} :
    ∀ (L : List (Finset (Fin n))) (A : Finset (Fin n)),
      L.foldl (· ∪ ·) A = A ∪ L.foldl (· ∪ ·) ∅
  | [], _ => by simp
  | S :: rest, A => by
      rw [List.foldl_cons, List.foldl_cons, Finset.empty_union,
        foldl_union_eq_union_foldl rest (A ∪ S), foldl_union_eq_union_foldl rest S,
        Finset.union_assoc]

private lemma prefixUnion_cons_succ {n : ℕ} (S : Finset (Fin n)) (rest : List (Finset (Fin n)))
    (k : ℕ) :
    prefixUnion (S :: rest) (k + 1) = S ∪ prefixUnion rest k := by
  rw [prefixUnion_apply, prefixUnion_apply, List.take_succ_cons, List.foldl_cons,
    Finset.empty_union, foldl_union_eq_union_foldl]

private lemma algPartition_prefix_eq_fullBottleneckPartition {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    ∀ (k : ℕ) (S' I : Finset (Fin n)),
      (hk : k < (algPartition p μ lam S' I).length) →
      clearRatio p μ lam (S' ∪ prefixUnion (algPartition p μ lam S' I) k)
          (algPartition p μ lam S' I)[k] < 1 →
      ∃ hlen : k < (fullBottleneckPartition p μ lam S' I).length,
        prefixUnion (algPartition p μ lam S' I) k =
          prefixUnion (fullBottleneckPartition p μ lam S' I) k ∧
        (algPartition p μ lam S' I)[k] = (fullBottleneckPartition p μ lam S' I)[k]'hlen
  | 0, S', I, hk, hf => by
      have hI : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
        rw [h, algPartition_empty] at hk; exact Nat.not_lt_zero _ hk
      have hlt : ¬ ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p μ lam S' T :=
        fun hge ↦ by
          have ha := algPartition_of_forall_one_le p μ lam S' hI hge
          simp only [ha, prefixUnion_zero, Finset.union_empty, List.getElem_cons_zero] at hf
          linarith [hge I hI le_rfl]
      refine ⟨by simp [fullBottleneckPartition_of_nonempty p μ lam S' hI],
        by simp only [prefixUnion_zero], ?_⟩
      simp [algPartition_of_not_forall_one_le p μ lam S' hI hlt,
        fullBottleneckPartition_of_nonempty p μ lam S' hI]
  | k + 1, S', I, hk, hf => by
      have hI : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
        rw [h, algPartition_empty] at hk; exact Nat.not_lt_zero _ hk
      have hlt : ¬ ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p μ lam S' T :=
        fun hge ↦ by
          rw [algPartition_of_forall_one_le p μ lam S' hI hge, List.length_singleton] at hk; omega
      set S₀ := nextBottleneckSet p μ lam S' I
      have halg := algPartition_of_not_forall_one_le p μ lam S' hI hlt
      have hk' : k < (algPartition p μ lam (S' ∪ S₀) (I \ S₀)).length := by
        rw [halg, List.length_cons] at hk; exact Nat.lt_of_succ_lt_succ hk
      have hpref_alg : prefixUnion (algPartition p μ lam S' I) (k + 1) =
          S₀ ∪ prefixUnion (algPartition p μ lam (S' ∪ S₀) (I \ S₀)) k := by
        rw [halg]; exact prefixUnion_cons_succ S₀ _ k
      have hget_alg : (algPartition p μ lam S' I)[k + 1] =
          (algPartition p μ lam (S' ∪ S₀) (I \ S₀))[k] := by simp [halg, S₀]
      have hf' : clearRatio p μ lam
          ((S' ∪ S₀) ∪ prefixUnion (algPartition p μ lam (S' ∪ S₀) (I \ S₀)) k)
          (algPartition p μ lam (S' ∪ S₀) (I \ S₀))[k] < 1 := by
        rwa [Finset.union_assoc, ← hpref_alg, ← hget_alg]
      rcases algPartition_prefix_eq_fullBottleneckPartition p μ lam k (S' ∪ S₀) (I \ S₀)
          hk' hf' with ⟨hk_full, hpref_full, hget_full⟩
      have hfull := fullBottleneckPartition_of_nonempty p μ lam S' hI
      refine ⟨by simpa [hfull, S₀] using Nat.succ_lt_succ hk_full, ?_, ?_⟩
      · rw [halg, hfull, prefixUnion_cons_succ, prefixUnion_cons_succ, hpref_full]
      · simpa [halg, hfull, S₀] using hget_full

/-- Below any step where `groupClearRatio` on `algGroups p μ lam` is strictly less than `1`,
`algGroups` agrees with `fullGroups` in length bound, prefix union, group element, and clearance
ratio. -/
theorem algGroups_eq_fullGroups_of_lt_one {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) {s : ℕ} (hs : s < (algGroups p μ lam).length)
    (hf : groupClearRatio p μ lam (algGroups p μ lam) s < 1) :
    ∃ hlen : s < (fullGroups p μ lam).length,
      prefixUnion (algGroups p μ lam) s = prefixUnion (fullGroups p μ lam) s ∧
      (algGroups p μ lam)[s] = (fullGroups p μ lam)[s]'hlen ∧
      groupClearRatio p μ lam (algGroups p μ lam) s =
        groupClearRatio p μ lam (fullGroups p μ lam) s := by
  have hs' : s < (algPartition p μ lam ∅ Finset.univ).length := by
    simpa only [algGroups_apply] using hs
  have hf' : clearRatio p μ lam (∅ ∪ prefixUnion (algPartition p μ lam ∅ Finset.univ) s)
      (algPartition p μ lam ∅ Finset.univ)[s] < 1 := by
    rw [Finset.empty_union]
    rw [groupClearRatio_of_lt p μ lam _ hs] at hf
    simpa only [algGroups_apply] using hf
  rcases algPartition_prefix_eq_fullBottleneckPartition p μ lam s ∅ Finset.univ hs' hf' with
    ⟨hfull_len, hfull_pref, hfull_get⟩
  have hfull_len' : s < (fullGroups p μ lam).length := by rwa [fullGroups_apply]
  have hpref' : prefixUnion (algGroups p μ lam) s = prefixUnion (fullGroups p μ lam) s := by
    simpa only [algGroups_apply, fullGroups_apply] using hfull_pref
  have hget' : (algGroups p μ lam)[s] = (fullGroups p μ lam)[s]'hfull_len' := by
    simpa only [algGroups_apply, fullGroups_apply] using hfull_get
  refine ⟨hfull_len', hpref', hget', ?_⟩
  rw [groupClearRatio_of_lt p μ lam _ hs, groupClearRatio_of_lt p μ lam _ hfull_len',
    hpref', hget']

/-- Every non-terminal group `s` (`s + 1 < (algGroups p μ lam).length`) has `groupClearRatio < 1`
under valid system parameters. -/
theorem groupClearRatio_algGroups_lt_one_of_succ_lt {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {s : ℕ} (hs : s + 1 < (algGroups p μ lam).length) :
    groupClearRatio p μ lam (algGroups p μ lam) s < 1 := by
  have hlt := groupRate_algGroups_strictAnti p
    (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hs
  have h0_lt : 0 < groupRate p μ lam (algGroups p μ lam) s :=
    (le_max_left 0 _).trans_lt (groupRate_apply p μ lam (algGroups p μ lam) (s + 1) ▸ hlt)
  rw [groupRate_apply] at h0_lt
  linarith [(lt_max_iff.mp h0_lt).resolve_left (lt_irrefl 0)]

/-- For valid system parameters and `s < (algGroups p μ lam).length` with `groupClearRatio < 1`,
the remaining queue pool `Finset.univ \ prefixUnion (algGroups p μ lam) s` is nonempty. -/
theorem algGroups_rem_nonempty_of_lt_one {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {s : ℕ} (hs : s < (algGroups p μ lam).length)
    (hf : groupClearRatio p μ lam (algGroups p μ lam) s < 1) :
    (Finset.univ \ prefixUnion (algGroups p μ lam) s).Nonempty := by
  rcases algGroups_eq_fullGroups_of_lt_one p μ lam hs hf with ⟨hfull_len, hfull_pref, _⟩
  rw [hfull_pref]
  exact (groupClearRatio_fullGroups_eq_minClearRatio p
    (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ hvalid.lam_pos i) hfull_len).1

/-- **Window maximum-age upper bound (Proposition 4.2, `algGroups` form with `f_s < 1`):**
whenever `s < (algGroups p μ lam).length` and `groupClearRatio p μ lam (algGroups p μ lam) s < 1`,
the unconditional window upper bound holds for `algGroups` group `s`. -/
theorem queueAge_max_window_upper_bound_algGroups_of_lt_one {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {s : ℕ} (hs : s < (algGroups p μ lam).length)
    (hf : groupClearRatio p μ lam (algGroups p μ lam) s < 1) {ε : ℝ} (hε : 0 < ε) :
    have hrem : (Finset.univ \ prefixUnion (algGroups p μ lam) s).Nonempty :=
      algGroups_rem_nonempty_of_lt_one p hvalid hs hf
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
      let w := a * (Nat.ceil (6 / ε)) ^ (n - 1)
      let f_s := groupClearRatio p μ lam (algGroups p μ lam) s
      let E₀ : Set (QueueSampleSpace n m) :=
        {ω | (w : ℝ) * f_s ≤
          (Finset.univ \ prefixUnion (algGroups p μ lam) s).sup' hrem
            (fun q ↦ queueAge t ω q)}
      (queueMeasure p μ lam).real (E₀ ∩ {ω | (1 - (1 - ε) * f_s) * (w : ℝ) <
        (Finset.univ \ prefixUnion (algGroups p μ lam) s).sup' hrem
          (fun q ↦ queueAge (t + w) ω q) -
          (Finset.univ \ prefixUnion (algGroups p μ lam) s).sup' hrem
            (fun q ↦ queueAge t ω q)}) ≤
        C₁ * Real.exp (-C₂ * (a : ℝ)) * (queueMeasure p μ lam).real E₀ := by
  rcases algGroups_eq_fullGroups_of_lt_one p μ lam hs hf with
    ⟨hfull_len, hfull_pref, _, hfull_ratio⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ := queueAge_max_window_upper_bound p hvalid hfull_len hε
  refine ⟨C₁, hC₁, C₂, hC₂, fun t a ↦ ?_⟩
  simpa only [← hfull_pref, ← hfull_ratio] using hbound t a

/-- **Window maximum-age upper bound (Proposition 4.2, non-terminal `algGroups` form):**
for every non-terminal group `s` with `s + 1 < (algGroups p μ lam).length`, the unconditional
window upper bound holds for `algGroups` group `s`. -/
theorem queueAge_max_window_upper_bound_algGroups_of_succ_lt {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {s : ℕ} (hs : s + 1 < (algGroups p μ lam).length) {ε : ℝ} (hε : 0 < ε) :
    have hrem : (Finset.univ \ prefixUnion (algGroups p μ lam) s).Nonempty :=
      algGroups_rem_nonempty_of_lt_one p hvalid (Nat.lt_of_succ_lt hs)
        (groupClearRatio_algGroups_lt_one_of_succ_lt p hvalid hs)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
      let w := a * (Nat.ceil (6 / ε)) ^ (n - 1)
      let f_s := groupClearRatio p μ lam (algGroups p μ lam) s
      let E₀ : Set (QueueSampleSpace n m) :=
        {ω | (w : ℝ) * f_s ≤
          (Finset.univ \ prefixUnion (algGroups p μ lam) s).sup' hrem
            (fun q ↦ queueAge t ω q)}
      (queueMeasure p μ lam).real (E₀ ∩ {ω | (1 - (1 - ε) * f_s) * (w : ℝ) <
        (Finset.univ \ prefixUnion (algGroups p μ lam) s).sup' hrem
          (fun q ↦ queueAge (t + w) ω q) -
          (Finset.univ \ prefixUnion (algGroups p μ lam) s).sup' hrem
            (fun q ↦ queueAge t ω q)}) ≤
        C₁ * Real.exp (-C₂ * (a : ℝ)) * (queueMeasure p μ lam).real E₀ :=
  queueAge_max_window_upper_bound_algGroups_of_lt_one p hvalid (Nat.lt_of_succ_lt hs)
    (groupClearRatio_algGroups_lt_one_of_succ_lt p hvalid hs) hε

/-! ### Lumped terminal `algGroups` counterexample (Proposition 4.2) -/

private noncomputable def ce_mu : Fin 2 → ℝ := ![1, 4 / 5]
private noncomputable def ce_lam : Fin 2 → ℝ := ![7 / 10, 1 / 10]
private noncomputable def ce_p : StrategyProfile 2 2 :=
  ![Convexity.StdSimplex.single 1, Convexity.StdSimplex.single 0]

@[simp] private lemma ce_p_w00 : (ce_p 0).weights 0 = 0 := by
  simp [ce_p, Convexity.StdSimplex.weights_single]
@[simp] private lemma ce_p_w11 : (ce_p 1).weights 1 = 0 := by
  simp [ce_p, Convexity.StdSimplex.weights_single]

private lemma ce_valid : IsValidSystemParams ce_mu ce_lam :=
  isValidSystemParams_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp [ce_lam] <;> norm_num,
     fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [ce_lam] at hij ⊢; norm_num,
     fun j ↦ by fin_cases j <;> simp [ce_mu]; norm_num,
     fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [ce_mu] at hij ⊢; norm_num⟩

private lemma ce_feasible : IsCentrallyFeasible ce_mu ce_lam :=
  isCentrallyFeasible_iff.mpr fun k hk1 hk2 ↦ by
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
      · rw [arrivalPrefixSum_apply, serverPrefixSum_apply, Finset.sum_filter, Finset.sum_filter,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [ce_lam, ce_mu]; norm_num

private lemma ce_expectedCleared_zero : expectedCleared ce_p ce_mu ∅ {0} = 4 / 5 := by
  simp [expectedCleared_apply, Fin.sum_univ_two, ce_mu, ce_p, Convexity.StdSimplex.weights_single]

private lemma ce_clearRatio_zero : clearRatio ce_p ce_mu ce_lam ∅ {0} = 8 / 7 := by
  rw [clearRatio_apply, ce_expectedCleared_zero, arrivalSum_apply, Finset.sum_singleton]
  simp [ce_lam]; norm_num

private lemma ce_clearRatio_one : clearRatio ce_p ce_mu ce_lam ∅ {1} = 10 := by
  simp [clearRatio_apply, Fin.sum_univ_two, ce_mu, ce_lam, ce_p,
    Convexity.StdSimplex.weights_single]

private lemma ce_clearRatio_univ :
    clearRatio ce_p ce_mu ce_lam ∅ (Finset.univ : Finset (Fin 2)) = 9 / 4 := by
  simp [clearRatio_apply, Fin.sum_univ_two, ce_mu, ce_lam, ce_p,
    Convexity.StdSimplex.weights_single]; norm_num

private lemma ce_forall_ge_eight_sevenths :
    ∀ T : Finset (Fin 2), T.Nonempty → 8 / 7 ≤ clearRatio ce_p ce_mu ce_lam ∅ T := by
  intro T hT
  by_cases h0 : (0 : Fin 2) ∈ T <;> by_cases h1 : (1 : Fin 2) ∈ T
  · rw [show T = Finset.univ by ext x; fin_cases x <;> simp [h0, h1], ce_clearRatio_univ]; norm_num
  · rw [show T = {0} by ext x; fin_cases x <;> simp [h0, h1], ce_clearRatio_zero]
  · rw [show T = {1} by ext x; fin_cases x <;> simp [h0, h1], ce_clearRatio_one]; norm_num
  · exfalso; rcases hT with ⟨x, hx⟩; fin_cases x <;> contradiction

private lemma ce_algGroups_eq : algGroups ce_p ce_mu ce_lam = [Finset.univ] := by
  rw [algGroups_apply]
  exact algPartition_of_forall_one_le ce_p ce_mu ce_lam ∅ Finset.univ_nonempty
    fun T hT _ ↦ (by norm_num : (1 : ℝ) ≤ 8 / 7).trans (ce_forall_ge_eight_sevenths T hT)

private lemma ce_minClearRatio_eq :
    minClearRatio ce_p ce_mu ce_lam ∅ Finset.univ Finset.univ_nonempty = 8 / 7 :=
  le_antisymm
    ((minClearRatio_le ce_p ce_mu ce_lam ∅ Finset.univ Finset.univ_nonempty
      (Finset.singleton_nonempty 0) (Finset.subset_univ _)).trans_eq ce_clearRatio_zero)
    ((le_minClearRatio_iff ce_p ce_mu ce_lam ∅ Finset.univ Finset.univ_nonempty).mpr
      fun T hT _ ↦ ce_forall_ge_eight_sevenths T hT)

private lemma ce_groupClearRatio_eq :
    groupClearRatio ce_p ce_mu ce_lam (algGroups ce_p ce_mu ce_lam) 0 = 9 / 4 := by
  rw [groupClearRatio_of_lt ce_p ce_mu ce_lam _ (by simp [ce_algGroups_eq])]
  simp only [ce_algGroups_eq, prefixUnion_zero, List.getElem_cons_zero, ce_clearRatio_univ]

private lemma ce_stepMeasure_F_step :
    (stepMeasure ce_p ce_mu ce_lam).real
      {x : StepOutcome 2 2 | x.1 0 = 1 ∧ x.2.1 1 = false} = 1 / 5 := by
  have hS : {x : StepOutcome 2 2 | x.1 0 = 1 ∧ x.2.1 1 = false} =
      {r : Fin 2 → Fin 2 | r 0 = 1} ×ˢ ({c : Fin 2 → Bool | c 1 = false} ×ˢ Set.univ) := by
    ext ⟨r, c, g⟩; simp [Set.mem_prod]
  have hR : (routeMeasure ce_p).real {r : Fin 2 → Fin 2 | r 0 = 1} = 1 := by
    have hset : {r : Fin 2 → Fin 2 | r 0 = 1} =
        Set.univ.pi fun i : Fin 2 ↦ if i = 0 then ({1} : Set (Fin 2)) else Set.univ := by
      ext r; simp only [mem_ofPred, mem_univ_pi]
      exact ⟨fun h i ↦ by fin_cases i <;> simp [h], fun h ↦ by simpa using h 0⟩
    rw [measureReal_def, hset, routeMeasure_def, Measure.pi_pi, ENNReal.toReal_prod,
      Fin.prod_univ_two, ite_eq_left_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      measure_univ, ENNReal.toReal_one, mul_one,
      PMF.toMeasure_apply_singleton _ 1 (MeasurableSet.singleton 1), routePMF_apply]
    simp [ce_p, Convexity.StdSimplex.weights_single]
  have hC : (coinMeasure ce_mu).real {c : Fin 2 → Bool | c 1 = false} = 1 / 5 := by
    have hset : {c : Fin 2 → Bool | c 1 = false} =
        Set.univ.pi fun j : Fin 2 ↦ if j = 1 then ({false} : Set Bool) else Set.univ := by
      ext c; simp only [mem_ofPred, mem_univ_pi]
      exact ⟨fun h j ↦ by fin_cases j <;> simp [h], fun h ↦ by simpa using h 1⟩
    rw [measureReal_def, hset, coinMeasure_def, Measure.pi_pi, ENNReal.toReal_prod,
      Fin.prod_univ_two, ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide),
      measure_univ, ENNReal.toReal_one, one_mul, ← measureReal_def,
      bernoulliMeasure_real_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
        (by decide) (Set.mem_singleton false), Set.coe_projIcc]
    simp [ce_mu]; norm_num
  rw [measureReal_def, hS, stepMeasure_def, Measure.prod_prod, Measure.prod_prod, measure_univ,
    mul_one, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hR, hC]; norm_num

private lemma ce_pos_prob_E0 (t w : ℕ) (ht : (w : ℝ) * (9 / 4) ≤ (t : ℝ)) :
    0 < (queueMeasure ce_p ce_mu ce_lam).real
      {ω : QueueSampleSpace 2 2 |
        (w : ℝ) * (9 / 4) ≤ Finset.univ.sup' Finset.univ_nonempty (fun q ↦ queueAge t ω q)} := by
  let S_step : Set (StepOutcome 2 2) := {x | x.1 0 = 1 ∧ x.2.1 1 = false}
  let F₀ : Set (QueueSampleSpace 2 2) :=
    {ω | ∀ s < t, queueRoute s ω 0 = 1 ∧ queueCoin s ω 1 = false}
  have hF₀_eq : F₀ = (Finset.range t).restrict ⁻¹'
      (Set.univ.pi fun _ : ↥(Finset.range t) ↦ S_step) := by
    ext ω; simp [F₀, S_step, Finset.restrict_def]
  have hF₀_prob : (queueMeasure ce_p ce_mu ce_lam).real F₀ = (1 / 5 : ℝ) ^ t := by
    rw [measureReal_def, hF₀_eq, ← Measure.map_apply (Finset.measurable_restrict _)
        (DiscreteMeasurableSpace.forall_measurableSet _),
      queueMeasure_def, Measure.infinitePi_map_restrict, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [← measureReal_def, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_range]
    dsimp only [S_step]; rw [ce_stepMeasure_F_step]
  have hF₀_sub : F₀ ⊆ {ω : QueueSampleSpace 2 2 |
      (w : ℝ) * (9 / 4) ≤ Finset.univ.sup' Finset.univ_nonempty (fun q ↦ queueAge t ω q)} := by
    intro ω hω
    have hts : ∀ k ≤ t, queueTimestamp k ω 0 = 0 := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
          rcases hω k (by omega) with ⟨hr, hc⟩
          have hclr : queueStepCleared k ω 0 = 0 := by
            rw [queueStepCleared_def, stepCleared_eq_zero_iff]; intro ⟨hcoin, _⟩
            rw [hr, hc] at hcoin; cases hcoin
          rw [queueTimestamp_succ, hclr]; simp [ih (by omega)]
    exact ht.trans ((by rw [queueAge_def, hts t le_rfl]; simp : (t : ℝ) ≤ queueAge t ω 0).trans
      (Finset.le_sup' (fun q ↦ queueAge t ω q) (Finset.mem_univ 0)))
  exact (by positivity : (0 : ℝ) < (1 / 5 : ℝ) ^ t).trans_le
    (hF₀_prob ▸ measureReal_mono hF₀_sub (measure_ne_top _ _))

private def ceGood : Set (QueueSampleSpace 2 2) :=
  {ω | ∀ s : ℕ, queueRoute s ω 0 = 1 ∧ queueRoute s ω 1 = 0 ∧
    queueCoin s ω 0 = true ∧ 1 ≤ queueStepGap s 1 ω}

private lemma ce_route_ae_eq (s : ℕ) (i j₀ j₁ : Fin 2) (hne : j₀ ≠ j₁)
    (hw : (ce_p i).weights j₀ = 0) :
    ∀ᵐ ω ∂(queueMeasure ce_p ce_mu ce_lam), queueRoute s ω i = j₁ := by
  rw [ae_iff]
  let A : Set (Fin 2 → Fin 2) :=
    Set.univ.pi fun k : Fin 2 ↦ if k = i then ({j₀} : Set (Fin 2)) else Set.univ
  have h01 : ∀ x : Fin 2, x ≠ j₁ → x = j₀ := by
    fin_cases j₀ <;> fin_cases j₁ <;> first | exact absurd rfl hne | decide
  have hpre : {ω : QueueSampleSpace 2 2 | ¬queueRoute s ω i = j₁} =
      (fun ω ↦ ω s) ⁻¹' (A ×ˢ Set.univ) := by
    ext ω; simp only [A, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, mem_ofPred,
      mem_univ_pi, queueRoute_apply]
    refine ⟨fun h k ↦ by split_ifs with hk; exacts [hk ▸ h01 _ h, trivial], fun h heq ↦ ?_⟩
    have hi := h i; rw [ite_eq_left_iff.mpr (by simp), Set.mem_singleton_iff] at hi
    exact hne (hi.symm.trans heq)
  have hA0 : routeMeasure ce_p A = 0 := by
    rw [routeMeasure_def, Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ i)]
    rw [ite_eq_left_iff.mpr (by simp), PMF.toMeasure_apply_singleton _ j₀
      (MeasurableSet.singleton j₀), routePMF_apply, hw, ENNReal.ofReal_zero]
  rw [hpre, ← Measure.map_apply (measurable_pi_apply s)
    (DiscreteMeasurableSpace.forall_measurableSet _),
    (hasLaw_step_eval ce_p ce_mu ce_lam s).map_eq, stepMeasure_def, Measure.prod_prod, hA0,
    zero_mul]

private lemma ce_ae_good : ∀ᵐ ω ∂(queueMeasure ce_p ce_mu ce_lam), ω ∈ ceGood := by
  change ∀ᵐ ω ∂(queueMeasure ce_p ce_mu ce_lam), ∀ s : ℕ, queueRoute s ω 0 = 1 ∧
    queueRoute s ω 1 = 0 ∧ queueCoin s ω 0 = true ∧ 1 ≤ queueStepGap s 1 ω
  rw [ae_all_iff]; intro s
  refine (ce_route_ae_eq s 0 0 1 (by decide) ce_p_w00).and
    ((ce_route_ae_eq s 1 1 0 (by decide) ce_p_w11).and (Filter.Eventually.and ?_ ?_))
  · rw [ae_iff]
    let C : Set (Fin 2 → Bool) :=
      Set.univ.pi fun j : Fin 2 ↦ if j = 0 then ({false} : Set Bool) else Set.univ
    have hpre : {ω : QueueSampleSpace 2 2 | ¬queueCoin s ω 0 = true} =
        (fun ω ↦ ω s) ⁻¹' (Set.univ ×ˢ (C ×ˢ Set.univ)) := by
      ext ω; simp only [C, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, and_true,
        mem_ofPred, mem_univ_pi, queueCoin_apply]
      refine ⟨fun h j ↦ by split_ifs with hj; exacts [hj ▸ Bool.eq_false_iff.mpr h, trivial],
        fun h heq ↦ by have hj := h 0; simp_all⟩
    have hC0 : coinMeasure ce_mu C = 0 := by
      rw [coinMeasure_def, Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2))]
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (ce_mu 0) = 1 := by ext; simp [ce_mu]
      simp [hproj]
    rw [hpre, ← Measure.map_apply (measurable_pi_apply s)
      (DiscreteMeasurableSpace.forall_measurableSet _),
      (hasLaw_step_eval ce_p ce_mu ce_lam s).map_eq, stepMeasure_def, Measure.prod_prod,
      Measure.prod_prod, hC0, zero_mul, mul_zero]
  · rw [ae_iff]
    have hmeas : Measurable (@queueStepGap 2 2 s 1) := by
      rw [queueStepGap_def]; exact (measurable_pi_apply 1).comp (measurable_pi_apply s).snd.snd
    rw [show {ω : QueueSampleSpace 2 2 | ¬1 ≤ queueStepGap s 1 ω} =
        queueStepGap s 1 ⁻¹' ({0} : Set ℕ) by ext ω; simp,
      ← Measure.map_apply hmeas (MeasurableSet.singleton 0),
      (hasLaw_queueStepGap ce_p ce_mu ce_lam s 1).map_eq, shiftedGeometricMeasure_zero_singleton]

private lemma ce_sup_queueAge_eq_zero_of_good {ω : QueueSampleSpace 2 2} (hω : ω ∈ ceGood)
    (t : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun q ↦ queueAge t ω q) = queueAge t ω 0 := by
  have hts : ∀ s : ℕ, (s : ℤ) ≤ queueTimestamp s ω 1 := by
    intro s; induction s with
    | zero => simp
    | succ s ih =>
        by_cases hge : (s + 1 : ℤ) ≤ queueTimestamp s ω 1
        · exact hge.trans (by
            simpa only [← queueTimestamp_def] using
              evalTimestamp_le_succ 0 queueRoute queueCoin (fun r ω' k ↦ queueStepGap r k ω') s ω 1)
        · have hts_eq : queueTimestamp s ω 1 = (s : ℤ) := by omega
          rcases hω s with ⟨hr0, hr1, hc0, _⟩
          have hact : activeSenders s (queueTimestamp s ω) (queueRoute s ω) 0 = {1} := by
            ext i; simp only [mem_activeSenders, queueRoute_apply, Finset.mem_singleton]
            simp only [queueRoute_apply] at hr0 hr1; fin_cases i <;> simp [hr0, hr1, hts_eq]
          have hsel : selectedQueue s (queueTimestamp s ω) (queueRoute s ω) 0 = some 1 :=
            selectedQueue_eq_some_iff.mpr ⟨mem_activeSenders.mpr ⟨by omega, hr1⟩, fun k hk ↦ by
              have hk' : k ∈ activeSenders s (queueTimestamp s ω) (queueRoute s ω) 0 := hk
              rw [hact, Finset.mem_singleton] at hk'; subst hk'; exact Or.inr ⟨rfl, le_rfl⟩⟩
          have hclr : queueStepCleared s ω 1 = 1 := by
            rw [queueStepCleared_def, stepCleared_eq_one_iff]; simpa [hr1, hc0] using hsel
          rw [queueTimestamp_succ, hclr, ite_eq_left_iff.mpr (by norm_num), hts_eq]; omega
  have hage1 : queueAge t ω 1 = 0 := by
    rw [queueAge_def, max_eq_left]; exact sub_nonpos.mpr (by exact_mod_cast hts t)
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun q _ ↦ ?_)
    (Finset.le_sup' (fun q ↦ queueAge t ω q) (Finset.mem_univ 0))
  fin_cases q
  · exact le_rfl
  · change queueAge t ω 1 ≤ _; rw [hage1]; exact queueAge_nonneg t ω 0

/-- Concrete valid centrally feasible `2`-queue, `2`-server system refuting
Proposition 4.2 when stated with the lumped terminal `algGroups` clearance ratio
`f₀ ≥ 1`: here `algGroups` outputs `[Finset.univ]` with `f₀ = 9 / 4 > 8 / 7 = minClearRatio`,
and for `ε = 1 / 5` no exponential failure bound `C₁ * exp (-C₂ * a)` can hold for `f₀ = 9 / 4`.
-/
theorem exists_algGroups_terminal_lumping_upperbound_counterexample :
    ∃ (p : StrategyProfile 2 2) (μ : Fin 2 → ℝ) (lam : Fin 2 → ℝ),
      IsValidSystemParams μ lam ∧ IsCentrallyFeasible μ lam ∧
      algGroups p μ lam = [Finset.univ] ∧
      minClearRatio p μ lam ∅ Finset.univ Finset.univ_nonempty = 8 / 7 ∧
      groupClearRatio p μ lam (algGroups p μ lam) 0 = 9 / 4 ∧
      ∃ ε > 0, ∀ C₁ > 0, ∀ C₂ > 0, ∃ t a : ℕ,
        let w := a * (Nat.ceil (6 / ε)) ^ (2 - 1)
        let f₀ := groupClearRatio p μ lam (algGroups p μ lam) 0
        let E₀ : Set (QueueSampleSpace 2 2) :=
          {ω | (w : ℝ) * f₀ ≤ Finset.univ.sup' Finset.univ_nonempty (fun q ↦ queueAge t ω q)}
        0 < a ∧ 0 < (queueMeasure p μ lam).real E₀ ∧
          C₁ * Real.exp (-C₂ * (a : ℝ)) * (queueMeasure p μ lam).real E₀ <
            (queueMeasure p μ lam).real (E₀ ∩ {ω | (1 - (1 - ε) * f₀) * (w : ℝ) <
              Finset.univ.sup' Finset.univ_nonempty (fun q ↦ queueAge (t + w) ω q) -
                Finset.univ.sup' Finset.univ_nonempty (fun q ↦ queueAge t ω q)}) := by
  refine ⟨ce_p, ce_mu, ce_lam, ce_valid, ce_feasible, ce_algGroups_eq, ce_minClearRatio_eq,
    ce_groupClearRatio_eq, 1 / 5, by norm_num, fun C₁ hC₁ C₂ hC₂ ↦ ?_⟩
  let a : ℕ := max 2000 (Nat.ceil (2 * C₁ / C₂))
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let w : ℕ := a * (Nat.ceil (6 / (1 / 5 : ℝ))) ^ (2 - 1)
  have hw_30a : w = 30 * a := by
    have h30 : Nat.ceil (6 / (1 / 5 : ℝ)) = 30 := by
      rw [show (6 / (1 / 5 : ℝ) : ℝ) = (30 : ℕ) by norm_num, Nat.ceil_natCast]
    dsimp only [w]; rw [h30, show (2 - 1 : ℕ) = 1 by rfl, pow_one]; ring
  have hw_pos : 0 < w := by omega
  have hw_ge : 60000 ≤ w := by have : 2000 ≤ a := le_max_left _ _; omega
  let t : ℕ := Nat.ceil ((w : ℝ) * (9 / 4))
  let P := queueMeasure ce_p ce_mu ce_lam
  let E₀ : Set (QueueSampleSpace 2 2) :=
    {ω | (w : ℝ) * (9 / 4) ≤ Finset.univ.sup' Finset.univ_nonempty (fun q ↦ queueAge t ω q)}
  have hE₀_pos : 0 < P.real E₀ := ce_pos_prob_E0 t w (Nat.le_ceil _)
  have hE₀_ft : MeasurableSet[queueFiltration 2 2 t] E₀ := by
    simpa only [Finset.sdiff_empty] using
      measurableSet_sup_queueAge_ge t ((w : ℝ) * (9 / 4)) (by simp : (Finset.univ \ ∅).Nonempty)
  have hE₀_ne : P E₀ ≠ 0 := fun h0 ↦ hE₀_pos.ne' (by simp [measureReal_def, h0])
  let A₁ : Set (QueueSampleSpace 2 2) :=
    {ω | (w : ℝ) * (4 / 5) + (w : ℝ) / 10 ≤ ∑ k ∈ Finset.range w, queueStepCleared (t + k) ω 0}
  have hA₁ : P.real (E₀ ∩ A₁) ≤ Real.exp (-(w : ℝ) / 50) * P.real E₀ := by
    have hbound := measureReal_inter_sum_ge_of_condExp_le (P := P) (ℱ := queueFiltration 2 2)
      (X := fun k ω ↦ queueStepCleared (t + k) ω 0) (t₀ := t) (w := w)
      (M := 1) (μ_val := 4 / 5) (u := (w : ℝ) / 10) hE₀_ft zero_lt_one (by positivity)
      (fun k _ ↦ stronglyMeasurable_queueStepCleared_coord (t + k) 0)
      (fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ queueStepCleared_mem_Icc (t + k) ω 0)
      (fun k _ ↦ by
        simpa only [Finset.sum_singleton, ce_expectedCleared_zero] using
          condExp_sum_queueStepCleared_le_expectedCleared_empty ce_p ce_mu ce_lam
            (fun j ↦ ⟨ce_valid.μ_nonneg j, ce_valid.μ_le_one j⟩) (t + k) {0})
    have hexp : -2 * ((w : ℝ) / 10) ^ 2 / ((w : ℝ) * 1 ^ 2) = -(w : ℝ) / 50 := by
      have hw_r : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw_pos.ne'; field_simp [hw_r]; ring
    exact hexp ▸ hbound
  let A₂ : Set (QueueSampleSpace 2 2) :=
    {ω | (w : ℝ) / 10 ≤ ∑ k ∈ Finset.range w,
      queueStepCleared (t + k) ω 0 * ((queueStepGap (t + k) 0 ω : ℝ) - (ce_lam 0)⁻¹)}
  have hA₂ : P.real (E₀ ∩ A₂) ≤ Real.exp (-(49 / 40000 : ℝ) * (w : ℝ)) * P.real E₀ := by
    have hcond := measureReal_sum_queueStepCleared_mul_sub_ge_cond_le ce_p ce_mu ce_lam
      (ce_valid.lam_pos 0) (ce_valid.lam_lt_one 0).le t w hE₀_ft hE₀_ne
      (by positivity : 0 < (w : ℝ) / 10)
    have hexp : -(((w : ℝ) / 10) / 4) *
        min (((w : ℝ) / 10) / ((w : ℝ) / (ce_lam 0) ^ 2)) (ce_lam 0) =
        -(49 / 40000 : ℝ) * (w : ℝ) := by
      have hw_r : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw_pos.ne'
      rw [show ce_lam 0 = 7 / 10 by simp [ce_lam],
        show ((w : ℝ) / 10) / ((w : ℝ) / (7 / 10 : ℝ) ^ 2) = 49 / 1000 by
          field_simp [hw_r]; norm_num, min_eq_left (by norm_num)]; ring
    rw [measureReal_inter_eq_cond_mul P ((queueFiltration 2 2).le t E₀ hE₀_ft)]
    exact mul_le_mul_of_nonneg_right (hcond.trans_eq (congrArg Real.exp hexp)) measureReal_nonneg
  let bad : Set (QueueSampleSpace 2 2) :=
    {ω | (1 - (1 - (1 / 5 : ℝ)) * (9 / 4)) * (w : ℝ) <
      Finset.univ.sup' Finset.univ_nonempty (fun q ↦ queueAge (t + w) ω q) -
        Finset.univ.sup' Finset.univ_nonempty (fun q ↦ queueAge t ω q)}
  have hsub : E₀ ∩ ceGood ⊆ (E₀ ∩ bad) ∪ (E₀ ∩ A₁) ∪ (E₀ ∩ A₂) := by
    intro ω ⟨hωE, hωG⟩
    by_cases h1 : ω ∈ A₁
    · exact Or.inl (Or.inr ⟨hωE, h1⟩)
    · by_cases h2 : ω ∈ A₂
      · exact Or.inr ⟨hωE, h2⟩
      · refine Or.inl (Or.inl ⟨hωE, ?_⟩)
        simp only [A₁, A₂, mem_ofPred, not_le] at h1 h2
        have hsup_t := ce_sup_queueAge_eq_zero_of_good hωG t
        have hsup_tw := ce_sup_queueAge_eq_zero_of_good hωG (t + w)
        have hage_pos : 0 < queueAge t ω 0 :=
          (by positivity : (0 : ℝ) < (w : ℝ) * (9 / 4)).trans_le (hsup_t ▸ hωE)
        have hts_lt : queueTimestamp t ω 0 < (t : ℤ) := by
          rw [queueAge_eq_evalAge] at hage_pos
          simpa only [← queueTimestamp_def] using evalTimestamp_lt_of_evalAge_pos 0 queueRoute
            queueCoin (fun r ω' k ↦ queueStepGap r k ω') hage_pos
        have hov_t : queueOvershoot t ω 0 = 0 := by
          rw [queueOvershoot_def, max_eq_left]; exact sub_nonpos.mpr (by exact_mod_cast hts_lt.le)
        rw [show (ce_lam 0)⁻¹ = (10 / 7 : ℝ) by simp [ce_lam]] at h2
        have hdecomp :
            ∑ k ∈ Finset.range w, queueStepCleared (t + k) ω 0 * (queueStepGap (t + k) 0 ω : ℝ) =
              (∑ k ∈ Finset.range w,
                queueStepCleared (t + k) ω 0 * ((queueStepGap (t + k) 0 ω : ℝ) - 10 / 7)) +
              (10 / 7 : ℝ) * ∑ k ∈ Finset.range w, queueStepCleared (t + k) ω 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hdiff_ge := queueAge_add_sub (n := 2) (m := 2) t w ω 0
        have hov_tw : 0 ≤ queueOvershoot (t + w) ω 0 := queueOvershoot_nonneg (t + w) ω 0
        have hw_r_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_pos
        change (1 - (1 - (1 / 5 : ℝ)) * (9 / 4)) * (w : ℝ) <
          Finset.univ.sup' Finset.univ_nonempty (fun q ↦ queueAge (t + w) ω q) -
            Finset.univ.sup' Finset.univ_nonempty (fun q ↦ queueAge t ω q)
        rw [hsup_tw, hsup_t]; linarith
  have hE₀_good_eq : P.real (E₀ ∩ ceGood) = P.real E₀ :=
    measureReal_congr (μ := P) <|
      ce_ae_good.mono fun _ hω ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
  have hsum_le : P.real E₀ ≤ P.real (E₀ ∩ bad) + P.real (E₀ ∩ A₁) + P.real (E₀ ∩ A₂) := by
    have hu1 := measureReal_union_le (μ := P) ((E₀ ∩ bad) ∪ (E₀ ∩ A₁)) (E₀ ∩ A₂)
    have hu2 := measureReal_union_le (μ := P) (E₀ ∩ bad) (E₀ ∩ A₁)
    linarith [hE₀_good_eq, measureReal_mono (μ := P) hsub (measure_ne_top P _)]
  have hexp2 : Real.exp (-(49 / 40000 : ℝ) * (w : ℝ)) < 1 / 5 := by
    have hgt : (5 : ℝ) < Real.exp ((49 / 40000 : ℝ) * (w : ℝ)) := by
      have : (60000 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge
      linarith [Real.add_one_lt_exp (by linarith : (49 / 40000 : ℝ) * (w : ℝ) ≠ 0)]
    rw [show -(49 / 40000 : ℝ) * (w : ℝ) = -((49 / 40000 : ℝ) * (w : ℝ)) by ring, Real.exp_neg,
      inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hgt
  have hexp1 : Real.exp (-(w : ℝ) / 50) ≤ Real.exp (-(49 / 40000 : ℝ) * (w : ℝ)) :=
    Real.exp_le_exp.mpr (by have : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w; linarith)
  have hbad_ge : (3 / 5 : ℝ) * P.real E₀ ≤ P.real (E₀ ∩ bad) := by
    have := hA₁.trans (mul_le_mul_of_nonneg_right hexp1 measureReal_nonneg); nlinarith
  have hleft_lt : C₁ * Real.exp (-C₂ * (a : ℝ)) < 1 / 2 := by
    have ha_r : (Nat.ceil (2 * C₁ / C₂) : ℝ) ≤ (a : ℝ) := by exact_mod_cast le_max_right _ _
    have hca := (div_le_iff₀ hC₂).mp ((Nat.le_ceil _).trans ha_r)
    have hexp_a : 2 * C₁ < Real.exp (C₂ * (a : ℝ)) := by
      linarith [Real.add_one_lt_exp (mul_pos hC₂ (Nat.cast_pos.mpr ha_pos)).ne']
    rw [show -C₂ * (a : ℝ) = -(C₂ * (a : ℝ)) by ring, Real.exp_neg]
    have := mul_lt_mul_of_pos_right hexp_a (inv_pos.mpr (Real.exp_pos (C₂ * (a : ℝ))))
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this; linarith
  refine ⟨t, a, ?_⟩
  dsimp only; rw [ce_groupClearRatio_eq]
  exact ⟨ha_pos, hE₀_pos, (mul_lt_mul_of_pos_right hleft_lt hE₀_pos).trans
    ((by nlinarith : (1 / 2 : ℝ) * P.real E₀ < (3 / 5 : ℝ) * P.real E₀).trans_le hbad_ge)⟩

end Papers.arxiv_2011_10205
