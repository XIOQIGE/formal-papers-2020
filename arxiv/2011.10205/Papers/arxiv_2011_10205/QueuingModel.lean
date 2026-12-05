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

public import PaperLib.Probability.Distributions.ShiftedGeometricTail
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2011_10205.Defs

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Deferred-Decisions Queuing Dynamics, Canonical Probability Space, and Dual Stability

This module formalizes the discrete-time deferred-decisions queuing transition mechanics, oldest
packet priority selection and deterministic clearance sandwich inequalities, timestamp/age/overshoot
trajectories, the canonical stationary product probability space and natural filtration, conditional
independence and predictable shifted-geometric tail transfers, conditional expectation sandwich
bounds for packet clearances, and stability versus strong stability under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_10205.isQueueActive`, `Papers.arxiv_2011_10205.activeSenders`,
  `Papers.arxiv_2011_10205.selectedQueue`, `Papers.arxiv_2011_10205.stepCleared`:
  active sender sets, lexicographic oldest-packet selection, priority dominance, and step clearance
  indicator sandwich bounds.
* `Papers.arxiv_2011_10205.evalTimestamp`, `Papers.arxiv_2011_10205.evalAge`,
  `Papers.arxiv_2011_10205.evalOvershoot`: trajectory recursion for timestamps, packet ages, and
  future-arrival overshoots over general routing, server-coin, and gap sequences.
* `Papers.arxiv_2011_10205.StepOutcome`, `Papers.arxiv_2011_10205.QueueSampleSpace`,
  `Papers.arxiv_2011_10205.stepMeasure`, `Papers.arxiv_2011_10205.queueMeasure`,
  `Papers.arxiv_2011_10205.queueFiltration`: canonical stationary probability space, adapted
  processes, conditional shifted-geometric tail bounds, and conditional clearance bounds.
* `Papers.arxiv_2011_10205.IsStableProcess`, `Papers.arxiv_2011_10205.IsQueueStable`,
  `Papers.arxiv_2011_10205.IsStronglyStableProcess`,
  `Papers.arxiv_2011_10205.IsQueueStronglyStable`,
  `Papers.arxiv_2011_10205.IsStronglyStableProcess.tendsto_div_rpow`,
  `Papers.arxiv_2011_10205.IsStronglyStableProcess.isStableProcess`: dual stability predicates
  and almost-sure polynomial decay from uniform moment bounds.

## Source correspondence

* Deferred-decisions queuing model (`arXiv:2011.10205v1`, Section 2.1):
  `isQueueActive`, `activeSenders`, `selectedQueue`, `stepCleared`, `evalTimestamp`, `evalAge`,
  `evalOvershoot`, `StepOutcome`, `QueueSampleSpace`, `stepMeasure`, `queueMeasure`,
  `queueFiltration`, `queueTimestamp`, `queueAge`, `queueOvershoot`, `queueStepCleared`,
  `queueStepGap`.
* Stability and strong stability (Definition 2.1): `IsStableProcess`, `IsQueueStable`,
  `IsStronglyStableProcess`, `IsQueueStronglyStable`,
  `IsStronglyStableProcess.tendsto_div_rpow`, `IsStronglyStableProcess.isStableProcess`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2011_10205

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Deterministic single-step oldest-packet priority selection and clearance -/

/-- Queue `i` has an available packet at step `t` when `ts i ≤ t`. -/
def isQueueActive {n : ℕ} (t : ℕ) (ts : Fin n → ℤ) (i : Fin n) : Prop := ts i ≤ (t : ℤ)
theorem isQueueActive_def {n : ℕ} :
    @isQueueActive n = fun (t : ℕ) (ts : Fin n → ℤ) (i : Fin n) ↦ ts i ≤ (t : ℤ) := by rfl
@[simp] theorem isQueueActive_iff {n : ℕ} {t : ℕ} {ts : Fin n → ℤ} {i : Fin n} :
    isQueueActive t ts i ↔ ts i ≤ (t : ℤ) := by rfl
instance instDecidableIsQueueActive {n : ℕ} (t : ℕ) (ts : Fin n → ℤ) (i : Fin n) :
    Decidable (isQueueActive t ts i) := decidable_of_iff (ts i ≤ (t : ℤ)) isQueueActive_iff.symm

/-- Finite set of active queues routing their oldest packet to server `j` at step `t`. -/
def activeSenders {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m) (j : Fin m) :
    Finset (Fin n) := Finset.univ.filter fun i ↦ ts i ≤ (t : ℤ) ∧ r i = j
theorem activeSenders_def {n m : ℕ} :
    @activeSenders n m = fun (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m) (j : Fin m) ↦
      Finset.univ.filter fun i ↦ ts i ≤ (t : ℤ) ∧ r i = j := by rfl
theorem activeSenders_apply {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m) (j : Fin m) :
    activeSenders t ts r j = Finset.univ.filter fun i ↦ ts i ≤ (t : ℤ) ∧ r i = j := by rfl
@[simp] theorem mem_activeSenders {n m : ℕ} {t : ℕ} {ts : Fin n → ℤ} {r : Fin n → Fin m}
    {j : Fin m} {i : Fin n} :
    i ∈ activeSenders t ts r j ↔ ts i ≤ (t : ℤ) ∧ r i = j := by simp [activeSenders_apply]

/-- Oldest-packet priority selection at server `j`, breaking ties via `ℤ ×ₗ Fin n`. -/
def selectedQueue {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m) (j : Fin m) :
    Option (Fin n) :=
  if h : (activeSenders t ts r j).Nonempty then
    some (ofLex (((activeSenders t ts r j).image fun i ↦ toLex (ts i, i)).min' (h.image _))).2
  else none

theorem selectedQueue_def {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m) (j : Fin m) :
    selectedQueue t ts r j =
      if h : (activeSenders t ts r j).Nonempty then
        some (ofLex (((activeSenders t ts r j).image fun i ↦ toLex (ts i, i)).min' (h.image _))).2
      else none := by rfl

@[simp] theorem selectedQueue_eq_none_iff {n m : ℕ} {t : ℕ} {ts : Fin n → ℤ} {r : Fin n → Fin m}
    {j : Fin m} : selectedQueue t ts r j = none ↔ activeSenders t ts r j = ∅ := by
  rw [selectedQueue_def]; split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private lemma lex_le_iff_ts {n : ℕ} (ts : Fin n → ℤ) (i k : Fin n) :
    toLex (ts i, i) ≤ toLex (ts k, k) ↔ ts i < ts k ∨ (ts i = ts k ∧ i ≤ k) := by
  rw [le_iff_lt_or_eq, Prod.Lex.lt_iff]
  simp only [ofLex_toLex, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (hlt | ⟨heq, hlt⟩) | ⟨heq, rfl⟩
    exacts [Or.inl hlt, Or.inr ⟨heq, hlt.le⟩, Or.inr ⟨heq, le_rfl⟩]
  · rcases h with hlt | ⟨heq, hle⟩
    · exact Or.inl (Or.inl hlt)
    · rcases lt_or_eq_of_le hle with hlt | rfl
      exacts [Or.inl (Or.inr ⟨heq, hlt⟩), Or.inr ⟨heq, rfl⟩]

theorem selectedQueue_mem_activeSenders {n m : ℕ} {t : ℕ} {ts : Fin n → ℤ} {r : Fin n → Fin m}
    {j : Fin m} {i : Fin n} (hsel : selectedQueue t ts r j = some i) :
    i ∈ activeSenders t ts r j ∧
      ∀ k ∈ activeSenders t ts r j, ts i < ts k ∨ (ts i = ts k ∧ i ≤ k) := by
  rw [selectedQueue_def] at hsel; split_ifs at hsel with h
  let img : Finset (ℤ ×ₗ Fin n) := (activeSenders t ts r j).image fun x ↦ toLex (ts x, x)
  have hi_eq : (ofLex (img.min' (h.image _))).2 = i := Option.some.inj hsel
  obtain ⟨x, hx_mem, hx_eq⟩ := Finset.mem_image.mp (Finset.min'_mem img (h.image _))
  have hxi : x = i :=
    (show (ofLex (img.min' (h.image _))).2 = x by rw [← hx_eq]; rfl).symm.trans hi_eq
  subst hxi; exact ⟨hx_mem, fun k hk ↦ (lex_le_iff_ts ts x k).mp
    (hx_eq ▸ Finset.min'_le img _ (Finset.mem_image_of_mem _ hk))⟩

theorem selectedQueue_eq_some_iff {n m : ℕ} {t : ℕ} {ts : Fin n → ℤ} {r : Fin n → Fin m}
    {j : Fin m} {i : Fin n} : selectedQueue t ts r j = some i ↔
      i ∈ activeSenders t ts r j ∧
        ∀ k ∈ activeSenders t ts r j, ts i < ts k ∨ (ts i = ts k ∧ i ≤ k) := by
  refine ⟨selectedQueue_mem_activeSenders, fun ⟨hi, hmin⟩ ↦ ?_⟩
  obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.mp
    (mt selectedQueue_eq_none_iff.mp (Finset.nonempty_iff_ne_empty.mp ⟨i, hi⟩))
  rcases selectedQueue_mem_activeSenders hi' with ⟨hi'_mem, hmin'⟩
  exact hi'.trans (congrArg some (Prod.mk.inj (congrArg ofLex
    (le_antisymm ((lex_le_iff_ts ts i' i).mpr (hmin' i hi))
      ((lex_le_iff_ts ts i i').mpr (hmin i' hi'_mem))))).2)

/-- Lower priority dominance: if every queue in `I` is active and strictly older than every active
queue outside `U ∪ I`, any server `j` avoided by `U` and hit by `I` selects a unique `i ∈ I`. -/
theorem existsUnique_selectedQueue_of_priority_dominance {n m : ℕ} {t : ℕ} {ts : Fin n → ℤ}
    {r : Fin n → Fin m} {U I : Finset (Fin n)} {j : Fin m}
    (hI_act : ∀ i ∈ I, ts i ≤ (t : ℤ))
    (hI_dom : ∀ i ∈ I, ∀ k ∉ U ∪ I, ts k ≤ (t : ℤ) → ts i < ts k)
    (hU_avoid : ∀ u ∈ U, r u ≠ j) (hI_hit : ∃ i ∈ I, r i = j) :
    ∃! i : Fin n, i ∈ I ∧ selectedQueue t ts r j = some i := by
  rcases hI_hit with ⟨i₀, hi₀I, hi₀r⟩
  have hi₀_mem : i₀ ∈ activeSenders t ts r j := mem_activeSenders.mpr ⟨hI_act i₀ hi₀I, hi₀r⟩
  have hne : activeSenders t ts r j ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨i₀, hi₀_mem⟩
  obtain ⟨i, hsel⟩ := Option.ne_none_iff_exists'.mp (mt selectedQueue_eq_none_iff.mp hne)
  rcases selectedQueue_mem_activeSenders hsel with ⟨hi_act_mem, hi_min⟩
  rcases mem_activeSenders.mp hi_act_mem with ⟨hi_ts, hi_r⟩
  have hi_le_i₀ : ts i ≤ ts i₀ := by rcases hi_min i₀ hi₀_mem with hlt | ⟨heq, _⟩ <;> omega
  have hi_mem_I : i ∈ I := by
    by_contra hi_not_I
    have hi_not_UI : i ∉ U ∪ I :=
      Finset.notMem_union.mpr ⟨fun hiU ↦ hU_avoid i hiU hi_r, hi_not_I⟩
    have hlt := hI_dom i₀ hi₀I i hi_not_UI hi_ts; omega
  exact ⟨i, ⟨hi_mem_I, hsel⟩, fun i' ⟨_, hsel'⟩ ↦ Option.some.inj (hsel'.symm.trans hsel)⟩

/-- Upper priority separation: if every `u ∈ U` is active and strictly older than every `s ∈ S`,
then `selectedQueue t ts r j = some i` with `i ∈ S` implies `(∀ u ∈ U, r u ≠ j) ∧ r i = j`. -/
theorem avoid_and_route_of_selectedQueue_mem {n m : ℕ} {t : ℕ} {ts : Fin n → ℤ}
    {r : Fin n → Fin m} {U S : Finset (Fin n)} {j : Fin m} {i : Fin n}
    (hU_act : ∀ u ∈ U, ts u ≤ (t : ℤ)) (hUS_sep : ∀ u ∈ U, ∀ s ∈ S, ts u < ts s)
    (hiS : i ∈ S) (hsel : selectedQueue t ts r j = some i) :
    (∀ u ∈ U, r u ≠ j) ∧ r i = j := by
  rcases selectedQueue_mem_activeSenders hsel with ⟨hi_mem, hi_min⟩
  rcases mem_activeSenders.mp hi_mem with ⟨_, hi_r⟩
  refine ⟨fun u huU hur ↦ ?_, hi_r⟩
  have hu_mem : u ∈ activeSenders t ts r j := mem_activeSenders.mpr ⟨hU_act u huU, hur⟩
  have hlt : ts u < ts i := hUS_sep u huU i hiS
  rcases hi_min u hu_mem with hlt' | ⟨heq, _⟩ <;> omega

/-- Indicator (`0` or `1` in `ℝ`) that queue `i` clears its oldest packet at step `t`. -/
noncomputable def stepCleared {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m)
    (coin : Fin m → Bool) (i : Fin n) : ℝ :=
  if coin (r i) = true ∧ selectedQueue t ts r (r i) = some i then 1 else 0
theorem stepCleared_def {n m : ℕ} : @stepCleared n m = fun t ts r coin i ↦
    if coin (r i) = true ∧ selectedQueue t ts r (r i) = some i then 1 else 0 := by rfl
theorem stepCleared_apply {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m)
    (coin : Fin m → Bool) (i : Fin n) : stepCleared t ts r coin i =
      if coin (r i) = true ∧ selectedQueue t ts r (r i) = some i then 1 else 0 := by rfl
@[simp] theorem stepCleared_eq_one_iff {n m : ℕ} {t : ℕ} {ts : Fin n → ℤ} {r : Fin n → Fin m}
    {coin : Fin m → Bool} {i : Fin n} :
    stepCleared t ts r coin i = 1 ↔ coin (r i) = true ∧ selectedQueue t ts r (r i) = some i := by
  rw [stepCleared_apply]; split_ifs with h <;> simp [h]
@[simp] theorem stepCleared_eq_zero_iff {n m : ℕ} {t : ℕ} {ts : Fin n → ℤ} {r : Fin n → Fin m}
    {coin : Fin m → Bool} {i : Fin n} :
    stepCleared t ts r coin i = 0 ↔ ¬(coin (r i) = true ∧ selectedQueue t ts r (r i) = some i) := by
  rw [stepCleared_apply]; split_ifs with h <;> simp [h]
theorem stepCleared_eq_zero_or_one {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m)
    (coin : Fin m → Bool) (i : Fin n) :
    stepCleared t ts r coin i = 0 ∨ stepCleared t ts r coin i = 1 := by
  rw [stepCleared_apply]; split_ifs <;> simp
theorem stepCleared_nonneg {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m)
    (coin : Fin m → Bool) (i : Fin n) : 0 ≤ stepCleared t ts r coin i := by
  rcases stepCleared_eq_zero_or_one t ts r coin i with h | h <;> linarith
theorem stepCleared_le_one {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m)
    (coin : Fin m → Bool) (i : Fin n) : stepCleared t ts r coin i ≤ 1 := by
  rcases stepCleared_eq_zero_or_one t ts r coin i with h | h <;> linarith
theorem stepCleared_mem_Icc {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m)
    (coin : Fin m → Bool) (i : Fin n) : stepCleared t ts r coin i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨stepCleared_nonneg t ts r coin i, stepCleared_le_one t ts r coin i⟩
theorem stepCleared_eq_zero_of_gt {n m : ℕ} {t : ℕ} {ts : Fin n → ℤ} {r : Fin n → Fin m}
    {coin : Fin m → Bool} {i : Fin n} (hgt : (t : ℤ) < ts i) : stepCleared t ts r coin i = 0 := by
  rw [stepCleared_eq_zero_iff]; rintro ⟨_, hsel⟩
  have hle := (mem_activeSenders.mp (selectedQueue_mem_activeSenders hsel).1).1; omega

/-- Fiberwise server identity for packets cleared by `K` in one step. -/
theorem sum_stepCleared_eq_sum_servers {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m)
    (coin : Fin m → Bool) (K : Finset (Fin n)) :
    ∑ i ∈ K, stepCleared t ts r coin i =
      ∑ j : Fin m,
        if coin j = true ∧ ∃ i ∈ K, selectedQueue t ts r j = some i then (1 : ℝ) else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := r) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : coin j = true ∧ ∃ i ∈ K, selectedQueue t ts r j = some i
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
    rcases h with ⟨hcoin, i₀, hi₀K, hsel₀⟩
    have hi₀r : r i₀ = j := (mem_activeSenders.mp (selectedQueue_mem_activeSenders hsel₀).1).2
    rw [Finset.sum_eq_single i₀]
    · exact stepCleared_eq_one_iff.mpr ⟨hi₀r.symm ▸ hcoin, hi₀r.symm ▸ hsel₀⟩
    · intro i hi hne; rcases Finset.mem_filter.mp hi with ⟨_, hir⟩
      rw [stepCleared_eq_zero_iff]; rintro ⟨_, hsel⟩
      rw [hir, hsel₀] at hsel; exact hne (Option.some.inj hsel).symm
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨hi₀K, hi₀r⟩) hnot
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases Finset.mem_filter.mp hi with ⟨hiK, hir⟩
    exact stepCleared_eq_zero_iff.mpr fun ⟨hcoin, hsel⟩ ↦ h ⟨hir ▸ hcoin, i, hiK, hir ▸ hsel⟩

theorem sum_stepCleared_le_card_image {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m)
    (coin : Fin m → Bool) (K : Finset (Fin n)) :
    ∑ i ∈ K, stepCleared t ts r coin i ≤ ((K.image r).card : ℝ) := by
  rw [sum_stepCleared_eq_sum_servers]
  have hsub : ∑ j : Fin m,
      (if coin j = true ∧ ∃ i ∈ K, selectedQueue t ts r j = some i then (1 : ℝ) else 0) =
      ∑ j ∈ K.image r,
        (if coin j = true ∧ ∃ i ∈ K, selectedQueue t ts r j = some i then (1 : ℝ) else 0) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
    rw [ite_eq_right_iff]; rintro ⟨_, i, hiK, hsel⟩
    have hir : r i = j := (mem_activeSenders.mp (selectedQueue_mem_activeSenders hsel).1).2
    exact absurd (hir ▸ Finset.mem_image_of_mem r hiK) hj_not
  rw [hsub]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ ?_).trans_eq (by simp)
  split_ifs <;> norm_num

theorem sum_stepCleared_le_min_card {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m)
    (coin : Fin m → Bool) (K : Finset (Fin n)) :
    ∑ i ∈ K, stepCleared t ts r coin i ≤ (min K.card m : ℕ) :=
  (sum_stepCleared_le_card_image t ts r coin K).trans
    (Nat.cast_le.mpr (le_min Finset.card_image_le
      ((K.image r).card_le_univ.trans_eq (Fintype.card_fin m))))

theorem sum_univ_stepCleared_le_min {n m : ℕ} (t : ℕ) (ts : Fin n → ℤ) (r : Fin n → Fin m)
    (coin : Fin m → Bool) : ∑ i : Fin n, stepCleared t ts r coin i ≤ (min n m : ℕ) := by
  have h := sum_stepCleared_le_min_card t ts r coin Finset.univ
  rwa [Finset.card_univ, Fintype.card_fin] at h

theorem sum_server_indicator_le_sum_stepCleared {n m : ℕ} {t : ℕ} {ts : Fin n → ℤ}
    (r : Fin n → Fin m) (coin : Fin m → Bool) {U I : Finset (Fin n)}
    (hI_act : ∀ i ∈ I, ts i ≤ (t : ℤ))
    (hI_dom : ∀ i ∈ I, ∀ k ∉ U ∪ I, ts k ≤ (t : ℤ) → ts i < ts k) :
    ∑ j : Fin m,
        (if coin j = true ∧ (∀ u ∈ U, r u ≠ j) ∧ (∃ i ∈ I, r i = j) then (1 : ℝ) else 0) ≤
      ∑ i ∈ I, stepCleared t ts r coin i := by
  rw [sum_stepCleared_eq_sum_servers]; refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · rcases h1 with ⟨hcoin, hU, hI⟩
    obtain ⟨i, ⟨hiI, hsel⟩, _⟩ :=
      existsUnique_selectedQueue_of_priority_dominance hI_act hI_dom hU hI
    exact absurd ⟨hcoin, i, hiI, hsel⟩ h2
  · exact zero_le_one
  · exact le_rfl

theorem sum_stepCleared_le_sum_server_indicator {n m : ℕ} {t : ℕ} {ts : Fin n → ℤ}
    (r : Fin n → Fin m) (coin : Fin m → Bool) {U S : Finset (Fin n)}
    (hU_act : ∀ u ∈ U, ts u ≤ (t : ℤ)) (hUS_sep : ∀ u ∈ U, ∀ s ∈ S, ts u < ts s) :
    ∑ i ∈ S, stepCleared t ts r coin i ≤
      ∑ j : Fin m,
        (if coin j = true ∧ (∀ u ∈ U, r u ≠ j) ∧ (∃ i ∈ S, r i = j) then (1 : ℝ) else 0) := by
  rw [sum_stepCleared_eq_sum_servers]; refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · rcases h1 with ⟨hcoin, i, hiS, hsel⟩
    rcases avoid_and_route_of_selectedQueue_mem hU_act hUS_sep hiS hsel with ⟨hU, hir⟩
    exact absurd ⟨hcoin, hU, i, hiS, hir⟩ h2
  · exact zero_le_one
  · exact le_rfl

/-! ### Multi-step deferred-decisions timestamp, age, and overshoot trajectories -/

section Trajectories
variable {n m : ℕ} {Ω : Type*} (init : Fin n → ℤ)
  (route : ℕ → Ω → Fin n → Fin m) (coin : ℕ → Ω → Fin m → Bool) (gap : ℕ → Ω → Fin n → ℕ)

/-- General deferred-decisions timestamp trajectory driven by `init`, `route`, `coin`, and `gap`. -/
noncomputable def evalTimestamp : ℕ → Ω → Fin n → ℤ
  | 0, _, i => init i
  | t + 1, ω, i =>
      if stepCleared t (evalTimestamp t ω) (route t ω) (coin t ω) i = 1 then
        evalTimestamp t ω i + (gap t ω i : ℤ)
      else evalTimestamp t ω i
@[simp] theorem evalTimestamp_zero (ω : Ω) (i : Fin n) :
    evalTimestamp init route coin gap 0 ω i = init i := by rfl
theorem evalTimestamp_succ (t : ℕ) (ω : Ω) (i : Fin n) :
    evalTimestamp init route coin gap (t + 1) ω i =
      if stepCleared t (evalTimestamp init route coin gap t ω) (route t ω) (coin t ω) i = 1 then
        evalTimestamp init route coin gap t ω i + (gap t ω i : ℤ)
      else evalTimestamp init route coin gap t ω i := by rfl

theorem evalTimestamp_cast_succ (t : ℕ) (ω : Ω) (i : Fin n) :
    (evalTimestamp init route coin gap (t + 1) ω i : ℝ) =
      (evalTimestamp init route coin gap t ω i : ℝ) +
        stepCleared t (evalTimestamp init route coin gap t ω) (route t ω) (coin t ω) i *
          (gap t ω i : ℝ) := by
  rw [evalTimestamp_succ]
  rcases stepCleared_eq_zero_or_one t (evalTimestamp init route coin gap t ω)
    (route t ω) (coin t ω) i with h0 | h1
  · rw [h0, ite_eq_right_iff.mpr (by norm_num), zero_mul, add_zero]
  · rw [h1, ite_eq_left_iff.mpr (by norm_num), one_mul, Int.cast_add, Int.cast_natCast]

theorem evalTimestamp_le_succ (t : ℕ) (ω : Ω) (i : Fin n) :
    evalTimestamp init route coin gap t ω i ≤ evalTimestamp init route coin gap (t + 1) ω i := by
  rw [evalTimestamp_succ]; split_ifs <;> omega
theorem evalTimestamp_mono {s t : ℕ} (hst : s ≤ t) (ω : Ω) (i : Fin n) :
    evalTimestamp init route coin gap s ω i ≤ evalTimestamp init route coin gap t ω i :=
  Nat.le_induction le_rfl
    (fun k _ ih ↦ ih.trans (evalTimestamp_le_succ init route coin gap k ω i)) t hst

theorem evalTimestamp_add_sub (t w : ℕ) (ω : Ω) (i : Fin n) :
    (evalTimestamp init route coin gap (t + w) ω i : ℝ) -
        (evalTimestamp init route coin gap t ω i : ℝ) =
      ∑ k ∈ Finset.range w,
        stepCleared (t + k) (evalTimestamp init route coin gap (t + k) ω)
          (route (t + k) ω) (coin (t + k) ω) i * (gap (t + k) ω i : ℝ) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, ← ih, ← add_assoc,
      evalTimestamp_cast_succ init route coin gap (t + w) ω i]; ring

/-- Age `max 0 (t - T̃^i_t)` of the oldest unprocessed packet of queue `i` at step `t`. -/
noncomputable def evalAge (t : ℕ) (ω : Ω) (i : Fin n) : ℝ :=
  max 0 ((t : ℝ) - (evalTimestamp init route coin gap t ω i : ℝ))
theorem evalAge_def (t : ℕ) (ω : Ω) (i : Fin n) : evalAge init route coin gap t ω i =
    max 0 ((t : ℝ) - (evalTimestamp init route coin gap t ω i : ℝ)) := by rfl
@[simp] theorem evalAge_zero_zero (ω : Ω) (i : Fin n) :
    evalAge 0 route coin gap 0 ω i = 0 := by simp [evalAge_def]
theorem evalAge_nonneg (t : ℕ) (ω : Ω) (i : Fin n) : 0 ≤ evalAge init route coin gap t ω i := by
  rw [evalAge_def]; exact le_max_left 0 _
theorem evalAge_eq_sub_of_le {t : ℕ} {ω : Ω} {i : Fin n}
    (hle : evalTimestamp init route coin gap t ω i ≤ (t : ℤ)) :
    evalAge init route coin gap t ω i =
      (t : ℝ) - (evalTimestamp init route coin gap t ω i : ℝ) := by
  rw [evalAge_def]; exact max_eq_right (sub_nonneg.mpr (by exact_mod_cast hle))

theorem evalTimestamp_lt_of_evalAge_pos {t : ℕ} {ω : Ω} {i : Fin n}
    (hpos : 0 < evalAge init route coin gap t ω i) :
    evalTimestamp init route coin gap t ω i < (t : ℤ) := by
  rw [evalAge_def] at hpos
  rcases lt_max_iff.mp hpos with h | h
  · exact absurd h (lt_irrefl 0)
  · exact_mod_cast sub_pos.mp h

theorem evalAge_succ_le (t : ℕ) (ω : Ω) (i : Fin n) :
    evalAge init route coin gap (t + 1) ω i ≤ evalAge init route coin gap t ω i + 1 := by
  rw [evalAge_def, evalAge_def]
  have hts : (evalTimestamp init route coin gap t ω i : ℝ) ≤
      (evalTimestamp init route coin gap (t + 1) ω i : ℝ) := by
    exact_mod_cast evalTimestamp_le_succ init route coin gap t ω i
  have h0 := le_max_left (0 : ℝ) ((t : ℝ) - (evalTimestamp init route coin gap t ω i : ℝ))
  have h1 := le_max_right (0 : ℝ) ((t : ℝ) - (evalTimestamp init route coin gap t ω i : ℝ))
  refine max_le (by linarith) ?_; push_cast; linarith

theorem evalAge_add_le (t w : ℕ) (ω : Ω) (i : Fin n) :
    evalAge init route coin gap (t + w) ω i ≤ evalAge init route coin gap t ω i + (w : ℝ) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [← add_assoc, Nat.cast_add, Nat.cast_one]
    linarith [evalAge_succ_le init route coin gap (t + w) ω i]

theorem abs_evalAge_succ_sub_le (t : ℕ) (ω : Ω) (i : Fin n) :
    |evalAge init route coin gap (t + 1) ω i - evalAge init route coin gap t ω i| ≤
      max 1 (gap t ω i : ℝ) := by
  rw [evalAge_def, evalAge_def, max_comm 0,
    max_comm 0 ((t : ℝ) - (evalTimestamp init route coin gap t ω i : ℝ))]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rw [evalTimestamp_cast_succ, Nat.cast_add, Nat.cast_one]
  rcases stepCleared_eq_zero_or_one t (evalTimestamp init route coin gap t ω)
    (route t ω) (coin t ω) i with h0 | h1
  · rw [h0]
    have heq : (t : ℝ) + 1 - ((evalTimestamp init route coin gap t ω i : ℝ) +
        0 * (gap t ω i : ℝ)) - ((t : ℝ) - (evalTimestamp init route coin gap t ω i : ℝ)) = 1 := by
      ring
    rw [heq, abs_one]; exact le_max_left 1 _
  · rw [h1]
    have heq : (t : ℝ) + 1 - ((evalTimestamp init route coin gap t ω i : ℝ) +
        1 * (gap t ω i : ℝ)) - ((t : ℝ) - (evalTimestamp init route coin gap t ω i : ℝ)) =
        1 - (gap t ω i : ℝ) := by ring
    rw [heq, abs_le]; have hg : 0 ≤ (gap t ω i : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith [le_max_right (1 : ℝ) (gap t ω i : ℝ)],
      by linarith [le_max_left (1 : ℝ) (gap t ω i : ℝ)]⟩

/-- Future-arrival overshoot `max 0 (T̃^i_t - t)` at step `t`. -/
noncomputable def evalOvershoot (t : ℕ) (ω : Ω) (i : Fin n) : ℝ :=
  max 0 ((evalTimestamp init route coin gap t ω i : ℝ) - (t : ℝ))
theorem evalOvershoot_def (t : ℕ) (ω : Ω) (i : Fin n) : evalOvershoot init route coin gap t ω i =
    max 0 ((evalTimestamp init route coin gap t ω i : ℝ) - (t : ℝ)) := by rfl
@[simp] theorem evalOvershoot_zero_zero (ω : Ω) (i : Fin n) :
    evalOvershoot 0 route coin gap 0 ω i = 0 := by simp [evalOvershoot_def]
theorem evalOvershoot_nonneg (t : ℕ) (ω : Ω) (i : Fin n) :
    0 ≤ evalOvershoot init route coin gap t ω i := by rw [evalOvershoot_def]; exact le_max_left 0 _

theorem sub_evalTimestamp_eq_evalAge_sub_evalOvershoot (t : ℕ) (ω : Ω) (i : Fin n) :
    (t : ℝ) - (evalTimestamp init route coin gap t ω i : ℝ) =
      evalAge init route coin gap t ω i - evalOvershoot init route coin gap t ω i := by
  rw [evalAge_def, evalOvershoot_def]
  cases le_total 0 ((t : ℝ) - (evalTimestamp init route coin gap t ω i : ℝ)) with
  | inl h => rw [max_eq_right h, max_eq_left (by linarith)]; ring
  | inr h => rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem evalAge_add_sub (t w : ℕ) (ω : Ω) (i : Fin n) :
    evalAge init route coin gap (t + w) ω i - evalAge init route coin gap t ω i =
      (w : ℝ) -
        (∑ k ∈ Finset.range w,
          stepCleared (t + k) (evalTimestamp init route coin gap (t + k) ω)
            (route (t + k) ω) (coin (t + k) ω) i * (gap (t + k) ω i : ℝ)) +
        (evalOvershoot init route coin gap (t + w) ω i -
          evalOvershoot init route coin gap t ω i) := by
  have h1 := sub_evalTimestamp_eq_evalAge_sub_evalOvershoot init route coin gap t ω i
  have h2 := sub_evalTimestamp_eq_evalAge_sub_evalOvershoot init route coin gap (t + w) ω i
  have h3 := evalTimestamp_add_sub init route coin gap t w ω i
  push_cast at h2; linarith

theorem evalOvershoot_succ_of_one_le {t : ℕ} {ω : Ω} {i : Fin n}
    (hle : 1 ≤ evalOvershoot init route coin gap t ω i) :
    evalOvershoot init route coin gap (t + 1) ω i =
      evalOvershoot init route coin gap t ω i - 1 := by
  rw [evalOvershoot_def] at hle ⊢
  have hdiff : 1 ≤ (evalTimestamp init route coin gap t ω i : ℝ) - (t : ℝ) := by
    rcases le_max_iff.mp hle with h | h; · norm_num at h
    · exact h
  have hgt : (t : ℤ) < evalTimestamp init route coin gap t ω i := by
    exact_mod_cast (by linarith : (t : ℝ) < (evalTimestamp init route coin gap t ω i : ℝ))
  have h0 := stepCleared_eq_zero_of_gt (r := route t ω) (coin := coin t ω) hgt
  rw [evalTimestamp_succ, h0, ite_eq_right_iff.mpr (by norm_num), evalOvershoot_def,
    Nat.cast_add, Nat.cast_one, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

theorem evalOvershoot_succ_le_of_lt_one {t : ℕ} {ω : Ω} {i : Fin n}
    (hlt : evalOvershoot init route coin gap t ω i < 1) :
    evalOvershoot init route coin gap (t + 1) ω i ≤ (gap t ω i : ℝ) := by
  rw [evalOvershoot_def] at hlt
  have hdiff_lt : (evalTimestamp init route coin gap t ω i : ℝ) - (t : ℝ) < 1 :=
    (le_max_right 0 _).trans_lt hlt
  have hts_le : evalTimestamp init route coin gap t ω i ≤ (t : ℤ) := by
    have hlt_z : evalTimestamp init route coin gap t ω i < (t : ℤ) + 1 := by
      exact_mod_cast (by linarith : (evalTimestamp init route coin gap t ω i : ℝ) < (t : ℝ) + 1)
    omega
  rw [evalOvershoot_def, evalTimestamp_cast_succ, Nat.cast_add, Nat.cast_one]
  have hg : 0 ≤ (gap t ω i : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_of_le_one_left hg
    (stepCleared_le_one t (evalTimestamp init route coin gap t ω) (route t ω) (coin t ω) i)
  have hts_r : (evalTimestamp init route coin gap t ω i : ℝ) ≤ (t : ℝ) := by exact_mod_cast hts_le
  exact max_le hg (by linarith)

theorem abs_evalOvershoot_succ_sub_le (t : ℕ) (ω : Ω) (i : Fin n) :
    |evalOvershoot init route coin gap (t + 1) ω i -
        evalOvershoot init route coin gap t ω i| ≤ max 1 (gap t ω i : ℝ) := by
  by_cases h : 1 ≤ evalOvershoot init route coin gap t ω i
  · rw [evalOvershoot_succ_of_one_le init route coin gap h]
    have heq : evalOvershoot init route coin gap t ω i - 1 -
        evalOvershoot init route coin gap t ω i = -1 := by ring
    rw [heq, abs_neg, abs_one]; exact le_max_left 1 _
  · push Not at h
    have h0 := evalOvershoot_nonneg init route coin gap t ω i
    have h1 := evalOvershoot_nonneg init route coin gap (t + 1) ω i
    have h2 := evalOvershoot_succ_le_of_lt_one init route coin gap h
    rw [abs_le]
    exact ⟨by linarith [le_max_left (1 : ℝ) (gap t ω i : ℝ)],
      by linarith [le_max_right (1 : ℝ) (gap t ω i : ℝ)]⟩

end Trajectories

/-! ### Canonical stationary probability space and natural filtration -/

/-- Single-step outcome tuple `(routing, serverCoins, arrivalGaps)` on discrete countable types. -/
abbrev StepOutcome (n m : ℕ) : Type := (Fin n → Fin m) × (Fin m → Bool) × (Fin n → ℕ)

/-- Infinite-horizon sample space of step outcomes indexed by `ℕ`. -/
abbrev QueueSampleSpace (n m : ℕ) : Type := ℕ → StepOutcome n m

private lemma sum_ofReal_strategy_weights {n m : ℕ} (p : StrategyProfile n m) (i : Fin n) :
    ∑ j : Fin m, ENNReal.ofReal ((p i).weights j) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ strategy_nonneg p i j),
    strategy_sum_eq_one p i, ENNReal.ofReal_one]

/-- Categorical probability mass function on `Fin m` induced by queue `i`'s simplex strategy. -/
noncomputable def routePMF {n m : ℕ} (p : StrategyProfile n m) (i : Fin n) : PMF (Fin m) :=
  PMF.ofFintype (fun j : Fin m ↦ ENNReal.ofReal ((p i).weights j)) (sum_ofReal_strategy_weights p i)

theorem routePMF_apply {n m : ℕ} (p : StrategyProfile n m) (i : Fin n) (j : Fin m) :
    routePMF p i j = ENNReal.ofReal ((p i).weights j) := PMF.ofFintype_apply _ j

/-- Product routing measure across all `n` queues in a single round under strategy profile `p`. -/
noncomputable def routeMeasure {n m : ℕ} (p : StrategyProfile n m) : Measure (Fin n → Fin m) :=
  Measure.pi fun i : Fin n ↦ (routePMF p i).toMeasure
theorem routeMeasure_def {n m : ℕ} (p : StrategyProfile n m) :
    routeMeasure p = Measure.pi fun i : Fin n ↦ (routePMF p i).toMeasure := by rfl
instance instIsProbabilityMeasureRouteMeasure {n m : ℕ} (p : StrategyProfile n m) :
    IsProbabilityMeasure (routeMeasure p) := by rw [routeMeasure_def]; infer_instance

/-- Product server-success coin measure across all `m` servers in a single round. -/
noncomputable def coinMeasure {m : ℕ} (μ : Fin m → ℝ) : Measure (Fin m → Bool) :=
  Measure.pi fun j : Fin m ↦ bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (μ j))
theorem coinMeasure_def {m : ℕ} (μ : Fin m → ℝ) : coinMeasure μ =
    Measure.pi fun j : Fin m ↦ bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (μ j)) := by
  rfl
instance instIsProbabilityMeasureCoinMeasure {m : ℕ} (μ : Fin m → ℝ) :
    IsProbabilityMeasure (coinMeasure μ) := by rw [coinMeasure_def]; infer_instance

/-- Product shifted-geometric arrival-gap measure across all `n` queues in a single round. -/
noncomputable def gapMeasure {n : ℕ} (lam : Fin n → ℝ) : Measure (Fin n → ℕ) :=
  Measure.pi fun i : Fin n ↦ shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam i))
theorem gapMeasure_def {n : ℕ} (lam : Fin n → ℝ) : gapMeasure lam =
    Measure.pi fun i : Fin n ↦ shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam i)) := by
  rfl
instance instIsProbabilityMeasureGapMeasure {n : ℕ} (lam : Fin n → ℝ) :
    IsProbabilityMeasure (gapMeasure lam) := by rw [gapMeasure_def]; infer_instance

/-- Single-step product measure on `StepOutcome n m` under `(p, μ, lam)`. -/
noncomputable def stepMeasure {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) : Measure (StepOutcome n m) :=
  (routeMeasure p).prod ((coinMeasure μ).prod (gapMeasure lam))
theorem stepMeasure_def {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    stepMeasure p μ lam = (routeMeasure p).prod ((coinMeasure μ).prod (gapMeasure lam)) := by rfl
instance instIsProbabilityMeasureStepMeasure {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    IsProbabilityMeasure (stepMeasure p μ lam) := by rw [stepMeasure_def]; infer_instance

/-- Canonical infinite-horizon product probability measure on `QueueSampleSpace n m`. -/
noncomputable def queueMeasure {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) : Measure (QueueSampleSpace n m) :=
  Measure.infinitePi fun _ : ℕ ↦ stepMeasure p μ lam
theorem queueMeasure_def {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    queueMeasure p μ lam = Measure.infinitePi fun _ : ℕ ↦ stepMeasure p μ lam := by rfl
instance instIsProbabilityMeasureQueueMeasure {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    IsProbabilityMeasure (queueMeasure p μ lam) := by rw [queueMeasure_def]; infer_instance

/-- Prefix history `(ω 0, ..., ω (t - 1))` of the first `t` steps on `QueueSampleSpace n m`. -/
def queueHistory {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) : Fin t → StepOutcome n m :=
  fun s ↦ ω s.1
theorem queueHistory_def {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) :
    queueHistory t ω = fun s : Fin t ↦ ω s.1 := by rfl
@[simp] theorem queueHistory_apply {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (s : Fin t) :
    queueHistory t ω s = ω s.1 := by rfl
private lemma measurable_queueHistory {n m : ℕ} (t : ℕ) : Measurable (@queueHistory n m t) := by
  rw [show @queueHistory n m t = fun ω (s : Fin t) ↦ ω s.1 from rfl]; fun_prop

/-- Natural filtration on `QueueSampleSpace n m` generated at step `t` by `queueHistory t`. -/
def queueFiltration (n m : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (QueueSampleSpace n m)) where
  seq t := MeasurableSpace.comap (queueHistory t) inferInstance
  mono' s t hst := by
    dsimp only
    have hcomp : (@queueHistory n m s) =
        (fun (h : Fin t → StepOutcome n m) (k : Fin s) ↦ h (Fin.castLE hst k)) ∘
          (@queueHistory n m t) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))
  le' t := (measurable_queueHistory t).comap_le

theorem queueFiltration_apply (n m t : ℕ) :
    queueFiltration n m t = MeasurableSpace.comap (queueHistory t) inferInstance := by rfl

@[simp] theorem queueFiltration_zero (n m : ℕ) : queueFiltration n m 0 = ⊥ := by
  rw [queueFiltration_apply]; ext s
  simp only [MeasurableSpace.measurableSet_bot_iff, MeasurableSpace.measurableSet_comap]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, _, rfl⟩
    by_cases h : (fun x : Fin 0 ↦ x.elim0) ∈ A
    · exact Or.inr (eq_univ_of_forall fun ω ↦ by
        have heq : queueHistory 0 ω = fun x : Fin 0 ↦ x.elim0 := funext fun x ↦ x.elim0
        exact Set.mem_preimage.mpr (heq ▸ h))
    · exact Or.inl (eq_empty_of_forall_notMem fun ω hω ↦ h (by
        have heq : queueHistory 0 ω = fun x : Fin 0 ↦ x.elim0 := funext fun x ↦ x.elim0
        exact heq ▸ Set.mem_preimage.mp hω))
  · rintro (rfl | rfl)
    · exact ⟨∅, MeasurableSet.empty, rfl⟩
    · exact ⟨Set.univ, MeasurableSet.univ, rfl⟩

theorem measurableSet_queueFiltration_of_eq_on_history {n m t : ℕ}
    {E : Set (QueueSampleSpace n m)}
    (hE : ∀ ⦃ω₁ ω₂ : QueueSampleSpace n m⦄,
      queueHistory t ω₁ = queueHistory t ω₂ → (ω₁ ∈ E ↔ ω₂ ∈ E)) :
    MeasurableSet[queueFiltration n m t] E := by
  rw [queueFiltration_apply, MeasurableSpace.measurableSet_comap]
  refine ⟨{h | ∃ ω ∈ E, queueHistory t ω = h}, DiscreteMeasurableSpace.forall_measurableSet _, ?_⟩
  ext ω; simp only [Set.mem_preimage, mem_ofPred]
  exact ⟨fun ⟨ω', hω'E, h_eq⟩ ↦ (hE h_eq).mp hω'E, fun hωE ↦ ⟨ω, hωE, rfl⟩⟩

private lemma stronglyMeasurable_of_factors_queueHistory {n m t : ℕ} {β : Type*}
    [MeasurableSpace β] [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [SecondCountableTopology β] [OpensMeasurableSpace β]
    {f : QueueSampleSpace n m → β} {g : (Fin t → StepOutcome n m) → β}
    (hfg : ∀ ω, f ω = g (queueHistory t ω)) :
    StronglyMeasurable[queueFiltration n m t] f := by
  rw [funext hfg, queueFiltration_apply]
  exact (Measurable.of_discrete.comp (comap_measurable (queueHistory t))).stronglyMeasurable

/-- Step-`t` routing vector on `QueueSampleSpace n m`. -/
def queueRoute {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) : Fin n → Fin m := (ω t).1
@[simp] theorem queueRoute_apply {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) :
    queueRoute t ω = (ω t).1 := by rfl

/-- Step-`t` server coin vector on `QueueSampleSpace n m`. -/
def queueCoin {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) : Fin m → Bool := (ω t).2.1
@[simp] theorem queueCoin_apply {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) :
    queueCoin t ω = (ω t).2.1 := by rfl

/-- Step-`t` arrival gap random variable for queue `i` on `QueueSampleSpace n m`. -/
def queueStepGap {n m : ℕ} (t : ℕ) (i : Fin n) (ω : QueueSampleSpace n m) : ℕ := (ω t).2.2 i
theorem queueStepGap_def {n m : ℕ} (t : ℕ) (i : Fin n) :
    @queueStepGap n m t i = fun ω ↦ (ω t).2.2 i := by rfl
@[simp] theorem queueStepGap_apply {n m : ℕ} (t : ℕ) (i : Fin n) (ω : QueueSampleSpace n m) :
    queueStepGap t i ω = (ω t).2.2 i := by rfl

private abbrev qGap {n m : ℕ} (s : ℕ) (ω : QueueSampleSpace n m) (k : Fin n) : ℕ :=
  queueStepGap s k ω

/-- Canonical timestamp process starting from `0` at `t = 0` on `QueueSampleSpace n m`. -/
noncomputable def queueTimestamp {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) : ℤ :=
  evalTimestamp 0 queueRoute queueCoin qGap t ω i
theorem queueTimestamp_def {n m : ℕ} :
    @queueTimestamp n m =
      evalTimestamp 0 queueRoute queueCoin (fun s ω' k ↦ queueStepGap s k ω') := by rfl
@[simp] theorem queueTimestamp_zero {n m : ℕ} (ω : QueueSampleSpace n m) (i : Fin n) :
    queueTimestamp 0 ω i = 0 := by rfl

/-- Canonical step-`t` clearance indicator for queue `i` on `QueueSampleSpace n m`. -/
noncomputable def queueStepCleared {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) : ℝ :=
  stepCleared t (queueTimestamp t ω) (queueRoute t ω) (queueCoin t ω) i
theorem queueStepCleared_def {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    queueStepCleared t ω i =
      stepCleared t (queueTimestamp t ω) (queueRoute t ω) (queueCoin t ω) i := by rfl
theorem queueStepCleared_mem_Icc {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    queueStepCleared t ω i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [queueStepCleared_def]; exact stepCleared_mem_Icc _ _ _ _ _
theorem queueStepCleared_nonneg {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    0 ≤ queueStepCleared t ω i := (queueStepCleared_mem_Icc t ω i).1
theorem queueStepCleared_le_one {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    queueStepCleared t ω i ≤ 1 := (queueStepCleared_mem_Icc t ω i).2

theorem queueTimestamp_succ {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    queueTimestamp (t + 1) ω i =
      if queueStepCleared t ω i = 1 then queueTimestamp t ω i + (queueStepGap t i ω : ℤ)
      else queueTimestamp t ω i := by
  rw [queueTimestamp_def, evalTimestamp_succ, ← queueTimestamp_def, ← queueStepCleared_def]

theorem queueTimestamp_add_sub {n m : ℕ} (t w : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    (queueTimestamp (t + w) ω i : ℝ) - (queueTimestamp t ω i : ℝ) =
      ∑ k ∈ Finset.range w, queueStepCleared (t + k) ω i * (queueStepGap (t + k) i ω : ℝ) := by
  simpa only [← queueTimestamp_def, ← queueStepCleared_def] using
    evalTimestamp_add_sub 0 queueRoute queueCoin qGap t w ω i

/-- Canonical packet age process `max 0 (t - queueTimestamp t ω i)` on `QueueSampleSpace n m`. -/
noncomputable def queueAge {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) : ℝ :=
  evalAge 0 queueRoute queueCoin qGap t ω i
theorem queueAge_def {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    queueAge t ω i = max 0 ((t : ℝ) - (queueTimestamp t ω i : ℝ)) := by rfl
@[simp] theorem queueAge_zero {n m : ℕ} (ω : QueueSampleSpace n m) (i : Fin n) :
    queueAge 0 ω i = 0 := by simp [queueAge_def]
theorem queueAge_nonneg {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    0 ≤ queueAge t ω i := by rw [queueAge_def]; exact le_max_left 0 _
theorem queueAge_succ_le {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    queueAge (t + 1) ω i ≤ queueAge t ω i + 1 := evalAge_succ_le 0 queueRoute queueCoin qGap t ω i
theorem queueAge_add_le {n m : ℕ} (t w : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    queueAge (t + w) ω i ≤ queueAge t ω i + (w : ℝ) :=
  evalAge_add_le 0 queueRoute queueCoin qGap t w ω i
theorem abs_queueAge_succ_sub_le {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    |queueAge (t + 1) ω i - queueAge t ω i| ≤ max 1 (queueStepGap t i ω : ℝ) :=
  abs_evalAge_succ_sub_le 0 queueRoute queueCoin qGap t ω i

/-- Canonical future-arrival overshoot process `max 0 (queueTimestamp t ω i - t)`. -/
noncomputable def queueOvershoot {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) : ℝ :=
  evalOvershoot 0 queueRoute queueCoin qGap t ω i
theorem queueOvershoot_def {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    queueOvershoot t ω i = max 0 ((queueTimestamp t ω i : ℝ) - (t : ℝ)) := by rfl
@[simp] theorem queueOvershoot_zero {n m : ℕ} (ω : QueueSampleSpace n m) (i : Fin n) :
    queueOvershoot 0 ω i = 0 := by simp [queueOvershoot_def]
theorem queueOvershoot_nonneg {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    0 ≤ queueOvershoot t ω i := by rw [queueOvershoot_def]; exact le_max_left 0 _

theorem sub_queueTimestamp_eq_queueAge_sub_queueOvershoot {n m : ℕ} (t : ℕ)
    (ω : QueueSampleSpace n m) (i : Fin n) :
    (t : ℝ) - (queueTimestamp t ω i : ℝ) = queueAge t ω i - queueOvershoot t ω i :=
  sub_evalTimestamp_eq_evalAge_sub_evalOvershoot 0 queueRoute queueCoin qGap t ω i
theorem queueAge_add_sub {n m : ℕ} (t w : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    queueAge (t + w) ω i - queueAge t ω i = (w : ℝ) -
      (∑ k ∈ Finset.range w, queueStepCleared (t + k) ω i * (queueStepGap (t + k) i ω : ℝ)) +
      (queueOvershoot (t + w) ω i - queueOvershoot t ω i) :=
  evalAge_add_sub 0 queueRoute queueCoin qGap t w ω i
theorem queueOvershoot_succ_of_one_le {n m : ℕ} {t : ℕ} {ω : QueueSampleSpace n m} {i : Fin n}
    (hle : 1 ≤ queueOvershoot t ω i) : queueOvershoot (t + 1) ω i = queueOvershoot t ω i - 1 :=
  evalOvershoot_succ_of_one_le 0 queueRoute queueCoin qGap hle
theorem queueOvershoot_succ_le_of_lt_one {n m : ℕ} {t : ℕ} {ω : QueueSampleSpace n m} {i : Fin n}
    (hlt : queueOvershoot t ω i < 1) : queueOvershoot (t + 1) ω i ≤ (queueStepGap t i ω : ℝ) :=
  evalOvershoot_succ_le_of_lt_one 0 queueRoute queueCoin qGap hlt
theorem abs_queueOvershoot_succ_sub_le {n m : ℕ} (t : ℕ) (ω : QueueSampleSpace n m) (i : Fin n) :
    |queueOvershoot (t + 1) ω i - queueOvershoot t ω i| ≤ max 1 (queueStepGap t i ω : ℝ) :=
  abs_evalOvershoot_succ_sub_le 0 queueRoute queueCoin qGap t ω i

private noncomputable def evalHistoryTimestamp {n m : ℕ} :
    (t : ℕ) → (Fin t → StepOutcome n m) → Fin n → ℤ
  | 0, _, _ => 0
  | t + 1, h, i =>
      let ts := evalHistoryTimestamp t (fun s : Fin t ↦ h s.castSucc)
      let out := h (Fin.last t)
      if stepCleared t ts out.1 out.2.1 i = 1 then ts i + (out.2.2 i : ℤ) else ts i

private lemma queueTimestamp_eq_evalHistoryTimestamp {n m : ℕ} :
    ∀ (t : ℕ) (ω : QueueSampleSpace n m),
      queueTimestamp t ω = evalHistoryTimestamp t (queueHistory t ω)
  | 0, _ => rfl
  | t + 1, ω => by
    ext i; rw [queueTimestamp_succ, queueStepCleared_def, queueTimestamp_eq_evalHistoryTimestamp t]
    rfl

theorem queueTimestamp_congr_history {n m t : ℕ} {ω₁ ω₂ : QueueSampleSpace n m}
    (h : queueHistory t ω₁ = queueHistory t ω₂) : queueTimestamp t ω₁ = queueTimestamp t ω₂ := by
  rw [queueTimestamp_eq_evalHistoryTimestamp, queueTimestamp_eq_evalHistoryTimestamp, h]

theorem stronglyAdapted_queueTimestamp (n m : ℕ) :
    StronglyAdapted (queueFiltration n m) (@queueTimestamp n m) := fun t ↦
  stronglyMeasurable_of_factors_queueHistory (queueTimestamp_eq_evalHistoryTimestamp t)
theorem stronglyAdapted_queueAge (n m : ℕ) :
    StronglyAdapted (queueFiltration n m) (@queueAge n m) := fun t ↦
  stronglyMeasurable_of_factors_queueHistory
    (g := fun h i ↦ max 0 ((t : ℝ) - (evalHistoryTimestamp t h i : ℝ)))
    fun ω ↦ by ext i; rw [queueAge_def, queueTimestamp_eq_evalHistoryTimestamp]
theorem stronglyAdapted_queueOvershoot (n m : ℕ) :
    StronglyAdapted (queueFiltration n m) (@queueOvershoot n m) := fun t ↦
  stronglyMeasurable_of_factors_queueHistory
    (g := fun h i ↦ max 0 ((evalHistoryTimestamp t h i : ℝ) - (t : ℝ)))
    fun ω ↦ by ext i; rw [queueOvershoot_def, queueTimestamp_eq_evalHistoryTimestamp]

theorem stronglyMeasurable_queueStepCleared {n m : ℕ} (t : ℕ) :
    StronglyMeasurable[queueFiltration n m (t + 1)] (@queueStepCleared n m t) :=
  stronglyMeasurable_of_factors_queueHistory
    (g := fun h i ↦ stepCleared t (evalHistoryTimestamp t fun s ↦ h s.castSucc)
      (h (Fin.last t)).1 (h (Fin.last t)).2.1 i)
    fun ω ↦ by ext i; rw [queueStepCleared_def, queueTimestamp_eq_evalHistoryTimestamp]; rfl
theorem stronglyMeasurable_queueStepCleared_coord {n m : ℕ} (t : ℕ) (i : Fin n) :
    StronglyMeasurable[queueFiltration n m (t + 1)] (fun ω ↦ queueStepCleared t ω i) :=
  (continuous_apply i).comp_stronglyMeasurable (stronglyMeasurable_queueStepCleared t)

theorem integrable_queueStepCleared {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (t : ℕ) (i : Fin n) :
    Integrable (fun ω ↦ queueStepCleared t ω i) (queueMeasure p μ lam) :=
  Integrable.of_bound
    ((stronglyMeasurable_queueStepCleared_coord t i).mono
      ((queueFiltration n m).le (t + 1))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (queueStepCleared_nonneg t ω i)]
      exact queueStepCleared_le_one t ω i)
theorem integrable_sum_queueStepCleared {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (t : ℕ) (S : Finset (Fin n)) :
    Integrable (fun ω ↦ ∑ i ∈ S, queueStepCleared t ω i) (queueMeasure p μ lam) :=
  integrable_finsetSum S fun i _ ↦ integrable_queueStepCleared p μ lam t i

/-! ### Independence, conditional law transfer, and conditional expectation bounds -/

section ProbabilityAndConditioning
variable {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)

private lemma iIndepFun_step_eval :
    iIndepFun (fun (s : ℕ) (ω : QueueSampleSpace n m) ↦ ω s) (queueMeasure p μ lam) := by
  rw [queueMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ stepMeasure p μ lam)
    (X := fun _ ↦ id) (fun _ ↦ measurable_id)

/-- Step `t` outcome `ω ↦ ω t` has law `stepMeasure p μ lam` under `queueMeasure p μ lam`. -/
theorem hasLaw_step_eval (t : ℕ) :
    HasLaw (fun ω : QueueSampleSpace n m ↦ ω t) (stepMeasure p μ lam) (queueMeasure p μ lam) where
  aemeasurable := (measurable_pi_apply t).aemeasurable
  map_eq := by
    let idx : ({t} : Finset ℕ) := ⟨t, Finset.mem_singleton_self t⟩
    have mp_rest : MeasurePreserving (Finset.restrict {t} (π := fun _ : ℕ ↦ StepOutcome n m))
        (queueMeasure p μ lam) (Measure.pi fun _ : ({t} : Finset ℕ) ↦ stepMeasure p μ lam) :=
      ⟨Finset.measurable_restrict {t}, by rw [queueMeasure_def, Measure.infinitePi_map_restrict]⟩
    exact ((measurePreserving_eval (fun _ : ({t} : Finset ℕ) ↦ stepMeasure p μ lam) idx).comp
      mp_rest).map_eq

/-- Step `t` outcome `ω ↦ ω t` is independent of `queueHistory t` under `queueMeasure p μ lam`. -/
theorem indepFun_queueHistory_step_eval (t : ℕ) :
    queueHistory t ⟂ᵢ[queueMeasure p μ lam] fun ω ↦ ω t := by
  have hdisj : Disjoint (Finset.range t) ({t} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_range]; exact lt_irrefl t
  exact ((iIndepFun_step_eval p μ lam).indepFun_finset (Finset.range t) {t} hdisj
    (fun s ↦ measurable_pi_apply s)).comp
    (φ := fun (f : Finset.range t → StepOutcome n m) (s : Fin t) ↦
      f ⟨s.1, Finset.mem_range.mpr s.2⟩) (by fun_prop)
    (ψ := fun g : ({t} : Finset ℕ) → StepOutcome n m ↦ g ⟨t, Finset.mem_singleton_self t⟩)
    (by fun_prop)

/-- Step `t` outcome `ω ↦ ω t` is independent of `queueFiltration n m t`. -/
theorem indep_queueFiltration_step_eval (t : ℕ) :
    Indep (queueFiltration n m t)
      (MeasurableSpace.comap (fun ω : QueueSampleSpace n m ↦ ω t) inferInstance)
      (queueMeasure p μ lam) := indepFun_queueHistory_step_eval p μ lam t

/-- Pre-gap state `(queueHistory t ω, (ω t).1, (ω t).2.1)` prior to step-`t` arrival gaps. -/
def preGapState (t : ℕ) (ω : QueueSampleSpace n m) :
    (Fin t → StepOutcome n m) × (Fin n → Fin m) × (Fin m → Bool) :=
  (queueHistory t ω, (ω t).1, (ω t).2.1)
@[simp] theorem preGapState_apply (t : ℕ) (ω : QueueSampleSpace n m) :
    preGapState t ω = (queueHistory t ω, (ω t).1, (ω t).2.1) := by rfl
private lemma measurable_preGapState (t : ℕ) : Measurable (@preGapState n m t) :=
  (measurable_queueHistory t).prodMk
    (((measurable_pi_apply t).fst).prodMk ((measurable_pi_apply t).snd.fst))

private lemma indepFun_preGapState_stepGapVec (t : ℕ) :
    preGapState t ⟂ᵢ[queueMeasure p μ lam] (fun ω ↦ (ω t).2.2) ∧
      HasLaw (fun ω : QueueSampleSpace n m ↦ (ω t).2.2) (gapMeasure lam)
        (queueMeasure p μ lam) := by
  let μH : Measure (Fin t → StepOutcome n m) := (queueMeasure p μ lam).map (queueHistory t)
  have : IsProbabilityMeasure μH :=
    ⟨by rw [Measure.map_apply (measurable_queueHistory t) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have h_pair_map : (queueMeasure p μ lam).map (fun ω ↦ (queueHistory t ω, ω t)) =
      μH.prod ((routeMeasure p).prod ((coinMeasure μ).prod (gapMeasure lam))) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_queueHistory t).aemeasurable
      (measurable_pi_apply t).aemeasurable).mp (indepFun_queueHistory_step_eval p μ lam t),
      (hasLaw_step_eval p μ lam t).map_eq, stepMeasure_def]
  have mp_reassoc := ((measurePreserving_prodAssoc μH
    ((routeMeasure p).prod (coinMeasure μ)) (gapMeasure lam)).symm).comp
      ((MeasurePreserving.id μH).prod
        (measurePreserving_prodAssoc (routeMeasure p) (coinMeasure μ) (gapMeasure lam)).symm)
  let pairFn : QueueSampleSpace n m →
      ((Fin t → StepOutcome n m) × (Fin n → Fin m) × (Fin m → Bool)) × (Fin n → ℕ) :=
    fun ω ↦ (preGapState t ω, (ω t).2.2)
  have mp_joint : MeasurePreserving pairFn (queueMeasure p μ lam)
      ((μH.prod ((routeMeasure p).prod (coinMeasure μ))).prod (gapMeasure lam)) :=
    mp_reassoc.comp ⟨(measurable_queueHistory t).prodMk (measurable_pi_apply t), h_pair_map⟩
  have h_marg₁ : Measure.map (@preGapState n m t) (queueMeasure p μ lam) =
      μH.prod ((routeMeasure p).prod (coinMeasure μ)) :=
    (measurePreserving_fst.comp mp_joint).map_eq
  have h_marg₂ : Measure.map (fun a : QueueSampleSpace n m ↦ (a t).2.2) (queueMeasure p μ lam) =
      gapMeasure lam := (measurePreserving_snd.comp mp_joint).map_eq
  refine ⟨(indepFun_iff_map_prod_eq_prod_map_map (measurable_preGapState t).aemeasurable
    (measurable_pi_apply t).snd.snd.aemeasurable).mpr ?_,
    ⟨(measurable_pi_apply t).snd.snd.aemeasurable, h_marg₂⟩⟩
  rw [h_marg₁, h_marg₂]; exact mp_joint.map_eq

/-- `queueStepGap t i` has law `shiftedGeometricMeasure` under `queueMeasure p μ lam`. -/
theorem hasLaw_queueStepGap (t : ℕ) (i : Fin n) :
    HasLaw (@queueStepGap n m t i)
      (shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam i)))
      (queueMeasure p μ lam) where
  aemeasurable := ((measurable_pi_apply i).comp (measurable_pi_apply t).snd.snd).aemeasurable
  map_eq := ((measurePreserving_eval
    (fun k : Fin n ↦ shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam k))) i).comp
      ⟨(measurable_pi_apply t).snd.snd,
        gapMeasure_def lam ▸ (indepFun_preGapState_stepGapVec p μ lam t).2.map_eq⟩).map_eq

/-- `queueStepGap t i` is independent of `preGapState t` under `queueMeasure p μ lam`. -/
theorem indepFun_preGapState_queueStepGap (t : ℕ) (i : Fin n) :
    preGapState t ⟂ᵢ[queueMeasure p μ lam] (@queueStepGap n m t i) :=
  (indepFun_preGapState_stepGapVec p μ lam t).1.comp measurable_id (measurable_pi_apply i)

private lemma hasLaw_and_indepFun_cond_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} {ν : Measure β} {E : Set Ω}
    (hU : Measurable U) (hV : Measurable V) (hUV : U ⟂ᵢ[P] V) (hLaw : HasLaw V ν P)
    (hE_meas : MeasurableSet[MeasurableSpace.comap U inferInstance] E) (hE_ne : P E ≠ 0) :
    HasLaw V ν (ProbabilityTheory.cond P E) ∧ U ⟂ᵢ[ProbabilityTheory.cond P E] V := by
  rcases hE_meas with ⟨A, hA_meas, rfl⟩
  have hEA_meas : MeasurableSet (U ⁻¹' A) := hA_meas.preimage hU
  have hV_cond_apply : ∀ {S : Set β}, MeasurableSet S →
      (ProbabilityTheory.cond P (U ⁻¹' A)) (V ⁻¹' S) = P (V ⁻¹' S) := fun {S} hS ↦ by
    rw [ProbabilityTheory.cond_apply hEA_meas,
      indepFun_iff_measure_inter_preimage_eq_mul.mp hUV A S hA_meas hS, ← mul_assoc,
      ENNReal.inv_mul_cancel hE_ne (measure_ne_top P _), one_mul]
  refine ⟨⟨hV.aemeasurable, ?_⟩, indepFun_iff_measure_inter_preimage_eq_mul.mpr fun R S hR hS ↦ ?_⟩
  · ext S hS; rw [Measure.map_apply hV hS, hV_cond_apply hS, ← Measure.map_apply hV hS, hLaw.map_eq]
  · rw [ProbabilityTheory.cond_apply hEA_meas, ← inter_assoc, ← preimage_inter,
      indepFun_iff_measure_inter_preimage_eq_mul.mp hUV (A ∩ R) S (hA_meas.inter hR) hS,
      preimage_inter, ← mul_assoc, ← ProbabilityTheory.cond_apply hEA_meas, hV_cond_apply hS]

/-- Conditional law and pre-gap independence transfer under `ProbabilityTheory.cond`. -/
theorem hasLaw_and_indepFun_preGapState_queueStepGap_cond (t₀ k : ℕ) (i : Fin n)
    {E₀ : Set (QueueSampleSpace n m)} (hE₀_meas : MeasurableSet[queueFiltration n m t₀] E₀)
    (hE₀_ne : queueMeasure p μ lam E₀ ≠ 0) :
    HasLaw (@queueStepGap n m (t₀ + k) i)
        (shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam i)))
        (ProbabilityTheory.cond (queueMeasure p μ lam) E₀) ∧
      preGapState (t₀ + k) ⟂ᵢ[ProbabilityTheory.cond (queueMeasure p μ lam) E₀]
        (@queueStepGap n m (t₀ + k) i) := by
  have hE₀_tk : MeasurableSet[queueFiltration n m (t₀ + k)] E₀ :=
    (queueFiltration n m).mono (Nat.le_add_right t₀ k) E₀ hE₀_meas
  have hE₀_pre : MeasurableSet[MeasurableSpace.comap (preGapState (t₀ + k)) inferInstance] E₀ := by
    have hfst : (@queueHistory n m (t₀ + k)) = Prod.fst ∘ preGapState (t₀ + k) := rfl
    rw [queueFiltration_apply, hfst, ← MeasurableSpace.comap_comp] at hE₀_tk
    exact MeasurableSpace.comap_mono measurable_fst.comap_le E₀ hE₀_tk
  exact hasLaw_and_indepFun_cond_of_indepFun (measurable_preGapState (t₀ + k))
    ((measurable_pi_apply i).comp (measurable_pi_apply (t₀ + k)).snd.snd)
    (indepFun_preGapState_queueStepGap p μ lam (t₀ + k) i)
    (hasLaw_queueStepGap p μ lam (t₀ + k) i) hE₀_pre hE₀_ne

private lemma cleared_and_gaps_factors_preGapState (t₀ k : ℕ) (i : Fin n) :
    ∃ Φ : ((Fin (t₀ + k) → StepOutcome n m) × (Fin n → Fin m) × (Fin m → Bool)) →
        (Fin (k + 1) → ℝ) × (Fin k → ℕ),
      ∀ ω : QueueSampleSpace n m,
        (fun j : Fin (k + 1) ↦ queueStepCleared (t₀ + j.1) ω i,
          fun j : Fin k ↦ queueStepGap (t₀ + j.1) i ω) = Φ (preGapState (t₀ + k) ω) := by
  refine ⟨fun u ↦
    (fun j : Fin (k + 1) ↦
      if hj : j.1 < k then
        have hlt : t₀ + j.1 < t₀ + k := by omega
        stepCleared (t₀ + j.1) (evalHistoryTimestamp (t₀ + j.1) fun s ↦ u.1 ⟨s.1, by omega⟩)
          (u.1 ⟨t₀ + j.1, hlt⟩).1 (u.1 ⟨t₀ + j.1, hlt⟩).2.1 i
      else stepCleared (t₀ + k) (evalHistoryTimestamp (t₀ + k) u.1) u.2.1 u.2.2 i,
     fun j : Fin k ↦ (u.1 ⟨t₀ + j.1, by omega⟩).2.2 i), fun ω ↦ ?_⟩
  ext j
  · dsimp only; split_ifs with hj
    · rw [queueStepCleared_def, queueTimestamp_eq_evalHistoryTimestamp]; rfl
    · have hjeq : j.1 = k := by omega
      rw [hjeq, queueStepCleared_def, queueTimestamp_eq_evalHistoryTimestamp]; rfl
  · rfl

/-- Predictable step-independence of `queueStepCleared` and `queueStepGap` under `cond`. -/
theorem indepFun_window_queueStepCleared_queueStepGap_cond (t₀ k : ℕ) (i : Fin n)
    {E₀ : Set (QueueSampleSpace n m)} (hE₀_meas : MeasurableSet[queueFiltration n m t₀] E₀)
    (hE₀_ne : queueMeasure p μ lam E₀ ≠ 0) :
    (fun ω ↦ (fun j : Fin (k + 1) ↦ queueStepCleared (t₀ + j.1) ω i,
      fun j : Fin k ↦ queueStepGap (t₀ + j.1) i ω)) ⟂ᵢ[ProbabilityTheory.cond
        (queueMeasure p μ lam) E₀] (@queueStepGap n m (t₀ + k) i) := by
  obtain ⟨Φ, hΦ⟩ := cleared_and_gaps_factors_preGapState (n := n) (m := m) t₀ k i
  rw [funext hΦ]
  exact (hasLaw_and_indepFun_preGapState_queueStepGap_cond p μ lam t₀ k i hE₀_meas hE₀_ne).2.comp
    Measurable.of_discrete measurable_id

private lemma projIcc_lam_ne_zero {x : ℝ} (hx : 0 < x) :
    Set.projIcc 0 1 zero_le_one x ≠ 0 := by
  intro h; have hval : (Set.projIcc 0 1 zero_le_one x : ℝ) = 0 := congrArg Subtype.val h
  rw [Set.coe_projIcc] at hval
  have hpos : (0 : ℝ) < max 0 (min 1 x) := lt_max_of_lt_right (lt_min zero_lt_one hx); linarith

private lemma coe_projIcc_of_mem {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (Set.projIcc 0 1 zero_le_one x : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx₀, hx₁⟩)

/-- Conditioned predictable lower-tail bound for cleared arrival gaps over `[t₀, t₀ + w)`. -/
theorem measureReal_sum_queueStepCleared_mul_sub_le_neg_cond_le {i : Fin n}
    (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1) (t₀ w : ℕ)
    {E₀ : Set (QueueSampleSpace n m)} (hE₀_meas : MeasurableSet[queueFiltration n m t₀] E₀)
    (hE₀_ne : queueMeasure p μ lam E₀ ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    (ProbabilityTheory.cond (queueMeasure p μ lam) E₀).real
        {ω | ∑ k ∈ Finset.range w,
          queueStepCleared (t₀ + k) ω i * ((queueStepGap (t₀ + k) i ω : ℝ) - (lam i)⁻¹) ≤ -δ} ≤
      Real.exp (-δ ^ 2 / (2 * ((w : ℝ) / (lam i) ^ 2))) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond (queueMeasure p μ lam) E₀) :=
    ProbabilityTheory.cond_isProbabilityMeasure hE₀_ne
  rw [← coe_projIcc_of_mem hlam_pos.le hlam_le]
  exact measureReal_sum_mul_shiftedGeometric_sub_le_neg_le (projIcc_lam_ne_zero hlam_pos)
    (fun k _ ↦ ((stronglyMeasurable_queueStepCleared_coord (t₀ + k) i).mono
      ((queueFiltration n m).le (t₀ + k + 1))).measurable.aemeasurable)
    (fun k _ (ω : QueueSampleSpace n m) ↦ queueStepCleared_mem_Icc (t₀ + k) ω i)
    (fun k _ ↦ (hasLaw_and_indepFun_preGapState_queueStepGap_cond p μ lam t₀ k i hE₀_meas hE₀_ne).1)
    (fun k _ ↦ indepFun_window_queueStepCleared_queueStepGap_cond p μ lam t₀ k i hE₀_meas hE₀_ne)
    hδ

/-- Conditioned predictable upper-tail bound for cleared arrival gaps over `[t₀, t₀ + w)`. -/
theorem measureReal_sum_queueStepCleared_mul_sub_ge_cond_le {i : Fin n}
    (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1) (t₀ w : ℕ)
    {E₀ : Set (QueueSampleSpace n m)} (hE₀_meas : MeasurableSet[queueFiltration n m t₀] E₀)
    (hE₀_ne : queueMeasure p μ lam E₀ ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    (ProbabilityTheory.cond (queueMeasure p μ lam) E₀).real
        {ω | δ ≤ ∑ k ∈ Finset.range w,
          queueStepCleared (t₀ + k) ω i * ((queueStepGap (t₀ + k) i ω : ℝ) - (lam i)⁻¹)} ≤
      Real.exp (-(δ / 4) * min (δ / ((w : ℝ) / (lam i) ^ 2)) (lam i)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond (queueMeasure p μ lam) E₀) :=
    ProbabilityTheory.cond_isProbabilityMeasure hE₀_ne
  rw [← coe_projIcc_of_mem hlam_pos.le hlam_le]
  exact measureReal_sum_mul_shiftedGeometric_sub_ge_le (projIcc_lam_ne_zero hlam_pos)
    (fun k _ ↦ ((stronglyMeasurable_queueStepCleared_coord (t₀ + k) i).mono
      ((queueFiltration n m).le (t₀ + k + 1))).measurable.aemeasurable)
    (fun k _ (ω : QueueSampleSpace n m) ↦ queueStepCleared_mem_Icc (t₀ + k) ω i)
    (fun k _ ↦ (hasLaw_and_indepFun_preGapState_queueStepGap_cond p μ lam t₀ k i hE₀_meas hE₀_ne).1)
    (fun k _ ↦ indepFun_window_queueStepCleared_queueStepGap_cond p μ lam t₀ k i hE₀_meas hE₀_ne)
    hδ

/-- Unconditional predictable lower-tail bound for cleared arrival gaps over `[t₀, t₀ + w)`. -/
theorem measureReal_sum_queueStepCleared_mul_sub_le_neg_le {i : Fin n}
    (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1) (t₀ w : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (queueMeasure p μ lam).real
        {ω | ∑ k ∈ Finset.range w,
          queueStepCleared (t₀ + k) ω i * ((queueStepGap (t₀ + k) i ω : ℝ) - (lam i)⁻¹) ≤ -δ} ≤
      Real.exp (-δ ^ 2 / (2 * ((w : ℝ) / (lam i) ^ 2))) := by
  simpa only [ProbabilityTheory.cond_univ] using
    measureReal_sum_queueStepCleared_mul_sub_le_neg_cond_le p μ lam hlam_pos hlam_le t₀ w
      (E₀ := Set.univ) MeasurableSet.univ (by simp) hδ

/-- Unconditional predictable upper-tail bound for cleared arrival gaps over `[t₀, t₀ + w)`. -/
theorem measureReal_sum_queueStepCleared_mul_sub_ge_le {i : Fin n}
    (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1) (t₀ w : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (queueMeasure p μ lam).real
        {ω | δ ≤ ∑ k ∈ Finset.range w,
          queueStepCleared (t₀ + k) ω i * ((queueStepGap (t₀ + k) i ω : ℝ) - (lam i)⁻¹)} ≤
      Real.exp (-(δ / 4) * min (δ / ((w : ℝ) / (lam i) ^ 2)) (lam i)) := by
  simpa only [ProbabilityTheory.cond_univ] using
    measureReal_sum_queueStepCleared_mul_sub_ge_cond_le p μ lam hlam_pos hlam_le t₀ w
      (E₀ := Set.univ) MeasurableSet.univ (by simp) hδ

/-- Mutual independence of the `n × w` arrival-gap array under `cond`. -/
theorem iIndepFun_window_queueStepGap_cond (t₀ w : ℕ)
    {E₀ : Set (QueueSampleSpace n m)} (hE₀_meas : MeasurableSet[queueFiltration n m t₀] E₀)
    (hE₀_ne : queueMeasure p μ lam E₀ ≠ 0) :
    iIndepFun (Function.uncurry fun (i : Fin n) (k : Fin w) ↦ @queueStepGap n m (t₀ + k.1) i)
      (ProbabilityTheory.cond (queueMeasure p μ lam) E₀) := by
  let Q := ProbabilityTheory.cond (queueMeasure p μ lam) E₀
  have : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hE₀_ne
  let V : QueueSampleSpace n m → Fin w → Fin n → ℕ := fun ω k ↦ (ω (t₀ + k.1)).2.2
  have hV_meas : Measurable V := by dsimp only [V]; fun_prop
  have hdisj : Disjoint (Finset.range t₀) (Finset.Ico t₀ (t₀ + w)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2; rw [Finset.mem_range] at hs1; rw [Finset.mem_Ico] at hs2; omega
  have hind_HV : queueHistory t₀ ⟂ᵢ[queueMeasure p μ lam] V :=
    ((iIndepFun_step_eval p μ lam).indepFun_finset
      (Finset.range t₀) (Finset.Ico t₀ (t₀ + w)) hdisj (fun s ↦ measurable_pi_apply s)).comp
      (φ := fun (f : Finset.range t₀ → StepOutcome n m) (s : Fin t₀) ↦
        f ⟨s.1, Finset.mem_range.mpr s.2⟩) (by fun_prop)
      (ψ := fun (g : Finset.Ico t₀ (t₀ + w) → StepOutcome n m) (k : Fin w) ↦
        (g ⟨t₀ + k.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩).2.2) (by fun_prop)
  have hLaw_V : HasLaw V (Measure.pi fun _ : Fin w ↦ gapMeasure lam) (queueMeasure p μ lam) := by
    refine ⟨hV_meas.aemeasurable, ?_⟩
    have hinj : Function.Injective (fun k : Fin w ↦ t₀ + k.1) := fun _ _ h ↦
      Fin.ext (Nat.add_left_cancel h)
    have hmap1 : (queueMeasure p μ lam).map (fun ω (k : Fin w) ↦ ω (t₀ + k.1)) =
        Measure.pi fun _ : Fin w ↦ stepMeasure p μ lam := by
      rw [queueMeasure_def, Measure.map_infinitePi_infinitePi_of_inj hinj, Measure.infinitePi_eq_pi]
    have hmp_step : MeasurePreserving (fun x : StepOutcome n m ↦ x.2.2)
        (stepMeasure p μ lam) (gapMeasure lam) := by
      rw [stepMeasure_def]; exact measurePreserving_snd.comp measurePreserving_snd
    have hmp_pi := MeasureTheory.measurePreserving_pi
      (fun _ : Fin w ↦ stepMeasure p μ lam) (fun _ : Fin w ↦ gapMeasure lam) fun _ ↦ hmp_step
    exact (hmp_pi.comp ⟨by fun_prop, hmap1⟩).map_eq
  have hLaw_cond : HasLaw V (Measure.pi fun _ : Fin w ↦ gapMeasure lam) Q :=
    (hasLaw_and_indepFun_cond_of_indepFun (measurable_queueHistory t₀) hV_meas hind_HV hLaw_V
      (by rwa [← queueFiltration_apply]) hE₀_ne).1
  have hVk_law : ∀ k : Fin w, HasLaw (fun ω ↦ V ω k) (gapMeasure lam) Q := fun k ↦
    ⟨((measurable_pi_apply k).comp hV_meas).aemeasurable,
      ((measurePreserving_eval (fun _ : Fin w ↦ gapMeasure lam) k).comp
        ⟨hV_meas, hLaw_cond.map_eq⟩).map_eq⟩
  have h1 : iIndepFun (fun (k : Fin w) ω ↦ V ω k) Q := by
    refine (iIndepFun_iff_hasLaw_Pi_infinitePi hVk_law hV_meas.aemeasurable).mpr ?_
    rw [Measure.infinitePi_eq_pi]; exact hLaw_cond
  have h2 : ∀ k : Fin w, iIndepFun (fun (i : Fin n) ω ↦ V ω k i) Q := fun k ↦ by
    have hcoord : ∀ i : Fin n, HasLaw (fun ω ↦ V ω k i)
        (shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam i))) Q :=
      fun i ↦ (hasLaw_and_indepFun_preGapState_queueStepGap_cond p μ lam t₀ k.1 i hE₀_meas hE₀_ne).1
    refine (iIndepFun_iff_hasLaw_Pi_infinitePi hcoord
      ((measurable_pi_apply k).comp hV_meas).aemeasurable).mpr ?_
    rw [Measure.infinitePi_eq_pi, ← gapMeasure_def]; exact hVk_law k
  exact ProbabilityTheory.iIndepFun.precomp
    (g := Equiv.prodComm (Fin n) (Fin w))
    (f := Function.uncurry fun (k : Fin w) (i : Fin n) ω ↦ V ω k i)
    (Equiv.prodComm (Fin n) (Fin w)).injective
    (iIndepFun_uncurry' (X := fun (k : Fin w) (i : Fin n) ω ↦ V ω k i)
      (fun k i ↦ (measurable_pi_apply i).comp ((measurable_pi_apply k).comp hV_meas)) h1 h2)

/-- Conditioned maximal shifted-geometric window concentration across all `n` queues. -/
theorem measureReal_exists_abs_sum_queueStepGap_cond_le
    (hlam : ∀ i : Fin n, 0 < lam i ∧ lam i ≤ 1) (t₀ w : ℕ)
    {E₀ : Set (QueueSampleSpace n m)} (hE₀_meas : MeasurableSet[queueFiltration n m t₀] E₀)
    (hE₀_ne : queueMeasure p μ lam E₀ ≠ 0) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (ProbabilityTheory.cond (queueMeasure p μ lam) E₀).real
        {ω | ∃ i : Fin n, ∃ k ≤ w,
          ε * (w : ℝ) / lam i ≤
            |(∑ j : Fin w with j.1 < k, (queueStepGap (t₀ + j.1) i ω : ℝ)) -
              (k : ℝ) / lam i|} ≤
      6 * (n : ℝ) * Real.exp (-ε ^ 2 * (w : ℝ) / 36) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond (queueMeasure p μ lam) E₀) :=
    ProbabilityTheory.cond_isProbabilityMeasure hE₀_ne
  have hq_coe : ∀ i : Fin n, (Set.projIcc 0 1 zero_le_one (lam i) : ℝ) = lam i :=
    fun i ↦ coe_projIcc_of_mem (hlam i).1.le (hlam i).2
  simpa only [hq_coe] using measureReal_exists_abs_sum_shiftedGeometric_sub_ge_le
    (G := fun (i : Fin n) (j : Fin w) ↦ @queueStepGap n m (t₀ + j.1) i)
    (fun i ↦ projIcc_lam_ne_zero (hlam i).1)
    (iIndepFun_window_queueStepGap_cond p μ lam t₀ w hE₀_meas hE₀_ne)
    (fun i j ↦ (hasLaw_and_indepFun_preGapState_queueStepGap_cond p μ lam t₀ j.1 i
      hE₀_meas hE₀_ne).1) hε

/-! ### Conditional expectation sandwich bounds for `queueStepCleared` -/

private lemma routeMeasure_real_avoid (S : Finset (Fin n)) (j : Fin m) :
    (routeMeasure p).real {r : Fin n → Fin m | ∀ i ∈ S, r i ≠ j} =
      ∏ i ∈ S, (1 - (p i).weights j) := by
  have hset : {r : Fin n → Fin m | ∀ i ∈ S, r i ≠ j} =
      Set.univ.pi fun i : Fin n ↦ if i ∈ S then ({j}ᶜ : Set (Fin m)) else Set.univ := by
    ext r; simp only [mem_ofPred, mem_univ_pi]
    refine ⟨fun h i ↦ by split_ifs with hiS; exacts [h i hiS, trivial], fun h i hiS ↦ ?_⟩
    have hi := h i; rwa [ite_eq_left_iff.mpr fun hn ↦ absurd hiS hn] at hi
  rw [measureReal_def, hset, routeMeasure_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hprod_eq : (∏ i : Fin n, ((routePMF p i).toMeasure
      (if i ∈ S then ({j}ᶜ : Set (Fin m)) else Set.univ)).toReal) =
      ∏ i ∈ S, ((routePMF p i).toMeasure ({j}ᶜ : Set (Fin m))).toReal := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · exact Finset.prod_congr rfl fun i hiS ↦ by rw [ite_eq_left_iff.mpr fun hn ↦ absurd hiS hn]
    · intro i _ hi_not
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hi_not, measure_univ, ENNReal.toReal_one]
  rw [hprod_eq]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, probReal_compl_eq_one_sub (MeasurableSet.singleton j),
    measureReal_def, PMF.toMeasure_apply_singleton _ j (MeasurableSet.singleton j),
    routePMF_apply, ENNReal.toReal_ofReal (strategy_nonneg p i j)]

private lemma routeMeasure_real_avoid_and_hit {U K : Finset (Fin n)} (hdisj : Disjoint U K)
    (j : Fin m) : (routeMeasure p).real
      {r : Fin n → Fin m | (∀ u ∈ U, r u ≠ j) ∧ (∃ i ∈ K, r i = j)} =
      (∏ u ∈ U, (1 - (p u).weights j)) * (1 - ∏ i ∈ K, (1 - (p i).weights j)) := by
  let A : Set (Fin n → Fin m) := {r | ∀ u ∈ U, r u ≠ j}
  let B : Set (Fin n → Fin m) := {r | ∀ i ∈ U ∪ K, r i ≠ j}
  have hsub : B ⊆ A := fun r hr u huU ↦ hr u (Finset.mem_union_left K huU)
  have hdiff : {r : Fin n → Fin m | (∀ u ∈ U, r u ≠ j) ∧ (∃ i ∈ K, r i = j)} = A \ B := by
    ext r; simp only [A, B, mem_ofPred, Set.mem_sdiff, Finset.mem_union]
    refine ⟨fun ⟨hU, i, hiK, hir⟩ ↦ ⟨hU, fun hall ↦ hall i (Or.inr hiK) hir⟩,
      fun ⟨hU, hnot⟩ ↦ ⟨hU, ?_⟩⟩
    push Not at hnot; rcases hnot with ⟨i, hiU | hiK, hir⟩
    · exact absurd hir (hU i hiU)
    · exact ⟨i, hiK, hir⟩
  rw [hdiff, measureReal_sdiff hsub (DiscreteMeasurableSpace.forall_measurableSet B),
    routeMeasure_real_avoid p U j, routeMeasure_real_avoid p (U ∪ K) j, Finset.prod_union hdisj]
  ring

private lemma coinMeasure_real_true (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1) (j : Fin m) :
    (coinMeasure μ).real {c : Fin m → Bool | c j = true} = μ j := by
  have hset : {c : Fin m → Bool | c j = true} =
      Set.univ.pi fun j' : Fin m ↦ if j' = j then ({true} : Set Bool) else Set.univ := by
    ext c; simp only [mem_ofPred, mem_univ_pi]
    refine ⟨fun h j' ↦ ?_, fun h ↦ by simpa using h j⟩
    split_ifs with hj; · subst hj; exact h
    · trivial
  rw [measureReal_def, hset, coinMeasure_def, Measure.pi_pi, ENNReal.toReal_prod,
    Finset.prod_eq_single j]
  · simp only [↓reduceIte, ← measureReal_def]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _
      (MeasurableSet.singleton true) (mem_singleton true) (by decide)]
    exact coe_projIcc_of_mem (hμ j).1 (hμ j).2
  · intro j' _ hne
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hne, measure_univ, ENNReal.toReal_one]
  · exact fun hnot ↦ absurd (Finset.mem_univ j) hnot

private noncomputable def serverIndicatorStep (U K : Finset (Fin n)) (x : StepOutcome n m) : ℝ :=
  ∑ j : Fin m, if x.2.1 j = true ∧ (∀ u ∈ U, x.1 u ≠ j) ∧ (∃ i ∈ K, x.1 i = j) then 1 else 0

private lemma integrable_and_integral_serverIndicatorStep (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1)
    {U K : Finset (Fin n)} (hdisj : Disjoint U K) (t : ℕ) :
    Integrable (fun ω ↦ serverIndicatorStep U K (ω t)) (queueMeasure p μ lam) ∧
      ∫ ω, serverIndicatorStep U K (ω t) ∂(queueMeasure p μ lam) = expectedCleared p μ U K := by
  let g : Fin m → StepOutcome n m → ℝ := fun j x ↦
    if x.2.1 j = true ∧ (∀ u ∈ U, x.1 u ≠ j) ∧ (∃ i ∈ K, x.1 i = j) then 1 else 0
  have hg_int : ∀ j : Fin m, Integrable (fun ω ↦ g j (ω t)) (queueMeasure p μ lam) := fun j ↦ by
    have hm : Measurable fun ω : QueueSampleSpace n m ↦ g j (ω t) :=
      (Measurable.of_discrete (f := g j)).comp (measurable_pi_apply t)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [g]; split_ifs <;> norm_num
  refine ⟨integrable_finsetSum Finset.univ fun j _ ↦ hg_int j, ?_⟩
  change ∫ ω, (∑ j : Fin m, g j (ω t)) ∂(queueMeasure p μ lam) = expectedCleared p μ U K
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hg_int j), expectedCleared_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp := (hasLaw_step_eval p μ lam t).integral_comp
    (f := g j) (Measurable.of_discrete (f := g j)).aestronglyMeasurable
  dsimp only [Function.comp_apply] at hcomp; rw [hcomp]
  let E_j : Set (StepOutcome n m) :=
    ({r : Fin n → Fin m | (∀ u ∈ U, r u ≠ j) ∧ (∃ i ∈ K, r i = j)} ×ˢ
      ({c : Fin m → Bool | c j = true} ×ˢ (Set.univ : Set (Fin n → ℕ))))
  have hg_ind : g j = E_j.indicator 1 := by
    ext ⟨r, c, _⟩
    simp only [g, E_j, Set.indicator_apply, Pi.one_apply, mem_prod, mem_ofPred, Set.mem_univ]
    by_cases hc : c j = true <;> by_cases hr : (∀ u ∈ U, r u ≠ j) ∧ (∃ i ∈ K, r i = j) <;>
      simp [hc, hr]
  rw [hg_ind, integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet E_j),
    measureReal_def, stepMeasure_def, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    routeMeasure_real_avoid_and_hit p hdisj j, coinMeasure_real_true μ hμ j]; ring

private lemma condExp_eq_const_of_indepFun_queueHistory (t : ℕ)
    {Z : QueueSampleSpace n m → ℝ} (hZ_int : Integrable Z (queueMeasure p μ lam))
    (hZ_indep : queueHistory t ⟂ᵢ[queueMeasure p μ lam] Z) :
    (queueMeasure p μ lam)[Z | queueFiltration n m t] =ᵐ[queueMeasure p μ lam]
      fun _ ↦ ∫ ω, Z ω ∂(queueMeasure p μ lam) := by
  let P := queueMeasure p μ lam
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((queueFiltration n m).le t) hZ_int
    (fun s _ _ ↦ integrableOn_const (hs := measure_ne_top P s)) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rcases hs with ⟨A, hA_meas, rfl⟩
  have hs_meas : MeasurableSet (queueHistory t ⁻¹' A) :=
    hA_meas.preimage (measurable_queueHistory t)
  have hind_ind : (queueHistory t ⁻¹' A).indicator (1 : QueueSampleSpace n m → ℝ) ⟂ᵢ[P] Z := by
    have hcomp : (queueHistory t ⁻¹' A).indicator (1 : QueueSampleSpace n m → ℝ) =
        (A.indicator (1 : (Fin t → StepOutcome n m) → ℝ)) ∘ queueHistory t := rfl
    rw [hcomp]; exact hZ_indep.comp (measurable_const.indicator hA_meas) measurable_id
  have hind_int : Integrable ((queueHistory t ⁻¹' A).indicator (1 : QueueSampleSpace n m → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hs_meas
  rw [setIntegral_const, smul_eq_mul, ← integral_indicator hs_meas]
  have hmul : (queueHistory t ⁻¹' A).indicator Z =
      fun ω ↦ (queueHistory t ⁻¹' A).indicator (1 : QueueSampleSpace n m → ℝ) ω * Z ω := by
    ext ω; by_cases hω : ω ∈ queueHistory t ⁻¹' A <;> simp [hω]
  rw [hmul, hind_ind.integral_fun_mul_eq_mul_integral
    hind_int.aestronglyMeasurable hZ_int.aestronglyMeasurable, integral_indicator_one hs_meas]

private lemma integrable_and_condExp_serverIndicatorStep (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1)
    {U K : Finset (Fin n)} (hdisj : Disjoint U K) (t : ℕ) :
    Integrable (fun ω ↦ serverIndicatorStep U K (ω t)) (queueMeasure p μ lam) ∧
      (queueMeasure p μ lam)[fun ω ↦ serverIndicatorStep U K (ω t) | queueFiltration n m t] =ᵐ[
        queueMeasure p μ lam] fun _ ↦ expectedCleared p μ U K := by
  obtain ⟨hint, hint_eq⟩ := integrable_and_integral_serverIndicatorStep p μ lam hμ hdisj t
  have hindep : queueHistory t ⟂ᵢ[queueMeasure p μ lam] fun ω ↦ serverIndicatorStep U K (ω t) :=
    (indepFun_queueHistory_step_eval p μ lam t).comp measurable_id
      (Measurable.of_discrete : Measurable (serverIndicatorStep U K))
  refine ⟨hint, ?_⟩
  filter_upwards [condExp_eq_const_of_indepFun_queueHistory p μ lam t hint hindep] with ω hω
  rw [hω, hint_eq]

theorem measurableSet_priorityDominanceEvent (t : ℕ) (U I : Finset (Fin n)) :
    MeasurableSet[queueFiltration n m t]
      {ω : QueueSampleSpace n m |
        ∀ i ∈ I, queueTimestamp t ω i ≤ (t : ℤ) ∧
          ∀ k ∉ U ∪ I, queueTimestamp t ω k ≤ (t : ℤ) →
            queueTimestamp t ω i < queueTimestamp t ω k} :=
  measurableSet_queueFiltration_of_eq_on_history fun _ _ h ↦ by
    simp only [mem_ofPred, queueTimestamp_congr_history h]

theorem measurableSet_prioritySeparationEvent (t : ℕ) (U S : Finset (Fin n)) :
    MeasurableSet[queueFiltration n m t]
      {ω : QueueSampleSpace n m |
        (∀ u ∈ U, queueTimestamp t ω u ≤ (t : ℤ)) ∧
          ∀ u ∈ U, ∀ i ∈ S, queueTimestamp t ω u < queueTimestamp t ω i} :=
  measurableSet_queueFiltration_of_eq_on_history fun _ _ h ↦ by
    simp only [mem_ofPred, queueTimestamp_congr_history h]

/-- Conditional expectation lower bound on the `ℱ t`-measurable priority dominance event. -/
theorem expectedCleared_le_condExp_sum_queueStepCleared (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1)
    (t : ℕ) (U I : Finset (Fin n)) :
    ∀ᵐ ω ∂(queueMeasure p μ lam),
      (∀ i ∈ I, queueTimestamp t ω i ≤ (t : ℤ) ∧
        ∀ k ∉ U ∪ I, queueTimestamp t ω k ≤ (t : ℤ) →
          queueTimestamp t ω i < queueTimestamp t ω k) →
        expectedCleared p μ U I ≤
          (queueMeasure p μ lam)[fun ω' ↦ ∑ i ∈ I, queueStepCleared t ω' i |
            queueFiltration n m t] ω := by
  let E : Set (QueueSampleSpace n m) := {ω | ∀ i ∈ I, queueTimestamp t ω i ≤ (t : ℤ) ∧
    ∀ k ∉ U ∪ I, queueTimestamp t ω k ≤ (t : ℤ) → queueTimestamp t ω i < queueTimestamp t ω k}
  have hE_ft : MeasurableSet[queueFiltration n m t] E := measurableSet_priorityDominanceEvent t U I
  have hE_meas : MeasurableSet E := (queueFiltration n m).le t E hE_ft
  obtain ⟨hZ_int, hZ_ce⟩ := integrable_and_condExp_serverIndicatorStep p μ lam hμ
    (U := U \ I) (K := I) disjoint_sdiff_self_left t
  have hX_int := integrable_sum_queueStepCleared p μ lam t I
  have hpwe : E.indicator (fun ω ↦ serverIndicatorStep (U \ I) I (ω t)) ≤ᵐ[queueMeasure p μ lam]
      E.indicator (fun ω ↦ ∑ i ∈ I, queueStepCleared t ω i) :=
    Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        have hunion : (U \ I) ∪ I = U ∪ I := Finset.sdiff_union_self_eq_union
        exact sum_server_indicator_le_sum_stepCleared (queueRoute t ω) (queueCoin t ω)
          (fun i hi ↦ (hω i hi).1) (fun i hi k hk ↦ (hω i hi).2 k (hunion ▸ hk))
      · simp [Set.indicator_of_notMem hω]
  have hmono := condExp_mono (m := queueFiltration n m t)
    (hZ_int.indicator hE_meas) (hX_int.indicator hE_meas) hpwe
  have hanti : expectedCleared p μ U I ≤ expectedCleared p μ (U \ I) I :=
    expectedCleared_anti_priority p (fun j ↦ (hμ j).1) (Finset.sdiff_subset (s := U) (t := I)) I
  filter_upwards [hmono, condExp_indicator hZ_int hE_ft, condExp_indicator hX_int hE_ft, hZ_ce]
    with ω h1 h2 h3 h4 hωE
  rw [h2, h3, Set.indicator_of_mem hωE, Set.indicator_of_mem hωE, h4] at h1
  exact hanti.trans h1

/-- Conditional expectation upper bound on the `ℱ t`-measurable priority separation event. -/
theorem condExp_sum_queueStepCleared_le_expectedCleared (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1)
    (t : ℕ) (U S : Finset (Fin n)) :
    ∀ᵐ ω ∂(queueMeasure p μ lam),
      ((∀ u ∈ U, queueTimestamp t ω u ≤ (t : ℤ)) ∧
        ∀ u ∈ U, ∀ i ∈ S, queueTimestamp t ω u < queueTimestamp t ω i) →
        (queueMeasure p μ lam)[fun ω' ↦ ∑ i ∈ S, queueStepCleared t ω' i |
          queueFiltration n m t] ω ≤ expectedCleared p μ U S := by
  by_cases hdisj : Disjoint U S
  · let E : Set (QueueSampleSpace n m) := {ω | (∀ u ∈ U, queueTimestamp t ω u ≤ (t : ℤ)) ∧
      ∀ u ∈ U, ∀ i ∈ S, queueTimestamp t ω u < queueTimestamp t ω i}
    have hE_ft : MeasurableSet[queueFiltration n m t] E :=
      measurableSet_prioritySeparationEvent t U S
    have hE_meas : MeasurableSet E := (queueFiltration n m).le t E hE_ft
    obtain ⟨hZ_int, hZ_ce⟩ := integrable_and_condExp_serverIndicatorStep p μ lam hμ hdisj t
    have hX_int := integrable_sum_queueStepCleared p μ lam t S
    have hpwe : E.indicator (fun ω ↦ ∑ i ∈ S, queueStepCleared t ω i) ≤ᵐ[queueMeasure p μ lam]
        E.indicator (fun ω ↦ serverIndicatorStep U S (ω t)) :=
      Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ E
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
          exact sum_stepCleared_le_sum_server_indicator (queueRoute t ω) (queueCoin t ω) hω.1 hω.2
        · simp [Set.indicator_of_notMem hω]
    have hmono := condExp_mono (m := queueFiltration n m t)
      (hX_int.indicator hE_meas) (hZ_int.indicator hE_meas) hpwe
    filter_upwards [hmono, condExp_indicator hX_int hE_ft, condExp_indicator hZ_int hE_ft, hZ_ce]
      with ω h1 h2 h3 h4 hωE
    rw [h2, h3, Set.indicator_of_mem hωE, Set.indicator_of_mem hωE, h4] at h1; exact h1
  · obtain ⟨x, hxU, hxS⟩ := Finset.not_disjoint_iff.mp hdisj
    exact Filter.Eventually.of_forall fun _ ⟨_, hsep⟩ ↦ absurd (hsep x hxU x hxS) (lt_irrefl _)

/-- Unconditional upper bound (`U = ∅` specialization) on conditional expected clearances. -/
theorem condExp_sum_queueStepCleared_le_expectedCleared_empty (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1)
    (t : ℕ) (S : Finset (Fin n)) :
    (queueMeasure p μ lam)[fun ω ↦ ∑ i ∈ S, queueStepCleared t ω i |
      queueFiltration n m t] ≤ᵐ[queueMeasure p μ lam] fun _ ↦ expectedCleared p μ ∅ S := by
  filter_upwards [condExp_sum_queueStepCleared_le_expectedCleared p μ lam hμ t ∅ S] with _ hω
  exact hω ⟨by simp, by simp⟩

end ProbabilityAndConditioning

/-! ### Stability and strong stability (Definition 2.1) -/

/-- A discrete-time `n`-queue age process `T` on `(Ω, P)` is *stable* if `T t ω i / t → 0` a.s. -/
def IsStableProcess {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℕ → Ω → Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∀ᵐ ω ∂P, Filter.Tendsto (fun t : ℕ ↦ T t ω i / (t : ℝ)) Filter.atTop (nhds 0)

theorem isStableProcess_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℕ → Ω → Fin n → ℝ) : IsStableProcess P T =
      (∀ i : Fin n, ∀ᵐ ω ∂P,
        Filter.Tendsto (fun t : ℕ ↦ T t ω i / (t : ℝ)) Filter.atTop (nhds 0)) := by rfl
@[simp] theorem isStableProcess_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → Fin n → ℝ} : IsStableProcess P T ↔
      ∀ i : Fin n, ∀ᵐ ω ∂P,
        Filter.Tendsto (fun t : ℕ ↦ T t ω i / (t : ℝ)) Filter.atTop (nhds 0) := by rfl

/-- Stability of the canonical stationary queuing process under `(p, μ, lam)`. -/
def IsQueueStable {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ) : Prop :=
  IsStableProcess (queueMeasure p μ lam) queueAge
theorem isQueueStable_def {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    IsQueueStable p μ lam = IsStableProcess (queueMeasure p μ lam) queueAge := by rfl
@[simp] theorem isQueueStable_iff {n m : ℕ} {p : StrategyProfile n m} {μ : Fin m → ℝ}
    {lam : Fin n → ℝ} :
    IsQueueStable p μ lam ↔ IsStableProcess (queueMeasure p μ lam) queueAge := by rfl

/-- Process `T` is *strongly stable* if every nonnegative moment `∫ (T t ω i) ^ r ∂P` (`r ≥ 0`)
is integrable and uniformly bounded in `t`. -/
def IsStronglyStableProcess {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℕ → Ω → Fin n → ℝ) : Prop :=
  ∀ (r : ℝ), 0 ≤ r → ∀ (i : Fin n),
    ∃ C : ℝ, ∀ t : ℕ, Integrable (fun ω ↦ (T t ω i) ^ r) P ∧ ∫ ω, (T t ω i) ^ r ∂P ≤ C
theorem isStronglyStableProcess_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℕ → Ω → Fin n → ℝ) : IsStronglyStableProcess P T =
      (∀ (r : ℝ), 0 ≤ r → ∀ (i : Fin n),
        ∃ C : ℝ, ∀ t : ℕ, Integrable (fun ω ↦ (T t ω i) ^ r) P ∧ ∫ ω, (T t ω i) ^ r ∂P ≤ C) := by
  rfl
@[simp] theorem isStronglyStableProcess_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → Fin n → ℝ} : IsStronglyStableProcess P T ↔
      ∀ (r : ℝ), 0 ≤ r → ∀ (i : Fin n),
        ∃ C : ℝ, ∀ t : ℕ, Integrable (fun ω ↦ (T t ω i) ^ r) P ∧ ∫ ω, (T t ω i) ^ r ∂P ≤ C := by
  rfl

/-- Strong stability of the canonical stationary queuing process under `(p, μ, lam)`. -/
def IsQueueStronglyStable {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) : Prop :=
  IsStronglyStableProcess (queueMeasure p μ lam) queueAge
theorem isQueueStronglyStable_def {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) : IsQueueStronglyStable p μ lam =
      IsStronglyStableProcess (queueMeasure p μ lam) queueAge := by rfl
@[simp] theorem isQueueStronglyStable_iff {n m : ℕ} {p : StrategyProfile n m} {μ : Fin m → ℝ}
    {lam : Fin n → ℝ} : IsQueueStronglyStable p μ lam ↔
      IsStronglyStableProcess (queueMeasure p μ lam) queueAge := by rfl

/-- Strong stability implies `T t ω i / t ^ c → 0` a.s. for every `c > 0`, via Markov's inequality
at an even integer exponent `2 * q > 2 / c` and Borel–Cantelli. -/
theorem IsStronglyStableProcess.tendsto_div_rpow {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → Fin n → ℝ} (h : IsStronglyStableProcess P T)
    {c : ℝ} (hc : 0 < c) (i : Fin n) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun t : ℕ ↦ T t ω i / (t : ℝ) ^ c) Filter.atTop (nhds 0) := by
  let q : ℕ := Nat.ceil (1 / c) + 1
  let p : ℕ := 2 * q
  have hpc_gt : 1 < (p : ℝ) * c := by
    have h2 : 1 / c < (q : ℝ) := by dsimp only [q]; push_cast; linarith [Nat.le_ceil (1 / c)]
    have h3 : 1 < (q : ℝ) * c := (div_lt_iff₀ hc).mp h2
    dsimp only [p]; push_cast; linarith
  obtain ⟨C, hC⟩ := h (p : ℝ) (Nat.cast_nonneg p) i
  let M : ℝ := max C 0
  have h_eps : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in Filter.atTop, |T t ω i| / (t : ℝ) ^ c < ε := fun ε hε ↦ by
    let E : ℕ → Set Ω := fun t ↦ if t = 0 then ∅ else {ω | ε ≤ |T t ω i| / (t : ℝ) ^ c}
    have hbound : ∀ t : ℕ,
        P (E t) ≤ ENNReal.ofReal ((M / ε ^ p) * (t : ℝ) ^ (-((p : ℝ) * c))) := fun t ↦ by
      by_cases ht : t = 0
      · subst ht; simp [E]
      · simp only [E, ite_eq_right_iff.mpr fun hp ↦ absurd hp ht]
        have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
        have htc_pos : 0 < (t : ℝ) ^ c := Real.rpow_pos_of_pos ht_pos c
        let a : ℝ := (ε * (t : ℝ) ^ c) ^ p
        have ha_pos : 0 < a := pow_pos (mul_pos hε htc_pos) p
        have hset : {ω | ε ≤ |T t ω i| / (t : ℝ) ^ c} ⊆
            {ω | ENNReal.ofReal a ≤ ENNReal.ofReal ((T t ω i) ^ (p : ℝ))} := fun ω hω ↦ by
          rw [mem_ofPred, le_div_iff₀ htc_pos] at hω; rw [mem_ofPred]
          have hpow : a ≤ |T t ω i| ^ p := pow_le_pow_left₀ (by positivity) hω p
          have heven : |T t ω i| ^ p = (T t ω i) ^ (p : ℝ) := by
            rw [Real.rpow_natCast]; dsimp only [p]; rw [pow_mul, pow_mul, sq_abs]
          exact ENNReal.ofReal_le_ofReal (heven ▸ hpow)
        have hf_nn : ∀ ω, 0 ≤ (T t ω i) ^ (p : ℝ) := fun ω ↦ by
          rw [Real.rpow_natCast]; dsimp only [p]; rw [pow_mul]; positivity
        have hmarkov := mul_meas_ge_le_lintegral₀
          ((hC t).1.aemeasurable.ennreal_ofReal) (ENNReal.ofReal a)
        have hlint : (∫⁻ ω, ENNReal.ofReal ((T t ω i) ^ (p : ℝ)) ∂P) ≤ ENNReal.ofReal M := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hC t).1 (Filter.Eventually.of_forall hf_nn)]
          exact ENNReal.ofReal_le_ofReal ((hC t).2.trans (le_max_left C 0))
        have hmul_le : ENNReal.ofReal a * P {ω | ε ≤ |T t ω i| / (t : ℝ) ^ c} ≤ ENNReal.ofReal M :=
          (mul_le_mul_of_nonneg_left (measure_mono hset) zero_le).trans (hmarkov.trans hlint)
        have ha_ne_zero : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha_pos).ne'
        have hdiv : P {ω | ε ≤ |T t ω i| / (t : ℝ) ^ c} ≤ ENNReal.ofReal (M / a) := by
          rw [ENNReal.ofReal_div_of_pos ha_pos]
          exact (ENNReal.le_div_iff_mul_le (Or.inl ha_ne_zero) (Or.inl ENNReal.ofReal_ne_top)).mpr
            (mul_comm (ENNReal.ofReal a) _ ▸ hmul_le)
        refine hdiv.trans_eq (congrArg ENNReal.ofReal ?_)
        dsimp only [a]
        rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ c) p, ← Real.rpow_mul ht_pos.le,
          Real.rpow_neg ht_pos.le, mul_comm c (p : ℝ)]
        field_simp [ne_of_gt (pow_pos hε p)]
    have hsum_real : Summable (fun t : ℕ ↦ (M / ε ^ p) * (t : ℝ) ^ (-((p : ℝ) * c))) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    have htsum_lt : (∑' t : ℕ, P (E t)) ≠ ⊤ :=
      ne_top_of_le_ne_top hsum_real.tsum_ofReal_ne_top (tsum_le_tsum hbound)
    filter_upwards [ae_eventually_notMem htsum_lt] with ω hω
    filter_upwards [hω, Filter.eventually_ne_atTop 0] with t ht ht0
    simpa only [E, ite_eq_right_iff.mpr fun hp ↦ absurd hp ht0, mem_ofPred, not_le] using ht
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ h_eps (1 / ((k : ℝ) + 1)) (by positivity)] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk_lt : 1 / ((k : ℝ) + 1) < ε := (div_lt_iff₀ (by positivity)).mpr
    (((div_lt_iff₀ hε).mp (by linarith : 1 / ε < (k : ℝ) + 1)).trans_eq (mul_comm _ _))
  rcases Filter.eventually_atTop.mp (hω k) with ⟨N, hN⟩
  refine ⟨max N 1, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_right N 1) ht
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (Real.rpow_pos_of_pos (by positivity) c)]
  exact (hN t (le_trans (le_max_left N 1) ht)).trans hk_lt

/-- Strong stability implies stability (`c = 1` specialization). -/
theorem IsStronglyStableProcess.isStableProcess {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → Fin n → ℝ} (h : IsStronglyStableProcess P T) :
    IsStableProcess P T := by
  rw [isStableProcess_iff]; intro i
  filter_upwards [h.tendsto_div_rpow zero_lt_one i] with ω hω
  simpa only [Real.rpow_one] using hω

theorem IsQueueStronglyStable.tendsto_div_rpow {n m : ℕ} {p : StrategyProfile n m}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (h : IsQueueStronglyStable p μ lam)
    {c : ℝ} (hc : 0 < c) (i : Fin n) :
    ∀ᵐ ω ∂(queueMeasure p μ lam),
      Filter.Tendsto (fun t : ℕ ↦ queueAge t ω i / (t : ℝ) ^ c) Filter.atTop (nhds 0) :=
  IsStronglyStableProcess.tendsto_div_rpow h hc i

theorem IsQueueStronglyStable.isQueueStable {n m : ℕ} {p : StrategyProfile n m}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (h : IsQueueStronglyStable p μ lam) :
    IsQueueStable p μ lam :=
  IsStronglyStableProcess.isStableProcess h

end Papers.arxiv_2011_10205
