module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Fomin, Boris Goldengorin, "An
   efficient model for the preemptive single machine scheduling of equal-length jobs",
   arXiv:2012.08152, https://arxiv.org/abs/2012.08152. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08152.BLP
public import PaperLib.Optimization.Scheduling.Preemptive.EarliestDeadlineFirst

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LP-Rounding Heuristics, WSRPT, and Hall Feasibility

Formalization of Section 4.1 of Fomin and Goldengorin, *"An efficient model for the preemptive
single machine scheduling of equal-length jobs"* (`arXiv:2012.08152`), under standard Lean axioms:

1. **Integral vs. fractional job partition and integrality optimality**: `integralJobs`,
   `fractionalJobs`, `roundIntegralLP`, and `integral_lp_optimal`, showing that any LP-feasible
   solution with no fractional jobs rounds directly to an optimal BLP solution and schedule.
2. **Schedule construction primitives**: `scheduleIntegralJobs` and `scheduleEarliestSlots`.
3. **Algorithm 1 (`algorithm1Schedule`)**: estimates completion times from the final job-part LP
   variables, sorts fractional jobs by ascending `(estimatedCompletion, -w_j, j)`, and greedily
   assigns earliest available slots.
4. **Algorithm 2 (`algorithm2Schedule`)**: iteratively selects the lexicographically smallest
   `(t, j)` with $x_{jpt} > 0$ that can complete by slot $t$, falling back in Phase B to
   earliest-slot scheduling for remaining fractional jobs.
5. **WSRPT heuristic (`wsrptSchedule`)**: Weighted Shortest Remaining Processing Time rule
   maximizing $w_j / (p - \text{done}_j)$ at each unit time slot.
6. **No-forced-idle Hall feasibility**: `NoForcedIdle`, `HasPrefixSlackCapacity`,
   `noForcedIdle_total_of_scheduleEarliestSlots`, and full schedule feasibility
   (`algorithm1_feasible`, `algorithm2_feasible`, `wsrpt_feasible`).
-/

namespace Papers.arxiv_2012_08152

open scoped BigOperators

@[expose] public section

/-! ### Section 1: Integral vs. Fractional Job Partition and LP Integrality Optimality -/

/-- Set $J_I$ of jobs whose LP variables $x_{jkt}$ are all integral in $\{0, 1\}$
(`main.tex` lines 90, 357, 366, 477). -/
noncomputable def integralJobs (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) : Finset (Fin inst.n) := by
  classical
  exact Finset.univ.filter fun j : Fin inst.n ↦ ∀ k t, x j k t = 0 ∨ x j k t = 1

lemma integralJobs_def (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    integralJobs inst x =
      @Finset.filter (Fin inst.n) (fun j : Fin inst.n ↦ ∀ k t, x j k t = 0 ∨ x j k t = 1)
        (Classical.decPred _) Finset.univ := by
  classical
  ext j
  simp [integralJobs]

@[simp]
lemma mem_integralJobs_iff (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) (j : Fin inst.n) :
    j ∈ integralJobs inst x ↔ ∀ k t, x j k t = 0 ∨ x j k t = 1 := by
  classical
  simp [integralJobs]

/-- Set $J_F$ of jobs having at least one fractional LP variable (`main.tex` lines 357, 366). -/
noncomputable def fractionalJobs (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) : Finset (Fin inst.n) :=
  Finset.univ \ integralJobs inst x

lemma fractionalJobs_def (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    fractionalJobs inst x = Finset.univ \ integralJobs inst x :=
  rfl

@[simp]
lemma mem_fractionalJobs_iff (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) (j : Fin inst.n) :
    j ∈ fractionalJobs inst x ↔ ¬ ∀ k t, x j k t = 0 ∨ x j k t = 1 := by
  simp [fractionalJobs]

lemma disjoint_integralJobs_fractionalJobs (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    Disjoint (integralJobs inst x) (fractionalJobs inst x) :=
  Finset.disjoint_sdiff

lemma integralJobs_union_fractionalJobs (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    integralJobs inst x ∪ fractionalJobs inst x = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- Round a `{0, 1}`-valued LP solution to `ℕ` by mapping `1` to `1` and everything else to `0`. -/
noncomputable def roundIntegralLP (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ)
    (j : Fin inst.n) (k : Fin inst.p) (t : Fin inst.horizon) : ℕ :=
  @ite _ (x j k t = 1) (Classical.propDecidable _) 1 0

lemma roundIntegralLP_apply (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ)
    (j : Fin inst.n) (k : Fin inst.p) (t : Fin inst.horizon) :
    roundIntegralLP inst x j k t = @ite _ (x j k t = 1) (Classical.propDecidable _) 1 0 :=
  rfl

private lemma roundIntegralLP_cast_eq_of_mem {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    {j : Fin inst.n} (hj : j ∈ integralJobs inst x) (k : Fin inst.p) (t : Fin inst.horizon) :
    (roundIntegralLP inst x j k t : ℝ) = x j k t := by
  rcases (mem_integralJobs_iff inst x j).mp hj k t with h0 | h1
  · simp [roundIntegralLP, h0]
  · simp [roundIntegralLP, h1]

/-- **LP Integrality Optimality (`main.tex` lines 90, 477)**: if `x` is LP-feasible and has no
fractional jobs (`fractionalJobs inst x = ∅`), then `roundIntegralLP inst x` is BLP-feasible with
the exact same objective value; hence `blpToSchedule inst (roundIntegralLP inst x)` achieves TWCT
equal to `lpObjective inst x` and minimizes BLP objective among all `BLPFeasible` solutions. -/
theorem integral_lp_optimal {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hx : LPFeasible inst x) (hfrac : fractionalJobs inst x = ∅) :
    BLPFeasible inst (roundIntegralLP inst x) ∧
      (blpObjective inst (roundIntegralLP inst x) : ℝ) = lpObjective inst x ∧
      (noIdleTWCT inst (blpToSchedule inst (roundIntegralLP inst x)) : ℝ) = lpObjective inst x ∧
      ((∀ x', LPFeasible inst x' → lpObjective inst x ≤ lpObjective inst x') →
        ∀ y, BLPFeasible inst y →
          blpObjective inst (roundIntegralLP inst x) ≤ blpObjective inst y) := by
  have hall_int : ∀ j : Fin inst.n, j ∈ integralJobs inst x := by
    intro j
    have huniv : integralJobs inst x = Finset.univ := by
      rw [← integralJobs_union_fractionalJobs inst x, hfrac, Finset.union_empty]
    rw [huniv]; exact Finset.mem_univ j
  have hcast_eq : (fun j k t ↦ (roundIntegralLP inst x j k t : ℝ)) = x := by
    funext j k t; exact roundIntegralLP_cast_eq_of_mem (hall_int j) k t
  have hblp : BLPFeasible inst (roundIntegralLP inst x) := by
    refine ⟨by rw [hcast_eq]; exact hx, fun j k t ↦ ?_⟩
    dsimp only [roundIntegralLP]; split_ifs <;> decide
  have hobj : (blpObjective inst (roundIntegralLP inst x) : ℝ) = lpObjective inst x := by
    rw [← lpObjective_cast_eq_blpObjective, hcast_eq]
  have htwct :
      (noIdleTWCT inst (blpToSchedule inst (roundIntegralLP inst x)) : ℝ) = lpObjective inst x := by
    rw [blpToSchedule_objective hblp, hcast_eq]
  refine ⟨hblp, hobj, htwct, fun hopt y hy ↦ ?_⟩
  exact_mod_cast (show (blpObjective inst (roundIntegralLP inst x) : ℝ) ≤ blpObjective inst y from
    hobj ▸ lp_relaxation_lower_bound hopt hy)

/-! ### Section 2: Partial Schedule Construction Primitives -/

/-- Partial schedule assigning slot `t` to `some j` iff `j ∈ integralJobs inst x` and
`∃ k, x j k t = 1` (`main.tex` lines 358, 367). -/
noncomputable def scheduleIntegralJobs (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ)
    (t : Fin inst.horizon) : Option (Fin inst.n) := by
  classical
  exact ((Finset.univ.filter fun j : Fin inst.n ↦
    j ∈ integralJobs inst x ∧ ∃ k : Fin inst.p, x j k t = 1).sort (· ≤ ·)).head?

lemma scheduleIntegralJobs_def (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ)
    (t : Fin inst.horizon) :
    scheduleIntegralJobs inst x t =
      ((@Finset.filter (Fin inst.n)
          (fun j : Fin inst.n ↦ j ∈ integralJobs inst x ∧ ∃ k : Fin inst.p, x j k t = 1)
          (Classical.decPred _) Finset.univ).sort (· ≤ ·)).head? := by
  classical
  dsimp only [scheduleIntegralJobs]
  congr 2
  ext j
  simp

lemma unique_integral_jobPart_at_slot {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ} (hx : LPFeasible inst x)
    {t : Fin inst.horizon} {j₁ j₂ : Fin inst.n} {k₁ k₂ : Fin inst.p}
    (hx₁ : x j₁ k₁ t = 1) (hx₂ : x j₂ k₂ t = 1) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  by_cases hj : j₁ = j₂
  · subst hj
    refine ⟨rfl, ?_⟩
    by_contra hk
    have hle : x j₁ k₁ t + x j₁ k₂ t ≤ ∑ k : Fin inst.p, x j₁ k t := by
      rw [← Finset.sum_pair (f := fun k ↦ x j₁ k t) hk]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ ↦ hx.2.2.2.1 j₁ k t
    have hle2 : ∑ k : Fin inst.p, x j₁ k t ≤ ∑ j : Fin inst.n, ∑ k : Fin inst.p, x j k t :=
      Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hx.2.2.2.1 j k t)
        (Finset.mem_univ j₁)
    have hsum := hx.2.1 t
    linarith
  · exfalso
    have h1 : x j₁ k₁ t ≤ ∑ k : Fin inst.p, x j₁ k t :=
      Finset.single_le_sum (fun k _ ↦ hx.2.2.2.1 j₁ k t) (Finset.mem_univ k₁)
    have h2 : x j₂ k₂ t ≤ ∑ k : Fin inst.p, x j₂ k t :=
      Finset.single_le_sum (fun k _ ↦ hx.2.2.2.1 j₂ k t) (Finset.mem_univ k₂)
    have hle :
        (∑ k : Fin inst.p, x j₁ k t) + (∑ k : Fin inst.p, x j₂ k t) ≤
          ∑ j : Fin inst.n, ∑ k : Fin inst.p, x j k t := by
      rw [← Finset.sum_pair (f := fun j ↦ ∑ k : Fin inst.p, x j k t) hj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ ↦ Finset.sum_nonneg fun k _ ↦ hx.2.2.2.1 j k t
    have hsum := hx.2.1 t
    linarith

/-- Characterization of `scheduleIntegralJobs inst x t = some j` under LP feasibility. -/
theorem scheduleIntegralJobs_eq_some_iff {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ} (hx : LPFeasible inst x)
    (t : Fin inst.horizon) (j : Fin inst.n) :
    scheduleIntegralJobs inst x t = some j ↔
      j ∈ integralJobs inst x ∧ ∃ k : Fin inst.p, x j k t = 1 := by
  classical
  dsimp only [scheduleIntegralJobs]
  set S := Finset.univ.filter fun j' : Fin inst.n ↦
    j' ∈ integralJobs inst x ∧ ∃ k : Fin inst.p, x j' k t = 1
  refine ⟨fun h ↦ ?_, fun ⟨hj, k, hk⟩ ↦ ?_⟩
  · have hmem : j ∈ S.sort (· ≤ ·) := List.mem_of_head? h
    rw [Finset.mem_sort] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · have hsub : S ⊆ {j} := by
      intro j' hj'
      obtain ⟨_, _, k', hk'⟩ := Finset.mem_filter.mp hj'
      exact Finset.mem_singleton.mpr (unique_integral_jobPart_at_slot hx hk' hk).1
    have hEq : S = {j} := Finset.Subset.antisymm hsub
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, k, hk⟩))
    rw [hEq, Finset.sort_singleton]
    rfl

/-- Chronological list of free unit slots `t` eligible for job `j` (`u t = none ∧ r j ≤ t + 1`). -/
def eligibleFreeSlots (inst : EqualLengthInstance)
    (u : Fin inst.horizon → Option (Fin inst.n)) (j : Fin inst.n) :
    List (Fin inst.horizon) :=
  (List.finRange inst.horizon).filter fun t : Fin inst.horizon ↦
    decide ((u t).isNone ∧ inst.r j ≤ t.val + 1)

lemma eligibleFreeSlots_def (inst : EqualLengthInstance)
    (u : Fin inst.horizon → Option (Fin inst.n)) (j : Fin inst.n) :
    eligibleFreeSlots inst u j =
      (List.finRange inst.horizon).filter fun t : Fin inst.horizon ↦
        decide ((u t).isNone ∧ inst.r j ≤ t.val + 1) :=
  rfl

lemma mem_eligibleFreeSlots_iff (inst : EqualLengthInstance)
    (u : Fin inst.horizon → Option (Fin inst.n)) (j : Fin inst.n) (t : Fin inst.horizon) :
    t ∈ eligibleFreeSlots inst u j ↔ u t = none ∧ inst.r j ≤ t.val + 1 := by
  simp [eligibleFreeSlots]

lemma eligibleFreeSlots_nodup (inst : EqualLengthInstance)
    (u : Fin inst.horizon → Option (Fin inst.n)) (j : Fin inst.n) :
    (eligibleFreeSlots inst u j).Nodup :=
  (List.nodup_finRange _).filter _

/-- Greedily assigns `some j` to the `inst.p` earliest slots `t : Fin inst.horizon` with
`u t = none ∧ inst.r j ≤ t.val + 1` (or all available such slots if fewer than `inst.p`). -/
def scheduleEarliestSlots (inst : EqualLengthInstance)
    (u : Fin inst.horizon → Option (Fin inst.n)) (j : Fin inst.n)
    (t : Fin inst.horizon) : Option (Fin inst.n) :=
  if t ∈ (eligibleFreeSlots inst u j).take inst.p then some j else u t

lemma scheduleEarliestSlots_apply (inst : EqualLengthInstance)
    (u : Fin inst.horizon → Option (Fin inst.n)) (j : Fin inst.n) (t : Fin inst.horizon) :
    scheduleEarliestSlots inst u j t =
      if t ∈ (eligibleFreeSlots inst u j).take inst.p then some j else u t :=
  rfl

/-- Partial-schedule invariant used throughout Algorithm 1, Algorithm 2, and Hall feasibility:
jobs in `S` have `inst.p` slots each, jobs outside `S` have `0` slots, and every assigned slot
respects release dates. -/
def IsPartialValidSchedule (inst : EqualLengthInstance) (S : Finset (Fin inst.n))
    (u : Fin inst.horizon → Option (Fin inst.n)) : Prop :=
  (∀ j ∈ S, (Finset.univ.filter fun t : Fin inst.horizon ↦ u t = some j).card = inst.p) ∧
  (∀ j ∉ S, ∀ t : Fin inst.horizon, u t ≠ some j) ∧
  (∀ (t : Fin inst.horizon) (j : Fin inst.n), u t = some j → inst.r j ≤ t.val + 1)

lemma scheduleIntegralJobs_isPartialValidSchedule {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ} (hx : LPFeasible inst x) :
    IsPartialValidSchedule inst (integralJobs inst x) (scheduleIntegralJobs inst x) := by
  refine ⟨fun j hj ↦ ?_, fun j hj t ht ↦ hj ((scheduleIntegralJobs_eq_some_iff hx t j).mp ht).1,
    fun t j ht ↦ ?_⟩
  · have huniq : ∀ k : Fin inst.p, ∃! t : Fin inst.horizon, x j k t = 1 := by
      intro k
      have hsum := hx.1 j k
      obtain ⟨t₀, _, ht₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by linarith : ∑ t : Fin inst.horizon, x j k t ≠ 0)
      have ht₀ : x j k t₀ = 1 :=
        ((mem_integralJobs_iff inst x j).mp hj k t₀).resolve_left ht₀_ne
      refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
      by_contra hne
      have hle : x j k t + x j k t₀ ≤ ∑ s : Fin inst.horizon, x j k s := by
        rw [← Finset.sum_pair (f := fun s ↦ x j k s) hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun s _ _ ↦ hx.2.2.2.1 j k s
      linarith
    let slotOf : Fin inst.p → Fin inst.horizon := fun k ↦ Classical.choose (huniq k)
    have hslot_spec : ∀ k, x j k (slotOf k) = 1 := fun k ↦ (Classical.choose_spec (huniq k)).1
    have hinj : Function.Injective slotOf := fun k₁ k₂ heq ↦
      (unique_integral_jobPart_at_slot hx (heq ▸ hslot_spec k₁) (hslot_spec k₂)).2
    have hset :
        (Finset.univ.filter fun t : Fin inst.horizon ↦ scheduleIntegralJobs inst x t = some j) =
          Finset.univ.image slotOf := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        scheduleIntegralJobs_eq_some_iff hx]
      exact ⟨fun ⟨_, k, hk⟩ ↦ ⟨k, ((Classical.choose_spec (huniq k)).2 t hk).symm⟩,
        fun ⟨k, hk⟩ ↦ ⟨hj, k, hk ▸ hslot_spec k⟩⟩
    rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · obtain ⟨_, k, hk⟩ := (scheduleIntegralJobs_eq_some_iff hx t j).mp ht
    have hval := hx.2.2.2.2 j k t (by linarith)
    rw [isValidPartSlot_iff] at hval
    omega

lemma scheduleEarliestSlots_isPartialValidSchedule {inst : EqualLengthInstance}
    {S : Finset (Fin inst.n)} {u : Fin inst.horizon → Option (Fin inst.n)}
    (hu : IsPartialValidSchedule inst S u) {j₀ : Fin inst.n} (hj₀ : j₀ ∉ S)
    (hlen : inst.p ≤ (eligibleFreeSlots inst u j₀).length) :
    IsPartialValidSchedule inst (insert j₀ S) (scheduleEarliestSlots inst u j₀) := by
  let chosen := (eligibleFreeSlots inst u j₀).take inst.p
  have hchosen_mem : ∀ t ∈ chosen, u t = none ∧ inst.r j₀ ≤ t.val + 1 :=
    fun t ht ↦ (mem_eligibleFreeSlots_iff inst u j₀ t).mp (List.mem_of_mem_take ht)
  refine ⟨fun j hj ↦ ?_, fun j hj t ht ↦ ?_, fun t j ht ↦ ?_⟩
  · rcases Finset.mem_insert.mp hj with rfl | hjS
    · have hset :
          (Finset.univ.filter fun t : Fin inst.horizon ↦
            scheduleEarliestSlots inst u j t = some j) = chosen.toFinset := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        change (if t ∈ chosen then some j else u t) = some j ↔ t ∈ chosen
        by_cases ht : t ∈ chosen <;> simp [ht, hu.2.1 j hj₀ t]
      rw [hset, List.toFinset_card_of_nodup (eligibleFreeSlots_nodup inst u j).take,
        List.length_take_of_le hlen]
    · have hset :
          (Finset.univ.filter fun t : Fin inst.horizon ↦
            scheduleEarliestSlots inst u j₀ t = some j) =
            Finset.univ.filter fun t : Fin inst.horizon ↦ u t = some j := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (if t ∈ chosen then some j₀ else u t) = some j ↔ u t = some j
        by_cases ht : t ∈ chosen
        · have hjne : j₀ ≠ j := fun h ↦ hj₀ (h ▸ hjS)
          simp [ht, hjne, (hchosen_mem t ht).1]
        · simp [ht]
      rw [hset]; exact hu.1 j hjS
  · simp only [Finset.mem_insert, not_or] at hj
    dsimp only [scheduleEarliestSlots] at ht
    split_ifs at ht with htc
    · exact hj.1 (Option.some.inj ht).symm
    · exact hu.2.1 j hj.2 t ht
  · dsimp only [scheduleEarliestSlots] at ht
    split_ifs at ht with htc
    · cases ht; exact (hchosen_mem t htc).2
    · exact hu.2.2 t j ht

/-! ### Section 3: Algorithm 1 -/

/-- Estimated completion time of job `j` from LP solution `x` (`main.tex` line 359): greatest
1-indexed slot `t.val + 1` with `0 < x j ⟨inst.p - 1, inst.hp⟩ t` (or `0` if none). -/
noncomputable def estimatedCompletion (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) (j : Fin inst.n) : ℕ := by
  classical
  let kLast : Fin inst.p := ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩
  exact (Finset.univ.filter fun t : Fin inst.horizon ↦ 0 < x j kLast t).sup
    fun t : Fin inst.horizon ↦ t.val + 1

lemma estimatedCompletion_def (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) (j : Fin inst.n) :
    estimatedCompletion inst x j =
      (@Finset.filter (Fin inst.horizon)
        (fun t : Fin inst.horizon ↦ 0 < x j ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩ t)
        (Classical.decPred _) Finset.univ).sup fun t : Fin inst.horizon ↦ t.val + 1 :=
  rfl

lemma estimatedCompletion_le_horizon (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) (j : Fin inst.n) :
    estimatedCompletion inst x j ≤ inst.horizon := by
  classical
  dsimp only [estimatedCompletion]
  rw [Finset.sup_le_iff]
  exact fun t _ ↦ t.isLt

lemma le_estimatedCompletion_of_pos (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) (j : Fin inst.n)
    {t : Fin inst.horizon} (hpos : 0 < x j ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩ t) :
    t.val + 1 ≤ estimatedCompletion inst x j := by
  classical
  dsimp only [estimatedCompletion]
  exact Finset.le_sup (f := fun s : Fin inst.horizon ↦ s.val + 1) (by simp [hpos])

/-- Lexicographic sorting key `(estimatedCompletion, -w_j, j)` for Algorithm 1. -/
noncomputable def alg1Key (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) (j : Fin inst.n) :
    ℕ ×ₗ ℤ ×ₗ ℕ :=
  toLex (estimatedCompletion inst x j, toLex (-(inst.w j : ℤ), j.val))

lemma alg1Key_def (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) (j : Fin inst.n) :
    alg1Key inst x j =
      toLex (estimatedCompletion inst x j, toLex (-(inst.w j : ℤ), j.val)) :=
  rfl

/-- Fractional jobs `fractionalJobs inst x` sorted in ascending order of
`(estimatedCompletion inst x j, -(inst.w j : ℤ), j.val)` (`main.tex` line 360). -/
noncomputable def alg1JobOrder (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) : List (Fin inst.n) := by
  classical
  exact (((fractionalJobs inst x).image (alg1Key inst x)).sort (· ≤ ·)).pmap
    (fun p (hp : (ofLex (ofLex p).2).2 < inst.n) ↦ (⟨(ofLex (ofLex p).2).2, hp⟩ : Fin inst.n))
    (fun p hp ↦ by
      rw [Finset.mem_sort, Finset.mem_image] at hp
      rcases hp with ⟨j, _, rfl⟩
      exact j.isLt)

lemma alg1JobOrder_def (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    alg1JobOrder inst x =
      (((fractionalJobs inst x).image (alg1Key inst x)).sort (· ≤ ·)).pmap
        (fun p (hp : (ofLex (ofLex p).2).2 < inst.n) ↦ (⟨(ofLex (ofLex p).2).2, hp⟩ : Fin inst.n))
        (fun p hp ↦ by
          rw [Finset.mem_sort, Finset.mem_image] at hp
          rcases hp with ⟨j, _, rfl⟩
          exact j.isLt) := by
  classical
  dsimp only [alg1JobOrder]

lemma alg1JobOrder_nodup (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    (alg1JobOrder inst x).Nodup := by
  classical
  dsimp only [alg1JobOrder]
  have hpmap : ∀ (L : List (ℕ ×ₗ ℤ ×ₗ ℕ))
      (H : ∀ p ∈ L, (ofLex (ofLex p).2).2 < inst.n),
      L.Nodup → (∀ p ∈ L, p ∈ (fractionalJobs inst x).image (alg1Key inst x)) →
      (L.pmap (fun p (hp : (ofLex (ofLex p).2).2 < inst.n) ↦
        (⟨(ofLex (ofLex p).2).2, hp⟩ : Fin inst.n)) H).Nodup := by
    intro L
    induction L with
    | nil => intro _ _ _; exact List.nodup_nil
    | cons a L ih =>
      intro H hnd hsub
      rw [List.nodup_cons] at hnd
      rw [List.pmap, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih _ hnd.2 fun p hp ↦ hsub p (List.mem_cons_of_mem a hp)⟩
      rw [List.mem_pmap] at hmem
      rcases hmem with ⟨b, hb, heq⟩
      rcases Finset.mem_image.mp (hsub a List.mem_cons_self) with ⟨j₁, _, ha_eq⟩
      rcases Finset.mem_image.mp (hsub b (List.mem_cons_of_mem a hb)) with ⟨j₂, _, hb_eq⟩
      subst ha_eq hb_eq
      have hj : j₁ = j₂ := Fin.ext (congrArg Fin.val heq).symm
      subst hj
      exact hnd.1 hb
  exact hpmap _ _ (Finset.sort_nodup _ _) fun p hp ↦ (Finset.mem_sort _).mp hp

@[simp]
lemma mem_alg1JobOrder_iff (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) (j : Fin inst.n) :
    j ∈ alg1JobOrder inst x ↔ j ∈ fractionalJobs inst x := by
  classical
  dsimp only [alg1JobOrder]
  rw [List.mem_pmap]
  refine ⟨?_, fun hj ↦ ⟨alg1Key inst x j, ?_, by ext; rfl⟩⟩
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_sort, Finset.mem_image] at hp
    rcases hp with ⟨j', hj', rfl⟩
    exact hj'
  · rw [Finset.mem_sort, Finset.mem_image]
    exact ⟨j, hj, rfl⟩

/-- **Algorithm 1 (`main.tex` lines 354–361)**: schedules integral jobs as dictated by `x` and
folds `scheduleEarliestSlots inst` over `alg1JobOrder inst x`. -/
noncomputable def algorithm1Schedule (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    Fin inst.horizon → Option (Fin inst.n) :=
  (alg1JobOrder inst x).foldl (scheduleEarliestSlots inst) (scheduleIntegralJobs inst x)

lemma algorithm1Schedule_def (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    algorithm1Schedule inst x =
      (alg1JobOrder inst x).foldl (scheduleEarliestSlots inst) (scheduleIntegralJobs inst x) :=
  rfl

/-! ### Section 4: Algorithm 2 -/

/-- Whether job `j` has at least `inst.p` eligible free slots on or before `t` under `u`. -/
def canCompleteBy (inst : EqualLengthInstance)
    (u : Fin inst.horizon → Option (Fin inst.n)) (j : Fin inst.n) (t : Fin inst.horizon) : Prop :=
  inst.p ≤ (Finset.univ.filter fun s : Fin inst.horizon ↦
    s ≤ t ∧ u s = none ∧ inst.r j ≤ s.val + 1).card

lemma canCompleteBy_iff (inst : EqualLengthInstance)
    (u : Fin inst.horizon → Option (Fin inst.n)) (j : Fin inst.n) (t : Fin inst.horizon) :
    canCompleteBy inst u j t ↔
      inst.p ≤ (Finset.univ.filter fun s : Fin inst.horizon ↦
        s ≤ t ∧ u s = none ∧ inst.r j ≤ s.val + 1).card :=
  Iff.rfl

/-- Phase A loop of Algorithm 2 (`main.tex` lines 368–369). -/
noncomputable def alg2PhaseA (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    ℕ → (Fin inst.horizon → Option (Fin inst.n)) × Finset (Fin inst.n) ×
      Finset (Fin inst.horizon × Fin inst.n) →
    (Fin inst.horizon → Option (Fin inst.n)) × Finset (Fin inst.n)
  | 0, (u, rem, _) => (u, rem)
  | fuel + 1, (u, rem, forbidden) => by
    classical
    let kLast : Fin inst.p := ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩
    let cands : Finset (Fin inst.horizon × Fin inst.n) :=
      Finset.univ.filter fun tj ↦ tj.2 ∈ rem ∧ tj ∉ forbidden ∧ 0 < x tj.2 kLast tj.1
    exact if hne : cands.Nonempty then
      let tj := ofLex ((cands.image toLex).min' (hne.image toLex))
      if canCompleteBy inst u tj.2 tj.1 then
        alg2PhaseA inst x fuel (scheduleEarliestSlots inst u tj.2, rem.erase tj.2, forbidden)
      else
        alg2PhaseA inst x fuel (u, rem, insert tj forbidden)
    else
      (u, rem)

lemma alg2PhaseA_zero (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ)
    (u : Fin inst.horizon → Option (Fin inst.n)) (rem : Finset (Fin inst.n))
    (forbidden : Finset (Fin inst.horizon × Fin inst.n)) :
    alg2PhaseA inst x 0 (u, rem, forbidden) = (u, rem) :=
  rfl

lemma alg2PhaseA_succ (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ)
    (fuel : ℕ) (u : Fin inst.horizon → Option (Fin inst.n))
    (rem : Finset (Fin inst.n)) (forbidden : Finset (Fin inst.horizon × Fin inst.n)) :
    alg2PhaseA inst x (fuel + 1) (u, rem, forbidden) = by
      classical
      let kLast : Fin inst.p := ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩
      let cands : Finset (Fin inst.horizon × Fin inst.n) :=
        Finset.univ.filter fun tj ↦ tj.2 ∈ rem ∧ tj ∉ forbidden ∧ 0 < x tj.2 kLast tj.1
      exact if hne : cands.Nonempty then
        let tj := ofLex ((cands.image toLex).min' (hne.image toLex))
        if canCompleteBy inst u tj.2 tj.1 then
          alg2PhaseA inst x fuel (scheduleEarliestSlots inst u tj.2, rem.erase tj.2, forbidden)
        else
          alg2PhaseA inst x fuel (u, rem, insert tj forbidden)
      else
        (u, rem) := by
  classical
  dsimp only [alg2PhaseA]

/-- Phase B loop of Algorithm 2 (`main.tex` line 370). -/
noncomputable def alg2PhaseB (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    ℕ → (Fin inst.horizon → Option (Fin inst.n)) × Finset (Fin inst.n) →
    Fin inst.horizon → Option (Fin inst.n)
  | 0, (u, _) => u
  | fuel + 1, (u, rem) => by
    classical
    let kLast : Fin inst.p := ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩
    exact if hrem : rem.Nonempty then
      let cands : Finset (Fin inst.horizon × Fin inst.n) :=
        Finset.univ.filter fun tj ↦ tj.2 ∈ rem ∧ 0 < x tj.2 kLast tj.1
      let j : Fin inst.n :=
        if hc : cands.Nonempty then
          (ofLex ((cands.image toLex).min' (hc.image toLex))).2
        else
          rem.min' hrem
      alg2PhaseB inst x fuel (scheduleEarliestSlots inst u j, rem.erase j)
    else
      u

lemma alg2PhaseB_empty (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ)
    (fuel : ℕ) (u : Fin inst.horizon → Option (Fin inst.n)) :
    alg2PhaseB inst x fuel (u, ∅) = u := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    classical
    dsimp only [alg2PhaseB]
    simp

lemma alg2PhaseB_singleton (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) (fuel : ℕ)
    (u : Fin inst.horizon → Option (Fin inst.n)) (j₀ : Fin inst.n) :
    alg2PhaseB inst x (fuel + 1) (u, {j₀}) =
      alg2PhaseB inst x fuel (scheduleEarliestSlots inst u j₀, ∅) := by
  classical
  dsimp only [alg2PhaseB]
  have hne : ({j₀} : Finset (Fin inst.n)).Nonempty := Finset.singleton_nonempty j₀
  rw [dite_eq_left hne]
  set cands := Finset.univ.filter fun tj : Fin inst.horizon × Fin inst.n ↦
    tj.2 ∈ ({j₀} : Finset (Fin inst.n)) ∧
      0 < x tj.2 ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩ tj.1
  have hj : (if hc : cands.Nonempty then
      (ofLex ((cands.image toLex).min' (hc.image toLex))).2
    else ({j₀} : Finset (Fin inst.n)).min' hne) = j₀ := by
    split_ifs with hc
    · have hm := Finset.min'_mem (cands.image toLex) (hc.image toLex)
      rcases Finset.mem_image.mp hm with ⟨tj, htj, heq⟩
      have hmem := (Finset.mem_filter.mp htj).2.1
      rw [Finset.mem_singleton] at hmem
      have hj2 : (ofLex ((cands.image toLex).min' (hc.image toLex))).2 = tj.2 := by
        rw [← heq]; rfl
      exact hj2.trans hmem
    · exact Finset.min'_singleton j₀
  rw [hj, Finset.erase_singleton]

/-- **Algorithm 2 (`main.tex` lines 363–371)**: starts from `scheduleIntegralJobs inst x`, runs
Phase A (Steps 4–5) scheduling jobs whose last-part support slot `t` allows completion by `t`,
and runs Phase B (Step 6) scheduling any remaining fractional jobs to earliest available slots. -/
noncomputable def algorithm2Schedule (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    Fin inst.horizon → Option (Fin inst.n) :=
  let resA := alg2PhaseA inst x (inst.horizon * inst.n + inst.n)
    (scheduleIntegralJobs inst x, fractionalJobs inst x, ∅)
  alg2PhaseB inst x inst.n resA

lemma algorithm2Schedule_def (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    algorithm2Schedule inst x =
      alg2PhaseB inst x inst.n
        (alg2PhaseA inst x (inst.horizon * inst.n + inst.n)
          (scheduleIntegralJobs inst x, fractionalJobs inst x, ∅)) :=
  rfl

private lemma alg2PhaseA_exists_foldl (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ)
    (fuel : ℕ) (u : Fin inst.horizon → Option (Fin inst.n))
    (rem : Finset (Fin inst.n)) (forbidden : Finset (Fin inst.horizon × Fin inst.n)) :
    ∃ L : List (Fin inst.n),
      L.Nodup ∧ (∀ j ∈ L, j ∈ rem) ∧
      (alg2PhaseA inst x fuel (u, rem, forbidden)).2 = rem \ L.toFinset ∧
      (alg2PhaseA inst x fuel (u, rem, forbidden)).1 =
        L.foldl (scheduleEarliestSlots inst) u := by
  induction fuel generalizing u rem forbidden with
  | zero => exact ⟨[], List.nodup_nil, by simp, by simp [alg2PhaseA], rfl⟩
  | succ fuel ih =>
    classical
    dsimp only [alg2PhaseA]
    split_ifs with hne hcan
    · set cands := Finset.univ.filter fun tj : Fin inst.horizon × Fin inst.n ↦
        tj.2 ∈ rem ∧ tj ∉ forbidden ∧
          0 < x tj.2 ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩ tj.1
      set tj := ofLex ((cands.image toLex).min' (hne.image toLex))
      have htj_mem : tj ∈ cands := by
        rcases Finset.mem_image.mp (Finset.min'_mem (cands.image toLex) (hne.image toLex)) with
          ⟨p, hp, heq⟩
        have hpeq : tj = p := by dsimp only [tj]; rw [← heq]; rfl
        rwa [hpeq]
      have hj_rem : tj.2 ∈ rem := (Finset.mem_filter.mp htj_mem).2.1
      obtain ⟨L, hnd, hsub, hrem', hfold⟩ :=
        ih (scheduleEarliestSlots inst u tj.2) (rem.erase tj.2) forbidden
      refine ⟨tj.2 :: L, List.nodup_cons.mpr ⟨fun hmem ↦ ?_, hnd⟩, ?_, ?_, ?_⟩
      · have h := hsub tj.2 hmem; simp at h
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hjL
        · exact hj_rem
        · exact Finset.mem_of_mem_erase (hsub j hjL)
      · rw [hrem', List.toFinset_cons]
        ext j; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]; tauto
      · rw [hfold, List.foldl_cons]
    · exact ih u rem _
    · exact ⟨[], List.nodup_nil, by simp, by simp, rfl⟩

private lemma alg2PhaseB_exists_foldl (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ)
    (fuel : ℕ) (u : Fin inst.horizon → Option (Fin inst.n))
    (rem : Finset (Fin inst.n)) (hfuel : rem.card ≤ fuel) :
    ∃ L : List (Fin inst.n),
      L.Nodup ∧ L.toFinset = rem ∧
      alg2PhaseB inst x fuel (u, rem) = L.foldl (scheduleEarliestSlots inst) u := by
  induction fuel generalizing u rem with
  | zero =>
    have hemp : rem = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hfuel)
    subst hemp; exact ⟨[], List.nodup_nil, rfl, rfl⟩
  | succ fuel ih =>
    classical
    by_cases hrem : rem.Nonempty
    · set cands := Finset.univ.filter fun tj : Fin inst.horizon × Fin inst.n ↦
        tj.2 ∈ rem ∧ 0 < x tj.2 ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩ tj.1
      set j : Fin inst.n :=
        if hc : cands.Nonempty then
          (ofLex ((cands.image toLex).min' (hc.image toLex))).2
        else
          rem.min' hrem
      have hstep : alg2PhaseB inst x (fuel + 1) (u, rem) =
          alg2PhaseB inst x fuel (scheduleEarliestSlots inst u j, rem.erase j) := by
        dsimp only [alg2PhaseB]
        exact dite_eq_left hrem
      have hj_rem : j ∈ rem := by
        dsimp only [j]
        by_cases hc : cands.Nonempty
        · rw [dite_eq_left hc]
          rcases Finset.mem_image.mp (Finset.min'_mem (cands.image toLex) (hc.image toLex)) with
            ⟨p, hp, heq⟩
          have hpj : (ofLex ((cands.image toLex).min' (hc.image toLex))).2 = p.2 := by
            rw [← heq]; rfl
          rw [hpj]; exact (Finset.mem_filter.mp hp).2.1
        · rw [dite_eq_right hc]
          exact Finset.min'_mem rem hrem
      have hcard' : (rem.erase j).card ≤ fuel := by rw [Finset.card_erase_of_mem hj_rem]; omega
      obtain ⟨L, hnd, hset, hfold⟩ := ih (scheduleEarliestSlots inst u j) (rem.erase j) hcard'
      refine ⟨j :: L, List.nodup_cons.mpr ⟨fun hmem ↦ ?_, hnd⟩, ?_, ?_⟩
      · have h : j ∈ rem.erase j := hset ▸ List.mem_toFinset.mpr hmem; simp at h
      · rw [List.toFinset_cons, hset, Finset.insert_erase hj_rem]
      · rw [hstep, hfold, List.foldl_cons]
    · have hstep : alg2PhaseB inst x (fuel + 1) (u, rem) = u := by
        dsimp only [alg2PhaseB]
        exact dite_eq_right hrem
      rw [Finset.not_nonempty_iff_eq_empty] at hrem
      subst hrem
      exact ⟨[], List.nodup_nil, rfl, hstep⟩

lemma algorithm2Schedule_exists_foldl (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    ∃ L : List (Fin inst.n),
      L.Nodup ∧ L.toFinset = fractionalJobs inst x ∧
      algorithm2Schedule inst x =
        L.foldl (scheduleEarliestSlots inst) (scheduleIntegralJobs inst x) := by
  obtain ⟨L₁, hnd₁, hsub₁, hrem₁, hfold₁⟩ := alg2PhaseA_exists_foldl inst x
    (inst.horizon * inst.n + inst.n) (scheduleIntegralJobs inst x) (fractionalJobs inst x) ∅
  have hcard₂ : (alg2PhaseA inst x (inst.horizon * inst.n + inst.n)
      (scheduleIntegralJobs inst x, fractionalJobs inst x, ∅)).2.card ≤ inst.n :=
    le_trans (Finset.card_le_univ _) (by simp)
  obtain ⟨L₂, hnd₂, hset₂, hfold₂⟩ := alg2PhaseB_exists_foldl inst x inst.n
    (alg2PhaseA inst x (inst.horizon * inst.n + inst.n)
      (scheduleIntegralJobs inst x, fractionalJobs inst x, ∅)).1
    (alg2PhaseA inst x (inst.horizon * inst.n + inst.n)
      (scheduleIntegralJobs inst x, fractionalJobs inst x, ∅)).2 hcard₂
  refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd₁, hnd₂, fun j₁ hj₁ j₂ hj₂ heq ↦ ?_⟩
    subst heq
    have h1 : j₁ ∈ L₂.toFinset := List.mem_toFinset.mpr hj₂
    rw [hset₂, hrem₁, Finset.mem_sdiff, List.mem_toFinset] at h1
    exact h1.2 hj₁
  · rw [List.toFinset_append, hset₂, hrem₁]
    exact Finset.union_sdiff_of_subset fun j hj ↦ hsub₁ j (List.mem_toFinset.mp hj)
  · dsimp only [algorithm2Schedule]
    rw [hfold₂, hfold₁, List.foldl_append]


end

end Papers.arxiv_2012_08152
