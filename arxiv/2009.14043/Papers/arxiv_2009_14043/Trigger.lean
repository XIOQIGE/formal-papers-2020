module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Joachim Boeckenhauer, Elisabet
   Burjons, Fabian Frei, Juraj Hromkovic, Henri Lotze, Peter Rossmanith, "Online Simple Knapsack
   with Reservation Costs", arXiv:2009.14043, https://arxiv.org/abs/2009.14043. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_14043.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Threshold-Trigger Framework (Algorithms 2 and 3)

This module formalizes the shared threshold-trigger online algorithm `triggerAlg α τ` underlying
both Algorithm 2 (`fig:Asub`, `τ = 1 / (2 + α)`) and Algorithm 3 (`fig:Alub`, `τ = 1 - α`) of
Boeckenhauer, Burjons, Frei, Hromkovic, Lotze, and Rossmanith, *Online Simple Knapsack with
Reservation Costs* (`arXiv:2009.14043`).

## Main definitions

* `triggerAlg`: deterministic online algorithm that reserves items while `x_k + (1 - α) R < τ`
  and otherwise packs `x_1, ..., x_k` optimally and stops.
* `IsTriggerAt`, `NoTrigger`: predicates classifying whether and where an instance triggers `τ`.

## Main results

* `triggerAlg_reservedSum_lt`: universal bound `R < τ / (1 - α)` unifying Lemmas `lem:res_size`
  and `lem:res_size_bigalpha`.
* `triggerAlg_isTriggerAt_gain`, `triggerAlg_noTrigger_gain`: exact gain formulas.
* `triggerAlg_isNonrejecting_of_opt_gt_reserved`: nonrejecting criterion for Algorithms 2 and 3.
* `triggerAlg_sort_prefix`: prefix-sorting theorem preserving trigger index, algorithm gain, and
  offline optimum (unifying Lemmas `lem:order` and `lem:order2`).
-/

public section

namespace Papers.arxiv_2009_14043

/-! ### Generic Threshold-Trigger Framework (Algorithms 2 and 3) -/

/-- Whether a prefix `hist` has already triggered the threshold `τ`: there is some step `j` in
`hist` with `hist[j] + (1 - α) * (hist.take j).sum ≥ τ`. -/
def hasTriggered (α τ : ℝ) (hist : List ℝ) : Prop :=
  ∃ j : Fin hist.length, τ ≤ hist[j] + (1 - α) * (hist.take j).sum

/-- Decision rule of the generic threshold-trigger algorithm (`Algorithm 2` and `Algorithm 3`):
* If a previous item already triggered `τ`, reject.
* Else if `x + (1 - α) * hist.sum < τ`, reserve `x`.
* Else (`x` triggers `τ`): pack `x` if `x` lies in some optimal packing of `hist ++ [x]`,
  otherwise reject `x`. -/
noncomputable def triggerDecide (α τ : ℝ) (hist : List ℝ) (x : ℝ) : Action := by
  classical
  exact if hasTriggered α τ hist then .reject
    else if x + (1 - α) * hist.sum < τ then .reserve
    else if triggerPackLast (hist ++ [x]) then .pack
    else .reject

/-- At most one item is ever permanently packed by `triggerDecide`, so capacity validity holds. -/
theorem triggerDecide_pack_valid (α τ : ℝ) (xs : List ℝ) (hxs : ValidInstance xs) :
    (∑ i ∈ Finset.univ.filter
      (fun i : Fin xs.length => triggerDecide α τ (xs.take i) xs[i] = .pack), xs[i]) ≤ 1 := by
  classical
  set P := Finset.univ.filter
    (fun i : Fin xs.length => triggerDecide α τ (xs.take i) xs[i] = .pack)
  have hsub : ∀ i ∈ P, ∀ j ∈ P, i = j := by
    intro i hi j hj
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hne
    have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hne
    have haux : ∀ a b : Fin xs.length,
        triggerDecide α τ (xs.take a) xs[a] = .pack →
        triggerDecide α τ (xs.take b) xs[b] = .pack →
        a < b → False := by
      intro a b ha hb hab
      have hnot_trig_b : ¬ hasTriggered α τ (xs.take b) := by
        intro htr; simp [triggerDecide, htr] at hb
      have hnot_trig_a : ¬ hasTriggered α τ (xs.take a) := by
        intro htr; simp [triggerDecide, htr] at ha
      have hge_a : τ ≤ xs[a] + (1 - α) * (xs.take a).sum := by
        by_contra hlt_a
        push Not at hlt_a
        rw [Fin.getElem_fin] at hlt_a
        simp [triggerDecide, hnot_trig_a, hlt_a] at ha
      apply hnot_trig_b
      refine ⟨⟨a.val, by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hab, a.isLt⟩⟩, ?_⟩
      have hget : (xs.take b)[a.val]'(by
          rw [List.length_take]; exact Nat.lt_min.mpr ⟨hab, a.isLt⟩) = xs[a] := List.getElem_take
      have htake : (xs.take b).take a = xs.take a := by
        rw [List.take_take, Nat.min_eq_left hab.le]
      simpa [hget, htake] using hge_a
    rcases hlt_or with hij | hji
    · exact haux i j hi hj hij
    · exact haux j i hj hi hji
  rcases P.eq_empty_or_nonempty with hP | ⟨i, hi⟩
  · simp [hP]
  · have hPeq : P = {i} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun hj => hsub j hj i hi, fun h => h ▸ hi⟩
    rw [hPeq, Finset.sum_singleton]
    exact hxs.getElem_le_one i

/-- The generic threshold-trigger online algorithm `triggerAlg α τ`. -/
noncomputable def triggerAlg (α τ : ℝ) : OnlineAlgorithm :=
  OnlineAlgorithm.withOptimalFinal (triggerDecide α τ) (triggerDecide_pack_valid α τ)

/-- Action of `triggerAlg α τ` equals `triggerDecide α τ`. -/
theorem triggerAlg_action (α τ : ℝ) (xs : List ℝ) (i : Fin xs.length) :
    (triggerAlg α τ).action xs i = triggerDecide α τ (xs.take i) xs[i] :=
  OnlineAlgorithm.action_withOptimalFinal (triggerDecide α τ) (triggerDecide_pack_valid α τ) xs i

/-- Optimal-final inequality specialized to `triggerAlg α τ`. -/
theorem triggerAlg_le_finalPick {α τ : ℝ} {xs : List ℝ} (hxs : ValidInstance xs)
    {S : Finset (Fin xs.length)}
    (hS_sub : S ⊆ (triggerAlg α τ).reservedIndices xs)
    (hS_fit : (triggerAlg α τ).packedSum xs + packingSum xs S ≤ 1) :
    packingSum xs S ≤ packingSum xs ((triggerAlg α τ).finalPick xs) :=
  OnlineAlgorithm.le_finalPick_withOptimalFinal
    (triggerDecide α τ) (triggerDecide_pack_valid α τ) hxs hS_sub hS_fit

/-- Exact predicate for index `k : Fin xs.length` being the first triggering item of `xs`. -/
def IsTriggerAt (α τ : ℝ) (xs : List ℝ) (k : Fin xs.length) : Prop :=
  (∀ j : Fin xs.length, j < k → xs[j] + (1 - α) * (xs.take j).sum < τ) ∧
  τ ≤ xs[k] + (1 - α) * (xs.take k).sum

/-- Characterization of `IsTriggerAt`. -/
theorem isTriggerAt_iff {α τ : ℝ} {xs : List ℝ} {k : Fin xs.length} :
    IsTriggerAt α τ xs k ↔
      (∀ j : Fin xs.length, j < k → xs[j] + (1 - α) * (xs.take j).sum < τ) ∧
      τ ≤ xs[k] + (1 - α) * (xs.take k).sum := by rfl

/-- Predicate for no item in `xs` triggering `τ`. -/
def NoTrigger (α τ : ℝ) (xs : List ℝ) : Prop :=
  ∀ j : Fin xs.length, xs[j] + (1 - α) * (xs.take j).sum < τ

/-- Characterization of `NoTrigger`. -/
theorem noTrigger_iff {α τ : ℝ} {xs : List ℝ} :
    NoTrigger α τ xs ↔ ∀ j : Fin xs.length, xs[j] + (1 - α) * (xs.take j).sum < τ := by rfl

/-- Every instance either never triggers `τ` or has a unique first trigger index `k`. -/
theorem noTrigger_or_exists_isTriggerAt (α τ : ℝ) (xs : List ℝ) :
    NoTrigger α τ xs ∨ ∃ k : Fin xs.length, IsTriggerAt α τ xs k := by
  classical
  by_cases h : ∃ j : Fin xs.length, τ ≤ xs[j] + (1 - α) * (xs.take j).sum
  · right
    let S : Finset (Fin xs.length) :=
      Finset.univ.filter (fun j : Fin xs.length => τ ≤ xs[j] + (1 - α) * (xs.take j).sum)
    have hSne : S.Nonempty := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let k := S.min' hSne
    have hk_mem : k ∈ S := Finset.min'_mem S hSne
    refine ⟨k, ?_, (Finset.mem_filter.mp hk_mem).2⟩
    intro j hj
    by_contra hge
    push Not at hge
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩
    exact absurd (Finset.min'_le S j hj_mem) (not_le.mpr hj)
  · left
    push Not at h
    exact h

/-- Helper: `hasTriggered α τ (xs.take i)` holds iff some `j < i` satisfies the threshold. -/
theorem hasTriggered_take_iff (α τ : ℝ) (xs : List ℝ) (i : Fin xs.length) :
    hasTriggered α τ (xs.take i) ↔
      ∃ j : Fin xs.length, j < i ∧ τ ≤ xs[j] + (1 - α) * (xs.take j).sum := by
  constructor
  · rintro ⟨⟨j, hj⟩, hge⟩
    have hj_lt_i : j < i.val := by
      rw [List.length_take] at hj
      exact (Nat.lt_min.mp hj).1
    have hj_lt_len : j < xs.length := lt_trans hj_lt_i i.isLt
    refine ⟨⟨j, hj_lt_len⟩, hj_lt_i, ?_⟩
    have hget : (xs.take i)[j]'hj = xs[j] := List.getElem_take
    have htk : (xs.take i).take j = xs.take j := by
      rw [List.take_take, Nat.min_eq_left hj_lt_i.le]
    simpa [hget, htk] using hge
  · rintro ⟨j, hji, hge⟩
    have hj_len : j.val < (xs.take i).length := by
      rw [List.length_take]; exact Nat.lt_min.mpr ⟨hji, j.isLt⟩
    refine ⟨⟨j.val, hj_len⟩, ?_⟩
    have hget : (xs.take i)[j.val]'hj_len = xs[j] := List.getElem_take
    have htk : (xs.take i).take j.val = xs.take j.val := by
      rw [List.take_take, Nat.min_eq_left (le_of_lt hji)]
    simpa [hget, htk] using hge

/-- When no item triggers, `triggerAlg` reserves every item and packs nothing online. -/
theorem triggerAlg_noTrigger_indices {α τ : ℝ} {xs : List ℝ} (hnt : NoTrigger α τ xs) :
    (triggerAlg α τ).packedIndices xs = ∅ ∧
    (triggerAlg α τ).reservedIndices xs = Finset.univ := by
  classical
  have hact : ∀ i : Fin xs.length, (triggerAlg α τ).action xs i = .reserve := by
    intro i
    rw [triggerAlg_action]
    have hnot : ¬ hasTriggered α τ (xs.take i) := by
      rw [hasTriggered_take_iff]
      rintro ⟨j, _, hge⟩
      exact absurd hge (not_le.mpr (hnt j))
    have hlt := hnt i
    rw [Fin.getElem_fin] at hlt
    simp [triggerDecide, hnot, hlt]
  constructor
  · ext i; rw [OnlineAlgorithm.mem_packedIndices]; simp [hact i]
  · ext i; rw [OnlineAlgorithm.mem_reservedIndices]; simp [hact i]

/-- When `k` is the first trigger, `triggerAlg` reserves exactly `{j | j < k}`. -/
theorem triggerAlg_isTriggerAt_reserved {α τ : ℝ} {xs : List ℝ} {k : Fin xs.length}
    (htrig : IsTriggerAt α τ xs k) :
    (triggerAlg α τ).reservedIndices xs = Finset.univ.filter (fun j : Fin xs.length => j < k) := by
  classical
  ext i
  rw [OnlineAlgorithm.mem_reservedIndices, triggerAlg_action]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hres
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · have hnot : ¬ hasTriggered α τ (xs.take k) := by
        rw [hasTriggered_take_iff]
        rintro ⟨j, hjk, hjge⟩
        exact absurd hjge (not_le.mpr (htrig.1 j hjk))
      have hnotlt : ¬ (xs[k.val] + (1 - α) * (xs.take k).sum < τ) := not_lt.mpr htrig.2
      simp only [triggerDecide, hnot, ↓reduceIte, Fin.getElem_fin, hnotlt] at hres
      split_ifs at hres
    · have htr : hasTriggered α τ (xs.take i) := by
        rw [hasTriggered_take_iff]
        exact ⟨k, hlt, htrig.2⟩
      simp [triggerDecide, htr] at hres
  · intro hik
    have hnot : ¬ hasTriggered α τ (xs.take i) := by
      rw [hasTriggered_take_iff]
      rintro ⟨j, hji, hjge⟩
      exact absurd hjge (not_le.mpr (htrig.1 j (lt_trans hji hik)))
    have hlt := htrig.1 i hik
    rw [Fin.getElem_fin] at hlt
    simp [triggerDecide, hnot, hlt]

/-- Sum of `xs[j]` over `j < k` equals `(xs.take k).sum`. -/
theorem sum_filter_lt_eq_take_sum (xs : List ℝ) (k : Fin xs.length) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin xs.length => j < k), xs[j]) = (xs.take k).sum := by
  rw [← packingSum_univ (xs.take k), packingSum_eq_sum]
  refine Finset.sum_bij (fun j hj =>
      ⟨j.val, by
        rw [List.length_take]
        have hjk : j < k := (Finset.mem_filter.mp hj).2
        exact Nat.lt_min.mpr ⟨hjk, j.isLt⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
    (fun b _ => ?_)
    (fun j hj => ?_)
  · have hb_lt_k : b.val < k.val := lt_of_lt_of_le b.isLt (List.length_take_le k.val xs)
    exact ⟨⟨b.val, lt_trans hb_lt_k k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_lt_k⟩,
      Fin.ext rfl⟩
  · exact (List.getElem_take (xs := xs) (i := j.val) (j := k.val)
      (h := by
        rw [List.length_take]
        exact Nat.lt_min.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)).symm

/-- When `k` is the first trigger, `(triggerAlg α τ).reservedSum xs = (xs.take k).sum`. -/
theorem triggerAlg_isTriggerAt_reservedSum {α τ : ℝ} {xs : List ℝ} {k : Fin xs.length}
    (htrig : IsTriggerAt α τ xs k) :
    (triggerAlg α τ).reservedSum xs = (xs.take k).sum := by
  rw [OnlineAlgorithm.reservedSum_eq, packingSum_eq_sum,
    triggerAlg_isTriggerAt_reserved htrig, sum_filter_lt_eq_take_sum]

/-- Universal upper bound on reserved size in `triggerAlg α τ`: for `0 ≤ α < 1` and `0 < τ`,
`(triggerAlg α τ).reservedSum xs < τ / (1 - α)` on every valid instance `xs`.
This unifies Lemma `lem:res_size` (`τ = 1 / (2 + α)`) and Lemma `lem:res_size_bigalpha`
(`τ = 1 - α`). -/
theorem triggerAlg_reservedSum_lt {α τ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hτ : 0 < τ)
    {xs : List ℝ} (hxs : ValidInstance xs) :
    (triggerAlg α τ).reservedSum xs < τ / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [lt_div_iff₀ h1α]
  have hprefix : ∀ (m : ℕ) (hm : m ≤ xs.length),
      (∀ j : Fin xs.length, j.val < m → xs[j] + (1 - α) * (xs.take j).sum < τ) →
      (xs.take m).sum * (1 - α) < τ := by
    intro m hm hlt
    cases m with
    | zero => simpa using hτ
    | succ m' =>
      have hm' : m' < xs.length := Nat.lt_of_succ_le hm
      let idx : Fin xs.length := ⟨m', hm'⟩
      have hlast : xs[idx] + (1 - α) * (xs.take m').sum < τ := hlt idx (Nat.lt_succ_self m')
      have hsum : (xs.take (m' + 1)).sum = (xs.take m').sum + xs[idx] := by
        rw [List.take_succ_eq_append_getElem idx.isLt, List.sum_append, List.sum_singleton]; rfl
      have hx0 : 0 ≤ xs[idx] := hxs.getElem_nonneg idx
      rw [hsum]
      nlinarith
  rcases noTrigger_or_exists_isTriggerAt α τ xs with hnt | ⟨k, htrig⟩
  · have hres := (triggerAlg_noTrigger_indices hnt).2
    have hsum : (triggerAlg α τ).reservedSum xs = (xs.take xs.length).sum := by
      rw [OnlineAlgorithm.reservedSum_eq, hres, packingSum_univ, List.take_length]
    rw [hsum]
    exact hprefix xs.length le_rfl (fun j _ => hnt j)
  · rw [triggerAlg_isTriggerAt_reservedSum htrig]
    exact hprefix k.val (le_of_lt k.isLt) (fun j hj => htrig.1 j hj)

/-- When `k` is the first trigger, `triggerAlg` achieves exact gain
`optGain (xs.take (k + 1)) - α * (xs.take k).sum`. -/
theorem triggerAlg_isTriggerAt_gain {α τ : ℝ} {xs : List ℝ} (hxs : ValidInstance xs)
    {k : Fin xs.length} (htrig : IsTriggerAt α τ xs k) :
    (triggerAlg α τ).gain α xs = optGain (xs.take (k.val + 1)) - α * (xs.take k).sum := by
  classical
  have hres_eq := triggerAlg_isTriggerAt_reserved htrig
  have hres_sum := triggerAlg_isTriggerAt_reservedSum htrig
  have hact_lt : ∀ i : Fin xs.length, i < k → (triggerAlg α τ).action xs i = .reserve := by
    intro i hik
    have hi : i ∈ (triggerAlg α τ).reservedIndices xs := by
      rw [hres_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩
    exact OnlineAlgorithm.mem_reservedIndices.mp hi
  have hact_gt : ∀ i : Fin xs.length, k < i → (triggerAlg α τ).action xs i = .reject := by
    intro i hki
    rw [triggerAlg_action]
    have htr : hasTriggered α τ (xs.take i) := by
      rw [hasTriggered_take_iff]
      exact ⟨k, hki, htrig.2⟩
    simp [triggerDecide, htr]
  have hnot_trig_k : ¬ hasTriggered α τ (xs.take k) := by
    rw [hasTriggered_take_iff]
    rintro ⟨j, hjk, hjge⟩
    exact absurd hjge (not_le.mpr (htrig.1 j hjk))
  have hnot_lt_k : ¬ (xs[k.val] + (1 - α) * (xs.take k).sum < τ) := not_lt.mpr htrig.2
  have hact_k : (triggerAlg α τ).action xs k =
      if triggerPackLast (xs.take (k.val + 1)) then .pack else .reject := by
    rw [triggerAlg_action]
    unfold triggerDecide
    simp only [hnot_trig_k, ↓reduceIte, Fin.getElem_fin, hnot_lt_k]
    have htk := List.take_succ_eq_append_getElem k.isLt
    simp only [← htk]
  have hlen_tk : (xs.take (k.val + 1)).length = k.val + 1 := by
    rw [List.length_take]; exact Nat.min_eq_left k.isLt
  let emb : Fin (xs.take (k.val + 1)).length ↪ Fin xs.length :=
    ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt (List.length_take_le' (k.val + 1) xs)⟩,
      fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hemb_get : ∀ j : Fin (xs.take (k.val + 1)).length, xs[emb j] = (xs.take (k.val + 1))[j] :=
    fun j => (List.getElem_take (xs := xs) (i := j.val) (j := k.val + 1) (h := j.isLt)).symm
  rw [OnlineAlgorithm.gain_eq, hres_sum]
  congr 1
  apply le_antisymm
  · have hsub_le : ∀ i ∈ (triggerAlg α τ).packedIndices xs ∪ (triggerAlg α τ).finalPick xs,
        i.val < (xs.take (k.val + 1)).length := by
      intro i hi
      rw [hlen_tk]
      rcases Finset.mem_union.mp hi with hp | hf
      · have hap : (triggerAlg α τ).action xs i = .pack := OnlineAlgorithm.mem_packedIndices.mp hp
        by_contra hge
        push Not at hge
        have hki : k < i := Nat.lt_of_succ_le hge
        rw [hact_gt i hki] at hap
        exact Action.noConfusion hap
      · have hr : i ∈ (triggerAlg α τ).reservedIndices xs :=
          (triggerAlg α τ).finalPick_subset_reservedIndices hxs hf
        rw [hres_eq] at hr
        have hik : i < k := (Finset.mem_filter.mp hr).2
        exact Nat.lt_succ_of_lt hik
    let S₀ := (triggerAlg α τ).packedIndices xs ∪ (triggerAlg α τ).finalPick xs
    let T : Finset (Fin (xs.take (k.val + 1)).length) :=
      S₀.attach.map ⟨fun x => ⟨x.1.val, hsub_le x.1 x.2⟩,
        fun a b h => Subtype.ext (Fin.ext (Fin.mk.inj h))⟩
    have hsumT : packingSum (xs.take (k.val + 1)) T = (triggerAlg α τ).finalPackedSum xs := by
      rw [(triggerAlg α τ).finalPackedSum_eq_union hxs, packingSum_eq_sum, packingSum_eq_sum]
      simp only [T, S₀, Finset.sum_map]
      refine Finset.sum_bij (fun x _ => x.1) (fun x _ => x.2)
        (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩)
        (fun x _ => List.getElem_take)
    rw [← hsumT]
    exact le_optGain (hsumT.le.trans ((triggerAlg α τ).finalPackedSum_le_one hxs))
  · by_cases hpl : triggerPackLast (xs.take (k.val + 1))
    · have hp_eq : (triggerAlg α τ).packedIndices xs = {k} := by
        ext i
        rw [OnlineAlgorithm.mem_packedIndices, Finset.mem_singleton]
        constructor
        · intro hi
          rcases lt_trichotomy i k with hik | rfl | hki
          · rw [hact_lt i hik] at hi; exact Action.noConfusion hi
          · rfl
          · rw [hact_gt i hki] at hi; exact Action.noConfusion hi
        · rintro rfl; simp [hact_k, hpl]
      obtain ⟨S, ⟨hpos, hlast_mem⟩, hSle, hSeq⟩ := triggerPackLast_iff.mp hpl
      let lastIdx : Fin (xs.take (k.val + 1)).length :=
        ⟨(xs.take (k.val + 1)).length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
      have hlast_get : (xs.take (k.val + 1))[lastIdx] = xs[k] := by
        have h1 : (xs.take (k.val + 1))[lastIdx.val] = xs[lastIdx.val]'(lt_of_lt_of_le
            lastIdx.isLt (List.length_take_le' (k.val + 1) xs)) := List.getElem_take
        rw [Fin.getElem_fin, h1]
        congr 1
        simp [lastIdx, hlen_tk]
      let Rpick : Finset (Fin xs.length) := (S.erase lastIdx).map emb
      have hRpick_sub : Rpick ⊆ (triggerAlg α τ).reservedIndices xs := by
        intro i hi
        rw [hres_eq, Finset.mem_filter]
        refine ⟨Finset.mem_univ i, ?_⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        have hj_ne : j ≠ lastIdx := (Finset.mem_erase.mp hj).1
        have hj_lt : j.val < k.val + 1 := lt_of_lt_of_le j.isLt (List.length_take_le (k.val + 1) xs)
        have hj_ne_val : j.val ≠ k.val := by
          intro hval
          apply hj_ne
          apply Fin.ext
          simp [lastIdx, hlen_tk, hval]
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj_lt) hj_ne_val
      have hsum_split : xs[k] + packingSum xs Rpick = packingSum (xs.take (k.val + 1)) S := by
        have h1 : packingSum xs Rpick = packingSum (xs.take (k.val + 1)) (S.erase lastIdx) := by
          rw [packingSum_eq_sum, packingSum_eq_sum]; simp only [Rpick, Finset.sum_map]
          exact Finset.sum_congr rfl fun j _ => hemb_get j
        rw [h1, ← hlast_get]
        exact add_packingSum_erase _ hlast_mem
      have hp_sum : (triggerAlg α τ).packedSum xs = xs[k] := by
        rw [OnlineAlgorithm.packedSum_eq, hp_eq, packingSum_singleton]
      have hfit : (triggerAlg α τ).packedSum xs + packingSum xs Rpick ≤ 1 := by
        rw [hp_sum, hsum_split]; exact hSle
      have hle_pick := triggerAlg_le_finalPick hxs hRpick_sub hfit
      rw [OnlineAlgorithm.finalPackedSum_eq, ← hSeq, ← hsum_split, hp_sum]
      linarith
    · obtain ⟨S, hSle, hSeq⟩ := exists_optPacking (xs.take (k.val + 1))
      have hp_eq : (triggerAlg α τ).packedIndices xs = ∅ := by
        ext i
        rw [OnlineAlgorithm.mem_packedIndices]; simp only [Finset.notMem_empty, iff_false]
        rcases lt_trichotomy i k with hik | rfl | hki
        · rw [hact_lt i hik]; exact Action.noConfusion
        · simp [hact_k, hpl]
        · rw [hact_gt i hki]; exact Action.noConfusion
      let Rpick : Finset (Fin xs.length) := S.map emb
      have hRpick_sub : Rpick ⊆ (triggerAlg α τ).reservedIndices xs := by
        intro i hi
        rw [hres_eq, Finset.mem_filter]
        refine ⟨Finset.mem_univ i, ?_⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        have hj_lt : j.val < k.val + 1 := lt_of_lt_of_le j.isLt (List.length_take_le (k.val + 1) xs)
        have hj_ne_val : j.val ≠ k.val := by
          intro hval
          apply hpl; rw [triggerPackLast_iff]
          have hpos : 0 < (xs.take (k.val + 1)).length := by omega
          refine ⟨S, ⟨hpos, ?_⟩, hSle, hSeq⟩
          convert hj using 1
          apply Fin.ext
          simp [hlen_tk, hval]
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj_lt) hj_ne_val
      have hsum_eq : packingSum xs Rpick = packingSum (xs.take (k.val + 1)) S := by
        rw [packingSum_eq_sum, packingSum_eq_sum]; simp only [Rpick, Finset.sum_map]
        exact Finset.sum_congr rfl fun j _ => hemb_get j
      have hp_sum : (triggerAlg α τ).packedSum xs = 0 := by
        rw [OnlineAlgorithm.packedSum_eq, hp_eq, packingSum_empty]
      have hfit : (triggerAlg α τ).packedSum xs + packingSum xs Rpick ≤ 1 := by
        rw [hp_sum, zero_add, hsum_eq]; exact hSle
      have hle_pick := triggerAlg_le_finalPick hxs hRpick_sub hfit
      rw [OnlineAlgorithm.finalPackedSum_eq, ← hSeq, ← hsum_eq, hp_sum, zero_add]
      exact hle_pick

/-- When no item triggers and `xs.sum ≤ 1`, `triggerAlg` achieves gain `(1 - α) * xs.sum`. -/
theorem triggerAlg_noTrigger_gain {α τ : ℝ} {xs : List ℝ} (hxs : ValidInstance xs)
    (hnt : NoTrigger α τ xs) (hsum : xs.sum ≤ 1) :
    (triggerAlg α τ).gain α xs = (1 - α) * xs.sum := by
  obtain ⟨hp, hr⟩ := triggerAlg_noTrigger_indices hnt
  have hp_sum : (triggerAlg α τ).packedSum xs = 0 := by
    rw [OnlineAlgorithm.packedSum_eq, hp, packingSum_empty]
  have hr_sum : (triggerAlg α τ).reservedSum xs = xs.sum := by
    rw [OnlineAlgorithm.reservedSum_eq, hr, packingSum_univ]
  have hle_pick := triggerAlg_le_finalPick hxs
    (S := Finset.univ) (by rw [hr]) (by rw [hp_sum, zero_add, packingSum_univ]; exact hsum)
  have hpick_le : packingSum xs ((triggerAlg α τ).finalPick xs) ≤ xs.sum := by
    rw [← packingSum_univ]
    exact packingSum_le_of_subset hxs (Finset.subset_univ _)
  have hpick_eq : packingSum xs ((triggerAlg α τ).finalPick xs) = xs.sum :=
    le_antisymm hpick_le (by rwa [packingSum_univ] at hle_pick)
  rw [OnlineAlgorithm.gain_eq, OnlineAlgorithm.finalPackedSum_eq,
    hp_sum, zero_add, hpick_eq, hr_sum]
  ring

private theorem triggerPackLast_of_opt_gt_reserved {xs : List ℝ} (hxs : ValidInstance xs)
    {k : Fin xs.length} (hgt : (xs.take k).sum < optGain (xs.take (k.val + 1))) :
    triggerPackLast (xs.take (k.val + 1)) := by
  obtain ⟨S, hSle, hSeq⟩ := exists_optPacking (xs.take (k.val + 1))
  have hlen_tk : (xs.take (k.val + 1)).length = k.val + 1 := by
    rw [List.length_take]; exact Nat.min_eq_left k.isLt
  have hpos : 0 < (xs.take (k.val + 1)).length := by omega
  let lastIdx : Fin (xs.take (k.val + 1)).length :=
    ⟨(xs.take (k.val + 1)).length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  rw [triggerPackLast_iff]
  refine ⟨S, ⟨hpos, ?_⟩, hSle, hSeq⟩
  change lastIdx ∈ S
  by_contra hnotmem
  have hsum_le : packingSum (xs.take (k.val + 1)) S ≤ (xs.take k).sum := by
    have htk : (xs.take k).sum =
        ∑ j ∈ Finset.univ.erase lastIdx, (xs.take (k.val + 1))[j] := by
      rw [← packingSum_univ (xs.take k), packingSum_eq_sum]
      have hlen_k : (xs.take k).length = k.val := by
        rw [List.length_take]; exact Nat.min_eq_left (le_of_lt k.isLt)
      refine Finset.sum_bij
        (fun j _ => (⟨j.val, by
          have hj : j.val < k.val := lt_of_lt_of_le j.isLt (List.length_take_le k.val xs)
          omega⟩ : Fin (xs.take (k.val + 1)).length))
        (fun j _ => ?_) (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
        (fun b hb => ?_) (fun j _ => ?_)
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hj : j.val < k.val := lt_of_lt_of_le j.isLt (List.length_take_le k.val xs)
        have := congrArg Fin.val heq
        simp [lastIdx, hlen_tk] at this
        omega
      · have hbne : b.val ≠ k.val := by
          intro hval
          apply (Finset.mem_erase.mp hb).1
          apply Fin.ext; simp [lastIdx, hlen_tk, hval]
        have hblt : b.val < k.val := by
          have hb1 : b.val < k.val + 1 :=
            lt_of_lt_of_le b.isLt (List.length_take_le (k.val + 1) xs)
          omega
        exact ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · simp only [Fin.getElem_fin, List.getElem_take]
    rw [packingSum_eq_sum, htk]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ =>
      (hxs.take (k.val + 1)).getElem_nonneg j)
    intro j hj
    rw [Finset.mem_erase]
    exact ⟨fun heq => hnotmem (heq ▸ hj), Finset.mem_univ j⟩
  linarith

/-- If `triggerAlg α τ` strictly beats `R` whenever `k` triggers, then `triggerAlg α τ` is
nonrejecting. -/
theorem triggerAlg_isNonrejecting_of_opt_gt_reserved {α τ : ℝ}
    (hgt : ∀ (xs : List ℝ), ValidInstance xs → ∀ (k : Fin xs.length),
      IsTriggerAt α τ xs k → (xs.take k).sum < optGain (xs.take (k.val + 1))) :
    (triggerAlg α τ).IsNonrejecting := by
  classical
  rw [OnlineAlgorithm.isNonrejecting_iff]
  intro xs hxs i hnopack
  rw [triggerAlg_action]
  have hnot_trig : ¬ hasTriggered α τ (xs.take i) := by
    intro htr
    rw [hasTriggered_take_iff] at htr
    rcases noTrigger_or_exists_isTriggerAt α τ xs with hnt | ⟨k, htrig⟩
    · obtain ⟨j, _, hjge⟩ := htr
      exact absurd hjge (not_le.mpr (hnt j))
    · have hki : k < i := by
        obtain ⟨j, hji, hjge⟩ := htr
        by_contra hge
        push Not at hge
        exact absurd hjge (not_le.mpr (htrig.1 j (lt_of_lt_of_le hji hge)))
      have hpack_k : (triggerAlg α τ).action xs k = .pack := by
        rw [triggerAlg_action]
        have hntk : ¬ hasTriggered α τ (xs.take k) := by
          rw [hasTriggered_take_iff]
          rintro ⟨j, hjk, hjge⟩
          exact absurd hjge (not_le.mpr (htrig.1 j hjk))
        have hnotltk : ¬ (xs[k.val] + (1 - α) * (xs.take k).sum < τ) := not_lt.mpr htrig.2
        have hpl := triggerPackLast_of_opt_gt_reserved hxs (hgt xs hxs k htrig)
        have htk := List.take_succ_eq_append_getElem k.isLt
        unfold triggerDecide
        simp only [hntk, ↓reduceIte, Fin.getElem_fin, hnotltk, ← htk, hpl]
      exact hnopack k hki hpack_k
  by_cases hlt : xs[i.val] + (1 - α) * (xs.take i).sum < τ
  · unfold triggerDecide
    simp [hnot_trig, Fin.getElem_fin, hlt]
  · push Not at hlt
    have htrig_i : IsTriggerAt α τ xs i := by
      refine ⟨fun j hji => ?_, hlt⟩
      by_contra hjge
      push Not at hjge
      exact hnot_trig ((hasTriggered_take_iff α τ xs i).mpr ⟨j, hji, hjge⟩)
    have hpl := triggerPackLast_of_opt_gt_reserved hxs (hgt xs hxs i htrig_i)
    have hnotlt : ¬ (xs[i.val] + (1 - α) * (xs.take i).sum < τ) := not_lt.mpr hlt
    have htk := List.take_succ_eq_append_getElem i.isLt
    unfold triggerDecide
    simp only [hnot_trig, ↓reduceIte, Fin.getElem_fin, hnotlt, ← htk, hpl]
    exact Action.noConfusion

/-! ### Prefix-Sorting Lemma (Unified Engine for Lemmas `lem:order` and `lem:order2`) -/

/-- Swap adjacent elements at indices `i` and `i + 1` in a list. -/
private def swapAdj (xs : List ℝ) (i : ℕ) : List ℝ :=
  if h : i + 1 < xs.length then
    xs.take i ++ [xs[i + 1], xs[i]] ++ xs.drop (i + 2)
  else xs

private theorem swapAdj_eq {xs : List ℝ} {i : ℕ} (h : i + 1 < xs.length) :
    swapAdj xs i = xs.take i ++ [xs[i + 1], xs[i]] ++ xs.drop (i + 2) := by
  simp [swapAdj, h]

private theorem list_split_adj {xs : List ℝ} {i : ℕ} (h : i + 1 < xs.length) :
    xs = xs.take i ++ [xs[i], xs[i + 1]] ++ xs.drop (i + 2) := by
  have h1 : i < xs.length := Nat.lt_of_succ_lt h
  have ha : xs.take i ++ [xs[i]] = xs.take (i + 1) :=
    (List.take_succ_eq_append_getElem h1).symm
  have hb : xs.take (i + 1) ++ [xs[i + 1]] = xs.take (i + 2) :=
    (List.take_succ_eq_append_getElem h).symm
  calc xs = xs.take (i + 2) ++ xs.drop (i + 2) := (List.take_append_drop (i + 2) xs).symm
    _ = (xs.take (i + 1) ++ [xs[i + 1]]) ++ xs.drop (i + 2) := by rw [← hb]
    _ = ((xs.take i ++ [xs[i]]) ++ [xs[i + 1]]) ++ xs.drop (i + 2) := by rw [← ha]
    _ = xs.take i ++ [xs[i], xs[i + 1]] ++ xs.drop (i + 2) := by simp [List.append_assoc]

private theorem swapAdj_length (xs : List ℝ) (i : ℕ) : (swapAdj xs i).length = xs.length := by
  unfold swapAdj
  split_ifs with h
  · simp; omega
  · rfl

private theorem swapAdj_perm (xs : List ℝ) (i : ℕ) : (swapAdj xs i).Perm xs := by
  unfold swapAdj
  split_ifs with h
  · conv_rhs => rw [list_split_adj h]
    exact ((List.Perm.swap xs[i] xs[i + 1] []).append_left (xs.take i)).append_right _
  · exact List.Perm.refl xs

private theorem swapAdj_take_perm {xs : List ℝ} {i m : ℕ} (hi : i + 1 < m) (hm : m ≤ xs.length) :
    ((swapAdj xs i).take m).Perm (xs.take m) := by
  have h1 : i + 1 < xs.length := lt_of_lt_of_le hi hm
  have hlen1 : (xs.take i ++ [xs[i + 1], xs[i]]).length = i + 2 := by simp; omega
  have hlen2 : (xs.take i ++ [xs[i], xs[i + 1]]).length = i + 2 := by simp; omega
  have hL : (xs.take i ++ [xs[i + 1], xs[i]] ++ xs.drop (i + 2)).take m =
      (xs.take i ++ [xs[i + 1], xs[i]]) ++ (xs.drop (i + 2)).take (m - (i + 2)) := by
    rw [List.take_append, hlen1, List.take_of_length_le (by omega)]
  have hR : (xs.take i ++ [xs[i], xs[i + 1]] ++ xs.drop (i + 2)).take m =
      (xs.take i ++ [xs[i], xs[i + 1]]) ++ (xs.drop (i + 2)).take (m - (i + 2)) := by
    rw [List.take_append, hlen2, List.take_of_length_le (by omega)]
  rw [swapAdj_eq h1, hL]
  conv_rhs => rw [list_split_adj h1]
  rw [hR]
  exact ((List.Perm.swap xs[i] xs[i + 1] []).append_left (xs.take i)).append_right _

private theorem swapAdj_drop_eq {xs : List ℝ} {i m : ℕ} (hi : i + 1 < m) (hm : m ≤ xs.length) :
    (swapAdj xs i).drop m = xs.drop m := by
  have h1 : i + 1 < xs.length := lt_of_lt_of_le hi hm
  have hlen1 : (xs.take i ++ [xs[i + 1], xs[i]]).length = i + 2 := by simp; omega
  have hlen2 : (xs.take i ++ [xs[i], xs[i + 1]]).length = i + 2 := by simp; omega
  have hL : (xs.take i ++ [xs[i + 1], xs[i]] ++ xs.drop (i + 2)).drop m =
      (xs.drop (i + 2)).drop (m - (i + 2)) := by
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hlen1]
  have hR : (xs.take i ++ [xs[i], xs[i + 1]] ++ xs.drop (i + 2)).drop m =
      (xs.drop (i + 2)).drop (m - (i + 2)) := by
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hlen2]
  rw [swapAdj_eq h1, hL]
  conv_rhs => rw [list_split_adj h1]
  rw [hR]

private theorem swapAdj_getElem {xs : List ℝ} {i : ℕ} (h : i + 1 < xs.length)
    (j : ℕ) (hj : j < (swapAdj xs i).length) :
    (swapAdj xs i)[j]'hj =
      if j = i then xs[i + 1]'h
      else if j = i + 1 then xs[i]'(Nat.lt_of_succ_lt h)
      else xs[j]'((swapAdj_length xs i) ▸ hj) := by
  have hjx : j < xs.length := (swapAdj_length xs i) ▸ hj
  have hlen_ti : (xs.take i).length = i := by simp; omega
  have hlen_pre : (xs.take i ++ [xs[i + 1], xs[i]]).length = i + 2 := by simp; omega
  have heq := swapAdj_eq h
  have hget : (swapAdj xs i)[j]'hj =
      (xs.take i ++ [xs[i + 1], xs[i]] ++ xs.drop (i + 2))[j]'(heq ▸ hj) := by
    congr 1
  rw [hget]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    simp [hlen_ti]
  · by_cases hji1 : j = i + 1
    · subst hji1
      simp only [hji, ↓reduceIte]
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp [hlen_ti]
    · simp only [hji, hji1, ↓reduceIte]
      by_cases hjlt : j < i
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take]
      · rw [List.getElem_append_right (by omega), List.getElem_drop]
        congr 1
        omega

/-- Swapping an adjacent inversion `xs[i] < xs[i + 1]` before the trigger index `k` preserves the
trigger index `k` (for any `0 < α ≤ 1` and any threshold `τ`). -/
private theorem swapAdj_preserves_trigger {α τ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {xs : List ℝ} (hxs : ValidInstance xs) {k : Fin xs.length}
    (htrig : IsTriggerAt α τ xs k) {i : ℕ} (hik : i + 1 < k.val)
    (hinv : xs[i]'(lt_trans (Nat.lt_of_succ_lt hik) k.isLt) <
      xs[i + 1]'(lt_trans hik k.isLt)) :
    IsTriggerAt α τ (swapAdj xs i) ⟨k.val, (swapAdj_length xs i).symm ▸ k.isLt⟩ := by
  have hi1 : i + 1 < xs.length := lt_trans hik k.isLt
  have hi0 : i < xs.length := Nat.lt_of_succ_lt hi1
  set ys := swapAdj xs i
  have hys_len : ys.length = xs.length := swapAdj_length xs i
  have htake_le : ∀ m (hm : m ≤ i), ys.take m = xs.take m := by
    intro m hm
    apply List.ext_getElem
    · simp [hys_len]
    · intro j hj1 hj2
      rw [List.getElem_take, List.getElem_take, swapAdj_getElem hi1]
      have hjm : j < m := by
        rw [List.length_take] at hj2; exact (Nat.lt_min.mp hj2).1
      simp [show j ≠ i by omega, show j ≠ i + 1 by omega]
  have htake_sum_ge : ∀ m (hm1 : i + 1 < m) (hm2 : m ≤ xs.length),
      (ys.take m).sum = (xs.take m).sum := fun m hm1 hm2 =>
    (swapAdj_take_perm hm1 hm2).sum_eq
  have htk_i1_ys : (ys.take (i + 1)).sum = (xs.take i).sum + xs[i + 1] := by
    rw [List.take_succ_eq_append_getElem (show i < ys.length by omega), List.sum_append,
      List.sum_singleton, htake_le i le_rfl]
    simp [ys, swapAdj_getElem hi1]
  have htk_i1_xs : (xs.take (i + 1)).sum = (xs.take i).sum + xs[i] := by
    rw [List.take_succ_eq_append_getElem hi0, List.sum_append, List.sum_singleton]
  have hxi_nonneg : 0 ≤ xs[i]'hi0 := hxs.getElem_nonneg ⟨i, hi0⟩
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hprev_i1 : xs[i + 1] + (1 - α) * ((xs.take i).sum + xs[i]) < τ := by
    rw [← htk_i1_xs]
    exact htrig.1 ⟨i + 1, hi1⟩ hik
  constructor
  · intro j hjk
    have hj_get := swapAdj_getElem hi1 j.val j.isLt
    change ys[j.val]'j.isLt + (1 - α) * (ys.take j.val).sum < τ
    by_cases hj_lt : j.val < i
    · have hne1 : j.val ≠ i := by omega
      have hne2 : j.val ≠ i + 1 := by omega
      rw [show ys[j.val]'j.isLt = xs[j.val]'(hys_len ▸ j.isLt) by
        simpa [ys, hne1, hne2] using hj_get]
      rw [htake_le j.val hj_lt.le]
      exact htrig.1 ⟨j.val, hys_len ▸ j.isLt⟩ hjk
    · by_cases hj_eq : j.val = i
      · have hjeq : ys[j.val]'j.isLt = xs[i + 1]'hi1 := by simpa [ys, hj_eq] using hj_get
        rw [hjeq, hj_eq, htake_le i le_rfl]
        nlinarith
      · by_cases hj_eq1 : j.val = i + 1
        · have hjeq : ys[j.val]'j.isLt = xs[i]'hi0 := by
            simpa [ys, hj_eq, hj_eq1] using hj_get
          rw [hjeq, hj_eq1, htk_i1_ys]
          nlinarith
        · have hj_gt : i + 1 < j.val := by omega
          have hjeq : ys[j.val]'j.isLt = xs[j.val]'(hys_len ▸ j.isLt) := by
            simpa [ys, hj_eq, hj_eq1] using hj_get
          rw [hjeq, htake_sum_ge j.val hj_gt (le_of_lt (hys_len ▸ j.isLt))]
          exact htrig.1 ⟨j.val, hys_len ▸ j.isLt⟩ hjk
  · change τ ≤ ys[k.val]'(hys_len.symm ▸ k.isLt) + (1 - α) * (ys.take k.val).sum
    have hkeq : ys[k.val]'(hys_len.symm ▸ k.isLt) = xs[k] := by
      have := swapAdj_getElem hi1 k.val (hys_len.symm ▸ k.isLt)
      simpa [ys, show k.val ≠ i by omega, show k.val ≠ i + 1 by omega] using this
    rw [hkeq, htake_sum_ge k.val hik (le_of_lt k.isLt)]
    exact htrig.2

/-- Number of inversions in the prefix `xs.take m` (pairs `i < j < m` with `xs[i] < xs[j]`). -/
private noncomputable def prefixInversions (xs : List ℝ) (m : ℕ) : ℕ := by
  classical
  exact ((Finset.range m ×ˢ Finset.range m).filter (fun p =>
    ∃ (hi : p.1 < xs.length) (hj : p.2 < xs.length),
      p.1 < p.2 ∧ xs[p.1]'hi < xs[p.2]'hj)).card

private theorem swapAdj_prefixInversions_lt {xs : List ℝ} {m i : ℕ} (hi : i + 1 < m)
    (hm : m ≤ xs.length)
    (hinv : xs[i]'(lt_of_lt_of_le (Nat.lt_of_succ_lt hi) hm) < xs[i + 1]'(lt_of_lt_of_le hi hm)) :
    prefixInversions (swapAdj xs i) m < prefixInversions xs m := by
  classical
  have hi1 : i + 1 < xs.length := lt_of_lt_of_le hi hm
  set ys := swapAdj xs i
  have hys_len : ys.length = xs.length := swapAdj_length xs i
  let f : ℕ → ℕ := fun a => if a = i then i + 1 else if a = i + 1 then i else a
  have hf_inv : ∀ a, f (f a) = a := by
    intro a; simp only [f]; split_ifs <;> omega
  have hf_range : ∀ a < m, f a < m := by
    intro a ha; simp only [f]; split_ifs <;> omega
  have hf_get : ∀ a (ha : a < xs.length), ys[a]'(hys_len.symm ▸ ha) =
      xs[f a]'(by simp only [f]; split_ifs <;> omega) := by
    intro a ha
    have h := swapAdj_getElem hi1 a (hys_len.symm ▸ ha)
    by_cases h1 : a = i
    · subst h1; simpa [f, ys] using h
    · by_cases h2 : a = i + 1
      · subst h2; simpa [f, ys, h1] using h
      · simpa [f, ys, h1, h2] using h
  set S_ys := (Finset.range m ×ˢ Finset.range m).filter (fun p =>
    ∃ (ha : p.1 < ys.length) (hb : p.2 < ys.length), p.1 < p.2 ∧ ys[p.1]'ha < ys[p.2]'hb)
  set S_xs := (Finset.range m ×ˢ Finset.range m).filter (fun p =>
    ∃ (ha : p.1 < xs.length) (hb : p.2 < xs.length), p.1 < p.2 ∧ xs[p.1]'ha < xs[p.2]'hb)
  let g : ℕ × ℕ → ℕ × ℕ := fun p => (f p.1, f p.2)
  have hg_inj : Function.Injective g := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext (by rw [← hf_inv a₁, ← hf_inv a₂, h.1])
      (by rw [← hf_inv b₁, ← hf_inv b₂, h.2])
  have hg_maps : S_ys.image g ⊆ S_xs.erase (i, i + 1) := by
    intro q hq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hq
    simp only [S_ys, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    obtain ⟨⟨ha_m, hb_m⟩, ha_len, hb_len, hab_lt, hval_lt⟩ := hab
    have ha_x : a < xs.length := hys_len ▸ ha_len
    have hb_x : b < xs.length := hys_len ▸ hb_len
    rw [hf_get a ha_x, hf_get b hb_x] at hval_lt
    have hnot_ii1 : ¬ (a = i ∧ b = i + 1) := by
      rintro ⟨rfl, rfl⟩
      simp only [f, ↓reduceIte, Nat.add_eq_left, one_ne_zero] at hval_lt
      linarith
    have hfab_lt : f a < f b := by
      simp only [f]
      split_ifs <;> omega
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · intro heq
      simp only [g, Prod.mk.injEq] at heq
      have h1 : a = f i := by rw [← hf_inv a, heq.1]
      have h2 : b = f (i + 1) := by rw [← hf_inv b, heq.2]
      have hfi : f i = i + 1 := by simp [f]
      have hfi1 : f (i + 1) = i := by simp [f]
      omega
    · simp only [S_xs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, g]
      exact ⟨⟨hf_range a ha_m, hf_range b hb_m⟩, by simp only [f]; split_ifs <;> omega,
        by simp only [f]; split_ifs <;> omega, hfab_lt, hval_lt⟩
  have hmem_ii1 : (i, i + 1) ∈ S_xs := by
    simp only [S_xs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨Nat.lt_of_succ_lt hi, hi⟩, Nat.lt_of_succ_lt hi1, hi1, Nat.lt_succ_self i, hinv⟩
  calc S_ys.card = (S_ys.image g).card := (Finset.card_image_of_injective S_ys hg_inj).symm
    _ ≤ (S_xs.erase (i, i + 1)).card := Finset.card_le_card hg_maps
    _ < S_xs.card := Finset.card_erase_lt_of_mem hmem_ii1

/-- Prefix-sorting theorem for `triggerAlg α τ`: given any valid instance `xs` triggering at `k`
with `0 < α ≤ 1`, there exists a valid instance `ys` such that:
1. `ys` has the same length as `xs`,
2. `ys.take k` is a permutation of `xs.take k` sorted in decreasing order,
3. `ys.drop k = xs.drop k` (so `ys[k] = xs[k]` and all items from `k` onward are unchanged),
4. `ys` triggers `triggerAlg α τ` at the same index `k`,
5. `(triggerAlg α τ).gain α ys = (triggerAlg α τ).gain α xs` and `optGain ys = optGain xs`.

This directly powers both Lemma `lem:order` (`τ = 1 / (2 + α)`) and Lemma `lem:order2`
(`τ = 1 - α`) without circularity or vacuity. -/
theorem triggerAlg_sort_prefix {α τ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {xs : List ℝ} (hxs : ValidInstance xs) {k : Fin xs.length}
    (htrig : IsTriggerAt α τ xs k) :
    ∃ (ys : List ℝ) (hlen : ys.length = xs.length),
      ValidInstance ys ∧
      (ys.take k.val).Perm (xs.take k.val) ∧
      ys.drop k.val = xs.drop k.val ∧
      (∀ i j : Fin ys.length, i.val < j.val → j.val < k.val → ys[j] ≤ ys[i]) ∧
      IsTriggerAt α τ ys ⟨k.val, hlen.symm ▸ k.isLt⟩ ∧
      (triggerAlg α τ).gain α ys = (triggerAlg α τ).gain α xs ∧
      optGain ys = optGain xs := by
  suffices h : ∀ (inv : ℕ) (xs : List ℝ), ValidInstance xs →
      ∀ (k : Fin xs.length), IsTriggerAt α τ xs k → prefixInversions xs k.val ≤ inv →
      ∃ (ys : List ℝ) (hlen : ys.length = xs.length),
        ValidInstance ys ∧
        (ys.take k.val).Perm (xs.take k.val) ∧
        ys.drop k.val = xs.drop k.val ∧
        (∀ i j : Fin ys.length, i.val < j.val → j.val < k.val → ys[j] ≤ ys[i]) ∧
        IsTriggerAt α τ ys ⟨k.val, hlen.symm ▸ k.isLt⟩ ∧
        (triggerAlg α τ).gain α ys = (triggerAlg α τ).gain α xs ∧
        optGain ys = optGain xs by
    exact h (prefixInversions xs k.val) xs hxs k htrig le_rfl
  intro inv
  induction inv with
  | zero =>
    intro xs hxs k htrig hinv0
    have hsorted : ∀ i j : Fin xs.length, i.val < j.val → j.val < k.val → xs[j] ≤ xs[i] := by
      intro i j hij hjk
      by_contra hlt
      push Not at hlt
      have hpos : 0 < prefixInversions xs k.val := by
        unfold prefixInversions
        refine Finset.card_pos.mpr ⟨(i.val, j.val), ?_⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨lt_trans hij hjk, hjk⟩, i.isLt, j.isLt, hij, hlt⟩
      omega
    exact ⟨xs, rfl, hxs, List.Perm.refl _, rfl, hsorted, htrig, rfl, rfl⟩
  | succ n ih =>
    intro xs hxs k htrig hinv_le
    by_cases hsorted : ∀ i : ℕ, (hi : i + 1 < k.val) →
        xs[i + 1]'(lt_trans hi k.isLt) ≤ xs[i]'(lt_trans (Nat.lt_of_succ_lt hi) k.isLt)
    · have hdec : ∀ i j : Fin xs.length, i.val < j.val → j.val < k.val → xs[j] ≤ xs[i] := by
        intro i j hij hjk
        have hstep : ∀ d, ∀ (a : ℕ), (ha : a + d < k.val) →
            xs[a + d]'(lt_trans ha k.isLt) ≤ xs[a]'(lt_trans (by omega) k.isLt) := by
          intro d
          induction d with
          | zero => intro a _; exact le_rfl
          | succ d' ihd =>
            intro a ha
            have h1 := hsorted (a + d') (by omega)
            have h2 := ihd a (by omega)
            exact h1.trans h2
        have hadd : i.val + (j.val - i.val) = j.val := by omega
        have hd := hstep (j.val - i.val) i.val (by omega)
        have hget_j : xs[i.val + (j.val - i.val)]'(lt_trans (by omega) k.isLt) = xs[j] := by
          simp only [Fin.getElem_fin]; congr 1
        rw [← hget_j]
        exact hd
      exact ⟨xs, rfl, hxs, List.Perm.refl _, rfl, hdec, htrig, rfl, rfl⟩
    · push Not at hsorted
      obtain ⟨i, hik, hinv⟩ := hsorted
      let xs' := swapAdj xs i
      have hlen' : xs'.length = xs.length := swapAdj_length xs i
      have hperm' : xs'.Perm xs := swapAdj_perm xs i
      have hxs' : ValidInstance xs' := hxs.perm hperm'.symm
      let k' : Fin xs'.length := ⟨k.val, hlen'.symm ▸ k.isLt⟩
      have htrig' : IsTriggerAt α τ xs' k' :=
        swapAdj_preserves_trigger hα0 hα1 hxs htrig hik hinv
      have hinv_lt : prefixInversions xs' k'.val < prefixInversions xs k.val :=
        swapAdj_prefixInversions_lt hik (le_of_lt k.isLt) hinv
      obtain ⟨ys, hlen_y, hys, htake_y, hdrop_y, hdec_y, htrig_y, hgain_y, hopt_y⟩ :=
        ih xs' hxs' k' htrig' (by omega)
      have htake_k' : (xs'.take k.val).Perm (xs.take k.val) :=
        swapAdj_take_perm hik (le_of_lt k.isLt)
      have htake_k1' : (xs'.take (k.val + 1)).Perm (xs.take (k.val + 1)) :=
        swapAdj_take_perm (Nat.lt_succ_of_lt hik) k.isLt
      have hdrop_k' : xs'.drop k.val = xs.drop k.val :=
        swapAdj_drop_eq hik (le_of_lt k.isLt)
      have hgain' : (triggerAlg α τ).gain α xs' = (triggerAlg α τ).gain α xs := by
        rw [triggerAlg_isTriggerAt_gain hxs' htrig', triggerAlg_isTriggerAt_gain hxs htrig,
          optGain_perm htake_k1', htake_k'.sum_eq]
      refine ⟨ys, hlen_y.trans hlen', hys, htake_y.trans htake_k',
        hdrop_y.trans hdrop_k', hdec_y, htrig_y, hgain_y.trans hgain',
        hopt_y.trans (optGain_perm hperm')⟩

end Papers.arxiv_2009_14043
