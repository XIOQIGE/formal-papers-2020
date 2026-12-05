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

public import Papers.arxiv_2012_08152.IdleOptimality

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continuous-to-BLP Exactness, Schedule Normalization & Model Dimension Counts

Formalization of Sections 2 (monotone-objective no-idle representative and schedule
normalization) and 3 (variable/constraint counts and ILP = BLP equivalence) of Fomin and
Goldengorin, *"An efficient model for the preemptive single machine scheduling of equal-length
jobs"* (`arXiv:2012.08152`), under standard Lean axioms.
-/

namespace Papers.arxiv_2012_08152

open scoped BigOperators

@[expose] public section

/-! ### Part 1: Section 2 No-Idle Representative, Normalization & Continuous-to-BLP Exactness -/

private lemma le_unitCompletionSlot_of_getElem {J : Type*}
    {u : List (Option J)} {t : ℕ} (ht : t < u.length) {j : J} (hj : u[t] = some j) :
    t + 1 ≤ PreemptiveScheduling.unitCompletionSlot u j := by
  classical
  let s : PreemptiveScheduling.PreemptiveSlot J := ⟨(t : ℝ), (t : ℝ) + 1, j, lt_add_one (t : ℝ)⟩
  have hs : s ∈ (PreemptiveScheduling.ofUnitList u).slots :=
    (PreemptiveScheduling.ofUnitList_slots_mem_iff u s).mpr ⟨t, ht, j, hj, rfl, rfl, rfl⟩
  have hp_pos : 0 < (PreemptiveScheduling.ofUnitList u).procTime j := by
    rw [PreemptiveScheduling.procTime_ofUnitList, Nat.cast_pos, List.countP_pos_iff]
    exact ⟨u[t], List.getElem_mem ht, by simp [hj]⟩
  have hle : (t : ℝ) + 1 ≤ (PreemptiveScheduling.unitCompletionSlot u j : ℝ) := by
    rw [← PreemptiveScheduling.completionTime_ofUnitList]
    exact (PreemptiveScheduling.ofUnitList u).stop_le_completionTime hp_pos hs rfl
  exact_mod_cast hle

private lemma unitCompletionSlot_le_of_forall {J : Type*}
    {u : List (Option J)} {j : J} {m : ℕ}
    (h : ∀ (t : ℕ) (ht : t < u.length), u[t] = some j → t + 1 ≤ m) :
    PreemptiveScheduling.unitCompletionSlot u j ≤ m := by
  classical
  rcases Nat.eq_zero_or_pos (PreemptiveScheduling.unitCompletionSlot u j) with hz | hpos
  · omega
  · have hp_pos : 0 < (PreemptiveScheduling.ofUnitList u).procTime j := by
      by_contra hnp
      have hp0 : (PreemptiveScheduling.ofUnitList u).procTime j = 0 :=
        le_antisymm (not_lt.mp hnp) ((PreemptiveScheduling.ofUnitList u).procTime_nonneg j)
      have hct0 : (PreemptiveScheduling.ofUnitList u).completionTime j = 0 := by
        rw [PreemptiveScheduling.PreemptiveSchedule.completionTime_def]
        have hf : ((PreemptiveScheduling.ofUnitList u).slots.filter
            fun s ↦ decide (s.job = j)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro s hs hd
          rcases (PreemptiveScheduling.ofUnitList_slots_mem_iff u s).mp hs with
            ⟨t, ht, j', hget, _, _, hjb⟩
          have hcnt0 :
              u.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) = 0 := by
            rw [PreemptiveScheduling.procTime_ofUnitList, Nat.cast_eq_zero] at hp0
            exact hp0
          rw [List.countP_eq_zero] at hcnt0
          have hmem_l : u[t] ∈ u := List.getElem_mem ht
          have heq_j : u[t] = some j :=
            hget.trans (congrArg some (hjb.symm.trans (of_decide_eq_true hd)))
          exact absurd (@decide_eq_true _ (Classical.propDecidable _) heq_j) (hcnt0 u[t] hmem_l)
        simp [hf]
      rw [PreemptiveScheduling.completionTime_ofUnitList, Nat.cast_eq_zero] at hct0
      omega
    obtain ⟨s, hs, hjs, hct, _⟩ :=
      (PreemptiveScheduling.ofUnitList u).exists_last_slot_of_procTime_pos hp_pos
    rcases (PreemptiveScheduling.ofUnitList_slots_mem_iff u s).mp hs with
      ⟨b, hb, j', hget, _, hstop, hjb⟩
    have hct_eq : (PreemptiveScheduling.unitCompletionSlot u j : ℝ) = (b : ℝ) + 1 := by
      rw [← PreemptiveScheduling.completionTime_ofUnitList, hct, hstop]
    have hucs : PreemptiveScheduling.unitCompletionSlot u j = b + 1 := by exact_mod_cast hct_eq
    rw [hucs]
    exact h b hb (hget.trans (congrArg some (hjb.symm.trans hjs)))

private lemma countP_eq_of_set_swap {n : ℕ} (u : List (Option (Fin n)))
    {t₀ t₂ : ℕ} (ht₀ : t₀ < u.length) (ht₂ : t₂ < u.length) (hne : t₀ ≠ t₂)
    (hu₀ : u[t₀] = none) {j₀ : Fin n} (hu₂ : u[t₂] = some j₀) (j : Fin n) :
    ((u.set t₀ (some j₀)).set t₂ none).countP
        (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) =
      u.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) := by
  classical
  have hlen : ((u.set t₀ (some j₀)).set t₂ none).length = u.length := by simp
  have h1 := card_filter_fin_eq_countP ((u.set t₀ (some j₀)).set t₂ none) hlen
    (fun x ↦ @decide (x = some j) (Classical.propDecidable _))
  have h2 := card_filter_fin_eq_countP u rfl
    (fun x ↦ @decide (x = some j) (Classical.propDecidable _))
  rw [← h1, ← h2]
  let f : Fin u.length → Fin u.length := fun t ↦
    if t.val = t₀ then ⟨t₂, ht₂⟩ else if t.val = t₂ then ⟨t₀, ht₀⟩ else t
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
    · dsimp only [f] at hab
      split_ifs at hab with ha0 ha2 hb0 hb2 hb0' hb2'
      · ext; omega
      · have := congrArg Fin.val hab; dsimp only at this; omega
      · have := congrArg Fin.val hab; dsimp only at this; omega
      · have := congrArg Fin.val hab; dsimp only at this; omega
      · ext; omega
      · have := congrArg Fin.val hab; dsimp only at this; omega
      · have := congrArg Fin.val hab; dsimp only at this; omega
      · have := congrArg Fin.val hab; dsimp only at this; omega
      · exact hab
    · refine ⟨f b, ?_⟩
      by_cases hb0 : b.val = t₀
      · have hfb : f b = ⟨t₂, ht₂⟩ := by simp only [f, hb0, ↓reduceIte]
        rw [hfb]
        dsimp only [f]
        simp only [hne.symm, ↓reduceIte]
        exact Fin.ext hb0.symm
      · by_cases hb2 : b.val = t₂
        · have hfb : f b = ⟨t₀, ht₀⟩ := by
            simp only [f, hb0, ↓reduceIte]
            simp only [hb2, ↓reduceIte]
          rw [hfb]
          dsimp only [f]
          simp only [↓reduceIte]
          exact Fin.ext hb2.symm
        · have hfb : f b = b := by simp only [f, hb0, hb2, ↓reduceIte]
          rw [hfb]
          dsimp only [f]
          simp only [hb0, hb2, ↓reduceIte]
  refine Finset.card_bij (fun t _ ↦ f t) (fun t ht ↦ ?_) (fun a _ b _ hab ↦ hf_bij.1 hab)
    (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ht ⊢
    dsimp only [f]
    split_ifs with h0 h2
    · subst h0; rw [List.getElem_set_ne (Ne.symm hne), List.getElem_set_self] at ht
      simpa [hu₂] using ht
    · subst h2; rw [List.getElem_set_self] at ht
      simp at ht
    · rw [List.getElem_set_ne (Ne.symm h2), List.getElem_set_ne (Ne.symm h0)] at ht
      exact ht
  · obtain ⟨a, ha⟩ := hf_bij.2 b
    refine ⟨a, ?_, ha⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hb ⊢
    subst ha
    dsimp only [f] at hb ⊢
    by_cases h0 : a.val = t₀
    · simp only [h0, ↓reduceIte] at hb
      subst h0
      rw [List.getElem_set_ne (Ne.symm hne), List.getElem_set_self]
      simpa [hu₂] using hb
    · by_cases h2 : a.val = t₂
      · simp only [h0, ↓reduceIte] at hb
        simp only [h2, ↓reduceIte] at hb
        subst h2
        rw [List.getElem_set_self]
        simp [hu₀] at hb
      · simp only [h0, h2, ↓reduceIte] at hb
        rw [List.getElem_set_ne (Ne.symm h2), List.getElem_set_ne (Ne.symm h0)]
        exact hb

private lemma unitCompletionSlot_le_of_set_swap {n : ℕ} (u : List (Option (Fin n)))
    {t₀ t₂ : ℕ} (ht₀ : t₀ < u.length) (ht₂ : t₂ < u.length) (hlt : t₀ < t₂)
    {j₀ : Fin n} (hu₂ : u[t₂] = some j₀) (j : Fin n) :
    PreemptiveScheduling.unitCompletionSlot ((u.set t₀ (some j₀)).set t₂ none) j ≤
      PreemptiveScheduling.unitCompletionSlot u j := by
  refine unitCompletionSlot_le_of_forall fun i hi hget ↦ ?_
  have hi_u : i < u.length := by simpa using hi
  by_cases hi2 : i = t₂
  · subst hi2; rw [List.getElem_set_self] at hget; cases hget
  · by_cases hi0 : i = t₀
    · subst hi0
      rw [List.getElem_set_ne (Ne.symm hi2), List.getElem_set_self] at hget
      cases hget
      have hle_t2 := le_unitCompletionSlot_of_getElem ht₂ hu₂
      omega
    · rw [List.getElem_set_ne (Ne.symm hi2), List.getElem_set_ne (Ne.symm hi0)] at hget
      exact le_unitCompletionSlot_of_getElem hi_u hget

private lemma exists_no_idle_prefix_unitList (inst : EqualLengthInstance) (hNFI : NoForcedIdle inst)
    (u : List (Option (Fin inst.n)))
    (hfeas : PreemptiveScheduling.IsPreemptiveFeasible
      (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ)) (fun _ ↦ (inst.p : ℝ))
      (PreemptiveScheduling.ofUnitList u)) :
    ∃ u' : List (Option (Fin inst.n)),
      PreemptiveScheduling.IsPreemptiveFeasible
        (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ)) (fun _ ↦ (inst.p : ℝ))
        (PreemptiveScheduling.ofUnitList u') ∧
      (∀ t < inst.horizon, ∃ ht : t < u'.length, (u'[t]).isSome) ∧
      ∀ j : Fin inst.n,
        PreemptiveScheduling.unitCompletionSlot u' j ≤
          PreemptiveScheduling.unitCompletionSlot u j := by
  let pot : List (Option (Fin inst.n)) → ℕ := fun v ↦
    ∑ t ∈ Finset.univ.filter (fun t : Fin v.length ↦ (v[t.val]).isSome), t.val
  suffices h : ∀ (m : ℕ) (v : List (Option (Fin inst.n))),
      pot v = m →
      PreemptiveScheduling.IsPreemptiveFeasible
        (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ)) (fun _ ↦ (inst.p : ℝ))
        (PreemptiveScheduling.ofUnitList v) →
      ∃ u' : List (Option (Fin inst.n)),
        PreemptiveScheduling.IsPreemptiveFeasible
          (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ)) (fun _ ↦ (inst.p : ℝ))
          (PreemptiveScheduling.ofUnitList u') ∧
        (∀ t < inst.horizon, ∃ ht : t < u'.length, (u'[t]).isSome) ∧
        ∀ j : Fin inst.n,
          PreemptiveScheduling.unitCompletionSlot u' j ≤
            PreemptiveScheduling.unitCompletionSlot v j from
    h (pot u) u rfl hfeas
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v hpot hv_feas
    have hcount_v : ∀ j : Fin inst.n,
        v.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) = inst.p := by
      intro j
      have h1 : (v.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) : ℝ) =
          (inst.p : ℝ) := by
        rw [← PreemptiveScheduling.procTime_ofUnitList]
        exact hv_feas.1 j
      exact_mod_cast h1
    have hrel_v : ∀ (t : ℕ) (ht : t < v.length) (j : Fin inst.n),
        v[t] = some j → inst.r j - 1 ≤ t := by
      intro t ht j hvj
      have h1 : ((inst.r j - 1 : ℕ) : ℝ) ≤ (t : ℝ) :=
        hv_feas.2 ⟨(t : ℝ), (t : ℝ) + 1, j, by linarith⟩
          ((PreemptiveScheduling.ofUnitList_slots_mem_iff v _).mpr ⟨t, ht, j, hvj, rfl, rfl, rfl⟩)
      exact_mod_cast h1
    have hsome_card :
        (Finset.univ.filter fun t : Fin v.length ↦ (v[t.val]).isSome).card = inst.horizon := by
      have hbi :
          (Finset.univ.filter fun t : Fin v.length ↦ (v[t.val]).isSome) =
            Finset.univ.biUnion fun j : Fin inst.n ↦
              Finset.univ.filter fun t : Fin v.length ↦ v[t.val] = some j := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists,
          Finset.mem_biUnion]
      rw [hbi, Finset.card_biUnion]
      · have hterm : ∀ j : Fin inst.n,
            (Finset.univ.filter fun t : Fin v.length ↦ v[t.val] = some j).card = inst.p := by
          intro j
          have h := card_filter_fin_eq_countP v rfl
            (fun x ↦ @decide (x = some j) (Classical.propDecidable _))
          simp only [decide_eq_true_eq] at h
          rw [h, hcount_v j]
        simp only [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        rfl
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
          simp only [Finset.mem_filter] at ht1 ht2
          exact hne (Option.some.inj (ht1.2.symm.trans ht2.2))
    have hlen_ge : inst.horizon ≤ v.length := by
      calc
        inst.horizon = (Finset.univ.filter fun t : Fin v.length ↦ (v[t.val]).isSome).card :=
          hsome_card.symm
        _ ≤ (Finset.univ : Finset (Fin v.length)).card := Finset.card_le_univ _
        _ = v.length := Fintype.card_fin v.length
    by_cases hall : ∀ t < inst.horizon, ∃ ht : t < v.length, (v[t]).isSome
    · exact ⟨v, hv_feas, hall, fun _ ↦ le_rfl⟩
    · push Not at hall
      obtain ⟨t₀, ht₀_hor, hnot_some⟩ := hall
      have ht₀_len : t₀ < v.length := Nat.lt_of_lt_of_le ht₀_hor hlen_ge
      have hv₀ : v[t₀] = none := Option.not_isSome_iff_eq_none.mp (hnot_some ht₀_len)
      let A := Finset.univ.filter fun j : Fin inst.n ↦ inst.r j ≤ t₀ + 1
      have hA_cap : t₀ + 1 ≤ A.card * inst.p := hNFI (t₀ + 1) ht₀_hor
      let S_A := Finset.univ.filter fun t : Fin v.length ↦ ∃ j ∈ A, v[t.val] = some j
      have hSA_card : S_A.card = A.card * inst.p := by
        have hbi : S_A = A.biUnion fun j ↦
            Finset.univ.filter fun t : Fin v.length ↦ v[t.val] = some j := by
          ext t
          simp only [S_A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        rw [hbi, Finset.card_biUnion]
        · have hterm : ∀ j : Fin inst.n,
              (Finset.univ.filter fun t : Fin v.length ↦ v[t.val] = some j).card = inst.p := by
            intro j
            have h := card_filter_fin_eq_countP v rfl
              (fun x ↦ @decide (x = some j) (Classical.propDecidable _))
            simp only [decide_eq_true_eq] at h
            rw [h, hcount_v j]
          simp only [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, smul_eq_mul]
        · intro j₁ _ j₂ _ hne
          exact Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
            simp only [Finset.mem_filter] at ht1 ht2
            exact hne (Option.some.inj (ht1.2.symm.trans ht2.2))
      have hex_gt : ∃ t₂ : Fin v.length, t₀ < t₂.val ∧ t₂ ∈ S_A := by
        by_contra hnone_gt
        push Not at hnone_gt
        have hsub : S_A ⊆ Finset.univ.filter fun t : Fin v.length ↦ t.val < t₀ := by
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hle : t.val ≤ t₀ := by
            by_contra hgt
            exact hnone_gt t (by omega) ht
          refine Nat.lt_of_le_of_ne hle fun heq ↦ ?_
          rcases (Finset.mem_filter.mp ht).2 with ⟨j, _, hvt⟩
          have heq_fin : t = ⟨t₀, ht₀_len⟩ := Fin.ext heq
          subst heq_fin
          rw [hv₀] at hvt
          cases hvt
        have hle_card := Finset.card_le_card hsub
        have hlt_card : (Finset.univ.filter fun t : Fin v.length ↦ t.val < t₀).card ≤ t₀ := by
          have himg : (Finset.univ.filter fun t : Fin v.length ↦ t.val < t₀).image Fin.val ⊆
              Finset.range t₀ := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
            exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
          calc
            (Finset.univ.filter fun t : Fin v.length ↦ t.val < t₀).card =
                ((Finset.univ.filter fun t : Fin v.length ↦ t.val < t₀).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.range t₀).card := Finset.card_le_card himg
            _ = t₀ := Finset.card_range t₀
        omega
      obtain ⟨t₂, ht₀₂, ht₂_SA⟩ := hex_gt
      obtain ⟨j₀, hj₀A, hv₂⟩ := (Finset.mem_filter.mp ht₂_SA).2
      have hrj₀ : inst.r j₀ - 1 ≤ t₀ := by
        have h := (Finset.mem_filter.mp hj₀A).2; omega
      let v' := (v.set t₀ (some j₀)).set t₂.val none
      have hv'_len : v'.length = v.length := by simp [v']
      have hv'_feas : PreemptiveScheduling.IsPreemptiveFeasible
          (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ)) (fun _ ↦ (inst.p : ℝ))
          (PreemptiveScheduling.ofUnitList v') := by
        refine ⟨fun j ↦ ?_, fun s hs ↦ ?_⟩
        · rw [PreemptiveScheduling.procTime_ofUnitList,
            countP_eq_of_set_swap v ht₀_len t₂.isLt (Nat.ne_of_lt ht₀₂) hv₀ hv₂ j,
            hcount_v j]
        · obtain ⟨t, ht_lt, j, hvt, hstart, _, hjob⟩ :=
            (PreemptiveScheduling.ofUnitList_slots_mem_iff v' s).mp hs
          dsimp only [v'] at hvt
          by_cases ht2 : t = t₂.val
          · subst ht2; rw [List.getElem_set_self] at hvt; cases hvt
          · by_cases ht0 : t = t₀
            · subst ht0
              rw [List.getElem_set_ne (Ne.symm ht2), List.getElem_set_self] at hvt
              cases hvt
              rw [hstart, hjob]
              exact Nat.cast_le.mpr hrj₀
            · rw [List.getElem_set_ne (Ne.symm ht2), List.getElem_set_ne (Ne.symm ht0)] at hvt
              rw [hstart, hjob]
              exact Nat.cast_le.mpr (hrel_v t (by omega) j hvt)
      have hpot_lt : pot v' < pot v := by
        dsimp only [pot]
        let S₀ := Finset.univ.filter fun t : Fin v.length ↦ (v[t.val]).isSome
        let S₁ := Finset.univ.filter fun t : Fin v'.length ↦ (v'[t.val]).isSome
        let fMap : Fin v'.length → Fin v.length := fun t ↦ ⟨t.val, by omega⟩
        have hf_inj : Function.Injective fMap := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
        have himg : S₁.image fMap = insert ⟨t₀, ht₀_len⟩ (S₀.erase t₂) := by
          ext t
          simp only [S₁, S₀, fMap, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_erase]
          refine ⟨?_, ?_⟩
          · rintro ⟨s, hs_some, rfl⟩
            dsimp only [v'] at hs_some
            by_cases hs2 : s.val = t₂.val
            · let t₂' : Fin v'.length := ⟨t₂.val, by rw [hv'_len]; exact t₂.isLt⟩
              have hs_eq : s = t₂' := Fin.ext hs2
              subst hs_eq
              simp [t₂', List.getElem_set_self] at hs_some
            · by_cases hs0 : s.val = t₀
              · left; ext; exact hs0
              · right
                rw [List.getElem_set_ne (Ne.symm hs2), List.getElem_set_ne (Ne.symm hs0)] at hs_some
                exact ⟨fun heq ↦ hs2 (congrArg Fin.val heq), hs_some⟩
          · rintro (rfl | ⟨hne2, ht_some⟩)
            · refine ⟨⟨t₀, by omega⟩, ?_, rfl⟩
              dsimp only [v']
              rw [List.getElem_set_ne (Nat.ne_of_lt ht₀₂).symm, List.getElem_set_self]
              simp
            · refine ⟨⟨t.val, by omega⟩, ?_, rfl⟩
              dsimp only [v']
              have ht0 : t.val ≠ t₀ := fun h ↦ by
                have heq : t = ⟨t₀, ht₀_len⟩ := Fin.ext h
                subst heq; simp [hv₀] at ht_some
              rw [List.getElem_set_ne (fun h ↦ hne2 (Fin.ext h.symm)),
                List.getElem_set_ne (Ne.symm ht0)]
              exact ht_some
        have hsum_img : ∑ t ∈ S₁, t.val = ∑ t ∈ S₁.image fMap, t.val := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
        have ht₀_not_mem : (⟨t₀, ht₀_len⟩ : Fin v.length) ∉ S₀.erase t₂ := by
          simp [S₀, hv₀]
        have ht₂_mem : t₂ ∈ S₀ := by simp [S₀, hv₂]
        have hsum_split : (∑ t ∈ S₀.erase t₂, t.val) + t₂.val = ∑ t ∈ S₀, t.val :=
          Finset.sum_erase_add S₀ (fun t ↦ t.val) ht₂_mem
        change ∑ t ∈ S₁, t.val < ∑ t ∈ S₀, t.val
        rw [hsum_img, himg, Finset.sum_insert ht₀_not_mem]
        dsimp only
        omega
      obtain ⟨u', hu'_feas, hu'_all, hu'_le⟩ := ih (pot v') (hpot ▸ hpot_lt) v' rfl hv'_feas
      exact ⟨u', hu'_feas, hu'_all, fun j ↦
        le_trans (hu'_le j) (unitCompletionSlot_le_of_set_swap v ht₀_len t₂.isLt ht₀₂ hv₂ j)⟩

/-- **Section 2 Monotone-Objective Structured Representative (`main.tex` lines 261–262)**: under
`NoForcedIdle inst`, any continuous-time preemptive schedule `S` feasible for `inst` reduces to a
structured no-idle equal-length schedule `f : Fin inst.horizon → Fin inst.n` with no greater
completion time for every job (`(noIdleCompletionSlot f j : ℝ) ≤ S.completionTime j`). -/
theorem exists_structuredSchedule_le_of_continuous (inst : EqualLengthInstance)
    (hNFI : NoForcedIdle inst) (S : PreemptiveScheduling.PreemptiveSchedule (Fin inst.n))
    (hfeas : PreemptiveScheduling.IsPreemptiveFeasible
      (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ)) (fun _ ↦ (inst.p : ℝ)) S) :
    ∃ f : Fin inst.horizon → Fin inst.n,
      IsStructuredEqualLengthSchedule inst f ∧
      ∀ j : Fin inst.n, (noIdleCompletionSlot f j : ℝ) ≤ S.completionTime j := by
  obtain ⟨u₀, hu₀_feas, _, hu₀_le⟩ :=
    PreemptiveScheduling.exists_unitList_no_areIntersecting_le S hfeas
  obtain ⟨u₁, hu₁_feas, hu₁_all, hu₁_le⟩ :=
    exists_no_idle_prefix_unitList inst hNFI u₀ hu₀_feas
  have hcount_u₁ : ∀ j : Fin inst.n,
      u₁.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) = inst.p := by
    intro j
    have h : (u₁.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) : ℝ) =
        (inst.p : ℝ) := by
      rw [← PreemptiveScheduling.procTime_ofUnitList]
      exact hu₁_feas.1 j
    exact_mod_cast h
  have hlen_u₁ : inst.horizon ≤ u₁.length := by
    obtain ⟨ht, _⟩ := hu₁_all (inst.horizon - 1) (Nat.sub_lt inst.horizon_pos Nat.one_pos)
    omega
  have hu₁_none_ge : ∀ (t : ℕ) (ht : t < u₁.length), inst.horizon ≤ t → u₁[t] = none := by
    intro t ht ht_ge
    by_contra hne
    obtain ⟨j₀, hj₀⟩ := Option.ne_none_iff_exists'.mp hne
    have hsum_lt :
        inst.horizon <
          ∑ j : Fin inst.n,
            u₁.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) := by
      have hbi :
          (Finset.univ.filter fun s : Fin inst.horizon ↦ (u₁[s.val]'(by omega)).isSome) =
            Finset.univ.biUnion fun j : Fin inst.n ↦
              Finset.univ.filter fun s : Fin inst.horizon ↦ u₁[s.val]'(by omega) = some j := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists,
          Finset.mem_biUnion]
      have hall_card :
          (Finset.univ.filter fun s : Fin inst.horizon ↦ (u₁[s.val]'(by omega)).isSome).card =
            inst.horizon := by
        rw [Finset.filter_true_of_mem fun s _ ↦ (hu₁_all s.val s.isLt).2,
          Finset.card_univ, Fintype.card_fin]
      rw [hbi, Finset.card_biUnion] at hall_card
      · have hle_j : ∀ j : Fin inst.n,
            (Finset.univ.filter fun s : Fin inst.horizon ↦ u₁[s.val]'(by omega) = some j).card ≤
              u₁.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) := by
          intro j
          have h1 := card_filter_fin_eq_countP u₁ rfl
            (fun x ↦ @decide (x = some j) (Classical.propDecidable _))
          simp only [decide_eq_true_eq] at h1
          rw [← h1]
          let emb : Fin inst.horizon ↪ Fin u₁.length := ⟨fun s ↦ ⟨s.val, by omega⟩,
            fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
          have himg :
              (Finset.univ.filter fun s : Fin inst.horizon ↦
                  u₁[s.val]'(by omega) = some j).image emb ⊆
                Finset.univ.filter fun s : Fin u₁.length ↦ u₁[s.val] = some j := by
            intro s hs
            rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact ha
          calc
            (Finset.univ.filter fun s : Fin inst.horizon ↦ u₁[s.val]'(by omega) = some j).card =
                ((Finset.univ.filter fun s : Fin inst.horizon ↦
                  u₁[s.val]'(by omega) = some j).image emb).card :=
              (Finset.card_image_of_injective _ emb.injective).symm
            _ ≤ (Finset.univ.filter fun s : Fin u₁.length ↦ u₁[s.val] = some j).card :=
              Finset.card_le_card himg
        have hlt_j0 :
            (Finset.univ.filter fun s : Fin inst.horizon ↦ u₁[s.val]'(by omega) = some j₀).card <
              u₁.countP (fun x ↦ @decide (x = some j₀) (Classical.propDecidable _)) := by
          have h1 := card_filter_fin_eq_countP u₁ rfl
            (fun x ↦ @decide (x = some j₀) (Classical.propDecidable _))
          simp only [decide_eq_true_eq] at h1
          rw [← h1]
          let emb : Fin inst.horizon ↪ Fin u₁.length := ⟨fun s ↦ ⟨s.val, by omega⟩,
            fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
          have hssub :
              (Finset.univ.filter fun s : Fin inst.horizon ↦
                  u₁[s.val]'(by omega) = some j₀).image emb ⊂
                Finset.univ.filter fun s : Fin u₁.length ↦ u₁[s.val] = some j₀ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro s hs
              rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
              exact ha
            · intro heq
              have ht_mem : (⟨t, ht⟩ : Fin u₁.length) ∈
                  Finset.univ.filter fun s : Fin u₁.length ↦ u₁[s.val] = some j₀ := by
                simp [hj₀]
              rw [← heq, Finset.mem_image] at ht_mem
              rcases ht_mem with ⟨a, _, ha_eq⟩
              have hval := congrArg Fin.val ha_eq
              change a.val = t at hval
              have ha_lt := a.isLt
              omega
          calc
            (Finset.univ.filter fun s : Fin inst.horizon ↦ u₁[s.val]'(by omega) = some j₀).card =
                ((Finset.univ.filter fun s : Fin inst.horizon ↦
                  u₁[s.val]'(by omega) = some j₀).image emb).card :=
              (Finset.card_image_of_injective _ emb.injective).symm
            _ < (Finset.univ.filter fun s : Fin u₁.length ↦ u₁[s.val] = some j₀).card :=
              Finset.card_lt_card hssub
        have hsum_strict := Finset.sum_lt_sum (fun j _ ↦ hle_j j)
          ⟨j₀, Finset.mem_univ j₀, hlt_j0⟩
        rw [hall_card] at hsum_strict
        exact hsum_strict
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
          simp only [Finset.mem_filter] at hs1 hs2
          exact hne (Option.some.inj (hs1.2.symm.trans hs2.2))
    have hsum_eq :
        (∑ j : Fin inst.n, u₁.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _))) =
          inst.horizon := by
      simp only [hcount_u₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rfl
    omega
  obtain ⟨u₂, hu₂_feas, hu₂_noint, _, hu₂_le⟩ :=
    PreemptiveScheduling.exists_unitList_no_areIntersecting_le
      (PreemptiveScheduling.ofUnitList u₁) hu₁_feas
  have hct_u₂_le : ∀ j : Fin inst.n,
      PreemptiveScheduling.unitCompletionSlot u₂ j ≤ inst.horizon := by
    intro j
    have h1 : (PreemptiveScheduling.unitCompletionSlot u₂ j : ℝ) ≤
        (PreemptiveScheduling.unitCompletionSlot u₁ j : ℝ) := by
      have h := hu₂_le j
      rw [PreemptiveScheduling.completionTime_ofUnitList] at h
      exact h
    have h1' : PreemptiveScheduling.unitCompletionSlot u₂ j ≤
        PreemptiveScheduling.unitCompletionSlot u₁ j := by exact_mod_cast h1
    refine le_trans h1' ?_
    refine unitCompletionSlot_le_of_forall fun i hi hget ↦ ?_
    by_contra hgt
    have hnone := hu₁_none_ge i hi (by omega)
    rw [hnone] at hget
    cases hget
  have hcount_u₂ : ∀ j : Fin inst.n,
      u₂.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) = inst.p := by
    intro j
    have h : (u₂.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _)) : ℝ) =
        (inst.p : ℝ) := by
      rw [← PreemptiveScheduling.procTime_ofUnitList]
      exact hu₂_feas.1 j
    exact_mod_cast h
  have hu₂_lt_hor : ∀ (t : ℕ) (ht : t < u₂.length) (j : Fin inst.n),
      u₂[t] = some j → t < inst.horizon := by
    intro t ht j hu2j
    have hle := le_unitCompletionSlot_of_getElem ht hu2j
    have hct := hct_u₂_le j
    omega
  have hlen_u₂ : inst.horizon ≤ u₂.length := by
    have hcard_le :
        (Finset.univ.filter fun t : Fin u₂.length ↦ (u₂[t.val]).isSome).card ≤ u₂.length :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    have hbi :
        (Finset.univ.filter fun t : Fin u₂.length ↦ (u₂[t.val]).isSome) =
          Finset.univ.biUnion fun j : Fin inst.n ↦
            Finset.univ.filter fun t : Fin u₂.length ↦ u₂[t.val] = some j := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists,
        Finset.mem_biUnion]
    have hcard_eq :
        (Finset.univ.filter fun t : Fin u₂.length ↦ (u₂[t.val]).isSome).card = inst.horizon := by
      rw [hbi, Finset.card_biUnion]
      · have hterm : ∀ j : Fin inst.n,
            (Finset.univ.filter fun t : Fin u₂.length ↦ u₂[t.val] = some j).card = inst.p := by
          intro j
          have h1 := card_filter_fin_eq_countP u₂ rfl
            (fun x ↦ @decide (x = some j) (Classical.propDecidable _))
          simp only [decide_eq_true_eq] at h1
          rw [h1, hcount_u₂ j]
        simp only [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        rfl
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
          simp only [Finset.mem_filter] at ht1 ht2
          exact hne (Option.some.inj (ht1.2.symm.trans ht2.2))
    omega
  have hu₂_all_some : ∀ t < inst.horizon, ∃ ht : t < u₂.length, (u₂[t]).isSome := by
    let S_some := Finset.univ.filter fun t : Fin inst.horizon ↦ (u₂[t.val]'(by omega)).isSome
    have hcard_some : S_some.card = inst.horizon := by
      have hbi : S_some = Finset.univ.biUnion fun j : Fin inst.n ↦
          Finset.univ.filter fun t : Fin inst.horizon ↦ u₂[t.val]'(by omega) = some j := by
        ext t
        simp only [S_some, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists,
          Finset.mem_biUnion]
      rw [hbi, Finset.card_biUnion]
      · have hterm : ∀ j : Fin inst.n,
            (Finset.univ.filter fun t : Fin inst.horizon ↦ u₂[t.val]'(by omega) = some j).card =
              inst.p := by
          intro j
          have h1 := card_filter_fin_eq_countP u₂ rfl
            (fun x ↦ @decide (x = some j) (Classical.propDecidable _))
          simp only [decide_eq_true_eq] at h1
          rw [← hcount_u₂ j, ← h1]
          let emb : Fin inst.horizon ↪ Fin u₂.length := ⟨fun s ↦ ⟨s.val, by omega⟩,
            fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
          have himg :
              (Finset.univ.filter fun s : Fin inst.horizon ↦
                  u₂[s.val]'(by omega) = some j).image emb =
                Finset.univ.filter fun s : Fin u₂.length ↦ u₂[s.val] = some j := by
            ext s
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, emb]
            refine ⟨?_, ?_⟩
            · rintro ⟨a, ha, rfl⟩; exact ha
            · intro hs
              exact ⟨⟨s.val, hu₂_lt_hor s.val s.isLt j hs⟩, hs, Fin.ext rfl⟩
          rw [← himg, Finset.card_image_of_injective _ emb.injective]
        simp only [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        rfl
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
          simp only [Finset.mem_filter] at ht1 ht2
          exact hne (Option.some.inj (ht1.2.symm.trans ht2.2))
    have hfull : S_some = Finset.univ :=
      Finset.eq_univ_of_card S_some (by rw [hcard_some, Fintype.card_fin])
    intro t ht
    refine ⟨by omega, ?_⟩
    have hmem : (⟨t, ht⟩ : Fin inst.horizon) ∈ S_some := by rw [hfull]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hmem).2
  let f : Fin inst.horizon → Fin inst.n := fun t ↦
    Option.get _ (hu₂_all_some t.val t.isLt).2
  have hf_some : ∀ t : Fin inst.horizon,
      u₂[t.val]'(hu₂_all_some t.val t.isLt).1 = some (f t) := fun t ↦
    (Option.some_get (hu₂_all_some t.val t.isLt).2).symm
  have hf_eq_proc : ∀ j : Fin inst.n,
      (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j).card = inst.p := by
    intro j
    have h1 := card_filter_fin_eq_countP u₂ rfl
      (fun x ↦ @decide (x = some j) (Classical.propDecidable _))
    simp only [decide_eq_true_eq] at h1
    rw [← hcount_u₂ j, ← h1]
    let emb : Fin inst.horizon ↪ Fin u₂.length := ⟨fun s ↦ ⟨s.val, (hu₂_all_some s.val s.isLt).1⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have himg :
        (Finset.univ.filter fun s : Fin inst.horizon ↦ f s = j).image emb =
          Finset.univ.filter fun s : Fin u₂.length ↦ u₂[s.val] = some j := by
      ext s
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, emb]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ha, rfl⟩
        change u₂[a.val] = some j
        rw [hf_some a, ha]
      · intro hs
        refine ⟨⟨s.val, hu₂_lt_hor s.val s.isLt j hs⟩, ?_, Fin.ext rfl⟩
        have hget := hf_some ⟨s.val, hu₂_lt_hor s.val s.isLt j hs⟩
        rw [hs] at hget
        exact Option.some.inj hget.symm
    rw [← himg, Finset.card_image_of_injective _ emb.injective]
  have hf_rel : ∀ t : Fin inst.horizon, inst.r (f t) ≤ t.val + 1 := by
    intro t
    have h : ((inst.r (f t) - 1 : ℕ) : ℝ) ≤ (t.val : ℝ) :=
      hu₂_feas.2 ⟨(t.val : ℝ), (t.val : ℝ) + 1, f t, by linarith⟩
        ((PreemptiveScheduling.ofUnitList_slots_mem_iff u₂ _).mpr
          ⟨t.val, (hu₂_all_some t.val t.isLt).1, f t, hf_some t, rfl, rfl, rfl⟩)
    have h' : inst.r (f t) - 1 ≤ t.val := by exact_mod_cast h
    omega
  have hu₂_none_ge : ∀ (t : ℕ) (ht : t < u₂.length), inst.horizon ≤ t → u₂[t] = none := by
    intro t ht ht_ge
    by_contra hne
    obtain ⟨j₀, hj₀⟩ := Option.ne_none_iff_exists'.mp hne
    have := hu₂_lt_hor t ht j₀ hj₀
    omega
  have hslots_iff : ∀ s : PreemptiveScheduling.PreemptiveSlot (Fin inst.n),
      s ∈ (PreemptiveScheduling.ofUnitList u₂).slots ↔
        s ∈ (PreemptiveScheduling.ofUnitList (PreemptiveScheduling.ofNoIdleMap f)).slots := by
    intro s
    rw [PreemptiveScheduling.ofUnitList_slots_mem_iff,
      PreemptiveScheduling.ofUnitList_slots_mem_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, j, hget, hs, he, hj⟩
      by_cases ht_hor : t < inst.horizon
      · have hget' : (PreemptiveScheduling.ofNoIdleMap f)[t]'(by
            rw [PreemptiveScheduling.ofNoIdleMap_length]; exact ht_hor) = some j := by
          rw [PreemptiveScheduling.ofNoIdleMap_getElem f ht_hor, ← hf_some ⟨t, ht_hor⟩]
          exact hget
        exact ⟨t, by rw [PreemptiveScheduling.ofNoIdleMap_length]; exact ht_hor,
          j, hget', hs, he, hj⟩
      · have hnone := hu₂_none_ge t ht (by omega)
        rw [hnone] at hget
        cases hget
    · rintro ⟨t, ht, j, hget, hs, he, hj⟩
      rw [PreemptiveScheduling.ofNoIdleMap_length] at ht
      rw [PreemptiveScheduling.ofNoIdleMap_getElem f ht] at hget
      refine ⟨t, by omega, j, ?_, hs, he, hj⟩
      rw [hf_some ⟨t, ht⟩]
      exact hget
  have hstruct : IsStructuredEqualLengthSchedule inst f := by
    refine ⟨hf_eq_proc, hf_rel, ?_⟩
    have hnoint_f : ∀ i j : Fin inst.n,
        ¬ PreemptiveScheduling.AreIntersecting
          (PreemptiveScheduling.ofUnitList (PreemptiveScheduling.ofNoIdleMap f)) i j := by
      intro i j ⟨hij, hji⟩
      have hnot := hu₂_noint i j
      rw [PreemptiveScheduling.areIntersecting_iff] at hnot
      have hconv : ∀ a b : Fin inst.n,
          PreemptiveScheduling.Intersects
            (PreemptiveScheduling.ofUnitList (PreemptiveScheduling.ofNoIdleMap f)) a b →
          PreemptiveScheduling.Intersects (PreemptiveScheduling.ofUnitList u₂) a b := by
        intro a b ⟨hne, t₁, t₂, t₃, ht12, ht23, ha1, hb2, ha3⟩
        rw [PreemptiveScheduling.PreemptiveSchedule.activeJob_eq_some_iff] at ha1 hb2 ha3
        refine ⟨hne, t₁, t₂, t₃, ht12, ht23, ?_, ?_, ?_⟩
        · rcases ha1 with ⟨s₁, hs₁, h1⟩
          exact (PreemptiveScheduling.PreemptiveSchedule.activeJob_eq_some_iff _ _ _).mpr
            ⟨s₁, (hslots_iff s₁).mpr hs₁, h1⟩
        · rcases hb2 with ⟨s₂, hs₂, h2⟩
          exact (PreemptiveScheduling.PreemptiveSchedule.activeJob_eq_some_iff _ _ _).mpr
            ⟨s₂, (hslots_iff s₂).mpr hs₂, h2⟩
        · rcases ha3 with ⟨s₃, hs₃, h3⟩
          exact (PreemptiveScheduling.PreemptiveSchedule.activeJob_eq_some_iff _ _ _).mpr
            ⟨s₃, (hslots_iff s₃).mpr hs₃, h3⟩
      exact hnot ⟨hconv i j hij, hconv j i hji⟩
    intro j t₁ t₂ _ h1 h2 hno
    exact PreemptiveScheduling.dvd_sub_of_no_areIntersecting_equal_proc f hf_eq_proc hnoint_f
      h1 h2 hno
  have hct_le : ∀ j : Fin inst.n, (noIdleCompletionSlot f j : ℝ) ≤ S.completionTime j := by
    intro j
    have hcomp_eq : PreemptiveScheduling.unitCompletionSlot u₂ j = noIdleCompletionSlot f j := by
      have h1 :
          (PreemptiveScheduling.unitCompletionSlot (PreemptiveScheduling.ofNoIdleMap f) j : ℝ) =
          (noIdleCompletionSlot f j : ℝ) := by
        rw [← PreemptiveScheduling.completionTime_ofUnitList, completionTime_ofNoIdleMap]
      have h1' : PreemptiveScheduling.unitCompletionSlot (PreemptiveScheduling.ofNoIdleMap f) j =
          noIdleCompletionSlot f j := by exact_mod_cast h1
      rw [← h1']
      refine le_antisymm ?_ ?_
      · refine unitCompletionSlot_le_of_forall fun t ht hget ↦ ?_
        have ht_hor : t < inst.horizon := hu₂_lt_hor t ht j hget
        have hget' : (PreemptiveScheduling.ofNoIdleMap f)[t]'(by
            rw [PreemptiveScheduling.ofNoIdleMap_length]; exact ht_hor) = some j := by
          rw [PreemptiveScheduling.ofNoIdleMap_getElem f ht_hor, ← hf_some ⟨t, ht_hor⟩]
          exact hget
        exact le_unitCompletionSlot_of_getElem
          (by rw [PreemptiveScheduling.ofNoIdleMap_length]; exact ht_hor) hget'
      · refine unitCompletionSlot_le_of_forall fun t ht hget ↦ ?_
        rw [PreemptiveScheduling.ofNoIdleMap_length] at ht
        rw [PreemptiveScheduling.ofNoIdleMap_getElem f ht] at hget
        refine le_unitCompletionSlot_of_getElem (by omega) ?_
        rw [hf_some ⟨t, ht⟩]
        exact hget
    calc
      (noIdleCompletionSlot f j : ℝ) = (PreemptiveScheduling.unitCompletionSlot u₂ j : ℝ) := by
        rw [hcomp_eq]
      _ ≤ (PreemptiveScheduling.unitCompletionSlot u₁ j : ℝ) := by
        have h := hu₂_le j
        rw [PreemptiveScheduling.completionTime_ofUnitList] at h
        exact h
      _ ≤ (PreemptiveScheduling.unitCompletionSlot u₀ j : ℝ) :=
        Nat.cast_le.mpr (hu₁_le j)
      _ ≤ S.completionTime j := hu₀_le.2 j
  exact ⟨f, hstruct, hct_le⟩

/-- Any equal-length discrete schedule satisfying the cardinality and release-date bounds induces
a feasible continuous-time unit-slot schedule via `ofUnitList ∘ ofNoIdleMap`. -/
lemma unitSchedule_feasible_of_card_rel (inst : EqualLengthInstance)
    {f : Fin inst.horizon → Fin inst.n}
    (hcard : ∀ j : Fin inst.n, (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j).card =
      inst.p)
    (hrel : ∀ t : Fin inst.horizon, inst.r (f t) ≤ t.val + 1) :
    PreemptiveScheduling.IsPreemptiveFeasible
      (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ)) (fun _ ↦ (inst.p : ℝ))
      (PreemptiveScheduling.ofUnitList (PreemptiveScheduling.ofNoIdleMap f)) := by
  refine ⟨fun j ↦ ?_, fun s hs ↦ ?_⟩
  · rw [PreemptiveScheduling.procTime_ofUnitList]
    have h1 := card_filter_fin_eq_countP (PreemptiveScheduling.ofNoIdleMap f)
      (PreemptiveScheduling.ofNoIdleMap_length f)
      (fun o ↦ @decide (o = some j) (Classical.propDecidable _))
    simp only [decide_eq_true_eq] at h1
    have h2 :
        (Finset.univ.filter fun t : Fin inst.horizon ↦
          (PreemptiveScheduling.ofNoIdleMap f)[t.val]'(by
            rw [PreemptiveScheduling.ofNoIdleMap_length]; exact t.isLt) = some j) =
          Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j := by
      ext t; simp
    rw [← h1, h2, hcard j]
  · obtain ⟨t, ht, j, hget, hstart, _, hjob⟩ :=
      (PreemptiveScheduling.ofUnitList_slots_mem_iff _ s).mp hs
    rw [PreemptiveScheduling.ofNoIdleMap_length] at ht
    rw [PreemptiveScheduling.ofNoIdleMap_getElem f ht] at hget
    cases hget
    rw [hstart, hjob]
    have hr := hrel ⟨t, ht⟩
    dsimp only at hr
    exact Nat.cast_le.mpr (by omega)

/-- Normalizes any feasible equal-length discrete schedule `f` into a BLP-structured schedule
(`IsStructuredEqualLengthSchedule`) without increasing any job's completion time, leaving
already-structured schedules unchanged (`main.tex` Sections 2–4.1). -/
noncomputable def normalizeStructuredSchedule (inst : EqualLengthInstance)
    (f : Fin inst.horizon → Fin inst.n) : Fin inst.horizon → Fin inst.n :=
  @dite _ (IsStructuredEqualLengthSchedule inst f) (Classical.propDecidable _)
    (fun _ ↦ f)
    (fun _ ↦
      @dite _ ((∀ j : Fin inst.n,
            (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j).card = inst.p) ∧
          (∀ t : Fin inst.horizon, inst.r (f t) ≤ t.val + 1) ∧ NoForcedIdle inst)
        (Classical.propDecidable _)
        (fun h ↦
          (exists_structuredSchedule_le_of_continuous inst h.2.2
            (PreemptiveScheduling.ofUnitList (PreemptiveScheduling.ofNoIdleMap f))
            (unitSchedule_feasible_of_card_rel inst h.1 h.2.1)).choose)
        (fun _ ↦ f))

/-- `normalizeStructuredSchedule` acts as the identity on any already-structured schedule. -/
theorem normalizeStructuredSchedule_eq_self {inst : EqualLengthInstance}
    {f : Fin inst.horizon → Fin inst.n} (hf : IsStructuredEqualLengthSchedule inst f) :
    normalizeStructuredSchedule inst f = f := by
  dsimp only [normalizeStructuredSchedule]
  rw [dite_eq_left hf]

/-- Under `NoForcedIdle inst`, normalizing any feasible equal-length discrete schedule `f` yields
an `IsStructuredEqualLengthSchedule inst f'` whose encoding `scheduleToBLP inst f'` is
`BLPFeasible`, does not increase any job's completion slot, and satisfies
`blpObjective inst (scheduleToBLP inst f') = noIdleTWCT inst f' ≤ noIdleTWCT inst f`. -/
theorem normalizeStructuredSchedule_spec {inst : EqualLengthInstance} (hNFI : NoForcedIdle inst)
    {f : Fin inst.horizon → Fin inst.n}
    (hcard : ∀ j : Fin inst.n, (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j).card =
      inst.p)
    (hrel : ∀ t : Fin inst.horizon, inst.r (f t) ≤ t.val + 1) :
    let f' := normalizeStructuredSchedule inst f
    IsStructuredEqualLengthSchedule inst f' ∧
      BLPFeasible inst (scheduleToBLP inst f') ∧
      (∀ j : Fin inst.n, noIdleCompletionSlot f' j ≤ noIdleCompletionSlot f j) ∧
      blpObjective inst (scheduleToBLP inst f') = noIdleTWCT inst f' ∧
      noIdleTWCT inst f' ≤ noIdleTWCT inst f := by
  intro f'
  by_cases hf : IsStructuredEqualLengthSchedule inst f
  · have heq : f' = f := normalizeStructuredSchedule_eq_self hf
    rw [heq]
    exact ⟨hf, scheduleToBLP_feasible hf, fun _ ↦ le_rfl, scheduleToBLP_objective hf, le_rfl⟩
  · have hcond : (∀ j : Fin inst.n,
          (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j).card = inst.p) ∧
        (∀ t : Fin inst.horizon, inst.r (f t) ≤ t.val + 1) ∧ NoForcedIdle inst :=
      ⟨hcard, hrel, hNFI⟩
    have hf' : f' =
        (exists_structuredSchedule_le_of_continuous inst hNFI
          (PreemptiveScheduling.ofUnitList (PreemptiveScheduling.ofNoIdleMap f))
          (unitSchedule_feasible_of_card_rel inst hcard hrel)).choose := by
      dsimp only [f', normalizeStructuredSchedule]
      rw [dite_eq_right hf, dite_eq_left hcond]
    have hspec :=
      (exists_structuredSchedule_le_of_continuous inst hNFI
        (PreemptiveScheduling.ofUnitList (PreemptiveScheduling.ofNoIdleMap f))
        (unitSchedule_feasible_of_card_rel inst hcard hrel)).choose_spec
    rw [← hf'] at hspec
    have hct_le : ∀ j : Fin inst.n, noIdleCompletionSlot f' j ≤ noIdleCompletionSlot f j := by
      intro j
      have h := hspec.2 j
      rw [completionTime_ofNoIdleMap] at h
      exact Nat.cast_le.mp h
    refine ⟨hspec.1, scheduleToBLP_feasible hspec.1, hct_le, scheduleToBLP_objective hspec.1, ?_⟩
    rw [noIdleTWCT_def, noIdleTWCT_def]
    exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left (inst.w j) (hct_le j)

/-- **Section 2 No-Idle Monotone-Objective Existence (`main.tex` lines 127–128, 261–262)**:
under `NoForcedIdle inst` and any coordinatewise nondecreasing completion-time objective
`F : (Fin inst.n → ℝ) → ℝ` (`MonotoneCoord F`), there exists an optimal continuous-time schedule
`ofUnitList (ofNoIdleMap f)` with `IsStructuredEqualLengthSchedule inst f` and zero idle time
on `[0, inst.horizon)`. -/
theorem exists_noIdle_optimal_of_noForcedIdle (inst : EqualLengthInstance)
    (hNFI : NoForcedIdle inst) {F : (Fin inst.n → ℝ) → ℝ}
    (hF : PreemptiveScheduling.MonotoneCoord F) :
    ∃ f : Fin inst.horizon → Fin inst.n,
      IsStructuredEqualLengthSchedule inst f ∧
      PreemptiveScheduling.IsOptimalPreemptiveSchedule
        (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ)) (fun _ ↦ (inst.p : ℝ)) F
        (PreemptiveScheduling.ofUnitList (PreemptiveScheduling.ofNoIdleMap f)) := by
  classical
  let f₀ : Fin inst.horizon → Fin inst.n := fun t ↦ (wsrptSchedule inst t).getD ⟨0, inst.hn⟩
  have hf₀ : ∀ t : Fin inst.horizon, wsrptSchedule inst t = some (f₀ t) := fun t ↦ by
    dsimp only [f₀]
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp ((wsrpt_feasible hNFI).1 t)
    simp [hj]
  let cand : Finset (Fin inst.horizon → Fin inst.n) :=
    Finset.univ.filter fun f ↦ IsStructuredEqualLengthSchedule inst f
  have hne : cand.Nonempty :=
    ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ f₀, wsrpt_structured hNFI hf₀⟩⟩
  let obj : (Fin inst.horizon → Fin inst.n) → ℝ :=
    fun f ↦ F (fun j ↦ (noIdleCompletionSlot f j : ℝ))
  obtain ⟨fStar, hfStar_mem, hfStar_min⟩ := Finset.exists_min_image cand obj hne
  have hfStar_struct : IsStructuredEqualLengthSchedule inst fStar :=
    (Finset.mem_filter.mp hfStar_mem).2
  refine ⟨fStar, hfStar_struct,
    unitSchedule_feasible_of_card_rel inst hfStar_struct.1 hfStar_struct.2.1, fun S hS ↦ ?_⟩
  obtain ⟨f', hf'_struct, hct_le⟩ := exists_structuredSchedule_le_of_continuous inst hNFI S hS
  have hf'_mem : f' ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ f', hf'_struct⟩
  have hct_eq :
      (PreemptiveScheduling.ofUnitList (PreemptiveScheduling.ofNoIdleMap fStar)).completionTime =
        fun j ↦ (noIdleCompletionSlot fStar j : ℝ) := by
    ext j
    exact completionTime_ofNoIdleMap fStar j
  rw [hct_eq]
  exact le_trans (hfStar_min f' hf'_mem) (hF (fun j ↦ (noIdleCompletionSlot f' j : ℝ))
    S.completionTime hct_le)

/-- **Main Continuous-to-BLP Exactness Theorem (`main.tex` Sections 2–3)**:
1. Every `BLPFeasible inst x` decodes to a continuous-time preemptive schedule
   `S_x = ofUnitList (ofNoIdleMap (blpToSchedule inst x))` that is `IsPreemptiveFeasible` and has
   continuous-time Total Weighted Completion Time equal to `(blpObjective inst x : ℝ)`.
2. Conversely, under `NoForcedIdle inst`, for every continuous-time preemptive schedule `S`
   feasible for `inst`, there exists `x` with `BLPFeasible inst x` and
   `(blpObjective inst x : ℝ) ≤ ∑ j, (inst.w j : ℝ) * S.completionTime j`.
Thus solving the BLP model solves $1 \mid \mathrm{pmtn}; p_j = p; r_j \mid \sum w_j C_j$ to exact
continuous-time optimality. -/
theorem continuous_to_blp_exactness (inst : EqualLengthInstance) :
    (∀ x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ, BLPFeasible inst x →
      let S_x := PreemptiveScheduling.ofUnitList
        (PreemptiveScheduling.ofNoIdleMap (blpToSchedule inst x))
      PreemptiveScheduling.IsPreemptiveFeasible
        (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ)) (fun _ ↦ (inst.p : ℝ)) S_x ∧
      (∑ j : Fin inst.n, (inst.w j : ℝ) * S_x.completionTime j) = (blpObjective inst x : ℝ)) ∧
    (NoForcedIdle inst →
      ∀ S : PreemptiveScheduling.PreemptiveSchedule (Fin inst.n),
        PreemptiveScheduling.IsPreemptiveFeasible
          (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ)) (fun _ ↦ (inst.p : ℝ)) S →
        ∃ x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ,
          BLPFeasible inst x ∧
          (blpObjective inst x : ℝ) ≤ ∑ j : Fin inst.n, (inst.w j : ℝ) * S.completionTime j) := by
  refine ⟨fun x hx ↦ ?_, fun hNFI S hfeas ↦ ?_⟩
  · dsimp only
    have hstruct := blpToSchedule_structured hx
    set f := blpToSchedule inst x
    set S_x := PreemptiveScheduling.ofUnitList (PreemptiveScheduling.ofNoIdleMap f)
    refine ⟨⟨fun j ↦ ?_, fun s hs ↦ ?_⟩, ?_⟩
    · rw [PreemptiveScheduling.procTime_ofUnitList]
      have h1 := card_filter_fin_eq_countP (PreemptiveScheduling.ofNoIdleMap f)
        (PreemptiveScheduling.ofNoIdleMap_length f)
        (fun o ↦ @decide (o = some j) (Classical.propDecidable _))
      simp only [decide_eq_true_eq] at h1
      have h2 :
          (Finset.univ.filter fun t : Fin inst.horizon ↦
            (PreemptiveScheduling.ofNoIdleMap f)[t.val]'(by
              rw [PreemptiveScheduling.ofNoIdleMap_length]; exact t.isLt) = some j) =
            Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j := by
        ext t
        simp
      rw [← h1, h2, hstruct.1 j]
    · obtain ⟨t, ht, j, hget, hstart, _, hjob⟩ :=
        (PreemptiveScheduling.ofUnitList_slots_mem_iff _ s).mp hs
      rw [PreemptiveScheduling.ofNoIdleMap_length] at ht
      rw [PreemptiveScheduling.ofNoIdleMap_getElem f ht] at hget
      cases hget
      rw [hstart, hjob]
      have hr := hstruct.2.1 ⟨t, ht⟩
      dsimp only at hr
      exact Nat.cast_le.mpr (by omega)
    · have hobj := blpToSchedule_objective hx
      rw [lpObjective_cast_eq_blpObjective] at hobj
      have hcast : (noIdleTWCT inst f : ℝ) = (blpObjective inst x : ℝ) := by exact_mod_cast hobj
      rw [← hcast, noIdleTWCT_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [completionTime_ofNoIdleMap, Nat.cast_mul]
  · obtain ⟨f, hstruct, hct_le⟩ := exists_structuredSchedule_le_of_continuous inst hNFI S hfeas
    refine ⟨scheduleToBLP inst f, scheduleToBLP_feasible hstruct, ?_⟩
    rw [scheduleToBLP_objective hstruct, noIdleTWCT_def, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hct_le j) (Nat.cast_nonneg _)

/-! ### Part 2: Section 3 Counts and ILP = BLP Equivalence -/

/-- **Section 3 Variable Count (`main.tex` line 342)**: the BLP model has $n p T = n^2 p^2$ binary
variables $x_{jkt}$. -/
theorem card_blp_variables (inst : EqualLengthInstance) :
    Fintype.card (Fin inst.n × Fin inst.p × Fin inst.horizon) = inst.n ^ 2 * inst.p ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    EqualLengthInstance.horizon_def]
  ring

/-- **Section 3 Constraint Count (`main.tex` line 342)**: constraints (1), (2), and (3) comprise
$np + T + n^2 p (p - 1)$ linear constraints. -/
theorem card_blp_constraints (inst : EqualLengthInstance) :
    Fintype.card ((Fin inst.n × Fin inst.p) ⊕ Fin inst.horizon ⊕
      (Fin inst.n × Fin (inst.p - 1) × Fin inst.n × Fin inst.p)) =
      inst.n * inst.p + inst.horizon + inst.n ^ 2 * inst.p * (inst.p - 1) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  ring

/-- Regular Integer Linear Programming (ILP) feasibility (`main.tex` line 340), obtained by
replacing $x_{jkt} \in \{0, 1\}$ with $x_{jkt} \in \mathbb{N}$ ($\mathbb{Z}_+$). -/
def ILPFeasible (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) : Prop :=
  LPFeasible inst (fun j k t ↦ (x j k t : ℝ))

/-- **Section 3 ILP = BLP Equivalence (`main.tex` line 340)**: replacing $x_{jkt} \in \{0, 1\}$
with $x_{jkt} \in \mathbb{Z}_+$ yields the exact same feasible set, because
$\sum_{t=1}^T x_{jkt} = 1$ with $x_{jkt} \in \mathbb{N}$ forces $x_{jkt} \le 1$. -/
theorem ilpFeasible_iff_blpFeasible (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :
    ILPFeasible inst x ↔ BLPFeasible inst x := by
  refine ⟨fun hlp ↦ ⟨hlp, fun j k t ↦ ?_⟩, fun hblp ↦ hblp.1⟩
  have hsum : ∑ s : Fin inst.horizon, x j k s = 1 := by
    have h1 : (∑ s : Fin inst.horizon, (x j k s : ℝ)) = 1 := hlp.1 j k
    exact_mod_cast h1
  have hle : x j k t ≤ ∑ s : Fin inst.horizon, x j k s :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
  omega


end

end Papers.arxiv_2012_08152
