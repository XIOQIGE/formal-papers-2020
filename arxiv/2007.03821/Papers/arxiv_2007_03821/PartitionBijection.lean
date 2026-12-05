module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Nabawanda, F. Rakotondrajao, A. S.
   Bamunoba, "Run Distribution Over Flattened Partitions", arXiv:2007.03821 (v1),
   https://arxiv.org/abs/2007.03821v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03821.Defs
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.Combinatorics.PermutationPattern.RecordStatistics

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Bijection Between Flattened Partitions and Set Partitions

Formalization of Section 4 and the Bell-number / OEIS A124324 statements from
lines 190–193 of `main.tex` (`arXiv:2007.03821v1`), proved under
standard Lean axioms:

- Forward map `partitionToFlattened` sending a set partition
  `P : Finpartition (Finset.univ : Finset (Fin n))` (ordered by increasing block minimum, moving
  each block minimum to the end, shifting by `Fin.succ`, and prepending `0`) to a flattened
  permutation in `flattenedPerms (n + 1)`.
- Inverse map `flattenedToPartition` cutting a flattened permutation right after each
  right-to-left minimum (`Equiv.Perm.rminSet`), removing `0`, and shifting down by `Fin.pred`.
- Explicit equivalence `partitionEquivFlattened` (`main.tex` Proposition, lines 400–405) and Bell
  number enumeration `card_flattenedPerms_succ` (`main.tex` lines 190, 404).
- Section 4 Theorem (`main.tex` lines 413–419) relating nonsingleton blocks (`k - 1`) to runs
  (`k`), and the OEIS A124324 identity `card_finpartition_filter_nonsingleton_eq`.
- Benchmark Examples  and  (`exampleP5`, `exampleSigma6`).
-/

public section

namespace Papers.arxiv_2007_03821

open Equiv (Perm)
open Finset

attribute [local instance] instDecidablePredIsRunStartAt instDecidablePredIsFlattened

/-! ### 1. List and permutation helpers -/

section Helpers

private def permOfList {N : ℕ} (l : List (Fin N)) (hlen : l.length = N) (hnodup : l.Nodup) :
    Perm (Fin N) :=
  let toF : Fin N → Fin N := fun i ↦ l[i.val]'(by rw [hlen]; exact i.isLt)
  have htoF_inj : Function.Injective toF := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  have hmem : ∀ x : Fin N, x ∈ l := fun x ↦ by
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective htoF_inj x
    exact hi ▸ List.getElem_mem (by rw [hlen]; exact i.isLt)
  { toFun := toF
    invFun := fun x ↦ ⟨l.idxOf x, by
      have hx := List.idxOf_lt_length_of_mem (hmem x); omega⟩
    left_inv := fun i ↦ Fin.ext (hnodup.idxOf_getElem i.val (by rw [hlen]; exact i.isLt))
    right_inv := fun x ↦ List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem x)) }

private lemma permOfList_apply {N : ℕ} (l : List (Fin N)) (hlen : l.length = N)
    (hnodup : l.Nodup) (i : Fin N) :
    permOfList l hlen hnodup i = l[i.val]'(by rw [hlen]; exact i.isLt) := rfl

private lemma nodup_flatMap_of_pairwiseDisjoint {α β : Type*} {l : List α} (hl : l.Nodup)
    (f : α → List β) (hf_nd : ∀ m ∈ l, (f m).Nodup)
    (hf_disj : ∀ m₁ ∈ l, ∀ m₂ ∈ l, m₁ ≠ m₂ → ∀ z, z ∈ f m₁ → z ∉ f m₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons m ms ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf_nd m List.mem_cons_self, ih hl.2 (fun x hx ↦ hf_nd x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy hxy z hzx hzy ↦
        hf_disj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy z hzx hzy),
      fun z hzm w hms heq ↦ ?_⟩
    obtain ⟨m', hm', hwm'⟩ := List.mem_flatMap.mp hms
    exact hf_disj m List.mem_cons_self m' (List.mem_cons_of_mem _ hm')
      (fun h ↦ hl.1 (h ▸ hm')) z hzm (heq ▸ hwm')

private lemma idxOf_flatMap_head_or_tail {α β : Type*} [BEq β] [LawfulBEq β]
    {m : α} {ms : List α} (f : α → List β)
    (hm_disj : ∀ m' ∈ ms, ∀ z, z ∈ f m → z ∉ f m') :
    (∀ a ∈ f m, ((m :: ms).flatMap f).idxOf a = (f m).idxOf a) ∧
      (∀ m' ∈ ms, ∀ b ∈ f m',
        ((m :: ms).flatMap f).idxOf b = (ms.flatMap f).idxOf b + (f m).length) := by
  rw [List.flatMap_cons]
  exact ⟨fun a ha ↦ by rw [List.idxOf_append, ite_eq_left_iff.mpr (fun h ↦ absurd ha h)],
    fun m' hm' b hb ↦ by
      have hnot : b ∉ f m := fun hbm ↦ hm_disj m' hm' b hbm hb
      rw [List.idxOf_append, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]⟩

private lemma idxOf_flatMap_lt_of_idxOf_lt {α β : Type*} [BEq α] [LawfulBEq α]
    [BEq β] [LawfulBEq β] {l : List α} (hl : l.Nodup) (f : α → List β)
    (hf_disj : ∀ m₁ ∈ l, ∀ m₂ ∈ l, m₁ ≠ m₂ → ∀ z, z ∈ f m₁ → z ∉ f m₂)
    {m₁ m₂ : α} (hm₁ : m₁ ∈ l) (hm₂ : m₂ ∈ l) (hlt : l.idxOf m₁ < l.idxOf m₂)
    {a b : β} (ha : a ∈ f m₁) (hb : b ∈ f m₂) :
    (l.flatMap f).idxOf a < (l.flatMap f).idxOf b := by
  induction l with
  | nil => simp at hm₁
  | cons m ms ih =>
    rw [List.nodup_cons] at hl
    have hsplit := idxOf_flatMap_head_or_tail f fun m' hm' z hzm hzm' ↦
      hf_disj m List.mem_cons_self m' (List.mem_cons_of_mem _ hm')
        (fun h ↦ hl.1 (h ▸ hm')) z hzm hzm'
    have hf_disj_ms : ∀ x ∈ ms, ∀ y ∈ ms, x ≠ y → ∀ z, z ∈ f x → z ∉ f y :=
      fun x hx y hy hxy z hzx hzy ↦
        hf_disj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy z hzx hzy
    simp only [List.mem_cons] at hm₁ hm₂
    rcases hm₁ with rfl | hm₁' <;> rcases hm₂ with rfl | hm₂'
    · exact absurd hlt (lt_irrefl _)
    · rw [hsplit.1 a ha, hsplit.2 m₂ hm₂' b hb]
      exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem ha) (Nat.le_add_left _ _)
    · rw [List.idxOf_cons_self] at hlt; omega
    · have hne₁ : m ≠ m₁ := fun h ↦ hl.1 (h ▸ hm₁')
      have hne₂ : m ≠ m₂ := fun h ↦ hl.1 (h ▸ hm₂')
      rw [List.idxOf_cons, List.idxOf_cons] at hlt
      simp only [beq_eq_false_iff_ne.mpr hne₁, beq_eq_false_iff_ne.mpr hne₂, Bool.false_eq_true,
        ↓reduceIte] at hlt
      rw [hsplit.2 m₁ hm₁' a ha, hsplit.2 m₂ hm₂' b hb]
      exact Nat.add_lt_add_right (ih hl.2 hf_disj_ms hm₁' hm₂' (by omega)) _

private lemma idxOf_flatMap_le_iff_of_mem {α β : Type*} [BEq β] [LawfulBEq β]
    {l : List α} (hl : l.Nodup) (f : α → List β)
    (hf_disj : ∀ m₁ ∈ l, ∀ m₂ ∈ l, m₁ ≠ m₂ → ∀ z, z ∈ f m₁ → z ∉ f m₂)
    {m : α} (hm : m ∈ l) {a b : β} (ha : a ∈ f m) (hb : b ∈ f m) :
    (l.flatMap f).idxOf a ≤ (l.flatMap f).idxOf b ↔ (f m).idxOf a ≤ (f m).idxOf b := by
  induction l with
  | nil => simp at hm
  | cons hd tl ih =>
    rw [List.nodup_cons] at hl
    have hsplit := idxOf_flatMap_head_or_tail f fun m' hm' z hzm hzm' ↦
      hf_disj hd List.mem_cons_self m' (List.mem_cons_of_mem _ hm')
        (fun h ↦ hl.1 (h ▸ hm')) z hzm hzm'
    have hf_disj_tl : ∀ x ∈ tl, ∀ y ∈ tl, x ≠ y → ∀ z, z ∈ f x → z ∉ f y :=
      fun x hx y hy hxy z hzx hzy ↦
        hf_disj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy z hzx hzy
    rcases List.mem_cons.mp hm with rfl | hm'
    · rw [hsplit.1 a ha, hsplit.1 b hb]
    · rw [hsplit.2 m hm' a ha, hsplit.2 m hm' b hb, Nat.add_le_add_iff_right]
      exact ih hl.2 hf_disj_tl hm'

private lemma pairwise_map_of_mem {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {l : List α} {f : α → β} (hl : l.Pairwise R)
    (h : ∀ a ∈ l, ∀ b ∈ l, R a b → S (f a) (f b)) : (l.map f).Pairwise S := by
  rw [List.pairwise_iff_getElem] at hl ⊢
  intro i j hi hj hij
  rw [List.length_map] at hi hj
  simpa only [List.getElem_map] using
    h _ (List.getElem_mem hi) _ (List.getElem_mem hj) (hl i j hi hj hij)

private lemma eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ := by
  have hn₁ : l₁.Nodup := List.nodup_iff_pairwise_ne.mpr (h₁.imp fun h ↦ h.ne)
  have hn₂ : l₂.Nodup := List.nodup_iff_pairwise_ne.mpr (h₂.imp fun h ↦ h.ne)
  exact ((List.perm_ext_iff_of_nodup hn₁ hn₂).mpr hmem).eq_of_pairwise'
    (h₁.imp le_of_lt) (h₂.imp le_of_lt)

end Helpers

/-! ### 2. Forward map: set partitions to flattened permutations -/

section Forward

private abbrev blockMin {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (x : Fin n) :
    Fin n :=
  (P.part x).min' (P.part_nonempty.mpr (Finset.mem_univ x))

private def minSet {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun m ↦ ∀ y ∈ P.part m, m ≤ y

private lemma mem_minSet_iff {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (m : Fin n) :
    m ∈ minSet P ↔ ∀ y ∈ P.part m, m ≤ y := by simp [minSet]

private lemma part_blockMin {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (x : Fin n) :
    P.part (blockMin P x) = P.part x :=
  P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ x)) (Finset.min'_mem _ _)

private lemma blockMin_mem_minSet {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) : blockMin P x ∈ minSet P := by
  rw [mem_minSet_iff, part_blockMin]; exact fun y hy ↦ Finset.min'_le _ y hy

private lemma minSet_iff_exists_min' {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) : x ∈ minSet P ↔ ∃ B ∈ P.parts, ∃ hB : B.Nonempty, x = B.min' hB :=
  ⟨fun hx ↦ ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x),
      P.part_nonempty.mpr (Finset.mem_univ x), le_antisymm
        (Finset.le_min' _ _ _ ((mem_minSet_iff P x).mp hx))
        (Finset.min'_le _ x (P.mem_part (Finset.mem_univ x)))⟩,
    fun ⟨B, hB, hBne, h⟩ ↦ by
      rw [h, mem_minSet_iff, P.part_eq_of_mem hB (Finset.min'_mem _ hBne)]
      exact fun y hy ↦ Finset.min'_le _ y hy⟩

private lemma eq_of_mem_minSet_of_mem_part {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {m₁ m₂ : Fin n} (h₁ : m₁ ∈ minSet P)
    (h₂ : m₂ ∈ minSet P) (hm : m₁ ∈ P.part m₂) : m₁ = m₂ := by
  have hp : P.part m₁ = P.part m₂ := P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ m₂)) hm
  exact le_antisymm ((mem_minSet_iff P m₁).mp h₁ m₂ (hp ▸ P.mem_part (Finset.mem_univ m₂)))
    ((mem_minSet_iff P m₂).mp h₂ m₁ hm)

private lemma disjoint_part_of_ne_minSet {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {m₁ m₂ : Fin n} (h₁ : m₁ ∈ minSet P)
    (h₂ : m₂ ∈ minSet P) (hne : m₁ ≠ m₂) : Disjoint (P.part m₁) (P.part m₂) := by
  refine P.disjoint (P.part_mem.mpr (Finset.mem_univ m₁))
    (P.part_mem.mpr (Finset.mem_univ m₂)) fun heq ↦ hne ?_
  have hm₂ : m₂ ∈ P.part m₁ := by
    have : P.part m₁ = P.part m₂ := heq; rw [this]; exact P.mem_part (Finset.mem_univ m₂)
  exact (eq_of_mem_minSet_of_mem_part h₂ h₁ hm₂).symm

private lemma sort_part_eq_cons {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {m : Fin n} (hm : m ∈ minSet P) : (P.part m).sort = m :: (P.part m).sort.tail := by
  have hne : (P.part m).Nonempty := P.part_nonempty.mpr (Finset.mem_univ m)
  have hmin : (P.part m).min' hne = m :=
    le_antisymm (Finset.min'_le _ m (P.mem_part (Finset.mem_univ m)))
      (Finset.le_min' _ _ _ ((mem_minSet_iff P m).mp hm))
  have hlen : 0 < (P.part m).sort.length := by
    rw [Finset.length_sort]; exact Finset.card_pos.mpr hne
  cases hs : (P.part m).sort with
  | nil => simp [hs] at hlen
  | cons a tl =>
    have h0 := Finset.sorted_zero_eq_min' (s := P.part m) (h := hlen)
    simp only [hs, List.getElem_cons_zero] at h0; rw [h0.trans hmin]; rfl

private def blockWord {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (m : Fin n) :
    List (Fin n) :=
  (P.part m).sort.tail ++ [m]

private lemma mem_blockWord_iff {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {m x : Fin n} (hm : m ∈ minSet P) : x ∈ blockWord P m ↔ x ∈ P.part m := by
  rw [blockWord, List.mem_append, List.mem_singleton, ← Finset.mem_sort (· ≤ ·),
    sort_part_eq_cons hm, List.mem_cons]; tauto

private lemma nodup_blockWord {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {m : Fin n} (hm : m ∈ minSet P) : (blockWord P m).Nodup := by
  have hnd : (P.part m).sort.Nodup := Finset.sort_nodup _ _
  rw [sort_part_eq_cons hm, List.nodup_cons] at hnd
  rw [blockWord, List.nodup_append]
  refine ⟨hnd.2, List.nodup_singleton m, fun x hxt y hym heq ↦ ?_⟩
  have hxm : x = m := heq.trans (List.mem_singleton.mp hym)
  exact hnd.1 (hxm ▸ hxt)

private lemma length_blockWord {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {m : Fin n} (hm : m ∈ minSet P) : (blockWord P m).length = #(P.part m) := by
  have hlen := (P.part m).length_sort (· ≤ ·)
  rw [sort_part_eq_cons hm, List.length_cons] at hlen
  rw [blockWord, List.length_append, List.length_singleton, hlen]

private lemma tail_pairwise_lt {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {m : Fin n} (hm : m ∈ minSet P) :
    (P.part m).sort.tail.Pairwise (· < ·) ∧ ∀ y ∈ (P.part m).sort.tail, m < y := by
  have hs := (P.part m).sortedLT_sort.pairwise
  rw [sort_part_eq_cons hm, List.pairwise_cons] at hs; exact ⟨hs.2, hs.1⟩

private def partitionTailList {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    List (Fin n) :=
  (minSet P).sort.flatMap (blockWord P)

private lemma length_partitionTailList {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (partitionTailList P).length = n := by
  rw [partitionTailList, List.length_flatMap]
  have hmap : ((minSet P).sort.map (fun m ↦ (blockWord P m).length)).sum =
      ∑ m ∈ minSet P, #(P.part m) := by
    have heq : (minSet P).sort.map (fun m ↦ (blockWord P m).length) =
        (minSet P).sort.map (fun m ↦ #(P.part m)) :=
      List.map_congr_left fun m hm ↦ length_blockWord ((Finset.mem_sort (· ≤ ·)).mp hm)
    rw [heq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
  rw [hmap]
  have hbij : ∑ m ∈ minSet P, #(P.part m) = ∑ B ∈ P.parts, #B :=
    Finset.sum_bij (fun m _ ↦ P.part m) (fun m _ ↦ P.part_mem.mpr (Finset.mem_univ m))
      (fun m₁ hm₁ m₂ hm₂ heq ↦ eq_of_mem_minSet_of_mem_part hm₁ hm₂ <| by
        have : P.part m₁ = P.part m₂ := heq
        rw [← this]; exact P.mem_part (Finset.mem_univ m₁))
      (fun B hB ↦ ⟨B.min' (P.nonempty_of_mem_parts hB),
        (minSet_iff_exists_min' P _).mpr ⟨B, hB, _, rfl⟩,
        P.part_eq_of_mem hB (Finset.min'_mem _ _)⟩) (fun _ _ ↦ rfl)
  rw [hbij, P.sum_card_parts, Finset.card_univ, Fintype.card_fin]

private lemma nodup_partitionTailList {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (partitionTailList P).Nodup := by
  refine nodup_flatMap_of_pairwiseDisjoint (Finset.sort_nodup _ _) (blockWord P)
    (fun m hm ↦ nodup_blockWord ((Finset.mem_sort (· ≤ ·)).mp hm)) ?_
  intro m₁ hm₁ m₂ hm₂ hne z hz₁ hz₂
  rw [Finset.mem_sort] at hm₁ hm₂
  rw [mem_blockWord_iff hm₁] at hz₁; rw [mem_blockWord_iff hm₂] at hz₂
  exact Finset.disjoint_left.mp (disjoint_part_of_ne_minSet hm₁ hm₂ hne) hz₁ hz₂

private lemma mem_partitionTailList {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) : x ∈ partitionTailList P := by
  refine List.mem_flatMap.mpr
    ⟨blockMin P x, (Finset.mem_sort (· ≤ ·)).mpr (blockMin_mem_minSet P x), ?_⟩
  rw [mem_blockWord_iff (blockMin_mem_minSet P x), part_blockMin]
  exact P.mem_part (Finset.mem_univ x)

private lemma idxOf_tailList_lt_len {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) : (partitionTailList P).idxOf x < (partitionTailList P).length :=
  List.idxOf_lt_length_of_mem (mem_partitionTailList P x)

private lemma eq_of_idxOf_tailList_eq {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {x y : Fin n} (h : (partitionTailList P).idxOf x = (partitionTailList P).idxOf y) : x = y := by
  have hx := List.getElem_idxOf (idxOf_tailList_lt_len P x)
  have hy := List.getElem_idxOf (idxOf_tailList_lt_len P y)
  rw [← hx, ← hy]; congr 1

private abbrev tailAt {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (j : Fin n) :
    Fin n :=
  (partitionTailList P)[j.val]'(by rw [length_partitionTailList]; exact j.isLt)

private lemma idxOf_tailAt {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (j : Fin n) :
    (partitionTailList P).idxOf (tailAt P j) = j.val :=
  (nodup_partitionTailList P).idxOf_getElem j.val (by rw [length_partitionTailList]; exact j.isLt)

private def partitionWord {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    List (Fin (n + 1)) :=
  0 :: (partitionTailList P).map Fin.succ

private lemma length_partitionWord {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (partitionWord P).length = n + 1 := by simp [partitionWord, length_partitionTailList]

private lemma nodup_partitionWord {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (partitionWord P).Nodup := by
  rw [partitionWord, List.nodup_cons]
  exact ⟨by simp [Fin.succ_ne_zero], (nodup_partitionTailList P).map (Fin.succ_injective n)⟩

private def partitionToPerm {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Perm (Fin (n + 1)) :=
  permOfList (partitionWord P) (length_partitionWord P) (nodup_partitionWord P)

private lemma partitionToPerm_zero {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    partitionToPerm P 0 = 0 := by
  simp [partitionToPerm, permOfList_apply, partitionWord]

private lemma partitionToPerm_succ {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (j : Fin n) : partitionToPerm P j.succ = (tailAt P j).succ := by
  simp [partitionToPerm, permOfList_apply, partitionWord, tailAt]

private lemma symm_succ_partitionToPerm {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) :
    (partitionToPerm P).symm x.succ =
      ⟨(partitionTailList P).idxOf x + 1, by
        have hlt := idxOf_tailList_lt_len P x; rw [length_partitionTailList] at hlt; omega⟩ := by
  apply (partitionToPerm P).injective
  have hlt : (partitionTailList P).idxOf x < n := by
    have := idxOf_tailList_lt_len P x; rw [length_partitionTailList] at this; exact this
  rw [(partitionToPerm P).apply_symm_apply]
  change x.succ = partitionToPerm P (⟨(partitionTailList P).idxOf x, hlt⟩ : Fin n).succ
  rw [partitionToPerm_succ]
  exact congrArg Fin.succ (List.getElem_idxOf (idxOf_tailList_lt_len P x)).symm

private lemma idxOf_tailList_lt_of_lt {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {m₁ m₂ a b : Fin n}
    (hm₁ : m₁ ∈ minSet P) (hm₂ : m₂ ∈ minSet P) (hlt : m₁ < m₂)
    (ha : a ∈ P.part m₁) (hb : b ∈ P.part m₂) :
    (partitionTailList P).idxOf a < (partitionTailList P).idxOf b := by
  have hm₁s : m₁ ∈ (minSet P).sort := (Finset.mem_sort (· ≤ ·)).mpr hm₁
  have hm₂s : m₂ ∈ (minSet P).sort := (Finset.mem_sort (· ≤ ·)).mpr hm₂
  have hidx_lt : (minSet P).sort.idxOf m₁ < (minSet P).sort.idxOf m₂ := by
    by_contra hge; push Not at hge
    have h1l := List.idxOf_lt_length_of_mem hm₁s; have h2l := List.idxOf_lt_length_of_mem hm₂s
    rcases eq_or_lt_of_le hge with heq | hgt
    · have h1 := List.getElem_idxOf h1l; have h2 := List.getElem_idxOf h2l
      have h3 : ((minSet P).sort)[(minSet P).sort.idxOf m₁] =
          ((minSet P).sort)[(minSet P).sort.idxOf m₂] := by congr 1; exact heq.symm
      rw [h1, h2] at h3; exact hlt.ne h3
    · have hget := (List.pairwise_iff_getElem.mp (minSet P).sortedLT_sort.pairwise) _ _ h2l h1l hgt
      rw [List.getElem_idxOf h2l, List.getElem_idxOf h1l] at hget; exact lt_asymm hlt hget
  refine idxOf_flatMap_lt_of_idxOf_lt (Finset.sort_nodup _ _) (blockWord P) ?_ hm₁s hm₂s
    hidx_lt ((mem_blockWord_iff hm₁).mpr ha) ((mem_blockWord_iff hm₂).mpr hb)
  intro x hx y hy hxy z hzx hzy
  rw [Finset.mem_sort] at hx hy; rw [mem_blockWord_iff hx] at hzx; rw [mem_blockWord_iff hy] at hzy
  exact Finset.disjoint_left.mp (disjoint_part_of_ne_minSet hx hy hxy) hzx hzy

private lemma idxOf_tailList_le_iff_of_mem {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {m a b : Fin n}
    (hm : m ∈ minSet P) (ha : a ∈ P.part m) (hb : b ∈ P.part m) :
    (partitionTailList P).idxOf a ≤ (partitionTailList P).idxOf b ↔
      (blockWord P m).idxOf a ≤ (blockWord P m).idxOf b := by
  refine idxOf_flatMap_le_iff_of_mem (Finset.sort_nodup _ _) (blockWord P) ?_
    ((Finset.mem_sort (· ≤ ·)).mpr hm) ((mem_blockWord_iff hm).mpr ha)
    ((mem_blockWord_iff hm).mpr hb)
  intro x hx y hy hxy z hzx hzy
  rw [Finset.mem_sort] at hx hy; rw [mem_blockWord_iff hx] at hzx; rw [mem_blockWord_iff hy] at hzy
  exact Finset.disjoint_left.mp (disjoint_part_of_ne_minSet hx hy hxy) hzx hzy

private lemma blockWord_idxOf_le_min {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {m x : Fin n} (hm : m ∈ minSet P)
    (hx : x ∈ P.part m) : (blockWord P m).idxOf x ≤ (blockWord P m).idxOf m := by
  have hx_mem : x ∈ blockWord P m := (mem_blockWord_iff hm).mpr hx
  have hnd : (P.part m).sort.Nodup := Finset.sort_nodup _ _
  rw [sort_part_eq_cons hm, List.nodup_cons] at hnd
  have hm_idx : (blockWord P m).idxOf m = (P.part m).sort.tail.length := by
    rw [blockWord, List.idxOf_append, ite_eq_right_iff.mpr (fun h ↦ absurd h hnd.1),
      List.idxOf_cons_self, zero_add]
  have hlt := List.idxOf_lt_length_of_mem hx_mem
  have hlen : (blockWord P m).length = (P.part m).sort.tail.length + 1 := by simp [blockWord]
  omega

private lemma exists_lt_idxOf_of_one_lt_card {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {m : Fin n} (hm : m ∈ minSet P)
    (hc : 1 < #(P.part m)) :
    ∃ z ∈ P.part m, (partitionTailList P).idxOf z < (partitionTailList P).idxOf m := by
  have hemp : (P.part m).sort.tail ≠ [] := fun h ↦ by
    have hl := (P.part m).length_sort (· ≤ ·)
    rw [sort_part_eq_cons hm, h, List.length_singleton] at hl; omega
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hemp
  have hz_part : z ∈ P.part m := by
    rw [← Finset.mem_sort (· ≤ ·), sort_part_eq_cons hm]; exact List.mem_cons_of_mem _ hz
  have hnd := Finset.sort_nodup (P.part m) (· ≤ ·)
  rw [sort_part_eq_cons hm, List.nodup_cons] at hnd
  have hle := (idxOf_tailList_le_iff_of_mem hm hz_part
    (P.mem_part (Finset.mem_univ m))).mpr (blockWord_idxOf_le_min hm hz_part)
  exact ⟨z, hz_part, lt_of_le_of_ne hle fun heq ↦ hnd.1 ((eq_of_idxOf_tailList_eq heq) ▸ hz)⟩

private lemma mem_rminSet_partitionToPerm_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (j : Fin n) :
    j.succ ∈ (partitionToPerm P).rminSet ↔ tailAt P j ∈ minSet P := by
  set x := tailAt P j; set m := blockMin P x
  have hm_min : m ∈ minSet P := blockMin_mem_minSet P x
  have hxm : x ∈ P.part m := part_blockMin P x ▸ P.mem_part (Finset.mem_univ x)
  have hj_idx : (partitionTailList P).idxOf x = j.val := idxOf_tailAt P j
  rw [Equiv.Perm.mem_rminSet_iff, Equiv.Perm.isRightToLeftMinAt_iff]
  constructor
  · intro hrmin; by_contra hx_not
    have hle_idx := (idxOf_tailList_le_iff_of_mem hm_min hxm
      (P.mem_part (Finset.mem_univ m))).mpr (blockWord_idxOf_le_min hm_min hxm)
    have hlt_idx : j.val < (partitionTailList P).idxOf m :=
      hj_idx ▸ lt_of_le_of_ne hle_idx fun heq ↦ hx_not (eq_of_idxOf_tailList_eq heq ▸ hm_min)
    have hm_len : (partitionTailList P).idxOf m < n := by
      have := idxOf_tailList_lt_len P m; have hlen := length_partitionTailList P; omega
    have hlt_perm := hrmin (⟨(partitionTailList P).idxOf m, hm_len⟩ : Fin n).succ
      (Fin.succ_lt_succ_iff.mpr hlt_idx)
    rw [partitionToPerm_succ, partitionToPerm_succ, Fin.succ_lt_succ_iff] at hlt_perm
    have hget : tailAt P ⟨(partitionTailList P).idxOf m, hm_len⟩ = m :=
      List.getElem_idxOf (idxOf_tailList_lt_len P m)
    rw [hget] at hlt_perm
    exact not_lt_of_ge ((mem_minSet_iff P m).mp hm_min x hxm) hlt_perm
  · intro hx_min t ht
    rcases Fin.exists_succ_eq_of_ne_zero (Fin.pos_iff_ne_zero.mp ((Fin.zero_le j.succ).trans_lt ht))
      with ⟨k, rfl⟩
    have hjk : j.val < k.val := Fin.succ_lt_succ_iff.mp ht
    rw [partitionToPerm_succ, partitionToPerm_succ, Fin.succ_lt_succ_iff]
    set y := tailAt P k; set my := blockMin P y
    have hmy_min : my ∈ minSet P := blockMin_mem_minSet P y
    have hym : y ∈ P.part my := part_blockMin P y ▸ P.mem_part (Finset.mem_univ y)
    have hk_idx : (partitionTailList P).idxOf y = k.val := idxOf_tailAt P k
    have hmy_gt : x < my := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with hmeq | hlt_my
      · have hym' : y ∈ P.part x := hmeq ▸ hym
        have hle_k := (idxOf_tailList_le_iff_of_mem hx_min hym'
          (P.mem_part (Finset.mem_univ x))).mpr (blockWord_idxOf_le_min hx_min hym')
        omega
      · have hlt_kj := idxOf_tailList_lt_of_lt hmy_min hx_min hlt_my hym
          (P.mem_part (Finset.mem_univ x))
        omega
    exact lt_of_lt_of_le hmy_gt ((mem_minSet_iff P my).mp hmy_min y hym)

private lemma isRunStartAt_succ_partitionToPerm_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (j : Fin n) :
    IsRunStartAt (partitionToPerm P) j.succ ↔
      tailAt P j ∈ minSet P ∧ 1 < #(P.part (tailAt P j)) := by
  set b := tailAt P j
  rw [isRunStartAt_succ_iff]
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · have hj_eq : j = ⟨0, j.pos⟩ := Fin.ext hj0
    rw [hj_eq]
    change partitionToPerm P (⟨0, j.pos⟩ : Fin n).succ < partitionToPerm P 0 ↔ _
    rw [partitionToPerm_zero, partitionToPerm_succ]
    refine ⟨fun h ↦ absurd h (Fin.not_lt_zero _), fun ⟨hb_min, hb_card⟩ ↦ ?_⟩
    obtain ⟨z, _, hz_lt⟩ := exists_lt_idxOf_of_one_lt_card hb_min hb_card
    have hb_idx : (partitionTailList P).idxOf b = 0 := by simpa [b, hj0] using idxOf_tailAt P j
    omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
    have hkn : k < n := by omega
    have hj_cast : j.castSucc = (⟨k, hkn⟩ : Fin n).succ := Fin.ext (by simp [hk])
    rw [hj_cast, partitionToPerm_succ, partitionToPerm_succ, Fin.succ_lt_succ_iff]
    set a := tailAt P ⟨k, hkn⟩; set ma := blockMin P a; set mb := blockMin P b
    have hma_min : ma ∈ minSet P := blockMin_mem_minSet P a
    have hmb_min : mb ∈ minSet P := blockMin_mem_minSet P b
    have ham : a ∈ P.part ma := part_blockMin P a ▸ P.mem_part (Finset.mem_univ a)
    have hbm : b ∈ P.part mb := part_blockMin P b ▸ P.mem_part (Finset.mem_univ b)
    have ha_idx : (partitionTailList P).idxOf a = k := idxOf_tailAt P ⟨k, hkn⟩
    have hb_idx : (partitionTailList P).idxOf b = k + 1 := by
      simpa [b, hk] using idxOf_tailAt P j
    have hm_le : ma ≤ mb := by
      by_contra hgt; push Not at hgt
      have hlt := idxOf_tailList_lt_of_lt hmb_min hma_min hgt hbm ham; omega
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · rw [← hm_eq] at hbm
      have hab_ne : a ≠ b := fun heq ↦ by have := congrArg (partitionTailList P).idxOf heq; omega
      by_cases hbm_eq : b = ma
      · have hcard : 1 < #(P.part b) :=
          Finset.one_lt_card.mpr ⟨a, hbm_eq ▸ ham, b, P.mem_part (Finset.mem_univ b), hab_ne⟩
        have hlt_ba : b < a :=
          lt_of_le_of_ne ((mem_minSet_iff P b).mp (hbm_eq ▸ hma_min) a (hbm_eq ▸ ham)) hab_ne.symm
        exact ⟨fun _ ↦ ⟨hbm_eq ▸ hma_min, hcard⟩, fun _ ↦ hlt_ba⟩
      · have ha_ne_ma : a ≠ ma := fun heq ↦ by
          have hle := (idxOf_tailList_le_iff_of_mem hma_min hbm
            (P.mem_part (Finset.mem_univ ma))).mpr (blockWord_idxOf_le_min hma_min hbm)
          have hma_idx : (partitionTailList P).idxOf ma = k := heq ▸ ha_idx
          omega
        have ha_tail : a ∈ (P.part ma).sort.tail := by
          simpa [blockWord, ha_ne_ma] using (mem_blockWord_iff hma_min).mpr ham
        have hb_tail : b ∈ (P.part ma).sort.tail := by
          simpa [blockWord, hbm_eq] using (mem_blockWord_iff hma_min).mpr hbm
        have hbw_idx : (blockWord P ma).idxOf a < (blockWord P ma).idxOf b := by
          refine lt_of_le_of_ne ((idxOf_tailList_le_iff_of_mem hma_min ham hbm).mp (by omega))
            fun heq ↦ hab_ne ?_
          have h1l := List.idxOf_lt_length_of_mem ((mem_blockWord_iff hma_min).mpr ham)
          have h2l := List.idxOf_lt_length_of_mem ((mem_blockWord_iff hma_min).mpr hbm)
          have h3 : (blockWord P ma)[(blockWord P ma).idxOf a]'h1l =
              (blockWord P ma)[(blockWord P ma).idxOf b]'h2l := by congr 1
          rwa [List.getElem_idxOf h1l, List.getElem_idxOf h2l] at h3
        have htail_idx : (P.part ma).sort.tail.idxOf a < (P.part ma).sort.tail.idxOf b := by
          rwa [blockWord, List.idxOf_append, ite_eq_left_iff.mpr (fun h ↦ absurd ha_tail h),
            List.idxOf_append, ite_eq_left_iff.mpr (fun h ↦ absurd hb_tail h)] at hbw_idx
        have hal := List.idxOf_lt_length_of_mem ha_tail
        have hbl := List.idxOf_lt_length_of_mem hb_tail
        have hab_lt :=
          (List.pairwise_iff_getElem.mp (tail_pairwise_lt hma_min).1) _ _ hal hbl htail_idx
        rw [List.getElem_idxOf hal, List.getElem_idxOf hbl] at hab_lt
        have hb_not_min : b ∉ minSet P := fun hb_min ↦ hbm_eq <|
          eq_of_mem_minSet_of_mem_part hb_min hma_min hbm
        exact ⟨fun hlt ↦ absurd hlt (not_lt_of_gt hab_lt),
          fun ⟨hb_min, _⟩ ↦ absurd hb_min hb_not_min⟩
    · have ha_eq_ma : a = ma := by
        by_contra ha_ne
        have hle := (idxOf_tailList_le_iff_of_mem hma_min ham
          (P.mem_part (Finset.mem_univ ma))).mpr (blockWord_idxOf_le_min hma_min ham)
        have hne : (partitionTailList P).idxOf a ≠ (partitionTailList P).idxOf ma := fun heq ↦
          ha_ne (eq_of_idxOf_tailList_eq heq)
        have hlt2 := idxOf_tailList_lt_of_lt hma_min hmb_min hm_lt
          (P.mem_part (Finset.mem_univ ma)) hbm
        omega
      have hab_lt : a < b :=
        ha_eq_ma ▸ lt_of_lt_of_le hm_lt ((mem_minSet_iff P mb).mp hmb_min b hbm)
      refine ⟨fun hlt ↦ absurd hlt (not_lt_of_gt hab_lt), fun ⟨hb_min, hb_card⟩ ↦ ?_⟩
      have hb_eq_mb : b = mb := eq_of_mem_minSet_of_mem_part hb_min hmb_min hbm
      rw [hb_eq_mb] at hb_card
      obtain ⟨z, hz_part, hlt_z⟩ := exists_lt_idxOf_of_one_lt_card hmb_min hb_card
      have hlt_az := idxOf_tailList_lt_of_lt hma_min hmb_min hm_lt ham hz_part
      rw [← hb_eq_mb] at hlt_z; omega

private lemma isFlattened_partitionToPerm {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : IsFlattened (partitionToPerm P) := by
  rw [isFlattened_iff]
  intro i j hij hi hj
  rcases Fin.exists_succ_eq_of_ne_zero (Fin.pos_iff_ne_zero.mp ((Fin.zero_le i).trans_lt hij))
    with ⟨k₂, rfl⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k₁, rfl⟩
  · rw [partitionToPerm_zero, partitionToPerm_succ]; exact Fin.succ_pos _
  · have hk : k₁.val < k₂.val := Fin.succ_lt_succ_iff.mp hij
    have hm₁ := ((isRunStartAt_succ_partitionToPerm_iff P k₁).mp hi).1
    have hm₂ := ((isRunStartAt_succ_partitionToPerm_iff P k₂).mp hj).1
    rw [partitionToPerm_succ, partitionToPerm_succ, Fin.succ_lt_succ_iff]
    have h1 := idxOf_tailAt P k₁; have h2 := idxOf_tailAt P k₂
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [← heq] at h1; omega
    · have hlt := idxOf_tailList_lt_of_lt hm₂ hm₁ hgt
        (P.mem_part (Finset.mem_univ _)) (P.mem_part (Finset.mem_univ _))
      omega

/-- The forward map of Section 4 (`main.tex` lines 397–399), sending a set partition
`P : Finpartition (Finset.univ : Finset (Fin n))` to a flattened permutation over `Fin (n + 1)`. -/
def partitionToFlattened (n : ℕ) (P : Finpartition (Finset.univ : Finset (Fin n))) :
    {σ : Perm (Fin (n + 1)) // σ ∈ flattenedPerms (n + 1)} :=
  ⟨partitionToPerm P, (mem_flattenedPerms_iff _).mpr (isFlattened_partitionToPerm P)⟩

@[simp]
theorem partitionToFlattened_apply_zero (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (partitionToFlattened n P).1 0 = 0 := partitionToPerm_zero P

theorem isFlattened_partitionToFlattened (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsFlattened (partitionToFlattened n P).1 := isFlattened_partitionToPerm P

theorem mem_rminSet_partitionToFlattened_iff (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin (n + 1)) :
    i ∈ (partitionToFlattened n P).1.rminSet ↔
      i = 0 ∨ ∃ B ∈ P.parts, ∃ hB : B.Nonempty,
        (partitionToFlattened n P).1 i = (B.min' hB).succ := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Equiv.Perm.mem_rminSet_iff, Equiv.Perm.isRightToLeftMinAt_iff,
      partitionToFlattened_apply_zero, Fin.pos_iff_ne_zero, true_or, iff_true]
    intro j hj h0
    exact hj ((partitionToFlattened n P).1.injective
      (h0.trans (partitionToFlattened_apply_zero n P).symm))
  · change j.succ ∈ (partitionToPerm P).rminSet ↔
      j.succ = 0 ∨ ∃ B ∈ P.parts, ∃ hB : B.Nonempty, partitionToPerm P j.succ = (B.min' hB).succ
    rw [mem_rminSet_partitionToPerm_iff P j, or_iff_right (Fin.succ_ne_zero j),
      partitionToPerm_succ, minSet_iff_exists_min']
    exact ⟨fun ⟨B, hB, hBne, h⟩ ↦ ⟨B, hB, hBne, congrArg Fin.succ h⟩,
      fun ⟨B, hB, hBne, h⟩ ↦ ⟨B, hB, hBne, Fin.succ_inj.mp h⟩⟩

/-- The run count of `partitionToFlattened n P` equals `#{B ∈ P.parts | 1 < B.card} + 1`. -/
theorem runCount_partitionToFlattened (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    runCount (partitionToFlattened n P).1 = #{B ∈ P.parts | 1 < B.card} + 1 := by
  rw [runCount_def, runStartSet_succ_eq, Finset.card_insert_of_notMem (by simp), Finset.card_map]
  congr 1
  refine Finset.card_bij (fun j _ ↦ P.part (tailAt P j))
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun B hB ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨P.part_mem.mpr (Finset.mem_univ _),
      ((isRunStartAt_succ_partitionToPerm_iff P j).mp ((isRunStartAt_succ_iff _ j).mpr hj)).2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have h₁ := ((isRunStartAt_succ_partitionToPerm_iff P j₁).mp
      ((isRunStartAt_succ_iff _ j₁).mpr hj₁)).1
    have h₂ := ((isRunStartAt_succ_partitionToPerm_iff P j₂).mp
      ((isRunStartAt_succ_iff _ j₂).mpr hj₂)).1
    have hmeq : tailAt P j₁ = tailAt P j₂ := le_antisymm
      ((mem_minSet_iff P _).mp h₁ _ (heq ▸ P.mem_part (Finset.mem_univ _)))
      ((mem_minSet_iff P _).mp h₂ _ (heq.symm ▸ P.mem_part (Finset.mem_univ _)))
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_partitionTailList P)).mp hmeq)
  · simp only [Finset.mem_filter] at hB
    set m := B.min' (P.nonempty_of_mem_parts hB.1)
    have hm_min : m ∈ minSet P := (minSet_iff_exists_min' P m).mpr ⟨B, hB.1, _, rfl⟩
    have hm_len : (partitionTailList P).idxOf m < n := by
      have := idxOf_tailList_lt_len P m; have hlen := length_partitionTailList P; omega
    have hget : tailAt P ⟨(partitionTailList P).idxOf m, hm_len⟩ = m :=
      List.getElem_idxOf (idxOf_tailList_lt_len P m)
    have hpart_m : P.part m = B := P.part_eq_of_mem hB.1 (Finset.min'_mem _ _)
    refine ⟨⟨(partitionTailList P).idxOf m, hm_len⟩, ?_, by simp only [hget, hpart_m]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← isRunStartAt_succ_iff]
    change IsRunStartAt (partitionToPerm P) _
    rw [isRunStartAt_succ_partitionToPerm_iff, hget, hpart_m]
    exact ⟨hm_min, hB.2⟩

end Forward

/-! ### 3. Inverse map and two-sided inverse proofs -/

section Inverse

private def nextRmin {n : ℕ} (σ : Perm (Fin (n + 1))) (i : Fin (n + 1)) : Fin (n + 1) :=
  (σ.rminSet.filter (i ≤ ·)).min'
    ⟨Fin.last n, Finset.mem_filter.mpr
      ⟨σ.pred_mem_rminSet (Nat.lt_succ_self n), Fin.le_last i⟩⟩

private lemma nextRmin_mem_rminSet {n : ℕ} (σ : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    nextRmin σ i ∈ σ.rminSet := (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

private lemma le_nextRmin {n : ℕ} (σ : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    i ≤ nextRmin σ i := (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

private lemma nextRmin_le_of_mem_rminSet {n : ℕ} (σ : Perm (Fin (n + 1))) {i r : Fin (n + 1)}
    (hr : r ∈ σ.rminSet) (hir : i ≤ r) : nextRmin σ i ≤ r :=
  Finset.min'_le _ r (Finset.mem_filter.mpr ⟨hr, hir⟩)

private lemma nextRmin_eq_iff {n : ℕ} (σ : Perm (Fin (n + 1))) (i r : Fin (n + 1)) :
    nextRmin σ i = r ↔ r ∈ σ.rminSet ∧ i ≤ r ∧ ∀ m ∈ σ.rminSet, i ≤ m → r ≤ m :=
  ⟨fun h ↦ h ▸ ⟨nextRmin_mem_rminSet σ i, le_nextRmin σ i,
      fun _ hm him ↦ nextRmin_le_of_mem_rminSet σ hm him⟩,
    fun ⟨hr, hir, hmin⟩ ↦ le_antisymm (nextRmin_le_of_mem_rminSet σ hr hir)
      (hmin _ (nextRmin_mem_rminSet σ i) (le_nextRmin σ i))⟩

private lemma nextRmin_eq_nextRmin_iff {n : ℕ} (σ : Perm (Fin (n + 1))) (i₁ i₂ : Fin (n + 1)) :
    nextRmin σ i₁ = nextRmin σ i₂ ↔ ∀ r ∈ σ.rminSet, (i₁ ≤ r ↔ i₂ ≤ r) :=
  ⟨fun heq _ hr ↦ ⟨fun h₁ ↦ (le_nextRmin σ i₂).trans (heq ▸ nextRmin_le_of_mem_rminSet σ hr h₁),
      fun h₂ ↦ (le_nextRmin σ i₁).trans (heq.symm ▸ nextRmin_le_of_mem_rminSet σ hr h₂)⟩,
    fun hiff ↦ (nextRmin_eq_iff _ _ _).mpr ⟨nextRmin_mem_rminSet σ i₂,
      (hiff _ (nextRmin_mem_rminSet σ i₂)).mpr (le_nextRmin σ i₂),
      fun m hm him ↦ nextRmin_le_of_mem_rminSet σ hm ((hiff m hm).mp him)⟩⟩

private lemma apply_nextRmin_le {n : ℕ} (σ : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    σ (nextRmin σ i) ≤ σ i := by
  set r := nextRmin σ i
  set S : Finset (Fin (n + 1)) := Finset.univ.filter fun u ↦ i ≤ u ∧ u ≤ r
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, le_nextRmin σ i⟩⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := S.exists_min_image σ hS
  have hu₀_bounds := (Finset.mem_filter.mp hu₀_mem).2
  have hu₀_rmin : u₀ ∈ σ.rminSet := by
    rw [Equiv.Perm.mem_rminSet_iff, Equiv.Perm.isRightToLeftMinAt_iff]
    intro t ht
    rcases le_or_gt t r with htr | hrt
    · exact lt_of_le_of_ne (hu₀_min t (Finset.mem_filter.mpr ⟨Finset.mem_univ t,
        hu₀_bounds.1.trans ht.le, htr⟩)) fun heq ↦ ht.ne (σ.injective heq)
    · have hr_lt := ((Equiv.Perm.mem_rminSet_iff σ r).mp (nextRmin_mem_rminSet σ i)) t hrt
      exact (hu₀_min r (Finset.mem_filter.mpr
        ⟨Finset.mem_univ r, le_nextRmin σ i, le_rfl⟩)).trans_lt hr_lt
  have hu₀_eq : u₀ = r :=
    le_antisymm hu₀_bounds.2 (nextRmin_le_of_mem_rminSet σ hu₀_rmin hu₀_bounds.1)
  rw [← hu₀_eq]
  exact hu₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, le_nextRmin σ i⟩)

@[instance_reducible]
private def instDecidableRelRminKer {n : ℕ} (σ : Perm (Fin (n + 1))) :
    DecidableRel (Setoid.ker fun x : Fin n ↦ nextRmin σ (σ.symm x.succ)).r :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = _))

attribute [local instance] instDecidableRelRminKer

private def rminPartition {n : ℕ} (σ : Perm (Fin (n + 1))) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofSetoid (Setoid.ker fun x : Fin n ↦ nextRmin σ (σ.symm x.succ))

/-- The inverse map of Section 4 (`main.tex` line 408), cutting a flattened permutation `σ`
right after each right-to-left minimum (`σ.rminSet`), removing `0` at index `0`, and shifting the
remaining blocks down by `Fin.pred`. -/
def flattenedToPartition (n : ℕ) (σ : {σ : Perm (Fin (n + 1)) // σ ∈ flattenedPerms (n + 1)}) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  rminPartition σ.1

theorem mem_part_flattenedToPartition_iff {n : ℕ}
    (σ : {σ : Perm (Fin (n + 1)) // σ ∈ flattenedPerms (n + 1)}) (x y : Fin n) :
    y ∈ (flattenedToPartition n σ).part x ↔
      ∀ r ∈ σ.1.rminSet, (σ.1.symm x.succ ≤ r ↔ σ.1.symm y.succ ≤ r) := by
  change y ∈ (rminPartition σ.1).part x ↔ _
  rw [rminPartition, Finpartition.mem_part_ofSetoid_iff_rel]
  exact nextRmin_eq_nextRmin_iff σ.1 (σ.1.symm x.succ) (σ.1.symm y.succ)

private lemma eq_of_part_eq {α : Type*} [DecidableEq α] {s : Finset α} {P Q : Finpartition s}
    (h : ∀ x ∈ s, P.part x = Q.part x) : P = Q := by
  ext B
  exact ⟨fun hB ↦ by
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
      rw [← P.part_eq_of_mem hB hx, h x (P.le hB hx)]; exact Q.part_mem.mpr (P.le hB hx),
    fun hB ↦ by
      obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hB
      rw [← Q.part_eq_of_mem hB hx, ← h x (Q.le hB hx)]; exact P.part_mem.mpr (Q.le hB hx)⟩

private lemma nextRmin_partitionToPerm {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (x : Fin n) :
    nextRmin (partitionToPerm P) ((partitionToPerm P).symm x.succ) =
      (partitionToPerm P).symm (blockMin P x).succ := by
  set σ := partitionToPerm P; set mx := blockMin P x
  have hmx_min : mx ∈ minSet P := blockMin_mem_minSet P x
  rw [nextRmin_eq_iff]
  refine ⟨?_, ?_, fun r hr hxr ↦ ?_⟩
  · change (partitionToFlattened n P).1.symm mx.succ ∈ (partitionToFlattened n P).1.rminSet
    rw [mem_rminSet_partitionToFlattened_iff]
    exact Or.inr ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x),
      P.part_nonempty.mpr (Finset.mem_univ x),
      (partitionToFlattened n P).1.apply_symm_apply mx.succ⟩
  · rw [symm_succ_partitionToPerm, symm_succ_partitionToPerm, Fin.le_def]; dsimp only
    exact Nat.succ_le_succ ((idxOf_tailList_le_iff_of_mem hmx_min
      (part_blockMin P x ▸ P.mem_part (Finset.mem_univ x))
      (P.mem_part (Finset.mem_univ mx))).mpr
        (blockWord_idxOf_le_min hmx_min (part_blockMin P x ▸ P.mem_part (Finset.mem_univ x))))
  · have hr0 : r ≠ 0 := fun hr0 ↦ by
      rw [hr0] at hxr; have h0 := congrArg σ (Fin.le_zero_iff.mp hxr)
      rw [σ.apply_symm_apply, partitionToPerm_zero] at h0; exact Fin.succ_ne_zero x h0
    rcases Fin.exists_succ_eq_of_ne_zero hr0 with ⟨k, rfl⟩
    have hmin_k := (mem_rminSet_partitionToPerm_iff P k).mp hr
    set mk := tailAt P k
    have hk_symm : σ.symm mk.succ = k.succ := by
      apply σ.injective; rw [σ.apply_symm_apply, partitionToPerm_succ]
    rw [← hk_symm, symm_succ_partitionToPerm, symm_succ_partitionToPerm, Fin.le_def] at hxr ⊢
    dsimp only at hxr ⊢
    have hmx_le_mk : mx ≤ mk := by
      by_contra hlt; push Not at hlt
      have hidx := idxOf_tailList_lt_of_lt hmin_k hmx_min hlt (P.mem_part (Finset.mem_univ mk))
        (part_blockMin P x ▸ P.mem_part (Finset.mem_univ x))
      omega
    rcases eq_or_lt_of_le hmx_le_mk with hmeq | hlt
    · rw [hmeq]
    · exact Nat.succ_le_succ (idxOf_tailList_lt_of_lt hmx_min hmin_k hlt
        (P.mem_part (Finset.mem_univ mx)) (P.mem_part (Finset.mem_univ mk))).le

@[simp]
theorem flattenedToPartition_partitionToFlattened (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    flattenedToPartition n (partitionToFlattened n P) = P := by
  refine eq_of_part_eq fun x _ ↦ Finset.ext fun y ↦ ?_
  rw [mem_part_flattenedToPartition_iff, ← nextRmin_eq_nextRmin_iff]
  change nextRmin (partitionToPerm P) ((partitionToPerm P).symm x.succ) =
      nextRmin (partitionToPerm P) ((partitionToPerm P).symm y.succ) ↔ _
  rw [nextRmin_partitionToPerm P x, nextRmin_partitionToPerm P y]
  constructor
  · intro heq
    have hm_eq : blockMin P x = blockMin P y :=
      Fin.succ_inj.mp ((partitionToPerm P).symm.injective heq)
    have hpy : P.part y = P.part x := by rw [← part_blockMin P y, ← hm_eq, part_blockMin P x]
    exact hpy ▸ P.mem_part (Finset.mem_univ y)
  · intro hyx
    have hpy : P.part y = P.part x := P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ x)) hyx
    simp only [blockMin, hpy]

private lemma zero_mem_rminSet_of_isFlattened {n : ℕ} {σ : Perm (Fin (n + 1))}
    (hσ : IsFlattened σ) : (0 : Fin (n + 1)) ∈ σ.rminSet := by
  rw [Equiv.Perm.mem_rminSet_iff, Equiv.Perm.isRightToLeftMinAt_iff]
  intro j hj
  rw [apply_zero_of_isFlattened hσ]
  exact Fin.pos_iff_ne_zero.mpr fun h0 ↦ (Fin.pos_iff_ne_zero.mp hj)
    (σ.injective (h0.trans (apply_zero_of_isFlattened hσ).symm))

private lemma mem_minSet_rminPartition_iff {n : ℕ} {σ : Perm (Fin (n + 1))}
    (hσ : IsFlattened σ) (m : Fin n) :
    m ∈ minSet (rminPartition σ) ↔ σ.symm m.succ ∈ σ.rminSet := by
  rw [mem_minSet_iff]
  constructor
  · intro hm
    set r := nextRmin σ (σ.symm m.succ)
    have hr_rmin : r ∈ σ.rminSet := nextRmin_mem_rminSet σ _
    have hr0 : r ≠ 0 := fun hr0 ↦ by
      have hle : σ.symm m.succ ≤ r := le_nextRmin σ _
      rw [hr0] at hle
      have heq0 := congrArg σ (Fin.le_zero_iff.mp hle)
      rw [σ.apply_symm_apply, apply_zero_of_isFlattened hσ] at heq0
      exact Fin.succ_ne_zero m heq0
    have hσr0 : σ r ≠ 0 :=
      fun h0 ↦ hr0 (σ.injective (h0.trans (apply_zero_of_isFlattened hσ).symm))
    rcases Fin.exists_succ_eq_of_ne_zero hσr0 with ⟨m', hm'⟩
    have hm'_mem : m' ∈ (rminPartition σ).part m := by
      rw [rminPartition, Finpartition.mem_part_ofSetoid_iff_rel]
      change nextRmin σ (σ.symm m.succ) = nextRmin σ (σ.symm m'.succ)
      rw [hm', σ.symm_apply_apply]
      exact ((nextRmin_eq_iff σ r r).mpr ⟨hr_rmin, le_rfl, fun _ _ h ↦ h⟩).symm
    have hle1 : m ≤ m' := hm m' hm'_mem
    have hle2 : m' ≤ m := by
      have hle := apply_nextRmin_le σ (σ.symm m.succ)
      change σ r ≤ σ (σ.symm m.succ) at hle
      rwa [← hm', σ.apply_symm_apply, Fin.succ_le_succ_iff] at hle
    have hsymm : σ.symm m.succ = r := by rw [le_antisymm hle1 hle2, hm', σ.symm_apply_apply]
    exact hsymm ▸ hr_rmin
  · intro hm_rmin y hy
    rw [rminPartition, Finpartition.mem_part_ofSetoid_iff_rel] at hy
    change nextRmin σ (σ.symm m.succ) = nextRmin σ (σ.symm y.succ) at hy
    have hnext_m : nextRmin σ (σ.symm m.succ) = σ.symm m.succ :=
      (nextRmin_eq_iff σ _ _).mpr ⟨hm_rmin, le_rfl, fun _ _ h ↦ h⟩
    have hle := apply_nextRmin_le σ (σ.symm y.succ)
    rwa [← hy, hnext_m, σ.apply_symm_apply, σ.apply_symm_apply, Fin.succ_le_succ_iff] at hle

private def prevRmin {n : ℕ} (σ : Perm (Fin (n + 1))) (h0 : 0 ∈ σ.rminSet)
    (r : Fin (n + 1)) (hr : r ≠ 0) : Fin (n + 1) :=
  (σ.rminSet.filter (· < r)).max' ⟨0, Finset.mem_filter.mpr ⟨h0, Fin.pos_iff_ne_zero.mpr hr⟩⟩

private lemma prevRmin_mem {n : ℕ} (σ : Perm (Fin (n + 1))) (h0 : 0 ∈ σ.rminSet)
    (r : Fin (n + 1)) (hr : r ≠ 0) : prevRmin σ h0 r hr ∈ σ.rminSet :=
  (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

private lemma prevRmin_lt {n : ℕ} (σ : Perm (Fin (n + 1))) (h0 : 0 ∈ σ.rminSet)
    (r : Fin (n + 1)) (hr : r ≠ 0) : prevRmin σ h0 r hr < r := by
  have h := Finset.mem_filter.mp (Finset.max'_mem (σ.rminSet.filter (· < r))
    ⟨0, Finset.mem_filter.mpr ⟨h0, Fin.pos_iff_ne_zero.mpr hr⟩⟩)
  exact h.2

private lemma nextRmin_eq_iff_interval {n : ℕ} (σ : Perm (Fin (n + 1))) (h0 : 0 ∈ σ.rminSet)
    {r : Fin (n + 1)} (hr_mem : r ∈ σ.rminSet) (hr0 : r ≠ 0) (j : Fin (n + 1)) :
    nextRmin σ j = r ↔ prevRmin σ h0 r hr0 < j ∧ j ≤ r := by
  rw [nextRmin_eq_iff]
  refine ⟨fun ⟨_, hjr, hmin⟩ ↦ ⟨by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (hmin _ (prevRmin_mem σ h0 r hr0) hle) (prevRmin_lt σ h0 r hr0), hjr⟩,
    fun ⟨hprev, hjr⟩ ↦ ⟨hr_mem, hjr, fun m hm hjm ↦ by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (hjm.trans (Finset.le_max' (σ.rminSet.filter (· < r)) m
        (Finset.mem_filter.mpr ⟨hm, hlt⟩))) hprev⟩⟩

private lemma map_sort_rminSet_eq {n : ℕ} {σ : Perm (Fin (n + 1))} (hσ : IsFlattened σ) :
    ((σ.rminSet.erase 0).sort).map σ = ((minSet (rminPartition σ)).sort).map Fin.succ := by
  refine eq_of_pairwise_lt_of_mem_iff ?_ ?_ fun y ↦ ?_
  · refine pairwise_map_of_mem (Finset.sortedLT_sort _).pairwise fun r₁ hr₁ r₂ _ hlt ↦ ?_
    exact (Equiv.Perm.mem_rminSet_iff σ r₁).mp
      (Finset.mem_of_mem_erase ((Finset.mem_sort (· ≤ ·)).mp hr₁)) r₂ hlt
  · exact pairwise_map_of_mem (Finset.sortedLT_sort _).pairwise
      fun _ _ _ _ hlt ↦ Fin.succ_lt_succ_iff.mpr hlt
  · simp only [List.mem_map, Finset.mem_sort, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨r, ⟨hr0, hr_mem⟩, rfl⟩
      have hσr0 : σ r ≠ 0 :=
        fun h0 ↦ hr0 (σ.injective (h0.trans (apply_zero_of_isFlattened hσ).symm))
      rcases Fin.exists_succ_eq_of_ne_zero hσr0 with ⟨m, hm⟩
      refine ⟨m, (mem_minSet_rminPartition_iff hσ m).mpr ?_, hm⟩
      have hsymm : σ.symm m.succ = r := by rw [hm, σ.symm_apply_apply]
      exact hsymm ▸ hr_mem
    · rintro ⟨m, hm_min, rfl⟩
      refine ⟨σ.symm m.succ, ⟨fun h0 ↦ ?_, (mem_minSet_rminPartition_iff hσ m).mp hm_min⟩,
        σ.apply_symm_apply m.succ⟩
      have h0' := congrArg σ h0
      rw [σ.apply_symm_apply, apply_zero_of_isFlattened hσ] at h0'
      exact Fin.succ_ne_zero m h0'

private lemma map_sort_interval_eq_blockWord {n : ℕ} {σ : Perm (Fin (n + 1))}
    (hσ : IsFlattened σ) {r : Fin (n + 1)} (hr0 : r ≠ 0) (hr_mem : r ∈ σ.rminSet)
    {m : Fin n} (hm : σ r = m.succ) :
    ((Finset.univ.filter fun j : Fin (n + 1) ↦
        prevRmin σ (zero_mem_rminSet_of_isFlattened hσ) r hr0 < j ∧ j ≤ r).sort).map σ =
      (blockWord (rminPartition σ) m).map Fin.succ := by
  have h0 := zero_mem_rminSet_of_isFlattened hσ
  have hm_min : m ∈ minSet (rminPartition σ) := by
    rw [mem_minSet_rminPartition_iff hσ]
    have hsymm : σ.symm m.succ = r := by rw [← hm, σ.symm_apply_apply]
    exact hsymm ▸ hr_mem
  set Iopen : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun j : Fin (n + 1) ↦ prevRmin σ h0 r hr0 < j ∧ j < r
  set Iclosed : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun j : Fin (n + 1) ↦ prevRmin σ h0 r hr0 < j ∧ j ≤ r
  have hIclosed_sort : Iclosed.sort = Iopen.sort ++ [r] := by
    refine eq_of_pairwise_lt_of_mem_iff (Finset.sortedLT_sort _).pairwise ?_ fun x ↦ ?_
    · rw [List.pairwise_append]
      refine ⟨(Finset.sortedLT_sort _).pairwise, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
      rw [Finset.mem_sort] at ha; rw [List.mem_singleton] at hb; subst hb
      exact (Finset.mem_filter.mp ha).2.2
    · simp only [Finset.mem_sort, List.mem_append, List.mem_singleton, Iclosed, Iopen,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_eq_of_le h2).elim (fun h ↦ Or.inl ⟨h1, h⟩) Or.inr,
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩) (fun h ↦ by
          rw [h]; exact ⟨prevRmin_lt σ h0 r hr0, le_rfl⟩)⟩
  have hopen_map : Iopen.sort.map σ = ((rminPartition σ).part m).sort.tail.map Fin.succ := by
    refine eq_of_pairwise_lt_of_mem_iff ?_ ?_ fun y ↦ ?_
    · refine pairwise_map_of_mem (Finset.sortedLT_sort _).pairwise fun a ha b hb hab ↦ ?_
      rw [Finset.mem_sort] at ha hb
      refine apply_lt_of_forall_not_isRunStartAt σ hab fun i hai hib hrun ↦ ?_
      have hi_r : i < r := hib.trans_lt (Finset.mem_filter.mp hb).2.2
      have hnext_i : nextRmin σ i = r :=
        (nextRmin_eq_iff_interval σ h0 hr_mem hr0 i).mpr
          ⟨(Finset.mem_filter.mp ha).2.1.trans hai, hi_r.le⟩
      have hri_lt : σ r < σ i :=
        lt_of_le_of_ne (hnext_i ▸ apply_nextRmin_le σ i) fun heq ↦ hi_r.ne' (σ.injective heq)
      exact lt_asymm hi_r (lt_of_isRunStartAt_of_apply_lt hσ hrun hri_lt)
    · exact pairwise_map_of_mem (tail_pairwise_lt hm_min).1
        fun _ _ _ _ h ↦ Fin.succ_lt_succ_iff.mpr h
    · simp only [List.mem_map, Finset.mem_sort, Iopen, Finset.mem_filter, Finset.mem_univ,
        true_and]
      have hnext_r : nextRmin σ r = r :=
        (nextRmin_eq_iff σ r r).mpr ⟨hr_mem, le_rfl, fun _ _ h ↦ h⟩
      have hsm : σ.symm m.succ = r := by rw [← hm, σ.symm_apply_apply]
      constructor
      · rintro ⟨j, ⟨hj_prev, hj_lt⟩, rfl⟩
        have hj0 : j ≠ 0 := (Fin.zero_le (prevRmin σ h0 r hr0) |>.trans_lt hj_prev).ne'
        have hσj0 : σ j ≠ 0 :=
          fun h ↦ hj0 (σ.injective (h.trans (apply_zero_of_isFlattened hσ).symm))
        rcases Fin.exists_succ_eq_of_ne_zero hσj0 with ⟨x, hx⟩
        refine ⟨x, ?_, hx⟩
        have hnext_j : nextRmin σ j = r :=
          (nextRmin_eq_iff_interval σ h0 hr_mem hr0 j).mpr ⟨hj_prev, hj_lt.le⟩
        have hx_part : x ∈ (rminPartition σ).part m := by
          rw [rminPartition, Finpartition.mem_part_ofSetoid_iff_rel]
          change nextRmin σ (σ.symm m.succ) = nextRmin σ (σ.symm x.succ)
          have hsx : σ.symm x.succ = j := by rw [hx, σ.symm_apply_apply]
          rw [hsm, hsx, hnext_r, hnext_j]
        have hx_ne : x ≠ m := fun heq ↦ hj_lt.ne <| σ.injective (by rw [← hx, heq, ← hm])
        have hx_sort := (Finset.mem_sort (· ≤ ·)).mpr hx_part
        rw [sort_part_eq_cons hm_min, List.mem_cons] at hx_sort
        exact hx_sort.resolve_left hx_ne
      · rintro ⟨x, hx_tail, rfl⟩
        have hx_part : x ∈ (rminPartition σ).part m := by
          rw [← Finset.mem_sort (· ≤ ·), sort_part_eq_cons hm_min]
          exact List.mem_cons_of_mem _ hx_tail
        have hnd := Finset.sort_nodup ((rminPartition σ).part m) (· ≤ ·)
        rw [sort_part_eq_cons hm_min, List.nodup_cons] at hnd
        have hx_ne : x ≠ m := fun heq ↦ hnd.1 (heq ▸ hx_tail)
        rw [rminPartition, Finpartition.mem_part_ofSetoid_iff_rel] at hx_part
        change nextRmin σ (σ.symm m.succ) = nextRmin σ (σ.symm x.succ) at hx_part
        rw [hsm, hnext_r] at hx_part
        have hbounds :=
          (nextRmin_eq_iff_interval σ h0 hr_mem hr0 (σ.symm x.succ)).mp hx_part.symm
        refine ⟨σ.symm x.succ, ⟨hbounds.1, lt_of_le_of_ne hbounds.2 fun heq ↦ hx_ne ?_⟩,
          σ.apply_symm_apply x.succ⟩
        have hσ_eq := congrArg σ heq
        rw [σ.apply_symm_apply, hm] at hσ_eq; exact Fin.succ_inj.mp hσ_eq
  rw [hIclosed_sort, List.map_append, hopen_map, blockWord, List.map_append, List.map_singleton,
    List.map_singleton, hm]

@[simp]
theorem partitionToFlattened_flattenedToPartition (n : ℕ)
    (σ : {σ : Perm (Fin (n + 1)) // σ ∈ flattenedPerms (n + 1)}) :
    partitionToFlattened n (flattenedToPartition n σ) = σ := by
  obtain ⟨σ, hσ_mem⟩ := σ
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  have hσ : IsFlattened σ := (mem_flattenedPerms_iff σ).mp hσ_mem
  have h0 : 0 ∈ σ.rminSet := zero_mem_rminSet_of_isFlattened hσ
  change partitionToPerm (rminPartition σ) i = σ i
  set P := rminPartition σ
  let f : Fin (n + 1) → List (Fin (n + 1)) := fun r ↦
    if hr : r = 0 then [] else
      (Finset.univ.filter fun j : Fin (n + 1) ↦ prevRmin σ h0 r hr < j ∧ j ≤ r).sort
  have hf_neg : ∀ (r : Fin (n + 1)) (hr0 : r ≠ 0),
      f r = (Finset.univ.filter fun j : Fin (n + 1) ↦ prevRmin σ h0 r hr0 < j ∧ j ≤ r).sort := by
    intro r hr0; dsimp only [f]; split_ifs with h
    · exact absurd h hr0
    · rfl
  have hfin : List.finRange (n + 1) = 0 :: (σ.rminSet.erase 0).sort.flatMap f := by
    refine eq_of_pairwise_lt_of_mem_iff (List.pairwise_lt_finRange (n + 1)) ?_ fun x ↦ ?_
    · rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, List.pairwise_flatMap.mpr ⟨fun r _ ↦ ?_, ?_⟩⟩
      · obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.mp hx
        have hr0 : r ≠ 0 := (Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp hr)).1
        rw [hf_neg r hr0, Finset.mem_sort, Finset.mem_filter] at hxr
        exact (Fin.zero_le (prevRmin σ h0 r hr0)).trans_lt hxr.2.1
      · by_cases hr0 : r = 0
        · simp [f, hr0]
        · rw [hf_neg r hr0]; exact (Finset.sortedLT_sort _).pairwise
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab x hx y hy
        let r₁ := ((σ.rminSet.erase 0).sort)[a]
        let r₂ := ((σ.rminSet.erase 0).sort)[b]
        have hlt : r₁ < r₂ :=
          (List.pairwise_iff_getElem.mp (Finset.sortedLT_sort _).pairwise) a b ha hb hab
        have hr₁_mem := Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem ha))
        have hr₂_mem := Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hb))
        change x ∈ f r₁ at hx; change y ∈ f r₂ at hy
        rw [hf_neg r₁ hr₁_mem.1, Finset.mem_sort, Finset.mem_filter] at hx
        rw [hf_neg r₂ hr₂_mem.1, Finset.mem_sort, Finset.mem_filter] at hy
        have hr₁_le := Finset.le_max' (σ.rminSet.filter (· < r₂)) r₁
          (Finset.mem_filter.mpr ⟨hr₁_mem.2, hlt⟩)
        exact (hx.2.2.trans hr₁_le).trans_lt hy.2.1
    · simp only [List.mem_finRange, List.mem_cons, List.mem_flatMap, Finset.mem_sort,
        Finset.mem_erase, ne_eq, true_iff]
      rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩
      · exact Or.inl rfl
      · right; set r := nextRmin σ j.succ
        have hr0 : r ≠ 0 := fun hr0 ↦
          Fin.succ_ne_zero j (Fin.le_zero_iff.mp (hr0 ▸ le_nextRmin σ j.succ))
        refine ⟨r, ⟨hr0, nextRmin_mem_rminSet σ j.succ⟩, ?_⟩
        rw [hf_neg r hr0, Finset.mem_sort, Finset.mem_filter]
        exact ⟨Finset.mem_univ _,
          (nextRmin_eq_iff_interval σ h0 (nextRmin_mem_rminSet σ j.succ) hr0 j.succ).mp rfl⟩
  have hofFn : List.ofFn σ = partitionWord P := by
    rw [List.ofFn_eq_map, hfin, List.map_cons, apply_zero_of_isFlattened hσ,
      List.map_flatMap, partitionWord, partitionTailList, List.map_flatMap]
    congr 1
    have hmap_r : ((σ.rminSet.erase 0).sort).flatMap (fun r ↦ (f r).map σ) =
        ((σ.rminSet.erase 0).sort).flatMap (fun r ↦ if hr0 : r = 0 then [] else
          (blockWord P (Fin.pred (σ r) fun h ↦
            hr0 (σ.injective (h.trans (apply_zero_of_isFlattened hσ).symm)))).map Fin.succ) := by
      refine List.flatMap_congr fun r hr ↦ ?_
      obtain ⟨hr0, hr_mem⟩ := Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp hr)
      rw [hf_neg r hr0]
      split_ifs with h
      · exact absurd h hr0
      · have hσr0 : σ r ≠ 0 :=
          fun h0 ↦ hr0 (σ.injective (h0.trans (apply_zero_of_isFlattened hσ).symm))
        exact map_sort_interval_eq_blockWord hσ hr0 hr_mem (Fin.succ_pred (σ r) hσr0).symm
    rw [hmap_r]
    have hmap_m : ((minSet P).sort).flatMap (fun m ↦ (blockWord P m).map Fin.succ) =
        ((minSet P).sort.map Fin.succ).flatMap
          (fun y ↦ if hy0 : y = 0 then [] else (blockWord P (Fin.pred y hy0)).map Fin.succ) := by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun m _ ↦ by simp [Fin.succ_ne_zero]
    rw [hmap_m, ← map_sort_rminSet_eq hσ, List.flatMap_map]
    refine List.flatMap_congr fun r hr ↦ ?_
    obtain ⟨hr0, _⟩ := Finset.mem_erase.mp ((Finset.mem_sort (· ≤ ·)).mp hr)
    have hσr0 : σ r ≠ 0 :=
      fun h ↦ hr0 (σ.injective (h.trans (apply_zero_of_isFlattened hσ).symm))
    simp [hr0, hσr0]
  have hget : (partitionWord P)[i.val]'(by rw [length_partitionWord]; exact i.isLt) =
      (List.ofFn σ)[i.val]'(by rw [List.length_ofFn]; exact i.isLt) := by simp only [hofFn]
  rw [partitionToPerm, permOfList_apply, hget, List.getElem_ofFn]

/-- **Section 4 Proposition** (`main.tex` lines 400–405): canonical bijection between set
partitions of `Fin n` and flattened permutations of `Fin (n + 1)`. -/
def partitionEquivFlattened (n : ℕ) :
    Finpartition (Finset.univ : Finset (Fin n)) ≃
      {σ : Perm (Fin (n + 1)) // σ ∈ flattenedPerms (n + 1)} where
  toFun := partitionToFlattened n
  invFun := flattenedToPartition n
  left_inv := flattenedToPartition_partitionToFlattened n
  right_inv := partitionToFlattened_flattenedToPartition n

theorem partitionEquivFlattened_def (n : ℕ) :
    (partitionEquivFlattened n :
        Finpartition (Finset.univ : Finset (Fin n)) →
          {σ : Perm (Fin (n + 1)) // σ ∈ flattenedPerms (n + 1)}) =
      partitionToFlattened n := by rfl

theorem partitionEquivFlattened_symm_def (n : ℕ) :
    ((partitionEquivFlattened n).symm :
        {σ : Perm (Fin (n + 1)) // σ ∈ flattenedPerms (n + 1)} →
          Finpartition (Finset.univ : Finset (Fin n))) =
      flattenedToPartition n := by rfl

@[simp]
theorem partitionEquivFlattened_apply (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    partitionEquivFlattened n P = partitionToFlattened n P := by rfl

@[simp]
theorem partitionEquivFlattened_symm_apply (n : ℕ)
    (σ : {σ : Perm (Fin (n + 1)) // σ ∈ flattenedPerms (n + 1)}) :
    (partitionEquivFlattened n).symm σ = flattenedToPartition n σ := by rfl

theorem partitionToFlattened_injective (n : ℕ) : Function.Injective (partitionToFlattened n) :=
  (partitionEquivFlattened n).injective

theorem partitionToFlattened_surjective (n : ℕ) : Function.Surjective (partitionToFlattened n) :=
  (partitionEquivFlattened n).surjective

theorem flattenedToPartition_injective (n : ℕ) : Function.Injective (flattenedToPartition n) :=
  (partitionEquivFlattened n).symm.injective

theorem flattenedToPartition_surjective (n : ℕ) : Function.Surjective (flattenedToPartition n) :=
  (partitionEquivFlattened n).symm.surjective

end Inverse

/-! ### 4. Bell numbers, run-block theorem, OEIS A124324, and benchmark examples -/

section MainResults

/-- **Bell number corollary** (`main.tex` lines 190, 404): the number of flattened permutations
over `Fin (n + 1)` equals the `n`-th Bell number `Nat.bell n`. -/
theorem card_flattenedPerms_succ (n : ℕ) : (flattenedPerms (n + 1)).card = Nat.bell n := by
  rw [← Fintype.card_coe (flattenedPerms (n + 1)),
    ← Fintype.card_congr (partitionEquivFlattened n),
    Finpartition.card_finpartition, Finset.card_univ, Fintype.card_fin]

/-- Sum of `f_{n+1, k}` over `0 ≤ k ≤ n + 1` equals `Nat.bell n` (`main.tex` line 190). -/
theorem sum_flattenedCount_succ_eq_bell (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), flattenedCount (n + 1) k = Nat.bell n :=
  (card_flattenedPerms_eq_sum (n + 1)).symm.trans (card_flattenedPerms_succ n)

/-- Clean run-count identity for `partitionEquivFlattened`:
`runCount (partitionEquivFlattened n P).1 = #{B ∈ P.parts | 1 < B.card} + 1`. -/
theorem runCount_partitionEquivFlattened (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    runCount (partitionEquivFlattened n P).1 = #{B ∈ P.parts | 1 < B.card} + 1 :=
  runCount_partitionToFlattened n P

/-- **Section 4 Theorem** (`main.tex` lines 413–419): for `1 ≤ k`, `P` has `k - 1` blocks of
size strictly greater than `1` if and only if `(partitionEquivFlattened n P).1` has `k` runs. -/
theorem card_parts_gt_one_iff_runCount (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) {k : ℕ} (hk : 1 ≤ k) :
    #{B ∈ P.parts | 1 < B.card} = k - 1 ↔ runCount (partitionEquivFlattened n P).1 = k := by
  rw [runCount_partitionEquivFlattened]; omega

/-- Inverse version of Section 4 Theorem for `flattenedToPartition`. -/
theorem card_parts_gt_one_flattenedToPartition (n : ℕ)
    (σ : {σ : Perm (Fin (n + 1)) // σ ∈ flattenedPerms (n + 1)}) :
    #{B ∈ (flattenedToPartition n σ).parts | 1 < B.card} + 1 = runCount σ.1 := by
  have h := runCount_partitionEquivFlattened n (flattenedToPartition n σ)
  simp only [partitionEquivFlattened_apply, partitionToFlattened_flattenedToPartition] at h
  exact h.symm

/-- **OEIS A124324 combinatorial interpretation** (`main.tex` lines 191–193, 412): the number of
set partitions of `Fin n` having `k` blocks of size strictly greater than `1` equals
`f_{n + 1, k + 1}`. -/
theorem card_finpartition_filter_nonsingleton_eq (n k : ℕ) :
    #{P : Finpartition (Finset.univ : Finset (Fin n)) | #{B ∈ P.parts | 1 < B.card} = k} =
      flattenedCount (n + 1) (k + 1) := by
  rw [flattenedCount_def, flattenedPermsRuns_def]
  refine Finset.card_bij (fun P _ ↦ (partitionEquivFlattened n P).1)
    (fun P hP ↦ ?_) (fun P₁ _ P₂ _ heq ↦ ?_) (fun σ hσ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    exact ⟨(partitionEquivFlattened n P).2, by rw [runCount_partitionEquivFlattened, hP]⟩
  · exact (partitionEquivFlattened n).injective (Subtype.ext heq)
  · simp only [Finset.mem_filter] at hσ
    refine ⟨(partitionEquivFlattened n).symm ⟨σ, hσ.1⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, partitionEquivFlattened_symm_apply]
    have hr := card_parts_gt_one_flattenedToPartition n ⟨σ, hσ.1⟩
    dsimp only at hr; omega

/-- Benchmark set partition `P = 12|3|45` on `[5]` (`01|2|34` on `Fin 5`, `main.tex` line 407). -/
def exampleP5 : Finpartition (Finset.univ : Finset (Fin 5)) where
  parts := {{0, 1}, {2}, {3, 4}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Benchmark flattened permutation `σ = 132465` on `[6]` (`021354` on `Fin 6`, `main.tex`
lines 407–410). -/
def exampleSigma6 : Perm (Fin 6) where
  toFun := ![0, 2, 1, 3, 5, 4]
  invFun := ![0, 2, 1, 3, 5, 4]
  left_inv := by decide
  right_inv := by decide

theorem exampleSigma6_mem_flattenedPerms : exampleSigma6 ∈ flattenedPerms 6 := by
  rw [mem_flattenedPerms_iff, isFlattened_iff]
  intro i j hij hi hj
  rw [isRunStartAt_iff] at hi hj
  fin_cases i <;> fin_cases j <;> simp_all [exampleSigma6]

/-- Example  (`main.tex` lines 409–411): `(partitionEquivFlattened 5).symm` maps
`exampleSigma6` back to `exampleP5`. -/
theorem partitionEquivFlattened_symm_exampleSigma6 :
    (partitionEquivFlattened 5).symm ⟨exampleSigma6, exampleSigma6_mem_flattenedPerms⟩ =
      exampleP5 := by
  refine eq_of_part_eq fun x _ ↦ Finset.ext fun y ↦ ?_
  rw [partitionEquivFlattened_symm_apply, mem_part_flattenedToPartition_iff,
    Finpartition.mem_part_iff_exists]
  fin_cases x <;> fin_cases y <;>
    · simp only [exampleP5, Finset.mem_insert, Finset.mem_singleton]; decide

/-- Example  (`main.tex` lines 406–408): `partitionEquivFlattened 5 exampleP5` yields
`exampleSigma6`. -/
theorem partitionEquivFlattened_exampleP5 :
    (partitionEquivFlattened 5 exampleP5).1 = exampleSigma6 := by
  have h := congrArg (fun P ↦ (partitionEquivFlattened 5 P).1)
    partitionEquivFlattened_symm_exampleSigma6
  simpa using h.symm

theorem card_parts_gt_one_exampleP5 : #{B ∈ exampleP5.parts | 1 < B.card} = 2 := by decide

theorem runCount_exampleSigma6 : runCount exampleSigma6 = 3 := by
  rw [runCount_succ_eq_descentCount_add_one, Equiv.Perm.descentCount_succ_eq_card_filter]; decide

end MainResults

end Papers.arxiv_2007_03821
