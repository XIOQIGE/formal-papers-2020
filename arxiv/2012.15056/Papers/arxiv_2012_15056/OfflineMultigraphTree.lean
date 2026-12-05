module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarsho Sannyasi, "Improved Approximation
   Algorithms for Weighted Edge Coloring of Graphs", arXiv:2012.15056,
   https://arxiv.org/abs/2012.15056. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15056.OfflineMultigraphTreeCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Offline Weighted Edge Coloring of Multi-Graph Trees (Section 4.2, Theorem 3)

This module proves the full Section 4.2 bounds of Debarsho Sannyasi, *"Improved Approximation
Algorithms for Weighted Edge Coloring of Graphs"* (`arXiv:2012.15056`, `main.tex:335-386`):

- **Algorithm 3 (NEXT-FIT)** (`theorem_treeBFS_nextFit`, `theorem_offline_multigraphTree_nextFit`):
  FIFO BFS with NEXT-FIT properly colors any finite loopless multi-graph tree (and, componentwise,
  any multi-graph forest) using at most `2 * m` colors.
- **Algorithm 4 (HARMONIC₁₂ — sharp `+ 23` repair)** (`theorem_treeBFS_harmonic12_repaired`,
  `theorem_offline_multigraphTree_harmonic12_repaired`,
  `theorem_offline_multigraphTree_harmonic12_decimal`,
  `theorem_offline_multigraphTree_harmonic12_large_m`): FIFO BFS with HARMONIC₁₂ properly colors
  any finite loopless multi-graph tree (or forest) using at most `⌊(391 / 231) * m⌋ + 23` colors
  (hence at most `1.693 * m + 23` colors for all `m`, and at most `1.693 * m + 12` colors for all
  `m ≥ 30615`). See `OfflineMultigraphTreeCounterexample.lean` for the concrete `m = 12`
  counterexample where Algorithm 4 uses `34 > 1.693 * 12 + 12` colors.
-/

public section

namespace Papers.arxiv_2012_15056

open scoped BigOperators

universe u v

/-! ### Per-vertex color count bounds for Algorithm 3 (`M = 1`) and Algorithm 4 (`M = 12`) -/

private theorem nextFit_length_le_two_mul_sub_one {l : List ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hnn : ∀ x ∈ l, 0 ≤ x) (hsum : l.sum ≤ (m : ℝ)) :
    (nextFit l).length ≤ 2 * m - 1 := by
  by_cases hlen : (nextFit l).length < 2
  · omega
  · push Not at hlen
    have hnn_bins : ∀ b ∈ nextFit l, 0 ≤ b.sum := fun b hb ↦
      List.sum_nonneg fun x hx ↦ hnn x (by
        rw [← flatten_nextFit l]
        exact List.mem_flatten.2 ⟨b, hb, hx⟩)
    have hlt := div_two_lt_sum_of_isChain (isChain_nextFit hnn) hnn_bins hlen
    have hflat_sum : ((nextFit l).map List.sum).sum = l.sum := by
      rw [← List.sum_flatten, flatten_nextFit]
    rw [hflat_sum] at hlt
    have hdivlt : ((nextFit l).length / 2 : ℕ) < m := by
      exact_mod_cast (lt_of_lt_of_le hlt hsum)
    omega

private theorem class_colors_card_bound {V : Type u} {E : Type v} {M : ℕ} [DecidableEq E]
    (w : E → ℝ) (cls : E → Fin M) (col : E → ℕ) (item : BFSItem V E M)
    (childEdges : List E) (t : Fin M)
    (hsplit : ParentSplit w cls col item.parentEdges item.initOpen)
    (hparent_prop : ∀ c : ℕ,
      ∑ e ∈ item.parentEdges.toFinset.filter (fun e ↦ col e = c), w e ≤ 1)
    (hw_parent : ∀ e ∈ item.parentEdges, IsUnitWeight (w e))
    (hw_child : ∀ e ∈ childEdges, IsUnitWeight (w e)) :
    let st0 := initVertexPackState w col item
    let parent_t := item.parentEdges.filter (fun e ↦ cls e = t)
    let child_t := childEdges.filter (fun e ↦ cls e = t)
    let C_t := parent_t.toFinset.image col ∪ {item.initOpen t} ∪
      freshColorsFor w cls t st0 childEdges
    ∃ (P Q : List E), parent_t = P ++ Q ∧
      ((Q = [] ∧ C_t.card ≤ nextFitClosedCount ((P ++ child_t).map w) + 1 ∧
          (P ++ child_t ≠ [] → C_t.card ≤ (nextFit ((P ++ child_t).map w)).length)) ∨
       (Q ≠ [] ∧
          C_t.card ≤ (if P = [] then 0 else 1) + (nextFit ((Q ++ child_t).map w)).length)) := by
  classical
  dsimp only
  let st0 := initVertexPackState w col item
  let parent_t := item.parentEdges.filter (fun e ↦ cls e = t)
  let child_t := childEdges.filter (fun e ↦ cls e = t)
  let C_t := parent_t.toFinset.image col ∪ {item.initOpen t} ∪
    freshColorsFor w cls t st0 childEdges
  rcases (parentSplit_iff.1 hsplit) t with ⟨P, Q, cPre, hfilt, hP, hcases⟩
  have hP_sub : ∀ x ∈ P, x ∈ item.parentEdges := fun x hx ↦
    (List.mem_filter.1 (by rw [hfilt]; exact List.mem_append_left _ hx)).1
  refine ⟨P, Q, hfilt, ?_⟩
  rcases hcases with ⟨rfl, hinit_eq, hsum_eq⟩ | ⟨hQne, s, hhead, hsum_eq, hcard_le⟩
  · left
    have hload0 : st0.openLoad t = (P.map w).sum :=
      (initVertexPackState_openLoad w col item t).trans hsum_eq
    have hparent_sub : parent_t.toFinset.image col ∪ {item.initOpen t} = {item.initOpen t} := by
      ext c
      simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro (⟨x, hx, rfl⟩ | rfl)
        · dsimp only [parent_t] at hx
          rw [hfilt, List.append_nil] at hx
          rw [hP x hx, hinit_eq]
        · rfl
      · rintro rfl; exact Or.inr rfl
    have hC_card : C_t.card ≤ 1 + (freshColorsFor w cls t st0 childEdges).card := by
      have : C_t = insert (item.initOpen t) (freshColorsFor w cls t st0 childEdges) := by
        simp [C_t, hparent_sub, Finset.union_comm]
      rw [this]
      exact (Finset.card_insert_le _ _).trans (by omega)
    by_cases hP_nil : P = []
    · subst hP_nil
      simp only [List.map_nil, List.sum_nil] at hload0
      have hfresh := freshColorsFor_card_le_of_zero_load w cls t childEdges st0 hload0 hw_child
      refine ⟨rfl, ?_, fun hne ↦ ?_⟩
      · rw [List.nil_append]
        exact hC_card.trans (by omega)
      · rw [List.nil_append] at hne ⊢
        have hlen_eq := nextFit_length_eq_closed_add_open (child_t.map w)
        have hopen_eq : nextFitOpenCount (child_t.map w) = 1 :=
          nextFitOpenCount_of_ne_nil (fun h ↦ hne (List.map_eq_nil_iff.1 h))
        dsimp only [C_t, parent_t, child_t, st0] at hC_card hfresh hlen_eq hopen_eq ⊢
        omega
    · have hP_sum_le : (P.map w).sum ≤ 1 := by
        rw [← hsum_eq]
        exact hparent_prop (item.initOpen t)
      have hP_nf := nextFit_of_sum_le_one (by simpa using hP_nil) hP_sum_le
        (fun y hy ↦ by
          rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
          exact (hw_parent x (hP_sub x hx)).nonneg)
      have hsim := freshColorsFor_card_le_nextFit w cls t childEdges st0 (P.map w)
        (P.map w).sum hP_nf.1 hload0
      rw [hP_nf.2, add_zero, ← List.map_append] at hsim
      have hlen_eq := nextFit_length_eq_closed_add_open ((P ++ child_t).map w)
      have hopen_eq : nextFitOpenCount ((P ++ child_t).map w) = 1 :=
        nextFitOpenCount_of_ne_nil (by simp [hP_nil])
      dsimp only [C_t, parent_t, child_t, st0] at hC_card hsim hlen_eq hopen_eq ⊢
      refine ⟨rfl, by omega, fun _ ↦ by omega⟩
  · right
    have hload0 : st0.openLoad t = s :=
      (initVertexPackState_openLoad w col item t).trans hsum_eq
    have hsim := freshColorsFor_card_le_nextFit w cls t childEdges st0 (Q.map w) s hhead hload0
    rw [← List.map_append] at hsim
    have hlen_eq := nextFit_length_eq_closed_add_open ((Q ++ child_t).map w)
    have hopen_eq : nextFitOpenCount ((Q ++ child_t).map w) = 1 :=
      nextFitOpenCount_of_ne_nil (by simp [hQne])
    have hC_sub : C_t ⊆ P.toFinset.image col ∪
        (insert (item.initOpen t) (Q.toFinset.image col) ∪
          freshColorsFor w cls t st0 childEdges) := by
      intro c hc
      simp only [C_t, Finset.mem_union, Finset.mem_image, List.mem_toFinset, Finset.mem_singleton,
        Finset.mem_insert] at hc ⊢
      rcases hc with (⟨x, hx, rfl⟩ | rfl) | hfr
      · dsimp only [parent_t] at hx
        rw [hfilt] at hx
        rcases List.mem_append.1 hx with hxP | hxQ
        · exact Or.inl ⟨x, hxP, rfl⟩
        · exact Or.inr (Or.inl (Or.inr ⟨x, hxQ, rfl⟩))
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr hfr)
    have hP_card : (P.toFinset.image col).card ≤ if P = [] then 0 else 1 := by
      split_ifs with hPnil
      · subst hPnil; simp
      · have hsub : P.toFinset.image col ⊆ {cPre} := by
          intro c hc
          rcases Finset.mem_image.1 hc with ⟨x, hx, rfl⟩
          exact Finset.mem_singleton.2 (hP x (List.mem_toFinset.1 hx))
        exact (Finset.card_le_card hsub).trans (by simp)
    have h1 := Finset.card_le_card hC_sub
    have h2 := Finset.card_union_le (P.toFinset.image col)
      (insert (item.initOpen t) (Q.toFinset.image col) ∪ freshColorsFor w cls t st0 childEdges)
    have h3 := Finset.card_union_le (insert (item.initOpen t) (Q.toFinset.image col))
      (freshColorsFor w cls t st0 childEdges)
    dsimp only [C_t, parent_t, child_t, st0] at h1 h2 h3 hsim hlen_eq hopen_eq ⊢
    refine ⟨hQne, ?_⟩
    omega

private theorem used_card_le_nextFit {V : Type u} {E : Type v} [DecidableEq E] [Fintype E]
    {G : Combinatorics.Multigraph V E} {w : E → ℝ} {m : ℕ} (hm1 : 1 ≤ m)
    {u : V} (hpack : CanPackInBins (incidentEdges G u) w m)
    (col : E → ℕ) (item : BFSItem V E 1) (childEdges : List E)
    (hsplit : ParentSplit w (fun _ ↦ (0 : Fin 1)) col item.parentEdges item.initOpen)
    (hparent_prop : ∀ c : ℕ,
      ∑ e ∈ item.parentEdges.toFinset.filter (fun e ↦ col e = c), w e ≤ 1)
    (hnodup_all : (item.parentEdges ++ childEdges).Nodup)
    (hsub_inc : ∀ e ∈ item.parentEdges ++ childEdges, e ∈ incidentEdges G u)
    (hw : IsUnitEdgeWeight w) :
    (vertexPackRun w (fun _ ↦ (0 : Fin 1)) (initVertexPackState w col item) childEdges).used.card ≤
      2 * m := by
  classical
  let cls : E → Fin 1 := fun _ ↦ 0
  let st0 := initVertexPackState w col item
  have hopen0 : ∀ t : Fin 1, st0.openCol t ∈ st0.used := fun t ↦ by
    rw [initVertexPackState_used, initVertexPackState_openCol]
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)
  have hused_sub : (vertexPackRun w cls st0 childEdges).used ⊆
      (item.parentEdges.filter fun e ↦ cls e = 0).toFinset.image col ∪ {item.initOpen 0} ∪
        freshColorsFor w cls 0 st0 childEdges := by
    intro c hc
    have hc' := used_subset_initial_union_fresh w cls childEdges st0 hopen0 hc
    rcases Finset.mem_union.1 hc' with hinit | hbi
    · rw [initVertexPackState_used] at hinit
      rcases Finset.mem_union.1 hinit with hp | ho
      · rcases Finset.mem_image.1 hp with ⟨e, he, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨e, by simp [cls, List.mem_toFinset.1 he], rfl⟩))
      · rcases Finset.mem_image.1 ho with ⟨t, _, rfl⟩
        rw [Fin.eq_zero t]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    · rcases Finset.mem_biUnion.1 hbi with ⟨t, _, hct⟩
      rw [Fin.eq_zero t] at hct
      exact Finset.mem_union_right _ hct
  have hbound := class_colors_card_bound w cls col item childEdges 0 hsplit hparent_prop
    (fun e _ ↦ hw.apply e) (fun e _ ↦ hw.apply e)
  rcases hbound with ⟨P, Q, hfilt, hcases⟩
  have hsum_sublist : ∀ (l : List E), l.Nodup → (∀ e ∈ l, e ∈ incidentEdges G u) →
      (l.map w).sum ≤ (m : ℝ) := by
    intro l hl_nd hl_inc
    rw [← List.sum_toFinset _ hl_nd]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ hl_inc e (List.mem_toFinset.1 he))
      (fun e _ _ ↦ (hw.apply e).nonneg)).trans hpack.sum_le
  have hP_filt : item.parentEdges = P ++ Q := by simpa [cls] using hfilt
  have hchild_filt : childEdges.filter (fun e ↦ cls e = 0) = childEdges := by simp [cls]
  rw [hchild_filt] at hcases
  have hp_eq : item.parentEdges.filter (fun e ↦ cls e = 0) = item.parentEdges := by simp [cls]
  have hcard_le := Finset.card_le_card hused_sub
  rw [hp_eq] at hcard_le hcases
  dsimp only [st0, cls] at hcard_le hcases
  rcases hcases with ⟨rfl, hcl, hnf_ne⟩ | ⟨_, hQ_le⟩
  · rw [List.append_nil] at hP_filt
    by_cases hne : P ++ childEdges = []
    · rw [hne] at hcl
      simp only [List.map_nil, nextFitClosedCount_nil, zero_add] at hcl
      omega
    · have hnd : (P ++ childEdges).Nodup := by rwa [← hP_filt]
      have hinc : ∀ e ∈ P ++ childEdges, e ∈ incidentEdges G u := fun e he ↦
        hsub_inc e (by rwa [hP_filt])
      have hlen := nextFit_length_le_two_mul_sub_one hm1
        (fun x hx ↦ by rcases List.mem_map.1 hx with ⟨e, _, rfl⟩; exact (hw.apply e).nonneg)
        (hsum_sublist _ hnd hinc)
      have hle' := hnf_ne hne
      omega
  · have hnd_all : (P ++ (Q ++ childEdges)).Nodup := by
      rwa [← List.append_assoc, ← hP_filt]
    have hnd_Q : (Q ++ childEdges).Nodup := (List.nodup_append.1 hnd_all).2.1
    have hinc_Q : ∀ e ∈ Q ++ childEdges, e ∈ incidentEdges G u := fun e he ↦
      hsub_inc e (by rw [hP_filt, List.append_assoc]; exact List.mem_append_right _ he)
    have hlen := nextFit_length_le_two_mul_sub_one hm1
      (fun x hx ↦ by rcases List.mem_map.1 hx with ⟨e, _, rfl⟩; exact (hw.apply e).nonneg)
      (hsum_sublist _ hnd_Q hinc_Q)
    have hif : (if P = [] then 0 else 1) ≤ 1 := by split_ifs <;> omega
    omega

private theorem used_card_le_harmonic12 {V : Type u} {E : Type v} [DecidableEq E] [Fintype E]
    {G : Combinatorics.Multigraph V E} {w : E → ℝ} {m : ℕ}
    {u : V} (hpack : CanPackInBins (incidentEdges G u) w m)
    (col : E → ℕ) (item : BFSItem V E 12) (childEdges : List E)
    (hsplit : ParentSplit w (fun e ↦ harmonicClass (w e)) col item.parentEdges item.initOpen)
    (hparent_prop : ∀ c : ℕ,
      ∑ e ∈ item.parentEdges.toFinset.filter (fun e ↦ col e = c), w e ≤ 1)
    (hnodup_all : (item.parentEdges ++ childEdges).Nodup)
    (hsub_inc : ∀ e ∈ item.parentEdges ++ childEdges, e ∈ incidentEdges G u)
    (hw : IsUnitEdgeWeight w) :
    (vertexPackRun w (fun e ↦ harmonicClass (w e))
      (initVertexPackState w col item) childEdges).used.card ≤
      Nat.floor ((391 : ℝ) / 231 * (m : ℝ)) + 23 := by
  classical
  set cls : E → Fin 12 := fun e ↦ harmonicClass (w e)
  set st0 := initVertexPackState w col item
  let C : Fin 12 → Finset ℕ := fun t ↦
    (item.parentEdges.filter fun e ↦ cls e = t).toFinset.image col ∪ {item.initOpen t} ∪
      freshColorsFor w cls t st0 childEdges
  have hopen0 : ∀ t : Fin 12, st0.openCol t ∈ st0.used := fun t ↦ by
    rw [initVertexPackState_used, initVertexPackState_openCol]
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)
  have hused_sub : (vertexPackRun w cls st0 childEdges).used ⊆ Finset.univ.biUnion C := by
    intro c hc
    have hc' := used_subset_initial_union_fresh w cls childEdges st0 hopen0 hc
    rcases Finset.mem_union.1 hc' with hinit | hbi
    · rw [initVertexPackState_used] at hinit
      rcases Finset.mem_union.1 hinit with hp | ho
      · rcases Finset.mem_image.1 hp with ⟨e, he, rfl⟩
        refine Finset.mem_biUnion.2 ⟨cls e, Finset.mem_univ _, ?_⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨e, by simp [List.mem_toFinset.1 he], rfl⟩))
      · rcases Finset.mem_image.1 ho with ⟨t, _, rfl⟩
        refine Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, ?_⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    · rcases Finset.mem_biUnion.1 hbi with ⟨t, _, hct⟩
      exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_union_right _ hct⟩
  have hclass_real : ∀ t : Fin 12,
      ((C t).card : ℝ) ≤
        ((((item.parentEdges ++ childEdges).filter fun e ↦ cls e = t).map
          (fun e ↦ harmonicWeight (w e))).sum) + (if t = 0 then (1 : ℝ) else 2) := by
    intro t
    have hbound := class_colors_card_bound w cls col item childEdges t hsplit hparent_prop
      (fun e _ ↦ hw.apply e) (fun e _ ↦ hw.apply e)
    rcases hbound with ⟨P, Q, hfilt, hcases⟩
    have htot_filt : (item.parentEdges ++ childEdges).filter (fun e ↦ cls e = t) =
        P ++ Q ++ childEdges.filter (fun e ↦ cls e = t) := by
      rw [List.filter_append, hfilt]
    set child_t := childEdges.filter (fun e ↦ cls e = t)
    have hP_cls : ∀ e ∈ P, harmonicClass (w e) = t := fun e he ↦ by
      have hmem := (List.mem_filter.1 (by rw [hfilt]; exact List.mem_append_left _ he)).2
      simpa [cls] using hmem
    have hQ_cls : ∀ e ∈ Q, harmonicClass (w e) = t := fun e he ↦ by
      have hmem := (List.mem_filter.1 (by rw [hfilt]; exact List.mem_append_right _ he)).2
      simpa [cls] using hmem
    have hc_cls : ∀ e ∈ child_t, harmonicClass (w e) = t := fun e he ↦ by
      simpa [cls] using (List.mem_filter.1 he).2
    have hnf_hw : ∀ (l : List E), (∀ e ∈ l, harmonicClass (w e) = t) →
        ((nextFitClosedCount (l.map w) : ℕ) : ℝ) ≤ (l.map (fun e ↦ harmonicWeight (w e))).sum := by
      intro l hl
      have h1 := nextFitClosedCount_le_sum_harmonicWeight (c := t)
        (IsUnitWeightList.of_forall fun x hx ↦ by
          rcases List.mem_map.1 hx with ⟨e, _, rfl⟩; exact hw.apply e)
        (fun x hx ↦ by rcases List.mem_map.1 hx with ⟨e, he, rfl⟩; exact hl e he)
      simpa [List.map_map, Function.comp_def] using h1
    rcases hcases with ⟨rfl, hcl, _⟩ | ⟨hQne, hQ_le⟩
    · have h1 := hnf_hw (P ++ child_t) (fun e he ↦ by
        rcases List.mem_append.1 he with h | h
        · exact hP_cls e h
        · exact hc_cls e h)
      have hcast : ((C t).card : ℝ) ≤ (nextFitClosedCount ((P ++ child_t).map w) : ℝ) + 1 := by
        exact_mod_cast hcl
      rw [htot_filt, List.append_nil]
      split_ifs <;> linarith
    · have hnf_len_eq : (nextFit ((Q ++ child_t).map w)).length =
          nextFitClosedCount ((Q ++ child_t).map w) + 1 := by
        rw [nextFit_length_eq_closed_add_open, nextFitOpenCount_of_ne_nil (by simp [hQne])]
      rw [hnf_len_eq] at hQ_le
      have h1 := hnf_hw (Q ++ child_t) (fun e he ↦ by
        rcases List.mem_append.1 he with h | h
        · exact hQ_cls e h
        · exact hc_cls e h)
      rw [htot_filt, List.append_assoc, List.map_append, List.sum_append]
      have hP_nn : 0 ≤ (P.map (fun e ↦ harmonicWeight (w e))).sum :=
        List.sum_nonneg fun y hy ↦ by
          rcases List.mem_map.1 hy with ⟨e, _, rfl⟩
          exact harmonicWeight_nonneg (hw.apply e).nonneg
      by_cases ht0 : t = 0
      · subst ht0
        simp only [↓reduceIte]
        by_cases hPnil : P = []
        · subst hPnil
          simp only [↓reduceIte, zero_add] at hQ_le
          have hcast : ((C 0).card : ℝ) ≤ (nextFitClosedCount ((Q ++ child_t).map w) : ℝ) + 1 := by
            exact_mod_cast hQ_le
          simp only [List.map_nil, List.sum_nil, zero_add]
          linarith
        · rcases List.exists_mem_of_ne_nil P hPnil with ⟨e₀, he₀⟩
          have hge1 : (1 : ℝ) ≤ (P.map (fun e ↦ harmonicWeight (w e))).sum := by
            have hhalf : (1 : ℝ) / 2 < w e₀ := by
              have h := inv_lt_of_harmonicClass (by decide : (0 : Fin 12).1 < 11) (hP_cls e₀ he₀)
              simpa using h
            have he₀_hw : harmonicWeight (w e₀) = 1 := harmonicWeight_of_half_lt hhalf
            have hle : harmonicWeight (w e₀) ≤ (P.map (fun e ↦ harmonicWeight (w e))).sum := by
              clear hQ_le h1 hnf_len_eq hP_nn hhalf he₀_hw hfilt htot_filt hPnil hP_cls
              induction P with
              | nil => simp at he₀
              | cons x xs ih =>
                simp only [List.map_cons, List.sum_cons]
                rcases List.mem_cons.1 he₀ with rfl | hmem
                · have hxs_nn : 0 ≤ (xs.map (fun e ↦ harmonicWeight (w e))).sum :=
                    List.sum_nonneg fun y hy ↦ by
                      rcases List.mem_map.1 hy with ⟨e, _, rfl⟩
                      exact harmonicWeight_nonneg (hw.apply e).nonneg
                  linarith
                · have h1' := ih hmem
                  have hx_nn : 0 ≤ harmonicWeight (w x) :=
                    harmonicWeight_nonneg (hw.apply x).nonneg
                  linarith
            linarith
          simp only [hPnil, ↓reduceIte] at hQ_le
          have hcast : ((C 0).card : ℝ) ≤
              1 + ((nextFitClosedCount ((Q ++ child_t).map w) : ℝ) + 1) := by
            exact_mod_cast hQ_le
          linarith
      · simp only [ht0, ↓reduceIte]
        have hif : (if P = [] then 0 else 1) ≤ 1 := by split_ifs <;> omega
        have hcast : ((C t).card : ℝ) ≤
            1 + ((nextFitClosedCount ((Q ++ child_t).map w) : ℝ) + 1) := by
          exact_mod_cast (hQ_le.trans (by omega))
        linarith
  have hsum_all_classes :
      ∑ t : Fin 12,
        (((item.parentEdges ++ childEdges).filter fun e ↦ cls e = t).map
          (fun e ↦ harmonicWeight (w e))).sum =
        ((item.parentEdges ++ childEdges).map (fun e ↦ harmonicWeight (w e))).sum := by
    generalize item.parentEdges ++ childEdges = l
    induction l with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      have hsplit_e : ∀ t ∈ (Finset.univ : Finset (Fin 12)),
          (((e :: es).filter fun x ↦ cls x = t).map (fun x ↦ harmonicWeight (w x))).sum =
            (if cls e = t then harmonicWeight (w e) else 0) +
              ((es.filter fun x ↦ cls x = t).map (fun x ↦ harmonicWeight (w x))).sum := by
        intro t _
        by_cases h : cls e = t <;> simp [h]
      rw [Finset.sum_congr rfl hsplit_e, Finset.sum_add_distrib]
      simp
  have hsum_consts : (∑ t : Fin 12, if t = 0 then (1 : ℝ) else 2) = 23 := by
    have h1 : (∑ t : Fin 12, if t = 0 then (1 : ℝ) else 2) + 1 =
        ∑ t : Fin 12, (2 : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      have hf1 : (Finset.univ.filter fun t : Fin 12 ↦ t = 0).card = 1 := by decide
      have hf2 : (Finset.univ.filter fun t : Fin 12 ↦ ¬ t = 0).card = 11 := by decide
      rw [hf1, hf2]
      norm_num
    have h2 : (∑ _t : Fin 12, (2 : ℝ)) = 24 := by norm_num
    linarith
  have hvol : ((item.parentEdges ++ childEdges).map (fun e ↦ harmonicWeight (w e))).sum ≤
      (391 : ℝ) / 231 * (m : ℝ) := by
    rw [← List.sum_toFinset _ hnodup_all]
    have hle1 : ∑ e ∈ (item.parentEdges ++ childEdges).toFinset, harmonicWeight (w e) ≤
        ∑ e ∈ incidentEdges G u, harmonicWeight (w e) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun e he ↦ hsub_inc e (List.mem_toFinset.1 he))
        (fun e _ _ ↦ harmonicWeight_nonneg (hw.apply e).nonneg)
    have hle2 := hpack.sum_comp_le harmonicWeight
      (fun b hb hsum ↦ sum_harmonicWeight_le_of_unitBin hb hsum)
      (fun e _ ↦ hw.apply e)
    linarith
  have hreal_bound :
      ((vertexPackRun w cls st0 childEdges).used.card : ℝ) ≤
        (391 : ℝ) / 231 * (m : ℝ) + 23 := by
    calc
      ((vertexPackRun w cls st0 childEdges).used.card : ℝ)
        ≤ ((Finset.univ.biUnion C).card : ℝ) := Nat.cast_le.2 (Finset.card_le_card hused_sub)
      _ ≤ (∑ t : Fin 12, (C t).card : ℕ) := Nat.cast_le.2 Finset.card_biUnion_le
      _ = ∑ t : Fin 12, ((C t).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ t : Fin 12,
            ((((item.parentEdges ++ childEdges).filter fun e ↦ cls e = t).map
              (fun e ↦ harmonicWeight (w e))).sum + (if t = 0 then (1 : ℝ) else 2)) :=
            Finset.sum_le_sum fun t _ ↦ hclass_real t
      _ = (∑ t : Fin 12,
            (((item.parentEdges ++ childEdges).filter fun e ↦ cls e = t).map
              (fun e ↦ harmonicWeight (w e))).sum) +
          (∑ t : Fin 12, if t = 0 then (1 : ℝ) else 2) := Finset.sum_add_distrib
      _ = ((item.parentEdges ++ childEdges).map (fun e ↦ harmonicWeight (w e))).sum + 23 := by
            rw [hsum_all_classes, hsum_consts]
      _ ≤ (391 : ℝ) / 231 * (m : ℝ) + 23 := by linarith
  have hfloor : (vertexPackRun w cls st0 childEdges).used.card - 23 ≤
      Nat.floor ((391 : ℝ) / 231 * (m : ℝ)) := by
    rw [Nat.le_floor_iff (by positivity)]
    by_cases hge : 23 ≤ (vertexPackRun w cls st0 childEdges).used.card
    · rw [Nat.cast_sub hge]
      linarith
    · push Not at hge
      have h0 : (vertexPackRun w cls st0 childEdges).used.card - 23 = 0 := by omega
      rw [h0, Nat.cast_zero]
      positivity
  omega

/-! ### `processChildren` bridge lemmas -/

private theorem processChildren_foldl_eq {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (bundleOf : V → V → List E) (u : V) :
    ∀ (children : List V) (st : VertexPackState E M) (accItems : List (BFSItem V E M)),
      let res := children.foldl
        (fun acc v ↦
          let es := bundleOf u v
          let st' := vertexPackRun w cls acc.1 es
          (st', acc.2 ++ [⟨v, es, st'.openCol⟩]))
        (st, accItems)
      res.1 = vertexPackRun w cls st (children.flatMap (bundleOf u)) ∧
      res.2.map BFSItem.vertex = accItems.map BFSItem.vertex ++ children
  | [], st, accItems => by simp
  | v :: vs, st, accItems => by
    simp only [List.foldl_cons, List.flatMap_cons]
    have ih := processChildren_foldl_eq w cls bundleOf u vs
      (vertexPackRun w cls st (bundleOf u v))
      (accItems ++ [⟨v, bundleOf u v, (vertexPackRun w cls st (bundleOf u v)).openCol⟩])
    refine ⟨?_, ?_⟩
    · rw [ih.1, vertexPackRun_append]
    · rw [ih.2]
      simp [List.append_assoc]

private theorem processChildren_fst {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (bundleOf : V → V → List E) (u : V)
    (st : VertexPackState E M) (children : List V) :
    (processChildren w cls bundleOf u st children).1 =
      vertexPackRun w cls st (children.flatMap (bundleOf u)) := by
  rw [processChildren_eq_foldl]
  exact (processChildren_foldl_eq w cls bundleOf u children st []).1

private theorem processChildren_vertices {V : Type u} {E : Type v} {M : ℕ}
    (w : E → ℝ) (cls : E → Fin M) (bundleOf : V → V → List E) (u : V)
    (st : VertexPackState E M) (children : List V) :
    (processChildren w cls bundleOf u st children).2.map BFSItem.vertex = children := by
  rw [processChildren_eq_foldl]
  simpa using (processChildren_foldl_eq w cls bundleOf u children st []).2

private theorem processChildren_items_spec {V : Type u} {E : Type v} {M : ℕ} [DecidableEq E]
    (w : E → ℝ) (cls : E → Fin M) (bundleOf : V → V → List E) (u : V) {B : ℕ}
    (hw : IsUnitEdgeWeight w) :
    ∀ (children : List V) (colored : Finset E) (st : VertexPackState E M),
      VertexPackInv w colored st →
      (children.flatMap (bundleOf u)).Nodup →
      (∀ e ∈ children.flatMap (bundleOf u), e ∉ colored) →
      (∀ t : Fin M, st.openCol t < B) →
      (vertexPackRun w cls st (children.flatMap (bundleOf u))).used.card ≤ B →
      let res := processChildren w cls bundleOf u st children
      ∀ it ∈ res.2,
        it.vertex ∈ children ∧
        it.parentEdges = bundleOf u it.vertex ∧
        Function.Injective it.initOpen ∧
        (∀ t : Fin M, it.initOpen t < B) ∧
        (∀ c : ℕ, ∑ e ∈ it.parentEdges.toFinset.filter (fun e ↦ res.1.colorOf e = c), w e ≤ 1) ∧
        ParentSplit w cls res.1.colorOf it.parentEdges it.initOpen := by
  classical
  have haux : ∀ (children : List V) (colored : Finset E) (st : VertexPackState E M)
      (accItems : List (BFSItem V E M)),
      VertexPackInv w colored st →
      (children.flatMap (bundleOf u)).Nodup →
      (∀ e ∈ children.flatMap (bundleOf u), e ∉ colored) →
      (∀ t : Fin M, st.openCol t < B) →
      (vertexPackRun w cls st (children.flatMap (bundleOf u))).used.card ≤ B →
      let res := children.foldl
        (fun acc v ↦
          let es := bundleOf u v
          let st' := vertexPackRun w cls acc.1 es
          (st', acc.2 ++ [⟨v, es, st'.openCol⟩]))
        (st, accItems)
      ∀ it ∈ res.2, it ∈ accItems ∨
        (it.vertex ∈ children ∧
        it.parentEdges = bundleOf u it.vertex ∧
        Function.Injective it.initOpen ∧
        (∀ t : Fin M, it.initOpen t < B) ∧
        (∀ c : ℕ, ∑ e ∈ it.parentEdges.toFinset.filter (fun e ↦ res.1.colorOf e = c), w e ≤ 1) ∧
        ParentSplit w cls res.1.colorOf it.parentEdges it.initOpen) := by
    intro children
    induction children with
    | nil => intro _ _ _ _ _ _ _ _; dsimp only; intro it hit; exact Or.inl hit
    | cons v vs ih =>
      intro colored st accItems hinv hnd hdisj hopen hcard
      dsimp only
      simp only [List.flatMap_cons] at hnd hdisj hcard
      have hnd_v : (bundleOf u v).Nodup := (List.nodup_append.1 hnd).1
      have hnd_vs : (vs.flatMap (bundleOf u)).Nodup := (List.nodup_append.1 hnd).2.1
      have hdisj_v_vs : ∀ e ∈ bundleOf u v, e ∉ vs.flatMap (bundleOf u) := fun e he hvs ↦
        (List.nodup_append.1 hnd).2.2 e he e hvs rfl
      have hdisj_v : ∀ e ∈ bundleOf u v, e ∉ colored := fun e he ↦
        hdisj e (List.mem_append_left _ he)
      set st1 := vertexPackRun w cls st (bundleOf u v)
      have hinv1 : VertexPackInv w (colored ∪ (bundleOf u v).toFinset) st1 :=
        vertexPackRun_inv w cls (bundleOf u v) colored st hinv hnd_v hdisj_v (fun e _ ↦ hw.apply e)
      have hdisj_vs : ∀ e ∈ vs.flatMap (bundleOf u), e ∉ colored ∪ (bundleOf u v).toFinset := by
        intro e he hmem
        rcases Finset.mem_union.1 hmem with h1 | h2
        · exact hdisj e (List.mem_append_right _ he) h1
        · exact hdisj_v_vs e (List.mem_toFinset.1 h2) he
      have hcard1_sub : st1.used ⊆
          (vertexPackRun w cls st1 (vs.flatMap (bundleOf u))).used :=
        vertexPackRun_used_subset w cls st1 (vs.flatMap (bundleOf u))
      rw [vertexPackRun_append] at hcard
      have hcard1 : st1.used.card ≤ B := (Finset.card_le_card hcard1_sub).trans hcard
      have hlt1 := vertexPackRun_colors_lt w cls (bundleOf u v) st hopen hcard1
      have hsplit1 : ParentSplit w cls st1.colorOf (bundleOf u v) st1.openCol :=
        parentSplit_of_vertexPackRun w cls hinv hnd_v hdisj_v (fun e _ ↦ hw.apply e)
      let newIt : BFSItem V E M := ⟨v, bundleOf u v, st1.openCol⟩
      have hrec := ih (colored ∪ (bundleOf u v).toFinset) st1 (accItems ++ [newIt])
        hinv1 hnd_vs hdisj_vs hlt1.1 hcard
      intro it hit
      rcases hrec it (by simpa only [List.foldl_cons] using hit) with hold | hnew
      · rcases List.mem_append.1 hold with hacc | hnewit
        · exact Or.inl hacc
        · rw [List.mem_singleton.1 hnewit]
          right
          have hfinal_eq :
              (vs.foldl
                (fun acc v' ↦
                  let es := bundleOf u v'
                  let st' := vertexPackRun w cls acc.1 es
                  (st', acc.2 ++ [⟨v', es, st'.openCol⟩]))
                (st1, accItems ++ [newIt])).1 =
              vertexPackRun w cls st1 (vs.flatMap (bundleOf u)) :=
            (processChildren_foldl_eq w cls bundleOf u vs st1 (accItems ++ [newIt])).1
          have hcol_agree : ∀ e ∈ bundleOf u v,
              (vertexPackRun w cls st1 (vs.flatMap (bundleOf u))).colorOf e = st1.colorOf e :=
            fun e he ↦ vertexPackRun_colorOf_of_notMem w cls st1 (hdisj_v_vs e he)
          refine ⟨List.mem_cons_self, rfl, hinv1.openCol_inj, hlt1.1, ?_, ?_⟩
          · intro c
            rw [List.foldl_cons, hfinal_eq]
            have hsub : (bundleOf u v).toFinset.filter
                (fun e ↦ (vertexPackRun w cls st1 (vs.flatMap (bundleOf u))).colorOf e = c) ⊆
                (colored ∪ (bundleOf u v).toFinset).filter (fun e ↦ st1.colorOf e = c) := by
              intro e he
              rcases Finset.mem_filter.1 he with ⟨hev, hce⟩
              rw [hcol_agree e (List.mem_toFinset.1 hev)] at hce
              exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ hev, hce⟩
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun e _ _ ↦ (hw.apply e).nonneg).trans (hinv1.proper c)
          · rw [List.foldl_cons, hfinal_eq, parentSplit_iff]
            intro t
            rcases (parentSplit_iff.1 hsplit1) t with ⟨P, Q, cPre, hfilt, hP, hcases⟩
            have hP_sub : ∀ e ∈ P, e ∈ bundleOf u v := fun e he ↦
              (List.mem_filter.1 (by rw [hfilt]; exact List.mem_append_left _ he)).1
            have hQ_sub : ∀ e ∈ Q, e ∈ bundleOf u v := fun e he ↦
              (List.mem_filter.1 (by rw [hfilt]; exact List.mem_append_right _ he)).1
            have hsum_eq' :
                ∑ e ∈ (bundleOf u v).toFinset.filter
                  (fun e ↦ (vertexPackRun w cls st1 (vs.flatMap (bundleOf u))).colorOf e =
                    st1.openCol t), w e =
                ∑ e ∈ (bundleOf u v).toFinset.filter (fun e ↦ st1.colorOf e = st1.openCol t),
                  w e := by
              congr 1
              ext e
              simp only [Finset.mem_filter]
              exact and_congr_right fun he ↦ by rw [hcol_agree e (List.mem_toFinset.1 he)]
            have hQ_img' :
                Q.toFinset.image (vertexPackRun w cls st1 (vs.flatMap (bundleOf u))).colorOf =
                  Q.toFinset.image st1.colorOf :=
              Finset.image_congr fun e he ↦ hcol_agree e (hQ_sub e (List.mem_toFinset.1 he))
            refine ⟨P, Q, cPre, hfilt,
              fun e he ↦ (hcol_agree e (hP_sub e he)).trans (hP e he), ?_⟩
            rcases hcases with ⟨rfl, h1, h2⟩ | ⟨hQne, s, hhead, hsum_eq, hcard_le⟩
            · exact Or.inl ⟨rfl, h1, hsum_eq'.trans h2⟩
            · exact Or.inr ⟨hQne, s, hhead, hsum_eq'.trans hsum_eq, by rwa [hQ_img']⟩
      · right
        exact ⟨List.mem_cons_of_mem _ hnew.1, hnew.2⟩
  intro children colored st hinv hnd hdisj hopen hcard
  dsimp only
  intro it hit
  rw [processChildren_eq_foldl] at hit ⊢
  rcases haux children colored st [] hinv hnd hdisj hopen hcard it hit with hnil | hok
  · simp at hnil
  · exact hok

/-! ### Global FIFO BFS induction for Algorithms 3 & 4 on a multi-graph tree -/

/-- Global FIFO BFS invariant maintained across the first `k` iterations of `treeBFSStep`. -/
private structure TreeBFSInv {V : Type u} {E : Type v} {M : ℕ}
    [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Combinatorics.Multigraph V E) (r : V) (w : E → ℝ) (cls : E → Fin M)
    (childrenOf : V → List V) (bundleOf : V → V → List E) (B : ℕ)
    (done : Finset V) (bfs : TreeBFSState V E M) : Prop where
  q_nodup : (bfs.queue.map BFSItem.vertex).Nodup
  q_disj : ∀ it ∈ bfs.queue, it.vertex ∉ done
  frontier : ∀ v : V,
    (v ∈ done ∨ v ∈ bfs.queue.map BFSItem.vertex) ↔ v = r ∨ ∃ p ∈ done, IsTreeChild G r p v
  done_proper : ∀ u ∈ done, ∀ c : ℕ,
    ∑ e ∈ (incidentEdges G u).filter (fun e ↦ bfs.colorOf e = c), w e ≤ 1
  done_lt : ∀ u ∈ done, ∀ v, IsTreeChild G r u v → ∀ e ∈ bundleOf u v, bfs.colorOf e < B
  q_items : ∀ it ∈ bfs.queue,
    Function.Injective it.initOpen ∧
    (∀ t : Fin M, it.initOpen t < B) ∧
    ((it.vertex = r ∧ it.parentEdges = []) ∨
      ∃ p ∈ done, IsTreeChild G r p it.vertex ∧ it.parentEdges = bundleOf p it.vertex) ∧
    (∀ c : ℕ, ∑ e ∈ it.parentEdges.toFinset.filter (fun e ↦ bfs.colorOf e = c), w e ≤ 1) ∧
    ParentSplit w cls bfs.colorOf it.parentEdges it.initOpen

private theorem isLink_eq_other {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} (hloop : G.IsLoopless) {e : E} {u v₁ v₂ : V}
    (h1 : G.IsLink e u v₁) (h2 : G.IsLink e u v₂) : v₁ = v₂ := by
  have heq : s(u, v₁) = s(u, v₂) := h1.ends_eq.symm.trans h2.ends_eq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h⟩ | ⟨_, h2'⟩
  · exact h
  · exact absurd h2'.symm (hloop.ne_of_isLink h1)

private theorem isLink_child_eq {V : Type u} {E : Type v}
    {G : Combinatorics.Multigraph V E} {r u₁ v₁ u₂ v₂ : V} {e : E}
    (hc1 : IsTreeChild G r u₁ v₁) (hc2 : IsTreeChild G r u₂ v₂)
    (hl1 : G.IsLink e u₁ v₁) (hl2 : G.IsLink e u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have heq : s(u₁, v₁) = s(u₂, v₂) := hl1.ends_eq.symm.trans hl2.ends_eq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · have h1 := hc1.dist_eq
    have h2 := hc2.dist_eq
    omega

private theorem treeBFSRun_spec {V : Type u} {E : Type v} {M : ℕ}
    [Fintype V] [Fintype E] [DecidableEq E]
    {G : Combinatorics.Multigraph V E} (hG : IsMultigraphTree G)
    {r : V} {childrenOf : V → List V} {bundleOf : V → V → List E}
    (htrav : IsValidTreeTraversal G r childrenOf bundleOf)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) (cls : E → Fin M) {B : ℕ}
    (hB_init : ∀ t : Fin M, t.1 < B)
    (hlocal : ∀ (u : V) (col : E → ℕ) (item : BFSItem V E M),
      item.vertex = u →
      ParentSplit w cls col item.parentEdges item.initOpen →
      (∀ c : ℕ, ∑ e ∈ item.parentEdges.toFinset.filter (fun e ↦ col e = c), w e ≤ 1) →
      (item.parentEdges ++ (childrenOf u).flatMap (bundleOf u)).Nodup →
      (∀ e ∈ item.parentEdges ++ (childrenOf u).flatMap (bundleOf u), e ∈ incidentEdges G u) →
      (vertexPackRun w cls (initVertexPackState w col item)
        ((childrenOf u).flatMap (bundleOf u))).used.card ≤ B) :
    let col := (treeBFSRun w cls childrenOf bundleOf r (Fintype.card V)).colorOf
    IsProperWeightedColoring G w col ∧ ∀ e : E, col e < B := by
  classical
  have hstep_ind : ∀ k : ℕ, k ≤ Fintype.card V →
      ∃ done : Finset V, done.card = k ∧
        TreeBFSInv G r w cls childrenOf bundleOf B done
          (treeBFSRun w cls childrenOf bundleOf r k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, by simp, ?_⟩
      refine ⟨by simp, by simp, fun v ↦ by simp, by simp, by simp, ?_⟩
      intro it hit
      simp only [treeBFSRun_zero, treeBFSInit_queue, List.mem_singleton] at hit
      subst hit
      refine ⟨fun _ _ h ↦ Fin.ext h, hB_init, Or.inl ⟨rfl, rfl⟩, by simp,
        parentSplit_iff.2 fun t ↦ ?_⟩
      exact ⟨[], [], t.1, by simp, by simp, Or.inl ⟨rfl, rfl, by simp⟩⟩
    | succ k ih =>
      intro hk_le
      rcases ih (Nat.le_of_succ_le hk_le) with ⟨done, hdone_card, hinv⟩
      set bfs := treeBFSRun w cls childrenOf bundleOf r k
      have hq_ne : bfs.queue ≠ [] := by
        intro hemp
        have hex_not : ∃ v : V, v ∉ done := by
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ : Finset V) ⊆ done := fun v _ ↦ hall v
          have := Finset.card_le_card hsub
          rw [Finset.card_univ] at this
          omega
        have hex_d : ∃ d : ℕ, ∃ v : V, v ∉ done ∧ G.toSimpleGraph.dist r v = d := by
          rcases hex_not with ⟨v, hv⟩
          exact ⟨G.toSimpleGraph.dist r v, v, hv, rfl⟩
        let d := Nat.find hex_d
        rcases Nat.find_spec hex_d with ⟨v, hv_not, hv_dist⟩
        by_cases hvr : v = r
        · have hmem := (hinv.frontier v).2 (Or.inl hvr)
          rw [hemp] at hmem
          simp only [List.map_nil, List.not_mem_nil, or_false] at hmem
          exact hv_not hmem
        · rcases tree_existsUnique_parent hG.isTree hvr with ⟨p, hp_child, -⟩
          have hp_dist : G.toSimpleGraph.dist r p < d := by
            have := hp_child.dist_eq
            omega
          have hp_done : p ∈ done := by
            by_contra hp_not
            exact Nat.find_min hex_d hp_dist ⟨p, hp_not, rfl⟩
          have hmem := (hinv.frontier v).2 (Or.inr ⟨p, hp_done, hp_child⟩)
          rw [hemp] at hmem
          simp only [List.map_nil, List.not_mem_nil, or_false] at hmem
          exact hv_not hmem
      cases hq : bfs.queue with
      | nil => exact absurd hq hq_ne
      | cons item rest =>
        have hbfs_next : treeBFSRun w cls childrenOf bundleOf r (k + 1) =
            treeBFSStep w cls childrenOf bundleOf bfs := treeBFSRun_succ _ _ _ _ _ _
        set u := item.vertex
        have hu_not_done : u ∉ done := hinv.q_disj item (hq ▸ List.mem_cons_self)
        have hitem_spec := hinv.q_items item (hq ▸ List.mem_cons_self)
        set st0 := initVertexPackState w bfs.colorOf item
        set childEdges := (childrenOf u).flatMap (bundleOf u)
        set res := processChildren w cls bundleOf u st0 (childrenOf u)
        have hstep_eq : treeBFSStep w cls childrenOf bundleOf bfs =
            { queue := rest ++ res.2, colorOf := res.1.colorOf } := by
          rcases bfs with ⟨q, col⟩
          simp only at hq
          subst hq
          exact treeBFSStep_cons w cls childrenOf bundleOf item rest col
        have hchild_nd : childEdges.Nodup := by
          rw [List.nodup_flatMap]
          refine ⟨fun v _ ↦ htrav.bundle_nodup u v, ?_⟩
          refine (htrav.children_nodup u).imp_of_mem fun {v₁ v₂} _ _ hne ↦ ?_
          change List.Disjoint (bundleOf u v₁) (bundleOf u v₂)
          rw [List.disjoint_left]
          intro e he1 he2
          have hl1 := (htrav.mem_bundle_iff u v₁ e).1 he1
          have hl2 := (htrav.mem_bundle_iff u v₂ e).1 he2
          exact hne (isLink_eq_other hG.isLoopless hl1 hl2)
        have hparent_nd : item.parentEdges.Nodup := by
          rcases hitem_spec.2.2.1 with ⟨_, hnil⟩ | ⟨p, _, _, hp_eq⟩
          · rw [hnil]; exact List.nodup_nil
          · rw [hp_eq]; exact htrav.bundle_nodup p u
        have hparent_disj_child : ∀ e ∈ item.parentEdges, e ∉ childEdges := by
          intro e he hc
          rcases List.mem_flatMap.1 hc with ⟨v, hv, hev⟩
          have hvc : IsTreeChild G r u v := (htrav.mem_children_iff u v).1 hv
          have hl_uv : G.IsLink e u v := (htrav.mem_bundle_iff u v e).1 hev
          rcases hitem_spec.2.2.1 with ⟨_, hnil⟩ | ⟨p, _, hp_child, hp_eq⟩
          · rw [hnil] at he; simp at he
          · rw [hp_eq] at he
            have hl_pu : G.IsLink e p u := (htrav.mem_bundle_iff p u e).1 he
            have hdist_eq : G.toSimpleGraph.dist r p = G.toSimpleGraph.dist r v := by
              have hpv := isLink_eq_other hG.isLoopless hl_pu.symm hl_uv
              rw [hpv]
            have h1 := hp_child.dist_eq
            have h2 := hvc.dist_eq
            dsimp only [u] at h2
            omega
        have hall_nd : (item.parentEdges ++ childEdges).Nodup :=
          List.nodup_append.2 ⟨hparent_nd, hchild_nd, fun a ha b hb hab ↦
            hparent_disj_child a ha (hab ▸ hb)⟩
        have hinc_eq : incidentEdges G u = item.parentEdges.toFinset ∪ childEdges.toFinset := by
          ext e
          simp only [mem_incidentEdges, Finset.mem_union, List.mem_toFinset, childEdges,
            List.mem_flatMap]
          constructor
          · intro hinc
            rcases (G.inc_iff_exists_isLink).1 hinc with ⟨v, hlink⟩
            have hadj : G.Adj u v :=
              (G.adj_iff).2 ⟨hG.isLoopless.ne_of_isLink hlink, e, hlink.ends_eq⟩
            have hcases := tree_adj_dist_cases hG.isTree r u v ((G.toSimpleGraph_adj).2 hadj)
            rcases hcases with hv_child | hu_child
            · right
              exact ⟨v, (htrav.mem_children_iff u v).2 (isTreeChild_iff.2 ⟨hadj, hv_child⟩),
                (htrav.mem_bundle_iff u v e).2 hlink⟩
            · left
              have hvc : IsTreeChild G r v u := isTreeChild_iff.2 ⟨hadj.symm, hu_child⟩
              rcases hitem_spec.2.2.1 with ⟨hur, _⟩ | ⟨p, _, hp_child, hp_eq⟩
              · rw [show u = r from hur] at hvc
                exact absurd hvc (tree_no_parent_of_root r v)
              · have hvp : v = p := isTreeChild_unique_parent hG.isTree hvc hp_child
                rw [hp_eq, ← hvp]
                exact (htrav.mem_bundle_iff v u e).2 hlink.symm
          · rintro (hp | ⟨v, _, hev⟩)
            · rcases hitem_spec.2.2.1 with ⟨_, hnil⟩ | ⟨p, _, _, hp_eq⟩
              · rw [hnil] at hp; simp at hp
              · rw [hp_eq] at hp
                exact (G.inc_iff_exists_isLink).2 ⟨p, ((htrav.mem_bundle_iff p u e).1 hp).symm⟩
            · exact (G.inc_iff_exists_isLink).2 ⟨v, (htrav.mem_bundle_iff u v e).1 hev⟩
        have hsub_inc : ∀ e ∈ item.parentEdges ++ childEdges, e ∈ incidentEdges G u := by
          intro e he
          rw [hinc_eq]
          simpa using he
        have hst0_inv : VertexPackInv w item.parentEdges.toFinset st0 := by
          refine ⟨by rw [initVertexPackState_openCol]; exact hitem_spec.1,
            fun t ↦ ?_, fun e he ↦ ?_, fun t ↦ ?_, fun c ↦ ?_⟩
          · rw [initVertexPackState_used, initVertexPackState_openCol]
            exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)
          · rw [initVertexPackState_used, initVertexPackState_colorOf]
            exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, he, rfl⟩)
          · rw [initVertexPackState_openLoad, initVertexPackState_colorOf,
              initVertexPackState_openCol]
          · rw [initVertexPackState_colorOf]
            exact hitem_spec.2.2.2.1 c
        have hres_fst : res.1 = vertexPackRun w cls st0 childEdges :=
          processChildren_fst w cls bundleOf u st0 (childrenOf u)
        have hres_verts : res.2.map BFSItem.vertex = childrenOf u :=
          processChildren_vertices w cls bundleOf u st0 (childrenOf u)
        have hused_le : res.1.used.card ≤ B := by
          rw [hres_fst]
          exact hlocal u bfs.colorOf item rfl hitem_spec.2.2.2.2 hitem_spec.2.2.2.1 hall_nd hsub_inc
        have hres_inv : VertexPackInv w (incidentEdges G u) res.1 := by
          rw [hinc_eq, hres_fst]
          exact vertexPackRun_inv w cls childEdges item.parentEdges.toFinset st0 hst0_inv
            hchild_nd (fun e he hmem ↦ hparent_disj_child e (List.mem_toFinset.1 hmem) he)
            (fun e _ ↦ hw.apply e)
        have hst0_open_lt : ∀ t : Fin M, st0.openCol t < B := fun t ↦ by
          rw [initVertexPackState_openCol]
          exact hitem_spec.2.1 t
        have hres_lt := vertexPackRun_colors_lt w cls childEdges st0 hst0_open_lt
          (by rw [← hres_fst]; exact hused_le)
        have hres_items := processChildren_items_spec w cls bundleOf u hw (childrenOf u)
          item.parentEdges.toFinset st0 hst0_inv hchild_nd
          (fun e he hmem ↦ hparent_disj_child e (List.mem_toFinset.1 hmem) he)
          hst0_open_lt (by rw [← hres_fst]; exact hused_le)
        have hcol_outside : ∀ e : E, e ∉ childEdges → res.1.colorOf e = bfs.colorOf e := by
          intro e he
          rw [hres_fst]
          exact (vertexPackRun_colorOf_of_notMem w cls st0 he).trans
            (congrFun (initVertexPackState_colorOf w bfs.colorOf item) e)
        have hdone_not_child : ∀ x ∈ done, ∀ e ∈ incidentEdges G x, e ∉ childEdges := by
          intro x hx e he hc
          rcases List.mem_flatMap.1 hc with ⟨v, hv, hev⟩
          have hvc : IsTreeChild G r u v := (htrav.mem_children_iff u v).1 hv
          have hl_uv : G.IsLink e u v := (htrav.mem_bundle_iff u v e).1 hev
          have hxe : x = u ∨ x = v := by
            have hmem : x ∈ G.ends e := (G.inc_iff).1 (mem_incidentEdges G |>.1 he)
            rw [hl_uv.ends_eq, Sym2.mem_iff] at hmem
            exact hmem
          rcases hxe with rfl | rfl
          · exact hu_not_done hx
          · have hfr := (hinv.frontier x).1 (Or.inl hx)
            rcases hfr with rfl | ⟨p, hp_done, hp_child⟩
            · exact tree_no_parent_of_root x u hvc
            · have hpu : p = u := isTreeChild_unique_parent hG.isTree hp_child hvc
              exact hu_not_done (hpu ▸ hp_done)
        have hrest_not_child : ∀ it ∈ rest, ∀ e ∈ it.parentEdges, e ∉ childEdges := by
          intro it hit e he
          have hit_spec := hinv.q_items it (hq ▸ List.mem_cons_of_mem _ hit)
          rcases hit_spec.2.2.1 with ⟨_, hnil⟩ | ⟨p, hp_done, _, hp_eq⟩
          · rw [hnil] at he; simp at he
          · rw [hp_eq] at he
            have hlink := (htrav.mem_bundle_iff p it.vertex e).1 he
            exact hdone_not_child p hp_done e
              ((mem_incidentEdges G).2 ((G.inc_iff_exists_isLink).2 ⟨it.vertex, hlink⟩))
        have hchild_not_done_q : ∀ v ∈ childrenOf u,
            v ∉ insert u done ∧ v ∉ rest.map BFSItem.vertex := by
          intro v hv
          have hvc : IsTreeChild G r u v := (htrav.mem_children_iff u v).1 hv
          have hvu : v ≠ u := by
            intro h; subst h; have := hvc.dist_eq; omega
          have hv_not_old : v ∉ done ∧ v ∉ bfs.queue.map BFSItem.vertex := by
            have hnot : ¬ (v ∈ done ∨ v ∈ bfs.queue.map BFSItem.vertex) := by
              rw [hinv.frontier v]
              rintro (rfl | ⟨p, hp_done, hp_child⟩)
              · exact tree_no_parent_of_root v u hvc
              · exact hu_not_done ((isTreeChild_unique_parent hG.isTree hp_child hvc) ▸ hp_done)
            push Not at hnot
            exact hnot
          refine ⟨fun hmem ↦ ?_, fun hmem ↦ hv_not_old.2 (by rw [hq]; simp [hmem])⟩
          rcases Finset.mem_insert.1 hmem with rfl | hmem
          · exact hvu rfl
          · exact hv_not_old.1 hmem
        refine ⟨insert u done, by rw [Finset.card_insert_of_notMem hu_not_done, hdone_card], ?_⟩
        rw [hbfs_next, hstep_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.map_append, hres_verts, List.nodup_append]
          have hqnd : (u :: rest.map BFSItem.vertex).Nodup := by
            simpa [hq, u] using hinv.q_nodup
          refine ⟨(List.nodup_cons.1 hqnd).2, htrav.children_nodup u, ?_⟩
          intro a ha b hb hab
          exact (hchild_not_done_q b hb).2 (hab ▸ ha)
        · intro it hit
          rcases List.mem_append.1 hit with hrest | hnew
          · intro hmem
            rcases Finset.mem_insert.1 hmem with heq | hmem
            · have hqnd : (u :: rest.map BFSItem.vertex).Nodup := by
                simpa [hq, u] using hinv.q_nodup
              exact (List.nodup_cons.1 hqnd).1 (heq ▸ List.mem_map.2 ⟨it, hrest, rfl⟩)
            · exact hinv.q_disj it (hq ▸ List.mem_cons_of_mem _ hrest) hmem
          · have hv_mem : it.vertex ∈ childrenOf u := (hres_items it hnew).1
            exact (hchild_not_done_q it.vertex hv_mem).1
        · intro v
          rw [List.map_append, hres_verts]
          simp only [Finset.mem_insert, List.mem_append, htrav.mem_children_iff u]
          constructor
          · rintro ((rfl | hv_done) | (hv_rest | hv_child))
            · rcases (hinv.frontier u).1 (Or.inr (by rw [hq]; simp [u])) with h | ⟨p, hp, hpc⟩
              · exact Or.inl h
              · exact Or.inr ⟨p, Or.inr hp, hpc⟩
            · rcases (hinv.frontier v).1 (Or.inl hv_done) with h | ⟨p, hp, hpc⟩
              · exact Or.inl h
              · exact Or.inr ⟨p, Or.inr hp, hpc⟩
            · rcases (hinv.frontier v).1 (Or.inr (by rw [hq]; simp [hv_rest])) with h | ⟨p, hp, hpc⟩
              · exact Or.inl h
              · exact Or.inr ⟨p, Or.inr hp, hpc⟩
            · exact Or.inr ⟨u, Or.inl rfl, hv_child⟩
          · rintro (rfl | ⟨p, rfl | hp_done, hpc⟩)
            · rcases (hinv.frontier v).2 (Or.inl rfl) with hr_done | hr_q
              · exact Or.inl (Or.inr hr_done)
              · rw [hq, List.map_cons, List.mem_cons] at hr_q
                rcases hr_q with hru | hr_rest
                · exact Or.inl (Or.inl hru)
                · exact Or.inr (Or.inl hr_rest)
            · exact Or.inr (Or.inr hpc)
            · rcases (hinv.frontier v).2 (Or.inr ⟨p, hp_done, hpc⟩) with hv_done | hv_q
              · exact Or.inl (Or.inr hv_done)
              · rw [hq, List.map_cons, List.mem_cons] at hv_q
                rcases hv_q with hvu | hv_rest
                · exact Or.inl (Or.inl hvu)
                · exact Or.inr (Or.inl hv_rest)
        · intro x hx c
          rcases Finset.mem_insert.1 hx with rfl | hx_old
          · exact hres_inv.proper c
          · have hf : (incidentEdges G x).filter (fun e ↦ res.1.colorOf e = c) =
                (incidentEdges G x).filter (fun e ↦ bfs.colorOf e = c) := by
              ext e
              simp only [Finset.mem_filter]
              exact and_congr_right fun he ↦ by rw [hcol_outside e (hdone_not_child x hx_old e he)]
            rw [hf]
            exact hinv.done_proper x hx_old c
        · intro x hx v hvc e he
          dsimp only
          rcases Finset.mem_insert.1 hx with rfl | hx_old
          · rw [hres_fst]
            exact hres_lt.2 e (List.mem_flatMap.2 ⟨v, (htrav.mem_children_iff u v).2 hvc, he⟩)
          · have hlink : G.IsLink e x v := (htrav.mem_bundle_iff x v e).1 he
            have hinc : e ∈ incidentEdges G x :=
              (mem_incidentEdges G).2 ((G.inc_iff_exists_isLink).2 ⟨v, hlink⟩)
            rw [hcol_outside e (hdone_not_child x hx_old e hinc)]
            exact hinv.done_lt x hx_old v hvc e he
        · intro it hit
          rcases List.mem_append.1 hit with hrest | hnew
          · have hs := hinv.q_items it (hq ▸ List.mem_cons_of_mem _ hrest)
            have hagree : ∀ e ∈ it.parentEdges, res.1.colorOf e = bfs.colorOf e := fun e he ↦
              hcol_outside e (hrest_not_child it hrest e he)
            refine ⟨hs.1, hs.2.1, ?_, ?_, ?_⟩
            · rcases hs.2.2.1 with h1 | ⟨p, hp, hpc, hpeq⟩
              · exact Or.inl h1
              · exact Or.inr ⟨p, Finset.mem_insert_of_mem hp, hpc, hpeq⟩
            · intro c
              have hf : it.parentEdges.toFinset.filter (fun e ↦ res.1.colorOf e = c) =
                  it.parentEdges.toFinset.filter (fun e ↦ bfs.colorOf e = c) := by
                ext e; simp only [Finset.mem_filter]
                exact and_congr_right fun he ↦ by rw [hagree e (List.mem_toFinset.1 he)]
              rw [hf]
              exact hs.2.2.2.1 c
            · rw [parentSplit_iff]
              intro t
              rcases (parentSplit_iff.1 hs.2.2.2.2) t with ⟨P, Q, cPre, hfilt, hP, hcases⟩
              have hP_sub : ∀ e ∈ P, e ∈ it.parentEdges := fun e he ↦
                (List.mem_filter.1 (by rw [hfilt]; exact List.mem_append_left _ he)).1
              have hQ_sub : ∀ e ∈ Q, e ∈ it.parentEdges := fun e he ↦
                (List.mem_filter.1 (by rw [hfilt]; exact List.mem_append_right _ he)).1
              have hsum_eq' :
                  ∑ e ∈ it.parentEdges.toFinset.filter (fun e ↦ res.1.colorOf e = it.initOpen t),
                    w e =
                  ∑ e ∈ it.parentEdges.toFinset.filter (fun e ↦ bfs.colorOf e = it.initOpen t),
                    w e := by
                congr 1; ext e; simp only [Finset.mem_filter]
                exact and_congr_right fun he ↦ by rw [hagree e (List.mem_toFinset.1 he)]
              have hQ_img' : Q.toFinset.image res.1.colorOf = Q.toFinset.image bfs.colorOf :=
                Finset.image_congr fun e he ↦ hagree e (hQ_sub e (List.mem_toFinset.1 he))
              refine ⟨P, Q, cPre, hfilt,
                fun e he ↦ (hagree e (hP_sub e he)).trans (hP e he), ?_⟩
              rcases hcases with ⟨rfl, h1, h2⟩ | ⟨hQne, s, hhead, hsum_eq, hcard_le⟩
              · exact Or.inl ⟨rfl, h1, hsum_eq'.trans h2⟩
              · exact Or.inr ⟨hQne, s, hhead, hsum_eq'.trans hsum_eq, by rwa [hQ_img']⟩
          · rcases hres_items it hnew with ⟨hv_mem, hpeq, hinj, hlt, hprop, hspl⟩
            refine ⟨hinj, hlt, Or.inr ⟨u, Finset.mem_insert_self u done,
              (htrav.mem_children_iff u it.vertex).1 hv_mem, hpeq⟩, hprop, hspl⟩
  rcases hstep_ind (Fintype.card V) le_rfl with ⟨done, hcard, hinv⟩
  have hdone_univ : done = Finset.univ := Finset.eq_univ_of_card done hcard
  refine ⟨(isProperWeightedColoring_iff G w _).2 fun v c ↦ ?_, fun e ↦ ?_⟩
  · exact hinv.done_proper v (hdone_univ ▸ Finset.mem_univ v) c
  · rcases G.exists_isLink e with ⟨a, b, hlink⟩
    have hadj : G.Adj a b := (G.adj_iff).2 ⟨hG.isLoopless.ne_of_isLink hlink, e, hlink.ends_eq⟩
    rcases tree_adj_dist_cases hG.isTree r a b ((G.toSimpleGraph_adj).2 hadj) with h1 | h2
    · exact hinv.done_lt a (hdone_univ ▸ Finset.mem_univ a) b (isTreeChild_iff.2 ⟨hadj, h1⟩) e
        ((htrav.mem_bundle_iff a b e).2 hlink)
    · exact hinv.done_lt b (hdone_univ ▸ Finset.mem_univ b) a (isTreeChild_iff.2 ⟨hadj.symm, h2⟩) e
        ((htrav.mem_bundle_iff b a e).2 hlink.symm)

/-! ### Single-tree theorems for Algorithms 3 & 4 -/

/-- **Algorithm 3 correctness on a rooted multi-graph tree** (`main.tex:338-340`, `353-368`):
for any finite loopless multi-graph tree `(G, r)` and any valid child/parallel-edge ordering,
Algorithm 3 (`alg3Run`) computes a proper weighted coloring using fewer than `2 * m` colors. -/
theorem theorem_treeBFS_nextFit {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    {G : Combinatorics.Multigraph V E} (hG : IsMultigraphTree G)
    {r : V} {childrenOf : V → List V} {bundleOf : V → V → List E}
    (htrav : IsValidTreeTraversal G r childrenOf bundleOf)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) {m : ℕ} (hm : HasVertexBinBound G w m) :
    let col := (alg3Run w childrenOf bundleOf r (Fintype.card V)).colorOf
    IsProperWeightedColoring G w col ∧ ∀ e : E, col e < 2 * m := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hempty : ∀ e : E, False := by
      intro e
      rcases G.exists_isLink e with ⟨a, b, hlink⟩
      rcases canPackInBins_iff.1 (hm.at_vertex a) with ⟨bin, hbin, _⟩
      have hlt := hbin e ((mem_incidentEdges G).2 ((G.inc_iff_exists_isLink).2 ⟨b, hlink⟩))
      omega
    refine ⟨(isProperWeightedColoring_iff G w _).2 fun v c ↦ ?_, fun e ↦ (hempty e).elim⟩
    have hf : (incidentEdges G v).filter
        (fun e ↦ (alg3Run w childrenOf bundleOf r (Fintype.card V)).colorOf e = c) = ∅ := by
      ext e; exact (hempty e).elim
    simp [hf]
  · have hm1 : 1 ≤ m := by omega
    exact treeBFSRun_spec hG htrav hw (fun _ ↦ (0 : Fin 1))
      (fun t ↦ by have := t.2; omega)
      (fun u col item _ hspl hprop hnd hsub ↦
        used_card_le_nextFit hm1 (hm.at_vertex u) col item _ hspl hprop hnd hsub hw)

/-- **Algorithm 4 correctness on a rooted multi-graph tree (sharp `+ 23` repair)**
(`main.tex:338-340`, `371-385`): for any finite loopless multi-graph tree `(G, r)` and any valid
child/parallel-edge ordering, Algorithm 4 (`alg4Run`) computes a proper weighted coloring using at
most `⌊(391 / 231) * m⌋ + 23` colors. -/
theorem theorem_treeBFS_harmonic12_repaired {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    {G : Combinatorics.Multigraph V E} (hG : IsMultigraphTree G)
    {r : V} {childrenOf : V → List V} {bundleOf : V → V → List E}
    (htrav : IsValidTreeTraversal G r childrenOf bundleOf)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) {m : ℕ} (hm : HasVertexBinBound G w m) :
    let col := (alg4Run w childrenOf bundleOf r (Fintype.card V)).colorOf
    IsProperWeightedColoring G w col ∧
      ∀ e : E, col e < Nat.floor ((391 : ℝ) / 231 * (m : ℝ)) + 23 := by
  classical
  exact treeBFSRun_spec hG htrav hw (fun e ↦ harmonicClass (w e))
    (fun t ↦ by have := t.2; omega)
    (fun u col item _ hspl hprop hnd hsub ↦
      used_card_le_harmonic12 (hm.at_vertex u) col item _ hspl hprop hnd hsub hw)

/-! ### Multi-component forest decomposition and Theorem 3 -/

private theorem multigraph_forest_of_tree_bound {V : Type u} {E : Type v} [Finite V] [Fintype E]
    {G : Combinatorics.Multigraph V E} (hG : IsMultigraphForest G)
    {w : E → ℝ} (hw : IsUnitEdgeWeight w) {m B : ℕ} (hm : HasVertexBinBound G w m)
    (htree : ∀ (VC : Type u) (EC : Type v) [Fintype VC] [Fintype EC]
      (GC : Combinatorics.Multigraph VC EC) (wC : EC → ℝ),
      IsMultigraphTree GC → IsUnitEdgeWeight wC → HasVertexBinBound GC wC m →
      ∃ colC : EC → ℕ, IsProperWeightedColoring GC wC colC ∧ ∀ e : EC, colC e < B) :
    ∃ col : E → ℕ, IsProperWeightedColoring G w col ∧ ∀ e : E, col e < B := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let T := G.toSimpleGraph
  let EC (C : T.ConnectedComponent) : Type v := { e : E // ∃ x ∈ C.supp, G.Inc e x }
  have hmem_both : ∀ (C : T.ConnectedComponent) (e : EC C) (a b : V),
      G.IsLink e.1 a b → a ∈ C.supp ∧ b ∈ C.supp := by
    intro C e a b hlink
    rcases e.2 with ⟨x, hxC, hinc⟩
    have hadj : T.Adj a b := (G.toSimpleGraph_adj).2
      ((G.adj_iff).2 ⟨hG.isLoopless.ne_of_isLink hlink, e.1, hlink.ends_eq⟩)
    have hxab : x = a ∨ x = b := by
      have hm := (G.inc_iff).1 hinc
      rw [hlink.ends_eq, Sym2.mem_iff] at hm
      exact hm
    rcases hxab with rfl | rfl
    · exact ⟨hxC, (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans hxC⟩
    · exact ⟨(SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hxC, hxC⟩
  let GC (C : T.ConnectedComponent) : Combinatorics.Multigraph C.supp (EC C) :=
    { ends := fun e ↦
        let h := G.exists_isLink e.1
        let a := h.choose
        let hb := h.choose_spec
        let b := hb.choose
        let hab := hmem_both C e a b hb.choose_spec
        s(⟨a, hab.1⟩, ⟨b, hab.2⟩) }
  have hGC_ends : ∀ (C : T.ConnectedComponent) (e : EC C),
      Sym2.map Subtype.val ((GC C).ends e) = G.ends e.1 := by
    intro C e
    exact ((G.exists_isLink e.1).choose_spec.choose_spec.ends_eq).symm
  have hGC_isLink : ∀ (C : T.ConnectedComponent) (e : EC C) (x y : C.supp),
      (GC C).IsLink e x y ↔ G.IsLink e.1 x.1 y.1 := by
    intro C e x y
    rw [Combinatorics.Multigraph.isLink_iff, Combinatorics.Multigraph.isLink_iff, ← hGC_ends C e]
    constructor
    · intro h; rw [h]; rfl
    · intro h
      exact Sym2.map.injective Subtype.val_injective (by simpa using h)
  have hGC_inc : ∀ (C : T.ConnectedComponent) (e : EC C) (x : C.supp),
      (GC C).Inc e x ↔ G.Inc e.1 x.1 := by
    intro C e x
    rw [Combinatorics.Multigraph.inc_iff_exists_isLink,
      Combinatorics.Multigraph.inc_iff_exists_isLink]
    constructor
    · rintro ⟨y, h⟩; exact ⟨y.1, (hGC_isLink C e x y).1 h⟩
    · rintro ⟨y, h⟩
      have hy := (hmem_both C e x.1 y h).2
      exact ⟨⟨y, hy⟩, (hGC_isLink C e x ⟨y, hy⟩).2 h⟩
  have hGC_tree : ∀ C : T.ConnectedComponent, IsMultigraphTree (GC C) := by
    intro C
    have hloop : (GC C).IsLoopless := by
      rw [Combinatorics.Multigraph.isLoopless_iff]
      intro e hdiag
      rw [← Combinatorics.Multigraph.isLoop_iff_isDiag,
        Combinatorics.Multigraph.isLoop_iff_exists] at hdiag
      rcases hdiag with ⟨x, hx⟩
      have hl : G.IsLink e.1 x.1 x.1 :=
        (hGC_isLink C e x x).1 ((Combinatorics.Multigraph.isLink_iff _).2 hx)
      exact hG.isLoopless.ne_of_isLink hl rfl
    have hadj_eq : (GC C).toSimpleGraph = T.induce C.supp := by
      ext x y
      simp only [Combinatorics.Multigraph.toSimpleGraph_adj, Combinatorics.Multigraph.adj_iff,
        SimpleGraph.induce_adj, T]
      constructor
      · rintro ⟨hne, e, he⟩
        have hl : G.IsLink e.1 x.1 y.1 :=
          (hGC_isLink C e x y).1 ((Combinatorics.Multigraph.isLink_iff _).2 he)
        exact ⟨fun h ↦ hne (Subtype.ext h), e.1, hl.ends_eq⟩
      · rintro ⟨hne, e, he⟩
        have hinc : G.Inc e x.1 := (G.inc_iff).2 (by rw [he]; exact Sym2.mem_mk_left _ _)
        let e' : EC C := ⟨e, x.1, x.2, hinc⟩
        refine ⟨fun h ↦ hne (congrArg Subtype.val h), e', ?_⟩
        exact ((Combinatorics.Multigraph.isLink_iff _).1
          ((hGC_isLink C e' x y).2 ((Combinatorics.Multigraph.isLink_iff _).2 he)))
    refine isMultigraphTree_iff.2 ⟨hloop, ?_⟩
    rw [hadj_eq]
    have : Nonempty C.supp := ⟨⟨C.nonempty_supp.some, C.nonempty_supp.some_mem⟩⟩
    refine ⟨?_, ?_⟩
    · refine ⟨fun x y ↦ ?_⟩
      have hreach : T.Reachable x.1 y.1 :=
        SimpleGraph.ConnectedComponent.exact (x.2.trans y.2.symm)
      rcases hreach with ⟨p⟩
      have hmem_p : ∀ z ∈ p.support, z ∈ C.supp := fun z hz ↦
        (SimpleGraph.ConnectedComponent.sound
          (p.takeUntil z hz).reachable.symm).trans x.2
      exact ⟨p.induce C.supp hmem_p⟩
    · intro x c hc
      have hc' : (c.map (SimpleGraph.Embedding.induce (G := T) C.supp).toHom).IsCycle :=
        hc.map (SimpleGraph.Embedding.induce (G := T) C.supp).injective
      exact hG.isAcyclic _ hc'
  have hGC_bin : ∀ C : T.ConnectedComponent,
      HasVertexBinBound (GC C) (fun e ↦ w e.1) m := by
    intro C
    refine HasVertexBinBound.of_forall fun x ↦ canPackInBins_iff.2 ?_
    rcases canPackInBins_iff.1 (hm.at_vertex x.1) with ⟨b, hb, hsum⟩
    refine ⟨fun e ↦ b e.1, fun e he ↦ hb e.1 ((mem_incidentEdges G).2
      ((hGC_inc C e x).1 ((mem_incidentEdges (GC C)).1 he))), fun c hc ↦ ?_⟩
    have hsub : ((incidentEdges (GC C) x).filter (fun e ↦ b e.1 = c)).image Subtype.val ⊆
        (incidentEdges G x.1).filter (fun e ↦ b e = c) := by
      intro e he
      rcases Finset.mem_image.1 he with ⟨e', he', rfl⟩
      rcases Finset.mem_filter.1 he' with ⟨hinc', hbe⟩
      exact Finset.mem_filter.2 ⟨(mem_incidentEdges G).2
        ((hGC_inc C e' x).1 ((mem_incidentEdges (GC C)).1 hinc')), hbe⟩
    rw [← Finset.sum_image (f := w) (g := Subtype.val)
      (fun a _ b _ h ↦ Subtype.ext h)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun e _ _ ↦ (hw.apply e).nonneg).trans (hsum c hc)
  have hex_col : ∀ C : T.ConnectedComponent,
      ∃ colC : EC C → ℕ, IsProperWeightedColoring (GC C) (fun e ↦ w e.1) colC ∧
        ∀ e : EC C, colC e < B := fun C ↦
    htree C.supp (EC C) (GC C) (fun e ↦ w e.1) (hGC_tree C)
      (IsUnitEdgeWeight.of_forall fun e ↦ hw.apply e.1) (hGC_bin C)
  choose colC hcolC_prop hcolC_lt using hex_col
  let compOf : E → T.ConnectedComponent := fun e ↦
    T.connectedComponentMk (G.exists_isLink e).choose
  have hinc_comp : ∀ (e : E) (v : V), G.Inc e v → compOf e = T.connectedComponentMk v := by
    intro e v hinc
    set a := (G.exists_isLink e).choose
    rcases (G.exists_isLink e).choose_spec with ⟨b, hlink⟩
    have hv : v = a ∨ v = b := by
      have hm := (G.inc_iff).1 hinc
      rw [hlink.ends_eq, Sym2.mem_iff] at hm
      exact hm
    rcases hv with rfl | rfl
    · rfl
    · have hadj : T.Adj a v := (G.toSimpleGraph_adj).2
        ((G.adj_iff).2 ⟨hG.isLoopless.ne_of_isLink hlink, e, hlink.ends_eq⟩)
      exact SimpleGraph.ConnectedComponent.sound hadj.reachable
  let mkEC : ∀ e : E, EC (compOf e) := fun e ↦
    ⟨e, (G.exists_isLink e).choose, rfl,
      (G.inc_iff_exists_isLink).2 ⟨_, (G.exists_isLink e).choose_spec.choose_spec⟩⟩
  let col : E → ℕ := fun e ↦ colC (compOf e) (mkEC e)
  refine ⟨col, (isProperWeightedColoring_iff G w col).2 fun v c ↦ ?_, fun e ↦ hcolC_lt _ _⟩
  let C := T.connectedComponentMk v
  have hvC : v ∈ C.supp := rfl
  have hfilt : (incidentEdges G v).filter (fun e ↦ col e = c) =
      ((incidentEdges (GC C) ⟨v, hvC⟩).filter (fun e ↦ colC C e = c)).image Subtype.val := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, mem_incidentEdges]
    constructor
    · rintro ⟨hinc, hcol⟩
      have hCeq : compOf e = C := hinc_comp e v hinc
      refine ⟨⟨e, v, hvC, hinc⟩, ⟨(hGC_inc C ⟨e, v, hvC, hinc⟩ ⟨v, hvC⟩).2 hinc, ?_⟩, rfl⟩
      have hcol' : colC (compOf e) (mkEC e) = c := hcol
      have hcast : ∀ (C₁ C₂ : T.ConnectedComponent) (h : C₁ = C₂)
          (e₁ : EC C₁) (e₂ : EC C₂), e₁.1 = e₂.1 → colC C₁ e₁ = colC C₂ e₂ := by
        rintro C₁ _ rfl e₁ e₂ hval
        exact congrArg (colC C₁) (Subtype.ext hval)
      exact (hcast (compOf e) C hCeq (mkEC e) ⟨e, v, hvC, hinc⟩ rfl).symm.trans hcol'
    · rintro ⟨e', ⟨hinc', hcol'⟩, rfl⟩
      have hinc : G.Inc e'.1 v := (hGC_inc C e' ⟨v, hvC⟩).1 hinc'
      have hCeq : compOf e'.1 = C := hinc_comp e'.1 v hinc
      refine ⟨hinc, ?_⟩
      have hcast : ∀ (C₁ C₂ : T.ConnectedComponent) (h : C₁ = C₂)
          (e₁ : EC C₁) (e₂ : EC C₂), e₁.1 = e₂.1 → colC C₁ e₁ = colC C₂ e₂ := by
        rintro C₁ _ rfl e₁ e₂ hval
        exact congrArg (colC C₁) (Subtype.ext hval)
      exact (hcast (compOf e'.1) C hCeq (mkEC e'.1) e' rfl).trans hcol'
  rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
  exact (isProperWeightedColoring_iff (GC C) (fun e ↦ w e.1) (colC C)).1 (hcolC_prop C) ⟨v, hvC⟩ c

/-- **Theorem 3 (NEXT-FIT)** (`main.tex:338-340`, `353-368`): every finite loopless multi-graph
tree (or forest) `G` with unit edge weights and vertex bin bound `m` admits a proper weighted
coloring using at most `2 * m` colors (computed componentwise by Algorithm 3). -/
theorem theorem_offline_multigraphTree_nextFit {V : Type u} {E : Type v}
    [Finite V] [Fintype E] {G : Combinatorics.Multigraph V E}
    (hG : IsMultigraphForest G) {w : E → ℝ} (hw : IsUnitEdgeWeight w)
    {m : ℕ} (hm : HasVertexBinBound G w m) :
    ∃ col : E → ℕ, IsProperWeightedColoring G w col ∧ ∀ e : E, col e < 2 * m := by
  refine multigraph_forest_of_tree_bound hG hw hm ?_
  intro VC EC _ _ GC wC hGC hwC hmC
  obtain ⟨r⟩ := hGC.isTree.connected.nonempty
  rcases exists_validTreeTraversal GC r with ⟨ch, bd, htrav⟩
  exact ⟨_, theorem_treeBFS_nextFit hGC htrav hwC hmC⟩

/-- **Theorem 3 (HARMONIC₁₂ — sharp `+ 23` repair)** (`main.tex:338-340`, `371-385`): every finite
loopless multi-graph tree (or forest) `G` with unit edge weights and vertex bin bound `m` admits a
proper weighted coloring using at most `⌊(391 / 231) * m⌋ + 23` colors (computed componentwise by
Algorithm 4). -/
theorem theorem_offline_multigraphTree_harmonic12_repaired {V : Type u} {E : Type v}
    [Finite V] [Fintype E] {G : Combinatorics.Multigraph V E}
    (hG : IsMultigraphForest G) {w : E → ℝ} (hw : IsUnitEdgeWeight w)
    {m : ℕ} (hm : HasVertexBinBound G w m) :
    ∃ col : E → ℕ, IsProperWeightedColoring G w col ∧
      ∀ e : E, col e < Nat.floor ((391 : ℝ) / 231 * (m : ℝ)) + 23 := by
  refine multigraph_forest_of_tree_bound hG hw hm ?_
  intro VC EC _ _ GC wC hGC hwC hmC
  obtain ⟨r⟩ := hGC.isTree.connected.nonempty
  rcases exists_validTreeTraversal GC r with ⟨ch, bd, htrav⟩
  exact ⟨_, theorem_treeBFS_harmonic12_repaired hGC htrav hwC hmC⟩

/-- Decimal `1.693 * m + 23` corollary of Theorem 3 (HARMONIC₁₂ sharp repair). -/
theorem theorem_offline_multigraphTree_harmonic12_decimal {V : Type u} {E : Type v}
    [Finite V] [Fintype E] {G : Combinatorics.Multigraph V E}
    (hG : IsMultigraphForest G) {w : E → ℝ} (hw : IsUnitEdgeWeight w)
    {m : ℕ} (hm : HasVertexBinBound G w m) :
    ∃ col : E → ℕ, IsProperWeightedColoring G w col ∧
      ∀ e : E, ((col e : ℕ) : ℝ) + 1 ≤ (1693 : ℝ) / 1000 * (m : ℝ) + 23 := by
  rcases theorem_offline_multigraphTree_harmonic12_repaired hG hw hm with ⟨col, hprop, hlt⟩
  refine ⟨col, hprop, fun e ↦ ?_⟩
  have h1 : col e + 1 ≤ Nat.floor ((391 : ℝ) / 231 * (m : ℝ)) + 23 := hlt e
  have h2 : ((col e + 1 : ℕ) : ℝ) ≤ ((Nat.floor ((391 : ℝ) / 231 * (m : ℝ)) + 23 : ℕ) : ℝ) :=
    Nat.cast_le.2 h1
  have h3 : (Nat.floor ((391 : ℝ) / 231 * (m : ℝ)) : ℝ) ≤ (391 : ℝ) / 231 * (m : ℝ) :=
    Nat.floor_le (by positivity)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  push_cast at h2
  linarith

/-- Large-`m` corollary of Theorem 3 (HARMONIC₁₂): for every `m ≥ 30615`, the paper's stated bound
`1.693 * m + 12` holds unconditionally because `(1.693 - 391 / 231) * m ≥ 11`. -/
theorem theorem_offline_multigraphTree_harmonic12_large_m {V : Type u} {E : Type v}
    [Finite V] [Fintype E] {G : Combinatorics.Multigraph V E}
    (hG : IsMultigraphForest G) {w : E → ℝ} (hw : IsUnitEdgeWeight w)
    {m : ℕ} (hm : HasVertexBinBound G w m) (hlarge : 30615 ≤ m) :
    ∃ col : E → ℕ, IsProperWeightedColoring G w col ∧
      ∀ e : E, ((col e : ℕ) : ℝ) + 1 ≤ (1693 : ℝ) / 1000 * (m : ℝ) + 12 := by
  rcases theorem_offline_multigraphTree_harmonic12_repaired hG hw hm with ⟨col, hprop, hlt⟩
  refine ⟨col, hprop, fun e ↦ ?_⟩
  have h1 : col e + 1 ≤ Nat.floor ((391 : ℝ) / 231 * (m : ℝ)) + 23 := hlt e
  have h2 : ((col e + 1 : ℕ) : ℝ) ≤ ((Nat.floor ((391 : ℝ) / 231 * (m : ℝ)) + 23 : ℕ) : ℝ) :=
    Nat.cast_le.2 h1
  have h3 : (Nat.floor ((391 : ℝ) / 231 * (m : ℝ)) : ℝ) ≤ (391 : ℝ) / 231 * (m : ℝ) :=
    Nat.floor_le (by positivity)
  have hlarge' : (30615 : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hlarge
  push_cast at h2
  linarith

end Papers.arxiv_2012_15056
