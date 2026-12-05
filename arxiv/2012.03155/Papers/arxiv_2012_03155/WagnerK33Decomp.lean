module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aires, "Saturation Numbers for Minors",
   arXiv:2012.03155v1, https://arxiv.org/abs/2012.03155v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03155.Basic

import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Papers.arxiv_2012_03155.WagnerK33K5Top
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Wagner's 1937 3-Connected $K_{3,3}$-Minor-Free Theorem

This module proves Wagner's 1937 characterization of finite `3`-vertex-connected
$K_{3,3}$-minor-free graphs (`isWagnerPlanar_or_iso_completeGraph_fin5`): every such graph is
either Wagner-planar or isomorphic to $K_5$, completely under standard Lean axioms.
-/

namespace Papers.arxiv_2012_03155

open SimpleGraph

public section

variable {V : Type*}

/-! ### 1. Path and Minor-Model Helpers -/

private lemma connected_union_of_inter {G : SimpleGraph V} {A B : Set V}
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    (hAB : (A ∩ B).Nonempty) :
    (G.induce (A ∪ B)).Connected := by
  obtain ⟨z, hzA, hzB⟩ := hAB
  have hne : Nonempty ↥(A ∪ B) := ⟨⟨z, Or.inl hzA⟩⟩
  have hliftA : ∀ {x y : A}, (G.induce A).Reachable x y →
      (G.induce (A ∪ B)).Reachable ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩ := by
    intro x y hr; obtain ⟨p⟩ := hr
    induction p with
    | nil => exact .refl _
    | @cons a b _ hab _ ih =>
      have hstep : (G.induce (A ∪ B)).Adj ⟨a.1, Or.inl a.2⟩ ⟨b.1, Or.inl b.2⟩ := hab
      exact hstep.reachable.trans ih
  have hliftB : ∀ {x y : B}, (G.induce B).Reachable x y →
      (G.induce (A ∪ B)).Reachable ⟨x.1, Or.inr x.2⟩ ⟨y.1, Or.inr y.2⟩ := by
    intro x y hr; obtain ⟨p⟩ := hr
    induction p with
    | nil => exact .refl _
    | @cons a b _ hab _ ih =>
      have hstep : (G.induce (A ∪ B)).Adj ⟨a.1, Or.inr a.2⟩ ⟨b.1, Or.inr b.2⟩ := hab
      exact hstep.reachable.trans ih
  have htoz : ∀ x : ↥(A ∪ B), (G.induce (A ∪ B)).Reachable x ⟨z, Or.inl hzA⟩ := by
    rintro ⟨x, hxA | hxB⟩
    · exact hliftA (hA ⟨x, hxA⟩ ⟨z, hzA⟩)
    · exact hliftB (hB ⟨x, hxB⟩ ⟨z, hzB⟩)
  exact ⟨fun x y ↦ (htoz x).trans (htoz y).symm⟩

private lemma connected_union_of_adj {G : SimpleGraph V} {A B : Set V}
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) :
    (G.induce (A ∪ B)).Connected := by
  have hne : Nonempty ↥(A ∪ B) := ⟨⟨a, Or.inl ha⟩⟩
  have hliftA : ∀ {x y : A}, (G.induce A).Reachable x y →
      (G.induce (A ∪ B)).Reachable ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩ := by
    intro x y hr; obtain ⟨p⟩ := hr
    induction p with
    | nil => exact .refl _
    | @cons p₁ p₂ _ h12 _ ih =>
      have hstep : (G.induce (A ∪ B)).Adj ⟨p₁.1, Or.inl p₁.2⟩ ⟨p₂.1, Or.inl p₂.2⟩ := h12
      exact hstep.reachable.trans ih
  have hliftB : ∀ {x y : B}, (G.induce B).Reachable x y →
      (G.induce (A ∪ B)).Reachable ⟨x.1, Or.inr x.2⟩ ⟨y.1, Or.inr y.2⟩ := by
    intro x y hr; obtain ⟨p⟩ := hr
    induction p with
    | nil => exact .refl _
    | @cons p₁ p₂ _ h12 _ ih =>
      have hstep : (G.induce (A ∪ B)).Adj ⟨p₁.1, Or.inr p₁.2⟩ ⟨p₂.1, Or.inr p₂.2⟩ := h12
      exact hstep.reachable.trans ih
  have hbridge : (G.induce (A ∪ B)).Adj ⟨a, Or.inl ha⟩ ⟨b, Or.inr hb⟩ := hab
  have htoa : ∀ x : ↥(A ∪ B), (G.induce (A ∪ B)).Reachable x ⟨a, Or.inl ha⟩ := by
    rintro ⟨x, hxA | hxB⟩
    · exact hliftA (hA ⟨x, hxA⟩ ⟨a, ha⟩)
    · exact (hliftB (hB ⟨x, hxB⟩ ⟨b, hb⟩)).trans hbridge.symm.reachable
  exact ⟨fun x y ↦ (htoa x).trans (htoa y).symm⟩

private lemma connected_singleton {G : SimpleGraph V} (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  have _ : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  have h : a = b := Subtype.ext (a.2.trans b.2.symm)
  rw [h]

private lemma isPath_eq_nil_of_eq {G : SimpleGraph V} {a : V} {q : G.Walk a a}
    (hq : q.IsPath) : q = Walk.nil := by
  cases q with
  | nil => rfl
  | cons _ r => exact ((List.nodup_cons.mp hq.support_nodup).1 r.end_mem_support).elim

private lemma walk_adj_of_support_subset {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) (h : ∀ x ∈ p.support, x = u ∨ x = v) : G.Adj u v := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ h1 q =>
    rcases h w (List.mem_cons_of_mem u q.start_mem_support) with hwa | hwb
    · exact (h1.ne.symm hwa).elim
    · exact hwb ▸ h1

private lemma walk_cons_of_isPath_ne {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) (hp : p.IsPath) (hne : u ≠ v) :
    ∃ (w : W), H.Adj u w ∧ ∃ q : H.Walk w v, u ∉ q.support := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ h1 q =>
    exact ⟨w, h1, q, (List.nodup_cons.mp hp.support_nodup).1⟩

private lemma connected_support_diff_end {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hne : u ≠ v) :
    (G.induce {z : V | z ∈ p.support ∧ z ≠ v}).Connected := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons a b c hab q ih =>
    have hq : q.IsPath := hp.of_cons
    by_cases hbc : b = c
    · subst hbc
      have hqnil : q = Walk.nil := isPath_eq_nil_of_eq hq
      subst hqnil
      have hset : {z : V | z ∈ (Walk.cons hab Walk.nil).support ∧ z ≠ b} = {a} := by
        ext z
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
          Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨h, hne'⟩ ↦ h.resolve_right hne', fun hz ↦ ⟨Or.inl hz, hz ▸ hne⟩⟩
      rw [hset]
      exact connected_singleton a
    · have hset : {z : V | z ∈ (Walk.cons hab q).support ∧ z ≠ c} =
          {a} ∪ {z : V | z ∈ q.support ∧ z ≠ c} := by
        ext z
        simp only [Walk.support_cons, List.mem_cons, Set.mem_ofPred_eq, Set.mem_union,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨h, hzc⟩ ↦ h.elim Or.inl fun hz ↦ Or.inr ⟨hz, hzc⟩,
          fun h ↦ h.elim (fun ha ↦ ⟨Or.inl ha, ha ▸ hne⟩) fun ⟨hz, hzc⟩ ↦ ⟨Or.inr hz, hzc⟩⟩
      rw [hset]
      exact connected_union_of_adj (connected_singleton a) (ih hq hbc)
        rfl ⟨q.start_mem_support, hbc⟩ hab

private lemma exists_adj_end_of_path {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hne : u ≠ v) :
    ∃ z ∈ p.support, z ≠ v ∧ G.Adj z v := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons a b c hab q ih =>
    by_cases hbc : b = c
    · subst hbc; exact ⟨a, Walk.start_mem_support _, hne, hab⟩
    · obtain ⟨z, hz, hzc, hzv⟩ := ih hp.of_cons hbc
      exact ⟨z, List.mem_cons_of_mem a hz, hzc, hzv⟩

private lemma connected_pathInt {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hne : ∃ x ∈ p.support, x ≠ u ∧ x ≠ v) :
    (G.induce {z : V | z ∈ p.support ∧ z ≠ u ∧ z ≠ v}).Connected := by
  cases p with
  | nil =>
    obtain ⟨x, hx, hxu, _⟩ := hne
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact (hxu hx).elim
  | @cons _ b _ hab q =>
    have hq : q.IsPath := hp.of_cons
    have ha_not : u ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    have hbc : b ≠ v := by
      intro heq; subst heq
      have hqnil : q = Walk.nil := isPath_eq_nil_of_eq hq
      subst hqnil
      obtain ⟨x, hx, hxa, hxb⟩ := hne
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      exact hx.elim hxa hxb
    have hset : {z : V | z ∈ (Walk.cons hab q).support ∧ z ≠ u ∧ z ≠ v} =
        {z : V | z ∈ q.support ∧ z ≠ v} := by
      ext z
      simp only [Walk.support_cons, List.mem_cons, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h, hza, hzc⟩ ↦ ⟨h.resolve_left hza, hzc⟩,
        fun ⟨hz, hzc⟩ ↦ ⟨Or.inr hz, fun h ↦ ha_not (h ▸ hz), hzc⟩⟩
    rw [hset]
    exact connected_support_diff_end q hq hbc

private lemma exists_adj_start_pathInt {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hne : ∃ x ∈ p.support, x ≠ u ∧ x ≠ v) :
    ∃ z ∈ p.support, z ≠ u ∧ z ≠ v ∧ G.Adj u z := by
  cases p with
  | nil =>
    obtain ⟨x, hx, hxu, _⟩ := hne
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact (hxu hx).elim
  | @cons _ b _ hab q =>
    have hbc : b ≠ v := by
      intro heq; subst heq
      have hqnil : q = Walk.nil := isPath_eq_nil_of_eq hp.of_cons
      subst hqnil
      obtain ⟨x, hx, hxa, hxb⟩ := hne
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      exact hx.elim hxa hxb
    exact ⟨b, List.mem_cons_of_mem u q.start_mem_support, hab.ne.symm, hbc, hab⟩

private lemma exists_adj_end_pathInt {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hne : ∃ x ∈ p.support, x ≠ u ∧ x ≠ v) :
    ∃ z ∈ p.support, z ≠ u ∧ z ≠ v ∧ G.Adj z v := by
  have hne' : ∃ x ∈ p.reverse.support, x ≠ v ∧ x ≠ u := by
    obtain ⟨x, hx, hxu, hxv⟩ := hne
    exact ⟨x, by simpa [Walk.support_reverse] using hx, hxv, hxu⟩
  obtain ⟨z, hz, hzv, hzu, hzv_adj⟩ := exists_adj_start_pathInt p.reverse hp.reverse hne'
  exact ⟨z, by simpa [Walk.support_reverse] using hz, hzu, hzv, hzv_adj.symm⟩

private lemma isMinor_k33_of_parts {G : SimpleGraph V}
    (L R : Fin 3 → Set V)
    (hLne : ∀ i, (L i).Nonempty) (hRne : ∀ j, (R j).Nonempty)
    (hLconn : ∀ i, (G.induce (L i)).Connected) (hRconn : ∀ j, (G.induce (R j)).Connected)
    (hLdisj : Pairwise fun i j ↦ Disjoint (L i) (L j))
    (hRdisj : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (hLRdisj : ∀ i j, Disjoint (L i) (R j))
    (hLR : ∀ i j, ∃ x ∈ L i, ∃ y ∈ R j, G.Adj x y) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  refine (isMinor_iff _ _).mpr ⟨Sum.elim L R, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (i | j)
    · exact hLne i
    · exact hRne j
  · rintro (i | j)
    · exact hLconn i
    · exact hRconn j
  · rintro (i₁ | j₁) (i₂ | j₂) hne
    · exact hLdisj fun h ↦ hne (congrArg Sum.inl h)
    · exact hLRdisj i₁ j₂
    · exact (hLRdisj i₂ j₁).symm
    · exact hRdisj fun h ↦ hne (congrArg Sum.inr h)
  · rintro (i₁ | j₁) (i₂ | j₂) hadj
    · simp at hadj
    · exact hLR i₁ j₂
    · obtain ⟨x, hx, y, hy, hxy⟩ := hLR i₂ j₁; exact ⟨y, hy, x, hx, hxy.symm⟩
    · simp at hadj

private lemma exists_fin5_three_compl {a b : Fin 5} (hab : a ≠ b) :
    ∃ c d e : Fin 5,
      a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide

private lemma exists_fin5_two_compl {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d e : Fin 5,
      a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact (hab rfl).elim | exact (hac rfl).elim | exact (hbc rfl).elim | decide

private lemma sym2_ne_of_ne {u₁ v₁ u₂ v₂ : Fin 5}
    (h1 : u₁ ≠ u₂ ∨ v₁ ≠ v₂) (h2 : u₁ ≠ v₂ ∨ v₁ ≠ u₂) : s(u₁, v₁) ≠ s(u₂, v₂) := by
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  · exact h2.elim (fun h ↦ h rfl) (fun h ↦ h rfl)

/-! ### 2. Wagner's 1937 3-Connected $K_{3,3}$-Minor-Free Theorem -/

/-- No edge-path of a $K_5$ topological minor model inside a `3`-connected $K_{3,3}$-minor-free
graph can have an internal vertex. -/
private lemma k5_topMinor_no_internal [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3)
    (hnot33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G)
    {f : Fin 5 → V} (hf : Function.Injective f)
    (P : ∀ ⦃u v : Fin 5⦄, (completeGraph (Fin 5)).Adj u v → G.Walk (f u) (f v))
    (hsym : ∀ ⦃u v : Fin 5⦄ (h : (completeGraph (Fin 5)).Adj u v), P h.symm = (P h).reverse)
    (hpath : ∀ ⦃u v : Fin 5⦄ (h : (completeGraph (Fin 5)).Adj u v), (P h).IsPath)
    (havoid : ∀ ⦃u v : Fin 5⦄ (h : (completeGraph (Fin 5)).Adj u v) (w : Fin 5),
      f w ∈ (P h).support → w = u ∨ w = v)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : Fin 5⦄
      (h₁ : (completeGraph (Fin 5)).Adj u₁ v₁) (h₂ : (completeGraph (Fin 5)).Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂))
    {a b : Fin 5} (hab : a ≠ b) :
    ∀ x ∈ (P hab).support, x = f a ∨ x = f b := by
  classical
  by_contra h
  push Not at h
  obtain ⟨x₀, hx₀_mem, hx₀_a, hx₀_b⟩ := h
  let S₁ : Set V := {z : V | z ∈ (P hab).support ∧ z ≠ f a ∧ z ≠ f b}
  let S₂ : Set V := {z : V | z ≠ f a ∧ z ≠ f b ∧
    ∃ (i j : Fin 5) (hij : i ≠ j), s(i, j) ≠ s(a, b) ∧ z ∈ (P hij).support}
  have hS₁_ne : S₁.Nonempty := ⟨x₀, hx₀_mem, hx₀_a, hx₀_b⟩
  obtain ⟨c₀, d₀, _, hac₀, _, _, hbc₀, _, _, hc₀d₀, _, _⟩ := exists_fin5_three_compl hab
  have hS₂_ne : S₂.Nonempty :=
    ⟨f c₀, fun h ↦ hac₀ (hf h.symm), fun h ↦ hbc₀ (hf h.symm), c₀, d₀, hc₀d₀,
      sym2_ne_of_ne (Or.inl hac₀.symm) (Or.inl hbc₀.symm), (P hc₀d₀).start_mem_support⟩
  let F : Set V := ({f a, f b} : Set V)ᶜ
  have hF_conn : (G.induce F).Connected := by
    let _ := Fintype.ofFinite V
    exact (isVertexConnected_three_iff_pair G).mp h3 |>.2 (f a) (f b)
  have hS₁_sub : S₁ ⊆ F := fun z hz hmem ↦ hmem.elim hz.2.1 hz.2.2
  have hS₂_sub : S₂ ⊆ F := fun z hz hmem ↦ hmem.elim hz.1 hz.2.1
  have hS₁_S₂_disj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro z ⟨hz1, hza, hzb⟩ ⟨_, _, i, j, hij, hne_e, hz2⟩
    exact ((hdisj hab hij hne_e.symm z hz1 hz2).1).elim hza hzb
  have hex_len : ∃ n : ℕ, ∃ (u w : F) (q : (G.induce F).Walk u w),
      u.1 ∈ S₁ ∧ w.1 ∈ S₂ ∧ q.length = n := by
    obtain ⟨u₀, hu₀⟩ := hS₁_ne; obtain ⟨w₀, hw₀⟩ := hS₂_ne
    obtain ⟨q₀⟩ := hF_conn ⟨u₀, hS₁_sub hu₀⟩ ⟨w₀, hS₂_sub hw₀⟩
    exact ⟨q₀.length, ⟨u₀, hS₁_sub hu₀⟩, ⟨w₀, hS₂_sub hw₀⟩, q₀, hu₀, hw₀, rfl⟩
  set n₀ := Nat.find hex_len
  obtain ⟨uF, wF, qF₀, huS₁, hwS₂, hqlen₀⟩ := Nat.find_spec hex_len
  have hqmin : ∀ (u' w' : F) (q' : (G.induce F).Walk u' w'),
      u'.1 ∈ S₁ → w'.1 ∈ S₂ → n₀ ≤ q'.length := fun u' w' q' hu' hw' ↦
    Nat.find_min' hex_len ⟨u', w', q', hu', hw', rfl⟩
  let qF : (G.induce F).Walk uF wF := qF₀.bypass
  have hqF_path : qF.IsPath := qF₀.bypass_isPath
  have hqlen : qF.length = n₀ := by
    have hle : qF.length ≤ n₀ := by
      dsimp only [n₀]; rw [← hqlen₀]; exact qF₀.length_bypass_le_length
    have hge : n₀ ≤ qF.length := hqmin uF wF qF huS₁ hwS₂
    omega
  let Q := qF.map (Embedding.induce F).toHom
  have hQ_path : Q.IsPath := hqF_path.map Subtype.val_injective
  have hQ_subF : ∀ z ∈ Q.support, z ∈ F := fun z hz ↦ by
    dsimp only [Q] at hz
    rw [Walk.support_map] at hz; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz; exact x.2
  have huw_ne : uF.1 ≠ wF.1 := fun h ↦ Set.disjoint_left.mp hS₁_S₂_disj huS₁ (h ▸ hwS₂)
  have hQ_int_not_S₁ : ∀ z ∈ Q.support, z ≠ uF.1 → z ∉ S₁ := by
    intro z hz hzu hzS₁
    dsimp only [Q] at hz
    rw [Walk.support_map] at hz; obtain ⟨zF, hzF_mem, rfl⟩ := List.mem_map.mp hz
    have htake_pos : 0 < (qF.takeUntil zF hzF_mem).length := by
      cases ht : qF.takeUntil zF hzF_mem with
      | nil => exact (hzu rfl).elim
      | cons _ _ => simp
    have hsum := congrArg Walk.length (Walk.take_spec qF hzF_mem)
    rw [Walk.length_append] at hsum
    have hdrop_min := hqmin zF wF (qF.dropUntil zF hzF_mem) hzS₁ hwS₂
    omega
  have hQ_int_not_S₂ : ∀ z ∈ Q.support, z ≠ wF.1 → z ∉ S₂ := by
    intro z hz hzw hzS₂
    dsimp only [Q] at hz
    rw [Walk.support_map] at hz; obtain ⟨zF, hzF_mem, rfl⟩ := List.mem_map.mp hz
    have hdrop_pos : 0 < (qF.dropUntil zF hzF_mem).length := by
      cases hd : qF.dropUntil zF hzF_mem with
      | nil => exact (hzw rfl).elim
      | cons _ _ => simp
    have hsum := congrArg Walk.length (Walk.take_spec qF hzF_mem)
    rw [Walk.length_append] at hsum
    have htake_min := hqmin uF zF (qF.takeUntil zF hzF_mem) huS₁ hzS₂
    omega
  have hQ_avoid_P : ∀ z ∈ Q.support, z ≠ uF.1 → z ≠ wF.1 →
      ∀ (i j : Fin 5) (hij : i ≠ j), z ∉ (P hij).support := by
    intro z hz hzu hzw i j hij hzP
    have hzF := hQ_subF z hz
    have hza : z ≠ f a := fun h ↦ hzF (Or.inl h)
    have hzb : z ≠ f b := fun h ↦ hzF (Or.inr h)
    by_cases he : s(i, j) = s(a, b)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hQ_int_not_S₁ z hz hzu ⟨hzP, hza, hzb⟩
      · have hzP' : z ∈ (P hab).support := by
          rw [hsym hab, Walk.support_reverse] at hzP; exact List.mem_reverse.mp hzP
        exact hQ_int_not_S₁ z hz hzu ⟨hzP', hza, hzb⟩
    · exact hQ_int_not_S₂ z hz hzw ⟨hza, hzb, i, j, hij, he, hzP⟩
  have hQ_avoid_f : ∀ z ∈ Q.support, z ≠ wF.1 → ∀ k : Fin 5, z ≠ f k := by
    intro z hz hzw k hzk; subst hzk
    have hzF := hQ_subF (f k) hz
    have hka : k ≠ a := fun h ↦ hzF (Or.inl (congrArg f h))
    have hkb : k ≠ b := fun h ↦ hzF (Or.inr (congrArg f h))
    exact hQ_int_not_S₂ (f k) hz hzw
      ⟨fun h ↦ hka (hf h), fun h ↦ hkb (hf h), k, a, hka,
        sym2_ne_of_ne (Or.inl hka) (Or.inl hkb), (P hka).start_mem_support⟩
  let Q₀ : Set V := {z : V | z ∈ Q.support ∧ z ≠ wF.1}
  let L₀ : Set V := S₁ ∪ Q₀
  have hL₀_conn : (G.induce L₀).Connected :=
    connected_union_of_inter (connected_pathInt (P hab) (hpath hab) ⟨x₀, hx₀_mem, hx₀_a, hx₀_b⟩)
      (connected_support_diff_end Q hQ_path huw_ne)
      ⟨uF.1, huS₁, Q.start_mem_support, huw_ne⟩
  have hL₀_adj_a : ∃ z ∈ L₀, G.Adj z (f a) := by
    obtain ⟨z, hz, hza, hzb, hadj⟩ :=
      exists_adj_start_pathInt (P hab) (hpath hab) ⟨x₀, hx₀_mem, hx₀_a, hx₀_b⟩
    exact ⟨z, Or.inl ⟨hz, hza, hzb⟩, hadj.symm⟩
  have hL₀_adj_b : ∃ z ∈ L₀, G.Adj z (f b) := by
    obtain ⟨z, hz, hza, hzb, hadj⟩ :=
      exists_adj_end_pathInt (P hab) (hpath hab) ⟨x₀, hx₀_mem, hx₀_a, hx₀_b⟩
    exact ⟨z, Or.inl ⟨hz, hza, hzb⟩, hadj⟩
  have hL₀_adj_w : ∃ z ∈ L₀, G.Adj z wF.1 := by
    obtain ⟨z, hz, hzw, hadj⟩ := exists_adj_end_of_path Q hQ_path huw_ne
    exact ⟨z, Or.inr ⟨hz, hzw⟩, hadj⟩
  let half : ∀ {i j : Fin 5}, i ≠ j → Set V :=
    fun {_ j} hij ↦ {z : V | z ∈ (P hij).support ∧ z ≠ f j}
  have hhalf_conn : ∀ {i j : Fin 5} (hij : i ≠ j), (G.induce (half hij)).Connected := fun hij ↦
    connected_support_diff_end (P hij) (hpath hij) fun h ↦ hij (hf h)
  have hhalf_start : ∀ {i j : Fin 5} (hij : i ≠ j), f i ∈ half hij := fun hij ↦
    ⟨(P hij).start_mem_support, fun h ↦ hij (hf h)⟩
  have hhalf_adj : ∀ {i j : Fin 5} (hij : i ≠ j), ∃ z ∈ half hij, G.Adj z (f j) := fun hij ↦ by
    obtain ⟨z, hz, hzj, hadj⟩ := exists_adj_end_of_path (P hij) (hpath hij) fun h ↦ hij (hf h)
    exact ⟨z, ⟨hz, hzj⟩, hadj⟩
  have hhalf_disj : ∀ {i₁ j₁ i₂ j₂ : Fin 5} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂),
      s(i₁, j₁) ≠ s(i₂, j₂) → i₁ ≠ i₂ → Disjoint (half h₁) (half h₂) := by
    intro i₁ j₁ i₂ j₂ h₁ h₂ hne_e hi
    rw [Set.disjoint_left]
    rintro z ⟨hz1, hzj1⟩ ⟨hz2, hzj2⟩
    have ⟨hd1, hd2⟩ := hdisj h₁ h₂ hne_e z hz1 hz2
    exact hi (hf ((hd1.resolve_right hzj1).symm.trans (hd2.resolve_right hzj2)))
  have hL₀_disj_half : ∀ {i j : Fin 5} (hij : i ≠ j),
      s(i, j) ≠ s(a, b) → Disjoint L₀ (half hij) := by
    intro i j hij hne_e
    rw [Set.disjoint_left]
    rintro z (⟨hz1, hza, hzb⟩ | ⟨hzQ, hzw⟩) ⟨hz2, _⟩
    · exact ((hdisj hab hij hne_e.symm z hz1 hz2).1).elim hza hzb
    · by_cases hzu : z = uF.1
      · subst hzu; exact ((hdisj hab hij hne_e.symm uF.1 huS₁.1 hz2).1).elim huS₁.2.1 huS₁.2.2
      · exact hQ_avoid_P z hzQ hzu hzw i j hij hz2
  have hL₀_disj_singleton : ∀ k : Fin 5, Disjoint L₀ ({f k} : Set V) := by
    intro k; rw [Set.disjoint_singleton_right]
    rintro (⟨hz1, hza, hzb⟩ | ⟨hzQ, hzw⟩)
    · exact (havoid hab k hz1).elim (fun h ↦ hza (congrArg f h)) (fun h ↦ hzb (congrArg f h))
    · exact hQ_avoid_f (f k) hzQ hzw k rfl
  have hdisj_half_s : ∀ {u v k : Fin 5} (huv : u ≠ v),
      k ≠ u → Disjoint (half huv) ({f k} : Set V) := by
    intro u v k huv hku; rw [Set.disjoint_singleton_right]
    rintro ⟨hz, hzv⟩
    exact (havoid huv k hz).elim hku fun h ↦ hzv (congrArg f h)
  -- Case 1: `wF.1` lies on `half (c → x)` where `{x, y} = {a, b}` and `c ∉ {a, b}`.
  have hcase_meet : ∀ (x y c : Fin 5) (hxy : x ≠ y) (hxc : x ≠ c) (hyc : y ≠ c),
      s(x, y) = s(a, b) → wF.1 ∈ half hxc.symm → False := by
    intro x y c hxy hxc hyc hxy_eq hwhalf
    obtain ⟨d, e, hxd, hxe, hyd, hye, hcd, hce, hde⟩ := exists_fin5_two_compl hxy hxc hyc
    have hL₀_x : ∃ z ∈ L₀, G.Adj z (f x) := by
      rw [Sym2.eq_iff] at hxy_eq
      exact hxy_eq.elim (fun ⟨h1, _⟩ ↦ h1 ▸ hL₀_adj_a) (fun ⟨h1, _⟩ ↦ h1 ▸ hL₀_adj_b)
    have hL₀_y : ∃ z ∈ L₀, G.Adj z (f y) := by
      rw [Sym2.eq_iff] at hxy_eq
      exact hxy_eq.elim (fun ⟨_, h2⟩ ↦ h2 ▸ hL₀_adj_b) (fun ⟨_, h2⟩ ↦ h2 ▸ hL₀_adj_a)
    have hne_s : ∀ {u v : Fin 5}, (u ≠ x ∨ v ≠ y) → (u ≠ y ∨ v ≠ x) → s(u, v) ≠ s(a, b) :=
      fun h1 h2 ↦ hxy_eq ▸ sym2_ne_of_ne h1 h2
    let L₁ : Set V := half hxd.symm ∪ half hyd.symm ∪ half hcd.symm
    let L₂ : Set V := half hxe.symm ∪ half hye.symm ∪ half hce.symm
    let R₂ : Set V := half hxc.symm
    have hL₁_conn : (G.induce L₁).Connected :=
      connected_union_of_inter
        (connected_union_of_inter (hhalf_conn hxd.symm) (hhalf_conn hyd.symm)
          ⟨f d, hhalf_start hxd.symm, hhalf_start hyd.symm⟩)
        (hhalf_conn hcd.symm) ⟨f d, Or.inl (hhalf_start hxd.symm), hhalf_start hcd.symm⟩
    have hL₂_conn : (G.induce L₂).Connected :=
      connected_union_of_inter
        (connected_union_of_inter (hhalf_conn hxe.symm) (hhalf_conn hye.symm)
          ⟨f e, hhalf_start hxe.symm, hhalf_start hye.symm⟩)
        (hhalf_conn hce.symm) ⟨f e, Or.inl (hhalf_start hxe.symm), hhalf_start hce.symm⟩
    apply hnot33
    let Lf : Fin 3 → Set V := fun | 0 => L₀ | 1 => L₁ | 2 => L₂
    let Rf : Fin 3 → Set V := fun | 0 => {f x} | 1 => {f y} | 2 => R₂
    refine isMinor_k33_of_parts Lf Rf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro r; fin_cases r
      · exact ⟨uF.1, Or.inl huS₁⟩
      · exact ⟨f d, Or.inl (Or.inl (hhalf_start hxd.symm))⟩
      · exact ⟨f e, Or.inl (Or.inl (hhalf_start hxe.symm))⟩
    · intro r; fin_cases r
      · exact ⟨f x, rfl⟩
      · exact ⟨f y, rfl⟩
      · exact ⟨f c, hhalf_start hxc.symm⟩
    · intro r; fin_cases r
      · exact hL₀_conn
      · exact hL₁_conn
      · exact hL₂_conn
    · intro r; fin_cases r
      · exact connected_singleton (f x)
      · exact connected_singleton (f y)
      · exact hhalf_conn hxc.symm
    · intro r₁ r₂ hne
      have h01 : Disjoint L₀ L₁ := by
        simp only [L₁, Set.disjoint_union_right]
        exact ⟨⟨hL₀_disj_half hxd.symm (hne_s (Or.inl hxd.symm) (Or.inl hyd.symm)),
          hL₀_disj_half hyd.symm (hne_s (Or.inl hxd.symm) (Or.inl hyd.symm))⟩,
          hL₀_disj_half hcd.symm (hne_s (Or.inl hxd.symm) (Or.inl hyd.symm))⟩
      have h02 : Disjoint L₀ L₂ := by
        simp only [L₂, Set.disjoint_union_right]
        exact ⟨⟨hL₀_disj_half hxe.symm (hne_s (Or.inl hxe.symm) (Or.inl hye.symm)),
          hL₀_disj_half hye.symm (hne_s (Or.inl hxe.symm) (Or.inl hye.symm))⟩,
          hL₀_disj_half hce.symm (hne_s (Or.inl hxe.symm) (Or.inl hye.symm))⟩
      have h12 : Disjoint L₁ L₂ := by
        simp only [L₁, L₂, Set.disjoint_union_left, Set.disjoint_union_right]
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩ <;>
          exact hhalf_disj _ _ (sym2_ne_of_ne (Or.inl hde)
            (Or.inl (by first | exact hxd.symm | exact hyd.symm | exact hcd.symm))) hde
      fin_cases r₁ <;> fin_cases r₂
      · exact (hne rfl).elim
      · exact h01
      · exact h02
      · exact h01.symm
      · exact (hne rfl).elim
      · exact h12
      · exact h02.symm
      · exact h12.symm
      · exact (hne rfl).elim
    · intro r₁ r₂ hne
      have h01 : Disjoint ({f x} : Set V) {f y} := by
        rw [Set.disjoint_singleton]; exact fun h ↦ hxy (hf h)
      have h02 : Disjoint ({f x} : Set V) R₂ := (hdisj_half_s hxc.symm hxc).symm
      have h12 : Disjoint ({f y} : Set V) R₂ := (hdisj_half_s hxc.symm hyc).symm
      fin_cases r₁ <;> fin_cases r₂
      · exact (hne rfl).elim
      · exact h01
      · exact h02
      · exact h01.symm
      · exact (hne rfl).elim
      · exact h12
      · exact h02.symm
      · exact h12.symm
      · exact (hne rfl).elim
    · intro r₁ r₂
      fin_cases r₁ <;> fin_cases r₂
      · exact hL₀_disj_singleton x
      · exact hL₀_disj_singleton y
      · exact hL₀_disj_half hxc.symm (hne_s (Or.inl hxc.symm) (Or.inl hyc.symm))
      · simp only [Lf, Rf, L₁, Set.disjoint_union_left]
        exact ⟨⟨hdisj_half_s hxd.symm hxd, hdisj_half_s hyd.symm hxd⟩, hdisj_half_s hcd.symm hxd⟩
      · simp only [Lf, Rf, L₁, Set.disjoint_union_left]
        exact ⟨⟨hdisj_half_s hxd.symm hyd, hdisj_half_s hyd.symm hyd⟩, hdisj_half_s hcd.symm hyd⟩
      · simp only [Lf, Rf, L₁, R₂, Set.disjoint_union_left]
        exact ⟨⟨hhalf_disj hxd.symm hxc.symm (sym2_ne_of_ne (Or.inl hcd.symm) (Or.inl hxd.symm))
            hcd.symm,
          hhalf_disj hyd.symm hxc.symm (sym2_ne_of_ne (Or.inl hcd.symm) (Or.inl hxd.symm))
            hcd.symm⟩,
          hhalf_disj hcd.symm hxc.symm (sym2_ne_of_ne (Or.inl hcd.symm) (Or.inl hxd.symm))
            hcd.symm⟩
      · simp only [Lf, Rf, L₂, Set.disjoint_union_left]
        exact ⟨⟨hdisj_half_s hxe.symm hxe, hdisj_half_s hye.symm hxe⟩, hdisj_half_s hce.symm hxe⟩
      · simp only [Lf, Rf, L₂, Set.disjoint_union_left]
        exact ⟨⟨hdisj_half_s hxe.symm hye, hdisj_half_s hye.symm hye⟩, hdisj_half_s hce.symm hye⟩
      · simp only [Lf, Rf, L₂, R₂, Set.disjoint_union_left]
        exact ⟨⟨hhalf_disj hxe.symm hxc.symm (sym2_ne_of_ne (Or.inl hce.symm) (Or.inl hxe.symm))
            hce.symm,
          hhalf_disj hye.symm hxc.symm (sym2_ne_of_ne (Or.inl hce.symm) (Or.inl hxe.symm))
            hce.symm⟩,
          hhalf_disj hce.symm hxc.symm (sym2_ne_of_ne (Or.inl hce.symm) (Or.inl hxe.symm))
            hce.symm⟩
    · intro r₁ r₂
      fin_cases r₁ <;> fin_cases r₂
      · obtain ⟨z, hz, hadj⟩ := hL₀_x; exact ⟨z, hz, f x, rfl, hadj⟩
      · obtain ⟨z, hz, hadj⟩ := hL₀_y; exact ⟨z, hz, f y, rfl, hadj⟩
      · obtain ⟨z, hz, hadj⟩ := hL₀_adj_w; exact ⟨z, hz, wF.1, hwhalf, hadj⟩
      · obtain ⟨z, hz, hadj⟩ := hhalf_adj hxd.symm; exact ⟨z, Or.inl (Or.inl hz), f x, rfl, hadj⟩
      · obtain ⟨z, hz, hadj⟩ := hhalf_adj hyd.symm; exact ⟨z, Or.inl (Or.inr hz), f y, rfl, hadj⟩
      · obtain ⟨z, hz, hadj⟩ := hhalf_adj hcd.symm
        exact ⟨z, Or.inr hz, f c, hhalf_start hxc.symm, hadj⟩
      · obtain ⟨z, hz, hadj⟩ := hhalf_adj hxe.symm; exact ⟨z, Or.inl (Or.inl hz), f x, rfl, hadj⟩
      · obtain ⟨z, hz, hadj⟩ := hhalf_adj hye.symm; exact ⟨z, Or.inl (Or.inr hz), f y, rfl, hadj⟩
      · obtain ⟨z, hz, hadj⟩ := hhalf_adj hce.symm
        exact ⟨z, Or.inr hz, f c, hhalf_start hxc.symm, hadj⟩
  obtain ⟨hwa, hwb, i, j, hij, hne_ab, hwP⟩ := hwS₂
  by_cases hia : i = a
  · subst i
    have hjb : j ≠ b := fun h ↦ hne_ab (by subst j; rfl)
    have hw_rev : wF.1 ∈ (P hij.symm).support := by
      rw [hsym hij, Walk.support_reverse]; exact List.mem_reverse.mpr hwP
    exact hcase_meet a b j hab hij hjb.symm rfl ⟨hw_rev, hwa⟩
  · by_cases hib : i = b
    · subst i
      have hja : j ≠ a := fun h ↦ hne_ab (by subst j; exact Sym2.eq_swap)
      have hw_rev : wF.1 ∈ (P hij.symm).support := by
        rw [hsym hij, Walk.support_reverse]; exact List.mem_reverse.mpr hwP
      exact hcase_meet b a j hab.symm hij hja.symm Sym2.eq_swap ⟨hw_rev, hwb⟩
    · by_cases hja : j = a
      · subst j
        exact hcase_meet a b i hab (Ne.symm hia) (Ne.symm hib) rfl ⟨hwP, hwa⟩
      · by_cases hjb : j = b
        · subst j
          exact hcase_meet b a i hab.symm (Ne.symm hib) (Ne.symm hia) Sym2.eq_swap ⟨hwP, hwb⟩
        · by_cases hwi : wF.1 = f i
          · exact hcase_meet a b i hab (Ne.symm hia) (Ne.symm hib) rfl
              ⟨by rw [hwi]; exact (P (Ne.symm hia).symm).start_mem_support, hwa⟩
          · by_cases hwj : wF.1 = f j
            · exact hcase_meet a b j hab (Ne.symm hja) (Ne.symm hjb) rfl
                ⟨by rw [hwj]; exact (P (Ne.symm hja).symm).start_mem_support, hwa⟩
            · -- Case 2: `wF.1` is strictly internal to `P hij` with `{i, j} ∩ {a, b} = ∅`.
              let R₂ : Set V := {z : V | z ∈ (P hij).support ∧ z ≠ f i ∧ z ≠ f j}
              let L₁ : Set V := half (Ne.symm hia).symm ∪ half (Ne.symm hib).symm
              let L₂ : Set V := half (Ne.symm hja).symm ∪ half (Ne.symm hjb).symm
              have hR₂_ne_w : ∃ x ∈ (P hij).support, x ≠ f i ∧ x ≠ f j :=
                ⟨wF.1, hwP, hwi, hwj⟩
              have hdisj_R₂_half : ∀ {u v : Fin 5} (huv : u ≠ v),
                  s(u, v) ≠ s(i, j) → Disjoint (half huv) R₂ := by
                intro u v huv hne_ij; rw [Set.disjoint_left]
                rintro z ⟨hz1, _⟩ ⟨hz2, hzi, hzj⟩
                exact ((hdisj huv hij hne_ij z hz1 hz2).2).elim hzi hzj
              have hdisj_R₂_s : ∀ k : Fin 5, Disjoint ({f k} : Set V) R₂ := by
                intro k; rw [Set.disjoint_singleton_left]
                rintro ⟨hz, hzi, hzj⟩
                exact (havoid hij k hz).elim (fun h ↦ hzi (congrArg f h))
                  (fun h ↦ hzj (congrArg f h))
              have hL₀_R₂ : Disjoint L₀ R₂ := by
                rw [Set.disjoint_left]
                rintro z (⟨hz1, hza, hzb⟩ | ⟨hzQ, hzw⟩) ⟨hz2, _, _⟩
                · exact ((hdisj hab hij hne_ab.symm z hz1 hz2).1).elim hza hzb
                · by_cases hzu : z = uF.1
                  · subst hzu
                    exact ((hdisj hab hij hne_ab.symm uF.1 huS₁.1 hz2).1).elim huS₁.2.1 huS₁.2.2
                  · exact hQ_avoid_P z hzQ hzu hzw i j hij hz2
              apply hnot33
              let Lf : Fin 3 → Set V := fun | 0 => L₀ | 1 => L₁ | 2 => L₂
              let Rf : Fin 3 → Set V := fun | 0 => {f a} | 1 => {f b} | 2 => R₂
              refine isMinor_k33_of_parts Lf Rf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro r; fin_cases r
                · exact ⟨uF.1, Or.inl huS₁⟩
                · exact ⟨f i, Or.inl (hhalf_start _)⟩
                · exact ⟨f j, Or.inl (hhalf_start _)⟩
              · intro r; fin_cases r
                · exact ⟨f a, rfl⟩
                · exact ⟨f b, rfl⟩
                · exact ⟨wF.1, hwP, hwi, hwj⟩
              · intro r; fin_cases r
                · exact hL₀_conn
                · exact connected_union_of_inter (hhalf_conn _) (hhalf_conn _)
                    ⟨f i, hhalf_start _, hhalf_start _⟩
                · exact connected_union_of_inter (hhalf_conn _) (hhalf_conn _)
                    ⟨f j, hhalf_start _, hhalf_start _⟩
              · intro r; fin_cases r
                · exact connected_singleton (f a)
                · exact connected_singleton (f b)
                · exact connected_pathInt (P hij) (hpath hij) hR₂_ne_w
              · intro r₁ r₂ hne
                have h01 : Disjoint L₀ L₁ := by
                  simp only [L₁, Set.disjoint_union_right]
                  exact ⟨hL₀_disj_half _ (sym2_ne_of_ne (Or.inl hia) (Or.inl hib)),
                    hL₀_disj_half _ (sym2_ne_of_ne (Or.inl hia) (Or.inl hib))⟩
                have h02 : Disjoint L₀ L₂ := by
                  simp only [L₂, Set.disjoint_union_right]
                  exact ⟨hL₀_disj_half _ (sym2_ne_of_ne (Or.inl hja) (Or.inl hjb)),
                    hL₀_disj_half _ (sym2_ne_of_ne (Or.inl hja) (Or.inl hjb))⟩
                have h12 : Disjoint L₁ L₂ := by
                  simp only [L₁, L₂, Set.disjoint_union_left, Set.disjoint_union_right]
                  exact ⟨⟨hhalf_disj _ _ (sym2_ne_of_ne (Or.inl hij) (Or.inl hia)) hij,
                    hhalf_disj _ _ (sym2_ne_of_ne (Or.inl hij) (Or.inl hia)) hij⟩,
                    ⟨hhalf_disj _ _ (sym2_ne_of_ne (Or.inl hij) (Or.inl hib)) hij,
                    hhalf_disj _ _ (sym2_ne_of_ne (Or.inl hij) (Or.inl hib)) hij⟩⟩
                fin_cases r₁ <;> fin_cases r₂
                · exact (hne rfl).elim
                · exact h01
                · exact h02
                · exact h01.symm
                · exact (hne rfl).elim
                · exact h12
                · exact h02.symm
                · exact h12.symm
                · exact (hne rfl).elim
              · intro r₁ r₂ hne
                have h01 : Disjoint ({f a} : Set V) {f b} := by
                  rw [Set.disjoint_singleton]; exact fun h ↦ hab (hf h)
                have h02 : Disjoint ({f a} : Set V) R₂ := hdisj_R₂_s a
                have h12 : Disjoint ({f b} : Set V) R₂ := hdisj_R₂_s b
                fin_cases r₁ <;> fin_cases r₂
                · exact (hne rfl).elim
                · exact h01
                · exact h02
                · exact h01.symm
                · exact (hne rfl).elim
                · exact h12
                · exact h02.symm
                · exact h12.symm
                · exact (hne rfl).elim
              · intro r₁ r₂
                fin_cases r₁ <;> fin_cases r₂
                · exact hL₀_disj_singleton a
                · exact hL₀_disj_singleton b
                · exact hL₀_R₂
                · simp only [Lf, Rf, L₁, Set.disjoint_union_left]
                  exact ⟨hdisj_half_s _ (Ne.symm hia), hdisj_half_s _ (Ne.symm hia)⟩
                · simp only [Lf, Rf, L₁, Set.disjoint_union_left]
                  exact ⟨hdisj_half_s _ (Ne.symm hib), hdisj_half_s _ (Ne.symm hib)⟩
                · simp only [Lf, Rf, L₁, Set.disjoint_union_left]
                  exact ⟨hdisj_R₂_half _ (sym2_ne_of_ne (Or.inr (Ne.symm hja)) (Or.inl hij)),
                    hdisj_R₂_half _ (sym2_ne_of_ne (Or.inr (Ne.symm hjb)) (Or.inl hij))⟩
                · simp only [Lf, Rf, L₂, Set.disjoint_union_left]
                  exact ⟨hdisj_half_s _ (Ne.symm hja), hdisj_half_s _ (Ne.symm hja)⟩
                · simp only [Lf, Rf, L₂, Set.disjoint_union_left]
                  exact ⟨hdisj_half_s _ (Ne.symm hjb), hdisj_half_s _ (Ne.symm hjb)⟩
                · simp only [Lf, Rf, L₂, Set.disjoint_union_left]
                  exact ⟨hdisj_R₂_half _ (sym2_ne_of_ne (Or.inl hij.symm) (Or.inr (Ne.symm hia))),
                    hdisj_R₂_half _ (sym2_ne_of_ne (Or.inl hij.symm) (Or.inr (Ne.symm hib)))⟩
              · intro r₁ r₂
                fin_cases r₁ <;> fin_cases r₂
                · obtain ⟨z, hz, hadj⟩ := hL₀_adj_a; exact ⟨z, hz, f a, rfl, hadj⟩
                · obtain ⟨z, hz, hadj⟩ := hL₀_adj_b; exact ⟨z, hz, f b, rfl, hadj⟩
                · obtain ⟨z, hz, hadj⟩ := hL₀_adj_w; exact ⟨z, hz, wF.1, ⟨hwP, hwi, hwj⟩, hadj⟩
                · obtain ⟨z, hz, hadj⟩ := hhalf_adj (Ne.symm hia).symm
                  exact ⟨z, Or.inl hz, f a, rfl, hadj⟩
                · obtain ⟨z, hz, hadj⟩ := hhalf_adj (Ne.symm hib).symm
                  exact ⟨z, Or.inr hz, f b, rfl, hadj⟩
                · obtain ⟨z, hz, hzi, hzj, hadj⟩ :=
                    exists_adj_start_pathInt (P hij) (hpath hij) hR₂_ne_w
                  exact ⟨f i, Or.inl (hhalf_start _), z, ⟨hz, hzi, hzj⟩, hadj⟩
                · obtain ⟨z, hz, hadj⟩ := hhalf_adj (Ne.symm hja).symm
                  exact ⟨z, Or.inl hz, f a, rfl, hadj⟩
                · obtain ⟨z, hz, hadj⟩ := hhalf_adj (Ne.symm hjb).symm
                  exact ⟨z, Or.inr hz, f b, rfl, hadj⟩
                · obtain ⟨z, hz, hzi, hzj, hadj⟩ :=
                    exists_adj_end_pathInt (P hij) (hpath hij) hR₂_ne_w
                  exact ⟨f j, Or.inl (hhalf_start _), z, ⟨hz, hzi, hzj⟩, hadj.symm⟩

/-- **Wagner's 1937 theorem (3-connected $K_{3,3}$-minor-free characterization)**:
every finite `3`-vertex-connected $K_{3,3}$-minor-free graph is either Wagner-planar or
isomorphic to $K_5$. Proved completely under standard Lean axioms. -/
theorem isWagnerPlanar_or_iso_completeGraph_fin5 [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3)
    (hnot33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
    G.IsWagnerPlanar ∨ Nonempty (G ≃g completeGraph (Fin 5)) := by
  classical
  by_cases hplan : G.IsWagnerPlanar
  · exact Or.inl hplan
  · right
    have hk5 : IsMinor (completeGraph (Fin 5)) G := by
      rw [isWagnerPlanar_iff] at hplan
      by_contra hnot5
      exact hplan ⟨hnot5, hnot33⟩
    have htop5 : IsTopologicalMinor (completeGraph (Fin 5)) G :=
      (isTopologicalMinor_k5_or_isMinor_k33 hk5).resolve_right hnot33
    obtain ⟨f, hf, P, hsym, hpath, havoid, hdisj⟩ := (isTopologicalMinor_iff _ _).mp htop5
    -- Step 1: Every path `P hij` is a single edge, so `G.Adj (f i) (f j)` for all `i ≠ j`.
    have hadj_f : ∀ ⦃i j : Fin 5⦄, i ≠ j → G.Adj (f i) (f j) := fun {i j} hij ↦
      walk_adj_of_support_subset (P hij) (hf.ne hij)
        (k5_topMinor_no_internal h3 hnot33 hf P hsym hpath havoid hdisj hij)
    -- Step 2: `f : Fin 5 → V` is surjective (no 6th vertex exists).
    have hsurj : Function.Surjective f := by
      intro u₀
      by_contra hnot_mem
      have hu₀ : ∀ i : Fin 5, f i ≠ u₀ := fun i hi ↦ hnot_mem ⟨i, hi⟩
      let _ := Fintype.ofFinite V
      let U : Set V := ({u₀} : Set V)ᶜ
      let G' : SimpleGraph U := G.induce U
      let A : Finset U := Finset.univ.filter fun x : U ↦ G.Adj u₀ x.1
      let B : Finset U := Finset.univ.filter fun x : U ↦ x.1 ∈ Set.range f
      have hsep : ∀ X : Finset U, X.card < 3 →
          ∃ a ∈ A, ∃ b ∈ B, ∃ p : G'.Walk a b, ∀ v ∈ p.support, v ∉ X := by
        intro X hX
        let S : Set V := Subtype.val '' (X : Set U)
        have hScard : S.encard < 3 := by
          have h1 : S.encard = (X : Set U).encard := Subtype.val_injective.encard_image _
          rw [h1, Set.encard_coe_eq_coe_finsetCard]
          exact_mod_cast hX
        have hu₀_notS : u₀ ∉ S := by rintro ⟨x, _, hx⟩; exact x.2 hx
        have hex_i : ∃ i : Fin 5, f i ∉ S := by
          by_contra hall
          push Not at hall
          let g : Fin 5 → X := fun i ↦
            ⟨⟨f i, hu₀ i⟩, by
              obtain ⟨x, hxX, hxeq⟩ := hall i
              exact (Subtype.ext hxeq : x = ⟨f i, hu₀ i⟩) ▸ hxX⟩
          have hg : Function.Injective g := fun i j h ↦
            hf (congrArg (fun z : X ↦ z.1.1) h)
          have := Fintype.card_le_of_injective g hg
          simp only [Fintype.card_fin, Fintype.card_coe] at this
          omega
        obtain ⟨i₀, hi₀_notS⟩ := hex_i
        have hpre := (isVertexConnected_iff.mp h3).2 hScard
        obtain ⟨w₀⟩ := hpre ⟨u₀, hu₀_notS⟩ ⟨f i₀, hi₀_notS⟩
        let p₀ := w₀.toPath
        have hne_end : (⟨u₀, hu₀_notS⟩ : ↥Sᶜ) ≠ ⟨f i₀, hi₀_notS⟩ := fun h ↦
          hu₀ i₀ (congrArg Subtype.val h).symm
        obtain ⟨x₁, hux₁, q₁, hu₀_not_q₁⟩ := walk_cons_of_isPath_ne p₀.1 p₀.2 hne_end
        have hlift : ∀ {y z : ↥Sᶜ} (q : (G.induce Sᶜ).Walk y z),
            (⟨u₀, hu₀_notS⟩ : ↥Sᶜ) ∉ q.support →
            ∀ (hy : y.1 ≠ u₀) (hz : z.1 ≠ u₀),
            ∃ p : G'.Walk ⟨y.1, hy⟩ ⟨z.1, hz⟩, ∀ v ∈ p.support, v ∉ X := by
          intro y z q
          induction q with
          | @nil y₀ =>
            intro _ hy _
            refine ⟨Walk.nil, fun v hv hvX ↦ ?_⟩
            simp only [Walk.support_nil, List.mem_singleton] at hv
            subst hv; exact y₀.2 ⟨⟨y₀.1, hy⟩, hvX, rfl⟩
          | @cons y₁ y₂ y₃ h12 q' ih =>
            intro hnot hy₁ hy₃
            have hy₂ : y₂.1 ≠ u₀ := fun h ↦ by
              apply hnot
              have : (⟨u₀, hu₀_notS⟩ : ↥Sᶜ) = y₂ := Subtype.ext h.symm
              rw [this]; exact List.mem_cons_of_mem y₁ q'.start_mem_support
            obtain ⟨p', hp'⟩ := ih (fun hm ↦ hnot (List.mem_cons_of_mem y₁ hm)) hy₂ hy₃
            have h12' : G'.Adj ⟨y₁.1, hy₁⟩ ⟨y₂.1, hy₂⟩ := h12
            refine ⟨Walk.cons h12' p', fun v hv hvX ↦ ?_⟩
            simp only [Walk.support_cons, List.mem_cons] at hv
            rcases hv with rfl | hv'
            · exact y₁.2 ⟨⟨y₁.1, hy₁⟩, hvX, rfl⟩
            · exact hp' v hv' hvX
        have hux₁_G : G.Adj u₀ x₁.1 := hux₁
        have hx₁_ne : x₁.1 ≠ u₀ := hux₁_G.ne.symm
        obtain ⟨p, hp_avoid⟩ := hlift q₁ hu₀_not_q₁ hx₁_ne (hu₀ i₀)
        exact ⟨⟨x₁.1, hx₁_ne⟩, by simp [A, hux₁_G], ⟨f i₀, hu₀ i₀⟩, by simp [B], p, hp_avoid⟩
      obtain ⟨aM, bM, PM, haM, hbM, hP_path, hP_int, hP_disj⟩ :=
        (forall_exists_walk_iff_exists_paths (G := G') A B 3).mp hsep
      let b' : Fin 3 → U := fun r ↦ if aM r ∈ B then aM r else bM r
      let P' : ∀ r : Fin 3, G'.Walk (aM r) (b' r) := fun r ↦
        if h : aM r ∈ B then Walk.nil.copy rfl (by simp [b', h])
        else (PM r).copy rfl (by simp [b', h])
      have hb'_mem : ∀ r : Fin 3, b' r ∈ B := fun r ↦ by
        dsimp only [b']; split_ifs with h <;> [exact h; exact hbM r]
      have hP'_sub : ∀ (r : Fin 3) (x : U), x ∈ (P' r).support → x ∈ (PM r).support := by
        intro r x hx; dsimp only [P'] at hx; split_ifs at hx with h
        · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hx
          exact hx ▸ (PM r).start_mem_support
        · rwa [Walk.support_copy] at hx
      have hP'_path : ∀ r : Fin 3, (P' r).IsPath := fun r ↦ by
        dsimp only [P']; split_ifs with h
        · exact (Walk.isPath_copy _ _ _).mpr Walk.IsPath.nil
        · exact (Walk.isPath_copy _ _ _).mpr (hP_path r)
      have hP'_avoid_B : ∀ (r : Fin 3) (x : U), x ∈ (P' r).support → x ≠ b' r → x ∉ B := by
        intro r x hx hxb; dsimp only [P', b'] at hx hxb; split_ifs at hx hxb with h
        · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hx
          exact (hxb hx).elim
        · rw [Walk.support_copy] at hx
          by_cases hxa : x = aM r
          · exact hxa ▸ h
          · exact (hP_int r x hx hxa hxb).2
      have hb'_inj : Function.Injective b' := by
        intro r₁ r₂ heq; by_contra hne
        have h1 : b' r₁ ∈ (PM r₁).support := hP'_sub r₁ (b' r₁) (P' r₁).end_mem_support
        have h2 : b' r₁ ∈ (PM r₂).support := heq ▸ hP'_sub r₂ (b' r₂) (P' r₂).end_mem_support
        exact List.disjoint_left.mp (hP_disj hne) h1 h2
      have hb'_range : ∀ r : Fin 3, ∃ c : Fin 5, f c = (b' r).1 := fun r ↦ by
        have := hb'_mem r
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
      let c : Fin 3 → Fin 5 := fun r ↦ (hb'_range r).choose
      have hc_eq : ∀ r : Fin 3, f (c r) = (b' r).1 := fun r ↦ (hb'_range r).choose_spec
      have hc_inj : Function.Injective c := fun r₁ r₂ h ↦
        hb'_inj (Subtype.ext ((hc_eq r₁).symm.trans (congrArg f h |>.trans (hc_eq r₂))))
      obtain ⟨d, e, h0d, h0e, h1d, h1e, h2d, h2e, hde⟩ :=
        exists_fin5_two_compl (hc_inj.ne (by decide : (0 : Fin 3) ≠ 1))
          (hc_inj.ne (by decide : (0 : Fin 3) ≠ 2))
          (hc_inj.ne (by decide : (1 : Fin 3) ≠ 2))
      let T : Fin 3 → Set V := fun r ↦
        {v : V | ∃ x : U, x ∈ (P' r).support ∧ x ≠ b' r ∧ x.1 = v}
      let L₀ : Set V := {u₀} ∪ T 0 ∪ T 1 ∪ T 2
      have hT_conn_union : ∀ (A₀ : Set V) (r : Fin 3),
          (G.induce A₀).Connected → u₀ ∈ A₀ → (G.induce (A₀ ∪ T r)).Connected := by
        intro A₀ r hA₀ huA₀
        by_cases hTr : (T r).Nonempty
        · have hab_ne : aM r ≠ b' r := by
            obtain ⟨_, x, hx, hxb, rfl⟩ := hTr; intro heq
            have hnil : (P' r).copy heq rfl = Walk.nil :=
              isPath_eq_nil_of_eq ((Walk.isPath_copy _ _ _).mpr (hP'_path r))
            have hx' : x ∈ ((P' r).copy heq rfl).support := by rwa [Walk.support_copy]
            rw [hnil, Walk.support_nil, List.mem_singleton] at hx'
            exact hxb hx'
          have hQ_conn : (G.induce (T r)).Connected := by
            let qG := (P' r).map (Embedding.induce U).toHom
            have hqG_path : qG.IsPath := (hP'_path r).map Subtype.val_injective
            have hset : T r = {z : V | z ∈ qG.support ∧ z ≠ (b' r).1} := by
              ext z; simp only [T, qG, Walk.support_map, List.mem_map, Set.mem_ofPred_eq]
              exact ⟨fun ⟨x, hx, hxb, hxv⟩ ↦
                  ⟨⟨x, hx, hxv⟩, fun h ↦ hxb (Subtype.ext (hxv.trans h))⟩,
                fun ⟨⟨x, hx, hxv⟩, hxb⟩ ↦
                  ⟨x, hx, fun h ↦ hxb (hxv ▸ congrArg Subtype.val h), hxv⟩⟩
            rw [hset]
            exact connected_support_diff_end qG hqG_path fun h ↦ hab_ne (Subtype.ext h)
          have ha_adj : G.Adj u₀ (aM r).1 := by
            have := haM r
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
          exact connected_union_of_adj hA₀ hQ_conn huA₀
            ⟨aM r, (P' r).start_mem_support, hab_ne, rfl⟩ ha_adj
        · rw [Set.not_nonempty_iff_eq_empty.mp hTr, Set.union_empty]; exact hA₀
      have hL₀_conn : (G.induce L₀).Connected := by
        have h0 := connected_singleton (G := G) u₀
        have h1 := hT_conn_union {u₀} 0 h0 rfl
        have h2 := hT_conn_union ({u₀} ∪ T 0) 1 h1 (Or.inl rfl)
        exact hT_conn_union ({u₀} ∪ T 0 ∪ T 1) 2 h2 (Or.inl (Or.inl rfl))
      have hL₀_disj_f : ∀ k : Fin 5, Disjoint L₀ ({f k} : Set V) := by
        intro k; rw [Set.disjoint_singleton_right]
        have hTnot : ∀ r : Fin 3, f k ∉ T r := by
          rintro r ⟨x, hx, hxb, hxk⟩
          have hxB : x ∈ B := by
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨k, hxk.symm⟩
          exact hP'_avoid_B r x hx hxb hxB
        rintro (((hk | h0) | h1) | h2)
        · exact hu₀ k hk
        · exact hTnot 0 h0
        · exact hTnot 1 h1
        · exact hTnot 2 h2
      have hL₀_adj_R : ∀ r : Fin 3, ∃ z ∈ L₀, G.Adj z (f (c r)) := by
        intro r
        have hTr_sub : T r ⊆ L₀ := by
          fin_cases r
          · exact fun _ hz ↦ Or.inl (Or.inl (Or.inr hz))
          · exact fun _ hz ↦ Or.inl (Or.inr hz)
          · exact fun _ hz ↦ Or.inr hz
        by_cases hab : aM r = b' r
        · have hadj : G.Adj u₀ (aM r).1 := by
            have := haM r
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
          refine ⟨u₀, Or.inl (Or.inl (Or.inl rfl)), ?_⟩
          rw [hc_eq r, ← hab]; exact hadj
        · let qG := (P' r).map (Embedding.induce U).toHom
          obtain ⟨z, hz, hzb, hadj⟩ := exists_adj_end_of_path qG
            ((hP'_path r).map Subtype.val_injective) fun h ↦ hab (Subtype.ext h)
          dsimp only [qG] at hz
          rw [Walk.support_map] at hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
          refine ⟨x.1, hTr_sub ⟨x, hx, fun h ↦ hzb (congrArg Subtype.val h), rfl⟩, ?_⟩
          rw [hc_eq r]; exact hadj
      apply hnot33
      let L : Fin 3 → Set V := fun | 0 => L₀ | 1 => {f d} | 2 => {f e}
      refine isMinor_k33_of_parts L (fun r ↦ {f (c r)}) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro r; fin_cases r
        · exact ⟨u₀, Or.inl (Or.inl (Or.inl rfl))⟩
        · exact ⟨f d, rfl⟩
        · exact ⟨f e, rfl⟩
      · intro r; exact ⟨f (c r), rfl⟩
      · intro r; fin_cases r
        · exact hL₀_conn
        · exact connected_singleton (f d)
        · exact connected_singleton (f e)
      · intro r; exact connected_singleton (f (c r))
      · intro r₁ r₂ hne
        have hde_disj : Disjoint ({f d} : Set V) {f e} := by
          rw [Set.disjoint_singleton]; exact fun h ↦ hde (hf h)
        fin_cases r₁ <;> fin_cases r₂
        · exact (hne rfl).elim
        · exact hL₀_disj_f d
        · exact hL₀_disj_f e
        · exact (hL₀_disj_f d).symm
        · exact (hne rfl).elim
        · exact hde_disj
        · exact (hL₀_disj_f e).symm
        · exact hde_disj.symm
        · exact (hne rfl).elim
      · intro r₁ r₂ hne
        rw [Set.disjoint_singleton]; exact fun h ↦ hne (hc_inj (hf h))
      · intro r₁ r₂
        fin_cases r₁
        · exact hL₀_disj_f (c r₂)
        · rw [Set.disjoint_singleton]; fin_cases r₂
          · exact fun h ↦ h0d (hf h).symm
          · exact fun h ↦ h1d (hf h).symm
          · exact fun h ↦ h2d (hf h).symm
        · rw [Set.disjoint_singleton]; fin_cases r₂
          · exact fun h ↦ h0e (hf h).symm
          · exact fun h ↦ h1e (hf h).symm
          · exact fun h ↦ h2e (hf h).symm
      · intro r₁ r₂
        fin_cases r₁
        · obtain ⟨z, hz, hadj⟩ := hL₀_adj_R r₂; exact ⟨z, hz, f (c r₂), rfl, hadj⟩
        · refine ⟨f d, rfl, f (c r₂), rfl, hadj_f ?_⟩
          fin_cases r₂
          · exact h0d.symm
          · exact h1d.symm
          · exact h2d.symm
        · refine ⟨f e, rfl, f (c r₂), rfl, hadj_f ?_⟩
          fin_cases r₂
          · exact h0e.symm
          · exact h1e.symm
          · exact h2e.symm
    let eV : V ≃ Fin 5 := (Equiv.ofBijective f ⟨hf, hsurj⟩).symm
    refine ⟨{ toEquiv := eV, map_rel_iff' := ?_ }⟩
    intro u v
    simp only [completeGraph_eq_top, top_adj]
    constructor
    · intro hne
      have hf1 : f (eV u) = u := (Equiv.ofBijective f ⟨hf, hsurj⟩).apply_symm_apply u
      have hf2 : f (eV v) = v := (Equiv.ofBijective f ⟨hf, hsurj⟩).apply_symm_apply v
      rw [← hf1, ← hf2]; exact hadj_f hne
    · intro huv heq; exact G.loopless.irrefl u ((eV.injective heq) ▸ huv)

end

end Papers.arxiv_2012_03155
