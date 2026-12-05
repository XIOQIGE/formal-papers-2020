module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aires, "Saturation Numbers for Minors",
   arXiv:2012.03155v1, https://arxiv.org/abs/2012.03155v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import Papers.arxiv_2012_03155.Basic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Combinatorial $K_5$-Minor Dichotomy

This module proves the pure graph-theoretic dichotomy (`isTopologicalMinor_k5_or_isMinor_k33`):
every simple graph containing $K_5$ as a graph minor either contains $K_5$ as a topological minor
or contains $K_{3,3}$ as a graph minor, under standard Lean axioms only.
-/

namespace Papers.arxiv_2012_03155

open SimpleGraph

public section

variable {V : Type*}

private lemma exists_first_hit_walk [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (P : V → Prop) (h : ∃ x ∈ p.support, P x) :
    ∃ (w : V) (hw : w ∈ p.support), P w ∧
      ∀ z ∈ (p.takeUntil w hw).support, P z → z = w := by
  classical
  induction p with
  | nil =>
    obtain ⟨x, hx, hPx⟩ := h
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨x, Walk.start_mem_support _, hPx, fun z hz _ ↦ by simpa using hz⟩
  | @cons a b c hab q ih =>
    by_cases hPa : P a
    · refine ⟨a, Walk.start_mem_support _, hPa, fun z hz _ ↦ ?_⟩
      simpa using hz
    · have hq : ∃ x ∈ q.support, P x := by
        obtain ⟨x, hx, hPx⟩ := h
        simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxq
        · exact (hPa hPx).elim
        · exact ⟨x, hxq, hPx⟩
      obtain ⟨w, hw, hPw, hfirst⟩ := ih hq
      have hwa : w ≠ a := fun heq ↦ hPa (heq ▸ hPw)
      refine ⟨w, List.mem_cons_of_mem a hw, hPw, fun z hz hPz ↦ ?_⟩
      rw [Walk.takeUntil_cons hw hwa.symm, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzq
      · exact (hPa hPz).elim
      · exact hfirst z hzq hPz

private lemma mem_takeUntil_antisymm [DecidableEq V] {G : SimpleGraph V} {u v c d : V}
    {p : G.Walk u v} (hc : c ∈ p.support) (hd : d ∈ p.support)
    (hcd : c ∈ (p.takeUntil d hd).support) (hdc : d ∈ (p.takeUntil c hc).support) :
    c = d := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hc hd
    exact hc.trans hd.symm
  | @cons a b w hab q ih =>
    by_cases hac : a = c
    · subst hac
      simp only [Walk.takeUntil, ↓reduceDIte, Walk.support_nil, List.mem_singleton] at hdc
      exact hdc.symm
    · by_cases had : a = d
      · subst had
        simp only [Walk.takeUntil, ↓reduceDIte, Walk.support_nil, List.mem_singleton] at hcd
        exact hcd
      · have hc' : c ∈ q.support := by
          simp only [Walk.support_cons, List.mem_cons] at hc
          exact hc.resolve_left (Ne.symm hac)
        have hd' : d ∈ q.support := by
          simp only [Walk.support_cons, List.mem_cons] at hd
          exact hd.resolve_left (Ne.symm had)
        rw [Walk.takeUntil_cons hd' had, Walk.support_cons, List.mem_cons] at hcd
        rw [Walk.takeUntil_cons hc' hac, Walk.support_cons, List.mem_cons] at hdc
        exact ih hc' hd' (hcd.resolve_left (Ne.symm hac)) (hdc.resolve_left (Ne.symm had))

private lemma reachable_induce_of_walk {G : SimpleGraph V} {S : Set V}
    {a b : V} (p : G.Walk a b) (hS : ∀ z ∈ p.support, z ∈ S) :
    (G.induce S).Reachable ⟨a, hS a p.start_mem_support⟩ ⟨b, hS b p.end_mem_support⟩ := by
  induction p with
  | nil => exact .refl _
  | @cons u v w huv p' ih =>
    have h1 : (G.induce S).Adj ⟨u, hS u (Walk.start_mem_support _)⟩
        ⟨v, hS v (List.mem_cons_of_mem u p'.start_mem_support)⟩ := huv
    exact h1.reachable.trans (ih fun z hz ↦ hS z (List.mem_cons_of_mem u hz))

private lemma connected_induce_union_walk_img {G : SimpleGraph V} {B : Set V}
    {a b c d m : ↥B} (p : (G.induce B).Walk a b) (q : (G.induce B).Walk c d)
    (hmp : m ∈ p.support) (hmq : m ∈ q.support) :
    (G.induce (Subtype.val '' {z : ↥B | z ∈ p.support ∨ z ∈ q.support})).Connected := by
  classical
  let S : Set V := Subtype.val '' {z : ↥B | z ∈ p.support ∨ z ∈ q.support}
  have hmS : m.1 ∈ S := ⟨m, .inl hmp, rfl⟩
  have hwalk : ∀ {x y : ↥B} (w : (G.induce B).Walk x y) (hw : ∀ z ∈ w.support, z.1 ∈ S),
      (G.induce S).Reachable ⟨x.1, hw x w.start_mem_support⟩ ⟨y.1, hw y w.end_mem_support⟩ :=
    fun w hw ↦ reachable_induce_of_walk (w.map (Embedding.induce B).toHom) fun z hz ↦ by
      rw [Walk.support_map] at hz; obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz; exact hw z' hz'
  have hreach : ∀ x : ↥S, (G.induce S).Reachable ⟨m.1, hmS⟩ x := by
    rintro ⟨v, z, hz | hz, rfl⟩
    · exact (hwalk (p.takeUntil m hmp) fun u hu ↦
          ⟨u, .inl (p.support_takeUntil_subset_support hmp hu), rfl⟩).symm.trans
        (hwalk (p.takeUntil z hz) fun u hu ↦
          ⟨u, .inl (p.support_takeUntil_subset_support hz hu), rfl⟩)
    · exact (hwalk (q.takeUntil m hmq) fun u hu ↦
          ⟨u, .inr (q.support_takeUntil_subset_support hmq hu), rfl⟩).symm.trans
        (hwalk (q.takeUntil z hz) fun u hu ↦
          ⟨u, .inr (q.support_takeUntil_subset_support hz hu), rfl⟩)
  exact (connected_iff _).mpr ⟨fun x y ↦ (hreach x).symm.trans (hreach y), ⟨⟨m.1, hmS⟩⟩⟩

private lemma split_of_ordered_hits_on_path [DecidableEq V] {G : SimpleGraph V}
    {B : Set V} {a b c d w₁ w₂ : ↥B}
    (p : (G.induce B).Walk a b) (hp : p.IsPath)
    (q₁ : (G.induce B).Walk c w₁) (q₂ : (G.induce B).Walk d w₂)
    (hw₁ : w₁ ∈ p.support) (hne : w₁ ≠ w₂)
    (hord : w₂ ∈ (p.dropUntil w₁ hw₁).support)
    (hq₁_p : ∀ z ∈ q₁.support, z ∈ p.support → z = w₁)
    (hq₂_p : ∀ z ∈ q₂.support, z ∈ p.support → z = w₂)
    (hq_disj : ∀ z ∈ q₁.support, z ∉ q₂.support) :
    ∃ (S₁ S₂ : Set V), S₁ ⊆ B ∧ S₂ ⊆ B ∧ Disjoint S₁ S₂ ∧
      (G.induce S₁).Connected ∧ (G.induce S₂).Connected ∧
      (∃ u ∈ S₁, ∃ v ∈ S₂, G.Adj u v) ∧
      a.1 ∈ S₁ ∧ c.1 ∈ S₁ ∧ b.1 ∈ S₂ ∧ d.1 ∈ S₂ := by
  have hps : ∀ {z : ↥B}, z ∈ (p.takeUntil w₁ hw₁).support →
      z ∈ (p.dropUntil w₁ hw₁).support → z = w₁ := fun {z} h1 h2 ↦ by
    by_contra hz
    have hwa : ((p.takeUntil w₁ hw₁).append (p.dropUntil w₁ hw₁)).IsPath :=
      (p.take_spec hw₁).symm ▸ hp
    exact hwa.ne_of_mem_support_of_append hz h1 h2 rfl
  cases hdrop : p.dropUntil w₁ hw₁ with
  | nil => rw [hdrop, Walk.support_nil, List.mem_singleton] at hord; exact (hne hord.symm).elim
  | @cons _ b₀ _ hadj r =>
    have hr_sub : ∀ z ∈ r.support, z ∈ (p.dropUntil w₁ hw₁).support ∧ z ≠ w₁ := fun z hz ↦ by
      have hnd := (hp.dropUntil hw₁).support_nodup
      rw [hdrop, Walk.support_cons, List.nodup_cons] at hnd
      exact ⟨by rw [hdrop, Walk.support_cons]; exact List.mem_cons_of_mem _ hz,
        fun heq ↦ hnd.1 (heq ▸ hz)⟩
    have hw₂_r : w₂ ∈ r.support := by
      rw [hdrop, Walk.support_cons, List.mem_cons] at hord
      exact hord.resolve_left hne.symm
    let S₁ : Set V := Subtype.val '' {z : ↥B | z ∈ (p.takeUntil w₁ hw₁).support ∨ z ∈ q₁.support}
    let S₂ : Set V := Subtype.val '' {z : ↥B | z ∈ r.support ∨ z ∈ q₂.support}
    have hdisj : Disjoint S₁ S₂ := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
      have hz : z₂ = z₁ := Subtype.ext heq; subst hz
      rcases hz₁ with ht | h1 <;> rcases hz₂ with hr | h2
      · exact (hr_sub z₂ hr).2 (hps ht (hr_sub z₂ hr).1)
      · have heq2 := hq₂_p z₂ h2 (p.support_takeUntil_subset_support hw₁ ht)
        exact hne (hps (heq2 ▸ ht) (hr_sub w₂ hw₂_r).1).symm
      · exact (hr_sub z₂ hr).2
          (hq₁_p z₂ h1 (p.support_dropUntil_subset_support hw₁ (hr_sub z₂ hr).1))
      · exact hq_disj z₂ h1 h2
    exact ⟨S₁, S₂, fun _ ⟨z, _, h⟩ ↦ h ▸ z.2, fun _ ⟨z, _, h⟩ ↦ h ▸ z.2, hdisj,
      connected_induce_union_walk_img (p.takeUntil w₁ hw₁) q₁
        (Walk.end_mem_support _) (Walk.end_mem_support _),
      connected_induce_union_walk_img r q₂ hw₂_r (Walk.end_mem_support _),
      ⟨w₁.1, ⟨w₁, .inr (Walk.end_mem_support q₁), rfl⟩,
        b₀.1, ⟨b₀, .inl (Walk.start_mem_support r), rfl⟩, hadj⟩,
      ⟨a, .inl (Walk.start_mem_support _), rfl⟩, ⟨c, .inr (Walk.start_mem_support _), rfl⟩,
      ⟨b, .inl (Walk.end_mem_support _), rfl⟩, ⟨d, .inr (Walk.start_mem_support _), rfl⟩⟩

private lemma exists_center_paths_or_split_fin4 {G : SimpleGraph V} {B : Set V}
    (hconn : (G.induce B).Connected) (y : Fin 4 → V) (hy : ∀ i, y i ∈ B) :
    (∃ (c : V), c ∈ B ∧ ∃ q : ∀ i : Fin 4, G.Walk c (y i),
      (∀ i, (q i).IsPath) ∧ (∀ i z, z ∈ (q i).support → z ∈ B) ∧
      ∀ i j, i ≠ j → ∀ z, z ∈ (q i).support → z ∈ (q j).support → z = c) ∨
    (∃ (S₁ S₂ : Set V), S₁ ⊆ B ∧ S₂ ⊆ B ∧ Disjoint S₁ S₂ ∧
      (G.induce S₁).Connected ∧ (G.induce S₂).Connected ∧
      (∃ a ∈ S₁, ∃ b ∈ S₂, G.Adj a b) ∧
      ∃ (i₁ i₂ j₁ j₂ : Fin 4), List.Nodup [i₁, i₂, j₁, j₂] ∧
        y i₁ ∈ S₁ ∧ y i₂ ∈ S₁ ∧ y j₁ ∈ S₂ ∧ y j₂ ∈ S₂) := by
  classical
  have hι_inj : Function.Injective (Embedding.induce B (G := G)).toHom := Subtype.val_injective
  let p₀₁ := (hconn.preconnected ⟨y 0, hy 0⟩ ⟨y 1, hy 1⟩).some.bypass
  have hp₀₁ : p₀₁.IsPath := Walk.bypass_isPath _
  let p₂₀ := (hconn.preconnected ⟨y 2, hy 2⟩ ⟨y 0, hy 0⟩).some.bypass
  have hp₂₀ : p₂₀.IsPath := Walk.bypass_isPath _
  obtain ⟨w₂, hw₂_p₂₀, hw₂_p₀₁, hfirst₂⟩ :=
    exists_first_hit_walk p₂₀ (fun a ↦ a ∈ p₀₁.support)
      ⟨⟨y 0, hy 0⟩, Walk.end_mem_support _, Walk.start_mem_support _⟩
  let q₂ := p₂₀.takeUntil w₂ hw₂_p₂₀
  have hq₂ : q₂.IsPath := hp₂₀.takeUntil hw₂_p₂₀
  let p₃₀ := (hconn.preconnected ⟨y 3, hy 3⟩ ⟨y 0, hy 0⟩).some.bypass
  have hp₃₀ : p₃₀.IsPath := Walk.bypass_isPath _
  obtain ⟨w₃, hw₃_p₃₀, hw₃_hit, hfirst₃⟩ :=
    exists_first_hit_walk p₃₀ (fun a ↦ a ∈ p₀₁.support ∨ a ∈ q₂.support)
      ⟨⟨y 0, hy 0⟩, Walk.end_mem_support _, .inl (Walk.start_mem_support _)⟩
  let q₃ := p₃₀.takeUntil w₃ hw₃_p₃₀
  have hq₃ : q₃.IsPath := hp₃₀.takeUntil hw₃_p₃₀
  have hpath_split : ∀ {u v x : ↥B} {w : (G.induce B).Walk u v} (hw : w.IsPath)
      (hx : x ∈ w.support) {z : ↥B},
      z ∈ (w.takeUntil x hx).support → z ∈ (w.dropUntil x hx).support → z = x := by
    intro u v x w hw hx z hz₁ hz₂
    by_contra hne
    have hwa : ((w.takeUntil x hx).append (w.dropUntil x hx)).IsPath :=
      (w.take_spec hx).symm ▸ hw
    exact hwa.ne_of_mem_support_of_append hne hz₁ hz₂ rfl
  by_cases hw32 : w₃ = w₂
  · left
    let r : ∀ i : Fin 4, (G.induce B).Walk w₂ ⟨y i, hy i⟩
      | 0 => (p₀₁.takeUntil w₂ hw₂_p₀₁).reverse
      | 1 => p₀₁.dropUntil w₂ hw₂_p₀₁
      | 2 => q₂.reverse
      | 3 => (q₃.copy rfl hw32).reverse
    have hr_path : ∀ i : Fin 4, (r i).IsPath
      | 0 => (hp₀₁.takeUntil hw₂_p₀₁).reverse
      | 1 => hp₀₁.dropUntil hw₂_p₀₁
      | 2 => hq₂.reverse
      | 3 => by simpa [r] using hq₃.reverse
    have hr_disj : ∀ (i j : Fin 4), i ≠ j → ∀ a : ↥B,
        a ∈ (r i).support → a ∈ (r j).support → a = w₂ := by
      intro i j hij a ha₁ ha₂
      have h01 : ∀ x, x ∈ (r 0).support → x ∈ (r 1).support → x = w₂ := fun x h1 h2 ↦
        hpath_split hp₀₁ hw₂_p₀₁ (by simpa [r] using h1) h2
      have h02 : ∀ x, x ∈ (r 0).support → x ∈ (r 2).support → x = w₂ := fun x h1 h2 ↦
        hfirst₂ x (by simpa [r] using h2)
          (p₀₁.support_takeUntil_subset_support hw₂_p₀₁ (by simpa [r] using h1))
      have h12 : ∀ x, x ∈ (r 1).support → x ∈ (r 2).support → x = w₂ := fun x h1 h2 ↦
        hfirst₂ x (by simpa [r] using h2) (p₀₁.support_dropUntil_subset_support hw₂_p₀₁ h1)
      have h3 : ∀ x, x ∈ (r 3).support → (x ∈ p₀₁.support ∨ x ∈ q₂.support) → x = w₂ :=
        fun x h3 hx ↦ (hfirst₃ x (by simpa [r] using h3) hx).trans hw32
      fin_cases i <;> fin_cases j <;> first
        | exact (hij rfl).elim
        | exact h01 a ha₁ ha₂ | exact h01 a ha₂ ha₁
        | exact h02 a ha₁ ha₂ | exact h02 a ha₂ ha₁
        | exact h12 a ha₁ ha₂ | exact h12 a ha₂ ha₁
        | exact h3 a ha₂ (.inl (p₀₁.support_takeUntil_subset_support hw₂_p₀₁
            (by simpa [r] using ha₁)))
        | exact h3 a ha₁ (.inl (p₀₁.support_takeUntil_subset_support hw₂_p₀₁
            (by simpa [r] using ha₂)))
        | exact h3 a ha₂ (.inl (p₀₁.support_dropUntil_subset_support hw₂_p₀₁ ha₁))
        | exact h3 a ha₁ (.inl (p₀₁.support_dropUntil_subset_support hw₂_p₀₁ ha₂))
        | exact h3 a ha₂ (.inr (by simpa [r] using ha₁))
        | exact h3 a ha₁ (.inr (by simpa [r] using ha₂))
    let ι := (Embedding.induce B (G := G)).toHom
    refine ⟨ι w₂, w₂.2, fun i ↦ (r i).map ι,
      fun i ↦ (hr_path i).map hι_inj, fun i z hz ↦ ?_, fun i j hij z hz₁ hz₂ ↦ ?_⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp ((Walk.support_map ι (r i)) ▸ hz); exact a.2
    · obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.mp ((Walk.support_map ι (r i)) ▸ hz₁)
      obtain ⟨a₂, ha₂, heq⟩ := List.mem_map.mp ((Walk.support_map ι (r j)) ▸ hz₂)
      have ha : a₂ = a₁ := Subtype.ext heq; subst ha
      exact congrArg Subtype.val (hr_disj i j hij a₂ ha₁ ha₂)
  · right
    by_cases hw3_q2 : w₃ ∈ q₂.support
    · cases hdrop : q₂.dropUntil w₃ hw3_q2 with
      | nil => exact (hw32 rfl).elim
      | @cons _ b _ hadj r₂ =>
        let S₁ : Set V := Subtype.val '' {z : ↥B | z ∈ p₀₁.support ∨ z ∈ r₂.support}
        let S₂ : Set V := Subtype.val ''
          {z : ↥B | z ∈ (q₂.takeUntil w₃ hw3_q2).support ∨ z ∈ q₃.support}
        have hr₂_sub : ∀ z ∈ r₂.support, z ∈ (q₂.dropUntil w₃ hw3_q2).support ∧ z ≠ w₃ := by
          intro z hz
          have hnd := (hq₂.dropUntil hw3_q2).support_nodup
          rw [hdrop, Walk.support_cons, List.nodup_cons] at hnd
          exact ⟨by rw [hdrop, Walk.support_cons]; exact List.mem_cons_of_mem _ hz,
            fun heq ↦ hnd.1 (heq ▸ hz)⟩
        have hdisj : Disjoint S₁ S₂ := by
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
          have hz : z₂ = z₁ := Subtype.ext heq; subst hz
          rcases hz₂ with hq2t | hq3
          · rcases hz₁ with hp | hr
            · have heq2 := hfirst₂ z₂ (q₂.support_takeUntil_subset_support hw3_q2 hq2t) hp
              exact hw32 (hpath_split hq₂ hw3_q2 (heq2 ▸ hq2t) (Walk.end_mem_support _)).symm
            · exact (hr₂_sub z₂ hr).2 (hpath_split hq₂ hw3_q2 hq2t (hr₂_sub z₂ hr).1)
          · have heq3 : z₂ = w₃ := hfirst₃ z₂ hq3 (hz₁.elim Or.inl fun hr ↦
              .inr (q₂.support_dropUntil_subset_support hw3_q2 (hr₂_sub z₂ hr).1))
            subst heq3
            exact hz₁.elim (fun hp ↦ hw32 (hfirst₂ z₂ hw3_q2 hp)) (fun hr ↦ (hr₂_sub z₂ hr).2 rfl)
        exact ⟨S₁, S₂, fun _ ⟨z, _, h⟩ ↦ h ▸ z.2, fun _ ⟨z, _, h⟩ ↦ h ▸ z.2, hdisj,
          connected_induce_union_walk_img p₀₁ r₂ hw₂_p₀₁ (Walk.end_mem_support r₂),
          connected_induce_union_walk_img (q₂.takeUntil w₃ hw3_q2) q₃
            (Walk.end_mem_support _) (Walk.end_mem_support _),
          ⟨b.1, ⟨b, .inr (Walk.start_mem_support r₂), rfl⟩,
            w₃.1, ⟨w₃, .inr (Walk.end_mem_support q₃), rfl⟩, hadj.symm⟩,
          0, 1, 2, 3, by decide,
          ⟨⟨y 0, hy 0⟩, .inl (Walk.start_mem_support _), rfl⟩,
          ⟨⟨y 1, hy 1⟩, .inl (Walk.end_mem_support _), rfl⟩,
          ⟨⟨y 2, hy 2⟩, .inl (Walk.start_mem_support _), rfl⟩,
          ⟨⟨y 3, hy 3⟩, .inr (Walk.start_mem_support _), rfl⟩⟩
    · have hw3_p01 : w₃ ∈ p₀₁.support := hw₃_hit.resolve_right hw3_q2
      have hq23_disj : ∀ z ∈ q₂.support, z ∉ q₃.support := fun z hz2 hz3 ↦
        hw3_q2 ((hfirst₃ z hz3 (.inr hz2)) ▸ hz2)
      have hsplit_mem : w₃ ∈ (p₀₁.takeUntil w₂ hw₂_p₀₁).support ∨
          w₃ ∈ (p₀₁.dropUntil w₂ hw₂_p₀₁).support := by
        have hm : w₃ ∈ ((p₀₁.takeUntil w₂ hw₂_p₀₁).append (p₀₁.dropUntil w₂ hw₂_p₀₁)).support :=
          (p₀₁.take_spec hw₂_p₀₁).symm ▸ hw3_p01
        exact (Walk.mem_support_append_iff _ _).mp hm
      rcases hsplit_mem with hw3_before | hw3_after
      · have hw2_drop : w₂ ∈ (p₀₁.dropUntil w₃ hw3_p01).support := by
          have hm : w₂ ∈ ((p₀₁.takeUntil w₃ hw3_p01).append (p₀₁.dropUntil w₃ hw3_p01)).support :=
            (p₀₁.take_spec hw3_p01).symm ▸ hw₂_p₀₁
          exact ((Walk.mem_support_append_iff _ _).mp hm).resolve_left fun ht ↦
            hw32 (mem_takeUntil_antisymm hw3_p01 hw₂_p₀₁ hw3_before ht)
        obtain ⟨S₁, S₂, h1, h2, hd, hc1, hc2, he, ha, hc, hb, hd'⟩ :=
          split_of_ordered_hits_on_path p₀₁ hp₀₁ q₃ q₂ hw3_p01 hw32 hw2_drop
            (fun z hz hp ↦ hfirst₃ z hz (.inl hp)) hfirst₂ (fun z hz3 hz2 ↦ hq23_disj z hz2 hz3)
        exact ⟨S₁, S₂, h1, h2, hd, hc1, hc2, he, 0, 3, 1, 2, by decide, ha, hc, hb, hd'⟩
      · obtain ⟨S₁, S₂, h1, h2, hd, hc1, hc2, he, ha, hc, hb, hd'⟩ :=
          split_of_ordered_hits_on_path p₀₁ hp₀₁ q₂ q₃ hw₂_p₀₁ (Ne.symm hw32) hw3_after
            hfirst₂ (fun z hz hp ↦ hfirst₃ z hz (.inl hp)) hq23_disj
        exact ⟨S₁, S₂, h1, h2, hd, hc1, hc2, he, 0, 2, 1, 3, by decide, ha, hc, hb, hd'⟩

/-- **Pure combinatorial $K_5$-minor dichotomy**: every simple graph containing $K_5$ as a
graph minor contains either $K_5$ as a topological minor or $K_{3,3}$ as a graph minor. -/
theorem isTopologicalMinor_k5_or_isMinor_k33 {G : SimpleGraph V}
    (h : IsMinor (completeGraph (Fin 5)) G) :
    IsTopologicalMinor (completeGraph (Fin 5)) G ∨
      IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  classical
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp h
  have hex : ∀ p : {q : Fin 5 × Fin 5 // q.1 < q.2},
      ∃ a ∈ B p.1.1, ∃ b ∈ B p.1.2, G.Adj a b := fun p ↦ hB.exists_adj (ne_of_lt p.2)
  let x : ∀ {u v : Fin 5}, u ≠ v → V := fun {u v} huv ↦
    if hlt : u < v then (hex ⟨(u, v), hlt⟩).choose
    else (hex ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) huv.symm⟩).choose_spec.2.choose
  have hx_mem : ∀ {u v : Fin 5} (huv : u ≠ v), x huv ∈ B u := fun {u v} huv ↦ by
    dsimp [x]; split_ifs with hlt
    · exact (hex ⟨(u, v), hlt⟩).choose_spec.1
    · exact (hex ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) huv.symm⟩).choose_spec.2.choose_spec.1
  have hx_adj : ∀ {u v : Fin 5} (huv : u ≠ v), G.Adj (x huv) (x huv.symm) := fun {u v} huv ↦ by
    dsimp [x]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [dite_eq_left hlt, dite_eq_right (not_lt.mpr (le_of_lt hlt))]
      exact (hex ⟨(u, v), hlt⟩).choose_spec.2.choose_spec.2
    · rw [dite_eq_right (not_lt.mpr (le_of_lt hgt)), dite_eq_left hgt]
      exact (hex ⟨(v, u), hgt⟩).choose_spec.2.choose_spec.2.symm
  let y (i : Fin 5) (k : Fin 4) : V := x (i.succAbove_ne k).symm
  have hy (i : Fin 5) (k : Fin 4) : y i k ∈ B i := hx_mem (i.succAbove_ne k).symm
  have hdich (i : Fin 5) := exists_center_paths_or_split_fin4 (hB.connected i) (y i) (hy i)
  by_cases hsplit : ∃ i : Fin 5, ∃ (S₁ S₂ : Set V), S₁ ⊆ B i ∧ S₂ ⊆ B i ∧ Disjoint S₁ S₂ ∧
      (G.induce S₁).Connected ∧ (G.induce S₂).Connected ∧ (∃ a ∈ S₁, ∃ b ∈ S₂, G.Adj a b) ∧
      ∃ (k₁ k₂ l₁ l₂ : Fin 4), List.Nodup [k₁, k₂, l₁, l₂] ∧
        y i k₁ ∈ S₁ ∧ y i k₂ ∈ S₁ ∧ y i l₁ ∈ S₂ ∧ y i l₂ ∈ S₂
  · right
    obtain ⟨i₀, S₁, S₂, hS₁, hS₂, hSdisj, hS₁c, hS₂c, ⟨a₀, ha₀, b₀, hb₀, hab⟩,
      k₁, k₂, l₁, l₂, hnd, hk₁, hk₂, hl₁, hl₂⟩ := hsplit
    let u₁ := i₀.succAbove k₁; let u₂ := i₀.succAbove k₂
    let u₃ := i₀.succAbove l₁; let u₄ := i₀.succAbove l₂
    have hnd_u : List.Nodup [i₀, u₁, u₂, u₃, u₄] := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
      refine ⟨⟨(i₀.succAbove_ne k₁).symm, (i₀.succAbove_ne k₂).symm,
          (i₀.succAbove_ne l₁).symm, (i₀.succAbove_ne l₂).symm⟩,
        ⟨i₀.succAbove_right_injective.ne hnd.1.1, i₀.succAbove_right_injective.ne hnd.1.2.1,
          i₀.succAbove_right_injective.ne hnd.1.2.2⟩,
        ⟨i₀.succAbove_right_injective.ne hnd.2.1.1, i₀.succAbove_right_injective.ne hnd.2.1.2⟩,
        i₀.succAbove_right_injective.ne hnd.2.2.1, not_false, List.nodup_nil⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_u
    let M : Fin 3 ⊕ Fin 3 → Set V
      | Sum.inl 0 => S₂ | Sum.inl 1 => B u₁ | Sum.inl 2 => B u₂
      | Sum.inr 0 => S₁ | Sum.inr 1 => B u₃ | Sum.inr 2 => B u₄
    let tag : Fin 3 ⊕ Fin 3 → Fin 5
      | Sum.inl 0 => i₀ | Sum.inl 1 => u₁ | Sum.inl 2 => u₂
      | Sum.inr 0 => i₀ | Sum.inr 1 => u₃ | Sum.inr 2 => u₄
    have hM_sub : ∀ z, M z ⊆ B (tag z) := by
      rintro (a | a) <;> fin_cases a <;> first | exact hS₂ | exact hS₁ | exact Set.Subset.rfl
    refine (isMinor_iff _ _).mpr ⟨M, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (a | a) <;> fin_cases a <;> first | exact ⟨b₀, hb₀⟩ | exact ⟨a₀, ha₀⟩ |
        exact hB.nonempty _
    · rintro (a | a) <;> fin_cases a <;> first | exact hS₂c | exact hS₁c | exact hB.connected _
    · intro a b hab_ne
      by_cases htag : tag a = tag b
      · rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
          simp only [tag] at htag <;>
          first
          | exact (hab_ne rfl).elim
          | exact hSdisj | exact hSdisj.symm
          | exact (hnd_u.1.1 htag).elim | exact (hnd_u.1.1 htag.symm).elim
          | exact (hnd_u.1.2.1 htag).elim | exact (hnd_u.1.2.1 htag.symm).elim
          | exact (hnd_u.1.2.2.1 htag).elim | exact (hnd_u.1.2.2.1 htag.symm).elim
          | exact (hnd_u.1.2.2.2 htag).elim | exact (hnd_u.1.2.2.2 htag.symm).elim
          | exact (hnd_u.2.1.1 htag).elim | exact (hnd_u.2.1.1 htag.symm).elim
          | exact (hnd_u.2.1.2.1 htag).elim | exact (hnd_u.2.1.2.1 htag.symm).elim
          | exact (hnd_u.2.1.2.2 htag).elim | exact (hnd_u.2.1.2.2 htag.symm).elim
          | exact (hnd_u.2.2.1.1 htag).elim | exact (hnd_u.2.2.1.1 htag.symm).elim
          | exact (hnd_u.2.2.1.2 htag).elim | exact (hnd_u.2.2.1.2 htag.symm).elim
          | exact (hnd_u.2.2.2.1 htag).elim | exact (hnd_u.2.2.2.1 htag.symm).elim
      · exact (hB.disjoint htag).mono (hM_sub a) (hM_sub b)
    · have hpair : ∀ (a b : Fin 3), ∃ v₁ ∈ M (Sum.inl a), ∃ v₂ ∈ M (Sum.inr b), G.Adj v₁ v₂ := by
        intro a b; fin_cases a <;> fin_cases b
        · exact ⟨b₀, hb₀, a₀, ha₀, hab.symm⟩
        · exact ⟨y i₀ l₁, hl₁, x (i₀.succAbove_ne l₁), hx_mem (i₀.succAbove_ne l₁),
            hx_adj (i₀.succAbove_ne l₁).symm⟩
        · exact ⟨y i₀ l₂, hl₂, x (i₀.succAbove_ne l₂), hx_mem (i₀.succAbove_ne l₂),
            hx_adj (i₀.succAbove_ne l₂).symm⟩
        · exact ⟨x (i₀.succAbove_ne k₁), hx_mem (i₀.succAbove_ne k₁), y i₀ k₁, hk₁,
            hx_adj (i₀.succAbove_ne k₁)⟩
        · exact hB.exists_adj hnd_u.2.1.2.1
        · exact hB.exists_adj hnd_u.2.1.2.2
        · exact ⟨x (i₀.succAbove_ne k₂), hx_mem (i₀.succAbove_ne k₂), y i₀ k₂, hk₂,
            hx_adj (i₀.succAbove_ne k₂)⟩
        · exact hB.exists_adj hnd_u.2.2.1.1
        · exact hB.exists_adj hnd_u.2.2.1.2
      rintro (a | b) (a' | b') hadj
      · simp at hadj
      · exact hpair a b'
      · obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := hpair a' b; exact ⟨v₂, hv₂, v₁, hv₁, h12.symm⟩
      · simp at hadj
  · left
    have hstar : ∀ i : Fin 5, ∃ (c : V), c ∈ B i ∧ ∃ q : ∀ k : Fin 4, G.Walk c (y i k),
        (∀ k, (q k).IsPath) ∧ (∀ k z, z ∈ (q k).support → z ∈ B i) ∧
        ∀ k₁ k₂, k₁ ≠ k₂ → ∀ z, z ∈ (q k₁).support → z ∈ (q k₂).support → z = c := fun i ↦
      (hdich i).resolve_right fun h ↦ hsplit ⟨i, h⟩
    let c (i : Fin 5) : V := (hstar i).choose
    have hc_mem (i : Fin 5) : c i ∈ B i := (hstar i).choose_spec.1
    let q (i : Fin 5) (k : Fin 4) : G.Walk (c i) (y i k) := (hstar i).choose_spec.2.choose k
    have hq_path (i : Fin 5) (k : Fin 4) : (q i k).IsPath :=
      (hstar i).choose_spec.2.choose_spec.1 k
    have hq_B (i : Fin 5) (k : Fin 4) {z : V} (hz : z ∈ (q i k).support) : z ∈ B i :=
      (hstar i).choose_spec.2.choose_spec.2.1 k z hz
    have hq_disj (i : Fin 5) {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂) {z : V}
        (h1 : z ∈ (q i k₁).support) (h2 : z ∈ (q i k₂).support) : z = c i :=
      (hstar i).choose_spec.2.choose_spec.2.2 k₁ k₂ hne z h1 h2
    have hc_inj : Function.Injective c := fun i j hij ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) (hc_mem i) (hij ▸ hc_mem j)
    let idx {i j : Fin 5} (hij : i ≠ j) : Fin 4 := (Fin.exists_succAbove_eq hij.symm).choose
    have hidx {i j : Fin 5} (hij : i ≠ j) : i.succAbove (idx hij) = j :=
      (Fin.exists_succAbove_eq hij.symm).choose_spec
    have hidx_inj : ∀ {i j₁ j₂ : Fin 5} (h₁ : i ≠ j₁) (h₂ : i ≠ j₂),
        idx h₁ = idx h₂ → j₁ = j₂ := fun h₁ h₂ heq ↦ by rw [← hidx h₁, ← hidx h₂, heq]
    have hy_idx : ∀ {i j : Fin 5} (hij : i ≠ j), y i (idx hij) = x hij := fun {i j} hij ↦ by
      dsimp [y]; have h := hidx hij; generalize idx hij = k at h ⊢; subst h; rfl
    let q' {i j : Fin 5} (hij : i ≠ j) : G.Walk (c i) (x hij) :=
      (q i (idx hij)).copy rfl (hy_idx hij)
    have hq'_path : ∀ {i j : Fin 5} (hij : i ≠ j), (q' hij).IsPath := fun {i _} hij ↦ by
      simpa [q'] using hq_path i (idx hij)
    have hq'_B : ∀ {i j : Fin 5} (hij : i ≠ j) {z : V}, z ∈ (q' hij).support → z ∈ B i :=
      fun {i _} hij z hz ↦ hq_B i (idx hij) (by simpa [q'] using hz)
    let P : ∀ ⦃u v : Fin 5⦄, (completeGraph (Fin 5)).Adj u v → G.Walk (c u) (c v) :=
      fun u v huv ↦ (q' huv).append (Walk.cons (hx_adj huv) (q' huv.symm).reverse)
    have hP_sub : ∀ ⦃u v : Fin 5⦄ (huv : u ≠ v) {z : V}, z ∈ (P huv).support →
        (z ∈ (q' huv).support ∧ z ∈ B u) ∨ (z ∈ (q' huv.symm).support ∧ z ∈ B v) := by
      intro u v huv z hz
      dsimp [P] at hz
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
        Walk.support_reverse, List.mem_reverse] at hz
      rcases hz with h1 | rfl | h2
      · exact .inl ⟨h1, hq'_B huv h1⟩
      · exact .inl ⟨Walk.end_mem_support _, hq'_B huv (Walk.end_mem_support _)⟩
      · exact .inr ⟨h2, hq'_B huv.symm h2⟩
    refine (isTopologicalMinor_iff _ _).mpr ⟨c, IsTopologicalMinorModel.of_unsymmetrized hc_inj P
      (fun u v huv ↦ ?_) (fun u v huv w hw ↦ ?_) (fun u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂ ↦ ?_)⟩
    · have hdisj_uv := Set.disjoint_left.mp (hB.disjoint huv)
      have hrhs : (Walk.cons (hx_adj huv) (q' huv.symm).reverse).IsPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨(hq'_path huv.symm).reverse, fun hm ↦ ?_⟩
        rw [Walk.support_reverse, List.mem_reverse] at hm
        exact hdisj_uv (hq'_B huv (Walk.end_mem_support _)) (hq'_B huv.symm hm)
      rw [Walk.isPath_append']
      refine ⟨(hq'_path huv).dropLast, hrhs, fun z hz₁ hz₂ ↦ ?_⟩
      have hnd := (hq'_path huv).support_nodup
      have hlt : (q' huv).support.dropLast ++ [x huv] = (q' huv).support := by simp
      rw [← hlt, List.nodup_append] at hnd
      have hdrop : z ∈ (q' huv).support ∧ z ≠ x huv :=
        ⟨hlt ▸ List.mem_append_left _ hz₁,
          fun heq ↦ hnd.2.2 z hz₁ (x huv) (List.mem_singleton.mpr rfl) heq⟩
      rw [Walk.support_cons, List.mem_cons] at hz₂
      exact hz₂.elim (fun h ↦ hdrop.2 h) fun hz₂' ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hz₂'
        exact hdisj_uv (hq'_B huv hdrop.1) (hq'_B huv.symm hz₂')
    · rcases hP_sub huv hw with ⟨-, hBu⟩ | ⟨-, hBv⟩
      · left; by_contra hwu; exact Set.disjoint_left.mp (hB.disjoint hwu) (hc_mem w) hBu
      · right; by_contra hwv; exact Set.disjoint_left.mp (hB.disjoint hwv) (hc_mem w) hBv
    · rcases hP_sub h₁ hz₁ with ⟨hzq₁, hBu₁⟩ | ⟨hzq₁, hBv₁⟩ <;>
      rcases hP_sub h₂ hz₂ with ⟨hzq₂, hBu₂⟩ | ⟨hzq₂, hBv₂⟩
      · have hu : u₁ = u₂ := by
          by_contra h; exact Set.disjoint_left.mp (hB.disjoint h) hBu₁ hBu₂
        subst hu
        have hz := hq_disj u₁ (fun heq ↦ hne ((hidx_inj h₁ h₂ heq) ▸ rfl))
          (by simpa [q'] using hzq₁) (by simpa [q'] using hzq₂)
        exact ⟨.inl hz, .inl hz⟩
      · have hu : u₁ = v₂ := by
          by_contra h; exact Set.disjoint_left.mp (hB.disjoint h) hBu₁ hBv₂
        subst hu
        have hz := hq_disj u₁ (fun heq ↦ hne (by rw [hidx_inj h₁ h₂.symm heq]; exact Sym2.eq_swap))
          (by simpa [q'] using hzq₁) (by simpa [q'] using hzq₂)
        exact ⟨.inl hz, .inr hz⟩
      · have hv : v₁ = u₂ := by
          by_contra h; exact Set.disjoint_left.mp (hB.disjoint h) hBv₁ hBu₂
        subst hv
        have hz := hq_disj v₁ (fun heq ↦ hne (by rw [hidx_inj h₁.symm h₂ heq]; exact Sym2.eq_swap))
          (by simpa [q'] using hzq₁) (by simpa [q'] using hzq₂)
        exact ⟨.inr hz, .inl hz⟩
      · have hv : v₁ = v₂ := by
          by_contra h; exact Set.disjoint_left.mp (hB.disjoint h) hBv₁ hBv₂
        subst hv
        have hz := hq_disj v₁ (fun heq ↦ hne ((hidx_inj h₁.symm h₂.symm heq) ▸ rfl))
          (by simpa [q'] using hzq₁) (by simpa [q'] using hzq₂)
        exact ⟨.inr hz, .inr hz⟩

end

end Papers.arxiv_2012_03155
