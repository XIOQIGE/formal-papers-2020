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
public import Papers.arxiv_2012_03155.WagnerK33Decomp
public import Papers.arxiv_2012_03155.WagnerK33Planar

import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Wagner's $K_{3,3}$ Decomposition and the $\frac{9}{4} n$ Lower Bound

This module completes the lower-bound half of the $K_{3,3}$-minor saturation theorem from
Max Aires, *Saturation Numbers for Minors*, completely under standard Lean axioms (zero
megatheorems):

1. `isVertexConnected_three_k33`: $K_{3,3}$ is `3`-vertex-connected.
2. `isVertexConnected_two_of_isMinorSaturated_k33`: every finite $\mathcal{M}(K_{3,3})$-saturated
   graph on at least `3` vertices is `2`-vertex-connected.
3. `IsWagnerK33Constructible` and `isWagnerK33Constructible_of_isMinorSaturated_k33`: Wagner's
   1937 decomposition of edge-maximal $K_{3,3}$-minor-free graphs by recursively gluing $K_5$ and
   maximal planar graphs along a common edge.
4. `wagner_k33_edge_lower_bound` and `minorSat_k33_lower`: the sharp potential inequality
   `9 * |V| + b(G) ≤ 4 * |E(G)| + 15` and the resulting lower bound
   `9 * n ≤ 4 * minorSat n K_{3,3} + 15` for every `n : ℕ`.
-/

namespace Papers.arxiv_2012_03155

open SimpleGraph

public section

universe u

variable {V V' W : Type*}

/-! ### 1. Connectivity of $K_{3,3}$ and Basic Graph-Minor Helpers -/

private lemma isMinorSaturated_free {H : SimpleGraph W} {G : SimpleGraph V}
    (hsat : IsMinorSaturated H G) : ¬ IsMinor H G :=
  (isMinorSaturated_iff.mp hsat).1

private lemma isMinorSaturated_add {H : SimpleGraph W} {G : SimpleGraph V}
    (hsat : IsMinorSaturated H G) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    IsMinor H (G ⊔ SimpleGraph.edge u v) :=
  (isMinorSaturated_iff.mp hsat).2 hne hnadj

private lemma sup_edge_adj_cases {G : SimpleGraph V} {x y a b : V}
    (h : (G ⊔ SimpleGraph.edge x y).Adj a b) :
    G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have h' : G.Adj a b ∨ ((a = x ∧ b = y ∨ a = y ∧ b = x) ∧ a ≠ b) := by
    simpa [sup_adj, SimpleGraph.edge_adj] using h
  exact h'.elim Or.inl fun ⟨h1, _⟩ ↦ h1.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)

private def isoSupEdge' {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (u v : V) :
    (G ⊔ SimpleGraph.edge u v) ≃g (G' ⊔ SimpleGraph.edge (e u) (e v)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [sup_adj, SimpleGraph.edge_adj, e.map_rel_iff, RelIso.coe_fn_toEquiv,
      ne_eq, e.injective.eq_iff]

private lemma exists_adj_of_walk_exit {H : SimpleGraph W} {S : Set W} {a b : W}
    (p : H.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u v : W, u ∈ S ∧ v ∉ S ∧ H.Adj u v := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ huv _ ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, v, ha, hv, huv⟩

private lemma connected_union_of_adj' {G : SimpleGraph V} {A B : Set V}
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) :
    (G.induce (A ∪ B)).Connected := by
  have _ : Nonempty ↥(A ∪ B) := ⟨⟨a, Or.inl ha⟩⟩
  have hlift : ∀ {S : Set V} (hS : S ⊆ A ∪ B) {x y : S}, (G.induce S).Reachable x y →
      (G.induce (A ∪ B)).Reachable ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩ := by
    intro S hS x y ⟨p⟩
    induction p with
    | nil => exact .refl _
    | @cons p₁ p₂ _ h12 _ ih =>
      exact (show (G.induce (A ∪ B)).Adj ⟨p₁.1, hS p₁.2⟩ ⟨p₂.1, hS p₂.2⟩ from
        h12).reachable.trans ih
  have htoa : ∀ x : ↥(A ∪ B), (G.induce (A ∪ B)).Reachable x ⟨a, Or.inl ha⟩ := by
    rintro ⟨x, hxA | hxB⟩
    · exact hlift Set.subset_union_left (hA ⟨x, hxA⟩ ⟨a, ha⟩)
    · exact (hlift Set.subset_union_right (hB ⟨x, hxB⟩ ⟨b, hb⟩)).trans
        (show (G.induce (A ∪ B)).Adj ⟨b, Or.inr hb⟩ ⟨a, Or.inl ha⟩ from hab.symm).reachable
  exact ⟨fun x y ↦ (htoa x).trans (htoa y).symm⟩

private lemma connected_singleton' {G : SimpleGraph V} (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  have _ : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  exact ⟨fun a b ↦ by rw [show a = b from Subtype.ext (a.2.trans b.2.symm)]⟩

private lemma card_coe_finset_set (s : Finset V) [Fintype ↥(s : Set V)] :
    Fintype.card ↥(s : Set V) = s.card := by
  have e : ↥(s : Set V) ≃ ↥s := Equiv.refl _
  rw [Fintype.card_congr e, Fintype.card_coe]

private lemma ncard_edgeSet_eq_card_edgeFinset'' [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

private lemma iso_ncard_edgeSet_eq' [Finite V] [Finite V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    G.edgeSet.ncard = G'.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite V'
  rw [ncard_edgeSet_eq_card_edgeFinset'', ncard_edgeSet_eq_card_edgeFinset'']
  refine Finset.card_bij (fun s _ ↦ s.map e)
    (fun s hs ↦ by induction s using Sym2.ind with
      | _ x y => rw [mem_edgeFinset] at hs ⊢; exact (e.map_rel_iff).mpr hs)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
    (fun s hs ↦ by induction s using Sym2.ind with
      | _ x y => exact ⟨s(e.symm x, e.symm y), by
          rw [mem_edgeFinset] at hs ⊢; exact (e.symm.map_rel_iff).mpr hs, by simp⟩)

private lemma twice_ncard_edgeSet_top [Fintype V] :
    2 * (⊤ : SimpleGraph V).edgeSet.ncard = Fintype.card V * (Fintype.card V - 1) := by
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset'', ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := fun v ↦ by
    rw [SimpleGraph.degree, show (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v by
      ext w; simp [ne_comm], Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  simp [hdeg]

private lemma encard_pair_lt_three (x y : V) : ({x, y} : Set V).encard < 3 := by
  have h1 := Set.encard_insert_le ({y} : Set V) x; rw [Set.encard_singleton] at h1
  exact lt_of_le_of_lt h1 (by norm_num)

private lemma k33_ne_bot : completeBipartiteGraph (Fin 3) (Fin 3) ≠ ⊥ := fun h ↦ by
  have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 0) :=
    Or.inl ⟨rfl, rfl⟩
  rw [h] at hadj; exact hadj

/-- The complete bipartite graph $K_{3,3}$ is `3`-vertex-connected. -/
theorem isVertexConnected_three_k33 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsVertexConnected 3 := by
  refine (isVertexConnected_three_iff_pair _).mpr ⟨by simp, fun u v ↦ ?_⟩
  have hcard_uv : ({u, v} : Finset (Fin 3 ⊕ Fin 3)).card ≤ 2 := Finset.card_le_two
  have hcardL : (Finset.univ.image (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)).card = 3 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective]; simp
  have hcardR : (Finset.univ.image (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)).card = 3 := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp
  obtain ⟨x, hxL, hxuv⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega :
    ({u, v} : Finset (Fin 3 ⊕ Fin 3)).card <
      (Finset.univ.image (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)).card)
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxL
  obtain ⟨y, hyR, hyuv⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega :
    ({u, v} : Finset (Fin 3 ⊕ Fin 3)).card <
      (Finset.univ.image (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)).card)
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hyR
  have ha : Sum.inl a ∉ ({u, v} : Set (Fin 3 ⊕ Fin 3)) := by simpa using hxuv
  have hb : Sum.inr b ∉ ({u, v} : Set (Fin 3 ⊕ Fin 3)) := by simpa using hyuv
  have _ : Nonempty ↥(({u, v} : Set (Fin 3 ⊕ Fin 3))ᶜ) := ⟨⟨Sum.inl a, ha⟩⟩
  have hab : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({u, v}ᶜ : Set _)).Adj
      ⟨Sum.inl a, ha⟩ ⟨Sum.inr b, hb⟩ := Or.inl ⟨rfl, rfl⟩
  have hto : ∀ w : ↥(({u, v} : Set (Fin 3 ⊕ Fin 3))ᶜ),
      ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({u, v}ᶜ : Set _)).Reachable
        w ⟨Sum.inl a, ha⟩ := by
    rintro ⟨i | j, hw⟩
    · exact (show ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({u, v}ᶜ : Set _)).Adj
        ⟨Sum.inl i, hw⟩ ⟨Sum.inr b, hb⟩ from Or.inl ⟨rfl, rfl⟩).reachable.trans hab.symm.reachable
    · exact (show ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({u, v}ᶜ : Set _)).Adj
        ⟨Sum.inr j, hw⟩ ⟨Sum.inl a, ha⟩ from Or.inr ⟨rfl, rfl⟩).reachable
  exact ⟨fun x y ↦ (hto x).trans (hto y).symm⟩

/-- Deleting a simplicial vertex whose neighbors lie in `{x, y}` with `G.Adj x y` preserves
having a $K_{3,3}$ minor, since every vertex of $K_{3,3}$ has degree `3`. -/
private lemma isMinor_k33_induce_compl_of_simplicial_two {G : SimpleGraph V} {v x y : V}
    (hxy : G.Adj x y) (hnb : ∀ z : V, G.Adj v z → z = x ∨ z = y)
    (hmin : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce ({v}ᶜ : Set V)) := by
  classical
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
  have hdeg_branch : ∀ w : Fin 3 ⊕ Fin 3, v ∈ B w → ∃ z ∈ B w, G.Adj v z := by
    intro w hv
    by_contra hno; push Not at hno
    have hsing : ∀ a ∈ B w, a = v := fun a ha ↦ by
      obtain ⟨p⟩ := hB.connected w ⟨v, hv⟩ ⟨a, ha⟩
      cases p with | nil => rfl | @cons _ z _ hvz _ => exact (hno z.1 z.2 hvz).elim
    let nbr : Fin 3 → Fin 3 ⊕ Fin 3 := fun i ↦
      match w with | Sum.inl _ => Sum.inr i | Sum.inr _ => Sum.inl i
    have hnbr_adj : ∀ i, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj w (nbr i) := by
      intro i; cases w <;> simp [nbr]
    have hnbr_inj : Function.Injective nbr := by
      intro i j hij; cases w with
      | inl _ => exact Sum.inr.inj hij
      | inr _ => exact Sum.inl.inj hij
    have hex_b : ∀ i : Fin 3, ∃ b ∈ B (nbr i), b = x ∨ b = y := fun i ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := hB.exists_adj (hnbr_adj i)
      rw [hsing a ha] at hab; exact ⟨b, hb, hnb b hab⟩
    obtain ⟨b0, hb0, h0⟩ := hex_b 0; obtain ⟨b1, hb1, h1⟩ := hex_b 1
    obtain ⟨b2, hb2, h2⟩ := hex_b 2
    have hdisj : ∀ {i j : Fin 3}, i ≠ j → Disjoint (B (nbr i)) (B (nbr j)) :=
      fun hij ↦ hB.disjoint (fun heq ↦ hij (hnbr_inj heq))
    rcases h0 with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    all_goals first
      | exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) hb0 (h1 ▸ hb1)
      | exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 2)) hb0 (h2 ▸ hb2)
      | exact Set.disjoint_left.mp (hdisj (by decide : (1 : Fin 3) ≠ 2))
          (h1 ▸ hb1) (h2 ▸ hb2)
  have hpair_adj : ∀ {a b : V}, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b := fun ha hb hab ↦ by
    rcases hnb _ ha with h1 | h1 <;> rcases hnb _ hb with h2 | h2
    · exact (hab (h1.trans h2.symm)).elim
    · rw [h1, h2]; exact hxy
    · rw [h1, h2]; exact hxy.symm
    · exact (hab (h1.trans h2.symm)).elim
  have hbypass : ∀ {S : Set V} {a b : S} (p : (G.induce S).Walk a b) (ha : a.1 ≠ v) (hb : b.1 ≠ v),
      (G.induce (S \ {v})).Reachable ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, hb⟩ := by
    intro S a b p ha hb
    suffices ∀ (k : ℕ) (p₁ p₂ : S) (q : (G.induce S).Walk p₁ p₂), q.length ≤ k →
        (h1 : p₁.1 ≠ v) → (h2 : p₂.1 ≠ v) →
        (G.induce (S \ {v})).Reachable ⟨p₁.1, p₁.2, h1⟩ ⟨p₂.1, p₂.2, h2⟩ from
      this p.length a b p le_rfl ha hb
    intro k; induction k with
    | zero => intro _ _ q hlen _ _; cases q with | nil => exact .refl _ | cons _ _ => simp at hlen
    | succ k ih =>
      intro p₁ p₂ q hlen h1 h2
      cases q with
      | nil => exact .refl _
      | @cons p₁ z p₂ h1z q' =>
        simp only [Walk.length_cons, Nat.add_le_add_iff_right] at hlen
        by_cases hzv : z.1 = v
        · cases q' with
          | nil => exact (h2 hzv).elim
          | @cons _ u p₂ hzu q'' =>
            have hvp1 : G.Adj v p₁.1 := (hzv ▸ (show G.Adj p₁.1 z.1 from h1z)).symm
            have hvu : G.Adj v u.1 := hzv ▸ (show G.Adj z.1 u.1 from hzu)
            have hu : u.1 ≠ v := hvu.ne'
            have hstep : (G.induce (S \ {v})).Reachable ⟨p₁.1, p₁.2, h1⟩ ⟨u.1, u.2, hu⟩ :=
              if hEq : p₁.1 = u.1 then
                by rw [show (⟨p₁.1, p₁.2, h1⟩ : ↥(S \ {v})) = ⟨u.1, u.2, hu⟩ from Subtype.ext hEq]
              else (show (G.induce (S \ {v})).Adj ⟨p₁.1, p₁.2, h1⟩ ⟨u.1, u.2, hu⟩ from
                hpair_adj hvp1 hvu hEq).reachable
            simp only [Walk.length_cons] at hlen
            exact hstep.trans (ih u p₂ q'' (by omega) hu h2)
        · exact (show (G.induce (S \ {v})).Adj ⟨p₁.1, p₁.2, h1⟩ ⟨z.1, z.2, hzv⟩ from
            h1z).reachable.trans (ih z p₂ q' hlen hzv h2)
  let B' : Fin 3 ⊕ Fin 3 → Set ({v}ᶜ : Set V) := fun w ↦ {a | a.1 ∈ B w}
  have hne : ∀ w, (B' w).Nonempty := fun w ↦
    if hv : v ∈ B w then
      let ⟨z, hz, hvz⟩ := hdeg_branch w hv; ⟨⟨z, hvz.ne'⟩, hz⟩
    else let ⟨a, ha⟩ := hB.nonempty w; ⟨⟨a, fun h ↦ hv (h ▸ ha)⟩, ha⟩
  refine (isMinor_iff _ _).mpr ⟨B', (isMinorModel_iff _ _ _).mpr ⟨hne, fun w ↦ ?_,
    fun _ _ hne' ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      Set.disjoint_left.mp (hB.disjoint hne') h1 h2,
    fun w₁ w₂ hadj ↦ ?_⟩⟩
  · have _ : Nonempty (B' w) := (hne w).to_subtype
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p⟩ := hB.connected w ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
    obtain ⟨q⟩ := hbypass p a.1.2 b.1.2
    have hmap : ∀ {p₁ p₂ : ↥(B w \ {v})}, (G.induce (B w \ {v})).Walk p₁ p₂ →
        ((G.induce ({v}ᶜ : Set V)).induce (B' w)).Reachable
          ⟨⟨p₁.1, p₁.2.2⟩, p₁.2.1⟩ ⟨⟨p₂.1, p₂.2.2⟩, p₂.2.1⟩ := fun walk ↦ by
      induction walk with
      | nil => exact .refl _
      | @cons q₁ q₂ _ h12 _ ih =>
        exact (show ((G.induce ({v}ᶜ : Set V)).induce (B' w)).Adj
          ⟨⟨q₁.1, q₁.2.2⟩, q₁.2.1⟩ ⟨⟨q₂.1, q₂.2.2⟩, q₂.2.1⟩ from h12).reachable.trans ih
    exact hmap q
  · obtain ⟨a, ha, b, hb, hab⟩ := hB.exists_adj hadj
    by_cases hav : a = v
    · subst a; obtain ⟨z, hz, hvz⟩ := hdeg_branch w₁ ha
      have hzb : z ≠ b := fun h ↦ Set.disjoint_left.mp (hB.disjoint hadj.ne) hz (h ▸ hb)
      exact ⟨⟨z, hvz.ne'⟩, hz, ⟨b, hab.ne'⟩, hb, hpair_adj hvz hab hzb⟩
    · by_cases hbv : b = v
      · subst b; obtain ⟨z, hz, hvz⟩ := hdeg_branch w₂ hb
        have haz : a ≠ z := fun h ↦ Set.disjoint_left.mp (hB.disjoint hadj.ne) ha (h ▸ hz)
        exact ⟨⟨a, hav⟩, ha, ⟨z, hvz.ne'⟩, hz, hpair_adj hab.symm hvz haz⟩
      · exact ⟨⟨a, hav⟩, ha, ⟨b, hbv⟩, hb, hab⟩

/-! ### 2. `2`-Vertex-Connectivity of $\mathcal{M}(K_{3,3})$-Saturated Graphs -/

private lemma connected_of_isMinorSaturated_k33 [Fintype V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V)
    (hsat : IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
    G.Connected := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_contra hnc
  have hnp : ¬ G.Preconnected := fun hp ↦ hnc ⟨hp⟩
  unfold SimpleGraph.Preconnected at hnp; push Not at hnp
  obtain ⟨u₀, v₀, hnr⟩ := hnp
  let C : Set V := {w : V | G.Reachable u₀ w}
  have huC : u₀ ∈ C := .refl u₀
  have hvC : v₀ ∉ C := hnr
  have huv_ne : u₀ ≠ v₀ := fun h ↦ hvC (h ▸ huC)
  let G' : SimpleGraph V := G ⊔ SimpleGraph.edge u₀ v₀
  have hmin := isMinorSaturated_add hsat huv_ne (fun h ↦ hvC h.reachable)
  have hinter1 : (C ∪ {v₀}) ∩ Cᶜ = {v₀} := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun h ↦ ⟨Or.inr h, h ▸ hvC⟩⟩
  have hstep1 := isMinor_induce_or_of_cliqueSum (A₁ := C ∪ {v₀}) (A₂ := Cᶜ)
    isVertexConnected_three_k33
    (by ext w; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto)
    (by rw [hinter1, Set.encard_singleton]; norm_num)
    (fun a b ha hb hab ↦ by rw [hinter1] at ha hb; exact (hab (ha.trans hb.symm)).elim)
    (fun a b hab ↦ by
      rcases sup_edge_adj_cases hab with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases haC : a ∈ C
        · exact Or.inl ⟨Or.inl haC, Or.inl (haC.trans hG.reachable)⟩
        · exact Or.inr ⟨haC, fun hbC ↦ haC (hbC.trans hG.symm.reachable)⟩
      · exact Or.inl ⟨Or.inl huC, Or.inr rfl⟩
      · exact Or.inl ⟨Or.inr rfl, Or.inl huC⟩) hmin
  have hnotR : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G'.induce Cᶜ) := by
    have heq : G'.induce Cᶜ = G.induce Cᶜ := by
      ext a b; change G'.Adj a.1 b.1 ↔ G.Adj a.1 b.1
      refine ⟨fun h ↦ ?_, Or.inl⟩
      rcases sup_edge_adj_cases h with hG | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hG
      · exact (a.2 (h1 ▸ huC)).elim
      · exact (b.2 (h2 ▸ huC)).elim
    rw [heq]; exact fun h ↦ isMinorSaturated_free hsat (h.trans (isMinor_induce G Cᶜ))
  have hminL := hstep1.resolve_right hnotR
  let A₁ : Set ↥(C ∪ {v₀}) := {a | a.1 ∈ C}
  let A₂ : Set ↥(C ∪ {v₀}) := {⟨u₀, Or.inl huC⟩, ⟨v₀, Or.inr rfl⟩}
  have hinter2 : A₁ ∩ A₂ = {⟨u₀, Or.inl huC⟩} := by
    ext a
    simp only [A₁, A₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_right (fun h ↦ hvC (by subst h; exact h1)),
      fun h ↦ ⟨by subst h; exact huC, Or.inl h⟩⟩
  have hstep2 := isMinor_induce_or_of_cliqueSum (A₁ := A₁) (A₂ := A₂) isVertexConnected_three_k33
    (by
      ext a; simp only [A₁, A₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact a.2.elim Or.inl (fun h ↦ Or.inr (Or.inr (Subtype.ext h))))
    (by rw [hinter2, Set.encard_singleton]; norm_num)
    (fun a b ha hb hab ↦ by rw [hinter2] at ha hb; exact (hab (ha.trans hb.symm)).elim)
    (fun a b hab ↦ by
      rcases sup_edge_adj_cases (show G'.Adj a.1 b.1 from hab) with hG | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · by_cases haC : a.1 ∈ C
        · exact Or.inl ⟨haC, haC.trans hG.reachable⟩
        · exact (hG.ne ((a.2.resolve_left haC).trans
            (b.2.resolve_left fun hbC ↦ haC (hbC.trans hG.symm.reachable)).symm)).elim
      · exact Or.inr ⟨Or.inl (Subtype.ext ha), Or.inr (Subtype.ext hb)⟩
      · exact Or.inr ⟨Or.inr (Subtype.ext ha), Or.inl (Subtype.ext hb)⟩) hminL
  rcases hstep2 with hA1 | hA2
  · have hiso : ((G'.induce (C ∪ {v₀})).induce A₁) ≃g G.induce C :=
      { toFun := fun a ↦ ⟨a.1.1, a.2⟩, invFun := fun a ↦ ⟨⟨a.1, Or.inl a.2⟩, a.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {a b} ↦ by
          change G.Adj a.1.1 b.1.1 ↔ G'.Adj a.1.1 b.1.1
          exact ⟨Or.inl, fun h ↦ (sup_edge_adj_cases h).elim id
            (fun h ↦ h.elim (fun ⟨_, hb⟩ ↦ (hvC (hb ▸ b.2)).elim)
              (fun ⟨ha, _⟩ ↦ (hvC (ha ▸ a.2)).elim))⟩ }
    exact isMinorSaturated_free hsat
      (((hiso.isMinor_congr_right).mp hA1).trans (isMinor_induce G C))
  · classical
    have hle := hA2.card_le
    have hinj : Function.Injective (fun a : A₂ ↦ decide (a.1.1 = u₀)) := fun a b hab ↦ by
      rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
      · exact Subtype.ext (ha.trans hb.symm)
      · exact absurd hab (by simp [congrArg Subtype.val ha, congrArg Subtype.val hb, huv_ne.symm])
      · exact absurd hab (by simp [congrArg Subtype.val ha, congrArg Subtype.val hb, huv_ne.symm])
      · exact Subtype.ext (ha.trans hb.symm)
    have hcardA2 : Fintype.card A₂ ≤ 2 := by simpa using Fintype.card_le_of_injective _ hinj
    have hcardK : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by simp
    omega

/-- Every finite $\mathcal{M}(K_{3,3})$-saturated graph on at least `3` vertices is
`2`-vertex-connected. -/
theorem isVertexConnected_two_of_isMinorSaturated_k33 [Fintype V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V)
    (hsat : IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
    G.IsVertexConnected 2 := by
  classical
  have hconn : G.Connected := connected_of_isMinorSaturated_k33 hcard hsat
  refine (isVertexConnected_two_iff_card G).mpr ⟨hcard, fun x ↦ ?_⟩
  have _ : Nonempty ↥(({x} : Set V)ᶜ) := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.erase x).card by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega)
    exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩⟩
  by_contra hnc
  have hnp : ¬ (G.induce ({x}ᶜ : Set V)).Preconnected := fun hp ↦ hnc ⟨hp⟩
  unfold SimpleGraph.Preconnected at hnp; push Not at hnp
  obtain ⟨a₀, b₀, hnr⟩ := hnp
  let A' : Set V := {w : V | ∃ hw : w ≠ x, (G.induce ({x}ᶜ : Set V)).Reachable a₀ ⟨w, hw⟩}
  let B' : Set V := ({x}ᶜ : Set V) \ A'
  have ha₀ : a₀.1 ∈ A' := ⟨a₀.2, .refl a₀⟩
  have hb₀ : b₀.1 ∈ B' := ⟨b₀.2, fun ⟨_, hr⟩ ↦ hnr hr⟩
  have hxA : x ∉ A' := fun ⟨hx, _⟩ ↦ hx rfl
  have hxB : x ∉ B' := fun ⟨hx, _⟩ ↦ hx rfl
  have hnoAB : ∀ ⦃u v : V⦄, u ∈ A' → v ∈ B' → ¬ G.Adj u v := fun u v ⟨hu, hru⟩ ⟨hv, hvnA⟩ huv ↦
    hvnA ⟨hv, hru.trans (show (G.induce ({x}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv).reachable⟩
  have hexA : ∃ a ∈ A', G.Adj x a := by
    obtain ⟨p⟩ := hconn a₀.1 x
    obtain ⟨u, v, huA, hvnA, huv⟩ := exists_adj_of_walk_exit p ha₀ hxA
    exact ⟨u, huA, (by_contra fun hne' ↦ hnoAB huA ⟨hne', hvnA⟩ huv : v = x) ▸ huv.symm⟩
  have hexB : ∃ b ∈ B', G.Adj x b := by
    obtain ⟨p⟩ := hconn b₀.1 x
    obtain ⟨u, v, huB, hvnB, huv⟩ := exists_adj_of_walk_exit p hb₀ hxB
    exact ⟨u, huB, (by_contra fun hne' ↦
      hnoAB (by_contra fun hvnA ↦ hvnB ⟨hne', hvnA⟩) huB huv.symm : v = x) ▸ huv.symm⟩
  obtain ⟨a, haA, hxa⟩ := hexA; obtain ⟨b, hbB, hxb⟩ := hexB
  have hab_ne : a ≠ b := fun h ↦ hbB.2 (h ▸ haA)
  let G' : SimpleGraph V := G ⊔ SimpleGraph.edge a b
  have hmin := isMinorSaturated_add hsat hab_ne (hnoAB haA hbB)
  let S₁ : Set V := A' ∪ {x, b}; let S₂ : Set V := B' ∪ {x}
  have hinter : S₁ ∩ S₂ = {x, b} := by
    ext w
    simp only [S₁, S₂, Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hwA ↦ h2.elim (fun hwB ↦ (hwB.2 hwA).elim) Or.inl)
      (fun h ↦ h.elim Or.inl (fun hwb ↦ h2.elim (fun _ ↦ Or.inr hwb) Or.inl)),
      fun h ↦ h.elim (fun h ↦ ⟨Or.inr (Or.inl h), Or.inr h⟩)
        (fun h ↦ ⟨Or.inr (Or.inr h), Or.inl (h ▸ hbB)⟩)⟩
  have hsplit := isMinor_induce_or_of_cliqueSum (A₁ := S₁) (A₂ := S₂) isVertexConnected_three_k33
    (by
      ext w; simp only [S₁, S₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_univ, iff_true]
      exact if hwx : w = x then Or.inr (Or.inr hwx)
        else if hwA : w ∈ A' then Or.inl (Or.inl hwA) else Or.inr (Or.inl ⟨hwx, hwA⟩))
    (by rw [hinter]; exact encard_pair_lt_three x b)
    (fun u v hu hv huv ↦ by
      rw [hinter] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact Or.inl hxb
      · exact Or.inl hxb.symm
      · exact (huv rfl).elim)
    (fun u v huv ↦ by
      rcases sup_edge_adj_cases huv with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases huA : u ∈ A'
        · exact Or.inl ⟨Or.inl huA, if hvx : v = x then Or.inr (Or.inl hvx)
            else if hvA : v ∈ A' then Or.inl hvA else (hnoAB huA ⟨hvx, hvA⟩ hG).elim⟩
        · by_cases hvA : v ∈ A'
          · exact Or.inl ⟨if hux : u = x then Or.inr (Or.inl hux)
              else (hnoAB hvA ⟨hux, huA⟩ hG.symm).elim, Or.inl hvA⟩
          · exact Or.inr ⟨if hux : u = x then Or.inr hux else Or.inl ⟨hux, huA⟩,
              if hvx : v = x then Or.inr hvx else Or.inl ⟨hvx, hvA⟩⟩
      · exact Or.inl ⟨Or.inl haA, Or.inr (Or.inr rfl)⟩
      · exact Or.inl ⟨Or.inr (Or.inr rfl), Or.inl haA⟩) hmin
  have hnotS2 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G'.induce S₂) := by
    have haS2 : a ∉ S₂ := fun h ↦ h.elim (fun hB ↦ hB.2 haA) (fun hEq ↦ hxA (hEq ▸ haA))
    have heq : G'.induce S₂ = G.induce S₂ := by
      ext u v; change G'.Adj u.1 v.1 ↔ G.Adj u.1 v.1
      exact ⟨fun h ↦ (sup_edge_adj_cases h).elim id
        (fun h ↦ h.elim (fun ⟨hu, _⟩ ↦ (haS2 (hu ▸ u.2)).elim)
          (fun ⟨_, hv⟩ ↦ (haS2 (hv ▸ v.2)).elim)), Or.inl⟩
    rw [heq]; exact fun h ↦ isMinorSaturated_free hsat (h.trans (isMinor_induce G S₂))
  have hminS1 := hsplit.resolve_right hnotS2
  let vb : S₁ := ⟨b, Or.inr (Or.inr rfl)⟩; let vx : S₁ := ⟨x, Or.inr (Or.inl rfl)⟩
  let va : S₁ := ⟨a, Or.inl haA⟩
  have hnb_vb : ∀ z : S₁, (G'.induce S₁).Adj vb z → z = vx ∨ z = va := fun z hz ↦ by
    rcases sup_edge_adj_cases (show G'.Adj b z.1 from hz) with hG | ⟨hba, _⟩ | ⟨_, hza⟩
    · rcases z.2 with hzA | hzx | hzb
      · exact (hnoAB hzA hbB hG.symm).elim
      · exact Or.inl (Subtype.ext hzx)
      · exact (G.loopless.irrefl b (hzb ▸ hG)).elim
    · exact (hab_ne hba.symm).elim
    · exact Or.inr (Subtype.ext hza)
  have hmin_del := isMinor_k33_induce_compl_of_simplicial_two
    (show (G'.induce S₁).Adj vx va from Or.inl hxa) hnb_vb hminS1
  have hiso : ((G'.induce S₁).induce ({vb}ᶜ : Set S₁)) ≃g G.induce (A' ∪ {x}) :=
    { toFun := fun z ↦ ⟨z.1.1, z.1.2.elim Or.inl fun h ↦
        h.elim Or.inr (fun hzb ↦ (z.2 (Subtype.ext hzb)).elim)⟩
      invFun := fun z ↦ ⟨⟨z.1, z.2.elim Or.inl (Or.inr ∘ Or.inl)⟩, fun h ↦ by
        have hzb : z.1 = b := congrArg Subtype.val h
        exact z.2.elim (fun hzA ↦ hbB.2 (hzb ▸ hzA)) (fun hzx ↦ hbB.1 (hzb.symm.trans hzx))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by
        change G.Adj u.1.1 v.1.1 ↔ G'.Adj u.1.1 v.1.1
        exact ⟨Or.inl, fun h ↦ (sup_edge_adj_cases h).elim id
          (fun h ↦ h.elim (fun ⟨_, hvb⟩ ↦ (v.2 (Subtype.ext hvb)).elim)
            (fun ⟨hub, _⟩ ↦ (u.2 (Subtype.ext hub)).elim))⟩ }
  exact isMinorSaturated_free hsat
    (((hiso.isMinor_congr_right).mp hmin_del).trans (isMinor_induce G (A' ∪ {x})))

/-! ### 3. Edge-Extensibility and Monotonicity under `2`-Clique-Sums -/

/-- An edge `xy` of `G` is *extensible* if attaching a new vertex `none` adjacent to `x`, `y`,
and some third vertex `w ∉ {x, y}` remains $K_{3,3}$-minor-free. -/
def EdgeExtensible (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ w : V, w ≠ x ∧ w ≠ y ∧
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3))
        (attachK3 G x y ⊔ SimpleGraph.edge none (some w))

/-- Definitional expansion of `EdgeExtensible`. -/
theorem edgeExtensible_def (G : SimpleGraph V) (x y : V) :
    EdgeExtensible G x y =
      (∃ w : V, w ≠ x ∧ w ≠ y ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3))
            (attachK3 G x y ⊔ SimpleGraph.edge none (some w))) := by rfl

/-- Characterization of `EdgeExtensible`. -/
@[simp] theorem edgeExtensible_iff {G : SimpleGraph V} {x y : V} :
    EdgeExtensible G x y ↔
      ∃ w : V, w ≠ x ∧ w ≠ y ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3))
            (attachK3 G x y ⊔ SimpleGraph.edge none (some w)) := by rfl

private lemma attachK3_comm (G : SimpleGraph V) (x y : V) :
    attachK3 G x y = attachK3 G y x := by
  ext a b; cases a <;> cases b <;> simp [or_comm]

/-- `EdgeExtensible` is symmetric in `x` and `y`. -/
theorem edgeExtensible_comm {G : SimpleGraph V} {x y : V} :
    EdgeExtensible G x y ↔ EdgeExtensible G y x := by
  simp only [edgeExtensible_iff, attachK3_comm G x y]
  exact ⟨fun ⟨w, h1, h2, h3⟩ ↦ ⟨w, h2, h1, h3⟩, fun ⟨w, h1, h2, h3⟩ ↦ ⟨w, h2, h1, h3⟩⟩

/-- Extensibility lifted to unordered vertex pairs `Sym2 V`. -/
def Sym2EdgeExtensible (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  ∃ x y : V, s(x, y) = e ∧ EdgeExtensible G x y

/-- Definitional expansion of `Sym2EdgeExtensible`. -/
theorem sym2EdgeExtensible_def (G : SimpleGraph V) (e : Sym2 V) :
    Sym2EdgeExtensible G e = (∃ x y : V, s(x, y) = e ∧ EdgeExtensible G x y) := by rfl

/-- Characterization of `Sym2EdgeExtensible`. -/
theorem sym2EdgeExtensible_iff {G : SimpleGraph V} {e : Sym2 V} :
    Sym2EdgeExtensible G e ↔ ∃ x y : V, s(x, y) = e ∧ EdgeExtensible G x y := by rfl

/-- On an explicit pair `s(x, y)`, `Sym2EdgeExtensible` agrees with `EdgeExtensible`. -/
@[simp] theorem sym2EdgeExtensible_mk_iff {G : SimpleGraph V} {x y : V} :
    Sym2EdgeExtensible G s(x, y) ↔ EdgeExtensible G x y := by
  constructor
  · rintro ⟨a, b, hab, hext⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hext
    · exact edgeExtensible_comm.mp hext
  · exact fun h ↦ ⟨x, y, rfl, h⟩

/-- The number of non-extensible edges in a graph `G`. -/
noncomputable def nonExtensibleEdgeCount (G : SimpleGraph V) : ℕ :=
  ({e ∈ G.edgeSet | ¬ Sym2EdgeExtensible G e}).ncard

/-- Definitional expansion of `nonExtensibleEdgeCount`. -/
theorem nonExtensibleEdgeCount_def (G : SimpleGraph V) :
    nonExtensibleEdgeCount G = ({e ∈ G.edgeSet | ¬ Sym2EdgeExtensible G e}).ncard := by rfl

private lemma nonExtensibleEdgeCount_eq_card_filter [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidablePred (Sym2EdgeExtensible G)] :
    nonExtensibleEdgeCount G =
      (G.edgeFinset.filter (fun e ↦ ¬ Sym2EdgeExtensible G e)).card := by
  rw [nonExtensibleEdgeCount_def, ← Set.ncard_coe_finset]
  congr 1; ext e
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_edgeFinset]

private lemma nonExtensibleEdgeCount_le_ncard_edgeSet [Finite V] (G : SimpleGraph V) :
    nonExtensibleEdgeCount G ≤ G.edgeSet.ncard :=
  nonExtensibleEdgeCount_def G ▸ Set.ncard_le_ncard (Set.sep_subset _ _)

private lemma nonExtensibleEdgeCount_eq_zero_of_forall {G : SimpleGraph V}
    (h : ∀ ⦃u v : V⦄, G.Adj u v → EdgeExtensible G u v) :
    nonExtensibleEdgeCount G = 0 := by
  rw [nonExtensibleEdgeCount_def]
  have hempty : {e ∈ G.edgeSet | ¬ Sym2EdgeExtensible G e} = ∅ := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    induction e using Sym2.ind with
    | _ u v => intro huv; rw [sym2EdgeExtensible_mk_iff]; exact h huv
  rw [hempty, Set.ncard_empty]

private lemma edgeExtensible_of_card_eq_three [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 3) {x y : V} (hxy : x ≠ y) :
    EdgeExtensible G x y := by
  classical
  have hrem : ((Finset.univ.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase x).erase y).card)
  rw [Finset.mem_erase, Finset.mem_erase] at hw
  refine edgeExtensible_iff.mpr ⟨w, hw.2.1, hw.1, fun hmin ↦ ?_⟩
  have hle := hmin.card_le
  have h1 : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by simp
  have h2 : Fintype.card (Option V) = 4 := by simp [hcard]
  omega

/-- Monotonicity of edge-extensibility from one side of a `2`-clique-sum into the ambient graph. -/
private lemma edgeExtensible_of_cliqueSum {G : SimpleGraph V} {A B : Set V} {x y : V}
    (hxy : G.Adj x y) (hcov : A ∪ B = Set.univ) (hinter : A ∩ B = {x, y})
    (hsep : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B))
    (hBfree : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce B))
    {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (hext : EdgeExtensible (G.induce A) ⟨u, hu⟩ ⟨v, hv⟩) :
    EdgeExtensible G u v := by
  obtain ⟨w, hwu, hwv, hfreeA⟩ := edgeExtensible_iff.mp hext
  refine edgeExtensible_iff.mpr ⟨w.1, fun h ↦ hwu (Subtype.ext h), fun h ↦ hwv (Subtype.ext h),
    fun hmin ↦ ?_⟩
  let G' : SimpleGraph (Option V) := attachK3 G u v ⊔ SimpleGraph.edge none (some w.1)
  let S₁ : Set (Option V) := {none} ∪ (some '' A); let S₂ : Set (Option V) := some '' B
  have hSinter : S₁ ∩ S₂ = {some x, some y} := by
    ext o; simp only [S₁, S₂, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_image, Set.mem_insert_iff]
    constructor
    · rintro ⟨rfl | ⟨a, haA, rfl⟩, b, hbB, hEq⟩
      · cases hEq
      · have hmem : a ∈ ({x, y} : Set V) := hinter ▸ ⟨haA, Option.some.inj hEq ▸ hbB⟩
        exact hmem.elim (Or.inl ∘ congrArg some) (Or.inr ∘ congrArg some)
    · rintro (rfl | rfl)
      · have hx : x ∈ A ∩ B := hinter.symm ▸ Or.inl rfl
        exact ⟨Or.inr ⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
      · have hy : y ∈ A ∩ B := hinter.symm ▸ Or.inr rfl
        exact ⟨Or.inr ⟨y, hy.1, rfl⟩, ⟨y, hy.2, rfl⟩⟩
  have hsepG' : ∀ ⦃a b : Option V⦄, G'.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂) := by
    intro a b hab
    rcases sup_edge_adj_cases hab with hK | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases a <;> cases b
      · exact (attachK3_adj_none_none hK).elim
      · exact (attachK3_adj_none_some.mp hK).elim
          (fun hz ↦ Or.inl ⟨Or.inl rfl, Or.inr ⟨_, hz ▸ hu, rfl⟩⟩)
          (fun hz ↦ Or.inl ⟨Or.inl rfl, Or.inr ⟨_, hz ▸ hv, rfl⟩⟩)
      · exact (attachK3_adj_some_none.mp hK).elim
          (fun hz ↦ Or.inl ⟨Or.inr ⟨_, hz ▸ hu, rfl⟩, Or.inl rfl⟩)
          (fun hz ↦ Or.inl ⟨Or.inr ⟨_, hz ▸ hv, rfl⟩, Or.inl rfl⟩)
      · exact (hsep (attachK3_adj_some_some.mp hK)).elim
          (fun ⟨h1, h2⟩ ↦ Or.inl ⟨Or.inr ⟨_, h1, rfl⟩, Or.inr ⟨_, h2, rfl⟩⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inr ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩)
    · exact Or.inl ⟨Or.inl rfl, Or.inr ⟨w.1, w.2, rfl⟩⟩
    · exact Or.inl ⟨Or.inr ⟨w.1, w.2, rfl⟩, Or.inl rfl⟩
  have hsplit := isMinor_induce_or_of_cliqueSum (A₁ := S₁) (A₂ := S₂) isVertexConnected_three_k33
    (by
      ext o; cases o with
      | none => simp [S₁]
      | some z =>
        have hz : z ∈ A ∪ B := by rw [hcov]; trivial
        exact iff_of_true (hz.elim (fun h ↦ Or.inl (Or.inr ⟨z, h, rfl⟩))
          (fun h ↦ Or.inr ⟨z, h, rfl⟩)) trivial)
    (by rw [hSinter]; exact encard_pair_lt_three (some x) (some y))
    (fun a b ha hb hab ↦ by
      rw [hSinter] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact Or.inl (attachK3_adj_some_some.mpr hxy)
      · exact Or.inl (attachK3_adj_some_some.mpr hxy.symm)
      · exact (hab rfl).elim) hsepG' hmin
  rcases hsplit with hS1 | hS2
  · have hiso : (G'.induce S₁) ≃g (attachK3 (G.induce A) ⟨u, hu⟩ ⟨v, hv⟩ ⊔
        SimpleGraph.edge none (some w)) :=
      { toFun := fun o ↦ match o with
          | ⟨none, _⟩ => none
          | ⟨some z, hz⟩ => some ⟨z, hz.elim (fun h ↦ by cases h)
              (fun ⟨a, haA, hEq⟩ ↦ Option.some.inj hEq ▸ haA)⟩
        invFun := fun o ↦ match o with
          | none => ⟨none, Or.inl rfl⟩
          | some a => ⟨some a.1, Or.inr ⟨a.1, a.2, rfl⟩⟩
        left_inv := by rintro ⟨_ | z, hz⟩ <;> rfl
        right_inv := by rintro (_ | a) <;> rfl
        map_rel_iff' := by
          rintro ⟨_ | z₁, hz₁⟩ ⟨_ | z₂, hz₂⟩
          · simp [G']
          · change ((attachK3 (G.induce A) ⟨u, hu⟩ ⟨v, hv⟩ ⊔ SimpleGraph.edge none (some w)).Adj
              none (some ⟨z₂, _⟩)) ↔ G'.Adj none (some z₂)
            simp only [G', sup_adj, attachK3_adj_none_some, SimpleGraph.edge_adj, ne_eq,
              reduceCtorEq, not_false_eq_true, true_and, and_true, false_and, or_false,
              Option.some.injEq, Subtype.ext_iff]
          · change ((attachK3 (G.induce A) ⟨u, hu⟩ ⟨v, hv⟩ ⊔ SimpleGraph.edge none (some w)).Adj
              (some ⟨z₁, _⟩) none) ↔ G'.Adj (some z₁) none
            simp only [G', sup_adj, attachK3_adj_some_none, SimpleGraph.edge_adj, ne_eq,
              reduceCtorEq, not_false_eq_true, and_true, false_and, false_or,
              Option.some.injEq, Subtype.ext_iff]
          · change ((attachK3 (G.induce A) ⟨u, hu⟩ ⟨v, hv⟩ ⊔ SimpleGraph.edge none (some w)).Adj
              (some ⟨z₁, _⟩) (some ⟨z₂, _⟩)) ↔ G'.Adj (some z₁) (some z₂)
            simp [G', SimpleGraph.edge_adj] }
    exact hfreeA ((hiso.isMinor_congr_right).mp hS1)
  · have hiso : G.induce B ≃g G'.induce S₂ :=
      { toFun := fun b ↦ ⟨some b.1, ⟨b.1, b.2, rfl⟩⟩
        invFun := fun o ↦ match o with
          | ⟨none, h⟩ => False.elim (by rcases h with ⟨_, _, hb⟩; cases hb)
          | ⟨some z, h⟩ => ⟨z, by rcases h with ⟨b, hbB, hEq⟩; exact Option.some.inj hEq ▸ hbB⟩
        left_inv := fun _ ↦ rfl
        right_inv := by rintro ⟨o, b, _, rfl⟩; rfl
        map_rel_iff' := fun {b₁ b₂} ↦ by simp [G', SimpleGraph.edge_adj] }
    exact hBfree ((hiso.isMinor_congr_right).mpr hS2)

/-! ### 4. Leaf-Peeling `2`-Cut Decomposition -/

private structure TwoCut (G : SimpleGraph V) where
  (x y : V) (A B : Finset V)
  (hxy_ne : x ≠ y) (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B)
  (hcov : ∀ v : V, v ∈ A ∨ v ∈ B) (hinter : ∀ v : V, v ∈ A → v ∈ B → v = x ∨ v = y)
  (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card)
  (hsep : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))

private def TwoCut.swap {G : SimpleGraph V} (T : TwoCut G) : TwoCut G :=
  ⟨T.x, T.y, T.B, T.A, T.hxy_ne, T.hxB, T.hyB, T.hxA, T.hyA, fun v ↦ (T.hcov v).symm,
    fun v hB hA ↦ T.hinter v hA hB, T.hB3, T.hA3, fun _ _ h ↦ (T.hsep h).symm⟩

private lemma TwoCut.coe_union {G : SimpleGraph V} (T : TwoCut G) :
    (T.A : Set V) ∪ (T.B : Set V) = Set.univ := by ext v; simp [T.hcov v]

private lemma TwoCut.coe_inter {G : SimpleGraph V} (T : TwoCut G) :
    (T.A : Set V) ∩ (T.B : Set V) = {T.x, T.y} := by
  ext v; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hA, hB⟩ ↦ T.hinter v hA hB,
    fun h ↦ h.elim (fun h ↦ h ▸ ⟨T.hxA, T.hxB⟩) (fun h ↦ h ▸ ⟨T.hyA, T.hyB⟩)⟩

private lemma TwoCut.card_add_card [Fintype V] {G : SimpleGraph V} (T : TwoCut G) :
    T.A.card + T.B.card = Fintype.card V + 2 := by
  classical
  have hunion : T.A ∪ T.B = Finset.univ := by ext v; simp [T.hcov v]
  have hinter : T.A ∩ T.B = {T.x, T.y} := by
    ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hA, hB⟩ ↦ T.hinter v hA hB,
      fun h ↦ h.elim (fun h ↦ h ▸ ⟨T.hxA, T.hxB⟩) (fun h ↦ h ▸ ⟨T.hyA, T.hyB⟩)⟩
  have h := Finset.card_union_add_card_inter T.A T.B
  rw [hunion, hinter, Finset.card_univ, Finset.card_pair T.hxy_ne] at h; omega

private lemma TwoCut.card_A_lt [Fintype V] {G : SimpleGraph V} (T : TwoCut G) :
    T.A.card < Fintype.card V := by have := T.card_add_card; have := T.hB3; omega

private lemma TwoCut.card_B_lt [Fintype V] {G : SimpleGraph V} (T : TwoCut G) :
    T.B.card < Fintype.card V := by have := T.card_add_card; have := T.hA3; omega

private lemma induce_sup_edge (G : SimpleGraph V) (S : Set V) (u v : S) :
    (G ⊔ SimpleGraph.edge u.1 v.1).induce S = G.induce S ⊔ SimpleGraph.edge u v := by
  ext a b
  simp only [comap_adj, Function.Embedding.coe_subtype, sup_adj, SimpleGraph.edge_adj, ne_eq,
    Subtype.ext_iff]

private lemma TwoCut.exists_mem_sdiff_A {G : SimpleGraph V} (T : TwoCut G) :
    ∃ a ∈ T.A, a ≠ T.x ∧ a ≠ T.y := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < ((T.A.erase T.x).erase T.y).card by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨T.hxy_ne.symm, T.hyA⟩),
      Finset.card_erase_of_mem T.hxA]; have := T.hA3; omega)
  rw [Finset.mem_erase, Finset.mem_erase] at ha
  exact ⟨a, ha.2.2, ha.2.1, ha.1⟩

private lemma TwoCut.exists_mem_sdiff_B {G : SimpleGraph V} (T : TwoCut G) :
    ∃ b ∈ T.B, b ≠ T.x ∧ b ≠ T.y := T.swap.exists_mem_sdiff_A

private lemma exists_twoCut_of_not_isVertexConnected_three [Fintype V] {G : SimpleGraph V}
    (hcard : 4 ≤ Fintype.card V) (h2 : G.IsVertexConnected 2)
    (hnot3 : ¬ G.IsVertexConnected 3) :
    Nonempty (TwoCut G) := by
  classical
  have hpair : ∃ x y : V, ¬ (G.induce ({x, y}ᶜ : Set V)).Connected :=
    by_contra fun hall ↦ by
      push Not at hall; exact hnot3 ((isVertexConnected_three_iff_pair G).mpr ⟨hcard, hall⟩)
  obtain ⟨x, y, hnc⟩ := hpair
  have hxy_ne : x ≠ y := by
    rintro rfl
    have hconn := (isVertexConnected_two_iff_card G).mp h2 |>.2 x
    rw [show ({x, x} : Set V)ᶜ = ({x} : Set V)ᶜ by simp] at hnc; exact hnc hconn
  have _ : Nonempty ↥(({x, y} : Set V)ᶜ) := by
    have hle : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
    have hpos : 0 < (Finset.univ \ {x, y}).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
    exact ⟨⟨w, by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hw.2⟩⟩
  have hnp : ¬ (G.induce ({x, y}ᶜ : Set V)).Preconnected := fun hp ↦ hnc ⟨hp⟩
  unfold SimpleGraph.Preconnected at hnp; push Not at hnp
  obtain ⟨a₀, b₀, hnr⟩ := hnp
  let A' : Set V :=
    {w : V | ∃ hw : w ∉ ({x, y} : Set V), (G.induce ({x, y}ᶜ : Set V)).Reachable a₀ ⟨w, hw⟩}
  let B' : Set V := ({x, y}ᶜ : Set V) \ A'
  let A : Finset V := (A' ∪ {x, y}).toFinset; let B : Finset V := (B' ∪ {x, y}).toFinset
  have ha₀A : a₀.1 ∈ A := by
    simp only [A, Set.mem_toFinset, Set.mem_union]; exact Or.inl ⟨a₀.2, .refl _⟩
  have hb₀B : b₀.1 ∈ B := by
    simp only [B, Set.mem_toFinset, Set.mem_union]; exact Or.inl ⟨b₀.2, fun ⟨_, hr⟩ ↦ hnr hr⟩
  have hxA : x ∈ A := by simp [A]
  have hyA : y ∈ A := by simp [A]
  have hxB : x ∈ B := by simp [B]
  have hyB : y ∈ B := by simp [B]
  have hcard3 : ∀ {S : Finset V} {z : ↥(({x, y} : Set V)ᶜ)},
      z.1 ∈ S → x ∈ S → y ∈ S → 3 ≤ S.card := fun {S z} hz hxS hyS ↦ by
    have hsub : ({z.1, x, y} : Finset V) ⊆ S := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have h3 : ({z.1, x, y} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
        simp [show z.1 ≠ x from fun h ↦ z.2 (Or.inl h),
          show z.1 ≠ y from fun h ↦ z.2 (Or.inr h)]), Finset.card_pair hxy_ne]
    exact h3 ▸ Finset.card_le_card hsub
  refine ⟨⟨x, y, A, B, hxy_ne, hxA, hyA, hxB, hyB, ?_, ?_, hcard3 ha₀A hxA hyA,
    hcard3 hb₀B hxB hyB, ?_⟩⟩
  · intro v; simp only [A, B, Set.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact if hv : v ∈ ({x, y} : Set V) then Or.inl (Or.inr hv)
      else if hvA : v ∈ A' then Or.inl (Or.inl hvA) else Or.inr (Or.inl ⟨hv, hvA⟩)
  · intro v hvA hvB
    simp only [A, B, Set.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hvA hvB
    exact hvA.elim (fun hvA' ↦ hvB.elim (fun hvB' ↦ (hvB'.2 hvA').elim) id) id
  · intro u v huv
    simp only [A, B, Set.mem_toFinset, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hu : u ∈ ({x, y} : Set V)
    · exact if hv : v ∈ ({x, y} : Set V) then Or.inl ⟨Or.inr hu, Or.inr hv⟩
        else if hvA : v ∈ A' then Or.inl ⟨Or.inr hu, Or.inl hvA⟩
        else Or.inr ⟨Or.inr hu, Or.inl ⟨hv, hvA⟩⟩
    · by_cases hv : v ∈ ({x, y} : Set V)
      · exact if huA : u ∈ A' then Or.inl ⟨Or.inl huA, Or.inr hv⟩
          else Or.inr ⟨Or.inl ⟨hu, huA⟩, Or.inr hv⟩
      · have hadj : (G.induce ({x, y}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
        exact if huA : u ∈ A' then
            Or.inl ⟨Or.inl huA, Or.inl ⟨hv, huA.choose_spec.trans hadj.reachable⟩⟩
          else Or.inr ⟨Or.inl ⟨hu, huA⟩, Or.inl ⟨hv, fun hvA ↦
            huA ⟨hu, hvA.choose_spec.trans hadj.symm.reachable⟩⟩⟩

/-- Contracting a connected component of `B \ {x, y}` into `x` exhibits `G[A] + xy` as a minor
of `G` whenever `G` is `2`-vertex-connected. -/
private lemma isMinor_induce_sup_edge_of_twoCut [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (T : TwoCut G) :
    IsMinor (G.induce (T.A : Set V) ⊔ SimpleGraph.edge ⟨T.x, T.hxA⟩ ⟨T.y, T.hyA⟩) G := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨b₀, hb₀B, hb₀x, hb₀y⟩ := T.exists_mem_sdiff_B
  let U : Set V := (T.B : Set V) \ {T.x, T.y}
  have hb₀U : b₀ ∈ U := ⟨hb₀B, by simp [hb₀x, hb₀y]⟩
  let C : Set V := {w : V | ∃ hw : w ∈ U, (G.induce U).Reachable ⟨b₀, hb₀U⟩ ⟨w, hw⟩}
  have hb₀C : b₀ ∈ C := ⟨hb₀U, .refl _⟩
  have hC_sub_U : C ⊆ U := fun _ h ↦ h.choose
  have hC_disj_A : Disjoint C (T.A : Set V) :=
    Set.disjoint_left.mpr fun w hwC hwA ↦ (hC_sub_U hwC).2 (T.hinter w hwA (hC_sub_U hwC).1)
  have hC_conn : (G.induce C).Connected := by
    have _ : Nonempty C := ⟨⟨b₀, hb₀C⟩⟩
    have hto : ∀ w : C, (G.induce C).Reachable ⟨b₀, hb₀C⟩ w := fun w ↦ by
      obtain ⟨p⟩ := w.2.choose_spec
      suffices ∀ {a b : U} (q : (G.induce U).Walk a b) (ha : a.1 ∈ C),
          ∃ hb : b.1 ∈ C, (G.induce C).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ from (this p hb₀C).2
      intro a b q ha
      induction q with
      | nil => exact ⟨ha, .refl _⟩
      | @cons p₁ p₂ _ h12 _ ih =>
        have hp₂C : p₂.1 ∈ C := ⟨p₂.2, ha.choose_spec.trans h12.reachable⟩
        obtain ⟨hb, hr⟩ := ih hp₂C
        exact ⟨hb, (show (G.induce C).Adj ⟨p₁.1, ha⟩ ⟨p₂.1, hp₂C⟩ from h12).reachable.trans hr⟩
    exact ⟨fun a b ↦ (hto a).symm.trans (hto b)⟩
  have hex_end : ∀ {p q : V}, ({p, q} : Set V) = {T.x, T.y} → p ≠ q → b₀ ≠ q →
      ∃ b ∈ C, G.Adj p b := by
    intro p q hpq hne hb₀q
    obtain ⟨walk⟩ := ((isVertexConnected_two_iff_card G).mp h2 |>.2 q) ⟨b₀, hb₀q⟩ ⟨p, hne⟩
    have hp_nC : p ∉ C := fun h ↦ (hC_sub_U h).2 (hpq ▸ Or.inl rfl)
    obtain ⟨u, v, huC, hvnC, huv⟩ :=
      exists_adj_of_walk_exit (S := {w : ↥(({q} : Set V)ᶜ) | w.1 ∈ C}) walk hb₀C hp_nC
    have hvB : v.1 ∈ T.B :=
      (T.hsep huv).resolve_left (fun h ↦ Set.disjoint_left.mp hC_disj_A huC h.1) |>.2
    have hvp : v.1 = p := by_contra fun hvp' ↦ by
      have hvU : v.1 ∈ U := ⟨hvB, by rw [← hpq]; simp [hvp', show v.1 ≠ q from v.2]⟩
      exact hvnC ⟨hvU, huC.choose_spec.trans
        (show (G.induce U).Adj ⟨u.1, hC_sub_U huC⟩ ⟨v.1, hvU⟩ from huv).reachable⟩
    exact ⟨u.1, huC, hvp ▸ huv.symm⟩
  obtain ⟨b₁, hb₁C, hxb₁⟩ := hex_end rfl T.hxy_ne hb₀y
  obtain ⟨b₂, hb₂C, hyb₂⟩ := hex_end (Set.pair_comm T.y T.x) T.hxy_ne.symm hb₀x
  let M : ↥(T.A : Set V) → Set V := fun a ↦ if a.1 = T.x then ({T.x} : Set V) ∪ C else {a.1}
  refine (isMinor_iff _ _).mpr ⟨M, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a; dsimp only [M]; split_ifs <;> [exact ⟨T.x, Or.inl rfl⟩; exact ⟨a.1, rfl⟩]
  · intro a
    by_cases h : a.1 = T.x
    · rw [show M a = ({T.x} : Set V) ∪ C by simp [M, h]]
      exact connected_union_of_adj' (connected_singleton' T.x) hC_conn rfl hb₁C hxb₁
    · rw [show M a = {a.1} by simp [M, h]]
      exact connected_singleton' a.1
  · intro a b hab; dsimp only [M]; split_ifs with ha hb
    · exact (hab (Subtype.ext (ha.trans hb.symm))).elim
    · refine Set.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
      rw [Set.mem_singleton_iff] at hw2; subst hw2
      exact hw1.elim hb (fun hC ↦ Set.disjoint_left.mp hC_disj_A hC b.2)
    · refine Set.disjoint_right.mpr fun w hw2 hw1 ↦ ?_
      rw [Set.mem_singleton_iff] at hw1; subst hw1
      exact hw2.elim ha (fun hC ↦ Set.disjoint_left.mp hC_disj_A hC a.2)
    · rw [Set.disjoint_singleton]; exact fun h ↦ hab (Subtype.ext h)
  · intro a b hab
    rcases sup_edge_adj_cases hab with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨a.1, ?_, b.1, ?_, hG⟩ <;> (dsimp only [M]; split_ifs with h <;> simp [h])
    · exact ⟨b₂, by simp [M, hb₂C], T.y, by simp [M, T.hxy_ne.symm], hyb₂.symm⟩
    · exact ⟨T.y, by simp [M, T.hxy_ne.symm], b₂, by simp [M, hb₂C], hyb₂⟩

/-- Every `2`-cut in a $\mathcal{M}(K_{3,3})$-saturated graph must be an edge. -/
private lemma TwoCut.adj_xy [Finite V] {G : SimpleGraph V}
    (hsat : IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) G)
    (T : TwoCut G) : G.Adj T.x T.y := by
  let _ := Fintype.ofFinite V
  have hcard : 3 ≤ Fintype.card V := by have := T.card_A_lt; have := T.hA3; omega
  have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_isMinorSaturated_k33 hcard hsat
  by_contra hnadj
  have hmin := isMinorSaturated_add hsat T.hxy_ne hnadj
  have hsplit := isMinor_induce_or_of_cliqueSum (A₁ := (T.A : Set V)) (A₂ := (T.B : Set V))
    isVertexConnected_three_k33 T.coe_union
    (by rw [T.coe_inter]; exact encard_pair_lt_three T.x T.y)
    (fun a b ha hb hab ↦ by
      rw [T.coe_inter] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, T.hxy_ne⟩)
      · exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, T.hxy_ne.symm⟩)
      · exact (hab rfl).elim)
    (fun a b hab ↦ by
      rcases sup_edge_adj_cases hab with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact T.hsep hG
      · exact Or.inl ⟨T.hxA, T.hyA⟩
      · exact Or.inl ⟨T.hyA, T.hxA⟩)
    hmin
  rcases hsplit with hA | hB
  · rw [induce_sup_edge G (T.A : Set V) ⟨T.x, T.hxA⟩ ⟨T.y, T.hyA⟩] at hA
    exact isMinorSaturated_free hsat (hA.trans (isMinor_induce_sup_edge_of_twoCut h2 T))
  · rw [induce_sup_edge G (T.B : Set V) ⟨T.x, T.hxB⟩ ⟨T.y, T.hyB⟩] at hB
    exact isMinorSaturated_free hsat (hB.trans (isMinor_induce_sup_edge_of_twoCut h2 T.swap))

/-- Both sides of a `2`-cut in a $\mathcal{M}(K_{3,3})$-saturated graph are themselves
$\mathcal{M}(K_{3,3})$-saturated. -/
private lemma TwoCut.isMinorSaturated_induce_A [Finite V] {G : SimpleGraph V}
    (hsat : IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) G)
    (T : TwoCut G) :
    IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce (T.A : Set V)) := by
  have hxy : G.Adj T.x T.y := T.adj_xy hsat
  refine isMinorSaturated_iff.mpr
    ⟨fun h ↦ isMinorSaturated_free hsat (h.trans (isMinor_induce G (T.A : Set V))),
      fun u v huv hnadj ↦ ?_⟩
  have hne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  have hmin := isMinorSaturated_add hsat hne hnadj
  have hsplit := isMinor_induce_or_of_cliqueSum (A₁ := (T.A : Set V)) (A₂ := (T.B : Set V))
    isVertexConnected_three_k33 T.coe_union
    (by rw [T.coe_inter]; exact encard_pair_lt_three T.x T.y)
    (fun a b ha hb hab ↦ by
      rw [T.coe_inter] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact Or.inl hxy
      · exact Or.inl hxy.symm
      · exact (hab rfl).elim)
    (fun a b hab ↦ by
      rcases sup_edge_adj_cases hab with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact T.hsep hG
      · exact Or.inl ⟨u.2, v.2⟩
      · exact Or.inl ⟨v.2, u.2⟩)
    hmin
  have hnotB : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3))
      ((G ⊔ SimpleGraph.edge u.1 v.1).induce (T.B : Set V)) := by
    have heq : (G ⊔ SimpleGraph.edge u.1 v.1).induce (T.B : Set V) = G.induce (T.B : Set V) := by
      ext a b; change (G ⊔ SimpleGraph.edge u.1 v.1).Adj a.1 b.1 ↔ G.Adj a.1 b.1
      refine ⟨fun h ↦ ?_, Or.inl⟩
      rcases sup_edge_adj_cases h with hG | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hG
      · rcases T.hinter a.1 (ha ▸ u.2) a.2 with h1 | h1 <;>
          rcases T.hinter b.1 (hb ▸ v.2) b.2 with h2 | h2
        · exact (hne ((ha.symm.trans h1).trans (hb.symm.trans h2).symm)).elim
        · exact (hnadj (show G.Adj u.1 v.1 by rw [← ha, h1, ← hb, h2]; exact hxy)).elim
        · exact (hnadj (show G.Adj u.1 v.1 by rw [← ha, h1, ← hb, h2]; exact hxy.symm)).elim
        · exact (hne ((ha.symm.trans h1).trans (hb.symm.trans h2).symm)).elim
      · rcases T.hinter a.1 (ha ▸ v.2) a.2 with h1 | h1 <;>
          rcases T.hinter b.1 (hb ▸ u.2) b.2 with h2 | h2
        · exact (hne ((hb.symm.trans h2).trans (ha.symm.trans h1).symm)).elim
        · exact (hnadj (show G.Adj u.1 v.1 by rw [← hb, h2, ← ha, h1]; exact hxy.symm)).elim
        · exact (hnadj (show G.Adj u.1 v.1 by rw [← hb, h2, ← ha, h1]; exact hxy)).elim
        · exact (hne ((hb.symm.trans h2).trans (ha.symm.trans h1).symm)).elim
    rw [heq]; exact fun h ↦ isMinorSaturated_free hsat (h.trans (isMinor_induce G (T.B : Set V)))
  have hA := hsplit.resolve_right hnotB
  rwa [induce_sup_edge G (T.A : Set V) u v] at hA

private lemma TwoCut.isMinorSaturated_induce_B [Finite V] {G : SimpleGraph V}
    (hsat : IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) G)
    (T : TwoCut G) :
    IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce (T.B : Set V)) :=
  T.swap.isMinorSaturated_induce_A hsat

/-- Choosing a `2`-cut with minimal `A.card` yields a leaf piece `G[A]` that is either $K_3$ or
`3`-vertex-connected. -/
private lemma exists_leaf_twoCut [Fintype V] {G : SimpleGraph V}
    (hcard : 4 ≤ Fintype.card V)
    (hsat : IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) G)
    (hnot3 : ¬ G.IsVertexConnected 3) :
    ∃ T : TwoCut G, T.A.card = 3 ∨ (G.induce (T.A : Set V)).IsVertexConnected 3 := by
  classical
  have h2 : G.IsVertexConnected 2 :=
    isVertexConnected_two_of_isMinorSaturated_k33 (by omega) hsat
  obtain ⟨T₀⟩ := exists_twoCut_of_not_isVertexConnected_three hcard h2 hnot3
  have hex : ∃ m : ℕ, ∃ T : TwoCut G, T.A.card = m := ⟨T₀.A.card, T₀, rfl⟩
  obtain ⟨T, hTm⟩ := Nat.find_spec hex
  have hmin : ∀ T' : TwoCut G, T.A.card ≤ T'.A.card := fun T' ↦ by
    rw [hTm]; exact Nat.find_min' hex ⟨T', rfl⟩
  refine ⟨T, by_contra fun hneither ↦ ?_⟩
  push Not at hneither
  obtain ⟨hne3, hnotA3⟩ := hneither
  have hA4 : 4 ≤ Fintype.card ↥(T.A : Set V) := by
    rw [card_coe_finset_set]; have := T.hA3; omega
  have hsatA := T.isMinorSaturated_induce_A hsat
  have h2A := isVertexConnected_two_of_isMinorSaturated_k33 (by omega) hsatA
  obtain ⟨T₁'⟩ := exists_twoCut_of_not_isVertexConnected_three hA4 h2A hnotA3
  have hxyA : (G.induce (T.A : Set V)).Adj ⟨T.x, T.hxA⟩ ⟨T.y, T.hyA⟩ := T.adj_xy hsat
  have hchoose : ∃ T₁ : TwoCut (G.induce (T.A : Set V)),
      ⟨T.x, T.hxA⟩ ∈ T₁.B ∧ ⟨T.y, T.hyA⟩ ∈ T₁.B :=
    (T₁'.hsep hxyA).elim (fun h ↦ ⟨T₁'.swap, h⟩) (fun h ↦ ⟨T₁', h⟩)
  obtain ⟨T₁, hxB₁, hyB₁⟩ := hchoose
  let A₁ : Finset V := T₁.A.map ⟨Subtype.val, Subtype.val_injective⟩
  let A₂ : Finset V := T₁.B.map ⟨Subtype.val, Subtype.val_injective⟩
  have hmemA₁ : ∀ v : V, v ∈ A₁ ↔ ∃ hv : v ∈ T.A, ⟨v, hv⟩ ∈ T₁.A := fun v ↦ by
    simp only [A₁, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨a, ha, ha1, hEq⟩ ↦ ⟨hEq ▸ ha, by subst hEq; exact ha1⟩,
      fun ⟨hv, hv1⟩ ↦ ⟨v, hv, hv1, rfl⟩⟩
  have hmemA₂ : ∀ v : V, v ∈ A₂ ↔ ∃ hv : v ∈ T.A, ⟨v, hv⟩ ∈ T₁.B := fun v ↦ by
    simp only [A₂, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨a, ha, ha2, hEq⟩ ↦ ⟨hEq ▸ ha, by subst hEq; exact ha2⟩,
      fun ⟨hv, hv2⟩ ↦ ⟨v, hv, hv2, rfl⟩⟩
  let T_new : TwoCut G :=
    { x := T₁.x.1, y := T₁.y.1, A := A₁, B := A₂ ∪ T.B
      hxy_ne := fun h ↦ T₁.hxy_ne (Subtype.ext h)
      hxA := (hmemA₁ _).mpr ⟨T₁.x.2, T₁.hxA⟩, hyA := (hmemA₁ _).mpr ⟨T₁.y.2, T₁.hyA⟩
      hxB := Finset.mem_union_left _ ((hmemA₂ _).mpr ⟨T₁.x.2, T₁.hxB⟩)
      hyB := Finset.mem_union_left _ ((hmemA₂ _).mpr ⟨T₁.y.2, T₁.hyB⟩)
      hcov := fun v ↦ (T.hcov v).elim
        (fun hvA ↦ (T₁.hcov ⟨v, hvA⟩).elim
          (fun h1 ↦ Or.inl ((hmemA₁ v).mpr ⟨hvA, h1⟩))
          (fun h2 ↦ Or.inr (Finset.mem_union_left _ ((hmemA₂ v).mpr ⟨hvA, h2⟩))))
        (fun hvB ↦ Or.inr (Finset.mem_union_right _ hvB))
      hinter := fun v hv1 hv2 ↦ by
        obtain ⟨hvA, hvT1⟩ := (hmemA₁ v).mp hv1
        have hvT2 : ⟨v, hvA⟩ ∈ T₁.B := (Finset.mem_union.mp hv2).elim
          (fun h2 ↦ ((hmemA₂ v).mp h2).2)
          (fun hvB ↦ (T.hinter v hvA hvB).elim (fun h ↦ by subst h; exact hxB₁)
            (fun h ↦ by subst h; exact hyB₁))
        exact (T₁.hinter ⟨v, hvA⟩ hvT1 hvT2).elim
          (Or.inl ∘ congrArg Subtype.val) (Or.inr ∘ congrArg Subtype.val)
      hA3 := by rw [Finset.card_map]; exact T₁.hA3
      hB3 := le_trans T.hB3 (Finset.card_le_card Finset.subset_union_right)
      hsep := fun u v huv ↦ (T.hsep huv).elim
        (fun ⟨huA, hvA⟩ ↦ (T₁.hsep (u := ⟨u, huA⟩) (v := ⟨v, hvA⟩) huv).elim
          (fun ⟨h1, h2⟩ ↦ Or.inl ⟨(hmemA₁ u).mpr ⟨huA, h1⟩, (hmemA₁ v).mpr ⟨hvA, h2⟩⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inr ⟨Finset.mem_union_left _ ((hmemA₂ u).mpr ⟨huA, h1⟩),
            Finset.mem_union_left _ ((hmemA₂ v).mpr ⟨hvA, h2⟩)⟩))
        (fun ⟨huB, hvB⟩ ↦ Or.inr ⟨Finset.mem_union_right _ huB, Finset.mem_union_right _ hvB⟩) }
  have hlt : T_new.A.card < T.A.card := by
    have h1 := T₁.card_A_lt
    rw [card_coe_finset_set] at h1
    simpa [T_new, A₁, Finset.card_map] using h1
  exact absurd (hmin T_new) (not_le_of_gt hlt)

/-! ### 5. Edge-Count and Potential Accounting under `2`-Cuts -/

private lemma TwoCut.ncard_edgeSet_add_one [Finite V] {G : SimpleGraph V}
    (T : TwoCut G) (hxy : G.Adj T.x T.y) :
    G.edgeSet.ncard + 1 =
      (G.induce (T.A : Set V)).edgeSet.ncard + (G.induce (T.B : Set V)).edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V
  rw [ncard_edgeSet_eq_card_edgeFinset'', ncard_edgeSet_eq_card_edgeFinset'',
    ncard_edgeSet_eq_card_edgeFinset'']
  let EA := (G.induce (T.A : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let EB := (G.induce (T.B : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  have hEA : EA.card = (G.induce (T.A : Set V)).edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hEB : EB.card = (G.induce (T.B : Set V)).edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hmem : ∀ (S : Finset V) (u v : V),
      s(u, v) ∈ (G.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val) ↔
        G.Adj u v ∧ u ∈ S ∧ v ∈ S := fun S u v ↦ by
    simp only [Finset.mem_image, mem_edgeFinset]
    constructor
    · rintro ⟨e, he, hEq⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hEq' : s(a.1, b.1) = s(u, v) := hEq
        rcases Sym2.eq_iff.mp hEq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he, a.2, b.2⟩
        · exact ⟨he.symm, b.2, a.2⟩
    · rintro ⟨huv, hu, hv⟩; exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, rfl⟩
  have hunion : EA ∪ EB = G.edgeFinset := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_union, hmem, hmem, mem_edgeFinset]
      exact ⟨fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1),
        fun h ↦ (T.hsep h).elim (fun hA ↦ Or.inl ⟨h, hA⟩) (fun hB ↦ Or.inr ⟨h, hB⟩)⟩
  have hinter : EA ∩ EB = {s(T.x, T.y)} := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_inter, hmem, hmem, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨huv, huA, hvA⟩, ⟨_, huB, hvB⟩⟩
        rcases T.hinter u huA huB with rfl | rfl <;> rcases T.hinter v hvA hvB with rfl | rfl
        · exact (huv.ne rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (huv.ne rfl).elim
      · intro hEq; rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨hxy, T.hxA, T.hyA⟩, ⟨hxy, T.hxB, T.hyB⟩⟩
        · exact ⟨⟨hxy.symm, T.hyA, T.hxA⟩, ⟨hxy.symm, T.hyB, T.hxB⟩⟩
  have hcard := Finset.card_union_add_card_inter EA EB
  rw [hunion, hinter, Finset.card_singleton, hEA, hEB] at hcard; omega

private lemma TwoCut.not_edgeExtensible_B [Finite V] {G : SimpleGraph V}
    (hsat : IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) G)
    (T : TwoCut G) {a b : V} (haB : a ∈ T.B) (hbB : b ∈ T.B)
    (hnot : ¬ EdgeExtensible G a b) :
    ¬ EdgeExtensible (G.induce (T.B : Set V)) ⟨a, haB⟩ ⟨b, hbB⟩ :=
  fun hextB ↦ hnot (edgeExtensible_of_cliqueSum (T.adj_xy hsat) T.swap.coe_union
    T.swap.coe_inter T.swap.hsep (isMinorSaturated_free (T.isMinorSaturated_induce_A hsat))
    haB hbB hextB)

/-- Potential inequality in the `2`-cut leaf case `|A| = 3`: `b(G) + 1 ≤ b(G[B])`. -/
private lemma TwoCut.nonExtensible_add_one_le_of_card_eq_three [Finite V] {G : SimpleGraph V}
    (hsat : IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) G)
    (T : TwoCut G) (hA3 : T.A.card = 3) :
    nonExtensibleEdgeCount G + 1 ≤ nonExtensibleEdgeCount (G.induce (T.B : Set V)) := by
  classical
  let _ := Fintype.ofFinite V
  have hxy : G.Adj T.x T.y := T.adj_xy hsat
  have hsatA := T.isMinorSaturated_induce_A hsat
  have hsatB := T.isMinorSaturated_induce_B hsat
  have hAtop : G.induce (T.A : Set V) = ⊤ :=
    eq_top_of_isMinorSaturated_of_card_lt (by rw [card_coe_finset_set, hA3]; simp) hsatA
  obtain ⟨v, hvA, hvx, hvy⟩ := T.exists_mem_sdiff_A
  have hA_eq : T.A = {T.x, T.y, v} := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact T.hxA
      · exact T.hyA
      · exact hvA
    · rw [hA3, Finset.card_insert_of_notMem (by simp [T.hxy_ne, hvx.symm]),
        Finset.card_pair hvy.symm]
  have hv_nB : v ∉ T.B := fun hvB ↦ (T.hinter v hvA hvB).elim hvx hvy
  have hv_adj_x : G.Adj v T.x := by
    change (G.induce (T.A : Set V)).Adj ⟨v, hvA⟩ ⟨T.x, T.hxA⟩
    rw [hAtop]; exact fun h ↦ hvx (congrArg Subtype.val h)
  have hv_adj_y : G.Adj v T.y := by
    change (G.induce (T.A : Set V)).Adj ⟨v, hvA⟩ ⟨T.y, T.hyA⟩
    rw [hAtop]; exact fun h ↦ hvy (congrArg Subtype.val h)
  have hwB : ∀ w : V, w ≠ v → w ∈ T.B := fun w hw ↦ (T.hcov w).elim
    (fun hwA ↦ by
      rw [hA_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwA
      exact hwA.elim (fun h ↦ h ▸ T.hxB) (fun h ↦ h.elim (fun h ↦ h ▸ T.hyB) (fun h ↦ (hw h).elim)))
    id
  let hiso : attachK3 (G.induce (T.B : Set V)) ⟨T.x, T.hxB⟩ ⟨T.y, T.hyB⟩ ≃g G :=
    { toFun := fun o ↦ match o with | none => v | some b => b.1
      invFun := fun w ↦ if hw : w = v then none else some ⟨w, hwB w hw⟩
      left_inv := by rintro (_ | b) <;> [simp; simp [show b.1 ≠ v from fun h ↦ hv_nB (h ▸ b.2)]]
      right_inv := fun w ↦ by by_cases hw : w = v <;> simp [hw]
      map_rel_iff' := by
        rintro (_ | b₁) (_ | b₂)
        · simp
        · rw [attachK3_adj_none_some]; simp only [Subtype.ext_iff]
          change G.Adj v b₂.1 ↔ b₂.1 = T.x ∨ b₂.1 = T.y
          exact ⟨fun hvb ↦ (T.hsep hvb).elim (fun h ↦ T.hinter b₂.1 h.2 b₂.2)
            (fun h ↦ (hv_nB h.1).elim),
            fun h ↦ h.elim (fun h ↦ h.symm ▸ hv_adj_x) (fun h ↦ h.symm ▸ hv_adj_y)⟩
        · rw [attachK3_adj_some_none]; simp only [Subtype.ext_iff]
          change G.Adj b₁.1 v ↔ b₁.1 = T.x ∨ b₁.1 = T.y
          exact ⟨fun hbv ↦ (T.hsep hbv).elim (fun h ↦ T.hinter b₁.1 h.1 b₁.2)
            (fun h ↦ (hv_nB h.2).elim),
            fun h ↦ h.elim (fun h ↦ h.symm ▸ hv_adj_x.symm) (fun h ↦ h.symm ▸ hv_adj_y.symm)⟩
        · simp }
  have hnot_ext_xy : ¬ EdgeExtensible (G.induce (T.B : Set V)) ⟨T.x, T.hxB⟩ ⟨T.y, T.hyB⟩ := by
    intro hext
    obtain ⟨w, hwx, hwy, hfree⟩ := edgeExtensible_iff.mp hext
    have hvw_ne : v ≠ w.1 := fun h ↦ hv_nB (h ▸ w.2)
    have hvw_nadj : ¬ G.Adj v w.1 := fun hadj ↦
      (T.hsep hadj).elim
        (fun h ↦ (T.hinter w.1 h.2 w.2).elim (fun h1 ↦ hwx (Subtype.ext h1))
          (fun h2 ↦ hwy (Subtype.ext h2)))
        (fun h ↦ hv_nB h.1)
    have hminG : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3))
        (G ⊔ SimpleGraph.edge (hiso none) (hiso (some w))) :=
      isMinorSaturated_add hsat hvw_ne hvw_nadj
    exact hfree (((isoSupEdge' hiso none (some w)).isMinor_congr_right).mpr hminG)
  have hextA : ∀ ⦃a b : V⦄, a ∈ T.A → b ∈ T.A → G.Adj a b → EdgeExtensible G a b :=
    fun a b ha hb hab ↦ edgeExtensible_of_cliqueSum hxy T.coe_union T.coe_inter T.hsep
      (isMinorSaturated_free hsatB) ha hb
      (edgeExtensible_of_card_eq_three (by rw [card_coe_finset_set, hA3])
        (fun h ↦ hab.ne (congrArg Subtype.val h)))
  rw [nonExtensibleEdgeCount_eq_card_filter, nonExtensibleEdgeCount_eq_card_filter]
  let badG := G.edgeFinset.filter (fun e ↦ ¬ Sym2EdgeExtensible G e)
  let badB := (G.induce (T.B : Set V)).edgeFinset.filter
    (fun e ↦ ¬ Sym2EdgeExtensible (G.induce (T.B : Set V)) e)
  let badB_img := badB.image (Sym2.map Subtype.val)
  have hcardB : badB_img.card = badB.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hmem_xy : s(T.x, T.y) ∈ badB_img :=
    Finset.mem_image.mpr ⟨s(⟨T.x, T.hxB⟩, ⟨T.y, T.hyB⟩),
      Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hxy, by rwa [sym2EdgeExtensible_mk_iff]⟩, rfl⟩
  have hsub : badG ⊆ badB_img.erase s(T.x, T.y) := by
    intro e he; obtain ⟨heG, hnotext⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset] at heG; rw [sym2EdgeExtensible_mk_iff] at hnotext
      have hnotA : ¬ (a ∈ T.A ∧ b ∈ T.A) := fun ⟨ha, hb⟩ ↦ hnotext (hextA ha hb heG)
      have ⟨haB, hbB⟩ : a ∈ T.B ∧ b ∈ T.B := (T.hsep heG).resolve_left hnotA
      have hne_xy : s(a, b) ≠ s(T.x, T.y) := fun hEq ↦
        (Sym2.eq_iff.mp hEq).elim (fun ⟨h1, h2⟩ ↦ hnotA ⟨h1 ▸ T.hxA, h2 ▸ T.hyA⟩)
          (fun ⟨h1, h2⟩ ↦ hnotA ⟨h1 ▸ T.hyA, h2 ▸ T.hxA⟩)
      refine Finset.mem_erase.mpr ⟨hne_xy, Finset.mem_image.mpr ⟨s(⟨a, haB⟩, ⟨b, hbB⟩),
        Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr heG, ?_⟩, rfl⟩⟩
      rw [sym2EdgeExtensible_mk_iff]; exact T.not_edgeExtensible_B hsat haB hbB hnotext
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem_xy, hcardB] at hle
  have hpos : 0 < badB.card := by
    rw [← hcardB]; exact Finset.card_pos.mpr ⟨s(T.x, T.y), hmem_xy⟩
  change badG.card + 1 ≤ badB.card; omega

/-- Potential inequality when every edge of `G[A]` is extensible in `G[A]`: `b(G) ≤ b(G[B])`. -/
private lemma TwoCut.nonExtensible_le_of_forall_extensible_A [Finite V] {G : SimpleGraph V}
    (hsat : IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) G)
    (T : TwoCut G)
    (hAext : ∀ ⦃u v : (T.A : Set V)⦄, (G.induce (T.A : Set V)).Adj u v →
      EdgeExtensible (G.induce (T.A : Set V)) u v) :
    nonExtensibleEdgeCount G ≤ nonExtensibleEdgeCount (G.induce (T.B : Set V)) := by
  classical
  let _ := Fintype.ofFinite V
  have hxy : G.Adj T.x T.y := T.adj_xy hsat
  have hsatB := T.isMinorSaturated_induce_B hsat
  rw [nonExtensibleEdgeCount_eq_card_filter, nonExtensibleEdgeCount_eq_card_filter]
  let badG := G.edgeFinset.filter (fun e ↦ ¬ Sym2EdgeExtensible G e)
  let badB := (G.induce (T.B : Set V)).edgeFinset.filter
    (fun e ↦ ¬ Sym2EdgeExtensible (G.induce (T.B : Set V)) e)
  let badB_img := badB.image (Sym2.map Subtype.val)
  have hcardB : badB_img.card = badB.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hsub : badG ⊆ badB_img := by
    intro e he; obtain ⟨heG, hnotext⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset] at heG; rw [sym2EdgeExtensible_mk_iff] at hnotext
      have hnotA : ¬ (a ∈ T.A ∧ b ∈ T.A) := fun ⟨ha, hb⟩ ↦
        hnotext (edgeExtensible_of_cliqueSum hxy T.coe_union T.coe_inter T.hsep
          (isMinorSaturated_free hsatB) ha hb (hAext heG))
      have ⟨haB, hbB⟩ : a ∈ T.B ∧ b ∈ T.B := (T.hsep heG).resolve_left hnotA
      refine Finset.mem_image.mpr ⟨s(⟨a, haB⟩, ⟨b, hbB⟩),
        Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr heG, ?_⟩, rfl⟩
      rw [sym2EdgeExtensible_mk_iff]; exact T.not_edgeExtensible_B hsat haB hbB hnotext
  change badG.card ≤ badB.card
  rw [← hcardB]; exact Finset.card_le_card hsub

/-- General potential bound along a `2`-cut: `b(G) ≤ b(G[B]) + (|E(G[A])| - 1)`. -/
private lemma TwoCut.nonExtensible_le_add_edge_sub_one [Finite V] {G : SimpleGraph V}
    (hsat : IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) G)
    (T : TwoCut G) :
    nonExtensibleEdgeCount G ≤
      nonExtensibleEdgeCount (G.induce (T.B : Set V)) +
        ((G.induce (T.A : Set V)).edgeSet.ncard - 1) := by
  classical
  let _ := Fintype.ofFinite V
  have hxy : G.Adj T.x T.y := T.adj_xy hsat
  rw [nonExtensibleEdgeCount_eq_card_filter, nonExtensibleEdgeCount_eq_card_filter,
    ncard_edgeSet_eq_card_edgeFinset'']
  let badG := G.edgeFinset.filter (fun e ↦ ¬ Sym2EdgeExtensible G e)
  let badB := (G.induce (T.B : Set V)).edgeFinset.filter
    (fun e ↦ ¬ Sym2EdgeExtensible (G.induce (T.B : Set V)) e)
  let badB_img := badB.image (Sym2.map Subtype.val)
  let EA := (G.induce (T.A : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  have hcardB : badB_img.card = badB.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hcardA : EA.card = (G.induce (T.A : Set V)).edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hmem_xy : s(T.x, T.y) ∈ EA :=
    Finset.mem_image.mpr ⟨s(⟨T.x, T.hxA⟩, ⟨T.y, T.hyA⟩), mem_edgeFinset.mpr hxy, rfl⟩
  have hsub : badG ⊆ badB_img ∪ EA.erase s(T.x, T.y) := by
    intro e he; obtain ⟨heG, hnotext⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset] at heG; rw [sym2EdgeExtensible_mk_iff] at hnotext
      by_cases hB : a ∈ T.B ∧ b ∈ T.B
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(⟨a, hB.1⟩, ⟨b, hB.2⟩),
          Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr heG, ?_⟩, rfl⟩)
        rw [sym2EdgeExtensible_mk_iff]; exact T.not_edgeExtensible_B hsat hB.1 hB.2 hnotext
      · have hA : a ∈ T.A ∧ b ∈ T.A := (T.hsep heG).resolve_right hB
        have hne_xy : s(a, b) ≠ s(T.x, T.y) := fun hEq ↦
          (Sym2.eq_iff.mp hEq).elim (fun ⟨h1, h2⟩ ↦ hB ⟨h1 ▸ T.hxB, h2 ▸ T.hyB⟩)
            (fun ⟨h1, h2⟩ ↦ hB ⟨h1 ▸ T.hyB, h2 ▸ T.hxB⟩)
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne_xy,
          Finset.mem_image.mpr ⟨s(⟨a, hA.1⟩, ⟨b, hA.2⟩), mem_edgeFinset.mpr heG, rfl⟩⟩)
  change badG.card ≤ badB.card + ((G.induce (T.A : Set V)).edgeFinset.card - 1)
  calc badG.card
      ≤ (badB_img ∪ EA.erase s(T.x, T.y)).card := Finset.card_le_card hsub
    _ ≤ badB_img.card + (EA.erase s(T.x, T.y)).card := Finset.card_union_le _ _
    _ = badB.card + ((G.induce (T.A : Set V)).edgeFinset.card - 1) := by
        rw [hcardB, Finset.card_erase_of_mem hmem_xy, hcardA]

/-! ### 6. Potential Lower Bound and `minorSat_k33_lower` -/

/-- **Potential lower bound for $\mathcal{M}(K_{3,3})$-saturated graphs**: every finite
$\mathcal{M}(K_{3,3})$-saturated graph `G` on `|V| ≥ 3` vertices satisfies
`9 * |V| + nonExtensibleEdgeCount G ≤ 4 * |E(G)| + 15`. -/
theorem wagner_k33_edge_lower_bound {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V)
    (hsat : IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
    9 * Fintype.card V + nonExtensibleEdgeCount G ≤ 4 * G.edgeSet.ncard + 15 := by
  suffices ∀ (n : ℕ), ∀ {W : Type u} [Fintype W] {H : SimpleGraph W},
      Fintype.card W = n → 3 ≤ n →
      IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) H →
      9 * n + nonExtensibleEdgeCount H ≤ 4 * H.edgeSet.ncard + 15 from
    this (Fintype.card V) rfl hcard hsat
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H hWcard hn3 hsatH
    by_cases hn3eq : n = 3
    · subst hn3eq
      have htop : H = ⊤ := eq_top_of_isMinorSaturated_of_card_lt (by simp [hWcard]) hsatH
      have hE : H.edgeSet.ncard = 3 := by
        have h2 := twice_ncard_edgeSet_top (V := W); rw [hWcard] at h2; rw [htop]; omega
      have hb : nonExtensibleEdgeCount H = 0 :=
        nonExtensibleEdgeCount_eq_zero_of_forall fun _ _ huv ↦
          edgeExtensible_of_card_eq_three hWcard huv.ne
      omega
    · have hn4 : 4 ≤ Fintype.card W := by omega
      by_cases h3 : H.IsVertexConnected 3
      · rcases isWagnerPlanar_or_iso_completeGraph_fin5 h3 (isMinorSaturated_free hsatH) with
          hplan | he
        · have hmax : ∀ ⦃u v : W⦄, u ≠ v → ¬ H.Adj u v →
              ¬ (H ⊔ SimpleGraph.edge u v).IsWagnerPlanar := fun _ _ huv hnadj hpl ↦
            hpl.not_isMinor_completeBipartiteGraph_fin3 (isMinorSaturated_add hsatH huv hnadj)
          have hE := ncard_edgeSet_eq_three_mul_sub_six_of_maximal_isWagnerPlanar h3 hplan hmax
          have hb : nonExtensibleEdgeCount H = 0 :=
            nonExtensibleEdgeCount_eq_zero_of_forall fun _ _ huv ↦ by
              obtain ⟨w, hwu, hwv, hpl⟩ :=
                exists_vertex_attachK3_sup_edge_isWagnerPlanar h3 hplan huv
              exact edgeExtensible_iff.mpr
                ⟨w, hwu, hwv, hpl.not_isMinor_completeBipartiteGraph_fin3⟩
          omega
        · obtain ⟨e⟩ := he
          have hcard5 : Fintype.card W = 5 := by simpa using Fintype.card_congr e.toEquiv
          have hE : H.edgeSet.ncard = 10 := by
            rw [iso_ncard_edgeSet_eq' e, completeGraph_eq_top]
            have h2 := twice_ncard_edgeSet_top (V := Fin 5); rw [Fintype.card_fin] at h2; omega
          have hb := nonExtensibleEdgeCount_le_ncard_edgeSet H
          omega
      · obtain ⟨T, hleaf⟩ := exists_leaf_twoCut hn4 hsatH h3
        have hxy : H.Adj T.x T.y := T.adj_xy hsatH
        have hsatA := T.isMinorSaturated_induce_A hsatH
        have hsatB := T.isMinorSaturated_induce_B hsatH
        have hBcard : Fintype.card ↥(T.B : Set W) = T.B.card := card_coe_finset_set T.B
        have hBlt : T.B.card < n := by rw [← hWcard]; exact T.card_B_lt
        have hIH := ih T.B.card hBlt hBcard T.hB3 hsatB
        have hVsum := T.card_add_card
        have hEsum := T.ncard_edgeSet_add_one hxy
        rcases hleaf with hA3 | hA3conn
        · have hAtop : H.induce (T.A : Set W) = ⊤ :=
            eq_top_of_isMinorSaturated_of_card_lt (by rw [card_coe_finset_set, hA3]; simp) hsatA
          have hEA : (H.induce (T.A : Set W)).edgeSet.ncard = 3 := by
            have h2 := twice_ncard_edgeSet_top (V := ↥(T.A : Set W))
            rw [card_coe_finset_set, hA3] at h2; rw [hAtop]; omega
          have hb := T.nonExtensible_add_one_le_of_card_eq_three hsatH hA3
          omega
        · rcases isWagnerPlanar_or_iso_completeGraph_fin5 hA3conn (isMinorSaturated_free hsatA) with
            hplanA | heA
          · have hA4 : 4 ≤ T.A.card := by
              have := (isVertexConnected_three_iff_pair _).mp hA3conn |>.1
              rwa [card_coe_finset_set] at this
            have hmaxA : ∀ ⦃u v : ↥(T.A : Set W)⦄, u ≠ v → ¬ (H.induce (T.A : Set W)).Adj u v →
                ¬ (H.induce (T.A : Set W) ⊔ SimpleGraph.edge u v).IsWagnerPlanar :=
              fun _ _ huv hnadj hpl ↦
                hpl.not_isMinor_completeBipartiteGraph_fin3 (isMinorSaturated_add hsatA huv hnadj)
            have hEA := ncard_edgeSet_eq_three_mul_sub_six_of_maximal_isWagnerPlanar
              hA3conn hplanA hmaxA
            rw [card_coe_finset_set] at hEA
            have hAext : ∀ ⦃u v : ↥(T.A : Set W)⦄, (H.induce (T.A : Set W)).Adj u v →
                EdgeExtensible (H.induce (T.A : Set W)) u v := fun _ _ huv ↦ by
              obtain ⟨w, hwu, hwv, hpl⟩ :=
                exists_vertex_attachK3_sup_edge_isWagnerPlanar hA3conn hplanA huv
              exact edgeExtensible_iff.mpr
                ⟨w, hwu, hwv, hpl.not_isMinor_completeBipartiteGraph_fin3⟩
            have hb := T.nonExtensible_le_of_forall_extensible_A hsatH hAext
            omega
          · obtain ⟨eA⟩ := heA
            have hA5 : T.A.card = 5 := by
              simpa [card_coe_finset_set] using Fintype.card_congr eA.toEquiv
            have hEA : (H.induce (T.A : Set W)).edgeSet.ncard = 10 := by
              rw [iso_ncard_edgeSet_eq' eA, completeGraph_eq_top]
              have h2 := twice_ncard_edgeSet_top (V := Fin 5); rw [Fintype.card_fin] at h2; omega
            have hb := T.nonExtensible_le_add_edge_sub_one hsatH
            omega

/-- **Lower bound on $\mathrm{sat}(n, \mathcal{M}(K_{3,3}))$**: for every `n : ℕ`,
`9 * n ≤ 4 * minorSat n K_{3,3} + 15`. -/
theorem minorSat_k33_lower (n : ℕ) :
    9 * n ≤ 4 * minorSat n (completeBipartiteGraph (Fin 3) (Fin 3)) + 15 := by
  obtain ⟨G, hsat, hE⟩ := exists_isMinorSaturated_ncard_edgeSet_eq (n := n) k33_ne_bot
  rw [← hE]
  by_cases hn3 : 3 ≤ n
  · have h := wagner_k33_edge_lower_bound (by simpa using hn3) hsat
    simp only [Fintype.card_fin] at h; omega
  · by_cases hn2 : n = 2
    · subst hn2
      have htop : G = ⊤ := eq_top_of_isMinorSaturated_of_card_lt (by simp) hsat
      have hE1 : G.edgeSet.ncard = 1 := by
        have h2 := twice_ncard_edgeSet_top (V := Fin 2)
        rw [Fintype.card_fin] at h2; rw [htop]; omega
      omega
    · omega

/-! ### 7. Wagner's 1937 Edge-Clique-Sum Characterization -/

/-- Recursive construction of $K_{3,3}$-minor-free graphs by combining $K_5$ and edge-maximal
Wagner-planar graphs along a common edge (Wagner, 1937). -/
inductive IsWagnerK33Constructible : ∀ {V : Type u}, SimpleGraph V → Prop
  | iso_k5 {V : Type u} {G : SimpleGraph V} :
      Nonempty (G ≃g completeGraph (Fin 5)) → IsWagnerK33Constructible G
  | maximal_planar {V : Type u} {G : SimpleGraph V} :
      G.IsWagnerPlanar →
      (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ¬ (G ⊔ SimpleGraph.edge u v).IsWagnerPlanar) →
      IsWagnerK33Constructible G
  | edge_clique_sum {V : Type u} {G : SimpleGraph V} {A B : Set V} {x y : V} :
      G.Adj x y →
      A ∪ B = Set.univ →
      A ∩ B = {x, y} →
      (A \ {x, y}).Nonempty →
      (B \ {x, y}).Nonempty →
      (∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) →
      IsWagnerK33Constructible (G.induce A) →
      IsWagnerK33Constructible (G.induce B) →
      IsWagnerK33Constructible G

/-- Every graph built from $K_5$ and maximal planar graphs via edge-clique-sums is
$K_{3,3}$-minor-free. -/
theorem not_isMinor_k33_of_isWagnerK33Constructible {V : Type u} {G : SimpleGraph V}
    (h : IsWagnerK33Constructible G) :
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  induction h with
  | iso_k5 he =>
    obtain ⟨e⟩ := he
    intro hmin; have hle := ((e.isMinor_congr_right).mp hmin).card_le; simp at hle
  | maximal_planar hplan _ =>
    exact hplan.not_isMinor_completeBipartiteGraph_fin3
  | edge_clique_sum hxy hcov hinter _ _ hsep _ _ ihA ihB =>
    intro hmin
    exact (isMinor_induce_or_of_cliqueSum isVertexConnected_three_k33 hcov
      (by rw [hinter]; exact encard_pair_lt_three _ _)
      (fun a b ha hb hab ↦ by
        rw [hinter] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hxy
        · exact hxy.symm
        · exact (hab rfl).elim)
      hsep hmin).elim ihA ihB

/-- **Wagner's 1937 decomposition theorem**: every finite edge-maximal $K_{3,3}$-minor-free graph
on at least `3` vertices can be constructed recursively by combining $K_5$ and edge-maximal
Wagner-planar graphs along a common edge. -/
theorem isWagnerK33Constructible_of_isMinorSaturated_k33 {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V)
    (hsat : IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
    IsWagnerK33Constructible G := by
  suffices ∀ (n : ℕ), ∀ {W : Type u} [Fintype W] {H : SimpleGraph W},
      Fintype.card W = n → 3 ≤ n →
      IsMinorSaturated (completeBipartiteGraph (Fin 3) (Fin 3)) H →
      IsWagnerK33Constructible H from
    this (Fintype.card V) rfl hcard hsat
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H hWcard hn3 hsatH
    by_cases hn3eq : n = 3
    · subst hn3eq
      have htop : H = ⊤ := eq_top_of_isMinorSaturated_of_card_lt (by simp [hWcard]) hsatH
      refine IsWagnerK33Constructible.maximal_planar
        (isWagnerPlanar_of_card_le_four H (by omega)) (fun _ _ huv hnadj _ ↦ ?_)
      rw [htop] at hnadj; exact hnadj huv
    · have hn4 : 4 ≤ Fintype.card W := by omega
      by_cases h3 : H.IsVertexConnected 3
      · rcases isWagnerPlanar_or_iso_completeGraph_fin5 h3 (isMinorSaturated_free hsatH) with
          hplan | he
        · exact IsWagnerK33Constructible.maximal_planar hplan
            (fun _ _ huv hnadj hpl ↦
              hpl.not_isMinor_completeBipartiteGraph_fin3 (isMinorSaturated_add hsatH huv hnadj))
        · exact IsWagnerK33Constructible.iso_k5 he
      · have h2 := isVertexConnected_two_of_isMinorSaturated_k33 (by omega) hsatH
        obtain ⟨T⟩ := exists_twoCut_of_not_isVertexConnected_three hn4 h2 h3
        have hxy : H.Adj T.x T.y := T.adj_xy hsatH
        have hsatA := T.isMinorSaturated_induce_A hsatH
        have hsatB := T.isMinorSaturated_induce_B hsatH
        have hAlt : T.A.card < n := by rw [← hWcard]; exact T.card_A_lt
        have hBlt : T.B.card < n := by rw [← hWcard]; exact T.card_B_lt
        obtain ⟨a, haA, hax, hay⟩ := T.exists_mem_sdiff_A
        obtain ⟨b, hbB, hbx, hby⟩ := T.exists_mem_sdiff_B
        exact IsWagnerK33Constructible.edge_clique_sum hxy T.coe_union T.coe_inter
          ⟨a, haA, by simp [hax, hay]⟩ ⟨b, hbB, by simp [hbx, hby]⟩ T.hsep
          (ih T.A.card hAlt (card_coe_finset_set T.A) T.hA3 hsatA)
          (ih T.B.card hBlt (card_coe_finset_set T.B) T.hB3 hsatB)

end

end Papers.arxiv_2012_03155
