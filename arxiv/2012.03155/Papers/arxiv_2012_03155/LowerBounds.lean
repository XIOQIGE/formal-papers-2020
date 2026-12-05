module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aires, "Saturation Numbers for Minors",
   arXiv:2012.03155v1, https://arxiv.org/abs/2012.03155v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2012_03155.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Lower Bounds on Minor Saturation Numbers

Formalization of Theorem 2.1 of Max Aires, "Saturation Numbers for Minors", together with
counterexamples to the literal `n ≥ 4` bound of Part 1 for `H = K_4` at `n = 4, 5`, sharp repairs
(`theorem_2_1_part1_sharp`, `theorem_2_1_part1_ge_six`, `theorem_2_1_part1_card_ge_five`), and
the exact literal Part 2 (`theorem_2_1_part2`). All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2012_03155

open SimpleGraph

public section

variable {W V V' : Type*}

/-! ### 1. Edge-Count and Minor-Model Helpers -/

private lemma ncard_edgeSet_eq_card_edgeFinset' [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

private lemma iso_ncard_edgeSet_eq [Finite V] [Finite V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    G.edgeSet.ncard = G'.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite V'
  rw [ncard_edgeSet_eq_card_edgeFinset', ncard_edgeSet_eq_card_edgeFinset']
  refine Finset.card_bij (fun s _ ↦ s.map e)
    (fun s hs ↦ by induction s using Sym2.ind with | _ x y =>
      rw [mem_edgeFinset] at hs ⊢; exact (e.map_rel_iff).mpr hs)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
    (fun s hs ↦ by induction s using Sym2.ind with | _ x y =>
      refine ⟨s(e.symm x, e.symm y), ?_, by simp⟩
      rw [mem_edgeFinset] at hs ⊢; exact (e.symm.map_rel_iff).mpr hs)

private lemma ncard_edgeSet_eq_induce_compl_add_degree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeSet.ncard = (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + G.degree v := by
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset', ncard_edgeSet_eq_card_edgeFinset']
  have hsplit : G.edgeFinset.card =
      (G.edgeFinset.filter (v ∉ ·)).card + (G.edgeFinset.filter (v ∈ ·)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
    congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hv : v ∈ e <;> simp [hv]
  have hinc : (G.edgeFinset.filter (v ∈ ·)).card = G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree v]; congr 1; ext e
    simp only [Finset.mem_filter, mem_edgeFinset, SimpleGraph.mem_incidenceFinset]; rfl
  have hout : (G.edgeFinset.filter (v ∉ ·)).card = (G.induce ({v}ᶜ : Set V)).edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ ↦ e.map Subtype.val)
      (fun e he ↦ by induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset] at he
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, ?_⟩
        simp only [Sym2.mem_map, not_exists, not_and]; exact fun x _ hx ↦ x.2 hx)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
      (fun e he ↦ by
        obtain ⟨heG, hvne⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeFinset] at heG
        exact ⟨s(⟨x, fun h ↦ hvne (h ▸ Sym2.mem_mk_left x y)⟩,
          ⟨y, fun h ↦ hvne (h ▸ Sym2.mem_mk_right x y)⟩), mem_edgeFinset.mpr heG, rfl⟩)
  omega

private lemma edge_comm (x y : V) : SimpleGraph.edge x y = SimpleGraph.edge y x := by
  ext a b; simp only [SimpleGraph.edge_adj]; tauto

private lemma induce_compl_sup_edge_left (G : SimpleGraph V) (v u : V) :
    (G ⊔ SimpleGraph.edge v u).induce ({v}ᶜ : Set V) = G.induce ({v}ᶜ : Set V) := by
  ext a b
  simp only [comap_adj, Function.Embedding.coe_subtype, sup_adj, SimpleGraph.edge_adj,
    or_iff_left_iff_imp]
  exact fun ⟨h, _⟩ ↦ h.elim (fun ⟨ha, _⟩ ↦ (a.2 ha).elim) (fun ⟨_, hb⟩ ↦ (b.2 hb).elim)

private lemma sup_edge_adj_cases {G : SimpleGraph V} {x y a b : V}
    (h : (G ⊔ SimpleGraph.edge x y).Adj a b) :
    G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have h' : G.Adj a b ∨ ((a = x ∧ b = y ∨ a = y ∧ b = x) ∧ a ≠ b) := by
    simpa [sup_adj, SimpleGraph.edge_adj] using h
  exact h'.elim Or.inl fun ⟨h1, _⟩ ↦ h1.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)

private lemma branch_eq_of_mem {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (hB : IsMinorModel H G B) {u w : W} {x : V} (hu : x ∈ B u) (hw : x ∈ B w) : u = w :=
  by_contra fun h ↦ Set.disjoint_left.mp (hB.disjoint h) hu hw

private lemma not_triangle_of_cliqueFree_three {H : SimpleGraph W} (htf : H.CliqueFree 3)
    {a b c : W} (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) : False := by
  classical
  refine htf ({a, b, c} : Finset W) ⟨fun p hp q hq hpq ↦ ?_, ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first | exact (hpq rfl).elim | exact hab | exact hab.symm
                    | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  · rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]), Finset.card_pair hbc.ne]

private lemma reachable_induce_sdiff_singleton {G : SimpleGraph V} {S : Set V} {v : V}
    (hcl : ∀ ⦃a b : V⦄, a ∈ S → b ∈ S → G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b)
    {a b : S} (p : (G.induce S).Walk a b) (ha : a.1 ≠ v) (hb : b.1 ≠ v) :
    (G.induce (S \ {v})).Reachable ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, hb⟩ := by
  classical
  suffices ∀ (k : ℕ) (x y : S) (q : (G.induce S).Walk x y), q.length ≤ k →
      (hx : x.1 ≠ v) → (hy : y.1 ≠ v) →
      (G.induce (S \ {v})).Reachable ⟨x.1, x.2, hx⟩ ⟨y.1, y.2, hy⟩ from
    this p.length a b p le_rfl ha hb
  intro k; induction k with
  | zero => intro x y q hlen _ _; cases q with | nil => exact .refl _ | cons _ _ => simp at hlen
  | succ k ih =>
    intro x y q hlen hx hy
    cases q with
    | nil => exact .refl _
    | @cons x z y hxz q' =>
      simp only [Walk.length_cons, Nat.add_le_add_iff_right] at hlen
      have hxzG : G.Adj x.1 z.1 := hxz
      by_cases hzv : z.1 = v
      · cases q' with
        | nil => exact (hy hzv).elim
        | @cons _ u y hzu q'' =>
          have hzuG : G.Adj z.1 u.1 := hzu
          have hvu : G.Adj v u.1 := hzv ▸ hzuG
          have hvx : G.Adj v x.1 := (hzv ▸ hxzG).symm
          have hu : u.1 ≠ v := hvu.ne'
          have hstep : (G.induce (S \ {v})).Reachable ⟨x.1, x.2, hx⟩ ⟨u.1, u.2, hu⟩ :=
            if hxu : x.1 = u.1 then
              by rw [show (⟨x.1, x.2, hx⟩ : ↥(S \ {v})) = ⟨u.1, u.2, hu⟩ from Subtype.ext hxu]
            else (show (G.induce (S \ {v})).Adj ⟨x.1, x.2, hx⟩ ⟨u.1, u.2, hu⟩ from
              hcl x.2 u.2 hvx hvu hxu).reachable
          simp only [Walk.length_cons] at hlen
          exact hstep.trans (ih u y q'' (by omega) hu hy)
      · exact (show (G.induce (S \ {v})).Adj ⟨x.1, x.2, hx⟩ ⟨z.1, z.2, hzv⟩ from
          hxzG).reachable.trans (ih z y q' hlen hzv hy)

private lemma connected_bypass_add_v {G : SimpleGraph V} {S T : Set V} {v x y : V}
    (hconn : ((G ⊔ SimpleGraph.edge x y).induce S).Connected) (hST : S ⊆ T)
    (hmem : ∀ a ∈ T, a ∈ S ∨ (a = v ∧ x ∈ S)) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hvT : x ∈ S → v ∈ T) : (G.induce T).Connected := by
  have hne : Nonempty T := ⟨⟨hconn.nonempty.some.1, hST hconn.nonempty.some.2⟩⟩
  have hwalk : ∀ {a b : S}, ((G ⊔ SimpleGraph.edge x y).induce S).Walk a b →
      (G.induce T).Reachable ⟨a.1, hST a.2⟩ ⟨b.1, hST b.2⟩ := fun p ↦ by
    induction p with
    | nil => exact .refl _
    | @cons p₁ p₂ _ h12 _ ih =>
      have h12' : (G ⊔ SimpleGraph.edge x y).Adj p₁.1 p₂.1 := h12
      refine .trans ?_ ih
      rcases sup_edge_adj_cases h12' with hG | ⟨hx1, hy2⟩ | ⟨hy1, hx2⟩
      · exact (show (G.induce T).Adj ⟨p₁.1, hST p₁.2⟩ ⟨p₂.1, hST p₂.2⟩ from hG).reachable
      · have hv' := hvT (hx1 ▸ p₁.2)
        have h1 : (G.induce T).Adj ⟨p₁.1, hST p₁.2⟩ ⟨v, hv'⟩ := hx1.symm ▸ hvx.symm
        have h2 : (G.induce T).Adj ⟨v, hv'⟩ ⟨p₂.1, hST p₂.2⟩ := hy2.symm ▸ hvy
        exact h1.reachable.trans h2.reachable
      · have hv' := hvT (hx2 ▸ p₂.2)
        have h1 : (G.induce T).Adj ⟨p₁.1, hST p₁.2⟩ ⟨v, hv'⟩ := hy1.symm ▸ hvy.symm
        have h2 : (G.induce T).Adj ⟨v, hv'⟩ ⟨p₂.1, hST p₂.2⟩ := hx2.symm ▸ hvx
        exact h1.reachable.trans h2.reachable
  have hto : ∀ z : T, ∃ (a : V) (ha : a ∈ S), (G.induce T).Reachable z ⟨a, hST ha⟩ := fun z ↦
    (hmem z.1 z.2).elim (fun hz ↦ ⟨z.1, hz, .refl _⟩) fun ⟨hzv, hxS⟩ ↦
      ⟨x, hxS, (show (G.induce T).Adj z ⟨x, hST hxS⟩ by
        change G.Adj z.1 x; rw [hzv]; exact hvx).reachable⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a₀, ha₀, hra⟩ := hto a; obtain ⟨b₀, hb₀, hrb⟩ := hto b
  obtain ⟨p⟩ := hconn ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩
  exact hra.trans ((hwalk p).trans hrb.symm)

private lemma isMinor_of_sup_edge_unused {H : SimpleGraph W} {G : SimpleGraph V} {x y : V}
    {B : W → Set V} (hB : IsMinorModel H (G ⊔ SimpleGraph.edge x y) B)
    (hno : ∀ w₁ w₂ : W, (w₁ = w₂ ∨ H.Adj w₁ w₂) → ¬ (x ∈ B w₁ ∧ y ∈ B w₂)) : IsMinor H G := by
  refine (isMinor_iff H G).mpr
    ⟨B, (isMinorModel_iff _ _ _).mpr ⟨hB.nonempty, fun w ↦ ?_, fun _ _ h ↦ hB.disjoint h, ?_⟩⟩
  · have : Nonempty (B w) := (hB.nonempty w).to_subtype
    refine ⟨fun a b ↦ ?_⟩; obtain ⟨p⟩ := hB.connected w a b
    induction p with
    | nil => exact .refl _
    | @cons p₁ p₂ _ h12 _ ih =>
      have h12' : (G ⊔ SimpleGraph.edge x y).Adj p₁.1 p₂.1 := h12
      rcases sup_edge_adj_cases h12' with hG | ⟨hx1, hy2⟩ | ⟨hy1, hx2⟩
      · exact (show (G.induce (B w)).Adj p₁ p₂ from hG).reachable.trans ih
      · exact (hno w w (Or.inl rfl) ⟨hx1 ▸ p₁.2, hy2 ▸ p₂.2⟩).elim
      · exact (hno w w (Or.inl rfl) ⟨hx2 ▸ p₂.2, hy1 ▸ p₁.2⟩).elim
  · intro w₁ w₂ hadj; obtain ⟨a, ha, b, hb, hab⟩ := hB.exists_adj hadj
    rcases sup_edge_adj_cases hab with hG | ⟨hx1, hy2⟩ | ⟨hy1, hx2⟩
    · exact ⟨a, ha, b, hb, hG⟩
    · exact (hno w₁ w₂ (Or.inr hadj) ⟨hx1 ▸ ha, hy2 ▸ hb⟩).elim
    · exact (hno w₂ w₁ (Or.inr hadj.symm) ⟨hx2 ▸ hb, hy1 ▸ ha⟩).elim

private lemma exists_adj_mem_branch_of_deg_lt [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : W → Set V} (hB : IsMinorModel H G B) {w : W} {v : V}
    (hv : v ∈ B w) (hlt : G.degree v < H.degree w) : ∃ z ∈ B w, G.Adj v z := by
  classical
  by_contra hno; push Not at hno
  have hsing : ∀ x ∈ B w, x = v := fun x hx ↦ by
    obtain ⟨p⟩ := hB.connected w ⟨v, hv⟩ ⟨x, hx⟩
    cases p with | nil => rfl | @cons _ z _ hvz _ => exact (hno z.1 z.2 hvz).elim
  let f : H.neighborFinset w → G.neighborFinset v := fun w' ↦
    let hex := hB.exists_adj ((mem_neighborFinset H w w'.1).mp w'.2)
    ⟨hex.choose_spec.2.choose, (mem_neighborFinset G v _).mpr
      (hsing hex.choose hex.choose_spec.1 ▸ hex.choose_spec.2.choose_spec.2)⟩
  have hf : Function.Injective f := fun w₁ w₂ heq ↦ Subtype.ext <| by_contra fun hne ↦ by
    have h1 : (f w₁).1 ∈ B w₁.1 :=
      (hB.exists_adj ((mem_neighborFinset H w w₁.1).mp w₁.2)).choose_spec.2.choose_spec.1
    have h2 : (f w₂).1 ∈ B w₂.1 :=
      (hB.exists_adj ((mem_neighborFinset H w w₂.1).mp w₂.2)).choose_spec.2.choose_spec.1
    exact Set.disjoint_left.mp (hB.disjoint hne) h1 (congrArg Subtype.val heq ▸ h2)
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_coe, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree] at hle; omega

private lemma isMinor_induce_compl_of_simplicial [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdeg : ∀ w : W, G.degree v < H.degree w)
    (hcl : ∀ ⦃x y : V⦄, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y)
    (hmin : IsMinor H G) : IsMinor H (G.induce ({v}ᶜ : Set V)) := by
  classical
  obtain ⟨B, hB⟩ := (isMinor_iff H G).mp hmin
  let B' : W → Set ({v}ᶜ : Set V) := fun w ↦ {a | a.1 ∈ B w}
  have hne : ∀ w, (B' w).Nonempty := fun w ↦
    if hv : v ∈ B w then
      let ⟨z, hz, hvz⟩ := exists_adj_mem_branch_of_deg_lt hB hv (hdeg w); ⟨⟨z, hvz.ne'⟩, hz⟩
    else let ⟨x, hx⟩ := hB.nonempty w; ⟨⟨x, fun h ↦ hv (h ▸ hx)⟩, hx⟩
  refine (isMinor_iff H _).mpr ⟨B', (isMinorModel_iff _ _ _).mpr ⟨hne, fun w ↦ ?_,
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp (hB.disjoint hne) h1 h2,
    fun w₁ w₂ hadj ↦ ?_⟩⟩
  · have : Nonempty (B' w) := (hne w).to_subtype
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p⟩ := hB.connected w ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
    obtain ⟨q⟩ := reachable_induce_sdiff_singleton (v := v)
      (fun _ _ _ _ hx hy hne ↦ hcl hx hy hne) p a.1.2 b.1.2
    have hmap : ∀ {x y : ↥(B w \ {v})}, (G.induce (B w \ {v})).Walk x y →
        ((G.induce ({v}ᶜ : Set V)).induce (B' w)).Reachable
          ⟨⟨x.1, x.2.2⟩, x.2.1⟩ ⟨⟨y.1, y.2.2⟩, y.2.1⟩ := fun walk ↦ by
      induction walk with
      | nil => exact .refl _
      | @cons p₁ p₂ _ h12 _ ih =>
        exact (show ((G.induce ({v}ᶜ : Set V)).induce (B' w)).Adj
          ⟨⟨p₁.1, p₁.2.2⟩, p₁.2.1⟩ ⟨⟨p₂.1, p₂.2.2⟩, p₂.2.1⟩ from h12).reachable.trans ih
    exact hmap q
  · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    by_cases hxv : x = v
    · subst x; obtain ⟨z, hz, hvz⟩ := exists_adj_mem_branch_of_deg_lt hB hx (hdeg w₁)
      have hzy : z ≠ y := fun h ↦ Set.disjoint_left.mp (hB.disjoint hadj.ne) hz (h ▸ hy)
      exact ⟨⟨z, hvz.ne'⟩, hz, ⟨y, hxy.ne'⟩, hy, hcl hvz hxy hzy⟩
    · by_cases hyv : y = v
      · subst y; obtain ⟨z, hz, hvz⟩ := exists_adj_mem_branch_of_deg_lt hB hy (hdeg w₂)
        have hxz : x ≠ z := fun h ↦ Set.disjoint_left.mp (hB.disjoint hadj.ne) hx (h ▸ hz)
        exact ⟨⟨x, hxv⟩, hx, ⟨z, hvz.ne'⟩, hz, hcl hxy.symm hvz hxz⟩
      · exact ⟨⟨x, hxv⟩, hx, ⟨y, hyv⟩, hy, hxy⟩

private lemma isMinor_induce_compl_of_unique_adj [Fintype W] [Finite V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    (hdeg : ∀ w : W, 2 ≤ H.degree w) {v u : V}
    (hnb : ∀ z, G.Adj v z ↔ z = u) (hmin : IsMinor H G) :
    IsMinor H (G.induce ({v}ᶜ : Set V)) := by
  classical
  let _ := Fintype.ofFinite V
  have hdeg1 : G.degree v = 1 := by
    have hset : G.neighborFinset v = {u} := by
      ext z; simp only [mem_neighborFinset, hnb, Finset.mem_singleton]
    rw [SimpleGraph.degree, hset, Finset.card_singleton]
  exact isMinor_induce_compl_of_simplicial (v := v) (fun w ↦ by have := hdeg w; omega)
    (fun x y hx hy hxy ↦ by rw [hnb] at hx hy; exact (hxy (hx.trans hy.symm)).elim) hmin

private lemma isMinorSaturated_induce_compl_of_simplicial [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hsat : IsMinorSaturated H G) (hdeg : ∀ w : W, G.degree v < H.degree w)
    (hcl : ∀ ⦃x y : V⦄, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y) :
    IsMinorSaturated H (G.induce ({v}ᶜ : Set V)) := by
  classical
  obtain ⟨hfree, hadd⟩ := isMinorSaturated_iff.mp hsat
  refine isMinorSaturated_iff.mpr
    ⟨fun h ↦ hfree (h.trans (isMinor_induce G ({v}ᶜ : Set V))), fun a b hab hnadj ↦ ?_⟩
  have hnb : ∀ z : V, (G ⊔ SimpleGraph.edge a.1 b.1).Adj v z ↔ G.Adj v z := fun z ↦ by
    simp only [sup_adj, SimpleGraph.edge_adj, or_iff_left_iff_imp]
    exact fun ⟨h, _⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ (a.2 h1.symm).elim) (fun ⟨h1, _⟩ ↦ (b.2 h1.symm).elim)
  have hdeg' : (G ⊔ SimpleGraph.edge a.1 b.1).degree v = G.degree v := by
    simp only [SimpleGraph.degree]; congr 1; ext z; simp only [mem_neighborFinset, hnb]
  have hmin_del := isMinor_induce_compl_of_simplicial (v := v) (fun w ↦ hdeg' ▸ hdeg w)
    (fun x y hx hy hxy ↦ Or.inl (hcl ((hnb x).mp hx) ((hnb y).mp hy) hxy))
    (hadd (fun h ↦ hab (Subtype.ext h)) hnadj)
  have heq : (G ⊔ SimpleGraph.edge a.1 b.1).induce ({v}ᶜ : Set V) =
      G.induce ({v}ᶜ : Set V) ⊔ SimpleGraph.edge a b := by
    ext p q; simp only [comap_adj, Function.Embedding.coe_subtype, sup_adj,
      SimpleGraph.edge_adj, ne_eq, Subtype.ext_iff]
  rwa [heq] at hmin_del

private lemma isMinor_of_sup_edge_of_common_adj {H : SimpleGraph W} {G : SimpleGraph V}
    {v x y : V} (hvx : G.Adj v x) (hvy : G.Adj v y)
    {B : W → Set V} (hB : IsMinorModel H (G ⊔ SimpleGraph.edge x y) B)
    (hcase : (∀ w, v ∉ B w) ∨ (∃ u, v ∈ B u ∧ x ∈ B u)) : IsMinor H G := by
  classical
  have hbuild : ∀ (B' : W → Set V), (∀ w, B w ⊆ B' w) →
      (∀ w z, z ∈ B' w → z ∈ B w ∨ (z = v ∧ x ∈ B w)) →
      Pairwise (fun u w ↦ Disjoint (B' u) (B' w)) → (∀ w, x ∈ B w → v ∈ B' w) → IsMinor H G :=
    fun B' hsub hmem hdisj hxv ↦ (isMinor_iff H G).mpr ⟨B', (isMinorModel_iff _ _ _).mpr
      ⟨fun w ↦ (hB.nonempty w).mono (hsub w),
       fun w ↦ connected_bypass_add_v (hB.connected w) (hsub w) (hmem w) hvx hvy (hxv w), hdisj,
       fun w₁ w₂ hadj ↦ by
         obtain ⟨a, ha, b, hb, hab⟩ := hB.exists_adj hadj
         rcases sup_edge_adj_cases hab with hG | ⟨hx1, hy2⟩ | ⟨hy1, hx2⟩
         · exact ⟨a, hsub w₁ ha, b, hsub w₂ hb, hG⟩
         · exact ⟨v, hxv w₁ (hx1 ▸ ha), y, hsub w₂ (hy2 ▸ hb), hvy⟩
         · exact ⟨y, hsub w₁ (hy1 ▸ ha), v, hxv w₂ (hx2 ▸ hb), hvy.symm⟩⟩⟩
  rcases hcase with hnotv | ⟨u, hvu, hxu⟩
  · let B' : W → Set V := fun w ↦ if x ∈ B w then B w ∪ {v} else B w
    refine hbuild B' (fun w ↦ by by_cases hx : x ∈ B w <;> simp [B', hx])
      (fun w z hz ↦ by dsimp only [B'] at hz; split_ifs at hz with hx
                       · exact hz.elim Or.inl fun h ↦ Or.inr ⟨h, hx⟩
                       · exact Or.inl hz)
      (fun w₁ w₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
        dsimp only [B'] at hz₁ hz₂; split_ifs at hz₁ hz₂ with hx₁ hx₂
        · exact Set.disjoint_left.mp (hB.disjoint hne) hx₁ hx₂
        · exact hz₁.elim (fun h1 ↦ Set.disjoint_left.mp (hB.disjoint hne) h1 hz₂)
            (fun h ↦ hnotv w₂ (h ▸ hz₂))
        · exact hz₂.elim (fun h2 ↦ Set.disjoint_left.mp (hB.disjoint hne) hz₁ h2)
            (fun h ↦ hnotv w₁ (h ▸ hz₁))
        · exact Set.disjoint_left.mp (hB.disjoint hne) hz₁ hz₂) (fun w hx ↦ by simp [B', hx])
  · exact hbuild B (fun _ ↦ Set.Subset.rfl) (fun _ _ h ↦ Or.inl h)
      (fun _ _ h ↦ hB.disjoint h) (fun w hxw ↦ branch_eq_of_mem hB hxw hxu ▸ hvu)

private lemma exists_third_adj_in_branch_or_isMinor [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v x y : V} (hvx : G.Adj v x) (hvy : G.Adj v y) (hdeg : ∀ w : W, G.degree v < H.degree w)
    {B : W → Set V} (hB : IsMinorModel H (G ⊔ SimpleGraph.edge x y) B) :
    IsMinor H G ∨ ∃ u : W, v ∈ B u ∧ x ∉ B u ∧ y ∉ B u ∧ ∃ z ∈ B u, G.Adj v z := by
  classical
  have hnb : ∀ a : V, (G ⊔ SimpleGraph.edge x y).Adj v a ↔ G.Adj v a := fun a ↦ by
    simp only [sup_adj, SimpleGraph.edge_adj, or_iff_left_iff_imp]
    exact fun ⟨h, _⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ (hvx.ne h1).elim) (fun ⟨h1, _⟩ ↦ (hvy.ne h1).elim)
  have hdeg' : (G ⊔ SimpleGraph.edge x y).degree v = G.degree v := by
    simp only [SimpleGraph.degree]; congr 1; ext a; simp only [mem_neighborFinset, hnb]
  by_cases hmem : ∃ u : W, v ∈ B u
  · obtain ⟨u, hvu⟩ := hmem
    by_cases hxu : x ∈ B u
    · exact Or.inl (isMinor_of_sup_edge_of_common_adj hvx hvy hB (Or.inr ⟨u, hvu, hxu⟩))
    · by_cases hyu : y ∈ B u
      · rw [edge_comm] at hB
        exact Or.inl (isMinor_of_sup_edge_of_common_adj hvy hvx hB (Or.inr ⟨u, hvu, hyu⟩))
      · obtain ⟨z, hzu, hvz⟩ := exists_adj_mem_branch_of_deg_lt hB hvu (hdeg' ▸ hdeg u)
        exact Or.inr ⟨u, hvu, hxu, hyu, z, hzu, (hnb z).mp hvz⟩
  · push Not at hmem
    exact Or.inl (isMinor_of_sup_edge_of_common_adj hvx hvy hB (Or.inl hmem))

/-! ### 2. Low-Degree Vertex Lemmas for `δ(H) ≥ 3` -/

/-- If `δ(H) ≥ 3`, then an $\mathcal{M}(H)$-saturated graph on at least `2` vertices has no
isolated vertices. -/
theorem one_le_degree_of_isMinorSaturated [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ w : W, 3 ≤ H.degree w) (hsat : IsMinorSaturated H G)
    (hcard : 2 ≤ Fintype.card V) (v : V) : 1 ≤ G.degree v := by
  classical
  by_contra hlt; have hdeg0 : G.degree v = 0 := by omega
  have hex : ∃ u : V, u ≠ v := by_contra fun h ↦ by
    push Not at h
    have := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ (h a).trans (h b).symm⟩; omega
  obtain ⟨u, huv⟩ := hex
  have hno_adj : ∀ z, ¬ G.Adj v z := fun z h ↦ by
    have : 0 < G.degree v := Finset.card_pos.mpr ⟨z, (mem_neighborFinset G v z).mpr h⟩; omega
  obtain ⟨hfree, hadd⟩ := isMinorSaturated_iff.mp hsat
  have hnb : ∀ z : V, (G ⊔ SimpleGraph.edge v u).Adj v z ↔ z = u := fun z ↦ by
    simp only [sup_adj, SimpleGraph.edge_adj, hno_adj z, false_or]
    exact ⟨fun ⟨h, _⟩ ↦ h.elim (fun ⟨_, h2⟩ ↦ h2) (fun ⟨h1, _⟩ ↦ (huv h1.symm).elim),
      fun h ↦ by simp [h, huv.symm]⟩
  have hmin_del := isMinor_induce_compl_of_unique_adj (fun w ↦ by have := hdeg w; omega) hnb
    (hadd huv.symm (hno_adj u))
  rw [induce_compl_sup_edge_left] at hmin_del
  exact hfree (hmin_del.trans (isMinor_induce G ({v}ᶜ : Set V)))

/-- If `δ(H) ≥ 3`, then an $\mathcal{M}(H)$-saturated graph on at least `3` vertices has minimum
degree at least `2`. -/
theorem two_le_degree_of_isMinorSaturated [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ w : W, 3 ≤ H.degree w) (hsat : IsMinorSaturated H G)
    (hcard : 3 ≤ Fintype.card V) (v : V) : 2 ≤ G.degree v := by
  classical
  have h1 := one_le_degree_of_isMinorSaturated hdeg hsat (by omega) v
  by_contra hlt; have hdeg1 : G.degree v = 1 := by omega
  obtain ⟨w, hvw_set⟩ := Finset.card_eq_one.mp hdeg1
  have hnb_v : ∀ z : V, G.Adj v z ↔ z = w := fun z ↦ by
    rw [← mem_neighborFinset, hvw_set, Finset.mem_singleton]
  have hvw : G.Adj v w := (hnb_v w).mpr rfl
  obtain ⟨hfree, hadd⟩ := isMinorSaturated_iff.mp hsat
  by_cases hother : ∃ u : V, G.Adj w u ∧ u ≠ v
  · obtain ⟨u, hwu, huv⟩ := hother
    have hnb' : ∀ z : V, (G ⊔ SimpleGraph.edge v u).Adj v z ↔ z = w ∨ z = u := fun z ↦ by
      simp only [sup_adj, SimpleGraph.edge_adj, hnb_v]
      exact ⟨fun h ↦ h.elim Or.inl fun ⟨h1, _⟩ ↦
        h1.elim (fun ⟨_, h2⟩ ↦ Or.inr h2) (fun ⟨h2, _⟩ ↦ (huv h2.symm).elim),
        fun h ↦ h.elim Or.inl fun h2 ↦ Or.inr (by simp [h2, huv.symm])⟩
    have hdeg' : (G ⊔ SimpleGraph.edge v u).degree v = 2 := by
      have hset : (G ⊔ SimpleGraph.edge v u).neighborFinset v = {w, u} := by
        ext z; simp only [mem_neighborFinset, hnb', Finset.mem_insert, Finset.mem_singleton]
      rw [SimpleGraph.degree, hset, Finset.card_pair hwu.ne]
    have hmin_del := isMinor_induce_compl_of_simplicial (v := v)
      (fun x ↦ by have := hdeg x; omega)
      (fun x y hx hy hxy ↦ by
        rw [hnb'] at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        all_goals first | exact (hxy rfl).elim | exact Or.inl hwu | exact Or.inl hwu.symm)
      (hadd huv.symm fun h ↦ hwu.ne' ((hnb_v u).mp h))
    rw [induce_compl_sup_edge_left] at hmin_del
    exact hfree (hmin_del.trans (isMinor_induce G ({v}ᶜ : Set V)))
  · push Not at hother
    have hex_u : ∃ u : V, u ≠ v ∧ u ≠ w := by_contra fun h ↦ by
      push Not at h
      have hsub : (Finset.univ : Finset V) ⊆ {v, w} := fun z _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact if hzv : z = v then Or.inl hzv else Or.inr (h z hzv)
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.card_univ] at this; omega
    obtain ⟨u, huv, huw⟩ := hex_u
    let G₁ := G ⊔ SimpleGraph.edge v u
    have hnb_w1 : ∀ z : V, G₁.Adj w z ↔ z = v := fun z ↦ by
      simp only [G₁, sup_adj, SimpleGraph.edge_adj]
      exact ⟨fun h ↦ h.elim (hother z) fun ⟨h1, _⟩ ↦
        h1.elim (fun ⟨h2, _⟩ ↦ (hvw.ne' h2).elim) (fun ⟨h2, _⟩ ↦ (huw h2.symm).elim),
        fun h ↦ Or.inl (h ▸ hvw.symm)⟩
    have hmin1 := isMinor_induce_compl_of_unique_adj (G := G₁) (fun x ↦ by have := hdeg x; omega)
      hnb_w1 (hadd huv.symm fun h ↦ huw ((hnb_v u).mp h))
    let v' : ({w}ᶜ : Set V) := ⟨v, hvw.ne⟩
    have hnb_v' : ∀ z : ({w}ᶜ : Set V), (G₁.induce ({w}ᶜ : Set V)).Adj v' z ↔ z = ⟨u, huw⟩ :=
      fun z ↦ by
        simp only [comap_adj, Function.Embedding.coe_subtype, G₁, sup_adj, SimpleGraph.edge_adj,
          hnb_v, v', Subtype.ext_iff]
        exact ⟨fun h ↦ h.elim (fun hzw ↦ (z.2 hzw).elim) fun ⟨h1, _⟩ ↦
          h1.elim (fun ⟨_, h2⟩ ↦ h2) (fun ⟨h2, _⟩ ↦ (huv h2.symm).elim),
          fun h ↦ Or.inr (by simp [h, huv.symm])⟩
    have hmin2 := isMinor_induce_compl_of_unique_adj (fun x ↦ by have := hdeg x; omega) hnb_v' hmin1
    exact hfree (hmin2.trans <| IsMinor.of_injective_of_adj (f := fun a ↦ a.1.1)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) fun a b hab ↦
        (sup_edge_adj_cases hab).elim id fun h ↦
          h.elim (fun ⟨ha, _⟩ ↦ (a.2 (Subtype.ext ha)).elim)
            (fun ⟨_, hb⟩ ↦ (b.2 (Subtype.ext hb)).elim))

/-- If `δ(H) ≥ 3` and `v` has degree `2` in an $\mathcal{M}(H)$-saturated graph `G`, then its
two neighbors are adjacent in `G`. -/
theorem adj_of_degree_two_of_isMinorSaturated [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ w : W, 3 ≤ H.degree w) (hsat : IsMinorSaturated H G)
    {v x y : V} (hv : G.degree v = 2) (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y) :
    G.Adj x y := by
  classical
  have hnb : ∀ z : V, G.Adj v z ↔ z = x ∨ z = y := by
    have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset v := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair hxy, card_neighborFinset_eq_degree, hv])
    intro z; rw [← mem_neighborFinset, ← heq]; simp
  by_contra hnadj
  obtain ⟨hfree, hadd⟩ := isMinorSaturated_iff.mp hsat
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp (hadd hxy hnadj)
  rcases exists_third_adj_in_branch_or_isMinor hvx hvy (fun w ↦ by have := hdeg w; omega) hB with
    hmin | ⟨u, _, hxu, hyu, z, hzu, hvz⟩
  · exact hfree hmin
  · exact ((hnb z).mp hvz).elim (fun h ↦ hxu (h ▸ hzu)) (fun h ↦ hyu (h ▸ hzu))

/-- If `δ(H) ≥ 3` and `v` has degree `2` in an $\mathcal{M}(H)$-saturated graph `G`, then
`G - v` (`G.induce {v}ᶜ`) is again $\mathcal{M}(H)$-saturated. -/
theorem isMinorSaturated_induce_compl_of_degree_two [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ w : W, 3 ≤ H.degree w) (hsat : IsMinorSaturated H G)
    {v : V} (hv : G.degree v = 2) : IsMinorSaturated H (G.induce ({v}ᶜ : Set V)) :=
  isMinorSaturated_induce_compl_of_simplicial hsat (fun w ↦ by have := hdeg w; omega)
    fun _ _ hx hy hne ↦ adj_of_degree_two_of_isMinorSaturated hdeg hsat hv hx hy hne

/-! ### 3. Low-Degree Vertex Lemmas for Triangle-Free `H` with `δ(H) ≥ 4` -/

private lemma isMinor_of_move_deg_three {H : SimpleGraph W} {G : SimpleGraph V}
    {v x y z : V} (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hnb : ∀ a : V, G.Adj v a → a = x ∨ a = y ∨ a = z)
    {B : W → Set V} (hB : IsMinorModel H (G ⊔ SimpleGraph.edge x y) B)
    {u w₁ w₂ : W} (hvu : v ∈ B u) (hzu : z ∈ B u) (hxu : x ∉ B u) (hyu : y ∉ B u)
    (hx₁ : x ∈ B w₁) (hy₂ : y ∈ B w₂) (hcond : w₁ = w₂ ∨ ¬ H.Adj u w₂) : IsMinor H G := by
  classical
  have hw₁u : w₁ ≠ u := fun h ↦ hxu (h ▸ hx₁)
  let B' : W → Set V := fun w ↦
    if w = u then B u \ {v} else if w = w₁ then B w₁ ∪ {v} else B w
  have hsub_ne : ∀ w a, a ∈ B w → a ≠ v → a ∈ B' w := fun w a ha hne ↦ by
    dsimp only [B']; split_ifs with h1 h2
    · exact ⟨h1 ▸ ha, hne⟩
    · exact Or.inl (h2 ▸ ha)
    · exact ha
  have hv_w₁ : v ∈ B' w₁ := by simp [B', hw₁u]
  have hz_u : z ∈ B' u := by simp [B', hzu, hvz.ne']
  have hne : ∀ w, (B' w).Nonempty := fun w ↦ by
    dsimp only [B']; split_ifs
    · exact ⟨z, hzu, hvz.ne'⟩
    · exact ⟨x, Or.inl hx₁⟩
    · exact hB.nonempty w
  refine (isMinor_iff H G).mpr ⟨B', (isMinorModel_iff _ _ _).mpr ⟨hne, fun w ↦ ?_, ?_, ?_⟩⟩
  · by_cases hwu : w = u
    · subst w
      have hBu_eq : B' u = B u \ {v} := by simp [B']
      have hwalkG : ∀ {a b : B u}, ((G ⊔ SimpleGraph.edge x y).induce (B u)).Walk a b →
          (G.induce (B u)).Reachable a b := fun p ↦ by
        induction p with
        | nil => exact .refl _
        | @cons p₁ p₂ _ h12 _ ih =>
          have h12' : (G ⊔ SimpleGraph.edge x y).Adj p₁.1 p₂.1 := h12
          rcases sup_edge_adj_cases h12' with hG | ⟨hx1, _⟩ | ⟨hy1, _⟩
          · exact (show (G.induce (B u)).Adj p₁ p₂ from hG).reachable.trans ih
          · exact (hxu (hx1 ▸ p₁.2)).elim
          · exact (hyu (hy1 ▸ p₁.2)).elim
      have huniq : ∀ {a : V}, a ∈ B u → G.Adj v a → a = z := fun ha hva ↦
        (hnb _ hva).elim (fun h ↦ (hxu (h ▸ ha)).elim) fun h ↦
          h.elim (fun h ↦ (hyu (h ▸ ha)).elim) id
      rw [hBu_eq]; have : Nonempty ↥(B u \ {v}) := ⟨⟨z, hzu, hvz.ne'⟩⟩
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨p⟩ := hB.connected u ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩; obtain ⟨q⟩ := hwalkG p
      exact reachable_induce_sdiff_singleton (G := G) (S := B u) (v := v)
        (fun _ _ ha₁ hb₁ hva hvb hne ↦ (hne ((huniq ha₁ hva).trans (huniq hb₁ hvb).symm)).elim)
        q a.2.2 b.2.2
    · refine connected_bypass_add_v (hB.connected w)
        (by
          dsimp only [B']; simp only [hwu, ↓reduceIte]; split_ifs with h
          · exact h ▸ Set.subset_union_left
          · exact Set.Subset.rfl)
        (fun a ha ↦ by
          dsimp only [B'] at ha; simp only [hwu, ↓reduceIte] at ha; split_ifs at ha with h
          · exact ha.elim (fun h1 ↦ Or.inl (h ▸ h1)) fun h' ↦ Or.inr ⟨h', h ▸ hx₁⟩
          · exact Or.inl ha) hvx hvy fun hx ↦ branch_eq_of_mem hB hx hx₁ ▸ hv_w₁
  · intro a b hab; rw [Set.disjoint_left]; intro p hpa hpb
    by_cases hpv : p = v
    · have hau : a ≠ u := fun h ↦ by subst h; rw [hpv] at hpa; simp [B'] at hpa
      have hbu : b ≠ u := fun h ↦ by subst h; rw [hpv] at hpb; simp [B'] at hpb
      have haw₁ : a = w₁ := by_contra fun h ↦
        hau (branch_eq_of_mem hB (by simpa [B', hau, h, hpv] using hpa) hvu)
      have hbw₁ : b = w₁ := by_contra fun h ↦
        hbu (branch_eq_of_mem hB (by simpa [B', hbu, h, hpv] using hpb) hvu)
      exact hab (haw₁.trans hbw₁.symm)
    · have hmemB : ∀ c, p ∈ B' c → p ∈ B c := fun c hc ↦ by
        dsimp only [B'] at hc; split_ifs at hc with h1 h2
        · exact h1 ▸ hc.1
        · exact h2 ▸ hc.resolve_right hpv
        · exact hc
      exact Set.disjoint_left.mp (hB.disjoint hab) (hmemB a hpa) (hmemB b hpb)
  · have hv_edge : ∀ {b : W} {q : V}, H.Adj u b → q ∈ B b → G.Adj v q →
        ∃ r ∈ B' u, ∃ s ∈ B' b, G.Adj r s := fun hub hqb hvq ↦ by
      rcases hnb _ hvq with rfl | rfl | rfl
      · exact ⟨z, hz_u, v, branch_eq_of_mem hB hqb hx₁ ▸ hv_w₁, hvz.symm⟩
      · have hbw₂ : _ = w₂ := branch_eq_of_mem hB hqb hy₂; subst hbw₂
        exact hcond.elim (fun h ↦ ⟨z, hz_u, v, h ▸ hv_w₁, hvz.symm⟩) (fun hno ↦ (hno hub).elim)
      · exact (hub.ne (branch_eq_of_mem hB hzu hqb)).elim
    intro a b hab; obtain ⟨p, hpa, q, hqb, hpq⟩ := hB.exists_adj hab
    rcases sup_edge_adj_cases hpq with hG | ⟨hx1, hy2⟩ | ⟨hy1, hx2⟩
    · by_cases hpv : p = v
      · have hau : a = u := branch_eq_of_mem hB (hpv ▸ hpa) hvu
        subst a; exact hv_edge hab hqb (hpv ▸ hG)
      · by_cases hqv : q = v
        · have hbu : b = u := branch_eq_of_mem hB (hqv ▸ hqb) hvu; subst b
          obtain ⟨r, hr, s, hs, hrs⟩ := hv_edge hab.symm hpa (hqv ▸ hG.symm)
          exact ⟨s, hs, r, hr, hrs.symm⟩
        · exact ⟨p, hsub_ne a p hpa hpv, q, hsub_ne b q hqb hqv, hG⟩
    · exact ⟨v, branch_eq_of_mem hB (hx1 ▸ hpa) hx₁ ▸ hv_w₁,
        y, hsub_ne b y (hy2 ▸ hqb) hvy.ne', hvy⟩
    · exact ⟨y, hsub_ne a y (hy1 ▸ hpa) hvy.ne',
        v, branch_eq_of_mem hB (hx2 ▸ hqb) hx₁ ▸ hv_w₁, hvy.symm⟩

/-- If `H` is triangle-free with `δ(H) ≥ 4` and `v` has degree `3` in an
$\mathcal{M}(H)$-saturated graph `G`, then any two distinct neighbors of `v` are adjacent in `G`
(so the neighborhood of `v` forms a triangle). -/
theorem adj_of_degree_three_of_cliqueFree_three [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : H.CliqueFree 3) (hdeg : ∀ w : W, 4 ≤ H.degree w) (hsat : IsMinorSaturated H G)
    {v x y : V} (hv : G.degree v = 3) (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y) :
    G.Adj x y := by
  classical
  have hsub_xy : ({x, y} : Finset V) ⊆ G.neighborFinset v := fun a ha ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [mem_neighborFinset]; rcases ha with rfl | rfl <;> assumption
  have hcard_sdiff : (G.neighborFinset v \ {x, y}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_xy, card_neighborFinset_eq_degree, hv,
      Finset.card_pair hxy]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hnb : ∀ a : V, G.Adj v a → a = x ∨ a = y ∨ a = z := fun a ha ↦
    if hax : a = x then Or.inl hax else if hay : a = y then Or.inr (Or.inl hay)
    else Or.inr (Or.inr (Finset.mem_singleton.mp (hz_eq ▸ Finset.mem_sdiff.mpr
      ⟨(mem_neighborFinset G v a).mpr ha, by simp [hax, hay]⟩)))
  by_contra hnadj
  obtain ⟨hfree, hadd⟩ := isMinorSaturated_iff.mp hsat
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp (hadd hxy hnadj)
  rcases exists_third_adj_in_branch_or_isMinor hvx hvy (fun w ↦ by have := hdeg w; omega) hB with
    hmin | ⟨u, hvu, hxu, hyu, a, hau, hva⟩
  · exact hfree hmin
  · have haz : a = z := (hnb a hva).elim (fun h ↦ (hxu (h ▸ hau)).elim) fun h ↦
      h.elim (fun h ↦ (hyu (h ▸ hau)).elim) id
    subst a
    by_cases hex : (∃ w₁, x ∈ B w₁) ∧ (∃ w₂, y ∈ B w₂)
    · obtain ⟨⟨w₁, hx₁⟩, ⟨w₂, hy₂⟩⟩ := hex
      by_cases h12 : w₁ = w₂
      · exact hfree (isMinor_of_move_deg_three hvx hvy hva hnb hB hvu hau hxu hyu hx₁ hy₂
          (Or.inl h12))
      · by_cases hadj12 : H.Adj w₁ w₂
        · by_cases huw₂ : H.Adj u w₂
          · have hnot_uw₁ : ¬ H.Adj u w₁ := fun huw₁ ↦
              not_triangle_of_cliqueFree_three htf huw₁ huw₂ hadj12
            rw [edge_comm] at hB
            exact hfree (isMinor_of_move_deg_three hvy hvx hva
              (fun p hp ↦ by rcases hnb p hp with rfl | rfl | rfl <;> tauto)
              hB hvu hau hyu hxu hy₂ hx₁ (Or.inr hnot_uw₁))
          · exact hfree (isMinor_of_move_deg_three hvx hvy hva hnb hB hvu hau hxu hyu hx₁ hy₂
              (Or.inr huw₂))
        · exact hfree (isMinor_of_sup_edge_unused hB fun w₁' w₂' hrel ⟨h1, h2⟩ ↦
            have e1 := branch_eq_of_mem hB h1 hx₁; have e2 := branch_eq_of_mem hB h2 hy₂
            hrel.elim (fun h ↦ h12 (e1.symm.trans (h ▸ e2))) (fun h ↦ hadj12 (e1 ▸ e2 ▸ h)))
    · exact hfree (isMinor_of_sup_edge_unused hB fun w₁' w₂' _ ⟨h1, h2⟩ ↦
        hex ⟨⟨w₁', h1⟩, ⟨w₂', h2⟩⟩)

/-- If `H` is triangle-free with `δ(H) ≥ 4` and `v` has degree `3` in an
$\mathcal{M}(H)$-saturated graph `G`, then `G - v` is again $\mathcal{M}(H)$-saturated. -/
theorem isMinorSaturated_induce_compl_of_degree_three [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : H.CliqueFree 3) (hdeg : ∀ w : W, 4 ≤ H.degree w) (hsat : IsMinorSaturated H G)
    {v : V} (hv : G.degree v = 3) : IsMinorSaturated H (G.induce ({v}ᶜ : Set V)) :=
  isMinorSaturated_induce_compl_of_simplicial hsat (fun w ↦ by have := hdeg w; omega)
    fun _ _ hx hy hne ↦ adj_of_degree_three_of_cliqueFree_three htf hdeg hsat hv hx hy hne

/-! ### 4. Counterexamples to Literal `n ≥ 4` in Theorem 2.1 Part 1 (`H = K_4`) -/

private def k4MinusEdge : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬ (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun h' ↦ h (by tauto)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance : DecidableRel k4MinusEdge.Adj := fun _ _ ↦ by dsimp [k4MinusEdge]; infer_instance

private lemma k4MinusEdge_isMinorSaturated :
    IsMinorSaturated (completeGraph (Fin 4)) k4MinusEdge := by
  refine isMinorSaturated_iff.mpr ⟨fun hmin ↦ ?_, fun u v huv hnadj ↦ ?_⟩
  · have hle := hmin.ncard_edgeSet_le
    rw [ncard_edgeSet_eq_card_edgeFinset', ncard_edgeSet_eq_card_edgeFinset'] at hle
    have h1 : (completeGraph (Fin 4)).edgeFinset.card = 6 := by decide
    have h2 : k4MinusEdge.edgeFinset.card = 5 := by decide
    omega
  · have htop : k4MinusEdge ⊔ SimpleGraph.edge u v = completeGraph (Fin 4) := by
      ext a b; simp only [sup_adj, SimpleGraph.edge_adj, top_adj]
      refine ⟨fun h ↦ h.elim (·.1) (·.2), fun hab ↦ ?_⟩
      by_cases h : k4MinusEdge.Adj a b
      · exact Or.inl h
      · have huv' : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by_contra fun h' ↦ hnadj ⟨huv, h'⟩
        have hab' : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by_contra fun h' ↦ h ⟨hab, h'⟩
        refine Or.inr ⟨?_, hab⟩
        rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp
    rw [htop]

/-- Counterexample at `n = 4` to literal Theorem 2.1 Part 1: $K_4 - e$ is
$\mathcal{M}(K_4)$-saturated with `5` edges, so $\mathrm{sat}(4, \mathcal{M}(K_4)) \le 5 < 6$. -/
theorem counterexample_theorem_2_1_fin4 : minorSat 4 (completeGraph (Fin 4)) ≤ 5 := by
  have hle := minorSat_le_of_isMinorSaturated (Fintype.card_fin 4) k4MinusEdge_isMinorSaturated
  rw [ncard_edgeSet_eq_card_edgeFinset'] at hle
  have h5 : k4MinusEdge.edgeFinset.card = 5 := by decide
  omega

/-- Strict violation `2 * minorSat 4 K_4 < 3 * 4` of literal Theorem 2.1 Part 1 at `n = 4`. -/
theorem not_theorem_2_1_part1_fin4 : ¬ (3 * 4 ≤ 2 * minorSat 4 (completeGraph (Fin 4))) := by
  have := counterexample_theorem_2_1_fin4; omega

private def twoTreeFin5 : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i.val < 2 ∨ j.val < 2)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, Or.symm h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance : DecidableRel twoTreeFin5.Adj := fun _ _ ↦ by dsimp [twoTreeFin5]; infer_instance

private lemma twoTreeFin5_isMinorSaturated :
    IsMinorSaturated (completeGraph (Fin 4)) twoTreeFin5 := by
  refine isMinorSaturated_iff.mpr ⟨fun hmin ↦ ?_, fun u v huv hnadj ↦ ?_⟩
  · have hdeg4 : twoTreeFin5.degree 4 = 2 := by decide
    have hcl4 : ∀ ⦃x y : Fin 5⦄, twoTreeFin5.Adj 4 x → twoTreeFin5.Adj 4 y →
        x ≠ y → twoTreeFin5.Adj x y := fun _ _ hx _ hxy ↦
      ⟨hxy, Or.inl (hx.2.resolve_left (by decide))⟩
    have hmin_del := isMinor_induce_compl_of_simplicial (G := twoTreeFin5) (v := (4 : Fin 5))
      (fun w ↦ by have : (completeGraph (Fin 4)).degree w = 3 := by fin_cases w <;> decide
                  omega) hcl4 hmin
    have hle := hmin_del.ncard_edgeSet_le
    have h7 : twoTreeFin5.edgeSet.ncard = 7 := by rw [ncard_edgeSet_eq_card_edgeFinset']; decide
    have hdel := ncard_edgeSet_eq_induce_compl_add_degree twoTreeFin5 4
    have h6 : (completeGraph (Fin 4)).edgeSet.ncard = 6 := by
      rw [ncard_edgeSet_eq_card_edgeFinset']; decide
    omega
  · have hu2 : 2 ≤ u.val := by_contra fun h ↦ hnadj ⟨huv, Or.inl (by omega)⟩
    have hv2 : 2 ≤ v.val := by_contra fun h ↦ hnadj ⟨huv, Or.inr (by omega)⟩
    let f : Fin 4 → Fin 5 | 0 => 0 | 1 => 1 | 2 => u | 3 => v
    have hf : Function.Injective f := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [f] at h ⊢
      all_goals first | exact (huv h).elim | exact (huv h.symm).elim
                      | exact absurd (congrArg Fin.val h) (by omega)
    refine IsMinor.of_injective_of_adj hf fun a b hab ↦ ?_
    simp only [sup_adj, SimpleGraph.edge_adj]
    by_cases hlt : a.val < 2 ∨ b.val < 2
    · refine Or.inl ⟨hf.ne hab, ?_⟩
      rcases hlt with ha | hb
      · left; fin_cases a <;> simp_all [f]
      · right; fin_cases b <;> simp_all [f]
    · push Not at hlt
      have hne : a ≠ b := hab
      have h23 : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by fin_cases a <;> fin_cases b <;> simp_all
      exact Or.inr ⟨h23.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨by simp [f, h1], by simp [f, h2]⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by simp [f, h1], by simp [f, h2]⟩), hf.ne hab⟩

/-- Counterexample at `n = 5` to literal Theorem 2.1 Part 1: $K_2 + \overline{K_3}$ is
$\mathcal{M}(K_4)$-saturated with `7` edges, so $\mathrm{sat}(5, \mathcal{M}(K_4)) \le 7 < 15/2$. -/
theorem counterexample_theorem_2_1_fin5 : minorSat 5 (completeGraph (Fin 4)) ≤ 7 := by
  have hle := minorSat_le_of_isMinorSaturated (Fintype.card_fin 5) twoTreeFin5_isMinorSaturated
  rw [ncard_edgeSet_eq_card_edgeFinset'] at hle
  have h7 : twoTreeFin5.edgeFinset.card = 7 := by decide
  omega

/-- Strict violation `2 * minorSat 5 K_4 < 3 * 5` of literal Theorem 2.1 Part 1 at `n = 5`. -/
theorem not_theorem_2_1_part1_fin5 : ¬ (3 * 5 ≤ 2 * minorSat 5 (completeGraph (Fin 4))) := by
  have := counterexample_theorem_2_1_fin5; omega

/-! ### 5. Sharp Repairs of Theorem 2.1 Part 1 and Exact Theorem 2.1 Part 2 -/

private lemma ne_bot_and_four_le_card_of_three_le_degree [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hdeg : ∀ w : W, 3 ≤ H.degree w) :
    H ≠ ⊥ ∧ 4 ≤ Fintype.card W := by
  obtain ⟨w₀⟩ := ‹Nonempty W›; have h3 := hdeg w₀
  refine ⟨fun hbot ↦ ?_, by have := H.degree_lt_card_verts w₀; omega⟩
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree]; omega : 0 < (H.neighborFinset w₀).card)
  have hadj := (mem_neighborFinset H w₀ w₁).mp hw₁; rw [hbot] at hadj; exact hadj

private lemma induce_compl_transfer {n : ℕ} {H : SimpleGraph W}
    {G : SimpleGraph (Fin (n + 1))} [DecidableRel G.Adj] {v : Fin (n + 1)}
    (hsat : IsMinorSaturated H (G.induce ({v}ᶜ : Set (Fin (n + 1))))) :
    ∃ G' : SimpleGraph (Fin n),
      IsMinorSaturated H G' ∧ G.edgeSet.ncard = G'.edgeSet.ncard + G.degree v := by
  classical
  have hcard : Fintype.card ({v}ᶜ : Set (Fin (n + 1))) = n := by
    rw [Fintype.card_of_subtype (Finset.univ.erase v) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
  let e : ({v}ᶜ : Set (Fin (n + 1))) ≃ Fin n := (Fintype.equivFin _).trans (finCongr hcard)
  let G' : SimpleGraph (Fin n) := (G.induce ({v}ᶜ : Set (Fin (n + 1)))).map e.toEmbedding
  have hiso : G.induce ({v}ᶜ : Set (Fin (n + 1))) ≃g G' := SimpleGraph.Iso.map e _
  refine ⟨G', (isMinorSaturated_congr_right hiso).mp hsat, ?_⟩
  rw [ncard_edgeSet_eq_induce_compl_add_degree G v, iso_ncard_edgeSet_eq hiso]

private lemma sat_edge_induction {H : SimpleGraph W}
    {d k₀ : ℕ} (hk₀ : 1 ≤ k₀) {f : ℕ → ℕ} (hf_le : ∀ k, k₀ ≤ k → f k ≤ d * k)
    (hf_step : ∀ (k : ℕ), k₀ ≤ k → ∀ (G : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj],
      IsMinorSaturated H G → ∀ v, G.degree v < d →
      ∃ G' : SimpleGraph (Fin k), IsMinorSaturated H G' ∧
        f (k + 1) + 2 * G'.edgeSet.ncard ≤ f k + 2 * G.edgeSet.ncard)
    (hf₀ : ∀ G : SimpleGraph (Fin k₀), IsMinorSaturated H G → f k₀ ≤ 2 * G.edgeSet.ncard) :
    ∀ {k : ℕ}, k₀ ≤ k → ∀ G : SimpleGraph (Fin k), IsMinorSaturated H G →
      f k ≤ 2 * G.edgeSet.ncard := by
  classical
  intro k hk; induction k with
  | zero => omega
  | succ k ih =>
    intro G hsat
    by_cases hbase : k + 1 = k₀
    · subst hbase; exact hf₀ G hsat
    · by_cases hall : ∀ v : Fin (k + 1), d ≤ G.degree v
      · have hsum : d * (k + 1) ≤ 2 * G.edgeSet.ncard := by
          rw [ncard_edgeSet_eq_card_edgeFinset', ← SimpleGraph.sum_degrees_eq_twice_card_edges G]
          calc d * (k + 1) = ∑ _ : Fin (k + 1), d := by simp [mul_comm]
            _ ≤ ∑ v : Fin (k + 1), G.degree v := Finset.sum_le_sum fun v _ ↦ hall v
        exact (hf_le (k + 1) (by omega)).trans hsum
      · push Not at hall; obtain ⟨v, hvlt⟩ := hall
        obtain ⟨G', hsat', hstep⟩ := hf_step k (by omega) G hsat v hvlt
        have hih := ih (by omega) G' hsat'; omega

private lemma part1_step [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hdeg : ∀ w : W, 3 ≤ H.degree w) {f : ℕ → ℕ} {k : ℕ} (hk : 2 ≤ k)
    (hf : f (k + 1) ≤ f k + 4) {G : SimpleGraph (Fin (k + 1))} [DecidableRel G.Adj]
    (hsat : IsMinorSaturated H G) (v : Fin (k + 1)) (hvlt : G.degree v < 3) :
    ∃ G' : SimpleGraph (Fin k), IsMinorSaturated H G' ∧
      f (k + 1) + 2 * G'.edgeSet.ncard ≤ f k + 2 * G.edgeSet.ncard := by
  have hv2_ge := two_le_degree_of_isMinorSaturated hdeg hsat (by rw [Fintype.card_fin]; omega) v
  have hv2 : G.degree v = 2 := by omega
  obtain ⟨G', hsat', hedge⟩ := induce_compl_transfer
    (isMinorSaturated_induce_compl_of_degree_two hdeg hsat hv2)
  exact ⟨G', hsat', by omega⟩

private lemma ncard_top_of_card_lt [Fintype W] {H : SimpleGraph W} {k : ℕ}
    (hlt : k < Fintype.card W) {G : SimpleGraph (Fin k)} (hsat : IsMinorSaturated H G) :
    G.edgeSet.ncard = k.choose 2 := by
  classical
  rw [eq_top_of_isMinorSaturated_of_card_lt (by rw [Fintype.card_fin]; exact hlt) hsat,
    ncard_edgeSet_eq_card_edgeFinset', SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- Sharp repair of Theorem 2.1 Part 1 for all `n ≥ 4`: if `δ(H) ≥ 3` and `n ≥ 4`, then
`min (3 * n) (4 * n - 6) ≤ 2 * minorSat n H`. -/
theorem theorem_2_1_part1_sharp [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hdeg : ∀ w : W, 3 ≤ H.degree w) {n : ℕ} (hn : 4 ≤ n) :
    min (3 * n) (4 * n - 6) ≤ 2 * minorSat n H := by
  obtain ⟨hHne, hWcard⟩ := ne_bot_and_four_le_card_of_three_le_degree hdeg
  obtain ⟨G₀, hsat₀, hG₀⟩ := exists_isMinorSaturated_ncard_edgeSet_eq (n := n) hHne
  rw [← hG₀]
  exact sat_edge_induction (d := 3) (k₀ := 3) (f := fun k ↦ min (3 * k) (4 * k - 6)) (by omega)
    (fun _ _ ↦ min_le_left _ _)
    (fun k hk G _ hsat v hv ↦ part1_step hdeg (f := fun k ↦ min (3 * k) (4 * k - 6))
      (by omega) (by omega) hsat v hv)
    (fun G hsat ↦ by rw [ncard_top_of_card_lt (by omega) hsat]; decide) (by omega) G₀ hsat₀

/-- Theorem 2.1 Part 1 for `n ≥ 6`: if `δ(H) ≥ 3` and `n ≥ 6`, then
`3 * n ≤ 2 * minorSat n H`. -/
theorem theorem_2_1_part1_ge_six [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hdeg : ∀ w : W, 3 ≤ H.degree w) {n : ℕ} (hn : 6 ≤ n) : 3 * n ≤ 2 * minorSat n H := by
  have h := theorem_2_1_part1_sharp hdeg (show 4 ≤ n by omega)
  rwa [min_eq_left (show 3 * n ≤ 4 * n - 6 by omega)] at h

/-- Real-valued form of Theorem 2.1 Part 1 for `n ≥ 6`:
`(3 / 2 : ℝ) * n ≤ minorSat n H`. -/
theorem theorem_2_1_part1_ge_six_real [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hdeg : ∀ w : W, 3 ≤ H.degree w) {n : ℕ} (hn : 6 ≤ n) :
    (3 / 2 : ℝ) * (n : ℝ) ≤ (minorSat n H : ℝ) := by
  have h : (3 * n : ℝ) ≤ (2 * minorSat n H : ℝ) := by
    exact_mod_cast theorem_2_1_part1_ge_six hdeg hn
  linarith

/-- Theorem 2.1 Part 1 for all `n ≥ 4` when `|V(H)| ≥ 5`: if `δ(H) ≥ 3`, `5 ≤ |W|`, and `n ≥ 4`,
then `3 * n ≤ 2 * minorSat n H`. -/
theorem theorem_2_1_part1_card_ge_five [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : 5 ≤ Fintype.card W) (hdeg : ∀ w : W, 3 ≤ H.degree w) {n : ℕ} (hn : 4 ≤ n) :
    3 * n ≤ 2 * minorSat n H := by
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hHne, _⟩ := ne_bot_and_four_le_card_of_three_le_degree hdeg
  obtain ⟨G₀, hsat₀, hG₀⟩ := exists_isMinorSaturated_ncard_edgeSet_eq (n := n) hHne
  rw [← hG₀]
  exact sat_edge_induction (d := 3) (k₀ := 4) (f := fun k ↦ 3 * k) (by omega)
    (fun _ _ ↦ le_rfl)
    (fun k hk G _ hsat v hv ↦ part1_step hdeg (f := fun k ↦ 3 * k)
      (by omega) (by omega) hsat v hv)
    (fun G hsat ↦ by rw [ncard_top_of_card_lt (by omega) hsat]; decide) hn G₀ hsat₀

private lemma eight_le_card_of_cliqueFree_three_of_four_le_degree [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (htf : H.CliqueFree 3) (hdeg : ∀ w : W, 4 ≤ H.degree w) : 8 ≤ Fintype.card W := by
  classical
  obtain ⟨w₀⟩ := ‹Nonempty W›
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree]; have := hdeg w₀; omega : 0 < (H.neighborFinset w₀).card)
  have h01 : H.Adj w₀ w₁ := (mem_neighborFinset H w₀ w₁).mp hw₁
  have hdisj : Disjoint (H.neighborFinset w₀) (H.neighborFinset w₁) :=
    Finset.disjoint_left.mpr fun u hu0 hu1 ↦
      not_triangle_of_cliqueFree_three htf h01 ((mem_neighborFinset H w₀ u).mp hu0)
        ((mem_neighborFinset H w₁ u).mp hu1)
  have hcard : (H.neighborFinset w₀ ∪ H.neighborFinset w₁).card ≤ Fintype.card W := by
    rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree] at hcard
  have := hdeg w₀; have := hdeg w₁; omega

/-- **Theorem 2.1 Part 2**: if `H` is triangle-free with minimum degree at least `4`, then
$\mathrm{sat}(n, \mathcal{M}(H)) \ge 2n$ for all $n \ge 5$. -/
theorem theorem_2_1_part2 [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (htf : H.CliqueFree 3) (hdeg : ∀ w : W, 4 ≤ H.degree w) {n : ℕ} (hn : 5 ≤ n) :
    2 * n ≤ minorSat n H := by
  have hdeg3 : ∀ w : W, 3 ≤ H.degree w := fun w ↦ by have := hdeg w; omega
  obtain ⟨hHne, _⟩ := ne_bot_and_four_le_card_of_three_le_degree hdeg3
  have hW8 := eight_le_card_of_cliqueFree_three_of_four_le_degree htf hdeg
  obtain ⟨G₀, hsat₀, hG₀⟩ := exists_isMinorSaturated_ncard_edgeSet_eq (n := n) hHne
  have h4 : 4 * n ≤ 2 * G₀.edgeSet.ncard :=
    sat_edge_induction (d := 4) (k₀ := 5) (f := fun k ↦ 4 * k) (by omega) (fun _ _ ↦ le_rfl)
      (fun k hk G _ hsat v hvlt ↦ by
        have hv2_ge := two_le_degree_of_isMinorSaturated hdeg3 hsat
          (by rw [Fintype.card_fin]; omega) v
        have hsat_del : IsMinorSaturated H (G.induce ({v}ᶜ : Set _)) :=
          if hv2 : G.degree v = 2 then isMinorSaturated_induce_compl_of_degree_two hdeg3 hsat hv2
          else isMinorSaturated_induce_compl_of_degree_three htf hdeg hsat (by omega)
        obtain ⟨G', hsat', hedge⟩ := induce_compl_transfer hsat_del
        exact ⟨G', hsat', by omega⟩)
      (fun G hsat ↦ by rw [ncard_top_of_card_lt (by omega) hsat]; decide) hn G₀ hsat₀
  omega

end

end Papers.arxiv_2012_03155
