module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Bai, Peter Erdos, Charles Semple,
   Mike Steel, "Defining phylogenetic networks using ancestral profiles", arXiv:2012.00109,
   https://arxiv.org/abs/2012.00109. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00109.Defs

/-!
# Basic Network Invariants and Cherry Reduction Operations

This module establishes basic structural invariants of `PhylogeneticNetwork` (reachability from
the root, descendant leaves, parent/grandparent characterizations of cherries and reticulated
cherries) and defines the single-step cherry reduction operation (`reduceCherry`) together with
its cardinality, degree, and path-count preservation lemmas (`orchard2.tex`, Section 2).
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

public section

section BasicNetworkInvariants

variable {X : Type*} {V : Type*} [Fintype V]

private lemma not_reflTransGen_of_adj (N : PhylogeneticNetwork X V) {u v : V}
    (huv : N.digraph.Adj u v) : ¬ ReflTransGen N.digraph.Adj v u := by
  intro hvu
  exact N.acyclic.not_transGen_self u (TransGen.head' huv hvu)

/-- Every vertex of a phylogenetic network is reachable from the root. -/
theorem PhylogeneticNetwork.root_reflTransGen (N : PhylogeneticNetwork X V) (v : V) :
    ReflTransGen N.digraph.Adj N.root v := by
  classical
  have hlt : ∀ w : V, w ≠ N.root → ∃ u : V, N.digraph.Adj u w := fun w hw ↦ by
    have hin : 0 < N.digraph.inDegree w := by
      have h0 := mt (N.isRoot_iff_inDegree_eq_zero).mpr hw
      exact Nat.pos_of_ne_zero h0
    exact Digraph.inDegree_pos_iff.mp hin
  obtain ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  let idx : V → ℕ := fun x ↦ (e x).1
  have hrec : ∀ k : ℕ, ∀ w : V, idx w = k → ReflTransGen N.digraph.Adj N.root w := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hwk
      by_cases hw : w = N.root
      · subst hw; exact ReflTransGen.refl
      · obtain ⟨u, huw⟩ := hlt w hw
        have hlt_u : idx u < k := hwk ▸ he huw
        exact (ih (idx u) hlt_u u rfl).tail huw
  exact hrec (idx v) v rfl

/-- Every vertex `v` of a phylogenetic network can reach at least one leaf `x : X`. -/
theorem PhylogeneticNetwork.exists_leaf_reflTransGen (N : PhylogeneticNetwork X V) (v : V) :
    ∃ x : X, ReflTransGen N.digraph.Adj v (N.leaf x) := by
  classical
  obtain ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  let dist : V → ℕ := fun w ↦ Fintype.card V - (e w).1
  have hrec : ∀ k : ℕ, ∀ w : V, dist w = k →
      ∃ x : X, ReflTransGen N.digraph.Adj w (N.leaf x) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hwk
      by_cases hleaf : w ∈ Set.range N.leaf
      · rcases hleaf with ⟨x, rfl⟩
        exact ⟨x, ReflTransGen.refl⟩
      · have hpos : 0 < N.digraph.outDegree w := by
          by_cases hret : N.IsReticulation w
          · rw [((N.isReticulation_iff).mp hret).2]; decide
          · rw [N.outDegree_eq_two_of_nonLeaf_not_ret hleaf hret]; decide
        obtain ⟨u, hwu⟩ := Digraph.outDegree_pos_iff.mp hpos
        have he_lt : (e w).1 < (e u).1 := he hwu
        have hdist_lt : dist u < k := by
          have hbu : (e u).1 < Fintype.card V := (e u).2
          dsimp [dist] at hwk ⊢
          omega
        obtain ⟨x, hux⟩ := ih (dist u) hdist_lt u rfl
        exact ⟨x, ReflTransGen.head hwu hux⟩
  exact hrec (dist v) v rfl

/-- Every vertex of out-degree `2` is either `N.root` or a tree vertex. -/
theorem PhylogeneticNetwork.inDegree_le_one_of_outDegree_eq_two (N : PhylogeneticNetwork X V)
    {v : V} (hout : N.digraph.outDegree v = 2) : v = N.root ∨ N.IsTreeVertex v := by
  by_cases hr : v = N.root
  · exact Or.inl hr
  · have hnon : v ∉ Set.range N.leaf := by
      rintro ⟨x, rfl⟩
      have hl := N.leaf_outDegree x
      omega
    rcases N.internal_degree v hr hnon with ht | hret
    · exact Or.inr ((N.isTreeVertex_iff).mpr ht)
    · omega

/-- If `{a, b}` is a cherry, its common parent `p = leafParent a` is either `N.root` or a
tree vertex. -/
theorem PhylogeneticNetwork.IsCherry.parent_root_or_tree {N : PhylogeneticNetwork X V} {a b : X}
    (h : N.IsCherry a b) : N.leafParent a = N.root ∨ N.IsTreeVertex (N.leafParent a) := by
  rw [PhylogeneticNetwork.isCherry_iff] at h
  have h1 := N.leafParent_adj h.2.1 a
  have h2 := N.leafParent_adj h.2.1 b
  rw [← h.2.2] at h2
  have hne : N.leaf a ≠ N.leaf b := fun heq ↦ h.1 (N.leaf.injective heq)
  have hret : ¬ N.IsReticulation (N.leafParent a) := by
    intro hr
    have e1 := (N.adj_iff_eq_retChild hr).mp h1
    have e2 := (N.adj_iff_eq_retChild hr).mp h2
    exact hne (e1.trans e2.symm)
  have hnon := N.leafParent_notMem_range_leaf h.2.1 a
  have hout := N.outDegree_eq_two_of_nonLeaf_not_ret hnon hret
  exact N.inDegree_le_one_of_outDegree_eq_two hout

/-- If `{a, b}` is a cherry and `leafParent a ≠ N.root`, then `parent (leafParent a)` is an
in-neighbor of `leafParent a`. -/
theorem PhylogeneticNetwork.IsCherry.grandparent_adj {N : PhylogeneticNetwork X V} {a b : X}
    (h : N.IsCherry a b) (hne_root : N.leafParent a ≠ N.root) :
    N.digraph.Adj (N.parent (N.leafParent a)) (N.leafParent a) := by
  have ht : N.IsTreeVertex (N.leafParent a) :=
    (PhylogeneticNetwork.IsCherry.parent_root_or_tree h).resolve_left hne_root
  exact N.parent_adj ((N.isTreeVertex_iff).mp ht).1

/-- For a cherry `{a, b}` with `p = leafParent a`, the out-neighbors of `p` are
`{leaf a, leaf b}`. -/
theorem PhylogeneticNetwork.IsCherry.adj_parent_iff {N : PhylogeneticNetwork X V} {a b : X}
    (h : N.IsCherry a b) (w : V) :
    N.digraph.Adj (N.leafParent a) w ↔ w = N.leaf a ∨ w = N.leaf b := by
  rw [PhylogeneticNetwork.isCherry_iff] at h
  have h1 := N.leafParent_adj h.2.1 a
  have h2 := N.leafParent_adj h.2.1 b
  rw [← h.2.2] at h2
  have hne : N.leaf b ≠ N.leaf a := fun heq ↦ h.1 (N.leaf.injective heq).symm
  have hret : ¬ N.IsReticulation (N.leafParent a) := by
    intro hr
    exact hne (((N.adj_iff_eq_retChild hr).mp h2).trans ((N.adj_iff_eq_retChild hr).mp h1).symm)
  have hout := N.outDegree_eq_two_of_nonLeaf_not_ret
    (N.leafParent_notMem_range_leaf h.2.1 a) hret
  have hother : N.otherChild (N.leafParent a) (N.leaf a) = N.leaf b :=
    (N.eq_otherChild_of_adj_ne hout h1 h2 hne).symm
  refine ⟨fun hpw ↦ ?_, fun hor ↦ ?_⟩
  · by_cases hwa : w = N.leaf a
    · exact Or.inl hwa
    · exact Or.inr ((N.eq_otherChild_of_adj_ne hout h1 hpw hwa).trans hother)
  · rcases hor with rfl | rfl <;> assumption

/-- In a reticulated cherry `(a, b)`, `p_a = leafParent a` is a tree vertex (`p_a ≠ N.root`). -/
theorem PhylogeneticNetwork.IsReticulatedCherry.parent_a_isTreeVertex
    {N : PhylogeneticNetwork X V} {a b : X} (h : N.IsReticulatedCherry a b) :
    N.IsTreeVertex (N.leafParent a) := by
  have hret_a := h.parent_a_not_reticulation
  rw [PhylogeneticNetwork.isReticulatedCherry_iff] at h
  have hcard := h.2.1
  have ha_adj := N.leafParent_adj hcard a
  have hab_adj := h.2.2.2
  have hout_a := N.outDegree_eq_two_of_nonLeaf_not_ret
    (N.leafParent_notMem_range_leaf hcard a) hret_a
  rcases N.inDegree_le_one_of_outDegree_eq_two hout_a with hroot | htree
  · have hin_pb : 2 ≤ N.digraph.inDegree (N.leafParent b) := ((N.isReticulation_iff).mp h.2.2.1).1
    have hother_p : ∃ q : V, q ≠ N.leafParent a ∧ N.digraph.Adj q (N.leafParent b) := by
      classical
      rw [Digraph.inDegree_eq_card_filter] at hin_pb
      have hmem : N.leafParent a ∈
          Finset.univ.filter (fun q ↦ N.digraph.Adj q (N.leafParent b)) := by simpa using hab_adj
      have hpos : 0 < ((Finset.univ.filter (fun q ↦ N.digraph.Adj q (N.leafParent b))).erase
          (N.leafParent a)).card := by
        rw [Finset.card_erase_of_mem hmem]
        omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase, Finset.mem_filter] at hq
      exact ⟨q, hq.1, hq.2.2⟩
    rcases hother_p with ⟨q, hqa, hqpb⟩
    have hreach : ReflTransGen N.digraph.Adj N.root q := N.root_reflTransGen q
    rw [← hroot] at hreach
    rcases ReflTransGen.cases_head hreach with hsame | ⟨c, hpac, hcq⟩
    · exact absurd hsame.symm hqa
    · have hc_cases : c = N.leaf a ∨ c = N.leafParent b := by
        by_cases hca : c = N.leaf a
        · exact Or.inl hca
        · have hne_ba : N.leafParent b ≠ N.leaf a := fun heq ↦
            N.leafParent_notMem_range_leaf hcard b ⟨a, heq.symm⟩
          have hoc := N.eq_otherChild_of_adj_ne hout_a ha_adj hab_adj hne_ba
          have hwc := N.eq_otherChild_of_adj_ne hout_a ha_adj hpac hca
          exact Or.inr (hwc.trans hoc.symm)
      rcases hc_cases with rfl | rfl
      · have h0 := N.leaf_outDegree a
        rw [Digraph.outDegree_eq_zero_iff] at h0
        rcases ReflTransGen.cases_head hcq with heq | ⟨d, had, _⟩
        · rw [← heq] at hqpb
          exact absurd hqpb (h0 (N.leafParent b))
        · exact absurd had (h0 d)
      · exact False.elim (not_reflTransGen_of_adj N hqpb hcq)
  · exact htree

/-- In a reticulated cherry `(a, b)`, the out-neighbors of `p_a` are `{leaf a, p_b}`. -/
theorem PhylogeneticNetwork.IsReticulatedCherry.adj_parent_a_iff
    {N : PhylogeneticNetwork X V} {a b : X} (h : N.IsReticulatedCherry a b) (w : V) :
    N.digraph.Adj (N.leafParent a) w ↔ w = N.leaf a ∨ w = N.leafParent b := by
  have ht := h.parent_a_isTreeVertex
  rw [PhylogeneticNetwork.isReticulatedCherry_iff] at h
  have h1 := N.leafParent_adj h.2.1 a
  have h2 := h.2.2.2
  have hne : N.leafParent b ≠ N.leaf a := fun heq ↦
    N.leafParent_notMem_range_leaf h.2.1 b ⟨a, heq.symm⟩
  have hout := ((N.isTreeVertex_iff).mp ht).2
  have hother := (N.eq_otherChild_of_adj_ne hout h1 h2 hne).symm
  refine ⟨fun hpw ↦ ?_, fun hor ↦ ?_⟩
  · by_cases hwa : w = N.leaf a
    · exact Or.inl hwa
    · exact Or.inr ((N.eq_otherChild_of_adj_ne hout h1 hpw hwa).trans hother)
  · rcases hor with rfl | rfl <;> assumption

/-- In a reticulated cherry `(a, b)`, `g_a := parent p_a` is distinct from `p_b`. -/
theorem PhylogeneticNetwork.IsReticulatedCherry.grandparent_ne_parent_b
    {N : PhylogeneticNetwork X V} {a b : X} (h : N.IsReticulatedCherry a b) :
    N.parent (N.leafParent a) ≠ N.leafParent b := by
  have ht := h.parent_a_isTreeVertex
  have hga := N.parent_adj ((N.isTreeVertex_iff).mp ht).1
  rw [PhylogeneticNetwork.isReticulatedCherry_iff] at h
  exact fun heq ↦ N.acyclic.isOriented h.2.2.2 (heq ▸ hga)

end BasicNetworkInvariants

section DegreeSplicingHelpers

private lemma degree_of_spliced_in {V : Type*} [Fintype V] {P : V → Prop}
    [Fintype {v : V // P v}]
    {D : Digraph V} {D' : Digraph {v : V // P v}} (w : {v : V // P v})
    (e : {u : V // D.Adj u w.1} ≃ {u : {v : V // P v} // D'.Adj u w}) :
    D'.inDegree w = D.inDegree w.1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  have h1 : (Finset.univ.filter fun u : {v : V // P v} ↦ D'.Adj u w).card =
      Fintype.card {u : {v : V // P v} // D'.Adj u w} :=
    (Fintype.card_subtype _).symm
  have h2 : (Finset.univ.filter fun u : V ↦ D.Adj u w.1).card =
      Fintype.card {u : V // D.Adj u w.1} :=
    (Fintype.card_subtype _).symm
  rw [h1, h2, ← Fintype.card_congr e]

private lemma degree_of_spliced_out {V : Type*} [Fintype V] {P : V → Prop}
    [Fintype {v : V // P v}]
    {D : Digraph V} {D' : Digraph {v : V // P v}} (w : {v : V // P v})
    (e : {z : V // D.Adj w.1 z} ≃ {z : {v : V // P v} // D'.Adj w z}) :
    D'.outDegree w = D.outDegree w.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  have h1 : (Finset.univ.filter fun z : {v : V // P v} ↦ D'.Adj w z).card =
      Fintype.card {z : {v : V // P v} // D'.Adj w z} :=
    (Fintype.card_subtype _).symm
  have h2 : (Finset.univ.filter fun z : V ↦ D.Adj w.1 z).card =
      Fintype.card {z : V // D.Adj w.1 z} :=
    (Fintype.card_subtype _).symm
  rw [h1, h2, ← Fintype.card_congr e]

end DegreeSplicingHelpers

section ReduceCherry

variable {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V) {a b : X}

/-- Vertex subtype remaining after reducing leaf `b` in a cherry `{a, b}`:
removes `leaf b` and `leafParent b`. -/
abbrev ReduceCherryVerts (N : PhylogeneticNetwork X V) (b : X) : Type _ :=
  {v : V // v ≠ N.leaf b ∧ v ≠ N.leafParent b}

/-- Leaf subtype remaining after reducing leaf `b`. -/
abbrev EraseLeaf (X : Type*) (b : X) : Type _ := {x : X // x ≠ b}

private lemma reduceCherry_leaf_a_mem (hc : N.IsCherry a b) :
    N.leaf a ≠ N.leaf b ∧ N.leaf a ≠ N.leafParent b := by
  rw [PhylogeneticNetwork.isCherry_iff] at hc
  have h1 := N.leafParent_notMem_range_leaf hc.2.1 a
  refine ⟨fun h ↦ hc.1 (N.leaf.injective h), fun h ↦ ?_⟩
  exact h1 ⟨a, h.trans hc.2.2.symm⟩

private lemma reduceCherry_root_mem (hc : N.IsCherry a b) (hroot : N.leafParent a ≠ N.root) :
    N.root ≠ N.leaf b ∧ N.root ≠ N.leafParent b := by
  rw [PhylogeneticNetwork.isCherry_iff] at hc
  refine ⟨fun heq ↦ N.root_notMem_range_leaf_of_one_lt_card hc.2.1 ⟨b, heq.symm⟩, ?_⟩
  exact fun h ↦ hroot (hc.2.2.trans h.symm)

/-- Adjacency relation on `ReduceCherryVerts N b` after reducing `b` in cherry `{a, b}`. -/
def reduceCherryAdj (a : X) {b : X} (u v : ReduceCherryVerts N b) : Prop :=
  N.digraph.Adj u.1 v.1 ∨
    (N.leafParent a ≠ N.root ∧ u.1 = N.parent (N.leafParent a) ∧ v.1 = N.leaf a)

/-- Digraph obtained after reducing leaf `b` in cherry `{a, b}`. -/
def reduceCherryDigraph (a b : X) : Digraph (ReduceCherryVerts N b) where
  Adj := reduceCherryAdj N a

theorem reduceCherryDigraph_adj (a : X) {b : X} (u v : ReduceCherryVerts N b) :
    (reduceCherryDigraph N a b).Adj u v ↔
      N.digraph.Adj u.1 v.1 ∨
        (N.leafParent a ≠ N.root ∧ u.1 = N.parent (N.leafParent a) ∧ v.1 = N.leaf a) := .rfl

private lemma reduceCherry_acyclic (hc : N.IsCherry a b) :
    (reduceCherryDigraph N a b).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro u hcyc
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  have hstep : ∀ x y : ReduceCherryVerts N b,
      (reduceCherryDigraph N a b).Adj x y → TransGen N.digraph.Adj x.1 y.1 := by
    intro x y hxy
    rcases hxy with h_old | ⟨hne, hxu, hyu⟩
    · exact TransGen.single h_old
    · rw [hxu, hyu]
      exact TransGen.tail (TransGen.single (hc.grandparent_adj hne)) (N.leafParent_adj hc'.2.1 a)
  have htrans : ∀ {w : ReduceCherryVerts N b},
      TransGen (reduceCherryDigraph N a b).Adj u w → TransGen N.digraph.Adj u.1 w.1 := by
    intro w hw
    induction hw with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact TransGen.trans ih (hstep _ _ h)
  exact N.acyclic.not_transGen_self u.1 (htrans hcyc)

private lemma reduceCherry_card_one_of_parent_eq_root (hc : N.IsCherry a b)
    (hroot : N.leafParent a = N.root) :
    @Fintype.card (ReduceCherryVerts N b) (by classical exact inferInstance) = 1 := by
  classical
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨N.leaf a, reduceCherry_leaf_a_mem N hc⟩, fun v ↦ Subtype.ext ?_⟩
  by_contra hne_a
  have hreach := N.root_reflTransGen v.1
  rw [← hroot] at hreach
  rcases ReflTransGen.cases_head hreach with heq | ⟨c, hpc, hcv⟩
  · have : v.1 = N.leafParent b := heq.symm.trans hc'.2.2
    exact v.2.2 this
  · rcases (hc.adj_parent_iff c).mp hpc with rfl | rfl
    · have h0 := Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree a)
      rcases ReflTransGen.cases_head hcv with heq | ⟨d, had, _⟩
      · exact hne_a heq.symm
      · exact absurd had (h0 d)
    · have h0 := Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b)
      rcases ReflTransGen.cases_head hcv with heq | ⟨d, hbd, _⟩
      · exact v.2.1 heq.symm
      · exact absurd hbd (h0 d)

/-- The phylogenetic network obtained from `N` by reducing leaf `b` in cherry `{a, b}`
(`orchard2.tex`, Section 2). -/
noncomputable def reduceCherry (hc : N.IsCherry a b) :
    @PhylogeneticNetwork (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) := by
  classical
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  let _inst : Fintype (ReduceCherryVerts N b) := inferInstance
  let newRoot : ReduceCherryVerts N b :=
    if hroot : N.leafParent a = N.root then
      ⟨N.leaf a, reduceCherry_leaf_a_mem N hc⟩
    else
      ⟨N.root, reduceCherry_root_mem N hc hroot⟩
  let newLeaf : EraseLeaf X b ↪ ReduceCherryVerts N b :=
    ⟨fun x ↦ ⟨N.leaf x.1,
        fun heq ↦ x.2 (N.leaf.injective heq),
        fun heq ↦ N.leafParent_notMem_range_leaf hc'.2.1 b ⟨x.1, heq⟩⟩,
      fun x y hxy ↦ Subtype.ext (N.leaf.injective (congrArg Subtype.val hxy))⟩
  refine
    { digraph := reduceCherryDigraph N a b
      leaf := newLeaf
      root := newRoot
      nonempty_leaves := ⟨⟨a, hc'.1⟩⟩
      acyclic := reduceCherry_acyclic N hc
      root_inDegree := ?_
      root_outDegree := ?_
      leaf_inDegree := ?_
      leaf_outDegree := ?_
      internal_degree := ?_ }
  · -- root_inDegree
    rw [Digraph.inDegree_def, Set.ncard_eq_zero (s := _) (Set.toFinite _),
      Set.eq_empty_iff_forall_notMem]
    intro u hu
    change reduceCherryAdj N a u newRoot at hu
    dsimp only [newRoot] at hu
    split_ifs at hu with hroot
    · rcases hu with hu_old | ⟨hne, _⟩
      · have hpa := (N.adj_leaf_iff hc'.2.1).mp hu_old
        exact u.2.2 (hpa.trans hc'.2.2)
      · exact hne hroot
    · rcases hu with hu_old | ⟨_, _, heq_a⟩
      · have : 0 < N.digraph.inDegree N.root := Digraph.inDegree_pos_iff.mpr ⟨u.1, hu_old⟩
        have hr := N.root_inDegree
        omega
      · exact N.root_notMem_range_leaf_of_one_lt_card hc'.2.1 ⟨a, heq_a.symm⟩
  · -- root_outDegree
    by_cases hroot : N.leafParent a = N.root
    · have hroot_eq : newRoot = ⟨N.leaf a, reduceCherry_leaf_a_mem N hc⟩ := by
        dsimp only [newRoot]
        exact dite_eq_left_of_eq_true (eq_true hroot)
      refine Or.inl ⟨reduceCherry_card_one_of_parent_eq_root N hc hroot, ?_, ?_⟩
      · rw [hroot_eq, Digraph.outDegree_def, Set.ncard_eq_zero (s := _) (Set.toFinite _),
          Set.eq_empty_iff_forall_notMem]
        intro w hw
        change reduceCherryAdj N a ⟨N.leaf a, _⟩ w at hw
        rcases hw with hw_old | ⟨hne, _⟩
        · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree a) w.1 hw_old
        · exact hne hroot
      · refine ⟨⟨a, hc'.1⟩, ?_⟩
        rw [hroot_eq]
        rfl
    · have hroot_eq : newRoot = ⟨N.root, reduceCherry_root_mem N hc hroot⟩ := by
        apply Subtype.ext
        dsimp only [newRoot]
        split_ifs
        rfl
      rw [hroot_eq]
      refine Or.inr ⟨?_, ?_⟩
      · have hout_root : N.digraph.outDegree N.root = 2 := by
          rcases N.root_outDegree with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact absurd h1 (Nat.ne_of_gt hc'.2.1)
          · exact h2
        rw [← hout_root]
        refine degree_of_spliced_out (D := N.digraph) (D' := reduceCherryDigraph N a b)
          ⟨N.root, reduceCherry_root_mem N hc hroot⟩ ?_
        have ht := (hc.parent_root_or_tree).resolve_left hroot
        have hg_adj : N.digraph.Adj (N.parent (N.leafParent a)) (N.leafParent a) :=
          N.parent_adj ((N.isTreeVertex_iff).mp ht).1
        have hg_adj_b : N.digraph.Adj (N.parent (N.leafParent a)) (N.leafParent b) := by
          rw [← hc'.2.2]; exact hg_adj
        have hgp_of_eq : N.root = N.parent (N.leafParent a) →
            N.digraph.Adj N.root (N.leafParent b) := fun h ↦ by
          rw [h]; exact hg_adj_b
        let toFunOut : {z : V // N.digraph.Adj N.root z} →
            {z : ReduceCherryVerts N b // (reduceCherryDigraph N a b).Adj
              ⟨N.root, reduceCherry_root_mem N hc hroot⟩ z} :=
          fun ⟨c, hrc⟩ ↦
            if hcp : c = N.leafParent b then
              ⟨⟨N.leaf a, reduceCherry_leaf_a_mem N hc⟩,
                Or.inr ⟨hroot, N.eq_parent_of_adj ((N.isTreeVertex_iff).mp ht).1
                  (by rw [hc'.2.2]; exact hcp ▸ hrc), rfl⟩⟩
            else
              ⟨⟨c, fun hcb ↦ by
                  have hpb := (N.adj_leaf_iff hc'.2.1).mp (hcb ▸ hrc)
                  exact hroot (hc'.2.2.trans hpb.symm),
                hcp⟩, Or.inl hrc⟩
        let invFunOut : {z : ReduceCherryVerts N b // (reduceCherryDigraph N a b).Adj
              ⟨N.root, reduceCherry_root_mem N hc hroot⟩ z} →
            {z : V // N.digraph.Adj N.root z} :=
          fun ⟨w, hrw⟩ ↦
            if hwa : w.1 = N.leaf a then
              if hgp : N.root = N.parent (N.leafParent a) then
                ⟨N.leafParent b, hgp_of_eq hgp⟩
              else
                ⟨N.leaf a, by
                  rcases hrw with h_old | ⟨_, hgp', _⟩
                  · change N.digraph.Adj N.root w.1 at h_old
                    rw [hwa] at h_old
                    exact h_old
                  · exact absurd hgp' hgp⟩
            else
              ⟨w.1, by
                rcases hrw with h_old | ⟨_, _, ha'⟩
                · exact h_old
                · exact absurd ha' hwa⟩
        refine
          { toFun := toFunOut
            invFun := invFunOut
            left_inv := fun ⟨c, hrc⟩ ↦ Subtype.ext (by
              dsimp only [toFunOut, invFunOut]
              by_cases hcp : c = N.leafParent b
              · rw [dite_eq_left_of_eq_true (eq_true hcp)]
                have hgp : N.root = N.parent (N.leafParent a) :=
                  N.eq_parent_of_adj ((N.isTreeVertex_iff).mp ht).1
                    (by rw [hc'.2.2]; exact hcp ▸ hrc)
                simp [hgp, hcp]
              · have hca : c ≠ N.leaf a := fun hca ↦ by
                  have hpa : N.root = N.leafParent a := (N.adj_leaf_iff hc'.2.1).mp (hca ▸ hrc)
                  exact hroot hpa.symm
                simp [hcp, hca])
            right_inv := fun ⟨w, hrw⟩ ↦ Subtype.ext (Subtype.ext (by
              dsimp only [toFunOut, invFunOut]
              by_cases hwa : w.1 = N.leaf a
              · by_cases hgp : N.root = N.parent (N.leafParent a)
                · simp [hwa, hgp]
                · have hne_p : N.leaf a ≠ N.leafParent b := (reduceCherry_leaf_a_mem N hc).2
                  simp [hwa, hgp, hne_p]
              · simp [hwa, w.2.2])) }
      · rintro ⟨x, hx⟩
        exact N.root_notMem_range_leaf_of_one_lt_card hc'.2.1 ⟨x.1, congrArg Subtype.val hx⟩
  · -- leaf_inDegree
    intro x
    split_ifs with hcard
    · rw [Digraph.inDegree_def, Set.ncard_eq_zero (s := _) (Set.toFinite _),
        Set.eq_empty_iff_forall_notMem]
      intro u hu
      have h1 : Fintype.card (ReduceCherryVerts N b) ≤ 1 := by omega
      have : Subsingleton (ReduceCherryVerts N b) := Fintype.card_le_one_iff_subsingleton.mp h1
      have heq : u = newLeaf x := Subsingleton.elim _ _
      rw [heq] at hu
      exact (reduceCherry_acyclic N hc).isLoopless.not_adj_self _ hu
    · have hin1 := N.leafParent_inDegree_eq_one hc'.2.1 x.1
      have hspliced : (reduceCherryDigraph N a b).inDegree (newLeaf x) =
          N.digraph.inDegree (newLeaf x).1 := by
        refine degree_of_spliced_in (D := N.digraph)
          (D' := reduceCherryDigraph N a b) (newLeaf x) ?_
        by_cases hxa : x.1 = a
        · have hne_root : N.leafParent a ≠ N.root := fun hr ↦
            hcard (reduceCherry_card_one_of_parent_eq_root N hc hr)
          have ht := (hc.parent_root_or_tree).resolve_left hne_root
          have hg_adj := N.parent_adj ((N.isTreeVertex_iff).mp ht).1
          have hg_mem : N.parent (N.leafParent a) ≠ N.leaf b ∧
              N.parent (N.leafParent a) ≠ N.leafParent b := by
            refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
            · have h0 := Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b)
              exact h0 _ (heq ▸ hg_adj)
            · have heqa : N.parent (N.leafParent a) = N.leafParent a := heq.trans hc'.2.2.symm
              exact N.acyclic.isLoopless.not_adj_self _ (heqa ▸ hg_adj)
          refine
            { toFun := fun _ ↦
                ⟨⟨N.parent (N.leafParent a), hg_mem⟩,
                  Or.inr ⟨hne_root, rfl, congrArg N.leaf hxa⟩⟩
              invFun := fun _ ↦
                ⟨N.leafParent a, by
                  have : (newLeaf x).1 = N.leaf a := congrArg N.leaf hxa
                  rw [this]
                  exact N.leafParent_adj hc'.2.1 a⟩
              left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (by
                dsimp only
                have hup : u = N.leafParent x.1 := (N.adj_leaf_iff hc'.2.1).mp hu
                exact (hup.trans (congrArg N.leafParent hxa)).symm)
              right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (Subtype.ext (by
                rcases hu with hu_old | ⟨_, hgp, _⟩
                · have hpa := (N.adj_leaf_iff hc'.2.1).mp hu_old
                  have hup : u.1 = N.leafParent b := by rw [hpa, hxa, hc'.2.2]
                  exact absurd hup u.2.2
                · exact hgp.symm)) }
        · refine
            { toFun := fun ⟨u, hu⟩ ↦
                ⟨⟨u, fun heqb ↦ by
                    have h0 := Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b)
                    exact h0 (N.leaf x.1) (heqb ▸ hu),
                  fun heqp ↦ by
                    have hpu := (N.adj_leaf_iff hc'.2.1).mp hu
                    have hp_eq : u = N.leafParent a := heqp.trans hc'.2.2.symm
                    have hadj : N.digraph.Adj (N.leafParent a) (N.leaf x.1) := hp_eq ▸ hu
                    rcases (hc.adj_parent_iff (N.leaf x.1)).mp hadj with ha | hb
                    · exact hxa (N.leaf.injective ha)
                    · exact x.2 (N.leaf.injective hb)⟩, Or.inl hu⟩
              invFun := fun ⟨u, hu⟩ ↦
                ⟨u.1, by
                  rcases hu with h_old | ⟨_, _, ha'⟩
                  · exact h_old
                  · exact absurd (N.leaf.injective ha') hxa⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
      exact hspliced.trans hin1
  · -- leaf_outDegree
    intro x
    rw [Digraph.outDegree_def, Set.ncard_eq_zero (s := _) (Set.toFinite _),
      Set.eq_empty_iff_forall_notMem]
    intro w hw
    change reduceCherryAdj N a (newLeaf x) w at hw
    rcases hw with hw_old | ⟨hne_root, hgp, _⟩
    · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree x.1) w.1 hw_old
    · have h0 := Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree x.1)
      have hgp_adj : N.digraph.Adj (N.leaf x.1) (N.leafParent a) := by
        change N.leaf x.1 = N.parent (N.leafParent a) at hgp
        rw [hgp]
        exact hc.grandparent_adj hne_root
      exact h0 (N.leafParent a) hgp_adj
  · -- internal_degree
    intro v hv_root hv_leaf
    have hne_pa_root_of_eq : v.1 = N.root → N.leafParent a ≠ N.root := by
      intro hr hpa
      have : v.1 = N.leafParent b := hr.trans (hpa.symm.trans hc'.2.2)
      exact v.2.2 this
    have hv_ne_rootN : v.1 ≠ N.root := by
      intro hr
      have hpa_nr := hne_pa_root_of_eq hr
      apply hv_root
      apply Subtype.ext
      have hroot_eq : newRoot = ⟨N.root, reduceCherry_root_mem N hc hpa_nr⟩ := by
        apply Subtype.ext
        dsimp only [newRoot]
        split_ifs with h
        · exact absurd h hpa_nr
        · rfl
      rw [hroot_eq]
      exact hr
    have hv_nonleafN : v.1 ∉ Set.range N.leaf := by
      rintro ⟨y, hy⟩
      by_cases hyb : y = b
      · exact v.2.1 (by rw [← hy, hyb])
      · exact hv_leaf ⟨⟨y, hyb⟩, Subtype.ext hy⟩
    have hin_eq : (reduceCherryDigraph N a b).inDegree v = N.digraph.inDegree v.1 := by
      refine degree_of_spliced_in (D := N.digraph) (D' := reduceCherryDigraph N a b) v ?_
      refine
        { toFun := fun ⟨u, huv⟩ ↦
            ⟨⟨u, fun heqb ↦ Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) v.1 (heqb ▸ huv),
              fun heqp ↦ by
                have hp_eq : u = N.leafParent a := heqp.trans hc'.2.2.symm
                have hadj : N.digraph.Adj (N.leafParent a) v.1 := hp_eq ▸ huv
                rcases (hc.adj_parent_iff v.1).mp hadj with ha | hb
                · exact hv_nonleafN ⟨a, ha.symm⟩
                · exact v.2.1 hb⟩, Or.inl huv⟩
          invFun := fun ⟨u, huv⟩ ↦
            ⟨u.1, by
              rcases huv with h_old | ⟨_, _, ha'⟩
              · exact h_old
              · exact absurd ⟨a, ha'.symm⟩ hv_nonleafN⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hout_eq : (reduceCherryDigraph N a b).outDegree v = N.digraph.outDegree v.1 := by
      refine degree_of_spliced_out (D := N.digraph) (D' := reduceCherryDigraph N a b) v ?_
      by_cases hpa_nr : N.leafParent a = N.root
      · refine
          { toFun := fun ⟨w, hvw⟩ ↦
              ⟨⟨w, fun hwb ↦ by
                  have hpa : v.1 = N.leafParent b := (N.adj_leaf_iff hc'.2.1).mp (hwb ▸ hvw)
                  exact v.2.2 hpa,
                fun hwp ↦ by
                  have hwr : w = N.root := hwp.trans (hc'.2.2.symm.trans hpa_nr)
                  have hpos : 0 < N.digraph.inDegree N.root :=
                    Digraph.inDegree_pos_iff.mpr ⟨v.1, hwr ▸ hvw⟩
                  have hr := N.root_inDegree
                  omega⟩, Or.inl hvw⟩
            invFun := fun ⟨w, hvw⟩ ↦
              ⟨w.1, by
                rcases hvw with h_old | ⟨hne, _⟩
                · exact h_old
                · exact absurd hpa_nr hne⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      · have ht := (hc.parent_root_or_tree).resolve_left hpa_nr
        have hg_adj := N.parent_adj ((N.isTreeVertex_iff).mp ht).1
        have hg_adj_b : N.digraph.Adj (N.parent (N.leafParent a)) (N.leafParent b) := by
          rw [← hc'.2.2]; exact hg_adj
        have hvg_of_eq : v.1 = N.parent (N.leafParent a) →
            N.digraph.Adj v.1 (N.leafParent b) := fun h ↦ by
          rw [h]; exact hg_adj_b
        let toFunV : {z : V // N.digraph.Adj v.1 z} →
            {z : ReduceCherryVerts N b // (reduceCherryDigraph N a b).Adj v z} :=
          fun ⟨w, hvw⟩ ↦
            if hwp : w = N.leafParent b then
              ⟨⟨N.leaf a, reduceCherry_leaf_a_mem N hc⟩, Or.inr ⟨hpa_nr,
                N.eq_parent_of_adj ((N.isTreeVertex_iff).mp ht).1
                  ((hwp.trans hc'.2.2.symm) ▸ hvw), rfl⟩⟩
            else
              ⟨⟨w, fun hwb ↦ by
                  have hpa : v.1 = N.leafParent b := (N.adj_leaf_iff hc'.2.1).mp (hwb ▸ hvw)
                  exact v.2.2 hpa,
                hwp⟩, Or.inl hvw⟩
        let invFunV : {z : ReduceCherryVerts N b // (reduceCherryDigraph N a b).Adj v z} →
            {z : V // N.digraph.Adj v.1 z} :=
          fun ⟨w, hvw⟩ ↦
            if hwa : w.1 = N.leaf a then
              if hvg : v.1 = N.parent (N.leafParent a) then
                ⟨N.leafParent b, hvg_of_eq hvg⟩
              else
                ⟨N.leaf a, by
                  rcases hvw with h_old | ⟨_, hgp', _⟩
                  · exact hwa ▸ h_old
                  · exact absurd hgp' hvg⟩
            else
              ⟨w.1, by
                rcases hvw with h_old | ⟨_, _, ha'⟩
                · exact h_old
                · exact absurd ha' hwa⟩
        refine
          { toFun := toFunV
            invFun := invFunV
            left_inv := fun ⟨w, hvw⟩ ↦ Subtype.ext (by
              dsimp only [toFunV, invFunV]
              by_cases hwp : w = N.leafParent b
              · rw [dite_eq_left_of_eq_true (eq_true hwp)]
                have hvg : v.1 = N.parent (N.leafParent a) :=
                  N.eq_parent_of_adj ((N.isTreeVertex_iff).mp ht).1
                    ((hwp.trans hc'.2.2.symm) ▸ hvw)
                simp [hvg, hwp]
              · have hwa : w ≠ N.leaf a := fun hwa ↦ by
                  have hpa : v.1 = N.leafParent a := (N.adj_leaf_iff hc'.2.1).mp (hwa ▸ hvw)
                  exact v.2.2 (hpa.trans hc'.2.2)
                simp [hwp, hwa])
            right_inv := fun ⟨w, hvw⟩ ↦ Subtype.ext (Subtype.ext (by
              dsimp only [toFunV, invFunV]
              by_cases hwa : w.1 = N.leaf a
              · by_cases hvg : v.1 = N.parent (N.leafParent a)
                · simp [hwa, hvg]
                · have hne_p : N.leaf a ≠ N.leafParent b := (reduceCherry_leaf_a_mem N hc).2
                  simp [hwa, hvg, hne_p]
              · simp [hwa, w.2.2])) }
    rw [hin_eq, hout_eq]
    exact N.internal_degree v.1 hv_ne_rootN hv_nonleafN

@[simp] theorem reduceCherry_leaf_val (hc : N.IsCherry a b) (x : EraseLeaf X b) :
    let _inst : Fintype (ReduceCherryVerts N b) := by classical exact inferInstance
    ((reduceCherry N hc).leaf x).1 = N.leaf x.1 := by
  dsimp only [reduceCherry]
  rfl

theorem reduceCherry_root_val_of_eq (hc : N.IsCherry a b) (h : N.leafParent a = N.root) :
    let _inst : Fintype (ReduceCherryVerts N b) := by classical exact inferInstance
    (reduceCherry N hc).root.1 = N.leaf a := by
  classical
  dsimp only [reduceCherry]
  simp only [h, ↓reduceDIte]

theorem reduceCherry_root_val_of_ne (hc : N.IsCherry a b) (h : N.leafParent a ≠ N.root) :
    let _inst : Fintype (ReduceCherryVerts N b) := by classical exact inferInstance
    (reduceCherry N hc).root.1 = N.root := by
  classical
  dsimp only [reduceCherry]
  simp only [h, ↓reduceDIte]

theorem reduceCherry_card_lt {b : X} :
    @Fintype.card (ReduceCherryVerts N b) (by classical exact inferInstance) <
      Fintype.card V := by
  classical
  have hmem : N.leaf b ∉ Set.range (Subtype.val : ReduceCherryVerts N b → V) := by
    rintro ⟨v, hv⟩
    exact v.2.1 hv
  exact @Fintype.card_lt_of_injective_of_notMem (ReduceCherryVerts N b) V
    (Subtype.fintype _) _ Subtype.val Subtype.val_injective (N.leaf b) hmem

theorem reduceCherry_card_add_two (hc : N.IsCherry a b) :
    @Fintype.card (ReduceCherryVerts N b) (by classical exact inferInstance) + 2 =
      Fintype.card V := by
  classical
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  have hne : N.leaf b ≠ N.leafParent b := fun h ↦
    N.leafParent_notMem_range_leaf hc'.2.1 b ⟨b, h⟩
  have h1 := Fintype.card_subtype_compl (fun v : V ↦ v ∈ ({N.leaf b, N.leafParent b} : Finset V))
  have hle : Fintype.card {v : V // v ∈ ({N.leaf b, N.leafParent b} : Finset V)} ≤
      Fintype.card V :=
    Fintype.card_subtype_le _
  have hiff : ∀ v : V, v ∉ ({N.leaf b, N.leafParent b} : Finset V) ↔
      v ≠ N.leaf b ∧ v ≠ N.leafParent b := by
    intro v
    simp [Finset.mem_insert, Finset.mem_singleton, not_or]
  have hcard_eq : Fintype.card {v : V // v ∉ ({N.leaf b, N.leafParent b} : Finset V)} =
      @Fintype.card (ReduceCherryVerts N b) (Subtype.fintype _) :=
    Fintype.card_congr (Equiv.subtypeEquivRight hiff)
  have hpair : Fintype.card {v : V // v ∈ ({N.leaf b, N.leafParent b} : Finset V)} = 2 := by
    rw [Fintype.card_coe]
    exact Finset.card_pair hne
  have hsub : @Fintype.card (ReduceCherryVerts N b) (by classical exact inferInstance) =
      @Fintype.card (ReduceCherryVerts N b) (Subtype.fintype _) := by
    convert rfl
  omega

theorem reduceCherry_inDegree_eq_of_notMem_range_leaf (hc : N.IsCherry a b)
    (v : ReduceCherryVerts N b) (hv : v.1 ∉ Set.range N.leaf) :
    let _inst : Fintype (ReduceCherryVerts N b) := by classical exact inferInstance
    (reduceCherry N hc).digraph.inDegree v = N.digraph.inDegree v.1 := by
  classical
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  change (reduceCherryDigraph N a b).inDegree v = N.digraph.inDegree v.1
  refine degree_of_spliced_in (D := N.digraph) (D' := reduceCherryDigraph N a b) v ?_
  refine
    { toFun := fun ⟨u, huv⟩ ↦
        ⟨⟨u, fun heqb ↦ Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) v.1 (heqb ▸ huv),
          fun heqp ↦ by
            have hp_eq : u = N.leafParent a := heqp.trans hc'.2.2.symm
            have hadj : N.digraph.Adj (N.leafParent a) v.1 := hp_eq ▸ huv
            rcases (hc.adj_parent_iff v.1).mp hadj with ha | hb
            · exact hv ⟨a, ha.symm⟩
            · exact v.2.1 hb⟩, Or.inl huv⟩
      invFun := fun ⟨u, huv⟩ ↦
        ⟨u.1, by
          rcases huv with h_old | ⟨_, _, ha'⟩
          · exact h_old
          · exact absurd ⟨a, ha'.symm⟩ hv⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem reduceCherry_outDegree_eq (hc : N.IsCherry a b) (v : ReduceCherryVerts N b) :
    let _inst : Fintype (ReduceCherryVerts N b) := by classical exact inferInstance
    (reduceCherry N hc).digraph.outDegree v = N.digraph.outDegree v.1 := by
  classical
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  change (reduceCherryDigraph N a b).outDegree v = N.digraph.outDegree v.1
  refine degree_of_spliced_out (D := N.digraph) (D' := reduceCherryDigraph N a b) v ?_
  by_cases hpa_nr : N.leafParent a = N.root
  · refine
      { toFun := fun ⟨w, hvw⟩ ↦
          ⟨⟨w, fun hwb ↦ by
              have hpa : v.1 = N.leafParent b := (N.adj_leaf_iff hc'.2.1).mp (hwb ▸ hvw)
              exact v.2.2 hpa,
            fun hwp ↦ by
              have hwr : w = N.root := hwp.trans (hc'.2.2.symm.trans hpa_nr)
              have hpos : 0 < N.digraph.inDegree N.root :=
                Digraph.inDegree_pos_iff.mpr ⟨v.1, hwr ▸ hvw⟩
              have hr := N.root_inDegree
              omega⟩, Or.inl hvw⟩
        invFun := fun ⟨w, hvw⟩ ↦
          ⟨w.1, by
            rcases hvw with h_old | ⟨hne, _⟩
            · exact h_old
            · exact absurd hpa_nr hne⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · have ht := (hc.parent_root_or_tree).resolve_left hpa_nr
    have hg_adj := N.parent_adj ((N.isTreeVertex_iff).mp ht).1
    have hg_adj_b : N.digraph.Adj (N.parent (N.leafParent a)) (N.leafParent b) := by
      rw [← hc'.2.2]; exact hg_adj
    have hvg_of_eq : v.1 = N.parent (N.leafParent a) →
        N.digraph.Adj v.1 (N.leafParent b) := fun h ↦ by
      rw [h]; exact hg_adj_b
    let toFunV : {z : V // N.digraph.Adj v.1 z} →
        {z : ReduceCherryVerts N b // (reduceCherryDigraph N a b).Adj v z} :=
      fun ⟨w, hvw⟩ ↦
        if hwp : w = N.leafParent b then
          ⟨⟨N.leaf a, reduceCherry_leaf_a_mem N hc⟩, Or.inr ⟨hpa_nr,
            N.eq_parent_of_adj ((N.isTreeVertex_iff).mp ht).1
              ((hwp.trans hc'.2.2.symm) ▸ hvw), rfl⟩⟩
        else
          ⟨⟨w, fun hwb ↦ by
              have hpa : v.1 = N.leafParent b := (N.adj_leaf_iff hc'.2.1).mp (hwb ▸ hvw)
              exact v.2.2 hpa,
            hwp⟩, Or.inl hvw⟩
    let invFunV : {z : ReduceCherryVerts N b // (reduceCherryDigraph N a b).Adj v z} →
        {z : V // N.digraph.Adj v.1 z} :=
      fun ⟨w, hvw⟩ ↦
        if hwa : w.1 = N.leaf a then
          if hvg : v.1 = N.parent (N.leafParent a) then
            ⟨N.leafParent b, hvg_of_eq hvg⟩
          else
            ⟨N.leaf a, by
              rcases hvw with h_old | ⟨_, hgp', _⟩
              · exact hwa ▸ h_old
              · exact absurd hgp' hvg⟩
        else
          ⟨w.1, by
            rcases hvw with h_old | ⟨_, _, ha'⟩
            · exact h_old
            · exact absurd ha' hwa⟩
    refine
      { toFun := toFunV
        invFun := invFunV
        left_inv := fun ⟨w, hvw⟩ ↦ Subtype.ext (by
          dsimp only [toFunV, invFunV]
          by_cases hwp : w = N.leafParent b
          · rw [dite_eq_left_of_eq_true (eq_true hwp)]
            have hvg : v.1 = N.parent (N.leafParent a) :=
              N.eq_parent_of_adj ((N.isTreeVertex_iff).mp ht).1
                ((hwp.trans hc'.2.2.symm) ▸ hvw)
            simp [hvg, hwp]
          · have hwa : w ≠ N.leaf a := fun hwa ↦ by
              have hpa : v.1 = N.leafParent a := (N.adj_leaf_iff hc'.2.1).mp (hwa ▸ hvw)
              exact v.2.2 (hpa.trans hc'.2.2)
            simp [hwp, hwa])
        right_inv := fun ⟨w, hvw⟩ ↦ Subtype.ext (Subtype.ext (by
          dsimp only [toFunV, invFunV]
          by_cases hwa : w.1 = N.leaf a
          · by_cases hvg : v.1 = N.parent (N.leafParent a)
            · simp [hwa, hvg]
            · have hne_p : N.leaf a ≠ N.leafParent b := (reduceCherry_leaf_a_mem N hc).2
              simp [hwa, hvg, hne_p]
          · simp [hwa, w.2.2])) }

theorem reduceCherry_pathCount_eq (hc : N.IsCherry a b)
    (v : ReduceCherryVerts N b) (x : EraseLeaf X b) :
    let _inst : Fintype (ReduceCherryVerts N b) := by classical exact inferInstance
    pathCount (reduceCherry N hc).acyclic v ((reduceCherry N hc).leaf x) =
      pathCount N.acyclic v.1 (N.leaf x.1) := by
  classical
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  obtain ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  let dist : V → ℕ := fun w ↦ Fintype.card V - (e w).1
  have hrec : ∀ k : ℕ, ∀ w : ReduceCherryVerts N b, dist w.1 = k →
      pathCount (reduceCherry N hc).acyclic w ((reduceCherry N hc).leaf x) =
        pathCount N.acyclic w.1 (N.leaf x.1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hwk
      by_cases hw_leaf : w.1 ∈ Set.range N.leaf
      · rcases hw_leaf with ⟨y, hy⟩
        by_cases hyx : y = x.1
        · have hw_eq : w = (reduceCherry N hc).leaf x :=
            Subtype.ext (by rw [← hy, hyx]; exact (reduceCherry_leaf_val N hc x).symm)
          rw [hw_eq, pathCount_self, reduceCherry_leaf_val, pathCount_self]
        · have hnot1 : ¬ ReflTransGen (reduceCherry N hc).digraph.Adj w
              ((reduceCherry N hc).leaf x) := by
            intro hr
            rcases ReflTransGen.cases_head hr with heq | ⟨c, hwc, _⟩
            · have hval : N.leaf y = N.leaf x.1 :=
                hy.trans ((congrArg Subtype.val heq).trans (reduceCherry_leaf_val N hc x))
              exact hyx (N.leaf.injective hval)
            · have hy_ne : y ≠ b := fun h ↦ w.2.1 (hy.symm.trans (congrArg N.leaf h))
              have hw_l : w = (reduceCherry N hc).leaf ⟨y, hy_ne⟩ :=
                Subtype.ext (hy.symm.trans (reduceCherry_leaf_val N hc ⟨y, hy_ne⟩).symm)
              have hw0 : (reduceCherry N hc).digraph.outDegree w = 0 := by
                rw [hw_l]
                exact (reduceCherry N hc).leaf_outDegree ⟨y, hy_ne⟩
              exact Digraph.outDegree_eq_zero_iff.mp hw0 c hwc
          have hnot2 : ¬ ReflTransGen N.digraph.Adj w.1 (N.leaf x.1) := by
            intro hr
            rcases ReflTransGen.cases_head hr with heq | ⟨c, hwc, _⟩
            · exact hyx (N.leaf.injective (hy.trans heq))
            · have h0 := Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree y)
              exact h0 c (hy ▸ hwc)
          rw [pathCount_eq_zero_of_not_reflTransGen _ hnot1,
            pathCount_eq_zero_of_not_reflTransGen _ hnot2]
      · have hne_red : w ≠ (reduceCherry N hc).leaf x := by
          intro h
          have hval : N.leaf x.1 = w.1 :=
            (reduceCherry_leaf_val N hc x).symm.trans (congrArg Subtype.val h.symm)
          exact hw_leaf ⟨x.1, hval⟩
        have hne_orig : w.1 ≠ N.leaf x.1 := fun h ↦ hw_leaf ⟨x.1, h.symm⟩
        rw [pathCount_rec (reduceCherry N hc).acyclic hne_red, pathCount_rec N.acyclic hne_orig]
        by_cases hpa_nr : N.leafParent a = N.root
        · have heq_sum : (∑ c ∈ Finset.univ.filter (fun c ↦ (reduceCherry N hc).digraph.Adj w c),
                pathCount (reduceCherry N hc).acyclic c ((reduceCherry N hc).leaf x)) =
              ∑ c ∈ Finset.univ.filter (fun c ↦ N.digraph.Adj w.1 c),
                pathCount N.acyclic c (N.leaf x.1) := by
            have hbi : ∀ c : ReduceCherryVerts N b,
                (reduceCherry N hc).digraph.Adj w c ↔ N.digraph.Adj w.1 c.1 := by
              intro c
              change reduceCherryAdj N a w c ↔ N.digraph.Adj w.1 c.1
              dsimp only [reduceCherryAdj]
              simp only [ne_eq, hpa_nr, not_true_eq_false, false_and, or_false]
            have hinj : ∀ c ∈ Finset.univ.filter (fun c : ReduceCherryVerts N b ↦
                (reduceCherry N hc).digraph.Adj w c),
                c.1 ∈ Finset.univ.filter (fun u : V ↦ N.digraph.Adj w.1 u) := by
              intro c hc_mem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem ⊢
              exact (hbi c).mp hc_mem
            refine Finset.sum_nbij (fun c ↦ c.1) hinj
              (fun c₁ _ c₂ _ h ↦ Subtype.ext h) ?_ ?_
            · intro u hu
              rw [Finset.mem_coe, Finset.mem_filter] at hu
              have hu_adj : N.digraph.Adj w.1 u := hu.2
              have hu_b : u ≠ N.leaf b := fun h ↦ by
                have := (N.adj_leaf_iff hc'.2.1).mp (h ▸ hu_adj)
                exact w.2.2 this
              have hu_p : u ≠ N.leafParent b := fun h ↦ by
                have hrw : N.digraph.Adj w.1 N.root :=
                  (h.trans (hc'.2.2.symm.trans hpa_nr)) ▸ hu_adj
                have hpos : 0 < N.digraph.inDegree N.root := Digraph.inDegree_pos_iff.mpr ⟨w.1, hrw⟩
                have hr := N.root_inDegree
                omega
              refine ⟨⟨u, hu_b, hu_p⟩, ?_, rfl⟩
              rw [Finset.mem_coe, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, (hbi ⟨u, hu_b, hu_p⟩).mpr hu_adj⟩
            · intro c hc_mem
              rw [Finset.mem_filter] at hc_mem
              have hwc : N.digraph.Adj w.1 c.1 := (hbi c).mp hc_mem.2
              have hlt : dist c.1 < k := by
                have he_lt : (e w.1).1 < (e c.1).1 := he hwc
                have hb : (e c.1).1 < Fintype.card V := (e c.1).2
                dsimp only [dist] at hwk ⊢
                omega
              exact ih (dist c.1) hlt c rfl
          exact heq_sum
        · have ht := (hc.parent_root_or_tree).resolve_left hpa_nr
          have hg_adj := N.parent_adj ((N.isTreeVertex_iff).mp ht).1
          by_cases hwg : w.1 = N.parent (N.leafParent a)
          · have hgp_b : N.digraph.Adj w.1 (N.leafParent b) := by
              rw [hwg, ← hc'.2.2]; exact hg_adj
            have ha_mem : N.leaf a ≠ N.leaf b ∧ N.leaf a ≠ N.leafParent b :=
              reduceCherry_leaf_a_mem N hc
            have hbi : ∀ c : ReduceCherryVerts N b,
                (reduceCherry N hc).digraph.Adj w c ↔
                  (c.1 = N.leaf a ∧ N.digraph.Adj w.1 (N.leafParent b)) ∨
                    (c.1 ≠ N.leaf a ∧ N.digraph.Adj w.1 c.1) := by
              intro c
              change reduceCherryAdj N a w c ↔ _
              dsimp only [reduceCherryAdj]
              refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · rcases h with h_old | ⟨_, _, hca⟩
                · by_cases hca : c.1 = N.leaf a
                  · exfalso
                    have hpa : w.1 = N.leafParent a := (N.adj_leaf_iff hc'.2.1).mp (hca ▸ h_old)
                    have hloop : N.digraph.Adj (N.leafParent a) (N.leafParent a) := by
                      have hgp_a : N.digraph.Adj (N.parent (N.leafParent a)) (N.leafParent a) :=
                        hg_adj
                      rw [← hwg] at hgp_a
                      rw [hpa] at hgp_a
                      exact hgp_a
                    exact N.acyclic.isLoopless.not_adj_self _ hloop
                  · exact Or.inr ⟨hca, h_old⟩
                · exact Or.inl ⟨hca, hgp_b⟩
              · rcases h with ⟨hca, _⟩ | ⟨_, h_old⟩
                · exact Or.inr ⟨hpa_nr, hwg, hca⟩
                · exact Or.inl h_old
            have hf_map : ∀ c ∈ Finset.univ.filter (fun c : ReduceCherryVerts N b ↦
                (reduceCherry N hc).digraph.Adj w c),
                (if c.1 = N.leaf a then N.leafParent b else c.1) ∈
                  Finset.univ.filter (fun u : V ↦ N.digraph.Adj w.1 u) := by
              intro c hc_mem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem ⊢
              split_ifs with hca
              · exact hgp_b
              · rcases (hbi c).mp hc_mem with ⟨hca', _⟩ | ⟨_, h_old⟩
                · exact absurd hca' hca
                · exact h_old
            refine Finset.sum_nbij (fun c ↦ if c.1 = N.leaf a then N.leafParent b else c.1)
              hf_map ?_ ?_ ?_
            · intro c₁ hc₁ c₂ hc₂ heq
              dsimp only at heq
              rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
              by_cases h₁ : c₁.1 = N.leaf a <;> by_cases h₂ : c₂.1 = N.leaf a
              · exact Subtype.ext (h₁.trans h₂.symm)
              · simp only [h₁, h₂, ↓reduceIte] at heq
                exact absurd heq.symm c₂.2.2
              · simp only [h₁, h₂, ↓reduceIte] at heq
                exact absurd heq c₁.2.2
              · simp only [h₁, h₂, ↓reduceIte] at heq
                exact Subtype.ext heq
            · intro u hu
              rw [Finset.mem_coe, Finset.mem_filter] at hu
              have hu_adj : N.digraph.Adj w.1 u := hu.2
              by_cases hup : u = N.leafParent b
              · refine ⟨⟨N.leaf a, ha_mem⟩, ?_, ?_⟩
                · rw [Finset.mem_coe, Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, (hbi ⟨N.leaf a, ha_mem⟩).mpr (Or.inl ⟨rfl, hgp_b⟩)⟩
                · simp only [↓reduceIte, hup]
              · have hu_b : u ≠ N.leaf b := fun h ↦ by
                  have hpb := (N.adj_leaf_iff hc'.2.1).mp (h ▸ hu_adj)
                  exact w.2.2 hpb
                have hu_a : u ≠ N.leaf a := fun h ↦ by
                  have hpa := (N.adj_leaf_iff hc'.2.1).mp (h ▸ hu_adj)
                  have hloop : N.digraph.Adj (N.leafParent a) (N.leafParent a) := by
                    have hgp_a : N.digraph.Adj (N.parent (N.leafParent a)) (N.leafParent a) :=
                      hg_adj
                    rw [← hwg] at hgp_a
                    rw [hpa] at hgp_a
                    exact hgp_a
                  exact N.acyclic.isLoopless.not_adj_self _ hloop
                refine ⟨⟨u, hu_b, hup⟩, ?_, ?_⟩
                · rw [Finset.mem_coe, Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, (hbi ⟨u, hu_b, hup⟩).mpr (Or.inr ⟨hu_a, hu_adj⟩)⟩
                · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hu_a)
            · intro c hc_mem
              rw [Finset.mem_filter] at hc_mem
              split_ifs with hca
              · have hpc : pathCount (reduceCherry N hc).acyclic c ((reduceCherry N hc).leaf x) =
                    pathCount N.acyclic (N.leaf a) (N.leaf x.1) := by
                  have hce : c = ⟨N.leaf a, ha_mem⟩ := Subtype.ext hca
                  by_cases hxa : x.1 = a
                  · have hc_l : c = (reduceCherry N hc).leaf x :=
                      Subtype.ext (hca.trans
                        ((congrArg N.leaf hxa.symm).trans (reduceCherry_leaf_val N hc x).symm))
                    rw [hc_l, pathCount_self, hxa, pathCount_self]
                  · have hnot1 : ¬ ReflTransGen (reduceCherry N hc).digraph.Adj c
                        ((reduceCherry N hc).leaf x) := by
                      intro hr
                      rcases ReflTransGen.cases_head hr with heq | ⟨z, hcz, _⟩
                      · have hval : N.leaf a = N.leaf x.1 :=
                          hca.symm.trans ((congrArg Subtype.val heq).trans
                            (reduceCherry_leaf_val N hc x))
                        exact hxa (N.leaf.injective hval).symm
                      · have hc_l : c = (reduceCherry N hc).leaf ⟨a, hc'.1⟩ :=
                          Subtype.ext (hca.trans (reduceCherry_leaf_val N hc ⟨a, hc'.1⟩).symm)
                        have h0 := Digraph.outDegree_eq_zero_iff.mp
                          ((reduceCherry N hc).leaf_outDegree ⟨a, hc'.1⟩)
                        exact h0 z (hc_l ▸ hcz)
                    have hnot2 : ¬ ReflTransGen N.digraph.Adj (N.leaf a) (N.leaf x.1) := by
                      intro hr
                      rcases ReflTransGen.cases_head hr with heq | ⟨z, haz, _⟩
                      · exact hxa (N.leaf.injective heq).symm
                      · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree a) z haz
                    rw [pathCount_eq_zero_of_not_reflTransGen _ hnot1,
                      pathCount_eq_zero_of_not_reflTransGen _ hnot2]
                have hne_px : N.leafParent b ≠ N.leaf x.1 := fun h ↦
                  N.leafParent_notMem_range_leaf hc'.2.1 b ⟨x.1, h.symm⟩
                rw [hpc, pathCount_rec N.acyclic hne_px]
                have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent b) u) =
                    {N.leaf a, N.leaf b} := by
                  ext u
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_singleton]
                  rw [← hc'.2.2]
                  exact hc.adj_parent_iff u
                rw [hchildren, Finset.sum_pair (fun h ↦ hc'.1 (N.leaf.injective h))]
                have hpb_0 : pathCount N.acyclic (N.leaf b) (N.leaf x.1) = 0 := by
                  refine pathCount_eq_zero_of_not_reflTransGen _ fun hr ↦ ?_
                  rcases ReflTransGen.cases_head hr with heq | ⟨z, hbz, _⟩
                  · exact x.2 (N.leaf.injective heq.symm)
                  · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) z hbz
                omega
              · have hwc : N.digraph.Adj w.1 c.1 := by
                  rcases (hbi c).mp hc_mem.2 with ⟨hca', _⟩ | ⟨_, h_old⟩
                  · exact absurd hca' hca
                  · exact h_old
                have hlt : dist c.1 < k := by
                  have he_lt : (e w.1).1 < (e c.1).1 := he hwc
                  have hb : (e c.1).1 < Fintype.card V := (e c.1).2
                  dsimp only [dist] at hwk ⊢
                  omega
                exact ih (dist c.1) hlt c rfl
          · have hbi : ∀ c : ReduceCherryVerts N b,
                (reduceCherry N hc).digraph.Adj w c ↔ N.digraph.Adj w.1 c.1 := by
              intro c
              change reduceCherryAdj N a w c ↔ N.digraph.Adj w.1 c.1
              dsimp only [reduceCherryAdj]
              simp only [ne_eq, hpa_nr, not_false_eq_true, hwg, false_and, true_and, or_false]
            refine Finset.sum_nbij (fun c ↦ c.1) (fun c hc_mem ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem ⊢
                exact (hbi c).mp hc_mem)
              (fun c₁ _ c₂ _ h ↦ Subtype.ext h) ?_ ?_
            · intro u hu
              rw [Finset.mem_coe, Finset.mem_filter] at hu
              have hu_adj : N.digraph.Adj w.1 u := hu.2
              have hu_b : u ≠ N.leaf b := fun h ↦ by
                have := (N.adj_leaf_iff hc'.2.1).mp (h ▸ hu_adj)
                exact w.2.2 this
              have hu_p : u ≠ N.leafParent b := fun h ↦ by
                have hpa := N.eq_parent_of_adj ((N.isTreeVertex_iff).mp ht).1
                  (by rw [hc'.2.2, ← h]; exact hu_adj)
                exact hwg hpa
              refine ⟨⟨u, hu_b, hu_p⟩, ?_, rfl⟩
              rw [Finset.mem_coe, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, (hbi ⟨u, hu_b, hu_p⟩).mpr hu_adj⟩
            · intro c hc_mem
              rw [Finset.mem_filter] at hc_mem
              have hwc : N.digraph.Adj w.1 c.1 := (hbi c).mp hc_mem.2
              have hlt : dist c.1 < k := by
                have he_lt : (e w.1).1 < (e c.1).1 := he hwc
                have hb : (e c.1).1 < Fintype.card V := (e c.1).2
                dsimp only [dist] at hwk ⊢
                omega
              exact ih (dist c.1) hlt c rfl
  exact hrec (dist v.1) v rfl

/-- The digraph field of `reduceCherry N hc` equals `reduceCherryDigraph N a b`. -/
theorem reduceCherry_digraph (hc : N.IsCherry a b) :
    @PhylogeneticNetwork.digraph (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc) = reduceCherryDigraph N a b := by
  dsimp only [reduceCherry]

/-- Characterization of adjacency in `reduceCherry N hc`. -/
theorem reduceCherry_adj_iff (hc : N.IsCherry a b) (u v : ReduceCherryVerts N b) :
    (@PhylogeneticNetwork.digraph (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc)).Adj u v ↔
      N.digraph.Adj u.1 v.1 ∨
        (N.leafParent a ≠ N.root ∧ u.1 = N.parent (N.leafParent a) ∧ v.1 = N.leaf a) := by
  dsimp only [reduceCherry]
  exact reduceCherryDigraph_adj N a u v

/-- A vertex in `ReduceCherryVerts N b` is a reticulation in `reduceCherry N hc` iff it was
a reticulation in `N`. -/
theorem reduceCherry_isReticulation_iff (hc : N.IsCherry a b) (v : ReduceCherryVerts N b) :
    @PhylogeneticNetwork.IsReticulation (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc) v ↔ N.IsReticulation v.1 := by
  classical
  by_cases hv : v.1 ∈ Set.range N.leaf
  · rcases hv with ⟨x, hx⟩
    have hxb : x ≠ b := fun heq ↦ v.2.1 (hx.symm.trans (congrArg N.leaf heq))
    have hvl : v = (reduceCherry N hc).leaf ⟨x, hxb⟩ :=
      Subtype.ext (hx.symm.trans (reduceCherry_leaf_val N hc ⟨x, hxb⟩).symm)
    rw [PhylogeneticNetwork.isReticulation_iff_outDegree_eq_one,
      PhylogeneticNetwork.isReticulation_iff_outDegree_eq_one,
      ← hx, N.leaf_outDegree x, hvl, (reduceCherry N hc).leaf_outDegree ⟨x, hxb⟩]
  · rw [PhylogeneticNetwork.isReticulation_iff_outDegree_eq_one,
      PhylogeneticNetwork.isReticulation_iff_outDegree_eq_one,
      reduceCherry_outDegree_eq N hc v]

/-- In `reduceCherry N hc`, when `N.leafParent a ≠ N.root`, `leafParent a` becomes
`N.parent (N.leafParent a)`. -/
theorem reduceCherry_leafParent_a_val (hc : N.IsCherry a b) (hroot : N.leafParent a ≠ N.root)
    (hcard : 1 < @Fintype.card (ReduceCherryVerts N b) (by classical exact inferInstance)) :
    (@PhylogeneticNetwork.leafParent (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc)
      ⟨a, (PhylogeneticNetwork.isCherry_iff N).mp hc |>.1⟩).1 =
      N.parent (N.leafParent a) := by
  classical
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  have ht := (hc.parent_root_or_tree).resolve_left hroot
  have hgp_mem : N.parent (N.leafParent a) ≠ N.leaf b ∧
      N.parent (N.leafParent a) ≠ N.leafParent b := by
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) _
        (heq ▸ N.parent_adj ((N.isTreeVertex_iff).mp ht).1)
    · exact N.acyclic.isLoopless.not_adj_self _
        ((heq.trans hc'.2.2.symm) ▸ N.parent_adj ((N.isTreeVertex_iff).mp ht).1)
  have hadj : (reduceCherry N hc).digraph.Adj ⟨N.parent (N.leafParent a), hgp_mem⟩
      ((reduceCherry N hc).leaf ⟨a, hc'.1⟩) := by
    rw [reduceCherry_adj_iff]
    exact Or.inr ⟨hroot, rfl, reduceCherry_leaf_val N hc ⟨a, hc'.1⟩⟩
  exact congrArg Subtype.val ((@PhylogeneticNetwork.adj_leaf_iff (EraseLeaf X b)
    (ReduceCherryVerts N b) _ (reduceCherry N hc) hcard _ _).mp hadj).symm

/-- In `reduceCherry N hc`, for `x ≠ a` and `x ≠ b`, `leafParent x` retains its underlying vertex
`N.leafParent x`. -/
theorem reduceCherry_leafParent_ne_val (hc : N.IsCherry a b) {x : EraseLeaf X b} (hxa : x.1 ≠ a)
    (hcard : 1 < @Fintype.card (ReduceCherryVerts N b) (by classical exact inferInstance)) :
    (@PhylogeneticNetwork.leafParent (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc) x).1 = N.leafParent x.1 := by
  classical
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  have hmem : N.leafParent x.1 ≠ N.leaf b ∧ N.leafParent x.1 ≠ N.leafParent b := by
    refine ⟨fun heq ↦ N.leafParent_notMem_range_leaf hc'.2.1 x.1 ⟨b, heq.symm⟩, fun heq ↦ ?_⟩
    have hadj : N.digraph.Adj (N.leafParent a) (N.leaf x.1) :=
      (hc'.2.2.trans heq.symm) ▸ N.leafParent_adj hc'.2.1 x.1
    rcases (hc.adj_parent_iff (N.leaf x.1)).mp hadj with ha | hb
    · exact hxa (N.leaf.injective ha)
    · exact x.2 (N.leaf.injective hb)
  have hadj : (reduceCherry N hc).digraph.Adj ⟨N.leafParent x.1, hmem⟩
      ((reduceCherry N hc).leaf x) := by
    rw [reduceCherry_adj_iff]
    left
    rw [reduceCherry_leaf_val]
    exact N.leafParent_adj hc'.2.1 x.1
  exact congrArg Subtype.val ((@PhylogeneticNetwork.adj_leaf_iff (EraseLeaf X b)
    (ReduceCherryVerts N b) _ (reduceCherry N hc) hcard _ _).mp hadj).symm

end ReduceCherry

end

end Papers.arxiv_2012_00109
