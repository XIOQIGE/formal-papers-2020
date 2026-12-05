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

public import Papers.arxiv_2012_00109.SecondaryClasses

/-!
# Unbounded Stack-Free Orchard Ladder Networks and Tree-Child Sharpness

This module formalizes the unbounded family of binary, stack-free, orchard, non-tree-child
phylogenetic networks on 3 leaves from Bai, Erdős, Semple, and Steel (2020)
(`arXiv:2012.00109`, `orchard2.tex`, Section 3 and Fig. 4):

1. **Tree-child sharpness at `k = 0`**:
   `binary_three_leaves_le_seven_vertices_isTreeChild` proves that every binary network on
   `Fin 3` leaves with at most 7 vertices is tree-child.
2. **Ladder network family (`orchard2.tex`, Fig. 4)**:
   `ladderNetwork` (for `m ≥ 2`, `2 * m + 5` vertices and `m` reticulations) and
   `unboundedStackFreeOrchard` (`4 * k + 9` vertices and `2 * k + 2` reticulations) are binary,
   stack-free, orchard, and not tree-child, giving
   `exists_binary_stackFree_orchard_three_leaves_unbounded`.
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

universe u v

public section

section
variable {X V : Type*} {inst : Fintype V}

private lemma cut_card_typeI {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : N.IsReticulatedCherry a b) (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    @Fintype.card (CutCherryVerts N a b) (by classical exact inferInstance) + 2 =
      @Fintype.card V inst :=
  @cutReticulatedCherry_card_typeI X V inst N a b hr hin2

end

private lemma digraph_isAcyclic_of_lt {N : ℕ} {r : Fin N → Fin N → Prop}
    (hlt : ∀ u v : Fin N, r u v → u.1 < v.1) : (⟨r⟩ : Digraph (Fin N)).IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  refine ⟨(Equiv.refl (Fin N)).trans (finCongr (Fintype.card_fin N).symm), fun u v huv ↦ ?_⟩
  simp only [Equiv.trans_apply, Equiv.refl_apply, finCongr_apply]; exact hlt u v huv

private lemma cutCherry_leaf_mem {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V)
    {a b : X} (hr : N.IsReticulatedCherry a b) (x : X) :
    N.leaf x ≠ N.leafParent a ∧
      (N.digraph.inDegree (N.leafParent b) = 2 → N.leaf x ≠ N.leafParent b) := by
  have hcard := ((N.isReticulatedCherry_iff).mp hr).2.1
  exact ⟨fun h ↦ N.leafParent_notMem_range_leaf hcard a ⟨x, h⟩,
    fun _ h ↦ N.leafParent_notMem_range_leaf hcard b ⟨x, h⟩⟩

private lemma isOrchard_of_cut_iso {X₁ X₂ : Type u} {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {N : PhylogeneticNetwork X₁ V₁} {M : PhylogeneticNetwork X₂ V₂}
    {a b : X₁} (hr : N.IsReticulatedCherry a b) (e : X₁ ≃ X₂)
    (toEquiv : CutCherryVerts N a b ≃ V₂)
    (hadj : ∀ u v : CutCherryVerts N a b, M.digraph.Adj (toEquiv u) (toEquiv v) ↔
      N.digraph.Adj u.1 v.1 ∨ (u.1 = N.parent (N.leafParent a) ∧ v.1 = N.leaf a) ∨
        (∃ hin2 : N.digraph.inDegree (N.leafParent b) = 2,
          u.1 = cutCherryOtherParent N hr hin2 ∧ v.1 = N.leaf b))
    (hleaf : ∀ x : X₁, toEquiv ⟨N.leaf x, cutCherry_leaf_mem N hr x⟩ = M.leaf (e x))
    (ho : M.IsOrchard) : N.IsOrchard := by
  classical
  let _inst : Fintype (CutCherryVerts N a b) := inferInstance
  let N' := cutReticulatedCherry N hr
  have hiso : NetworkIsoAlong e N' M :=
    { toIso := { toEquiv := toEquiv, map_rel_iff' := fun {u v} ↦
        (hadj u v).trans (cutReticulatedCherry_adj_iff N hr u v).symm }
      leaf_eq := fun x ↦ by
        have h1 : N'.leaf x = ⟨N.leaf x, cutCherry_leaf_mem N hr x⟩ :=
          Subtype.ext (cutReticulatedCherry_leaf_val N hr x)
        rw [RelIso.coe_fn_mk, Equiv.coe_fn_mk, h1]; exact hleaf x }
  exact isOrchard_of_cut_step hr (ho.of_networkIsoAlong hiso.symm)

section UnboundedStackFreeOrchard

private lemma ite_pos {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)

private lemma ite_neg {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)

private def ladderOutSet (m u : ℕ) : Finset ℕ :=
  if u = 0 then {1, 2}
  else if u = 1 then {3, 4}
  else if u = 2 then {3, 5}
  else if 4 ≤ u ∧ u ≤ 2 * m ∧ u % 2 = 0 then {u + 1, u + 3}
  else if 3 ≤ u ∧ u ≤ 2 * m + 1 ∧ u % 2 = 1 then
    {if u + 3 ≤ 2 * m then u + 3 else if u + 2 = 2 * m + 1 then 2 * m + 4 else 2 * m + 2}
  else ∅

private def ladderInSet (m v : ℕ) : Finset ℕ :=
  if v = 0 then ∅
  else if v = 1 ∨ v = 2 then {0}
  else if v = 3 then {1, 2}
  else if v = 4 then {1}
  else if v = 5 then {2, 4}
  else if 6 ≤ v ∧ v ≤ 2 * m ∧ v % 2 = 0 then {v - 3}
  else if 7 ≤ v ∧ v ≤ 2 * m + 1 ∧ v % 2 = 1 then {v - 3, v - 1}
  else if v = 2 * m + 2 then {2 * m + 1}
  else if v = 2 * m + 3 then {2 * m}
  else if v = 2 * m + 4 then {2 * m - 1}
  else ∅

private lemma ladderOutSet_lt {m u v : ℕ} (hm : 2 ≤ m) (hv : v ∈ ladderOutSet m u) :
    u < v ∧ v < 2 * m + 5 := by
  dsimp only [ladderOutSet] at hv
  split_ifs at hv <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hv <;> omega

private lemma ladderInSet_lt {m u v : ℕ} (hm : 2 ≤ m) (hu : u ∈ ladderInSet m v) :
    u < 2 * m + 5 := by
  dsimp only [ladderInSet] at hu
  split_ifs at hu <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hu <;> omega

private lemma mem_ladderOutSet_iff {m : ℕ} (hm : 2 ≤ m) {u v : ℕ} :
    v ∈ ladderOutSet m u ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (u = 2 ∧ (v = 3 ∨ v = 5)) ∨
      (4 ≤ u ∧ u ≤ 2 * m ∧ u % 2 = 0 ∧ (v = u + 1 ∨ v = u + 3)) ∨
      (3 ≤ u ∧ u ≤ 2 * m + 1 ∧ u % 2 = 1 ∧
        v = if u + 3 ≤ 2 * m then u + 3
            else if u + 2 = 2 * m + 1 then 2 * m + 4 else 2 * m + 2) := by
  by_cases h0 : u = 0
  · rw [ladderOutSet, ite_pos h0]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  by_cases h1 : u = 1
  · rw [ladderOutSet, ite_neg h0, ite_pos h1]
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  by_cases h2 : u = 2
  · rw [ladderOutSet, ite_neg h0, ite_neg h1, ite_pos h2]
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  by_cases he : 4 ≤ u ∧ u ≤ 2 * m ∧ u % 2 = 0
  · rw [ladderOutSet, ite_neg h0, ite_neg h1, ite_neg h2, ite_pos he]
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  by_cases ho : 3 ≤ u ∧ u ≤ 2 * m + 1 ∧ u % 2 = 1
  · rw [ladderOutSet, ite_neg h0, ite_neg h1, ite_neg h2, ite_neg he, ite_pos ho,
      Finset.mem_singleton]
    constructor
    · intro hv; exact .inr (.inr (.inr (.inr ⟨ho.1, ho.2.1, ho.2.2, hv⟩)))
    · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, hv⟩) <;> omega
  · rw [ladderOutSet, ite_neg h0, ite_neg h1, ite_neg h2, ite_neg he, ite_neg ho]
    simp only [Finset.notMem_empty, false_iff]
    rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) <;> omega

private lemma mem_ladderInSet_iff {m : ℕ} (hm : 2 ≤ m) {u v : ℕ} (hv : v < 2 * m + 5) :
    u ∈ ladderInSet m v ↔ v ∈ ladderOutSet m u := by
  constructor
  · intro hu; rw [mem_ladderOutSet_iff hm]; dsimp only [ladderInSet] at hu
    split_ifs at hu with hv0 hv12 hv3 hv4 hv5 hve hvo hvm2 hvm3 hvm4
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hu
    · exact .inl ⟨hu, hv12⟩
    · rcases hu with rfl | rfl <;>
        [exact .inr (.inl ⟨rfl, .inl hv3⟩); exact .inr (.inr (.inl ⟨rfl, .inl hv3⟩))]
    · exact .inr (.inl ⟨hu, .inr hv4⟩)
    · rcases hu with rfl | rfl
      · exact .inr (.inr (.inl ⟨rfl, .inr hv5⟩))
      · exact .inr (.inr (.inr (.inl ⟨by omega, by omega, by omega, .inl (by omega)⟩)))
    · exact .inr (.inr (.inr (.inr ⟨by omega, by omega, by omega,
        by rw [ite_pos (by omega)]; omega⟩)))
    · rcases hu with rfl | rfl <;>
        exact .inr (.inr (.inr (.inl ⟨by omega, by omega, by omega, by omega⟩)))
    · exact .inr (.inr (.inr (.inr ⟨by omega, by omega, by omega,
        by rw [ite_neg (by omega), ite_neg (by omega)]; omega⟩)))
    · exact .inr (.inr (.inr (.inl ⟨by omega, le_of_eq hu, by omega, .inr (by omega)⟩)))
    · exact .inr (.inr (.inr (.inr ⟨by omega, by omega, by omega,
        by rw [ite_neg (by omega), ite_pos (by omega)]; omega⟩)))
  · rw [mem_ladderOutSet_iff hm]
    rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨h1, h2, h3, rfl | rfl⟩ | ⟨h1, h2, h3, hv_eq⟩)
    · rw [ladderInSet, ite_neg (by omega), ite_pos (.inl rfl)]; simp
    · rw [ladderInSet, ite_neg (by omega), ite_pos (.inr rfl)]; simp
    · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_pos rfl]; simp
    · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
        ite_pos rfl]; simp
    · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_pos rfl]; simp
    · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
        ite_neg (by omega), ite_pos rfl]; simp
    · by_cases hu4 : u = 4
      · subst hu4; rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_pos (by omega)]; simp
      · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_pos (by omega)]
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · by_cases hu2m : u = 2 * m
      · subst hu2m; rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_pos (by omega)]; simp
      · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_pos (by omega)]
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · subst hv_eq; split_ifs with ha hb
      · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_neg (by omega), ite_pos (by omega)]
        simp only [Finset.mem_singleton]; omega
      · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_neg (by omega), ite_pos rfl]
        simp only [Finset.mem_singleton]; omega
      · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_pos (by omega)]
        simp only [Finset.mem_singleton]; omega

private def ladderLeaf (m : ℕ) : Fin 3 ↪ Fin (2 * m + 5) where
  toFun x := ⟨2 * m + 2 + x.1, by omega⟩
  inj' x y h := Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)

private lemma ladderDigraph_outDegree {m : ℕ} (hm : 2 ≤ m) (u : Fin (2 * m + 5)) :
    (⟨fun a b : Fin (2 * m + 5) ↦ b.1 ∈ ladderOutSet m a.1⟩ :
      Digraph (Fin (2 * m + 5))).outDegree u = (ladderOutSet m u.1).card := by
  classical
  have hdec : DecidableRel (fun a b : Fin (2 * m + 5) ↦ b.1 ∈ ladderOutSet m a.1) :=
    fun _ _ ↦ inferInstance
  rw [@Digraph.outDegree_eq_card_filter _ _ ⟨fun a b ↦ b.1 ∈ ladderOutSet m a.1⟩ hdec u]
  exact Finset.card_bij (fun w _ ↦ w.1) (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun w hw ↦
      ⟨⟨w, (ladderOutSet_lt hm hw).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩

private lemma ladderDigraph_inDegree {m : ℕ} (hm : 2 ≤ m) (v : Fin (2 * m + 5)) :
    (⟨fun a b : Fin (2 * m + 5) ↦ b.1 ∈ ladderOutSet m a.1⟩ :
      Digraph (Fin (2 * m + 5))).inDegree v = (ladderInSet m v.1).card := by
  classical
  have hdec : DecidableRel (fun a b : Fin (2 * m + 5) ↦ b.1 ∈ ladderOutSet m a.1) :=
    fun _ _ ↦ inferInstance
  rw [@Digraph.inDegree_eq_card_filter _ _ ⟨fun a b ↦ b.1 ∈ ladderOutSet m a.1⟩ hdec v]
  exact Finset.card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ (mem_ladderInSet_iff hm v.2).mpr (Finset.mem_filter.mp hu).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun u hu ↦
      ⟨⟨u, ladderInSet_lt hm hu⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_ladderInSet_iff hm v.2).mp hu⟩, rfl⟩

/-- General `m`-rung ladder phylogenetic network (`m ≥ 2`) on `Fin 3` leaves with `2 * m + 5`
vertices and `m` reticulations (`orchard2.tex`, Fig. 4). -/
def ladderNetwork (m : ℕ) (hm : 2 ≤ m) : PhylogeneticNetwork (Fin 3) (Fin (2 * m + 5)) where
  digraph := ⟨fun u v ↦ v.1 ∈ ladderOutSet m u.1⟩
  leaf := ladderLeaf m
  root := 0
  nonempty_leaves := ⟨0⟩
  acyclic := digraph_isAcyclic_of_lt (fun _ _ h ↦ (ladderOutSet_lt hm h).1)
  root_inDegree := by
    rw [ladderDigraph_inDegree hm 0, Fin.val_zero, ladderInSet, ite_pos rfl]; rfl
  root_outDegree := Or.inr ⟨by
    rw [ladderDigraph_outDegree hm 0, Fin.val_zero, ladderOutSet, ite_pos rfl]
    exact Finset.card_pair (by omega), fun ⟨x, hx⟩ ↦ by
      have hval := congrArg Fin.val hx
      change 2 * m + 2 + x.1 = (0 : Fin (2 * m + 5)).1 at hval
      rw [Fin.val_zero] at hval; omega⟩
  leaf_inDegree x := by
    rw [Fintype.card_fin, ite_eq_right_iff.mpr (by omega), ladderDigraph_inDegree hm]
    rcases x with ⟨xn, hxn⟩
    have hx : (ladderLeaf m ⟨xn, hxn⟩).1 = 2 * m + 2 + xn := rfl
    rw [hx]; interval_cases xn
    · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
        ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
        ite_pos rfl]; exact Finset.card_singleton _
    · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
        ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
        ite_neg (by omega), ite_pos rfl]; exact Finset.card_singleton _
    · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
        ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
        ite_neg (by omega), ite_neg (by omega), ite_pos rfl]; exact Finset.card_singleton _
  leaf_outDegree x := by
    rw [ladderDigraph_outDegree hm]
    have hx : (ladderLeaf m x).1 = 2 * m + 2 + x.1 := rfl
    rw [hx, ladderOutSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
      ite_neg (by omega), ite_neg (by omega)]; rfl
  internal_degree v hvr hv_nl := by
    have hv_lt : v.1 < 2 * m + 2 := by
      by_contra hge
      refine hv_nl ⟨⟨v.1 - (2 * m + 2), by omega⟩, Fin.ext ?_⟩
      change 2 * m + 2 + (v.1 - (2 * m + 2)) = v.1; omega
    have hv_pos : 0 < v.1 := Fin.pos_of_ne_zero hvr
    rw [ladderDigraph_inDegree hm v, ladderDigraph_outDegree hm v]
    rcases Nat.lt_or_ge v.1 6 with hlt6 | hge6
    · have hvn : v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 ∨ v.1 = 4 ∨ v.1 = 5 := by omega
      rcases hvn with h | h | h | h | h <;> rw [h, ladderInSet, ladderOutSet]
      · simp
      · simp
      · rw [ite_neg (by omega), ite_neg (by omega), ite_pos rfl,
          ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_pos (by omega)]
        exact .inr ⟨by rw [Finset.card_pair (by omega)], Finset.card_singleton _⟩
      · rw [ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_pos rfl,
          ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_pos (by omega)]
        simp
      · rw [ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_pos rfl, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_pos (by omega)]
        simp
    · by_cases he : v.1 % 2 = 0
      · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_neg (by omega), ite_pos (by omega),
          ladderOutSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_pos (by omega)]
        exact .inl ⟨Finset.card_singleton _, Finset.card_pair (by omega)⟩
      · rw [ladderInSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_pos (by omega),
          ladderOutSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
          ite_neg (by omega), ite_pos (by omega)]
        exact .inr ⟨by rw [Finset.card_pair (by omega)], Finset.card_singleton _⟩

private lemma ladderNetwork_inDeg {m : ℕ} (hm : 2 ≤ m) (v : Fin (2 * m + 5)) :
    (ladderNetwork m hm).digraph.inDegree v = (ladderInSet m v.1).card :=
  ladderDigraph_inDegree hm v

private lemma ladderNetwork_outDeg {m : ℕ} (hm : 2 ≤ m) (u : Fin (2 * m + 5)) :
    (ladderNetwork m hm).digraph.outDegree u = (ladderOutSet m u.1).card :=
  ladderDigraph_outDegree hm u

private lemma ladderNetwork_isReticulation_iff {m : ℕ} (hm : 2 ≤ m) (v : Fin (2 * m + 5)) :
    (ladderNetwork m hm).IsReticulation v ↔ 3 ≤ v.1 ∧ v.1 ≤ 2 * m + 1 ∧ v.1 % 2 = 1 := by
  rw [PhylogeneticNetwork.isReticulation_iff_outDegree_eq_one, ladderNetwork_outDeg hm v]
  by_cases h0 : v.1 = 0
  · rw [ladderOutSet, ite_pos h0, Finset.card_pair (by omega)]; omega
  by_cases h1 : v.1 = 1
  · rw [ladderOutSet, ite_neg h0, ite_pos h1, Finset.card_pair (by omega)]; omega
  by_cases h2 : v.1 = 2
  · rw [ladderOutSet, ite_neg h0, ite_neg h1, ite_pos h2, Finset.card_pair (by omega)]; omega
  by_cases he : 4 ≤ v.1 ∧ v.1 ≤ 2 * m ∧ v.1 % 2 = 0
  · rw [ladderOutSet, ite_neg h0, ite_neg h1, ite_neg h2, ite_pos he,
      Finset.card_pair (by omega)]; omega
  by_cases ho : 3 ≤ v.1 ∧ v.1 ≤ 2 * m + 1 ∧ v.1 % 2 = 1
  · rw [ladderOutSet, ite_neg h0, ite_neg h1, ite_neg h2, ite_neg he, ite_pos ho,
      Finset.card_singleton]; simp [ho]
  · rw [ladderOutSet, ite_neg h0, ite_neg h1, ite_neg h2, ite_neg he, ite_neg ho,
      Finset.card_empty]; simp [ho]

/-- Every `ladderNetwork m hm` is binary. -/
theorem ladderNetwork_isBinary (m : ℕ) (hm : 2 ≤ m) : (ladderNetwork m hm).IsBinary := by
  rw [PhylogeneticNetwork.isBinary_iff]
  intro v; rw [ladderNetwork_inDeg hm v]; dsimp only [ladderInSet]
  split_ifs
  · simp
  · simp
  · exact Finset.card_le_two
  · simp
  · exact Finset.card_le_two
  · simp
  · exact Finset.card_le_two
  · simp
  · simp
  · simp
  · simp

/-- Every `ladderNetwork m hm` is stack-free. -/
theorem ladderNetwork_isStackFree (m : ℕ) (hm : 2 ≤ m) : (ladderNetwork m hm).IsStackFree := by
  rw [PhylogeneticNetwork.isStackFree_iff]; intro u v hst
  rcases ((ladderNetwork m hm).isStackArc_iff).mp hst with ⟨hu, hv, huv⟩
  rw [ladderNetwork_isReticulation_iff hm u] at hu
  rw [ladderNetwork_isReticulation_iff hm v] at hv
  change v.1 ∈ ladderOutSet m u.1 at huv; rw [mem_ladderOutSet_iff hm] at huv
  rcases huv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;>
    (try split_ifs at h) <;> omega

/-- No `ladderNetwork m hm` (`m ≥ 2`) is tree-child, since vertex `2` has only reticulation
children `3` and `5`. -/
theorem ladderNetwork_not_isTreeChild (m : ℕ) (hm : 2 ≤ m) :
    ¬ (ladderNetwork m hm).IsTreeChild := by
  rw [PhylogeneticNetwork.isTreeChild_iff]; intro htc
  let v2 : Fin (2 * m + 5) := ⟨2, by omega⟩
  have h2_nl : v2 ∉ Set.range (ladderNetwork m hm).leaf := fun ⟨x, hx⟩ ↦ by
    have hval := congrArg Fin.val hx
    change 2 * m + 2 + x.1 = 2 at hval; omega
  obtain ⟨w, h2w, hw⟩ := htc v2 h2_nl
  change w.1 ∈ ladderOutSet m v2.1 at h2w; rw [mem_ladderOutSet_iff hm] at h2w
  have hv2 : v2.1 = 2 := rfl
  rw [hv2] at h2w
  have hw35 : w.1 = 3 ∨ w.1 = 5 := by
    rcases h2w with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hw_ret : (ladderNetwork m hm).IsReticulation w := by
    rw [ladderNetwork_isReticulation_iff hm w]; omega
  rcases hw with htree | ⟨x, hx⟩
  · exact hw_ret.not_isTreeVertex htree
  · exact hw_ret.notMem_range_leaf ⟨x, hx⟩

/-- Every `ladderNetwork m hm` has exactly `m` reticulations. -/
theorem ladderNetwork_reticulation_card (m : ℕ) (hm : 2 ≤ m) :
    Nat.card {v : Fin (2 * m + 5) // (ladderNetwork m hm).IsReticulation v} = m := by
  let f : Fin m ≃ {v : Fin (2 * m + 5) // (ladderNetwork m hm).IsReticulation v} :=
    { toFun := fun i ↦ ⟨⟨2 * i.1 + 3, by omega⟩,
        (ladderNetwork_isReticulation_iff hm _).mpr (by dsimp; omega)⟩
      invFun := fun v ↦ ⟨(v.1.1 - 3) / 2, by
        have hv := (ladderNetwork_isReticulation_iff hm v.1).mp v.2; omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; omega)
      right_inv := fun v ↦ Subtype.ext (Fin.ext (by
        have hv := (ladderNetwork_isReticulation_iff hm v.1).mp v.2; dsimp; omega)) }
  rw [Nat.card_congr f.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Handshaking identity and tree-child sharpness at `k = 0`: every binary network on `Fin 3`
leaves with at most `7` vertices has at most one reticulation and hence is tree-child. -/
theorem binary_three_leaves_le_seven_vertices_isTreeChild {V : Type*} [Fintype V]
    (N : PhylogeneticNetwork (Fin 3) V) (hbin : N.IsBinary) (hle : Fintype.card V ≤ 7) :
    N.IsTreeChild := by
  classical
  have h3le : 3 ≤ Fintype.card V :=
    (Fintype.card_fin 3).symm.trans_le N.card_leaves_le_card_vertices
  have h1lt : 1 < Fintype.card V := by omega
  let R := Finset.univ.filter fun v : V ↦ N.IsReticulation v
  let T := Finset.univ.filter fun v : V ↦ N.IsTreeVertex v
  let L := Finset.univ.filter fun v : V ↦ v ∈ Set.range N.leaf
  have hL_card : L.card = 3 := by
    rw [show L = Finset.univ.image N.leaf from by ext v; simp [L],
      Finset.card_image_of_injective _ N.leaf.injective, Finset.card_univ, Fintype.card_fin]
  have hroot_not : N.root ∉ L ∪ R ∪ T := by
    simp only [Finset.mem_union, L, R, T, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ((hl | hr) | ht)
    · exact N.root_notMem_range_leaf_of_one_lt_card h1lt hl
    · exact hr.ne_root rfl
    · exact ht.ne_root rfl
  have hdisj_LR : Disjoint L R :=
    Finset.disjoint_filter.mpr fun _ _ hl hr ↦ hr.notMem_range_leaf hl
  have hdisj_LT : Disjoint L T :=
    Finset.disjoint_filter.mpr fun _ _ hl ht ↦ ht.notMem_range_leaf hl
  have hdisj_RT : Disjoint R T :=
    Finset.disjoint_filter.mpr fun _ _ hr ht ↦ hr.not_isTreeVertex ht
  have huniv : Finset.univ = insert N.root (L ∪ R ∪ T) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, L, R, T,
      Finset.mem_filter, true_and, true_iff]
    rcases N.vertex_cases v with rfl | hl | ht | hr
    · exact .inl rfl
    · exact .inr (.inl (.inl hl))
    · exact .inr (.inr ht)
    · exact .inr (.inl (.inr hr))
  have hcard_V : Fintype.card V = 1 + 3 + R.card + T.card := by
    rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem hroot_not,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_LT, hdisj_RT⟩),
      Finset.card_union_of_disjoint hdisj_LR, hL_card]; omega
  have hsum_split : ∀ f : V → ℕ,
      ∑ v : V, f v = f N.root + (∑ v ∈ L, f v + ∑ v ∈ R, f v + ∑ v ∈ T, f v) := fun f ↦ by
    rw [huniv, Finset.sum_insert hroot_not,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_LT, hdisj_RT⟩),
      Finset.sum_union hdisj_LR]
  have hsum_out : ∑ v : V, N.digraph.outDegree v = 2 + 2 * T.card + R.card := by
    rw [hsum_split]
    have hro : N.digraph.outDegree N.root = 2 := by
      rcases N.root_outDegree with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact absurd h1 (by omega); exact h2]
    have hLo : ∑ v ∈ L, N.digraph.outDegree v = 0 := Finset.sum_eq_zero fun v hv ↦ by
      rcases (Finset.mem_filter.mp hv).2 with ⟨x, rfl⟩; exact N.leaf_outDegree x
    have hRo : ∑ v ∈ R, N.digraph.outDegree v = ∑ _v ∈ R, (1 : ℕ) :=
      Finset.sum_congr rfl fun v hv ↦ ((N.isReticulation_iff).mp (Finset.mem_filter.mp hv).2).2
    have hTo : ∑ v ∈ T, N.digraph.outDegree v = ∑ _v ∈ T, (2 : ℕ) :=
      Finset.sum_congr rfl fun v hv ↦ ((N.isTreeVertex_iff).mp (Finset.mem_filter.mp hv).2).2
    rw [hro, hLo, hRo, hTo, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]; omega
  have hsum_in : ∑ v : V, N.digraph.inDegree v = 3 + 2 * R.card + T.card := by
    rw [hsum_split]
    have hLi : ∑ v ∈ L, N.digraph.inDegree v = ∑ _v ∈ L, (1 : ℕ) :=
      Finset.sum_congr rfl fun v hv ↦ by
        rcases (Finset.mem_filter.mp hv).2 with ⟨x, rfl⟩
        exact N.leafParent_inDegree_eq_one h1lt x
    have hRi : ∑ v ∈ R, N.digraph.inDegree v = ∑ _v ∈ R, (2 : ℕ) :=
      Finset.sum_congr rfl fun v hv ↦ by
        have h1 := ((N.isReticulation_iff).mp (Finset.mem_filter.mp hv).2).1
        have h2 := (N.isBinary_iff).mp hbin v; omega
    have hTi : ∑ v ∈ T, N.digraph.inDegree v = ∑ _v ∈ T, (1 : ℕ) :=
      Finset.sum_congr rfl fun v hv ↦ ((N.isTreeVertex_iff).mp (Finset.mem_filter.mp hv).2).1
    rw [N.root_inDegree, hLi, hRi, hTi, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hL_card]; omega
  have hhs := Digraph.sum_outDegree_eq_sum_inDegree N.digraph
  have hR_le1 : R.card ≤ 1 := by omega
  have hR_le_pair : ∀ {a b : V}, a ≠ b → N.IsReticulation a → N.IsReticulation b → False :=
    fun {a b} hne ha hb ↦ by
      have h2 : 2 ≤ R.card := by
        rw [← Finset.card_pair hne]
        exact Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
           Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)⟩)
      omega
  rw [PhylogeneticNetwork.isTreeChild_iff]; intro v hv_nl
  have hnotR_child : ∀ {w : V}, N.digraph.Adj v w → ¬ N.IsReticulation w →
      N.IsTreeVertex w ∨ w ∈ Set.range N.leaf := fun {w} hvw hwnret ↦ by
    have hwnr : w ≠ N.root := fun h ↦ by
      have hpos : 0 < N.digraph.inDegree N.root := Digraph.inDegree_pos_iff.mpr ⟨v, h ▸ hvw⟩
      have h0 := N.root_inDegree; omega
    by_cases hwl : w ∈ Set.range N.leaf
    · exact .inr hwl
    · rcases N.internal_degree w hwnr hwl with ht | hret
      · exact .inl ((N.isTreeVertex_iff).mpr ht)
      · exact absurd ((N.isReticulation_iff).mpr hret) hwnret
  by_cases hvr : N.IsReticulation v
  · let w := N.retChild v; have hvw : N.digraph.Adj v w := N.retChild_adj hvr
    exact ⟨w, hvw, hnotR_child hvw fun hwr ↦
      hR_le_pair (N.acyclic.isLoopless.ne_of_adj hvw).symm hwr hvr⟩
  · have hout2 : N.digraph.outDegree v = 2 := N.outDegree_eq_two_of_nonLeaf_not_ret hv_nl hvr
    obtain ⟨c₁, hc₁⟩ := Digraph.outDegree_pos_iff.mp (by omega : 0 < N.digraph.outDegree v)
    let c₂ := N.otherChild v c₁
    have hc₂_ne : c₂ ≠ c₁ := N.otherChild_ne hout2 hc₁
    have hc₂ : N.digraph.Adj v c₂ := N.otherChild_adj hout2 hc₁
    by_cases hr₁ : N.IsReticulation c₁
    · exact ⟨c₂, hc₂, hnotR_child hc₂ fun hr₂ ↦ hR_le_pair hc₂_ne hr₂ hr₁⟩
    · exact ⟨c₁, hc₁, hnotR_child hc₁ hr₁⟩

private lemma ladderNetwork_leafParent {m : ℕ} (hm : 2 ≤ m) :
    (ladderNetwork m hm).leafParent 0 = ⟨2 * m + 1, by omega⟩ ∧
    (ladderNetwork m hm).leafParent 1 = ⟨2 * m, by omega⟩ ∧
    (ladderNetwork m hm).leafParent 2 = ⟨2 * m - 1, by omega⟩ := by
  have hcard : 1 < Fintype.card (Fin (2 * m + 5)) := by simp
  refine ⟨(((ladderNetwork m hm).adj_leaf_iff hcard).mp ?_).symm,
    (((ladderNetwork m hm).adj_leaf_iff hcard).mp ?_).symm,
    (((ladderNetwork m hm).adj_leaf_iff hcard).mp ?_).symm⟩
  · change 2 * m + 2 + 0 ∈ ladderOutSet m (2 * m + 1); rw [mem_ladderOutSet_iff hm]
    exact .inr (.inr (.inr (.inr ⟨by omega, by omega, by omega, by split_ifs <;> omega⟩)))
  · change 2 * m + 2 + 1 ∈ ladderOutSet m (2 * m); rw [mem_ladderOutSet_iff hm]
    exact .inr (.inr (.inr (.inl ⟨by omega, le_rfl, by omega, .inr rfl⟩)))
  · change 2 * m + 2 + 2 ∈ ladderOutSet m (2 * m - 1); rw [mem_ladderOutSet_iff hm]
    exact .inr (.inr (.inr (.inr ⟨by omega, by omega, by omega, by split_ifs <;> omega⟩)))

private lemma ladderNetwork_base_isOrchard_aux {V : Type} [Fintype V]
    (N : PhylogeneticNetwork (Fin 3) V) (φ : NetworkIso (ladderNetwork 2 le_rfl) N) :
    N.IsOrchard := by
  classical
  have hbin : N.IsBinary := (φ.isBinary_iff).mp (ladderNetwork_isBinary 2 le_rfl)
  have hcard : 1 < Fintype.card V := by rw [← φ.card_eq]; decide
  obtain ⟨hlp0, hlp1, _⟩ := ladderNetwork_leafParent le_rfl
  have hlp0' : N.leafParent 0 = φ.toIso 5 := (φ.leafParent_eq 0).symm.trans (congrArg φ.toIso hlp0)
  have hlp1' : N.leafParent 1 = φ.toIso 4 := (φ.leafParent_eq 1).symm.trans (congrArg φ.toIso hlp1)
  have hret5 : N.IsReticulation (φ.toIso 5) :=
    (φ.isReticulation_iff 5).mpr ((ladderNetwork_isReticulation_iff le_rfl 5).mpr (by decide))
  have hr : N.IsReticulatedCherry 1 0 := (N.isReticulatedCherry_iff).mpr ⟨by decide, hcard,
    hlp0' ▸ hret5,
    by rw [hlp1', hlp0']; exact φ.toIso.map_rel_iff.mpr (by decide : 5 ∈ ladderOutSet 2 4)⟩
  have hin2 : N.digraph.inDegree (N.leafParent 0) = 2 := by
    rw [hlp0', φ.inDegree_eq 5, ladderNetwork_inDeg le_rfl 5]; decide
  let N' := cutReticulatedCherry N hr
  have hcard7 : Fintype.card (CutCherryVerts N 1 0) ≤ 7 := by
    have h1 := cut_card_typeI hr hin2
    have h2 : Fintype.card V = 9 := φ.card_eq.symm.trans (Fintype.card_fin 9); omega
  have htc : N'.IsTreeChild :=
    binary_three_leaves_le_seven_vertices_isTreeChild N' (cutReticulatedCherry_isBinary hr hbin)
      hcard7
  exact isOrchard_of_cut_step hr (treeChild_isStackFree_isOrchard N' htc).2

private lemma ladderNetwork_base_isOrchard : (ladderNetwork 2 le_rfl).IsOrchard :=
  ladderNetwork_base_isOrchard_aux (ladderNetwork 2 le_rfl) (NetworkIsoAlong.refl _)

private lemma ladderOutSet_eq_of_lt {m u : ℕ} (hm : 2 ≤ m) (hu : u < 2 * m - 1) :
    ladderOutSet m u = ladderOutSet (m + 1) u ∧ ∀ w ∈ ladderOutSet m u, w ≤ 2 * m + 1 := by
  refine ⟨?_, fun w hw ↦ ?_⟩
  · by_cases h0 : u = 0; · simp [ladderOutSet, h0]
    by_cases h1 : u = 1; · simp [ladderOutSet, h1]
    by_cases h2 : u = 2; · simp [ladderOutSet, h2]
    by_cases he : 4 ≤ u ∧ u ≤ 2 * m ∧ u % 2 = 0
    · have he' : 4 ≤ u ∧ u ≤ 2 * (m + 1) ∧ u % 2 = 0 := ⟨he.1, by omega, he.2.2⟩
      conv_lhs => rw [ladderOutSet, ite_neg h0, ite_neg h1, ite_neg h2, ite_pos he]
      conv_rhs => rw [ladderOutSet, ite_neg h0, ite_neg h1, ite_neg h2, ite_pos he']
    · have ho : 3 ≤ u ∧ u ≤ 2 * m + 1 ∧ u % 2 = 1 := by omega
      have ho' : 3 ≤ u ∧ u ≤ 2 * (m + 1) + 1 ∧ u % 2 = 1 := ⟨ho.1, by omega, ho.2.2⟩
      have hne : ¬ (4 ≤ u ∧ u ≤ 2 * (m + 1) ∧ u % 2 = 0) := by omega
      have h3m : u + 3 ≤ 2 * m := by omega
      have h3m' : u + 3 ≤ 2 * (m + 1) := by omega
      conv_lhs =>
        rw [ladderOutSet, ite_neg h0, ite_neg h1, ite_neg h2, ite_neg he, ite_pos ho,
          ite_pos h3m]
      conv_rhs =>
        rw [ladderOutSet, ite_neg h0, ite_neg h1, ite_neg h2, ite_neg hne, ite_pos ho',
          ite_pos h3m']
  · rw [mem_ladderOutSet_iff hm] at hw
    rcases hw with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ |
      ⟨_, _, _, rfl | rfl⟩ | ⟨_, _, _, rfl⟩ <;> (try rw [ite_pos (by omega)]) <;> omega

private lemma ladderNetwork_succ_isOrchard {m : ℕ} (hm : 2 ≤ m)
    (ho : (ladderNetwork m hm).IsOrchard) :
    (ladderNetwork (m + 1) (by omega)).IsOrchard := by
  let N := ladderNetwork (m + 1) (by omega)
  have hcard : 1 < Fintype.card (Fin (2 * (m + 1) + 5)) := by simp
  obtain ⟨hlp0, hlp1, _⟩ := ladderNetwork_leafParent (m := m + 1) (by omega)
  have hret : N.IsReticulation (N.leafParent 0) := by
    rw [hlp0, ladderNetwork_isReticulation_iff (by omega)]; dsimp; omega
  have hadj_hr : N.digraph.Adj (N.leafParent 1) (N.leafParent 0) := by
    rw [hlp1, hlp0]; change 2 * (m + 1) + 1 ∈ ladderOutSet (m + 1) (2 * (m + 1))
    rw [mem_ladderOutSet_iff (by omega)]
    exact .inr (.inr (.inr (.inl ⟨by omega, by omega, by omega, .inl (by omega)⟩)))
  have hr : N.IsReticulatedCherry 1 0 :=
    (N.isReticulatedCherry_iff).mpr ⟨by decide, hcard, hret, hadj_hr⟩
  have hin2 : N.digraph.inDegree (N.leafParent 0) = 2 := by
    rw [hlp0, ladderNetwork_inDeg (by omega), ladderInSet]
    dsimp only
    rw [ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
      ite_neg (by omega), ite_neg (by omega), ite_pos (by omega)]
    exact Finset.card_pair (by omega)
  have hpa_parent : N.parent (N.leafParent 1) = ⟨2 * m - 1, by omega⟩ := by
    rw [hlp1]; refine (N.eq_parent_of_adj ?_ ?_).symm
    · rw [ladderNetwork_inDeg (by omega), ladderInSet]
      dsimp only
      rw [ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
        ite_neg (by omega), ite_pos (by omega)]
      exact Finset.card_singleton _
    · change 2 * (m + 1) ∈ ladderOutSet (m + 1) (2 * m - 1); rw [mem_ladderOutSet_iff (by omega)]
      exact .inr (.inr (.inr (.inr ⟨by omega, by omega, by omega,
        by rw [ite_pos (by omega)]; omega⟩)))
  have hpb_other : cutCherryOtherParent N hr hin2 = ⟨2 * m, by omega⟩ := by
    refine (eq_cutCherryOtherParent N hr hin2 (by rw [hlp1]; simp [Fin.ext_iff]) ?_).symm
    rw [hlp0]; change 2 * (m + 1) + 1 ∈ ladderOutSet (m + 1) (2 * m)
    rw [mem_ladderOutSet_iff (by omega)]
    exact .inr (.inr (.inr (.inl ⟨by omega, by omega, by omega, .inr (by omega)⟩)))
  let toFin : CutCherryVerts N 1 0 → Fin (2 * m + 5) := fun v ↦
    if _ : v.1.1 ≤ 2 * m + 1 then ⟨v.1.1, by omega⟩
    else if v.1.1 = 2 * m + 4 then ⟨2 * m + 3, by omega⟩
    else if v.1.1 = 2 * m + 5 then ⟨2 * m + 4, by omega⟩
    else ⟨2 * m + 2, by omega⟩
  let mkV (k : ℕ) (hk : k < 2 * (m + 1) + 5) (h1 : k ≠ 2 * m + 2) (h2 : k ≠ 2 * m + 3) :
      CutCherryVerts N 1 0 :=
    ⟨⟨k, hk⟩, fun h ↦ h1 (by rw [hlp1] at h; exact congrArg Fin.val h),
      fun _ h ↦ h2 (by rw [hlp0] at h; exact congrArg Fin.val h)⟩
  let ofFin : Fin (2 * m + 5) → CutCherryVerts N 1 0 := fun w ↦
    if _ : w.1 ≤ 2 * m + 1 then mkV w.1 (by omega) (by omega) (by omega)
    else if w.1 = 2 * m + 2 then mkV (2 * m + 6) (by omega) (by omega) (by omega)
    else if w.1 = 2 * m + 3 then mkV (2 * m + 4) (by omega) (by omega) (by omega)
    else mkV (2 * m + 5) (by omega) (by omega) (by omega)
  have hv_cases : ∀ v : CutCherryVerts N 1 0,
      v.1.1 ≤ 2 * m + 1 ∨ v.1.1 = 2 * m + 4 ∨ v.1.1 = 2 * m + 5 ∨ v.1.1 = 2 * m + 6 :=
    fun v ↦ by
      have h1' : v.1 ≠ ⟨2 * (m + 1), by omega⟩ := fun h ↦ v.2.1 (h.trans hlp1.symm)
      have h2' : v.1 ≠ ⟨2 * (m + 1) + 1, by omega⟩ := fun h ↦ v.2.2 hin2 (h.trans hlp0.symm)
      have h1'' : v.1.1 ≠ 2 * m + 2 := fun h ↦ h1' (Fin.ext (by omega))
      have h2'' : v.1.1 ≠ 2 * m + 3 := fun h ↦ h2' (Fin.ext (by omega))
      have hlt := v.1.2; omega
  have hto_cases : ∀ w : CutCherryVerts N 1 0,
      (w.1.1 ≤ 2 * m + 1 ∧ (toFin w).1 = w.1.1) ∨
      (w.1.1 = 2 * m + 4 ∧ (toFin w).1 = 2 * m + 3) ∨
      (w.1.1 = 2 * m + 5 ∧ (toFin w).1 = 2 * m + 4) ∨
      (w.1.1 = 2 * m + 6 ∧ (toFin w).1 = 2 * m + 2) := fun w ↦ by
    rcases hv_cases w with h | h | h | h
    · refine .inl ⟨h, ?_⟩; dsimp only [toFin]; rw [dite_eq_left h]
    · refine .inr (.inl ⟨h, ?_⟩)
      dsimp only [toFin]; rw [dite_eq_right (by omega), ite_pos h]
    · refine .inr (.inr (.inl ⟨h, ?_⟩))
      dsimp only [toFin]; rw [dite_eq_right (by omega), ite_neg (by omega), ite_pos h]
    · refine .inr (.inr (.inr ⟨h, ?_⟩))
      dsimp only [toFin]; rw [dite_eq_right (by omega), ite_neg (by omega), ite_neg (by omega)]
  have hof_cases : ∀ x : Fin (2 * m + 5),
      (x.1 ≤ 2 * m + 1 ∧ (ofFin x).1.1 = x.1) ∨
      (x.1 = 2 * m + 2 ∧ (ofFin x).1.1 = 2 * m + 6) ∨
      (x.1 = 2 * m + 3 ∧ (ofFin x).1.1 = 2 * m + 4) ∨
      (x.1 = 2 * m + 4 ∧ (ofFin x).1.1 = 2 * m + 5) := fun x ↦ by
    by_cases hx1 : x.1 ≤ 2 * m + 1
    · refine .inl ⟨hx1, ?_⟩; dsimp only [ofFin, mkV]; rw [dite_eq_left hx1]
    by_cases hx2 : x.1 = 2 * m + 2
    · refine .inr (.inl ⟨hx2, ?_⟩)
      dsimp only [ofFin, mkV]; rw [dite_eq_right hx1, ite_pos hx2]
    by_cases hx3 : x.1 = 2 * m + 3
    · refine .inr (.inr (.inl ⟨hx3, ?_⟩))
      dsimp only [ofFin, mkV]; rw [dite_eq_right hx1, ite_neg hx2, ite_pos hx3]
    · have hx4 : x.1 = 2 * m + 4 := by have := x.2; omega
      refine .inr (.inr (.inr ⟨hx4, ?_⟩))
      dsimp only [ofFin, mkV]; rw [dite_eq_right hx1, ite_neg hx2, ite_neg hx3]
  let vEquiv : CutCherryVerts N 1 0 ≃ Fin (2 * m + 5) :=
    { toFun := toFin, invFun := ofFin
      left_inv := fun v ↦ Subtype.ext (Fin.ext (by
        rcases hto_cases v with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
          rcases hof_cases (toFin v) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega))
      right_inv := fun w ↦ Fin.ext (by
        rcases hof_cases w with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
          rcases hto_cases (ofFin w) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega) }
  let eLeaf : Fin 3 ≃ Fin 3 :=
    { toFun := fun x ↦ if x = 0 then 1 else if x = 1 then 2 else 0
      invFun := fun y ↦ if y = 1 then 0 else if y = 2 then 1 else 2
      left_inv := fun x ↦ by fin_cases x <;> decide
      right_inv := fun y ↦ by fin_cases y <;> decide }
  have hleaf_val : ∀ y : Fin 3, (N.leaf y).1 = 2 * m + 4 + y.1 := fun y ↦ by
    change 2 * (m + 1) + 2 + y.1 = _; omega
  refine isOrchard_of_cut_iso hr eLeaf vEquiv (fun u v ↦ ?_) (fun x ↦ Fin.ext (by
      have he_val : ∀ y : Fin 3, ((ladderNetwork m hm).leaf (eLeaf y)).1 =
          2 * m + 2 + (eLeaf y).1 := fun _ ↦ rfl
      dsimp only [vEquiv, Equiv.coe_fn_mk]; rw [he_val]
      rcases hto_cases ⟨N.leaf x, cutCherry_leaf_mem N hr x⟩ with
        ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ <;>
        · rw [hleaf_val] at hl1; rw [hl2]
          fin_cases x <;> simp only [eLeaf, Equiv.coe_fn_mk] <;> simp at hl1 ⊢)) ho
  have hadj_lhs : (ladderNetwork m hm).digraph.Adj (vEquiv u) (vEquiv v) ↔
      (toFin v).1 ∈ ladderOutSet m (toFin u).1 := Iff.rfl
  have hadj_rhs : N.digraph.Adj u.1 v.1 ↔ v.1.1 ∈ ladderOutSet (m + 1) u.1.1 := Iff.rfl
  rw [hadj_lhs, hadj_rhs]
  dsimp only [N] at hin2 hpa_parent hpb_other
  simp only [hin2, exists_true_left, hpa_parent, hpb_other, Fin.ext_iff]
  have hv_leaf1 : ((ladderNetwork (m + 1) (by omega)).leaf 1).1 = 2 * m + 5 := by
    have h1 := hleaf_val 1; change (N.leaf 1).1 = 2 * m + 4 + (1 : Fin 3).1 at h1
    rw [Fin.val_one] at h1; exact h1
  have hv_leaf0 : ((ladderNetwork (m + 1) (by omega)).leaf 0).1 = 2 * m + 4 := by
    have h0 := hleaf_val 0; change (N.leaf 0).1 = 2 * m + 4 + (0 : Fin 3).1 at h0
    rw [Fin.val_zero] at h0; exact h0
  rw [hv_leaf1, hv_leaf0]
  have hto_v := hto_cases v
  have h_empty : ∀ {n k : ℕ}, 1 ≤ n → 2 * n + 2 ≤ k → ladderOutSet n k = ∅ :=
    fun {n k} hn hk ↦ by
      rw [ladderOutSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
        ite_neg (by omega), ite_neg (by omega)]
  rcases hv_cases u with hu | hu | hu | hu
  · by_cases hu_lt : u.1.1 < 2 * m - 1
    · obtain ⟨heq, hle⟩ := ladderOutSet_eq_of_lt hm hu_lt
      have htu : (toFin u).1 = u.1.1 := by dsimp only [toFin]; rw [dite_eq_left hu]
      rw [htu, heq]
      have hiff : (toFin v).1 ∈ ladderOutSet (m + 1) u.1.1 ↔
          v.1.1 ∈ ladderOutSet (m + 1) u.1.1 := by
        rcases hto_v with ⟨_, hv'⟩ | ⟨hv1, hv'⟩ | ⟨hv1, hv'⟩ | ⟨hv1, hv'⟩
        · rw [hv']
        all_goals
          have h1 : ¬ (toFin v).1 ∈ ladderOutSet (m + 1) u.1.1 := fun h ↦ by
            have := hle _ (heq.symm ▸ h); omega
          have h2 : ¬ v.1.1 ∈ ladderOutSet (m + 1) u.1.1 := fun h ↦ by
            have := hle _ (heq.symm ▸ h); omega
          exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
      rw [hiff]
      exact ⟨.inl, fun h ↦ by rcases h with h | ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h; omega; omega]⟩
    · have hu_cases : u.1.1 = 2 * m - 1 ∨ u.1.1 = 2 * m ∨ u.1.1 = 2 * m + 1 := by omega
      have htu : (toFin u).1 = u.1.1 := by dsimp only [toFin]; rw [dite_eq_left hu]
      rw [htu]
      rcases hu_cases with hu' | hu' | hu' <;> rw [hu']
      · have hL : ladderOutSet m (2 * m - 1) = {2 * m + 4} := by
          rw [ladderOutSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
            ite_neg (by omega), ite_pos (by omega), ite_neg (by omega), ite_pos (by omega)]
        have hR : ladderOutSet (m + 1) (2 * m - 1) = {2 * m + 2} := by
          rw [ladderOutSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
            ite_neg (by omega), ite_pos (by omega), ite_pos (by omega),
            show 2 * m - 1 + 3 = 2 * m + 2 from by omega]
        rw [hL, hR, Finset.mem_singleton, Finset.mem_singleton]
        rcases hto_v with ⟨_, hv'⟩ | ⟨_, hv'⟩ | ⟨_, hv'⟩ | ⟨_, hv'⟩ <;> rw [hv'] <;> omega
      · have hL : ladderOutSet m (2 * m) = {2 * m + 1, 2 * m + 3} := by
          rw [ladderOutSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
            ite_pos (by omega)]
        have hR : ladderOutSet (m + 1) (2 * m) = {2 * m + 1, 2 * m + 3} := by
          rw [ladderOutSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
            ite_pos (by omega)]
        rw [hL, hR, Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert,
          Finset.mem_singleton]
        rcases hto_v with ⟨_, hv'⟩ | ⟨_, hv'⟩ | ⟨_, hv'⟩ | ⟨_, hv'⟩ <;> rw [hv'] <;> omega
      · have hL : ladderOutSet m (2 * m + 1) = {2 * m + 2} := by
          rw [ladderOutSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
            ite_neg (by omega), ite_pos (by omega), ite_neg (by omega), ite_neg (by omega)]
        have hR : ladderOutSet (m + 1) (2 * m + 1) = {2 * m + 6} := by
          rw [ladderOutSet, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
            ite_neg (by omega), ite_pos (by omega), ite_neg (by omega), ite_pos (by omega),
            show 2 * (m + 1) + 4 = 2 * m + 6 from by omega]
        rw [hL, hR, Finset.mem_singleton, Finset.mem_singleton]
        rcases hto_v with ⟨_, hv'⟩ | ⟨_, hv'⟩ | ⟨_, hv'⟩ | ⟨_, hv'⟩ <;> rw [hv'] <;> omega
  · have htu : (toFin u).1 = 2 * m + 3 := by
      rcases hto_cases u with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    rw [htu, hu, h_empty (by omega) (by omega), h_empty (by omega) (by omega)]
    simp only [Finset.notMem_empty, false_or, false_iff]; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega
  · have htu : (toFin u).1 = 2 * m + 4 := by
      rcases hto_cases u with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    rw [htu, hu, h_empty (by omega) (by omega), h_empty (by omega) (by omega)]
    simp only [Finset.notMem_empty, false_or, false_iff]; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega
  · have htu : (toFin u).1 = 2 * m + 2 := by
      rcases hto_cases u with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
    rw [htu, hu, h_empty (by omega) (by omega), h_empty (by omega) (by omega)]
    simp only [Finset.notMem_empty, false_or, false_iff]; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega

/-- Every `ladderNetwork m hm` (`m ≥ 2`) is orchard (`orchard2.tex`, Fig. 4). -/
theorem ladderNetwork_isOrchard (m : ℕ) (hm : 2 ≤ m) : (ladderNetwork m hm).IsOrchard := by
  induction m, hm using Nat.le_induction with
  | base => exact ladderNetwork_base_isOrchard
  | succ m hm ih => exact ladderNetwork_succ_isOrchard hm ih

private lemma castFinNetwork_props {L n m : ℕ} (h : n = m)
    (N : PhylogeneticNetwork (Fin L) (Fin n)) :
    ((h ▸ N).IsBinary ↔ N.IsBinary) ∧ ((h ▸ N).IsStackFree ↔ N.IsStackFree) ∧
    ((h ▸ N).IsTreeChild ↔ N.IsTreeChild) ∧ ((h ▸ N).IsOrchard ↔ N.IsOrchard) ∧
    Nat.card {v : Fin m // (h ▸ N).IsReticulation v} =
      Nat.card {v : Fin n // N.IsReticulation v} := by
  subst h; exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, rfl⟩

private lemma unbounded_eq (k : ℕ) : 2 * (2 * k + 2) + 5 = 4 * k + 9 := by omega

/-- Explicit Fig. 4 (`unbounded.pdf`, `orchard2.tex:184-189`) family of binary stack-free
orchard networks on `Fin 3` leaves with `2 * k + 2` reticulations and `4 * k + 9` (`≥ 4 * k + 7`)
vertices for every `k : ℕ`. -/
def unboundedStackFreeOrchard (k : ℕ) : PhylogeneticNetwork (Fin 3) (Fin (4 * k + 9)) :=
  (unbounded_eq k) ▸ ladderNetwork (2 * k + 2) (by omega)

/-- Every `unboundedStackFreeOrchard k` has `2 * k + 2` reticulations. -/
theorem unboundedStackFreeOrchard_reticulation_card (k : ℕ) :
    Nat.card {v : Fin (4 * k + 9) // (unboundedStackFreeOrchard k).IsReticulation v} =
      2 * k + 2 :=
  (castFinNetwork_props (unbounded_eq k) _).2.2.2.2.trans
    (ladderNetwork_reticulation_card (2 * k + 2) (by omega))

/-- Every `unboundedStackFreeOrchard k` is binary. -/
theorem unboundedStackFreeOrchard_isBinary (k : ℕ) : (unboundedStackFreeOrchard k).IsBinary :=
  (castFinNetwork_props (unbounded_eq k) _).1.mpr
    (ladderNetwork_isBinary (2 * k + 2) (by omega))

/-- Every `unboundedStackFreeOrchard k` is stack-free. -/
theorem unboundedStackFreeOrchard_isStackFree (k : ℕ) :
    (unboundedStackFreeOrchard k).IsStackFree :=
  (castFinNetwork_props (unbounded_eq k) _).2.1.mpr
    (ladderNetwork_isStackFree (2 * k + 2) (by omega))

/-- No `unboundedStackFreeOrchard k` is tree-child. -/
theorem unboundedStackFreeOrchard_not_isTreeChild (k : ℕ) :
    ¬ (unboundedStackFreeOrchard k).IsTreeChild :=
  (castFinNetwork_props (unbounded_eq k) _).2.2.1.not.mpr
    (ladderNetwork_not_isTreeChild (2 * k + 2) (by omega))

/-- Every `unboundedStackFreeOrchard k` is orchard. -/
theorem unboundedStackFreeOrchard_isOrchard (k : ℕ) : (unboundedStackFreeOrchard k).IsOrchard :=
  (castFinNetwork_props (unbounded_eq k) _).2.2.2.1.mpr
    (ladderNetwork_isOrchard (2 * k + 2) (by omega))

/-- Arbitrarily large binary stack-free orchard networks on a fixed 3-leaf set
(`orchard2.tex:182`, Fig. 4): for any `m : ℕ`, there exists a binary stack-free orchard
network on `Fin 3` leaves that is not tree-child and has at least `m` vertices and at least
`m` reticulations. -/
theorem exists_binary_stackFree_orchard_three_leaves_unbounded (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (N : PhylogeneticNetwork (Fin 3) V),
      N.IsBinary ∧ N.IsStackFree ∧ N.IsOrchard ∧ ¬ N.IsTreeChild ∧
      m ≤ Fintype.card V ∧ m ≤ Nat.card {v : V // N.IsReticulation v} := by
  refine ⟨Fin (4 * m + 9), inferInstance, unboundedStackFreeOrchard m,
    unboundedStackFreeOrchard_isBinary m, unboundedStackFreeOrchard_isStackFree m,
    unboundedStackFreeOrchard_isOrchard m, unboundedStackFreeOrchard_not_isTreeChild m, ?_, ?_⟩
  · rw [Fintype.card_fin]; omega
  · rw [unboundedStackFreeOrchard_reticulation_card m]; omega

end UnboundedStackFreeOrchard

end

end Papers.arxiv_2012_00109
