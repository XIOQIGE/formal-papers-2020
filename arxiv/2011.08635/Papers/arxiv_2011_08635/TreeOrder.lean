module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Kim, "On $k$-rainbow domination in
   middle graphs", arXiv:2011.08635 (v1), https://arxiv.org/abs/2011.08635v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2011_08635.Defs

import PaperLib.Combinatorics.Caterpillar.Basic
import PaperLib.Combinatorics.InternalPartition.TreePartition
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Combinatorics.SimpleGraph.Metric
import Papers.arxiv_2011_08635.SpecialTrees

/-!
# Order Upper Bound for Middle 3-Rainbow Domination on Trees (`arXiv:2011.08635v1`, Section 2)

This module formalizes Theorem `thm:tree-order` of Kijung Kim's paper *"On $k$-rainbow domination
in middle graphs"* (`arXiv:2011.08635v1`), establishing that every finite tree $T$ of order
$n \ge 3$ satisfies $2 \gamma_{r3}^\star(T) \le 3 n$ (equivalently,
$\gamma_{r3}^\star(T) \le \lfloor 3n / 2 \rfloor$).

## Main declarations

- `Papers.arxiv_2011_08635.two_mul_middleRainbowDomNumber_le_three_mul_card_of_isTree`
- `Papers.arxiv_2011_08635.middleRainbowDomNumber_le_three_mul_card_div_two_of_isTree`

## Source correspondence

- `main.tex` (`arXiv:2011.08635v1`), Section 2, Theorem
  `thm:tree-order` (lines 335–406).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08635

open SimpleGraph Finset

section TreeOrderBound

/-! ### 1. Base Cases: Order Two, Stars, and Double Stars -/

private lemma eq_starGraph_of_isTree_card_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 2) (r : V) :
    T = starGraph r := by
  classical
  have huniv : ∀ {x y : V}, x ≠ y → ({x, y} : Finset V) = Finset.univ := fun {x y} hxy ↦
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, hcard, Finset.card_pair hxy])
  ext x y
  rw [starGraph_adj]
  refine ⟨fun hadj ↦ ⟨T.ne_of_adj hadj, ?_⟩, fun ⟨hne, hxy⟩ ↦ ?_⟩
  · have hr : r ∈ ({x, y} : Finset V) := by rw [huniv (T.ne_of_adj hadj)]; exact Finset.mem_univ r
    simpa [eq_comm] using hr
  · obtain ⟨p⟩ := hT.connected.preconnected x y
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ z _ hxz _ =>
      have hz : z ∈ ({x, y} : Finset V) := by rw [huniv hne]; exact Finset.mem_univ z
      rcases Finset.mem_insert.mp hz with rfl | hzy
      · exact absurd rfl (T.ne_of_adj hxz)
      · exact (Finset.mem_singleton.mp hzy) ▸ hxz

private lemma two_mul_le_of_card_eq_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (hcard : Fintype.card V = 2) :
    2 * middleRainbowDomNumber T 3 ≤ 3 * Fintype.card V := by
  have ⟨r⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have heq : T = starGraph r := eq_starGraph_of_isTree_card_two hT hcard r
  clear hT
  subst heq
  rw [middleRainbowDomNumber_starGraph r (by omega), hcard]

private lemma two_mul_le_of_ncard_isNonLeaf_eq_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (hV : 3 ≤ Fintype.card V)
    (hk : {u : V | T.IsNonLeaf u}.ncard = 1) :
    2 * middleRainbowDomNumber T 3 ≤ 3 * Fintype.card V := by
  obtain ⟨c, -, heq, -, -⟩ := hT.eq_starGraph_of_ncard_isNonLeaf_eq_one hk
  clear hT hk
  subst heq
  rw [middleRainbowDomNumber_starGraph c (by omega)]
  omega

private lemma leafNeighbors_nonempty_of_two_nonLeaves {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 3 ≤ Fintype.card V) {u₁ u₂ : V} (hu₁ : T.IsNonLeaf u₁)
    (hset : {u : V | T.IsNonLeaf u} = {u₁, u₂}) :
    1 ≤ (T.leafNeighbors u₁).ncard := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha, b, hb, hab⟩ := hu₁
  have hleaf : T.IsLeaf a ∨ T.IsLeaf b := by
    by_contra hnot
    push Not at hnot
    have ha_nl : a ∈ ({u₁, u₂} : Set V) :=
      hset ▸ (isNonLeaf_iff_not_isLeaf hT.connected).mpr hnot.1
    have hb_nl : b ∈ ({u₁, u₂} : Set V) :=
      hset ▸ (isNonLeaf_iff_not_isLeaf hT.connected).mpr hnot.2
    have ha_eq : a = u₂ := ha_nl.resolve_left (T.ne_of_adj ha).symm
    have hb_eq : b = u₂ := hb_nl.resolve_left (T.ne_of_adj hb).symm
    exact hab (ha_eq.trans hb_eq.symm)
  have hne : (T.leafNeighbors u₁).Nonempty :=
    hleaf.elim (fun hla ↦ ⟨a, ha, hla⟩) (fun hlb ↦ ⟨b, hb, hlb⟩)
  exact (Set.ncard_pos (Set.toFinite _)).mpr hne

private lemma two_mul_le_of_ncard_isNonLeaf_eq_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (hV : 3 ≤ Fintype.card V)
    (hk : {u : V | T.IsNonLeaf u}.ncard = 2) :
    2 * middleRainbowDomNumber T 3 ≤ 3 * Fintype.card V := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₁, u₂, hne, hu₁, hu₂, hsum, ⟨e⟩⟩ :=
    hT.exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two hk
  have hpair_sub : ({u₁, u₂} : Set V) ⊆ {u : V | T.IsNonLeaf u} := by
    intro x hx
    rcases hx with rfl | rfl <;> assumption
  have hset : {u : V | T.IsNonLeaf u} = {u₁, u₂} :=
    (Set.eq_of_subset_of_ncard_le hpair_sub
      (by rw [hk, Set.ncard_pair hne]) (Set.toFinite _)).symm
  have hp : 1 ≤ (T.leafNeighbors u₁).ncard :=
    leafNeighbors_nonempty_of_two_nonLeaves hT hV hu₁ hset
  have hq : 1 ≤ (T.leafNeighbors u₂).ncard :=
    leafNeighbors_nonempty_of_two_nonLeaves hT hV hu₂ (by rw [Set.pair_comm]; exact hset)
  have hcompl : T.leafSetᶜ = {u : V | T.IsNonLeaf u} :=
    Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hT.connected).symm
  have htot : (T.leafNeighbors u₁).ncard + (T.leafNeighbors u₂).ncard + 2 = Fintype.card V := by
    have hcard_compl := Set.ncard_add_ncard_compl T.leafSet
    rw [hcompl, hk, ← hsum, Nat.card_eq_fintype_card] at hcard_compl
    exact hcard_compl
  rw [Iso.middleRainbowDomNumber_eq e 3, middleRainbowDomNumber_doubleStar hp hq]
  omega

/-! ### 2. Induced Subtree Ancestry and Deepest Non-Leaf Cluster -/

private lemma isAncestor_induce_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {s : Set V} (hS : (T.induce s).IsTree) {o₀ u₀ v₀ : s} :
    hS.IsAncestor o₀ u₀ v₀ ↔ hT.IsAncestor o₀.1 u₀.1 v₀.1 := by
  let p := hS.uniquePath o₀ v₀
  have hq_path : (p.map (Embedding.induce s).toHom).IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact (hS.uniquePath_isPath o₀ v₀).support_nodup.map Subtype.val_injective
  have hq_eq : p.map (Embedding.induce s).toHom = hT.uniquePath o₀.1 v₀.1 :=
    hT.uniquePath_eq_of_isPath hq_path
  have hsupp : p.support.map Subtype.val = (hT.uniquePath o₀.1 v₀.1).support :=
    (Walk.support_map (Embedding.induce s).toHom p).symm.trans (congrArg Walk.support hq_eq)
  rw [hS.isAncestor_def, hT.isAncestor_def, ← hsupp]
  exact (List.mem_map_of_injective Subtype.val_injective).symm

private lemma isChild_induce_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {s : Set V} (hS : (T.induce s).IsTree) {o₀ u₀ v₀ : s} :
    hS.IsChild o₀ u₀ v₀ ↔ hT.IsChild o₀.1 u₀.1 v₀.1 := by
  rw [hS.isChild_def, hT.isChild_def, induce_adj, isAncestor_induce_iff hT hS]

private lemma exists_nonLeaf_cluster {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 3 ≤ Fintype.card V) (hk : 3 ≤ {u : V | T.IsNonLeaf u}.ncard) :
    ∃ o w c₀ : V,
      T.IsNonLeaf o ∧ T.IsNonLeaf w ∧ (hT.IsChild o w c₀ ∧ T.IsNonLeaf c₀) ∧
      ∀ c, hT.IsChild o w c → T.IsNonLeaf c → ∀ y, hT.IsChild o c y → T.IsLeaf y := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcard3 : 3 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  have hcompl_eq : (T.leafSetᶜ : Set V) = {u : V | T.IsNonLeaf u} :=
    Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hT.connected).symm
  have hS : (T.induce T.leafSetᶜ).IsTree := hT.isTree_induce_compl_leafSet hcard3
  have hcardS : 3 ≤ Fintype.card ↥T.leafSetᶜ := by
    have hn : (T.leafSetᶜ : Set V).ncard = Fintype.card ↥T.leafSetᶜ := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [← hn, hcompl_eq]
    exact hk
  have : Nonempty ↥T.leafSetᶜ := Fintype.card_pos_iff.mp (by omega)
  let o₀ : ↥T.leafSetᶜ := this.some
  obtain ⟨y₀, -, hy₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun y : ↥T.leafSetᶜ ↦ (T.induce T.leafSetᶜ).dist o₀ y)
      Finset.univ_nonempty
  have hy₀_ne : y₀ ≠ o₀ := by
    intro heq
    have hd0 : (T.induce T.leafSetᶜ).dist o₀ y₀ = 0 := by simp [heq]
    have hall : ∀ y : ↥T.leafSetᶜ, y = o₀ := fun y ↦ by
      have hle := hy₀_max y (Finset.mem_univ y)
      rw [hd0, Nat.le_zero] at hle
      exact (hS.connected.dist_eq_zero_iff.mp hle).symm
    have hsub : Subsingleton ↥T.leafSetᶜ :=
      ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  let w₀ : ↥T.leafSetᶜ := hS.treeParent o₀ y₀
  have hw₀_child : hS.IsChild o₀ w₀ y₀ := hS.isChild_treeParent hy₀_ne
  have hw₀_len : (T.induce T.leafSetᶜ).dist o₀ w₀ + 1 = (T.induce T.leafSetᶜ).dist o₀ y₀ := by
    simpa [vertexLength_def] using hS.vertexLength_treeParent_add_one hy₀_ne
  refine ⟨o₀.1, w₀.1, y₀.1, (isNonLeaf_iff_not_isLeaf hT.connected).mpr o₀.2,
    (isNonLeaf_iff_not_isLeaf hT.connected).mpr w₀.2,
    ⟨(isChild_induce_iff hT hS).mp hw₀_child,
      (isNonLeaf_iff_not_isLeaf hT.connected).mpr y₀.2⟩, ?_⟩
  intro c hcw hc_nl y hcy
  by_contra hy_not_leaf
  let c' : ↥T.leafSetᶜ := ⟨c, hc_nl.not_isLeaf⟩
  let y' : ↥T.leafSetᶜ := ⟨y, hy_not_leaf⟩
  have hcw' : hS.IsChild o₀ w₀ c' := (isChild_induce_iff hT hS).mpr hcw
  have hcy' : hS.IsChild o₀ c' y' := (isChild_induce_iff hT hS).mpr hcy
  have hlen_c : (T.induce T.leafSetᶜ).dist o₀ c' = (T.induce T.leafSetᶜ).dist o₀ w₀ + 1 := by
    simpa [vertexLength_def] using hcw'.vertexLength_eq
  have hlen_y : (T.induce T.leafSetᶜ).dist o₀ y' = (T.induce T.leafSetᶜ).dist o₀ c' + 1 := by
    simpa [vertexLength_def] using hcy'.vertexLength_eq
  have hmax_y := hy₀_max y' (Finset.mem_univ y')
  omega

/-! ### 3. Structural Properties of the Cluster Sector -/

private lemma not_isChild_of_isChild_of_isLeaf {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {o p x z : V} (hpx : hT.IsChild o p x) (hx : T.IsLeaf x) :
    ¬ hT.IsChild o x z := fun hxz ↦ by
  have hpz : p ≠ z := fun heq ↦ by
    have h1 := hpx.vertexLength_eq; have h2 := hxz.vertexLength_eq; subst heq; omega
  exact hpz (hx.eq_of_adj hpx.adj.symm hxz.adj)

private lemma exists_child_of_isChild_of_isNonLeaf {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {o w c : V} (hwc : hT.IsChild o w c) (hc : T.IsNonLeaf c) :
    ∃ y, hT.IsChild o c y := by
  obtain ⟨a, ha, b, hb, hab⟩ := hc
  obtain ⟨y, hcy, hyw⟩ : ∃ y, T.Adj c y ∧ y ≠ w :=
    (Classical.em (a = w)).elim (fun haw ↦ ⟨b, hb, haw ▸ hab.symm⟩) fun haw ↦ ⟨a, ha, haw⟩
  exact ((hT.adj_iff_isChild_or_isChild (o := o)).mp hcy).elim (fun h ↦ ⟨y, h⟩)
    fun hpar ↦ absurd (hpar.unique_parent hwc) hyw

private lemma parent_in_cluster_of_isChild_sector {V : Type*} [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) {o w a b : V}
    (hleaf_grand : ∀ c, hT.IsChild o w c → T.IsNonLeaf c → ∀ y, hT.IsChild o c y → T.IsLeaf y)
    (ha : a ∈ hT.sector o w) (hab : hT.IsChild o a b) :
    a = w ∨ (hT.IsChild o w a ∧ T.IsNonLeaf a) := by
  by_cases haw : a = w
  · exact Or.inl haw
  · obtain ⟨x, ⟨hwx, hax⟩, -⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp ⟨ha, haw⟩
    have hx_nl : T.IsNonLeaf x := (isNonLeaf_iff_not_isLeaf hT.connected).mpr fun hx_leaf ↦ by
      by_cases hax_eq : a = x
      · exact not_isChild_of_isChild_of_isLeaf hT hwx hx_leaf (hax_eq ▸ hab)
      · obtain ⟨y, ⟨hxy, -⟩, -⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hax, hax_eq⟩
        exact not_isChild_of_isChild_of_isLeaf hT hwx hx_leaf hxy
    by_cases hax_eq : a = x
    · exact Or.inr (hax_eq ▸ ⟨hwx, hx_nl⟩)
    · exfalso
      obtain ⟨y, ⟨hxy, hay⟩, -⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hax, hax_eq⟩
      have hy_leaf : T.IsLeaf y := hleaf_grand x hwx hx_nl y hxy
      by_cases hay_eq : a = y
      · exact not_isChild_of_isChild_of_isLeaf hT hxy hy_leaf (hay_eq ▸ hab)
      · obtain ⟨z, ⟨hyz, -⟩, -⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hay, hay_eq⟩
        exact not_isChild_of_isChild_of_isLeaf hT hxy hy_leaf hyz

private lemma eq_of_adj_mem_sector_notMem {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {o w a b : V} (hab : T.Adj a b)
    (ha : a ∈ hT.sector o w) (hb : b ∉ hT.sector o w) :
    a = w := by
  rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hab with hchild | hpar
  · exact absurd (hT.isAncestor_trans ha hchild.isAncestor) hb
  · have hanc := (hT.isAncestor_iff_eq_or_isAncestor_treeParent hpar.ne_root).mp ha
    rw [hT.isAncestor_treeParent_of_isChild hpar] at hanc
    exact hanc.elim Eq.symm fun hwb ↦ absurd hwb hb

private lemma two_le_card_compl_sector_and_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {o w : V} (ho : T.IsNonLeaf o) (hw_ne : w ≠ o)
    [Fintype ↥(hT.sector o w)ᶜ] :
    2 ≤ Fintype.card ↥(hT.sector o w)ᶜ ∧ Fintype.card ↥(hT.sector o w)ᶜ < Fintype.card V := by
  have ho_mem : o ∈ (hT.sector o w)ᶜ := by
    simp [IsTree.mem_sector_iff, hT.isAncestor_root_iff, hw_ne]
  obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := ho
  obtain ⟨z, hoz, hzw⟩ : ∃ z, T.Adj o z ∧ z ≠ w :=
    (Classical.em (z₁ = w)).elim (fun h1 ↦ ⟨z₂, hz₂, h1 ▸ hz12.symm⟩) fun h1 ↦ ⟨z₁, hz₁, h1⟩
  have hz_mem : z ∈ (hT.sector o w)ᶜ := by
    intro hz_sec
    have heq := eq_of_adj_mem_sector_notMem hT hoz.symm hz_sec ho_mem
    exact hzw heq
  have hoz_ne : (⟨o, ho_mem⟩ : ↥(hT.sector o w)ᶜ) ≠ ⟨z, hz_mem⟩ :=
    fun h ↦ T.ne_of_adj hoz (congrArg Subtype.val h)
  have h2 : 2 ≤ Fintype.card ↥(hT.sector o w)ᶜ :=
    Fintype.one_lt_card_iff.mpr ⟨⟨o, ho_mem⟩, ⟨z, hz_mem⟩, hoz_ne⟩
  have hlt : Fintype.card ↥(hT.sector o w)ᶜ < Fintype.card V :=
    Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective fun hsurj ↦ by
      obtain ⟨⟨x, hx⟩, hxw⟩ := hsurj w
      exact hx (hxw ▸ hT.self_mem_sector o w)
  exact ⟨h2, hlt⟩

/-! ### 4. Cluster Extension of a Middle 3-Rainbow Dominating Function -/

private def mapInduceEdge {V : Type*} {G : SimpleGraph V} (s : Set V)
    (e' : (G.induce s).edgeSet) : G.edgeSet :=
  ⟨(e' : Sym2 s).map Subtype.val, by
    rcases e' with ⟨q, hq⟩
    induction q using Sym2.ind with | _ a b =>
    simpa using hq⟩

private lemma mapInduceEdge_injective {V : Type*} {G : SimpleGraph V} (s : Set V) :
    Function.Injective (mapInduceEdge (G := G) s) := by
  rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ heq
  exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq))

private lemma mem_mapInduceEdge_sym2 {V : Type*} {G : SimpleGraph V} {s : Set V}
    (e' : (G.induce s).edgeSet) (v : s) :
    v ∈ (e' : Sym2 s) ↔ v.1 ∈ (mapInduceEdge s e' : Sym2 V) := by
  rcases e' with ⟨q, hq⟩
  induction q using Sym2.ind with | _ a b =>
  simp [mapInduceEdge, Subtype.ext_iff]

private lemma exists_mapInduceEdge_of_forall_mem {V : Type*} {G : SimpleGraph V} {s : Set V}
    (e : G.edgeSet) (he : ∀ x ∈ (e : Sym2 V), x ∈ s) :
    ∃ e' : (G.induce s).edgeSet, mapInduceEdge s e' = e := by
  rcases e with ⟨q, hq⟩
  induction q using Sym2.ind with | _ a b =>
  have ha : a ∈ s := he a (Sym2.mem_mk_left a b)
  have hb : b ∈ s := he b (Sym2.mem_mk_right a b)
  refine ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩, ?_⟩
  · simpa using hq
  · simp [mapInduceEdge]

private lemma cluster_extension_bound {V : Type*} [Fintype V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (hV : 3 ≤ Fintype.card V)
    {o w c₀ : V} (hwc₀ : hT.IsChild o w c₀) (hc₀_nl : T.IsNonLeaf c₀)
    (hleaf_grand : ∀ c, hT.IsChild o w c → T.IsNonLeaf c → ∀ y, hT.IsChild o c y → T.IsLeaf y)
    [Fintype ↥(hT.sector o w)ᶜ] [Fintype (T.induce (hT.sector o w)ᶜ).edgeSet]
    {f₀ : ↥(hT.sector o w)ᶜ ⊕ (T.induce (hT.sector o w)ᶜ).edgeSet → Finset (Fin 3)}
    (hf₀ : IsMiddleRainbowDomFun (T.induce (hT.sector o w)ᶜ) 3 f₀) :
    ∃ g : V ⊕ T.edgeSet → Finset (Fin 3),
      IsMiddleRainbowDomFun T 3 g ∧
      2 * middleRainbowDomWeight g ≤
        2 * middleRainbowDomWeight f₀ + 3 * (hT.sector o w).ncard := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let R : Set V := hT.sector o w
  let R_finset : Finset V := Finset.univ.filter fun v : V ↦ v ∈ R
  have hR_card : R_finset.card = R.ncard := by
    have hcoe : (R_finset : Set V) = R := by ext v; simp [R_finset]
    rw [← hcoe, Set.ncard_coe_finset]
  let C_nl : Finset V := Finset.univ.filter fun c : V ↦ hT.IsChild o w c ∧ T.IsNonLeaf c
  have hc₀_mem : c₀ ∈ C_nl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc₀, hc₀_nl⟩
  have hm_pos : 1 ≤ C_nl.card := Finset.card_pos.mpr ⟨c₀, hc₀_mem⟩
  have hex_y : ∀ c : V, c ∈ C_nl → ∃ y, hT.IsChild o c y := fun c hc ↦
    exists_child_of_isChild_of_isNonLeaf hT (Finset.mem_filter.mp hc).2.1
      (Finset.mem_filter.mp hc).2.2
  let yChoice : (c : V) → c ∈ C_nl → V := fun c hc ↦ (hex_y c hc).choose
  have hyChoice_child : ∀ (c : V) (hc : c ∈ C_nl), hT.IsChild o c (yChoice c hc) :=
    fun c hc ↦ (hex_y c hc).choose_spec
  have hlen_c : ∀ c ∈ C_nl, T.vertexLength o c = T.vertexLength o w + 1 :=
    fun c hc ↦ (Finset.mem_filter.mp hc).2.1.vertexLength_eq
  have hlen_y : ∀ (c : V) (hc : c ∈ C_nl),
      T.vertexLength o (yChoice c hc) = T.vertexLength o w + 2 := fun c hc ↦ by
    rw [(hyChoice_child c hc).vertexLength_eq, hlen_c c hc]
  let Y_other : Finset V :=
    (C_nl.erase c₀).attach.image fun c ↦
      yChoice c.1 (Finset.mem_of_mem_erase c.2)
  have hY_card : Y_other.card = C_nl.card - 1 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_erase_of_mem hc₀_mem]
    · intro a b hab
      dsimp only at hab
      have ha_ch := hyChoice_child a.1 (Finset.mem_of_mem_erase a.2)
      have hb_ch := hyChoice_child b.1 (Finset.mem_of_mem_erase b.2)
      rw [hab] at ha_ch
      exact Subtype.ext (ha_ch.unique_parent hb_ch)
  let Z_verts : Finset V := insert w (C_nl ∪ Y_other)
  have hw_notMem_C : w ∉ C_nl := fun hw ↦ by
    have := hlen_c w hw; omega
  have hw_notMem_Y : w ∉ Y_other := by
    intro hw
    obtain ⟨c, -, hcw⟩ := Finset.mem_image.mp hw
    have := hlen_y c.1 (Finset.mem_of_mem_erase c.2)
    rw [hcw] at this; omega
  have hdisj_CY : Disjoint C_nl Y_other := by
    rw [Finset.disjoint_left]
    intro x hxC hxY
    obtain ⟨c, -, hcx⟩ := Finset.mem_image.mp hxY
    have h1 := hlen_c x hxC
    have h2 := hlen_y c.1 (Finset.mem_of_mem_erase c.2)
    rw [hcx] at h2; omega
  have hZ_card : Z_verts.card = 2 * C_nl.card := by
    have hw_not : w ∉ C_nl ∪ Y_other := by simp [hw_notMem_C, hw_notMem_Y]
    rw [Finset.card_insert_of_notMem hw_not, Finset.card_union_of_disjoint hdisj_CY, hY_card]
    omega
  have hZ_sub_R : Z_verts ⊆ R_finset := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hx with hxw | hx_uy
    · rw [hxw]; exact hT.self_mem_sector o w
    · rcases Finset.mem_union.mp hx_uy with hxC | hxY
      · exact (Finset.mem_filter.mp hxC).2.1.isAncestor
      · obtain ⟨c, -, hcx⟩ := Finset.mem_image.mp hxY
        rw [← hcx]
        have hc_mem := Finset.mem_of_mem_erase c.2
        exact hT.isAncestor_trans (Finset.mem_filter.mp hc_mem).2.1.isAncestor
          (hyChoice_child c.1 hc_mem).isAncestor
  have h2m_le_R : 2 * C_nl.card ≤ R_finset.card := hZ_card ▸ Finset.card_le_card hZ_sub_R
  let e_wc₀ : T.edgeSet := ⟨s(w, c₀), hwc₀.adj⟩
  let heavyEdge : {c : V // c ∈ C_nl} → T.edgeSet := fun c ↦
    if c.1 = c₀ then e_wc₀ else ⟨s(c.1, yChoice c.1 c.2), (hyChoice_child c.1 c.2).adj⟩
  have hw_not_in_other : ∀ (c : {c : V // c ∈ C_nl}), c.1 ≠ c₀ →
      w ∉ (heavyEdge c : Sym2 V) := fun c hc hw_in ↦ by
    simp only [heavyEdge, hc, ↓reduceIte, Sym2.mem_iff] at hw_in
    rcases hw_in with hwc | hwy
    · have h := hlen_c c.1 c.2; rw [← hwc] at h; omega
    · have h := hlen_y c.1 c.2; rw [← hwy] at h; omega
  have hheavy_inj : Function.Injective heavyEdge := by
    intro c₁ c₂ heq
    by_cases h1 : c₁.1 = c₀ <;> by_cases h2 : c₂.1 = c₀
    · exact Subtype.ext (h1.trans h2.symm)
    · exfalso
      have hw_in : w ∈ (heavyEdge c₁ : Sym2 V) := by simp [heavyEdge, h1, e_wc₀]
      exact hw_not_in_other c₂ h2 (heq ▸ hw_in)
    · exfalso
      have hw_in : w ∈ (heavyEdge c₂ : Sym2 V) := by simp [heavyEdge, h2, e_wc₀]
      exact hw_not_in_other c₁ h1 (heq.symm ▸ hw_in)
    · simp only [heavyEdge, h1, h2, ↓reduceIte, Subtype.ext_iff] at heq
      have hc₁_in : c₁.1 ∈ s(c₂.1, yChoice c₂.1 c₂.2) := heq ▸ Sym2.mem_mk_left c₁.1 _
      rcases Sym2.mem_iff.mp hc₁_in with hc12 | hcy₂
      · exact Subtype.ext hc12
      · exfalso
        have hl1 := hlen_c c₁.1 c₁.2
        have hl2 := hlen_y c₂.1 c₂.2
        rw [hcy₂] at hl1; omega
  let H_edges : Finset T.edgeSet := Finset.univ.image heavyEdge
  have hheavy_mem : ∀ (c : V) (hc : c ∈ C_nl), heavyEdge ⟨c, hc⟩ ∈ H_edges :=
    fun c hc ↦ Finset.mem_image_of_mem heavyEdge (Finset.mem_univ (⟨c, hc⟩ : ↥C_nl))
  have hH_card : H_edges.card = C_nl.card := by
    rw [Finset.card_image_of_injective _ hheavy_inj, Finset.card_univ, Fintype.card_coe]
  have hwc₀_in_H : e_wc₀ ∈ H_edges := by
    simpa [heavyEdge] using hheavy_mem c₀ hc₀_mem
  have hhub_mem_H : ∀ x : V, (x = w ∨ x ∈ C_nl) → ∃ e' ∈ H_edges, x ∈ (e' : Sym2 V) := by
    rintro x (hxw | hxC)
    · rw [hxw]; exact ⟨e_wc₀, hwc₀_in_H, Sym2.mem_mk_left w c₀⟩
    · by_cases hxc₀ : x = c₀
      · rw [hxc₀]; exact ⟨e_wc₀, hwc₀_in_H, Sym2.mem_mk_right w c₀⟩
      · exact ⟨heavyEdge ⟨x, hxC⟩, hheavy_mem x hxC, by simp [heavyEdge, hxc₀]⟩
  have hH_in_R : ∀ e ∈ H_edges, ∀ x ∈ (e : Sym2 V), x ∈ R := by
    intro e he x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp he
    by_cases hc : c.1 = c₀
    · simp only [heavyEdge, hc, ↓reduceIte, e_wc₀, Sym2.mem_iff] at hx
      rcases hx with hxw | hxc₀
      · rw [hxw]; exact hT.self_mem_sector o w
      · rw [hxc₀]; exact hwc₀.isAncestor
    · simp only [heavyEdge, hc, ↓reduceIte, Sym2.mem_iff] at hx
      rcases hx with hxc | hxy
      · rw [hxc]; exact (Finset.mem_filter.mp c.2).2.1.isAncestor
      · rw [hxy]
        exact hT.isAncestor_trans (Finset.mem_filter.mp c.2).2.1.isAncestor
          (hyChoice_child c.1 c.2).isAncestor
  let complEdges : Finset T.edgeSet := Finset.univ.image (mapInduceEdge (hT.sector o w)ᶜ)
  have hdisj_edges : Disjoint complEdges H_edges := by
    rw [Finset.disjoint_left]
    intro e heC heH
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp heC
    rcases e' with ⟨q, hq⟩
    induction q using Sym2.ind with | _ a b =>
    exact a.2 (hH_in_R _ heH a.1 (by simp [mapInduceEdge]))
  let g : V ⊕ T.edgeSet → Finset (Fin 3) := fun
    | Sum.inl v => if hv : v ∈ R then (if v ∈ Z_verts then ∅ else {0}) else f₀ (Sum.inl ⟨v, hv⟩)
    | Sum.inr e =>
        if he : e ∈ complEdges then f₀ (Sum.inr (Finset.mem_image.mp he).choose)
        else if e ∈ H_edges then Finset.univ else ∅
  have hg_mapEdge : ∀ e' : (T.induce (hT.sector o w)ᶜ).edgeSet,
      g (Sum.inr (mapInduceEdge (hT.sector o w)ᶜ e')) = f₀ (Sum.inr e') := fun e' ↦ by
    have he : mapInduceEdge (hT.sector o w)ᶜ e' ∈ complEdges :=
      Finset.mem_image_of_mem _ (Finset.mem_univ e')
    have hch : (Finset.mem_image.mp he).choose = e' :=
      mapInduceEdge_injective (hT.sector o w)ᶜ (Finset.mem_image.mp he).choose_spec.2
    simp only [g, he, ↓reduceDIte, hch]
  have hg_H : ∀ e ∈ H_edges, g (Sum.inr e) = Finset.univ := fun e heH ↦ by
    have heC : e ∉ complEdges := Finset.disjoint_right.mp hdisj_edges heH
    simp [g, heC, heH]
  refine ⟨g, ?_, ?_⟩
  · rw [isMiddleRainbowDomFun_iff]
    have hf₀_dom := (isMiddleRainbowDomFun_iff _ _ _).mp hf₀
    refine ⟨fun v hv_emp col ↦ ?_, fun e he_emp col ↦ ?_⟩
    · by_cases hv : v ∈ R
      · have hvZ : v ∈ Z_verts := by by_contra hnotZ; simp [g, hv, hnotZ] at hv_emp
        rcases Finset.mem_insert.mp hvZ with hvw | hv_uy
        · obtain ⟨e', he'H, hve'⟩ := hhub_mem_H v (Or.inl hvw)
          exact ⟨e', hve', by simp [hg_H e' he'H]⟩
        · rcases Finset.mem_union.mp hv_uy with hvC | hvY
          · obtain ⟨e', he'H, hve'⟩ := hhub_mem_H v (Or.inr hvC)
            exact ⟨e', hve', by simp [hg_H e' he'H]⟩
          · obtain ⟨c, -, hcv⟩ := Finset.mem_image.mp hvY
            rw [← hcv]
            have hc_mem := Finset.mem_of_mem_erase c.2
            have hc_ne : c.1 ≠ c₀ := (Finset.mem_erase.mp c.2).1
            exact ⟨heavyEdge ⟨c.1, hc_mem⟩, by simp [heavyEdge, hc_ne],
              by simp [hg_H _ (hheavy_mem c.1 hc_mem)]⟩
      · simp only [g, hv, ↓reduceDIte] at hv_emp
        obtain ⟨e', hve', hcol⟩ := hf₀_dom.1 ⟨v, hv⟩ hv_emp col
        exact ⟨mapInduceEdge (hT.sector o w)ᶜ e',
          (mem_mapInduceEdge_sym2 e' ⟨v, hv⟩).mp hve', (hg_mapEdge e').symm ▸ hcol⟩
    · by_cases heC : e ∈ complEdges
      · obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp heC
        rw [hg_mapEdge e'] at he_emp
        rcases hf₀_dom.2 e' he_emp col with
          ⟨v', hv'e, hcol⟩ | ⟨e₂', hne', ⟨v', hv'1, hv'2⟩, hcol⟩
        · refine Or.inl ⟨v'.1, (mem_mapInduceEdge_sym2 e' v').mp hv'e, ?_⟩
          have hv'R : v'.1 ∉ R := v'.2
          simp [g, hv'R, hcol]
        · exact Or.inr ⟨mapInduceEdge (hT.sector o w)ᶜ e₂',
            fun h ↦ hne' (mapInduceEdge_injective (hT.sector o w)ᶜ h),
            ⟨v'.1, (mem_mapInduceEdge_sym2 e' v').mp hv'1,
              (mem_mapInduceEdge_sym2 e₂' v').mp hv'2⟩, (hg_mapEdge e₂').symm ▸ hcol⟩
      · have he_not_H : e ∉ H_edges := fun heH ↦
          Finset.univ_nonempty.ne_empty ((hg_H e heH).symm.trans he_emp)
        rcases e with ⟨q, hq⟩
        induction q using Sym2.ind with | _ a b =>
        let e : T.edgeSet := ⟨s(a, b), hq⟩
        change e ∉ complEdges at heC
        change e ∉ H_edges at he_not_H
        have hex_hub : ∃ x ∈ s(a, b), x = w ∨ x ∈ C_nl := by
          by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
          · rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hq with hch | hch
            · exact ⟨a, Sym2.mem_mk_left a b,
                (parent_in_cluster_of_isChild_sector hT hleaf_grand ha hch).imp id fun h ↦
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
            · exact ⟨b, Sym2.mem_mk_right a b,
                (parent_in_cluster_of_isChild_sector hT hleaf_grand hb hch).imp id fun h ↦
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          · exact ⟨a, Sym2.mem_mk_left a b, Or.inl (eq_of_adj_mem_sector_notMem hT hq ha hb)⟩
          · exact ⟨b, Sym2.mem_mk_right a b,
              Or.inl (eq_of_adj_mem_sector_notMem hT hq.symm hb ha)⟩
          · exfalso
            obtain ⟨e', he'⟩ := exists_mapInduceEdge_of_forall_mem (s := (hT.sector o w)ᶜ) e
              fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
            exact heC (he' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ e'))
        obtain ⟨x, hxe, hx_hub⟩ := hex_hub
        obtain ⟨e', he'H, hxe'⟩ := hhub_mem_H x hx_hub
        have hne_e : e' ≠ e := fun h ↦ he_not_H (h ▸ he'H)
        exact Or.inr ⟨e', hne_e, ⟨x, hxe, hxe'⟩, by simp [hg_H e' he'H]⟩
  · rw [middleRainbowDomWeight_eq_add, middleRainbowDomWeight_eq_add]
    have hv_split : ∑ v : V, (g (Sum.inl v)).card =
        (∑ v ∈ R_finset, (g (Sum.inl v)).card) +
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∉ R), (g (Sum.inl v)).card := by
      simpa [R_finset] using (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : V ↦ v ∈ R) (fun v ↦ (g (Sum.inl v)).card)).symm
    have hv_in_R : ∑ v ∈ R_finset, (g (Sum.inl v)).card = R_finset.card - 2 * C_nl.card := by
      calc
        ∑ v ∈ R_finset, (g (Sum.inl v)).card
            = ∑ v ∈ R_finset, (if v ∉ Z_verts then 1 else 0) :=
                Finset.sum_congr rfl fun v hv ↦ by
                  have hvR : v ∈ R := (Finset.mem_filter.mp hv).2
                  by_cases hvZ : v ∈ Z_verts <;> simp [g, hvR, hvZ]
        _ = (R_finset.filter fun v ↦ v ∉ Z_verts).card := (Finset.card_filter _ _).symm
        _ = (R_finset \ Z_verts).card := by congr 1; ext v; simp [Finset.mem_sdiff]
        _ = R_finset.card - 2 * C_nl.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hZ_sub_R, hZ_card]
    have hv_out_R : ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∉ R), (g (Sum.inl v)).card =
        ∑ v : ↥(hT.sector o w)ᶜ, (f₀ (Sum.inl v)).card := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun v : V ↦ v ∉ R)]
      let eqvV : ↥(hT.sector o w)ᶜ ≃ {v : V // v ∈ Finset.univ.filter fun v : V ↦ v ∉ R} :=
        ⟨fun v ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩,
          fun v ↦ ⟨v.1, (Finset.mem_filter.mp v.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      refine (Fintype.sum_equiv eqvV (fun v ↦ (f₀ (Sum.inl v)).card)
        (fun v ↦ (g (Sum.inl v.1)).card) fun v ↦ ?_).symm
      have hvR : v.1 ∉ R := v.2; simp [eqvV, g, hvR]
    have he_split : ∑ e : T.edgeSet, (g (Sum.inr e)).card =
        (∑ e ∈ complEdges, (g (Sum.inr e)).card) +
          ∑ e ∈ Finset.univ.filter (fun e : T.edgeSet ↦ e ∉ complEdges),
            (g (Sum.inr e)).card := by
      have hflt : Finset.univ.filter (fun e : T.edgeSet ↦ e ∈ complEdges) = complEdges := by
        ext e; simp
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : T.edgeSet ↦ e ∈ complEdges)
        (fun e ↦ (g (Sum.inr e)).card), hflt]
    have he_compl : ∑ e ∈ complEdges, (g (Sum.inr e)).card =
        ∑ e' : (T.induce (hT.sector o w)ᶜ).edgeSet, (f₀ (Sum.inr e')).card := by
      dsimp only [complEdges]
      rw [Finset.sum_image fun a _ b _ h ↦ mapInduceEdge_injective (hT.sector o w)ᶜ h]
      exact Finset.sum_congr rfl fun e' _ ↦ congrArg Finset.card (hg_mapEdge e')
    have he_rest : ∑ e ∈ Finset.univ.filter (fun e : T.edgeSet ↦ e ∉ complEdges),
        (g (Sum.inr e)).card = 3 * C_nl.card := by
      have hH_sub : H_edges ⊆ Finset.univ.filter (fun e : T.edgeSet ↦ e ∉ complEdges) :=
        fun e heH ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj_edges heH⟩
      calc
        ∑ e ∈ Finset.univ.filter (fun e : T.edgeSet ↦ e ∉ complEdges), (g (Sum.inr e)).card
            = ∑ e ∈ Finset.univ.filter (fun e : T.edgeSet ↦ e ∉ complEdges),
                (if e ∈ H_edges then 3 else 0) :=
                Finset.sum_congr rfl fun e he ↦ by
                  have heC : e ∉ complEdges := (Finset.mem_filter.mp he).2
                  by_cases heH : e ∈ H_edges <;> simp [g, heC, heH]
        _ = ∑ _e ∈ H_edges, 3 := by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hH_sub]
        _ = 3 * C_nl.card := by rw [Finset.sum_const, smul_eq_mul, hH_card, mul_comm]
    rw [hv_split, hv_in_R, hv_out_R, he_split, he_compl, he_rest]
    dsimp only [R] at hR_card ⊢
    omega

/-! ### 5. Strong Induction on Tree Order and Main Theorem -/

private theorem two_mul_middleRainbowDomNumber_le_three_mul_card_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet],
      Fintype.card V = n → T.IsTree → 2 ≤ n →
      2 * middleRainbowDomNumber T 3 ≤ 3 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ T _ hcard hT hn2
    by_cases hn3 : n = 2
    · subst hn3
      simpa [hcard] using two_mul_le_of_card_eq_two hT hcard
    · have hV : 3 ≤ Fintype.card V := by omega
      let k := {u : V | T.IsNonLeaf u}.ncard
      by_cases hk0 : k = 0
      · exfalso
        have hcard3 : 3 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
        obtain ⟨v, hv⟩ := hT.connected.exists_isNonLeaf hcard3
        have hpos : 0 < k := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv⟩
        omega
      · by_cases hk1 : k = 1
        · simpa [hcard] using two_mul_le_of_ncard_isNonLeaf_eq_one hT hV hk1
        · by_cases hk2 : k = 2
          · simpa [hcard] using two_mul_le_of_ncard_isNonLeaf_eq_two hT hV hk2
          · classical
            have hk3 : 3 ≤ k := by omega
            obtain ⟨o, w, c₀, ho, -, ⟨hwc₀, hc₀_nl⟩, hleaf_grand⟩ :=
              exists_nonLeaf_cluster hT hV hk3
            have hcard_part :
                (hT.sector o w).ncard + Fintype.card ↥(hT.sector o w)ᶜ = n := by
              have h1 := Set.ncard_add_ncard_compl (hT.sector o w)
              have h2 : (hT.sector o w)ᶜ.ncard = Fintype.card ↥(hT.sector o w)ᶜ := by
                rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
              rw [h2, Nat.card_eq_fintype_card, hcard] at h1
              exact h1
            by_cases hwo : w = o
            · have hR_univ : hT.sector o w = Set.univ := by simp [hwo]
              have : IsEmpty ↥(hT.sector o w)ᶜ := ⟨fun x ↦ x.2 (by simp [hR_univ])⟩
              have hRc_card : Fintype.card ↥(hT.sector o w)ᶜ = 0 := Fintype.card_eq_zero
              let f₀ : ↥(hT.sector o w)ᶜ ⊕ (T.induce (hT.sector o w)ᶜ).edgeSet →
                  Finset (Fin 3) := fun _ ↦ ∅
              have hf₀ : IsMiddleRainbowDomFun (T.induce (hT.sector o w)ᶜ) 3 f₀ := by
                rw [isMiddleRainbowDomFun_iff]
                refine ⟨fun v _ _ ↦ isEmptyElim v, fun e _ _ ↦ ?_⟩
                exact False.elim (Sym2.ind (fun a _ ↦ isEmptyElim a) e.1)
              have hwf₀ : middleRainbowDomWeight f₀ = 0 := by
                simp [middleRainbowDomWeight_def, f₀]
              obtain ⟨g, hg_dom, hg_wt⟩ :=
                cluster_extension_bound hT hV hwc₀ hc₀_nl hleaf_grand hf₀
              have hle := middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hg_dom
              omega
            · have hT' : (T.induce (hT.sector o w)ᶜ).IsTree :=
                hT.isTree_induce_compl_sector hwo
              obtain ⟨h2_Rc, hlt_Rc⟩ := two_le_card_compl_sector_and_lt hT ho hwo
              rw [hcard] at hlt_Rc
              have h_ih := ih (Fintype.card ↥(hT.sector o w)ᶜ) hlt_Rc rfl hT' h2_Rc
              obtain ⟨f₀, hf₀, hwf₀⟩ :=
                exists_isMiddleRainbowDomFun_weight_eq (T.induce (hT.sector o w)ᶜ) 3
              obtain ⟨g, hg_dom, hg_wt⟩ :=
                cluster_extension_bound hT hV hwc₀ hc₀_nl hleaf_grand hf₀
              have hle := middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hg_dom
              omega

/-- Theorem (`thm:tree-order`): for every finite tree $T$ of order $n \ge 3$,
$2 \gamma_{r3}^\star(T) \le 3 n$ (i.e., $\gamma_{r3}^\star(T) \le \frac{3n}{2}$). -/
theorem two_mul_middleRainbowDomNumber_le_three_mul_card_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (hV : 3 ≤ Fintype.card V) :
    2 * middleRainbowDomNumber T 3 ≤ 3 * Fintype.card V :=
  two_mul_middleRainbowDomNumber_le_three_mul_card_aux (Fintype.card V) rfl hT (by omega)

/-- Division form of `thm:tree-order`: $\gamma_{r3}^\star(T) \le (3n) / 2$ for every finite tree
$T$ of order $n \ge 3$. -/
theorem middleRainbowDomNumber_le_three_mul_card_div_two_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (hV : 3 ≤ Fintype.card V) :
    middleRainbowDomNumber T 3 ≤ (3 * Fintype.card V) / 2 := by
  have h := two_mul_middleRainbowDomNumber_le_three_mul_card_of_isTree hT hV
  omega

end TreeOrderBound

end Papers.arxiv_2011_08635

end
