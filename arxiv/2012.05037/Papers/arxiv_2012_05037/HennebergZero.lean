module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Tamás Schwarcz, "Rainbow
   and monochromatic circuits and cuts in binary matroids", arXiv:2012.05037,
   https://arxiv.org/abs/2012.05037v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Henneberg
public import Papers.arxiv_2012_05037.Basic
public import Papers.arxiv_2012_05037.RankLossGraph

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Data.Sym.Sym2

/-!
# Henneberg (H0)-Constructible Graphs and Rainbow Circuit-Free Colorings

This module develops under standard Lean axioms the induced-edge-set and contraction-parallelism
bridges for `SimpleGraph.graphicMatroid`, defines Henneberg `(H0)`-constructibility from `K_2`,
establishes vertex-ordering and cumulative edge-partition characterizations of `(H0)`-constructible
graphs, proves the forward direction of the characterization of minimally rigid graphs admitting a
rainbow circuit-free coloring with color classes of size at most two, and constructs the `3`-prism
Laman graph as a counterexample showing that not all Laman graphs are `(H0)`-constructible.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2012_05037`:

* **Induced-edge-set and contraction bridges**: `induceEdgeSet`, `induceEdgeSetEquiv`,
  `ncard_induceEdgeSet_eq_natCard`, `induceGraphicMatroidIso`,
  `graphicMatroid_restrict_induceEdgeSet_isIso`, `graphicMatroid_rk_induceEdgeSet_le`,
  `graphicMatroid_rk_induceEdgeSet_eq_iff_connected`, and
  `exists_vertex_of_contract_induceEdgeSet_parallel`.
* **Henneberg `(H0)`-constructibility and forward coloring theorem**: `IsH0Constructible`,
  `IsH0Constructible.of_iso`, `IsH0Constructible.isLamanGraph`,
  `IsH0Constructible.isLamanSparse`, `IsH0Constructible.exists_degree_le_two`,
  `isH0Constructible_iff_vertexOrdering`, `isH0Constructible_iff_cumulativeEdgePartition`, and
  `IsH0Constructible.exists_isRainbowCircuitFree_le_two`.
* **`3`-prism non-`(H0)` Laman counterexample**: `prismGraph`, `prismGraph_degree_eq_three`,
  `prismGraph_card_edgeSet`, `prismGraph_isLamanSparse`, `prismGraph_isLamanGraph`,
  `not_isH0Constructible_prismGraph`, and `exists_isLamanGraph_and_not_isH0Constructible`.

## Source correspondence

In `binary_matroids.tex` (Section 4.3, lines 505--521):
* Induced-edge-set restriction `E_G[X]` and contraction step for `M(G) / E_G[W]`:
  `induceEdgeSet`, `graphicMatroid_restrict_induceEdgeSet_isIso`,
  `graphicMatroid_rk_induceEdgeSet_le`, `graphicMatroid_rk_induceEdgeSet_eq_iff_connected`, and
  `exists_vertex_of_contract_induceEdgeSet_parallel`.
* Construction from `K_2` by `(H0)` operations and the forward direction of Theorem 10 (`\thmho`):
  `IsH0Constructible`, `isH0Constructible_iff_vertexOrdering`,
  `isH0Constructible_iff_cumulativeEdgePartition`, and
  `IsH0Constructible.exists_isRainbowCircuitFree_le_two`.
* `3`-prism counterexample showing that Laman tightness does not imply `(H0)`-constructibility:
  `prismGraph`, `prismGraph_isLamanGraph`, and `not_isH0Constructible_prismGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_05037

open Set Function SimpleGraph
open scoped BigOperators Matroid

/-! ### 1. Induced-Edge-Set and Contraction Bridges on `SimpleGraph.graphicMatroid` -/

section InduceEdgeSetAndContraction

variable {V : Type*}

/-- The set of edges of `G : SimpleGraph V` having both endpoints in `W : Set V`. -/
def induceEdgeSet (G : SimpleGraph V) (W : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∀ v ∈ e, v ∈ W}

/-- Definitional unfolding of `induceEdgeSet`. -/
theorem induceEdgeSet_def (G : SimpleGraph V) (W : Set V) :
    induceEdgeSet G W = {e ∈ G.edgeSet | ∀ v ∈ e, v ∈ W} := rfl

/-- Membership characterization for `induceEdgeSet`. -/
@[simp, grind =]
theorem mem_induceEdgeSet_iff {G : SimpleGraph V} {W : Set V} {e : Sym2 V} :
    e ∈ induceEdgeSet G W ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ W := Iff.rfl

/-- Membership of `s(u, v)` in `induceEdgeSet G W`. -/
theorem mem_induceEdgeSet_mk_iff {G : SimpleGraph V} {W : Set V} {u v : V} :
    s(u, v) ∈ induceEdgeSet G W ↔ G.Adj u v ∧ u ∈ W ∧ v ∈ W := by
  simp only [mem_induceEdgeSet_iff, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩,
     fun ⟨hu, hv⟩ w hw ↦ hw.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)⟩

/-- Every edge in `induceEdgeSet G W` is an edge of `G`. -/
theorem induceEdgeSet_subset_edgeSet (G : SimpleGraph V) (W : Set V) :
    induceEdgeSet G W ⊆ G.edgeSet := fun _ h ↦ h.1

/-- Monotonicity of `induceEdgeSet` in the vertex subset `W`. -/
theorem induceEdgeSet_mono {G : SimpleGraph V} {W₁ W₂ : Set V} (hW : W₁ ⊆ W₂) :
    induceEdgeSet G W₁ ⊆ induceEdgeSet G W₂ :=
  fun _ ⟨heG, heW⟩ ↦ ⟨heG, fun v hv ↦ hW (heW v hv)⟩

/-- Canonical bijection between `(G.induce W).edgeSet` and `induceEdgeSet G W` via
`Sym2.map Subtype.val`. -/
noncomputable def induceEdgeSetEquiv (G : SimpleGraph V) (W : Set V) :
    (G.induce W).edgeSet ≃ induceEdgeSet G W :=
  Equiv.ofBijective
    (fun e ↦ ⟨Sym2.map Subtype.val e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        exact mem_induceEdgeSet_mk_iff.mpr
          ⟨(G.induce_adj.mp ((G.induce W).mem_edgeSet.mp he)), u.2, v.2⟩⟩)
    ⟨fun _ _ heq ↦
        Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq)),
     fun ⟨e, he⟩ ↦ by
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hadj, hu, hv⟩ := mem_induceEdgeSet_mk_iff.mp he
        exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩),
          (G.induce W).mem_edgeSet.mpr (G.induce_adj.mpr hadj)⟩, Subtype.ext rfl⟩⟩

/-- Forward map of `induceEdgeSetEquiv` acts as `Sym2.map Subtype.val`. -/
@[simp]
theorem induceEdgeSetEquiv_apply (G : SimpleGraph V) (W : Set V) (e : (G.induce W).edgeSet) :
    (induceEdgeSetEquiv G W e : Sym2 V) = Sym2.map Subtype.val e.1 := rfl

/-- Evaluation of `induceEdgeSetEquiv` on an unordered pair `s(u, v)`. -/
@[simp]
theorem induceEdgeSetEquiv_apply_mk (G : SimpleGraph V) (W : Set V) {u v : W}
    (h : s(u, v) ∈ (G.induce W).edgeSet) :
    (induceEdgeSetEquiv G W ⟨s(u, v), h⟩ : Sym2 V) = s(u.1, v.1) := rfl

/-- Cardinality of `induceEdgeSet G W` equals `Nat.card (G.induce W).edgeSet`. -/
theorem ncard_induceEdgeSet_eq_natCard (G : SimpleGraph V) (W : Set V) :
    (induceEdgeSet G W).ncard = Nat.card (G.induce W).edgeSet := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (induceEdgeSetEquiv G W).symm

private lemma mem_of_mem_support_of_edges_subset_induceEdgeSet {G : SimpleGraph V} {W : Set V}
    {H : SimpleGraph V} {u v : V} {p : H.Walk u v} (hp : ¬ p.Nil)
    (he : ∀ e ∈ p.edges, e ∈ induceEdgeSet G W) : ∀ x ∈ p.support, x ∈ W := by
  induction p with
  | nil => exact (hp .nil).elim
  | @cons a b w hadj q ih =>
    intro x hx
    have hab : s(a, b) ∈ induceEdgeSet G W := he s(a, b) (by simp)
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx_q
    · exact hab.2 _ (Sym2.mem_mk_left _ b)
    · cases q with
      | nil =>
        rw [Walk.support_nil, List.mem_singleton] at hx_q
        exact hx_q ▸ hab.2 b (Sym2.mem_mk_right _ b)
      | cons hadj' q' =>
        exact ih Walk.not_nil_cons (fun e hm ↦ he e (List.mem_cons_of_mem _ hm)) x hx_q

private lemma isAcyclic_fromEdgeSet_map_val_iff {G : SimpleGraph V} {W : Set V}
    {J : Set (Sym2 W)} (hJ : J ⊆ (G.induce W).edgeSet) :
    (fromEdgeSet (Sym2.map Subtype.val '' J)).IsAcyclic ↔ (fromEdgeSet J).IsAcyclic := by
  let emb : fromEdgeSet J →g fromEdgeSet (Sym2.map Subtype.val '' J) :=
    { toFun := Subtype.val
      map_rel' := fun {x y} hxy ↦ by
        obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj J).mp hxy
        exact (fromEdgeSet_adj _).mpr ⟨⟨s(x, y), hmem, rfl⟩, fun heq ↦ hne (Subtype.ext heq)⟩ }
  refine ⟨fun hA ↦ hA.comap emb Subtype.val_injective, fun hA v c hc ↦ ?_⟩
  have hsub_val : Sym2.map Subtype.val '' J ⊆ induceEdgeSet G W := by
    rintro _ ⟨e, he, rfl⟩; exact (induceEdgeSetEquiv G W ⟨e, hJ he⟩).2
  have hsupp : ∀ x ∈ c.support, x ∈ W :=
    mem_of_mem_support_of_edges_subset_induceEdgeSet hc.not_nil fun e he ↦
      hsub_val ((edgeSet_fromEdgeSet_of_subset
        (hsub_val.trans (induceEdgeSet_subset_edgeSet G W))) ▸ c.edges_subset_edgeSet he)
  have hle : (fromEdgeSet (Sym2.map Subtype.val '' J)).induce W ≤ fromEdgeSet J := by
    intro x y hxy
    obtain ⟨⟨e', he'J, heq⟩, hne⟩ := (fromEdgeSet_adj _).mp (SimpleGraph.induce_adj.mp hxy)
    have hmap : Sym2.map Subtype.val e' = Sym2.map Subtype.val s(x, y) := heq
    rw [Sym2.map.injective Subtype.val_injective hmap] at he'J
    exact (fromEdgeSet_adj J).mpr ⟨he'J, fun h ↦ hne (congrArg Subtype.val h)⟩
  let c₀ : ((fromEdgeSet (Sym2.map Subtype.val '' J)).induce W).Walk
      ⟨v, hsupp v c.start_mem_support⟩ ⟨v, hsupp v c.end_mem_support⟩ := c.induce W hsupp
  have hc₀ : c₀.IsCycle := Walk.IsCycle.of_map (f := (Embedding.induce W).toHom) (by simpa [c₀])
  exact hA (c₀.mapLe hle) (hc₀.mapLe hle)

/-- Bundled matroid isomorphism between `G.graphicMatroid ↾ induceEdgeSet G W` and
`(G.induce W).graphicMatroid` mediated by `(induceEdgeSetEquiv G W).symm`. -/
noncomputable def induceGraphicMatroidIso (G : SimpleGraph V) (W : Set V) :
    (G.graphicMatroid ↾ induceEdgeSet G W).Iso (G.induce W).graphicMatroid :=
  let f : ↑(G.graphicMatroid ↾ induceEdgeSet G W).E ≃ ↑(G.induce W).graphicMatroid.E :=
    (induceEdgeSetEquiv G W).symm
  Matroid.Iso.ofForallIndep f fun I ↦ by
    let J : Set (Sym2 W) := (↑) '' (f '' I)
    have hJ : J ⊆ (G.induce W).edgeSet := by rintro _ ⟨⟨_, he⟩, _, rfl⟩; exact he
    have hI_eq : ((↑) '' I : Set (Sym2 V)) = Sym2.map Subtype.val '' J := by
      ext e; constructor
      · rintro ⟨x, hxI, rfl⟩
        refine ⟨(f x).1, ⟨_, ⟨x, hxI, rfl⟩, rfl⟩, ?_⟩
        change Sym2.map Subtype.val ((induceEdgeSetEquiv G W).symm x).1 = x.1
        rw [← induceEdgeSetEquiv_apply G W ((induceEdgeSetEquiv G W).symm x)]
        exact congrArg Subtype.val ((induceEdgeSetEquiv G W).apply_symm_apply x)
      · rintro ⟨e', ⟨y, ⟨x, hxI, hyx⟩, rfl⟩, rfl⟩
        refine ⟨x, hxI, ?_⟩
        change x.1 = (induceEdgeSetEquiv G W y : Sym2 V)
        have hyx' : (induceEdgeSetEquiv G W).symm x = y := hyx
        rw [← hyx']
        exact (congrArg Subtype.val ((induceEdgeSetEquiv G W).apply_symm_apply x)).symm
    have hI_sub : ((↑) '' I : Set (Sym2 V)) ⊆ induceEdgeSet G W := by
      rintro _ ⟨x, _, rfl⟩; exact x.2
    have hJ_eq : ((↑) '' (f '' I) : Set (Sym2 W)) = J := rfl
    rw [Matroid.restrict_indep_iff, and_iff_left hI_sub, G.graphicMatroid_indep_iff,
      and_iff_right (hI_sub.trans (induceEdgeSet_subset_edgeSet G W)),
      (G.induce W).graphicMatroid_indep_iff, hJ_eq, and_iff_right hJ, hI_eq,
      isAcyclic_fromEdgeSet_map_val_iff hJ]

private lemma induceGraphicMatroidIso_symm_image (G : SimpleGraph V) (W : Set V)
    {J : Set (Sym2 W)} (hJ : J ⊆ (G.induce W).edgeSet) :
    (induceGraphicMatroidIso G W).symm.image J = Sym2.map Subtype.val '' J := by
  ext e; constructor
  · rintro ⟨_, ⟨y, hyJ, hy_eq⟩, rfl⟩
    refine ⟨y.1, hyJ, ?_⟩
    have hval := congrArg Subtype.val hy_eq
    change (induceEdgeSetEquiv G W ⟨y.1, y.2⟩ : Sym2 V) = _ at hval
    rw [induceEdgeSetEquiv_apply] at hval
    exact hval
  · rintro ⟨e', he'J, rfl⟩
    refine ⟨induceEdgeSetEquiv G W ⟨e', hJ he'J⟩, ⟨⟨e', hJ he'J⟩, he'J, ?_⟩, rfl⟩
    apply Subtype.ext
    change (induceEdgeSetEquiv G W ⟨e', hJ he'J⟩ : Sym2 V) =
      (induceEdgeSetEquiv G W ⟨e', hJ he'J⟩ : Sym2 V)
    rfl

/-- Restricting `G.graphicMatroid` to `induceEdgeSet G W` is isomorphic to
`(G.induce W).graphicMatroid`. -/
theorem graphicMatroid_restrict_induceEdgeSet_isIso (G : SimpleGraph V) (W : Set V) :
    (G.graphicMatroid ↾ induceEdgeSet G W).IsIso (G.induce W).graphicMatroid :=
  ⟨induceGraphicMatroidIso G W⟩

private lemma rank_induce_graphicMatroid_add_card_connectedComponent
    (G : SimpleGraph V) (W : Finset V) :
    (G.induce (W : Set V)).graphicMatroid.rank +
      Nat.card (G.induce (W : Set V)).ConnectedComponent = W.card := by
  classical
  let H := G.induce (W : Set V)
  have hrank : H.graphicMatroid.rank = H.graphicMatroid.finsetRk H.edgeFinset := by
    rw [← Matroid.rk_ground, graphicMatroid_ground, ← H.coe_edgeFinset]
    rfl
  have hsum := finsetRk_graphicMatroid_add_card_connectedComponent_of_subset
    (G := H) (F := H.edgeFinset) (by simp)
  rw [coe_edgeFinset, fromEdgeSet_edgeSet, ← hrank, Nat.card_coe_set_eq,
    Set.ncard_coe_finset] at hsum
  exact hsum

/-- Rank-component formula for `G.graphicMatroid.rk (induceEdgeSet G W)` on a finite `W`. -/
theorem graphicMatroid_rk_induceEdgeSet_add_card_connectedComponent (G : SimpleGraph V)
    (W : Finset V) :
    G.graphicMatroid.rk (induceEdgeSet G (W : Set V)) +
      Nat.card (G.induce (W : Set V)).ConnectedComponent = W.card := by
  have hrk : G.graphicMatroid.rk (induceEdgeSet G (W : Set V)) =
      (G.induce (W : Set V)).graphicMatroid.rank := by
    have h1 : G.graphicMatroid.rk (induceEdgeSet G (W : Set V)) =
        (G.graphicMatroid ↾ induceEdgeSet G (W : Set V)).rank := by
      rw [← (G.graphicMatroid ↾ induceEdgeSet G (W : Set V)).rk_ground]
      change G.graphicMatroid.rk (induceEdgeSet G (W : Set V)) =
        (G.graphicMatroid ↾ induceEdgeSet G (W : Set V)).rk (induceEdgeSet G (W : Set V))
      exact (G.graphicMatroid.restrict_rk_eq Subset.rfl).symm
    rw [h1, Matroid.rank_def, (induceGraphicMatroidIso G (W : Set V)).eRank_eq, ← Matroid.rank_def]
  rw [hrk]
  exact rank_induce_graphicMatroid_add_card_connectedComponent G W

/-- Rank upper bound: `G.graphicMatroid.rk (induceEdgeSet G (W : Set V)) ≤ W.card - 1` for every
finite vertex subset `W : Finset V`. -/
theorem graphicMatroid_rk_induceEdgeSet_le (G : SimpleGraph V) (W : Finset V) :
    G.graphicMatroid.rk (induceEdgeSet G (W : Set V)) ≤ W.card - 1 := by
  have hsum := graphicMatroid_rk_induceEdgeSet_add_card_connectedComponent G W
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · simp only [Finset.coe_empty, Finset.card_empty] at hsum ⊢; omega
  · have : Nonempty W := hWne.coe_sort
    have hpos : 1 ≤ Nat.card (G.induce (W : Set V)).ConnectedComponent := Nat.card_pos
    omega

/-- For a nonempty `W : Finset V`, `G.graphicMatroid.rk (induceEdgeSet G (W : Set V)) = W.card - 1`
holds iff the induced subgraph `G.induce (W : Set V)` is connected. -/
theorem graphicMatroid_rk_induceEdgeSet_eq_iff_connected (G : SimpleGraph V) {W : Finset V}
    (hW : W.Nonempty) :
    G.graphicMatroid.rk (induceEdgeSet G (W : Set V)) = W.card - 1 ↔
      (G.induce (W : Set V)).Connected := by
  have : Nonempty W := hW.coe_sort
  have hpos : 1 ≤ Nat.card (G.induce (W : Set V)).ConnectedComponent := Nat.card_pos
  have hsum := graphicMatroid_rk_induceEdgeSet_add_card_connectedComponent G W
  rw [← SimpleGraph.card_connectedComponent_eq_one_iff]
  omega

private lemma exists_pair_of_not_mem_induceEdgeSet {G : SimpleGraph V} {W : Set V}
    {f : Sym2 V} (hfG : f ∈ G.edgeSet) (hfW : f ∉ induceEdgeSet G W) :
    ∃ u z : V, z ∉ W ∧ f = s(u, z) := by
  induction f using Sym2.inductionOn with
  | _ a b =>
    have hnot : ¬ (a ∈ W ∧ b ∈ W) := fun ⟨ha, hb⟩ ↦
      hfW (mem_induceEdgeSet_mk_iff.mpr ⟨G.mem_edgeSet.mp hfG, ha, hb⟩)
    by_cases hb : b ∈ W
    · exact ⟨b, a, fun ha ↦ hnot ⟨ha, hb⟩, Sym2.eq_swap⟩
    · exact ⟨a, b, hb, rfl⟩

private lemma eq_of_sym2_mk_eq_left {α : Type*} {z w u : α} (hzu : z ≠ u)
    (heq : s(z, w) = s(u, z)) : w = u := by
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact (hzu h1).elim
  · exact h2

/-- **Contraction–Parallelism Vertex-Addition Step**: if `W ⊆ V` induces a connected subgraph of
`G`, and `S` is a `2`-element parallel class of `M(G) ／ induceEdgeSet G W` such that
`induceEdgeSet G W ∪ S` is a flat of `M(G)`, then `S = {s(u₁, z), s(u₂, z)}` for some new vertex
`z ∉ W` and distinct `u₁, u₂ ∈ W`, `G.induce (insert z W)` is connected, and
`induceEdgeSet G (insert z W) = induceEdgeSet G W ∪ S`. -/
theorem exists_vertex_of_contract_induceEdgeSet_parallel {V : Type*}
    {G : SimpleGraph V} {W : Set V} (hWconn : (G.induce W).Connected)
    {S : Set (Sym2 V)} (hScard : S.ncard = 2)
    (hpar : ∃ e ∈ S, S = {f ∈ (G.graphicMatroid ／ induceEdgeSet G W).E |
      (G.graphicMatroid ／ induceEdgeSet G W).Parallel e f})
    (hflat : G.graphicMatroid.IsFlat (induceEdgeSet G W ∪ S)) :
    ∃ z : V, z ∉ W ∧ ∃ u₁ ∈ W, ∃ u₂ ∈ W, u₁ ≠ u₂ ∧
      S = {s(u₁, z), s(u₂, z)} ∧
      (G.induce (insert z W)).Connected ∧
      induceEdgeSet G (insert z W) = induceEdgeSet G W ∪ S := by
  classical
  set M := G.graphicMatroid
  set U := induceEdgeSet G W
  obtain ⟨f₁, f₂, hne, rfl⟩ := Set.ncard_eq_two.mp hScard
  obtain ⟨e, -, he_eq⟩ := hpar
  have hf₁_mem : f₁ ∈ {f ∈ (M ／ U).E | (M ／ U).Parallel e f} := he_eq ▸ Set.mem_insert f₁ {f₂}
  have hf₂_mem : f₂ ∈ {f ∈ (M ／ U).E | (M ／ U).Parallel e f} :=
    he_eq ▸ Set.mem_insert_of_mem f₁ rfl
  have hpar12 : (M ／ U).Parallel f₁ f₂ := hf₁_mem.2.symm.trans hf₂_mem.2
  have hcirc : (M ／ U).IsCircuit {f₁, f₂} := (Matroid.parallel_iff_isCircuit_of_ne hne).mp hpar12
  have hf₁E : f₁ ∈ M.E \ U := by simpa only [Matroid.contract_ground] using hf₁_mem.1
  have hf₂E : f₂ ∈ M.E \ U := by simpa only [Matroid.contract_ground] using hf₂_mem.1
  have hf₁G : f₁ ∈ G.edgeSet := hf₁E.1
  have hf₁U : f₁ ∉ U := hf₁E.2
  have hf₂G : f₂ ∈ G.edgeSet := hf₂E.1
  have hf₁_nl : (M ／ U).IsNonloop f₁ := hpar12.isNonloop_left
  have hf₂_nl : (M ／ U).IsNonloop f₂ := hpar12.isNonloop_right
  obtain ⟨T_W, hTW_le, hTW_tree⟩ := hWconn.exists_isTree_le
  let T₀ : Set (Sym2 W) := T_W.edgeSet
  let T : Set (Sym2 V) := Sym2.map Subtype.val '' T₀
  have hT₀_sub : T₀ ⊆ (G.induce W).edgeSet := edgeSet_mono hTW_le
  have hTU : T ⊆ U := fun e ⟨e', he', heq⟩ ↦ heq ▸ (induceEdgeSetEquiv G W ⟨e', hT₀_sub he'⟩).2
  have hT₀_base : (G.induce W).graphicMatroid.IsBase T₀ :=
    hWconn.graphicMatroid_isBase_iff.mpr ⟨hT₀_sub, by rwa [fromEdgeSet_edgeSet]⟩
  have hT_base_res : (M ↾ U).IsBase T := by
    have h := ((induceGraphicMatroidIso G W).symm.isBase_image_iff hT₀_sub).mpr hT₀_base
    rwa [induceGraphicMatroidIso_symm_image G W hT₀_sub] at h
  have hT_basis : M.IsBasis T U :=
    (Matroid.isBase_restrict_iff (induceEdgeSet_subset_edgeSet G W)).mp hT_base_res
  have hdep_S : M.Dep ({f₁, f₂} ∪ T) := (hT_basis.contract_dep_iff.mp hcirc.dep).1
  have hind_1 : M.Indep (T ∪ {f₁}) := by
    rw [union_comm]
    exact (hT_basis.contract_indep_iff.mp (Matroid.indep_singleton.mpr hf₁_nl)).1
  have hind_2 : M.Indep (T ∪ {f₂}) := by
    rw [union_comm]
    exact (hT_basis.contract_indep_iff.mp (Matroid.indep_singleton.mpr hf₂_nl)).1
  have hnot_acyc : ¬ (fromEdgeSet ({f₁, f₂} ∪ T)).IsAcyclic := by
    intro hacyc
    exact hdep_S.not_indep (G.graphicMatroid_indep_iff.mpr
      ⟨union_subset (pair_subset hf₁G hf₂G) (hTU.trans (induceEdgeSet_subset_edgeSet G W)), hacyc⟩)
  obtain ⟨v₀, p, hp⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot_acyc
  have hsub_all : {f₁, f₂} ∪ T ⊆ G.edgeSet :=
    union_subset (pair_subset hf₁G hf₂G) (hTU.trans (induceEdgeSet_subset_edgeSet G W))
  have hp_edges_sub : ∀ e ∈ p.edges, e ∈ {f₁, f₂} ∪ T := fun e he ↦
    (edgeSet_fromEdgeSet_of_subset hsub_all) ▸ p.edges_subset_edgeSet he
  have hf₁_in_p : f₁ ∈ p.edges := by
    by_contra hf₁_out
    have htr : ∀ e ∈ p.edges, e ∈ (fromEdgeSet (T ∪ {f₂})).edgeSet := fun e he ↦ by
      rw [edgeSet_fromEdgeSet_of_subset
        (union_subset (hTU.trans (induceEdgeSet_subset_edgeSet G W))
          (singleton_subset_iff.mpr hf₂G))]
      rcases hp_edges_sub e he with (rfl | rfl) | heT
      · exact (hf₁_out he).elim
      · exact Or.inr rfl
      · exact Or.inl heT
    exact (G.graphicMatroid_indep_iff.mp hind_2).2 (p.transfer _ htr) (hp.transfer htr)
  have hf₂_in_p : f₂ ∈ p.edges := by
    by_contra hf₂_out
    have htr : ∀ e ∈ p.edges, e ∈ (fromEdgeSet (T ∪ {f₁})).edgeSet := fun e he ↦ by
      rw [edgeSet_fromEdgeSet_of_subset
        (union_subset (hTU.trans (induceEdgeSet_subset_edgeSet G W))
          (singleton_subset_iff.mpr hf₁G))]
      rcases hp_edges_sub e he with (rfl | rfl) | heT
      · exact Or.inr rfl
      · exact (hf₂_out he).elim
      · exact Or.inl heT
    exact (G.graphicMatroid_indep_iff.mp hind_1).2 (p.transfer _ htr) (hp.transfer htr)
  obtain ⟨u₁, z, hzW, hf₁_eq⟩ := exists_pair_of_not_mem_induceEdgeSet hf₁G hf₁U
  have hf₁p : s(u₁, z) ∈ p.edges := hf₁_eq ▸ hf₁_in_p
  have hz_supp : z ∈ p.support := p.snd_mem_support_of_mem_edges hf₁p
  have hNz_card : (p.toSubgraph.neighborSet z).ncard = 2 :=
    hp.ncard_neighborSet_toSubgraph_eq_two hz_supp
  have hNz_mem : ∀ w ∈ p.toSubgraph.neighborSet z, s(z, w) = f₁ ∨ s(z, w) = f₂ := fun w hw ↦ by
    have hed : s(z, w) ∈ p.edges := Walk.adj_toSubgraph_iff_mem_edges.mp hw
    rcases hp_edges_sub s(z, w) hed with (h | h) | heT
    · exact Or.inl h
    · exact Or.inr h
    · exact (hzW ((hTU heT).2 z (Sym2.mem_mk_left z w))).elim
  have hex_u₂ : ∃ u₂ ∈ p.toSubgraph.neighborSet z, s(z, u₂) = f₂ := by
    by_contra! hno
    have hsub_u₁ : p.toSubgraph.neighborSet z ⊆ {u₁} := fun w hw ↦ by
      have h1 : s(z, w) = s(u₁, z) := hf₁_eq ▸ (hNz_mem w hw).resolve_right (hno w hw)
      exact eq_of_sym2_mk_eq_left (G.mem_edgeSet.mp (hf₁_eq ▸ hf₁G)).ne.symm h1
    have hle1 := (Set.ncard_le_ncard hsub_u₁ (Set.finite_singleton u₁)).trans_eq
      (Set.ncard_singleton u₁)
    omega
  obtain ⟨u₂, _, hu₂_eq⟩ := hex_u₂
  have hf₂_eq : f₂ = s(u₂, z) := hu₂_eq.symm.trans Sym2.eq_swap
  have hf₁G' : s(u₁, z) ∈ G.edgeSet := hf₁_eq ▸ hf₁G
  have hf₂G' : s(u₂, z) ∈ G.edgeSet := hf₂_eq ▸ hf₂G
  have hu₁₂_ne : u₁ ≠ u₂ := fun heq ↦ hne (by rw [hf₁_eq, hf₂_eq, heq])
  have hmem_W_of_edge : ∀ u : V, s(u, z) ∈ p.edges → (s(u, z) = f₁ ∨ s(u, z) = f₂) →
      ∀ y : V, s(y, z) ∈ ({f₁, f₂} : Set (Sym2 V)) → y ≠ u → s(u, z) ∈ G.edgeSet → u ∈ W := by
    intro u huz_p huz_mem y hy_mem hyu huzG
    by_contra huW
    have hu_supp : u ∈ p.support := p.fst_mem_support_of_mem_edges huz_p
    have hNu_card : (p.toSubgraph.neighborSet u).ncard = 2 :=
      hp.ncard_neighborSet_toSubgraph_eq_two hu_supp
    have hsub_z : p.toSubgraph.neighborSet u ⊆ {z} := fun w hw ↦ by
      have hed : s(u, w) ∈ p.edges := Walk.adj_toSubgraph_iff_mem_edges.mp hw
      have h12 : s(u, w) = f₁ ∨ s(u, w) = f₂ := by
        rcases hp_edges_sub s(u, w) hed with h | heT
        · exact h
        · exact (huW ((hTU heT).2 u (Sym2.mem_mk_left u w))).elim
      have huz_ne : u ≠ z := (G.mem_edgeSet.mp huzG).ne
      have heq_s : s(u, w) = s(u, z) := by
        rcases huz_mem with h_is1 | h_is2
        · rcases h12 with h1 | h2
          · exact h1.trans h_is1.symm
          · have hy_is2 : s(y, z) = f₂ := by
              rcases hy_mem with h | h
              · exact (hyu (by
                  rcases Sym2.eq_iff.mp (h.trans h_is1.symm) with ⟨heq, _⟩ | ⟨_, hzu⟩
                  · exact heq
                  · exact (huz_ne hzu.symm).elim)).elim
              · exact h
            have h2' : s(u, w) = s(y, z) := h2.trans hy_is2.symm
            rcases Sym2.eq_iff.mp h2' with ⟨huy, _⟩ | ⟨huz', _⟩
            · exact (hyu huy.symm).elim
            · exact (huz_ne huz').elim
        · rcases h12 with h1 | h2
          · have hy_is1 : s(y, z) = f₁ := by
              rcases hy_mem with h | h
              · exact h
              · exact (hyu (by
                  rcases Sym2.eq_iff.mp (h.trans h_is2.symm) with ⟨heq, _⟩ | ⟨_, hzu⟩
                  · exact heq
                  · exact (huz_ne hzu.symm).elim)).elim
            have h1' : s(u, w) = s(y, z) := h1.trans hy_is1.symm
            rcases Sym2.eq_iff.mp h1' with ⟨huy, _⟩ | ⟨huz', _⟩
            · exact (hyu huy.symm).elim
            · exact (huz_ne huz').elim
          · exact h2.trans h_is2.symm
      exact eq_of_sym2_mk_eq_left huz_ne (heq_s.trans Sym2.eq_swap)
    have hle1 := (Set.ncard_le_ncard hsub_z (Set.finite_singleton z)).trans_eq
      (Set.ncard_singleton z)
    omega
  have hu₁W : u₁ ∈ W := hmem_W_of_edge u₁ (hf₁_eq ▸ hf₁_in_p) (Or.inl hf₁_eq.symm)
    u₂ (Or.inr hf₂_eq.symm) hu₁₂_ne.symm hf₁G'
  have hu₂W : u₂ ∈ W := hmem_W_of_edge u₂ (hf₂_eq ▸ hf₂_in_p) (Or.inr hf₂_eq.symm)
    u₁ (Or.inl hf₁_eq.symm) hu₁₂_ne hf₂G'
  have hadj_u₁z : G.Adj u₁ z := G.mem_edgeSet.mp hf₁G'
  have hadj_u₂z : G.Adj u₂ z := G.mem_edgeSet.mp hf₂G'
  have hconn_ins : (G.induce (insert z W)).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨u₁, Or.inr hu₁W⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    rcases hx with rfl | hxW
    · exact Adj.reachable (SimpleGraph.induce_adj.mpr hadj_u₁z)
    · obtain ⟨w⟩ := hWconn.preconnected ⟨u₁, hu₁W⟩ ⟨x, hxW⟩
      exact ⟨w.map (G.induceHomOfLE (Set.subset_insert z W)).toHom⟩
  refine ⟨z, hzW, u₁, hu₁W, u₂, hu₂W, hu₁₂_ne, by rw [hf₁_eq, hf₂_eq], hconn_ins, ?_⟩
  refine Subset.antisymm (fun g hg ↦ ?_) (union_subset (induceEdgeSet_mono (Set.subset_insert z W))
    (pair_subset (hf₁_eq ▸ mem_induceEdgeSet_mk_iff.mpr ⟨hadj_u₁z, Or.inr hu₁W, Or.inl rfl⟩)
      (hf₂_eq ▸ mem_induceEdgeSet_mk_iff.mpr ⟨hadj_u₂z, Or.inr hu₂W, Or.inl rfl⟩)))
  by_cases hgU : g ∈ U
  · exact Or.inl hgU
  · obtain ⟨w, z', hz'W, rfl⟩ := exists_pair_of_not_mem_induceEdgeSet hg.1 hgU
    have hz'_ins : z' ∈ insert z W := (mem_induceEdgeSet_mk_iff.mp hg).2.2
    have hz'_eq : z' = z := hz'_ins.resolve_right hz'W
    have hg' : s(w, z) ∈ induceEdgeSet G (insert z W) := hz'_eq ▸ hg
    have hw_ins : w ∈ insert z W := (mem_induceEdgeSet_mk_iff.mp hg').2.1
    have hadj_wz : G.Adj w z := (mem_induceEdgeSet_mk_iff.mp hg').1
    have hwW : w ∈ W := hw_ins.resolve_left hadj_wz.ne
    have hg_cl : s(w, z) ∈ M.closure (T ∪ {f₁}) := by
      by_cases hgm : s(w, z) ∈ T ∪ {f₁}
      · exact M.subset_closure _ (union_subset (hTU.trans (induceEdgeSet_subset_edgeSet G W))
          (singleton_subset_iff.mpr hf₁G)) hgm
      · have hreach_T : (fromEdgeSet (T ∪ {f₁})).Reachable w u₁ := by
          obtain ⟨q⟩ := hTW_tree.connected.preconnected ⟨w, hwW⟩ ⟨u₁, hu₁W⟩
          exact ⟨q.map ⟨Subtype.val, fun {a b} h ↦
            (fromEdgeSet_adj _).mpr ⟨Or.inl ⟨s(a, b), T_W.mem_edgeSet.mpr h, rfl⟩,
              fun h' ↦ (T_W.ne_of_adj h) (Subtype.ext h')⟩⟩⟩
        have hadj_T : (fromEdgeSet (T ∪ {f₁})).Adj u₁ z :=
          (fromEdgeSet_adj _).mpr ⟨Or.inr hf₁_eq.symm, hadj_u₁z.ne⟩
        have hreach_wz : (fromEdgeSet (T ∪ {f₁})).Reachable w z := hreach_T.trans hadj_T.reachable
        have hnot_adj : ¬ (fromEdgeSet (T ∪ {f₁})).Adj w z := fun h ↦
          hgm ((fromEdgeSet_adj _).mp h).1
        have hnot_acyc_ins : ¬ (fromEdgeSet (insert s(w, z) (T ∪ {f₁}))).IsAcyclic := by
          rw [Set.insert_eq, fromEdgeSet_union, sup_comm]
          change ¬ ((fromEdgeSet (T ∪ {f₁})) ⊔ SimpleGraph.edge w z).IsAcyclic
          rw [SimpleGraph.isAcyclic_sup_fromEdgeSet_iff]
          rintro ⟨_, h⟩
          rcases h hreach_wz with rfl | hadj'
          · exact hadj_wz.ne rfl
          · exact hnot_adj hadj'
        have hnot_ind : ¬ M.Indep (insert s(w, z) (T ∪ {f₁})) := fun hi ↦
          hnot_acyc_ins (G.graphicMatroid_indep_iff.mp hi).2
        exact hind_1.mem_closure_iff'.mpr ⟨hg'.1, fun hi ↦ (hnot_ind hi).elim⟩
    have hmem_flat : s(w, z) ∈ U ∪ {f₁, f₂} := by
      rw [← hflat.closure]
      have hsub_u : T ∪ {f₁} ⊆ U ∪ {f₁, f₂} :=
        union_subset (hTU.trans subset_union_left)
          (singleton_subset_iff.mpr (Or.inr (Set.mem_insert f₁ {f₂})))
      exact M.closure_subset_closure hsub_u hg_cl
    rw [hz'_eq]
    exact hmem_flat.imp_right fun hm ↦ by simpa [hf₁_eq, hf₂_eq] using hm

end InduceEdgeSetAndContraction

/-! ### 2. Henneberg `(H0)`-Constructibility, Vertex Orderings, and Forward Coloring Direction -/

section H0Constructibility

universe u

/-- A graph `G` on `W` is `(H0)`-constructible if it can be obtained from `K_2` by a finite
sequence of Henneberg `0`-extensions (`SimpleGraph.hennebergZeroExt`), up to graph isomorphism. -/
inductive IsH0Constructible : {W : Type u} → SimpleGraph W → Prop
  | base {W : Type u} (G : SimpleGraph W) :
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) → IsH0Constructible G
  | step {U W : Type u} {H : SimpleGraph U} (hH : IsH0Constructible H) (u v : U) (huv : u ≠ v)
      (G : SimpleGraph W) :
      Nonempty (G ≃g H.hennebergZeroExt u v) → IsH0Constructible G

/-- `(H0)`-constructibility is invariant under graph isomorphisms (even across distinct type
universes). -/
theorem IsH0Constructible.of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : IsH0Constructible G₁) (e : G₁ ≃g G₂) : IsH0Constructible G₂ := by
  classical
  induction hG₁ generalizing V₂ with
  | base _ h => obtain ⟨e₀⟩ := h; exact IsH0Constructible.base G₂ ⟨e.symm.trans e₀⟩
  | @step U _ H _ u₀ v₀ huv _ h ih =>
    obtain ⟨e₁⟩ := h
    let φ : G₂ ≃g H.hennebergZeroExt u₀ v₀ := e.symm.trans e₁
    let z : V₂ := φ.symm none
    let U' : Type _ := {w : V₂ // w ≠ z}
    let ψ : U' ≃ U :=
      { toFun := fun w ↦ match h : φ w.1 with
          | some a => a
          | none => (w.2 (by rw [← φ.symm_apply_apply w.1, h])).elim
        invFun := fun a ↦ ⟨φ.symm (some a), fun heq ↦ by
          have h1 := congrArg φ heq
          rw [φ.apply_symm_apply, φ.apply_symm_apply] at h1
          cases h1⟩
        left_inv := fun w ↦ by
          ext; dsimp only
          split
          next a ha =>
            have h1 := congrArg φ.symm ha
            rw [φ.symm_apply_apply] at h1
            exact h1.symm
          next ha => exact (w.2 (by rw [← φ.symm_apply_apply w.1, ha])).elim
        right_inv := fun a ↦ by
          dsimp only
          split
          next b hb =>
            rw [φ.apply_symm_apply] at hb
            exact (Option.some.inj hb).symm
          next hb =>
            rw [φ.apply_symm_apply] at hb
            cases hb }
    let H' : SimpleGraph U' := H.comap ψ
    let eH : H ≃g H' :=
      { toEquiv := ψ.symm, map_rel_iff' := fun {a b} ↦ by simp [H'] }
    have hH' : IsH0Constructible H' := ih eH
    have hφz : φ z = none := φ.apply_symm_apply none
    have hφ_val : ∀ (w : V₂) (hw : w ≠ z), φ w = some (ψ ⟨w, hw⟩) := fun w hw ↦ by
      dsimp only [ψ, Equiv.coe_fn_mk]
      split
      next a ha => exact ha
      next ha => exact (hw (by rw [← φ.symm_apply_apply w, ha])).elim
    let φ' : G₂ ≃g H'.hennebergZeroExt (ψ.symm u₀) (ψ.symm v₀) :=
      { toFun := fun w ↦ if hw : w = z then none else some ⟨w, hw⟩
        invFun := fun | none => z | some w => w.1
        left_inv := fun w ↦ by by_cases hw : w = z <;> simp [hw]
        right_inv := fun
          | none => by simp
          | some w => by
            change (if hw : w.1 = z then none else some ⟨w.1, hw⟩) = some w
            simp [w.2]
        map_rel_iff' := fun {x y} ↦ by
          simp only [Equiv.coe_fn_mk]; split_ifs with hx hy hy'
          · subst hx hy; simp
          · rw [hennebergZeroExt_adj_none_some, ← φ.map_rel_iff, hx, hφz, hφ_val y hy,
              hennebergZeroExt_adj_none_some]
            exact or_congr ψ.eq_symm_apply ψ.eq_symm_apply
          · rw [hennebergZeroExt_adj_some_none, ← φ.map_rel_iff, hy', hφz, hφ_val x hx,
              hennebergZeroExt_adj_some_none]
            exact or_congr ψ.eq_symm_apply ψ.eq_symm_apply
          · rw [hennebergZeroExt_adj_some_some, ← φ.map_rel_iff, hφ_val x hx, hφ_val y hy',
              hennebergZeroExt_adj_some_some]
            rfl }
    exact IsH0Constructible.step hH' (ψ.symm u₀) (ψ.symm v₀) (ψ.symm.injective.ne huv) G₂ ⟨φ'⟩

/-- Equivalence invariance of `IsH0Constructible` along a graph isomorphism. -/
theorem isH0Constructible_iff_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : IsH0Constructible G₁ ↔ IsH0Constructible G₂ :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Henneberg `0`-extension preserves `(H0)`-constructibility. -/
theorem IsH0Constructible.hennebergZeroExt {U : Type*} {H : SimpleGraph U}
    (hH : IsH0Constructible H) {u v : U} (huv : u ≠ v) :
    IsH0Constructible (H.hennebergZeroExt u v) :=
  IsH0Constructible.step hH u v huv _ ⟨SimpleGraph.Iso.refl⟩

/-- Every `(H0)`-constructible graph has a finite vertex type. -/
theorem IsH0Constructible.finite {V : Type*} {G : SimpleGraph V} (hG : IsH0Constructible G) :
    Finite V := by
  induction hG with
  | base _ h => obtain ⟨e⟩ := h; exact Finite.of_equiv (Fin 2) e.toEquiv.symm
  | @step U _ _ _ _ _ _ _ h ih =>
    obtain ⟨e⟩ := h; have : Finite U := ih; exact Finite.of_equiv _ e.toEquiv.symm

/-- Every `(H0)`-constructible graph has a nonempty vertex type. -/
theorem IsH0Constructible.nonempty {V : Type*} {G : SimpleGraph V} (hG : IsH0Constructible G) :
    Nonempty V := by
  induction hG with
  | base _ h => obtain ⟨e⟩ := h; exact ⟨e.symm 0⟩
  | step _ _ _ _ _ h _ => obtain ⟨e⟩ := h; exact ⟨e.symm none⟩

/-- Every `(H0)`-constructible graph is connected. -/
theorem IsH0Constructible.connected {V : Type*} {G : SimpleGraph V} (hG : IsH0Constructible G) :
    G.Connected := by
  induction hG with
  | base _ h => obtain ⟨e⟩ := h; exact e.symm.connected_iff.mp connected_top
  | @step _ _ H _ u v _ _ h ih =>
    obtain ⟨e⟩ := h
    refine e.symm.connected_iff.mp
      ((connected_iff_exists_forall_reachable _).mpr ⟨none, fun x ↦ ?_⟩)
    cases x with
    | none => exact Reachable.refl none
    | some y =>
      have hu : (H.hennebergZeroExt u v).Adj none (some u) := by simp
      obtain ⟨w⟩ := ih.preconnected u y
      exact hu.reachable.trans
        ⟨w.map ⟨Option.some, fun h' ↦ (hennebergZeroExt_adj_some_some H u v _ _).mpr h'⟩⟩

private lemma isLamanGraph_aux {V : Type*} {G : SimpleGraph V} (hG : IsH0Constructible G) :
    ∀ (inst : Fintype V), @SimpleGraph.IsLamanGraph V inst G := by
  induction hG with
  | base _ h =>
    intro inst; obtain ⟨e⟩ := h; exact e.isLamanGraph_iff.mpr isLamanGraph_top_fin_two
  | @step U _ H hH u v huv _ h ih =>
    intro inst; obtain ⟨e⟩ := h
    have : Finite U := hH.finite
    let instU : Fintype U := Fintype.ofFinite U
    have hHL := ih instU
    exact e.isLamanGraph_iff.mpr ((isLamanGraph_hennebergZeroExt_iff H hHL.1 huv).mpr hHL)

/-- Every `(H0)`-constructible graph is a Laman graph (`(2, 3)`-tight). -/
theorem IsH0Constructible.isLamanGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsH0Constructible G) : G.IsLamanGraph :=
  isLamanGraph_aux hG ‹Fintype V›

/-- Every `(H0)`-constructible graph is `(2, 3)`-sparse. -/
theorem IsH0Constructible.isLamanSparse {V : Type*} {G : SimpleGraph V}
    (hG : IsH0Constructible G) : G.IsLamanSparse := by
  have : Finite V := hG.finite
  let _ : Fintype V := Fintype.ofFinite V
  exact hG.isLamanGraph.2.1

/-- Every `(H0)`-constructible graph has at least two vertices. -/
theorem IsH0Constructible.two_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsH0Constructible G) : 2 ≤ Fintype.card V := hG.isLamanGraph.1

/-- Every `(H0)`-constructible graph has `2 * |V| - 3` edges. -/
theorem IsH0Constructible.card_edgeSet_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsH0Constructible G) : Nat.card G.edgeSet = 2 * Fintype.card V - 3 := hG.isLamanGraph.2.2

/-- Every `(H0)`-constructible graph has at least one vertex of degree at most `2`. -/
theorem IsH0Constructible.exists_degree_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsH0Constructible G) : ∃ v : V, G.degree v ≤ 2 := by
  classical
  cases hG with
  | base _ h =>
    obtain ⟨e⟩ := h
    refine ⟨e.symm 0, ?_⟩
    rw [← e.degree_eq (e.symm 0), RelIso.apply_symm_apply]
    decide
  | @step U _ H hH u v huv _ h =>
    obtain ⟨e⟩ := h
    have : Finite U := hH.finite
    let _ : Fintype U := Fintype.ofFinite U
    refine ⟨e.symm none, ?_⟩
    rw [← e.degree_eq (e.symm none), RelIso.apply_symm_apply]
    have hsub : (H.hennebergZeroExt u v).neighborFinset none ⊆ {some u, some v} := by
      intro x hx; rw [mem_neighborFinset] at hx
      cases x with
      | none => simp at hx
      | some w => simp only [hennebergZeroExt_adj_none_some] at hx; simp [hx]
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma vertexOrdering_of_isH0Constructible {V : Type*} {G : SimpleGraph V}
    (hG : IsH0Constructible G) :
    ∃ (r : ℕ) (hr : 1 ≤ r) (σ : Fin (r + 1) ≃ V),
      G.Adj (σ ⟨0, by omega⟩) (σ ⟨1, by omega⟩) ∧
      ∀ (i : ℕ), 1 ≤ i → ∀ (hir : i < r),
        {j : Fin (i + 1) | G.Adj (σ ⟨j.1, by omega⟩) (σ ⟨i + 1, by omega⟩)}.ncard = 2 := by
  classical
  induction hG with
  | base _ h =>
    obtain ⟨e⟩ := h
    refine ⟨1, le_rfl, e.symm.toEquiv, ?_, fun i hi hir ↦ by omega⟩
    exact e.symm.map_rel_iff.mpr (by decide)
  | @step U _ H hH u v huv G' h ih =>
    obtain ⟨e⟩ := h
    have : Finite U := hH.finite
    let _ : Fintype U := Fintype.ofFinite U
    obtain ⟨r, hr, σH, hadj01, hstep⟩ := ih
    let σ0 : Fin (r + 2) ≃ Option U :=
      { toFun := fun k ↦ if hk : k.1 < r + 1 then some (σH ⟨k.1, hk⟩) else none
        invFun := fun
          | some x => ⟨(σH.symm x).1, Nat.lt_succ_of_lt (σH.symm x).2⟩
          | none => Fin.last (r + 1)
        left_inv := fun k ↦ by
          by_cases hk : k.1 < r + 1
          · simp [hk]
          · simp only [hk, ↓reduceDIte, Fin.ext_iff, Fin.val_last]
            have := k.2; omega
        right_inv := fun
          | some x => by
            have hlt : (σH.symm x).1 < r + 1 := (σH.symm x).2
            simp [hlt]
          | none => by simp }
    refine ⟨r + 1, by omega, σ0.trans e.symm.toEquiv, ?_, fun i hi hir ↦ ?_⟩
    · dsimp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, σ0, Equiv.coe_fn_mk]
      rw [e.symm.map_rel_iff]
      split_ifs <;> try omega
      rw [hennebergZeroExt_adj_some_some]
      exact hadj01
    · by_cases hir' : i < r
      · dsimp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv]
        have heq : {j : Fin (i + 1) |
            G'.Adj (e.symm (σ0 ⟨j.1, by omega⟩)) (e.symm (σ0 ⟨i + 1, by omega⟩))} =
            {j : Fin (i + 1) |
              H.Adj (σH ⟨j.1, by omega⟩) (σH ⟨i + 1, by omega⟩)} := by
          ext j
          simp only [Set.mem_ofPred_eq, σ0, Equiv.coe_fn_mk]
          rw [e.symm.map_rel_iff]
          split_ifs <;> try omega
          rw [hennebergZeroExt_adj_some_some]
        rw [heq]; exact hstep i hi hir'
      · have hi_eq : i = r := by omega
        dsimp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv]
        let u' : Fin (i + 1) := ⟨(σH.symm u).1, by have := (σH.symm u).2; omega⟩
        let v' : Fin (i + 1) := ⟨(σH.symm v).1, by have := (σH.symm v).2; omega⟩
        have huv' : u' ≠ v' := fun h ↦
          (σH.symm.injective.ne huv) (Fin.ext (Fin.mk.inj h))
        have heq : {j : Fin (i + 1) |
            G'.Adj (e.symm (σ0 ⟨j.1, by omega⟩)) (e.symm (σ0 ⟨i + 1, by omega⟩))} =
            {u', v'} := by
          ext j
          simp only [Set.mem_ofPred_eq, σ0, Equiv.coe_fn_mk]
          rw [e.symm.map_rel_iff]
          split_ifs with h1 h2 h3
          · omega
          · rw [hennebergZeroExt_adj_some_none, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact or_congr
              ⟨fun h ↦ Fin.ext (by dsimp only [u']; rw [← h]; simp),
               fun h ↦ by
                 have hj : (⟨j.1, h1⟩ : Fin (r + 1)) = σH.symm u :=
                   Fin.ext (congrArg (Fin.val (n := i + 1)) h)
                 rw [hj]; exact σH.apply_symm_apply u⟩
              ⟨fun h ↦ Fin.ext (by dsimp only [v']; rw [← h]; simp),
               fun h ↦ by
                 have hj : (⟨j.1, h1⟩ : Fin (r + 1)) = σH.symm v :=
                   Fin.ext (congrArg (Fin.val (n := i + 1)) h)
                 rw [hj]; exact σH.apply_symm_apply v⟩
          · have := j.2; omega
          · have := j.2; omega
        rw [heq, Set.ncard_pair huv']

/-- **Vertex-Ordering Characterization of `(H0)`-Constructibility**: a graph `G` on `V` is
`(H0)`-constructible iff `V` admits an ordering `σ : Fin (r + 1) ≃ V` (`r ≥ 1`) starting with an
edge `G.Adj (σ 0) (σ 1)` in which each subsequent vertex `σ (i + 1)` has exactly two neighbors among
`{σ 0, ..., σ i}`. -/
theorem isH0Constructible_iff_vertexOrdering {V : Type*} (G : SimpleGraph V) :
    IsH0Constructible G ↔
      ∃ (r : ℕ) (hr : 1 ≤ r) (σ : Fin (r + 1) ≃ V),
        G.Adj (σ ⟨0, by omega⟩) (σ ⟨1, by omega⟩) ∧
        ∀ (i : ℕ), 1 ≤ i → ∀ (hir : i < r),
          {j : Fin (i + 1) | G.Adj (σ ⟨j.1, by omega⟩) (σ ⟨i + 1, by omega⟩)}.ncard = 2 := by
  classical
  constructor
  · exact vertexOrdering_of_isH0Constructible
  · rintro ⟨r, hr, σ, hadj01, hstep⟩
    induction r using Nat.strong_induction_on generalizing V with
    | ind r ih =>
      by_cases hr1 : r = 1
      · subst hr1
        refine IsH0Constructible.base G ⟨⟨σ.symm, fun {a b} ↦ ?_⟩⟩
        rw [← Equiv.apply_symm_apply σ a, ← Equiv.apply_symm_apply σ b]
        generalize σ.symm a = ia
        generalize σ.symm b = ib
        fin_cases ia <;> fin_cases ib
        · simp
        · simpa using hadj01
        · simpa using hadj01.symm
        · simp
      · have hr2 : 2 ≤ r := by omega
        let z : V := σ ⟨r, by omega⟩
        let V' : Set V := {x : V | x ≠ z}
        let G' := G.induce V'
        let σ' : Fin r ≃ V' :=
          { toFun := fun k ↦ ⟨σ ⟨k.1, by omega⟩, fun heq ↦ by
              have h1 := Fin.mk.inj (σ.injective heq); omega⟩
            invFun := fun x ↦ ⟨(σ.symm x.1).1, by
              have hne : σ.symm x.1 ≠ ⟨r, by omega⟩ := fun heq ↦
                x.2 (by rw [← σ.apply_symm_apply x.1, heq])
              have hne_val : (σ.symm x.1).1 ≠ r := fun h ↦ hne (Fin.ext h)
              have hlt := (σ.symm x.1).2; omega⟩
            left_inv := fun k ↦ by ext; simp
            right_inv := fun x ↦ by ext; simp }
        have heq_r : r - 1 + 1 = r := by omega
        have hG' : IsH0Constructible G' := by
          refine ih (r - 1) (by omega) G' (by omega) ((Fin.castOrderIso heq_r).toEquiv.trans σ')
            ?_ fun i hi hir ↦ ?_
          · exact hadj01
          · exact hstep i hi (by omega)
        have h2 := hstep (r - 1) (by omega) (by omega)
        let S₀ : Set (Fin r) := {j : Fin r | G.Adj (σ ⟨j.1, by omega⟩) z}
        let eFin : Fin (r - 1 + 1) ≃ Fin r := (Fin.castOrderIso heq_r).toEquiv
        have hS₀_img : S₀ = eFin ''
            {j : Fin (r - 1 + 1) | G.Adj (σ ⟨j.1, by omega⟩) (σ ⟨r - 1 + 1, by omega⟩)} := by
          ext j
          simp only [S₀, Set.mem_image, Set.mem_ofPred_eq]
          refine ⟨fun hj ↦ ⟨eFin.symm j, ?_, by simp⟩, fun ⟨k, hk, hkj⟩ ↦ ?_⟩
          · have hσ : σ ⟨r - 1 + 1, by omega⟩ = z :=
              congrArg σ (Fin.ext heq_r)
            rw [hσ]
            simpa [eFin] using hj
          · have hσ : σ ⟨r - 1 + 1, by omega⟩ = z :=
              congrArg σ (Fin.ext heq_r)
            rw [← hkj]
            rw [hσ] at hk
            simpa [eFin] using hk
        have hS₀_card : S₀.ncard = 2 := by
          rw [hS₀_img, Set.ncard_image_of_injective _ eFin.injective, h2]
        obtain ⟨u₁, u₂, hu₁₂, hS₀_eq⟩ := Set.ncard_eq_two.mp hS₀_card
        have he_iso : G ≃g G'.hennebergZeroExt (σ' u₁) (σ' u₂) :=
          { toFun := fun x ↦ if hx : x = z then none else some ⟨x, hx⟩
            invFun := fun | none => z | some y => y.1
            left_inv := fun x ↦ by by_cases hx : x = z <;> simp [hx]
            right_inv := fun
              | none => by simp
              | some y => by
                have hyz : y.1 ≠ z := y.2
                change (if hx : y.1 = z then none else some ⟨y.1, hx⟩) = some y
                simp [hyz]
            map_rel_iff' := fun {x y} ↦ by
              simp only [Equiv.coe_fn_mk]; split_ifs with hx hy hy'
              · subst hx hy; simp
              · rw [hennebergZeroExt_adj_none_some]
                have hy_mem : G.Adj z y ↔ σ'.symm ⟨y, hy⟩ ∈ S₀ := by
                  simp only [S₀, Set.mem_ofPred_eq]
                  have he : σ ⟨(σ'.symm ⟨y, hy⟩).1, by omega⟩ = y := by simp [σ']
                  rw [he]
                  exact adj_comm G z y
                rw [hx, hy_mem, hS₀_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
                exact or_congr σ'.symm_apply_eq.symm σ'.symm_apply_eq.symm
              · rw [hennebergZeroExt_adj_some_none]
                have hx_mem : G.Adj x z ↔ σ'.symm ⟨x, hx⟩ ∈ S₀ := by
                  simp only [S₀, Set.mem_ofPred_eq]
                  have he : σ ⟨(σ'.symm ⟨x, hx⟩).1, by omega⟩ = x := by simp [σ']
                  rw [he]
                rw [hy', hx_mem, hS₀_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
                exact or_congr σ'.symm_apply_eq.symm σ'.symm_apply_eq.symm
              · rw [hennebergZeroExt_adj_some_some]; rfl }
        exact IsH0Constructible.step hG' (σ' u₁) (σ' u₂) (σ'.injective.ne hu₁₂) G ⟨he_iso⟩

private lemma induceEdgeSet_prefix_step {V : Type*} (G : SimpleGraph V) {r : ℕ}
    (σ : Fin (r + 1) ≃ V) (i : Fin r) :
    induceEdgeSet G (σ '' {k : Fin (r + 1) | k.1 ≤ i.1 + 1}) =
      induceEdgeSet G (σ '' {k : Fin (r + 1) | k.1 ≤ i.1}) ∪
        {e ∈ G.edgeSet | ∃ j : Fin (i.1 + 1), e = s(σ ⟨j.1, by omega⟩, σ ⟨i.1 + 1, by omega⟩)} := by
  ext e
  simp only [mem_induceEdgeSet_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨heG, he_mem⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨kx, hkx, rfl⟩ := he_mem x (Sym2.mem_mk_left x y)
      obtain ⟨ky, hky, rfl⟩ := he_mem y (Sym2.mem_mk_right _ y)
      have hne : kx ≠ ky := fun h ↦ G.ne_of_adj (G.mem_edgeSet.mp heG) (congrArg σ h)
      rcases lt_or_eq_of_le (show kx.1 ≤ i.1 + 1 from hkx) with hx_lt | hx_eq <;>
        rcases lt_or_eq_of_le (show ky.1 ≤ i.1 + 1 from hky) with hy_lt | hy_eq
      · exact Or.inl ⟨heG, fun v hv ↦ by
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact ⟨kx, by omega, rfl⟩
          · exact ⟨ky, by omega, rfl⟩⟩
      · refine Or.inr ⟨heG, ⟨kx.1, by omega⟩, ?_⟩
        rw [show ky = ⟨i.1 + 1, by omega⟩ from Fin.ext hy_eq]
      · refine Or.inr ⟨heG, ⟨ky.1, by omega⟩, ?_⟩
        rw [Sym2.eq_swap, show kx = ⟨i.1 + 1, by omega⟩ from Fin.ext hx_eq]
      · exact (hne (Fin.ext (hx_eq.trans hy_eq.symm))).elim
  · rintro (⟨heG, he_mem⟩ | ⟨heG, j, rfl⟩)
    · refine ⟨heG, fun v hv ↦ ?_⟩
      obtain ⟨k, hk, rfl⟩ := he_mem v hv
      exact ⟨k, by change k.1 ≤ i.1 at hk; omega, rfl⟩
    · refine ⟨heG, fun v hv ↦ ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨⟨j.1, by omega⟩, by change j.1 ≤ i.1 + 1; omega, rfl⟩
      · exact ⟨⟨i.1 + 1, by omega⟩, by change i.1 + 1 ≤ i.1 + 1; omega, rfl⟩

/-- **Cumulative Induced-Edge-Set Characterization of `(H0)`-Constructibility**: a graph `G`
is `(H0)`-constructible iff `V` admits an ordering `σ : Fin (r + 1) ≃ V` (`r ≥ 1`) and a partition
`S : Fin r → Set (Sym2 V)` into `{s(σ 0, σ 1)}` and edge-pairs incident to `σ (i + 1)` from
earlier vertices such that `⋃ j ≤ i, S j = induceEdgeSet G (σ '' {k | k.1 ≤ i.1 + 1})`. -/
theorem isH0Constructible_iff_cumulativeEdgePartition {V : Type*} (G : SimpleGraph V) :
    IsH0Constructible G ↔
      ∃ (r : ℕ) (hr : 1 ≤ r) (σ : Fin (r + 1) ≃ V) (S : Fin r → Set (Sym2 V)),
        (S ⟨0, hr⟩ = {s(σ ⟨0, by omega⟩, σ ⟨1, by omega⟩)} ∧
          G.Adj (σ ⟨0, by omega⟩) (σ ⟨1, by omega⟩)) ∧
        (∀ i : Fin r, 1 ≤ i.1 → ∃ u₁ u₂ : Fin (i.1 + 1), u₁ ≠ u₂ ∧
          S i = {s(σ ⟨u₁.1, by omega⟩, σ ⟨i.1 + 1, by omega⟩),
                 s(σ ⟨u₂.1, by omega⟩, σ ⟨i.1 + 1, by omega⟩)}) ∧
        (∀ i : Fin r, ⋃ j ≤ i, S j =
          induceEdgeSet G (σ '' {k : Fin (r + 1) | k.1 ≤ i.1 + 1})) := by
  classical
  rw [isH0Constructible_iff_vertexOrdering]
  constructor
  · rintro ⟨r, hr, σ, hadj01, hstep⟩
    let S : Fin r → Set (Sym2 V) := fun i ↦
      if i.1 = 0 then {s(σ ⟨0, by omega⟩, σ ⟨1, by omega⟩)}
      else {e ∈ G.edgeSet | ∃ j : Fin (i.1 + 1), e = s(σ ⟨j.1, by omega⟩, σ ⟨i.1 + 1, by omega⟩)}
    refine ⟨r, hr, σ, S, ⟨by simp [S], hadj01⟩, fun i hi ↦ ?_, fun i ↦ ?_⟩
    · have h2 := hstep i.1 hi i.2
      obtain ⟨u₁, u₂, hu₁₂, hu_eq⟩ := Set.ncard_eq_two.mp h2
      refine ⟨u₁, u₂, hu₁₂, ?_⟩
      have hu₁_mem : u₁ ∈ {j : Fin (i.1 + 1) |
          G.Adj (σ ⟨j.1, by omega⟩) (σ ⟨i.1 + 1, by omega⟩)} := hu_eq ▸ Set.mem_insert u₁ {u₂}
      have hu₂_mem : u₂ ∈ {j : Fin (i.1 + 1) |
          G.Adj (σ ⟨j.1, by omega⟩) (σ ⟨i.1 + 1, by omega⟩)} :=
        hu_eq ▸ Set.mem_insert_of_mem u₁ rfl
      ext e
      have hne0 : i.1 ≠ 0 := by omega
      simp only [S, hne0, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨heG, j, rfl⟩
        have hj : j ∈ {j : Fin (i.1 + 1) | G.Adj (σ ⟨j.1, by omega⟩) (σ ⟨i.1 + 1, by omega⟩)} :=
          G.mem_edgeSet.mp heG
        rw [hu_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
        exact hj.imp (fun h ↦ by subst h; rfl) (fun h ↦ by subst h; rfl)
      · rintro (rfl | rfl)
        · exact ⟨G.mem_edgeSet.mpr hu₁_mem, u₁, rfl⟩
        · exact ⟨G.mem_edgeSet.mpr hu₂_mem, u₂, rfl⟩
    · rcases i with ⟨m, hm⟩
      induction m with
      | zero =>
        have hpref : (⋃ j ≤ (⟨0, hm⟩ : Fin r), S j) = S ⟨0, hm⟩ := by
          ext e; simp only [Set.mem_iUnion₂, exists_prop]
          exact ⟨fun ⟨j, hj, he⟩ ↦ (Fin.ext (Nat.le_zero.mp hj) : j = ⟨0, hm⟩) ▸ he,
            fun he ↦ ⟨⟨0, hm⟩, le_rfl, he⟩⟩
        rw [hpref]; simp only [S, ↓reduceIte]
        ext e; simp only [Set.mem_singleton_iff, mem_induceEdgeSet_iff, Set.mem_image]
        constructor
        · rintro rfl
          refine ⟨G.mem_edgeSet.mpr hadj01, fun v hv ↦ ?_⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact ⟨⟨0, by omega⟩, by simp, rfl⟩
          · exact ⟨⟨1, by omega⟩, by simp, rfl⟩
        · rintro ⟨heG, he_mem⟩
          induction e using Sym2.inductionOn with
          | _ x y =>
            obtain ⟨kx, hkx, rfl⟩ := he_mem x (Sym2.mem_mk_left x y)
            obtain ⟨ky, hky, rfl⟩ := he_mem y (Sym2.mem_mk_right _ y)
            have hne : kx ≠ ky := fun h ↦ G.ne_of_adj (G.mem_edgeSet.mp heG) (congrArg σ h)
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkx with h0 | h1 <;>
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hky with h0' | h1'
            · exact (hne (Fin.ext (h0.trans h0'.symm))).elim
            · rw [show kx = ⟨0, by omega⟩ from Fin.ext h0,
                show ky = ⟨1, by omega⟩ from Fin.ext h1']
            · rw [Sym2.eq_swap, show ky = ⟨0, by omega⟩ from Fin.ext h0',
                show kx = ⟨1, by omega⟩ from Fin.ext h1]
            · exact (hne (Fin.ext (h1.trans h1'.symm))).elim
      | succ k ih =>
        have hsplit : (⋃ j ≤ (⟨k + 1, hm⟩ : Fin r), S j) =
            (⋃ j ≤ (⟨k, Nat.lt_of_succ_lt hm⟩ : Fin r), S j) ∪ S ⟨k + 1, hm⟩ := by
          ext e; simp only [Set.mem_iUnion, Set.mem_union, exists_prop, Fin.le_def]
          constructor
          · rintro ⟨j, hj, he⟩
            rcases Nat.lt_or_eq_of_le hj with hlt | heq
            · exact Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, he⟩
            · exact Or.inr ((Fin.ext heq : j = ⟨k + 1, hm⟩) ▸ he)
          · rintro (⟨j, hj, he⟩ | he)
            · exact ⟨j, Nat.le_succ_of_le hj, he⟩
            · exact ⟨⟨k + 1, hm⟩, le_rfl, he⟩
        rw [hsplit, ih (Nat.lt_of_succ_lt hm),
          induceEdgeSet_prefix_step G σ ⟨k + 1, hm⟩]
        simp [S]
  · rintro ⟨r, hr, σ, S, ⟨_, hadj01⟩, hSi, hSunion⟩
    refine ⟨r, hr, σ, hadj01, fun i hi hir ↦ ?_⟩
    let i' : Fin r := ⟨i, hir⟩
    obtain ⟨u₁, u₂, hu₁₂, hSi'⟩ := hSi i' hi
    have hsub_union : S i' ⊆ induceEdgeSet G (σ '' {k : Fin (r + 1) | k.1 ≤ i + 1}) := by
      rw [← hSunion i']
      exact Set.subset_iUnion_of_subset i' (Set.subset_iUnion_of_subset le_rfl Subset.rfl)
    have he₁_adj : G.Adj (σ ⟨u₁.1, by omega⟩) (σ ⟨i + 1, by omega⟩) :=
      G.mem_edgeSet.mp (hsub_union (hSi' ▸ Set.mem_insert _ _)).1
    have he₂_adj : G.Adj (σ ⟨u₂.1, by omega⟩) (σ ⟨i + 1, by omega⟩) :=
      G.mem_edgeSet.mp (hsub_union (hSi' ▸ Set.mem_insert_of_mem _ rfl)).1
    have hset_eq : {j : Fin (i + 1) | G.Adj (σ ⟨j.1, by omega⟩) (σ ⟨i + 1, by omega⟩)} =
        {u₁, u₂} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hadj
        have hmem_ind : s(σ ⟨j.1, by omega⟩, σ ⟨i + 1, by omega⟩) ∈
            induceEdgeSet G (σ '' {k : Fin (r + 1) | k.1 ≤ i + 1}) := by
          refine mem_induceEdgeSet_mk_iff.mpr ⟨hadj,
            ⟨⟨j.1, by omega⟩, by change j.1 ≤ i + 1; omega, rfl⟩,
            ⟨⟨i + 1, by omega⟩, by change i + 1 ≤ i + 1; omega, rfl⟩⟩
        rw [← hSunion i', Set.mem_iUnion₂] at hmem_ind
        obtain ⟨m, hmi, hm_mem⟩ := hmem_ind
        rcases lt_or_eq_of_le hmi with hmlt | rfl
        · have hm_ind : s(σ ⟨j.1, by omega⟩, σ ⟨i + 1, by omega⟩) ∈
              induceEdgeSet G (σ '' {k : Fin (r + 1) | k.1 ≤ m.1 + 1}) := by
            rw [← hSunion m]; exact Set.mem_iUnion₂.mpr ⟨m, le_rfl, hm_mem⟩
          obtain ⟨k, hk, hkeq⟩ := hm_ind.2 (σ ⟨i + 1, by omega⟩) (Sym2.mem_mk_right _ _)
          have hfin := Fin.mk.inj (σ.injective hkeq)
          have : m.1 < i := hmlt
          change k.1 ≤ m.1 + 1 at hk; omega
        · rw [hSi'] at hm_mem
          rcases hm_mem with heq | heq
          · left; exact Fin.ext (Fin.mk.inj (σ.injective (eq_of_sym2_mk_eq_left
              (fun h ↦ G.ne_of_adj he₁_adj h.symm)
              (Sym2.eq_swap.trans heq))))
          · right; exact Fin.ext (Fin.mk.inj (σ.injective (eq_of_sym2_mk_eq_left
              (fun h ↦ G.ne_of_adj he₂_adj h.symm)
              (Sym2.eq_swap.trans heq))))
      · rintro (rfl | rfl) <;> assumption
    rw [hset_eq, Set.ncard_pair hu₁₂]

private lemma isRainbowCircuitFree_le_two_of_iso {V₁ V₂ : Type*} [Finite V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    (h : ∃ c : Sym2 V₁ → ℕ, IsRainbowCircuitFree G₁.graphicMatroid c ∧
      ∀ k, (colorClass G₁.graphicMatroid c k).ncard ≤ 2) :
    ∃ c : Sym2 V₂ → ℕ, IsRainbowCircuitFree G₂.graphicMatroid c ∧
      ∀ k, (colorClass G₂.graphicMatroid c k).ncard ≤ 2 := by
  obtain ⟨c₁, hrcf₁, hcard₁⟩ := h
  let f : Sym2 V₁ ≃ Sym2 V₂ := Sym2.equivCongr e.toEquiv
  let c₂ : Sym2 V₂ → ℕ := c₁ ∘ f.symm
  refine ⟨c₂, isRainbowCircuitFree_iff_forall_isRainbowSet_indep.mpr fun X hXG hrb ↦ ?_,
    fun k ↦ ?_⟩
  · have hYG : f.symm '' X ⊆ G₁.edgeSet := by
      rintro y ⟨x, hxX, rfl⟩
      rw [Sym2.equivCongr_symm_apply]
      exact (e.symm.mapEdgeSet ⟨x, hXG hxX⟩).2
    have hYrb : IsRainbowSet c₁ (f.symm '' X) := by
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
      rw [hrb hx₁ hx₂ heq]
    have hY_acyc := (G₁.graphicMatroid_indep_iff.mp (hrcf₁.indep_of_isRainbowSet hYG hYrb)).2
    let emb : fromEdgeSet X →g fromEdgeSet (f.symm '' X) :=
      { toFun := e.symm
        map_rel' := fun {a b} hab ↦ by
          obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj X).mp hab
          refine (fromEdgeSet_adj _).mpr ⟨⟨s(a, b), hmem, ?_⟩, e.symm.toEquiv.injective.ne hne⟩
          rw [Sym2.equivCongr_symm_apply]; rfl }
    exact G₂.graphicMatroid_indep_iff.mpr ⟨hXG, hY_acyc.comap emb e.symm.toEquiv.injective⟩
  · have hsub : f.symm '' colorClass G₂.graphicMatroid c₂ k ⊆
        colorClass G₁.graphicMatroid c₁ k := by
      rintro _ ⟨x, ⟨hxG, hcx⟩, rfl⟩
      change c₁ (f.symm x) = k at hcx
      rw [Sym2.equivCongr_symm_apply] at hcx ⊢
      exact ⟨(e.symm.mapEdgeSet ⟨x, hxG⟩).2, hcx⟩
    have hfin : (colorClass G₁.graphicMatroid c₁ k).Finite :=
      G₁.edgeSet.toFinite.subset (colorClass_subset_ground _ _ _)
    rw [← Set.ncard_image_of_injective (colorClass G₂.graphicMatroid c₂ k) f.symm.injective]
    exact (Set.ncard_le_ncard hsub hfin).trans (hcard₁ k)

/-- **Forward Direction of the `(H0)` Coloring Characterization**: every `(H0)`-constructible graph
`G` admits a rainbow circuit-free coloring of `G.graphicMatroid` in which every color class has size
at most `2`. -/
theorem IsH0Constructible.exists_isRainbowCircuitFree_le_two {V : Type*} {G : SimpleGraph V}
    (hG : IsH0Constructible G) :
    ∃ c : Sym2 V → ℕ, IsRainbowCircuitFree G.graphicMatroid c ∧
      ∀ k, (colorClass G.graphicMatroid c k).ncard ≤ 2 := by
  classical
  induction hG with
  | base _ h =>
    obtain ⟨e⟩ := h
    refine isRainbowCircuitFree_le_two_of_iso e.symm ⟨fun _ ↦ 0, ?_, fun k ↦ ?_⟩
    · refine isRainbowCircuitFree_iff_forall_isRainbowSet_indep.mpr fun X hXG _ ↦
        (⊤ : SimpleGraph (Fin 2)).graphicMatroid_indep_iff.mpr ⟨hXG, ?_⟩
      exact (SimpleGraph.IsAcyclic.of_card_le_two (by simp)).anti le_top
    · have hle : (colorClass (⊤ : SimpleGraph (Fin 2)).graphicMatroid (fun _ ↦ 0) k).ncard ≤
          (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard :=
        Set.ncard_le_ncard (colorClass_subset_ground _ _ _)
          (⊤ : SimpleGraph (Fin 2)).edgeSet.toFinite
      have hedge : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
        rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide
      omega
  | @step U _ H hH u v _ _ h ih =>
    obtain ⟨e⟩ := h
    have : Finite U := hH.finite
    obtain ⟨cH, hrcfH, hcardH⟩ := ih
    let K : Finset ℕ := (cH '' H.edgeSet).toFinite.toFinset
    let fresh : ℕ := K.sup id + 1
    have hlt_fresh : ∀ e₀ ∈ H.edgeSet, cH e₀ < fresh := fun e₀ he₀ ↦ by
      have hmem : cH e₀ ∈ K := ((cH '' H.edgeSet).toFinite.mem_toFinset).mpr ⟨e₀, he₀, rfl⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem)
    let c : Sym2 (Option _) → ℕ := Sym2.lift
      ⟨fun x y ↦ match x, y with
        | some a, some b => cH s(a, b)
        | _, _ => fresh,
       fun x y ↦ by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩
    refine isRainbowCircuitFree_le_two_of_iso e.symm ⟨c, ?_, fun k ↦ ?_⟩
    · refine isRainbowCircuitFree_iff_forall_isRainbowSet_indep.mpr fun X hXG hrb ↦
        (H.hennebergZeroExt u v).graphicMatroid_indep_iff.mpr ⟨hXG, ?_⟩
      by_contra hnot_acyc
      obtain ⟨w, p, hp⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot_acyc
      by_cases hnone : none ∈ p.support
      · have hnc2 := hp.ncard_neighborSet_toSubgraph_eq_two hnone
        obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq
          (by rw [hnc2] : 2 ≤ (p.toSubgraph.neighborSet none).ncard)
        obtain ⟨z₁, z₂, hz₁₂, rfl⟩ := Set.ncard_eq_two.mp hTcard
        have hadj₁ : p.toSubgraph.Adj none z₁ := hTS (Set.mem_insert _ _)
        have hadj₂ : p.toSubgraph.Adj none z₂ := hTS (Set.mem_insert_of_mem _ rfl)
        have he₁ : s(none, z₁) ∈ X :=
          ((edgeSet_fromEdgeSet_of_subset hXG) ▸ p.edges_subset_edgeSet
            (Walk.adj_toSubgraph_iff_mem_edges.mp hadj₁))
        have he₂ : s(none, z₂) ∈ X :=
          ((edgeSet_fromEdgeSet_of_subset hXG) ▸ p.edges_subset_edgeSet
            (Walk.adj_toSubgraph_iff_mem_edges.mp hadj₂))
        have hne_e : s(none, z₁) ≠ s(none, z₂) := fun heq ↦ hz₁₂ <|
          eq_of_sym2_mk_eq_left
            ((fromEdgeSet X).ne_of_adj (p.toSubgraph.adj_sub hadj₂))
            (heq.trans Sym2.eq_swap)
        have hce : c s(none, z₁) = c s(none, z₂) := by
          cases z₁ <;> cases z₂ <;> rfl
        exact hne_e (hrb he₁ he₂ hce)
      · let X₀ : Set (Sym2 _) := Sym2.map Option.some ⁻¹' X ∩ H.edgeSet
        have hX₀_rb : IsRainbowSet cH X₀ := fun e₁ he₁ e₂ he₂ heq ↦ by
          have hc₁ : c (Sym2.map Option.some e₁) = cH e₁ := by
            induction e₁ using Sym2.inductionOn with | _ a b => rfl
          have hc₂ : c (Sym2.map Option.some e₂) = cH e₂ := by
            induction e₂ using Sym2.inductionOn with | _ a b => rfl
          exact Sym2.map.injective (Option.some_injective _)
            (hrb he₁.1 he₂.1 (hc₁.trans (heq.trans hc₂.symm)))
        have hX₀_acyc := (H.graphicMatroid_indep_iff.mp
          (hrcfH.indep_of_isRainbowSet inter_subset_right hX₀_rb)).2
        let hom : (fromEdgeSet X).induce {z : Option _ | z ≠ none} →g fromEdgeSet X₀ :=
          { toFun := fun ⟨z, hz⟩ ↦ match z with
              | some a => a
              | none => (hz rfl).elim
            map_rel' := fun {x y} hxy ↦ by
              rcases x with ⟨_ | a, ha⟩; · exact (ha rfl).elim
              rcases y with ⟨_ | b, hb⟩; · exact (hb rfl).elim
              obtain ⟨hmemX, hne_ab⟩ := (fromEdgeSet_adj X).mp (SimpleGraph.induce_adj.mp hxy)
              have hadj_ext := (H.hennebergZeroExt u v).mem_edgeSet.mp (hXG hmemX)
              rw [hennebergZeroExt_adj_some_some] at hadj_ext
              exact (fromEdgeSet_adj X₀).mpr ⟨⟨hmemX, H.mem_edgeSet.mpr hadj_ext⟩,
                fun heq ↦ hne_ab (congrArg Option.some heq)⟩ }
        have hhom_inj : Function.Injective hom := by
          rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ heq
          · exact (ha rfl).elim
          · exact (ha rfl).elim
          · exact (hb rfl).elim
          · change a = b at heq; subst heq; rfl
        have hsupp : ∀ z ∈ p.support, z ≠ none := fun z hz hzn ↦ hnone (hzn ▸ hz)
        let p_ind : ((fromEdgeSet X).induce {z : Option _ | z ≠ none}).Walk
            ⟨w, hsupp w p.start_mem_support⟩ ⟨w, hsupp w p.end_mem_support⟩ :=
          p.induce {z : Option _ | z ≠ none} hsupp
        have hp_ind : p_ind.IsCycle :=
          Walk.IsCycle.of_map (f := (Embedding.induce {z : Option _ | z ≠ none}).toHom)
            (by simpa [p_ind])
        exact hX₀_acyc.comap hom hhom_inj p_ind hp_ind
    · by_cases hk : k = fresh
      · subst hk
        have hsub : colorClass (H.hennebergZeroExt u v).graphicMatroid c fresh ⊆
            {s(none, some u), s(none, some v)} := by
          rintro e' ⟨he'G, hce'⟩
          induction e' using Sym2.inductionOn with
          | _ x y =>
            have hadj := (H.hennebergZeroExt u v).mem_edgeSet.mp he'G
            rcases x with _ | a <;> rcases y with _ | b
            · simp at hadj
            · rw [hennebergZeroExt_adj_none_some] at hadj
              rcases hadj with rfl | rfl <;> simp
            · rw [hennebergZeroExt_adj_some_none] at hadj
              rcases hadj with rfl | rfl <;> simp [Sym2.eq_swap]
            · rw [hennebergZeroExt_adj_some_some] at hadj
              have hlt := hlt_fresh s(a, b) (H.mem_edgeSet.mpr hadj)
              have hceq : c s(some a, some b) = cH s(a, b) := rfl
              omega
        have hfin : ({s(none, some u), s(none, some v)} : Set (Sym2 (Option _))).Finite :=
          (Set.finite_singleton _).insert _
        exact (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_insert_le _ _ |>.trans (by simp))
      · have hsub : colorClass (H.hennebergZeroExt u v).graphicMatroid c k ⊆
            Sym2.map Option.some '' colorClass H.graphicMatroid cH k := by
          rintro e' ⟨he'G, hce'⟩
          induction e' using Sym2.inductionOn with
          | _ x y =>
            have hadj := (H.hennebergZeroExt u v).mem_edgeSet.mp he'G
            rcases x with _ | a <;> rcases y with _ | b
            · simp at hadj
            · exact (hk hce'.symm).elim
            · exact (hk hce'.symm).elim
            · rw [hennebergZeroExt_adj_some_some] at hadj
              exact ⟨s(a, b), ⟨H.mem_edgeSet.mpr hadj, hce'⟩, rfl⟩
        have hfin : (Sym2.map Option.some '' colorClass H.graphicMatroid cH k).Finite :=
          (H.edgeSet.toFinite.subset (colorClass_subset_ground _ _ _)).image _
        exact (Set.ncard_le_ncard hsub hfin).trans
          ((Set.ncard_image_le
            (H.edgeSet.toFinite.subset (colorClass_subset_ground _ _ _))).trans (hcardH k))

end H0Constructibility

/-! ### 3. `3`-Prism Non-`(H0)` Laman Counterexample -/

section PrismCounterexample

/-- Boolean adjacency predicate for the `3`-prism graph on `Fin 6` (triangles `{0, 1, 2}` and
`{3, 4, 5}` joined by the matching `{0, 3}`, `{1, 4}`, `{2, 5}`). -/
def prismAdj (u v : Fin 6) : Bool :=
  u ≠ v &&
    ((u.1 < 3 && v.1 < 3) || (3 ≤ u.1 && 3 ≤ v.1) || (u.1 + 3 = v.1) || (v.1 + 3 = u.1))

/-- The `3`-prism graph on `Fin 6`: a `3`-regular Laman graph with `6` vertices and `9` edges that
is not `(H0)`-constructible. -/
def prismGraph : SimpleGraph (Fin 6) where
  Adj u v := prismAdj u v = true
  symm := ⟨by intro u v h; revert u v h; decide⟩
  loopless := ⟨by intro u h; revert u h; decide⟩

/-- Definitional unfolding of `prismGraph`. -/
theorem prismGraph_def (u v : Fin 6) : prismGraph.Adj u v = (prismAdj u v = true) := rfl

/-- Adjacency characterization for `prismGraph`. -/
@[simp, grind =]
theorem prismGraph_adj {u v : Fin 6} : prismGraph.Adj u v ↔ prismAdj u v = true := Iff.rfl

/-- Decidability of `prismGraph.Adj`. -/
instance instDecidableRelPrismGraphAdj : DecidableRel prismGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (prismAdj u v = true))

/-- Every vertex of `prismGraph` has degree `3`. -/
theorem prismGraph_degree_eq_three (v : Fin 6) : prismGraph.degree v = 3 := by
  decide +revert

/-- The edge finset of `prismGraph` has cardinality `9`. -/
theorem prismGraph_card_edgeFinset : prismGraph.edgeFinset.card = 9 := by decide

/-- `prismGraph` has `9 = 2 * 6 - 3` edges. -/
theorem prismGraph_card_edgeSet :
    Nat.card prismGraph.edgeSet = 2 * Fintype.card (Fin 6) - 3 := by
  rw [Nat.card_eq_fintype_card, card_edgeSet, prismGraph_card_edgeFinset]
  decide

private lemma card_edgeSet_induce_le_three_prism {S : Finset (Fin 6)} (h2 : 2 ≤ S.card)
    (h3 : S.card ≤ 3) :
    Nat.card (prismGraph.induce (S : Set (Fin 6))).edgeSet ≤ 2 * S.card - 3 := by
  classical
  have hle : Nat.card (prismGraph.induce (S : Set (Fin 6))).edgeSet ≤
      (Fintype.card (S : Set (Fin 6))).choose 2 := by
    rw [Nat.card_eq_fintype_card, card_edgeSet]
    exact (prismGraph.induce (S : Set (Fin 6))).card_edgeFinset_le_card_choose_two
  have hc : Fintype.card (S : Set (Fin 6)) = S.card := Fintype.card_coe S
  rw [hc] at hle
  interval_cases hS : S.card <;> norm_num at hle ⊢ <;> omega

private lemma card_induce_edgeSet_le_sdiff_finset (S : Finset (Fin 6))
    (E₀ : Finset (Sym2 (Fin 6))) (hE₀ : E₀ ⊆ prismGraph.edgeFinset)
    (hdisj : ∀ e ∈ E₀, e ∉ induceEdgeSet prismGraph (S : Set (Fin 6))) :
    Nat.card (prismGraph.induce (S : Set (Fin 6))).edgeSet ≤
      prismGraph.edgeFinset.card - E₀.card := by
  classical
  rw [← ncard_induceEdgeSet_eq_natCard, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  set E_S := (induceEdgeSet prismGraph (S : Set (Fin 6))).toFinite.toFinset
  have hE_S_sub : E_S ⊆ prismGraph.edgeFinset \ E₀ := by
    intro e he
    have hm : e ∈ induceEdgeSet prismGraph (S : Set (Fin 6)) :=
      ((induceEdgeSet prismGraph (S : Set (Fin 6))).toFinite.mem_toFinset).mp he
    exact Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hm.1, fun he₀ ↦ hdisj e he₀ hm⟩
  exact (Finset.card_le_card hE_S_sub).trans_eq (Finset.card_sdiff_of_subset hE₀)

/-- `prismGraph` is `(2, 3)`-sparse. -/
theorem prismGraph_isLamanSparse : prismGraph.IsLamanSparse := by
  classical
  intro S hS
  have hle6 : S.card ≤ 6 := S.card_le_univ.trans (by decide)
  by_cases h3 : S.card ≤ 3
  · exact card_edgeSet_induce_le_three_prism hS h3
  · by_cases h6 : S.card = 6
    · have hle := card_induce_edgeSet_le_sdiff_finset S ∅ (Finset.empty_subset _) (by simp)
      rw [Finset.card_empty, prismGraph_card_edgeFinset] at hle
      omega
    · by_cases h5 : S.card = 5
      · have hSc_card : Sᶜ.card = 1 := by
          rw [Finset.card_compl, Fintype.card_fin]; omega
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hSc_card
        have hv_out : v ∉ S :=
          Finset.mem_compl.mp (hv ▸ Finset.mem_singleton_self v)
        have hle := card_induce_edgeSet_le_sdiff_finset S (prismGraph.incidenceFinset v)
          (prismGraph.incidenceFinset_subset v) fun e he hm ↦
            hv_out (hm.2 v (mem_incidenceFinset.mp he).2)
        rw [prismGraph_card_edgeFinset, card_incidenceFinset_eq_degree,
          prismGraph_degree_eq_three] at hle
        omega
      · have h4 : S.card = 4 := by omega
        have hSc_card : Sᶜ.card = 2 := by
          rw [Finset.card_compl, Fintype.card_fin]; omega
        obtain ⟨u, v, huv, hSc⟩ := Finset.card_eq_two.mp hSc_card
        have hu_out : u ∉ S := Finset.mem_compl.mp (hSc ▸ Finset.mem_insert_self u {v})
        have hv_out : v ∉ S := Finset.mem_compl.mp (hSc ▸ Finset.mem_insert_of_mem (by simp))
        set E₀ := prismGraph.incidenceFinset u ∪ prismGraph.incidenceFinset v
        have hE₀_sub : E₀ ⊆ prismGraph.edgeFinset :=
          Finset.union_subset (prismGraph.incidenceFinset_subset u)
            (prismGraph.incidenceFinset_subset v)
        have hle := card_induce_edgeSet_le_sdiff_finset S E₀ hE₀_sub fun e he hm ↦ by
          rcases Finset.mem_union.mp he with heu | hev
          · exact hu_out (hm.2 u (mem_incidenceFinset.mp heu).2)
          · exact hv_out (hm.2 v (mem_incidenceFinset.mp hev).2)
        have hinter_sub :
            prismGraph.incidenceFinset u ∩ prismGraph.incidenceFinset v ⊆ {s(u, v)} := by
          intro e he
          rw [Finset.mem_inter, mem_incidenceFinset, mem_incidenceFinset] at he
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he.1.2
          have hvw : v = u ∨ v = w := Sym2.mem_iff.mp he.2.2
          rw [Finset.mem_singleton, hvw.resolve_left huv.symm]
        have hcard_inter : (prismGraph.incidenceFinset u ∩ prismGraph.incidenceFinset v).card ≤ 1 :=
          (Finset.card_le_card hinter_sub).trans (by simp)
        have hcard_union := Finset.card_union_add_card_inter
          (prismGraph.incidenceFinset u) (prismGraph.incidenceFinset v)
        rw [card_incidenceFinset_eq_degree, card_incidenceFinset_eq_degree,
          prismGraph_degree_eq_three, prismGraph_degree_eq_three] at hcard_union
        rw [prismGraph_card_edgeFinset] at hle
        dsimp only [E₀] at hle
        omega

/-- `prismGraph` is a Laman graph (`(2, 3)`-tight). -/
theorem prismGraph_isLamanGraph : prismGraph.IsLamanGraph :=
  ⟨by decide, prismGraph_isLamanSparse, prismGraph_card_edgeSet⟩

/-- `prismGraph` is not `(H0)`-constructible, since every vertex has degree `3`. -/
theorem not_isH0Constructible_prismGraph : ¬ IsH0Constructible prismGraph := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_degree_le_two
  rw [prismGraph_degree_eq_three v] at hv
  omega

/-- There exists a finite Laman graph on `Fin 6` (`prismGraph`) that is not `(H0)`-constructible. -/
theorem exists_isLamanGraph_and_not_isH0Constructible :
    ∃ G : SimpleGraph (Fin 6), G.IsLamanGraph ∧ ¬ IsH0Constructible G :=
  ⟨prismGraph, prismGraph_isLamanGraph, not_isH0Constructible_prismGraph⟩

end PrismCounterexample

end Papers.arxiv_2012_05037
