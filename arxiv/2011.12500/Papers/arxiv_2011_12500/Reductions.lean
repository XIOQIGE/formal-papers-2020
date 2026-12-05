module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Sheng, "Solving the r-pseudoforest
   Deletion Problem in Time Independent of r", arXiv:2011.12500 (v1),
   https://arxiv.org/abs/2011.12500. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12500.Basic

import TauCeti.Combinatorics.Graph.Delete

/-!
# Reduction Rules 1–6, Vertex Bypassing, and Reduced Instances

This module formalizes Reduction Rules 1–6, vertex bypassing (`bypassVertex`), safeness of every
reduction rule (including Lemma 1 for bypassing degree-`2` vertices), and the structural
properties `(P1)`, `(P2)`, and `(P3)` of reduced instances (`IsReduced`) from Section 3 of Bin
Sheng's preprint *Solving the $r$-pseudoforest Deletion Problem in Time Independent of $r$*
(`arXiv:2011.12500v1`).

## Main declarations

* `Papers.«arxiv-2011.12500».reductionRule1_safe`: safeness of deleting an `r`-pseudoforest
  connected component (Reduction Rule 1).
* `Papers.«arxiv-2011.12500».mem_of_isRPseudoforest_deleteVerts_of_ncard_loopSet_ge`,
  `Papers.«arxiv-2011.12500».reductionRule2_safe`: forced deletion and safeness for vertices with
  at least `r + 1` self-loops (Reduction Rule 2).
* `Papers.«arxiv-2011.12500».reductionRule3_safe`,
  `Papers.«arxiv-2011.12500».exists_reduceMultiplicity_subset`: safeness of reducing edge
  multiplicity above `r + 2` down to `r + 2` (Reduction Rule 3).
* `Papers.«arxiv-2011.12500».isRPseudoforest_iff_deleteVerts_singleton_of_degree_le_one`,
  `Papers.«arxiv-2011.12500».reductionRule4_safe`: leaf/isolated-vertex permanence and safeness of
  deleting vertices of degree at most `1` (Reduction Rule 4).
* `Papers.«arxiv-2011.12500».bypassVertex`, `Papers.«arxiv-2011.12500».bypassVertex_safe`:
  bypassing a degree-`2` vertex and safeness thereof (Reduction Rule 5 / Lemma 1).
* `Papers.«arxiv-2011.12500».reductionRule6_safe`: termination when `k < 0` (Reduction Rule 6).
* `Papers.«arxiv-2011.12500».IsReduced`, `Papers.«arxiv-2011.12500».IsReduced.edgeMultiplicity_le`,
  `Papers.«arxiv-2011.12500».IsReduced.three_le_degree`,
  `Papers.«arxiv-2011.12500».IsReduced.ncard_loopSet_le`: reduced instances and properties
  `(P1)`, `(P2)`, `(P3)`.

## Source correspondence

Source file: `r-pseudoforest_deletion.tex` (`arXiv:2011.12500v1`):

* Section 3, Reduction Rules 1–4 (lines 195–211): `reductionRule1_safe`, `reductionRule2_safe`,
  `reductionRule3_safe`, `reductionRule4_safe`.
* Section 3, Reduction Rule 5 and Lemma 1 (lines 245–260): `bypassVertex`, `bypassVertex_safe`.
* Section 3, Reduction Rule 6 and Properties `(P1)`–`(P3)` (lines 264–274):
  `reductionRule6_safe`, `IsReduced`, `IsReduced.edgeMultiplicity_le`, `IsReduced.three_le_degree`,
  `IsReduced.ncard_loopSet_le`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

open Set
open scoped Graph Sym2

namespace Papers.arxiv_2011_12500

section DeletionAlgebra

variable {α β : Type*} {G H : Graph α β} {X Y : Set α}

/-- Iterated vertex deletion `(G.deleteVerts X).deleteVerts Y` equals `G.deleteVerts (X ∪ Y)`. -/
theorem deleteVerts_deleteVerts (G : Graph α β) (X Y : Set α) :
    (G.deleteVerts X).deleteVerts Y = G.deleteVerts (X ∪ Y) := by
  refine Graph.ext ?_ fun e x y ↦ ?_
  · simp only [Graph.vertexSet_deleteVerts, sdiff_sdiff]
  · simp only [Graph.deleteVerts_isLink, mem_union, not_or]
    tauto

private theorem deleteVerts_comm (G : Graph α β) (X Y : Set α) :
    (G.deleteVerts X).deleteVerts Y = (G.deleteVerts Y).deleteVerts X := by
  rw [deleteVerts_deleteVerts, union_comm, ← deleteVerts_deleteVerts]

private theorem deleteVerts_insert (G : Graph α β) (v : α) (X : Set α) :
    G.deleteVerts (insert v X) = (G.deleteVerts {v}).deleteVerts X := by
  rw [deleteVerts_deleteVerts, singleton_union]

private theorem reachable_mono {α β : Type*} {G H : Graph α β} (h : G ≤ H) {x y : α}
    (hxy : G.Reachable x y) : H.Reachable x y := by
  have hr := (Graph.Hom.ofLE h).map_reachable hxy
  rwa [Graph.Hom.ofLE_vertexFun, Graph.Hom.ofLE_vertexFun] at hr

private theorem isClosedSubgraph_mem_iff_of_walk_len {α β : Type*} {G H : Graph α β}
    (hHG : H ≤c G) :
    ∀ n : ℕ, ∀ {x y : α} (p : G.Walk x y), p.length ≤ n → (x ∈ V(H) ↔ y ∈ V(H))
  | 0, x, y, p, hlen => by
    obtain rfl : x = y := Graph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact Iff.rfl
  | n + 1, x, y, p, hlen => by
    cases p with
    | nil => exact Iff.rfl
    | @cons _ z _ _ hxz pzy =>
      simp only [Graph.Walk.length_cons] at hlen
      exact (hHG.mem_iff_of_isLink hxz).trans
        (isClosedSubgraph_mem_iff_of_walk_len hHG n pzy (by omega))

/-- Along a closed subgraph `H ≤c G`, reachability in `G` preserves membership in `V(H)`. -/
theorem isClosedSubgraph_mem_iff_of_reachable (hHG : H ≤c G) {x y : α}
    (hxy : G.Reachable x y) : x ∈ V(H) ↔ y ∈ V(H) := by
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hxy
  exact isClosedSubgraph_mem_iff_of_walk_len hHG p.length p le_rfl

/-- A closed subgraph `H ≤c G` disjoint from `X` remains closed in `G.deleteVerts X`. -/
theorem isClosedSubgraph_deleteVerts (hHG : H ≤c G) (X : Set α) (hdisj : Disjoint V(H) X) :
    H ≤c G.deleteVerts X := by
  have hle : H ≤ G.deleteVerts X := by
    refine ⟨fun x hx ↦ ?_, fun e x y he ↦ ?_⟩
    · rw [Graph.vertexSet_deleteVerts]
      exact ⟨hHG.le.vertexSet_mono hx, Disjoint.notMem_of_mem_left hdisj hx⟩
    · rw [Graph.deleteVerts_isLink]
      exact ⟨he.mono hHG.le, Disjoint.notMem_of_mem_left hdisj he.left_mem,
        Disjoint.notMem_of_mem_left hdisj he.right_mem⟩
  exact hHG.anti_right hle Graph.deleteVerts_le

/-- Incidence in `G.deleteVerts X` means incidence in `G` via an edge whose other endpoint also
lies outside `X`. -/
@[simp]
theorem deleteVerts_inc (G : Graph α β) (X : Set α) (e : β) (x : α) :
    (G.deleteVerts X).Inc e x ↔ ∃ y, G.IsLink e x y ∧ x ∉ X ∧ y ∉ X := by
  simp [Graph.Inc, Graph.deleteVerts_isLink]

private theorem deleteVerts_mono_left {α β : Type*} {G₁ G₂ : Graph α β} (h : G₁ ≤ G₂)
    (X : Set α) :
    G₁.deleteVerts X ≤ G₂.deleteVerts X := by
  refine ⟨fun x hx ↦ ?_, fun e x y he ↦ ?_⟩
  · rw [Graph.vertexSet_deleteVerts] at hx ⊢
    exact ⟨h.vertexSet_mono hx.1, hx.2⟩
  · rw [Graph.deleteVerts_isLink] at he ⊢
    exact ⟨he.1.mono h, he.2⟩

private theorem isClosedSubgraph_of_le_of_le {α β : Type*} {G K D : Graph α β}
    (hDG : D ≤c G) (hDK : D ≤ K) (hKG : K ≤ G) : D ≤c K :=
  Graph.IsClosedSubgraph.mk' hDK fun _ _ hex hxD ↦ hDG.closed (hex.mono hKG) hxD

end DeletionAlgebra

section Rules1To4

variable {α β : Type*} {r : ℕ} {k : ℤ} {G : Graph α β}

/-- Deleting an `r`-pseudoforest connected component `C` of `G` preserves the `r`-pseudoforest
property after deleting any `X' ⊆ V(G) \ V(C.1)`. -/
theorem isRPseudoforest_iff_deleteVerts_component_of_isRPseudoforest
    (C : G.ConnectedComponent) (hC : IsRPseudoforest r C.1)
    {X' : Set α} (hX' : X' ⊆ V(G) \ V(C.1)) :
    IsRPseudoforest r (G.deleteVerts X') ↔
      IsRPseudoforest r ((G.deleteVerts V(C.1)).deleteVerts X') := by
  refine ⟨fun h ↦ by rw [deleteVerts_comm]; exact h.deleteVerts V(C.1), fun hdel ↦ ?_⟩
  rw [isRPseudoforest_iff_forall_isConnectedComponentOf]
  intro D hD
  have hdisj : Disjoint V(C.1) X' := by
    rw [Set.disjoint_right]
    intro x hxX' hxC
    exact (hX' hxX').2 hxC
  have hCG' : C.1 ≤c G.deleteVerts X' :=
    isClosedSubgraph_deleteVerts C.property.isClosedSubgraph X' hdisj
  have hCcomp : C.1.IsConnectedComponentOf (G.deleteVerts X') :=
    isConnectedComponentOf_of_isClosedSubgraph_of_connected hCG' C.property.connected
  obtain ⟨z, hzD⟩ := hD.nonempty
  by_cases hzC : z ∈ V(C.1)
  · have hDC : D = C.1 := hD.eq_of_mem_of_mem hCcomp hzD hzC
    rw [hDC]
    exact (connected_isRPseudoforest_iff_isAlmostRForest C.property.connected).mp hC
  · have hsub : V(D) ⊆ V((G.deleteVerts V(C.1)).deleteVerts X') := by
      intro w hwD
      have hzw : (G.deleteVerts X').Reachable z w :=
        reachable_mono hD.le (hD.connected.reachable hzD hwD)
      have hwC : w ∉ V(C.1) := fun hw ↦
        hzC ((isClosedSubgraph_mem_iff_of_reachable hCG' hzw).mpr hw)
      have hwG' := hD.le.vertexSet_mono hwD
      rw [Graph.vertexSet_deleteVerts] at hwG'
      rw [deleteVerts_comm, Graph.vertexSet_deleteVerts, Graph.vertexSet_deleteVerts]
      exact ⟨hwG', hwC⟩
    have hDle : D ≤ (G.deleteVerts V(C.1)).deleteVerts X' := by
      refine ⟨hsub, fun e x y he ↦ ?_⟩
      have hx := hsub he.left_mem
      have hy := hsub he.right_mem
      rw [deleteVerts_comm, Graph.vertexSet_deleteVerts, Graph.vertexSet_deleteVerts] at hx hy
      rw [deleteVerts_comm, Graph.deleteVerts_isLink, Graph.deleteVerts_isLink]
      exact ⟨⟨(he.mono hD.le).mono Graph.deleteVerts_le, hx.1.2, hy.1.2⟩, hx.2, hy.2⟩
    have hKle : (G.deleteVerts V(C.1)).deleteVerts X' ≤ G.deleteVerts X' := by
      rw [deleteVerts_comm]
      exact Graph.deleteVerts_le
    exact hdel.isAlmostRForest_of_isConnectedComponentOf
      (isConnectedComponentOf_of_isClosedSubgraph_of_connected
        (isClosedSubgraph_of_le_of_le hD.isClosedSubgraph hDle hKle) hD.connected)

/-- **Reduction Rule 1 (`arXiv:2011.12500v1`)**: deleting a connected
component `C` of `G` that is already an `r`-pseudoforest yields an equivalent instance
`(G.deleteVerts V(C.1), r, k)`. -/
theorem reductionRule1_safe (C : G.ConnectedComponent) (hC : IsRPseudoforest r C.1) (k : ℤ) :
    IsYesInstance (G.deleteVerts V(C.1)) r k ↔ IsYesInstance G r k := by
  constructor
  · rintro ⟨X', hX'⟩
    have hsub : X' ⊆ V(G) \ V(C.1) := by
      simpa [Graph.vertexSet_deleteVerts] using hX'.vertexSet_subset
    have hdel : IsRPseudoforest r (G.deleteVerts X') :=
      (isRPseudoforest_iff_deleteVerts_component_of_isRPseudoforest C hC hsub).mpr
        hX'.isRPseudoforest
    exact isYesInstance_of_deletionSet
      (isRPseudoforestDeletionSet_mk (hsub.trans sdiff_subset) hX'.finite hX'.ncard_le hdel)
  · rintro ⟨X, hX⟩
    have hfin : (X \ V(C.1)).Finite := hX.finite.subset sdiff_subset
    have hcard : ((X \ V(C.1)).ncard : ℤ) ≤ k := by
      have hle := ncard_le_ncard (sdiff_subset : X \ V(C.1) ⊆ X) hX.finite
      have := hX.ncard_le
      omega
    have hsub : X \ V(C.1) ⊆ V(G.deleteVerts V(C.1)) := by
      rw [Graph.vertexSet_deleteVerts]
      exact sdiff_subset_sdiff_left hX.vertexSet_subset
    have hdel : IsRPseudoforest r ((G.deleteVerts V(C.1)).deleteVerts (X \ V(C.1))) := by
      rw [deleteVerts_comm]
      have heq : (G.deleteVerts (X \ V(C.1))).deleteVerts V(C.1) =
          (G.deleteVerts X).deleteVerts V(C.1) := by
        rw [deleteVerts_deleteVerts, deleteVerts_deleteVerts, Set.sdiff_union_self]
      rw [heq]
      exact hX.isRPseudoforest.deleteVerts V(C.1)
    exact isYesInstance_of_deletionSet
      (isRPseudoforestDeletionSet_mk hsub hfin hcard hdel)

/-- **Reduction Rule 2 (forced vertex)**: if a vertex `v ∈ V(G)` carries at
least `r + 1` loops in `G`, then every vertex subset `X` whose deletion leaves an `r`-pseudoforest
must contain `v`. -/
theorem mem_of_isRPseudoforest_deleteVerts_of_ncard_loopSet_ge [Finite E(G)]
    {v : α} (hv : v ∈ V(G)) (hloop : r + 1 ≤ (G.loopSet v).ncard)
    {X : Set α} (hdel : IsRPseudoforest r (G.deleteVerts X)) :
    v ∈ X := by
  by_contra hvX
  have hle : Graph.bouquet v (G.loopSet v) ≤ G.deleteVerts X := by
    refine ⟨fun x hx ↦ ?_, fun e x y he ↦ ?_⟩
    · rw [Graph.vertexSet_bouquet, mem_singleton_iff] at hx
      rw [Graph.vertexSet_deleteVerts]
      subst hx
      exact ⟨hv, hvX⟩
    · rw [Graph.bouquet_isLink] at he
      rcases he with ⟨heL, hx, hy⟩
      rw [hx, hy]
      rw [Graph.deleteVerts_isLink]
      exact ⟨(G.mem_loopSet v e).mp heL, hvX, hvX⟩
  have hfinL : Finite (G.loopSet v) := G.finite_loopSet v
  have hbouq : IsRPseudoforest r (Graph.bouquet v (G.loopSet v)) := hdel.anti hle
  have hcard := (isRPseudoforest_bouquet_iff v (G.loopSet v) r).mp hbouq
  omega

/-- **Reduction Rule 2 (`arXiv:2011.12500v1`)**: if `v ∈ V(G)` has at least
`r + 1` loops, deleting `v` and decreasing `k` by `1` yields an equivalent instance
`(G.deleteVerts {v}, r, k - 1)`. -/
theorem reductionRule2_safe [Finite E(G)] {v : α} (hv : v ∈ V(G))
    (hloop : r + 1 ≤ (G.loopSet v).ncard) (k : ℤ) :
    IsYesInstance (G.deleteVerts {v}) r (k - 1) ↔ IsYesInstance G r k := by
  constructor
  · rintro ⟨X', hX'⟩
    have hvX' : v ∉ X' := fun h ↦ by
      have hm := hX'.vertexSet_subset h
      rw [Graph.vertexSet_deleteVerts] at hm
      exact hm.2 (mem_singleton v)
    have hfin : (insert v X').Finite := hX'.finite.insert v
    have hcard : ((insert v X').ncard : ℤ) ≤ k := by
      rw [ncard_insert_of_notMem hvX' hX'.finite]
      have := hX'.ncard_le
      omega
    have hsub : insert v X' ⊆ V(G) :=
      insert_subset hv (hX'.vertexSet_subset.trans (by simp))
    have hdel : IsRPseudoforest r (G.deleteVerts (insert v X')) := by
      rw [deleteVerts_insert]
      exact hX'.isRPseudoforest
    exact isYesInstance_of_deletionSet
      (isRPseudoforestDeletionSet_mk hsub hfin hcard hdel)
  · rintro ⟨X, hX⟩
    have hvX : v ∈ X :=
      mem_of_isRPseudoforest_deleteVerts_of_ncard_loopSet_ge hv hloop hX.isRPseudoforest
    have hfin : (X \ {v}).Finite := hX.finite.subset sdiff_subset
    have hcard : ((X \ {v}).ncard : ℤ) ≤ k - 1 := by
      have hstep := ncard_sdiff_singleton_add_one hvX hX.finite
      have := hX.ncard_le
      omega
    have hsub : X \ {v} ⊆ V(G.deleteVerts {v}) := by
      rw [Graph.vertexSet_deleteVerts]
      exact sdiff_subset_sdiff_left hX.vertexSet_subset
    have hdel : IsRPseudoforest r ((G.deleteVerts {v}).deleteVerts (X \ {v})) := by
      rw [← deleteVerts_insert, insert_sdiff_self_of_mem hvX]
      exact hX.isRPseudoforest
    exact isYesInstance_of_deletionSet
      (isRPseudoforestDeletionSet_mk hsub hfin hcard hdel)

/-- Existence of a subset `D ⊆ G.linkEdgeSet u v` reducing multiplicity above `r + 2` down to
`r + 2` for Reduction Rule 3. -/
theorem exists_reduceMultiplicity_subset [Finite E(G)] {u v : α}
    (hmult : r + 2 < G.edgeMultiplicity u v) :
    ∃ D ⊆ G.linkEdgeSet u v, (G.linkEdgeSet u v \ D).ncard = r + 2 := by
  have hfin : (G.linkEdgeSet u v).Finite :=
    G.finite_linkEdgeSet (Set.toFinite E(G)) u v
  rw [Graph.edgeMultiplicity_def] at hmult
  obtain ⟨F', hF'sub, hF'card⟩ := Set.exists_subset_card_eq hmult.le
  refine ⟨G.linkEdgeSet u v \ F', sdiff_subset, ?_⟩
  rw [sdiff_sdiff_eq_self hF'sub]
  exact hF'card

/-- **Reduction Rule 3 (deletion equivalence)**: reducing edge
multiplicity of `uv` from greater than `r + 2` down to `r + 2` (by deleting `D ⊆ G.linkEdgeSet u v`
with `(G.linkEdgeSet u v \ D).ncard = r + 2`) preserves whether `G.deleteVerts X` is an
`r`-pseudoforest for every vertex set `X`. -/
theorem isRPseudoforest_deleteVerts_deleteEdges_iff [Finite E(G)] {u v : α} {D : Set β}
    (hD : D ⊆ G.linkEdgeSet u v) (hcard : (G.linkEdgeSet u v \ D).ncard = r + 2)
    (X : Set α) :
    IsRPseudoforest r ((G.deleteEdges D).deleteVerts X) ↔
      IsRPseudoforest r (G.deleteVerts X) := by
  by_cases huv : u ∈ X ∨ v ∈ X
  · have heq : (G.deleteEdges D).deleteVerts X = G.deleteVerts X := by
      refine Graph.ext (by simp) fun e x y ↦ ?_
      simp only [Graph.deleteVerts_isLink, Graph.deleteEdges_isLink]
      refine ⟨fun ⟨⟨heG, _⟩, hx, hy⟩ ↦ ⟨heG, hx, hy⟩,
        fun ⟨heG, hx, hy⟩ ↦ ⟨⟨heG, ?_⟩, hx, hy⟩⟩
      intro heD
      have huvLink : G.IsLink e u v := (G.mem_linkEdgeSet_iff u v e).mp (hD heD)
      rcases heG.left_eq_or_eq huvLink with hxu | hxv
      · subst x
        obtain rfl : y = v := heG.right_unique huvLink
        rcases huv with hu | hv
        · exact hx hu
        · exact hy hv
      · subst x
        obtain rfl : y = u := heG.right_unique huvLink.symm
        rcases huv with hu | hv
        · exact hy hu
        · exact hx hv
    rw [heq]
  · push Not at huv
    obtain ⟨huX, hvX⟩ := huv
    have hnot1 : ¬ IsRPseudoforest r ((G.deleteEdges D).deleteVerts X) := by
      intro hdel
      let F' := G.linkEdgeSet u v \ D
      have hF'fin : F'.Finite :=
        (G.finite_linkEdgeSet (Set.toFinite E(G)) u v).subset sdiff_subset
      have : Finite F' := hF'fin.to_subtype
      have hF'card : F'.ncard = r + 2 := hcard
      have hF'ne : F'.Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        rw [hempty, ncard_empty] at hF'card
        omega
      have hle : Graph.banana u v F' ≤ (G.deleteEdges D).deleteVerts X := by
        refine ⟨fun x hx ↦ ?_, fun e x y he ↦ ?_⟩
        · rw [Graph.vertexSet_banana, mem_insert_iff, mem_singleton_iff] at hx
          rw [Graph.vertexSet_deleteVerts, Graph.vertexSet_deleteEdges]
          rcases hx with rfl | rfl
          · obtain ⟨e₀, he₀⟩ := hF'ne
            exact ⟨((G.mem_linkEdgeSet_iff _ _ e₀).mp he₀.1).left_mem, huX⟩
          · obtain ⟨e₀, he₀⟩ := hF'ne
            exact ⟨((G.mem_linkEdgeSet_iff _ _ e₀).mp he₀.1).right_mem, hvX⟩
        · rw [Graph.banana_isLink] at he
          rcases he with ⟨heF', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
            rw [Graph.deleteVerts_isLink, Graph.deleteEdges_isLink]
          · exact ⟨⟨(G.mem_linkEdgeSet_iff _ _ e).mp heF'.1, heF'.2⟩, huX, hvX⟩
          · exact ⟨⟨((G.mem_linkEdgeSet_iff _ _ e).mp heF'.1).symm, heF'.2⟩, hvX, huX⟩
      have hban : IsRPseudoforest r (Graph.banana u v F') := hdel.anti hle
      by_cases huveq : u = v
      · subst huveq
        have hbouq : Graph.bouquet u F' = Graph.banana u u F' := rfl
        rw [← hbouq] at hban
        have hle_r := (isRPseudoforest_bouquet_iff u F' r).mp hban
        omega
      · have hle_r := (isRPseudoforest_banana_iff huveq F' hF'ne r).mp hban
        omega
    have hnot2 : ¬ IsRPseudoforest r (G.deleteVerts X) := fun hdel ↦
      hnot1 (hdel.anti (deleteVerts_mono_left Graph.deleteEdges_le X))
    exact iff_of_false hnot1 hnot2

/-- **Reduction Rule 3 (`arXiv:2011.12500v1`)**: reducing edge
multiplicity above `r + 2` down to `r + 2` yields an equivalent instance
`(G.deleteEdges D, r, k)`. -/
theorem reductionRule3_safe [Finite E(G)] {u v : α} {D : Set β}
    (hD : D ⊆ G.linkEdgeSet u v) (hcard : (G.linkEdgeSet u v \ D).ncard = r + 2) (k : ℤ) :
    IsYesInstance (G.deleteEdges D) r k ↔ IsYesInstance G r k := by
  refine exists_congr fun X ↦ ?_
  simp only [isRPseudoforestDeletionSet_def, Graph.vertexSet_deleteEdges,
    isRPseudoforest_deleteVerts_deleteEdges_iff hD hcard X]

private theorem isRPseudoforest_iff_deleteVerts_singleton_of_degree_zero [Finite E(G)]
    {v : α} (hv : v ∈ V(G)) (hdeg : G.degree v = 0) :
    IsRPseudoforest r G ↔ IsRPseudoforest r (G.deleteVerts {v}) := by
  refine ⟨fun h ↦ h.deleteVerts {v}, fun hdel ↦ ?_⟩
  have hinc0 : G.incidenceSet v = ∅ :=
    (G.degree_eq_zero_iff (G.finite_incidenceSet v)).mp hdeg
  have hiso : Graph.noEdge {v} β ≤c G := by
    refine Graph.IsClosedSubgraph.mk'
      ⟨fun x hx ↦ by
        rw [Graph.vertexSet_noEdge, mem_singleton_iff] at hx
        exact hx ▸ hv,
        fun e x y he ↦ by
        rw [Graph.noEdge_isLink] at he
        exact False.elim he⟩
      fun e x hex hx ↦ ?_
    rw [Graph.vertexSet_noEdge, mem_singleton_iff] at hx
    have hmem : e ∈ G.incidenceSet v := (G.mem_incidenceSet v e).mpr (hx ▸ hex)
    rw [hinc0] at hmem
    exact False.elim hmem
  have hcomp0 : (Graph.noEdge {v} β).IsConnectedComponentOf G :=
    isConnectedComponentOf_of_isClosedSubgraph_of_connected hiso
      (Graph.connected_of_vertexSet_eq_singleton (Graph.vertexSet_noEdge {v} β))
  rw [isRPseudoforest_iff_forall_isConnectedComponentOf]
  intro D hD
  obtain ⟨z, hzD⟩ := hD.nonempty
  by_cases hzv : z = v
  · rw [hzv] at hzD
    have hDv : D = Graph.noEdge {v} β := hD.eq_of_mem_of_mem hcomp0 hzD (by simp)
    rw [hDv]
    exact (isRPseudoforest_noEdge {v} r).isAlmostRForest_of_isConnectedComponentOf
      (Graph.connected_iff_isConnectedComponentOf_self.mp
        (Graph.connected_of_vertexSet_eq_singleton (Graph.vertexSet_noEdge {v} β)))
  · have hsub : V(D) ⊆ V(G.deleteVerts {v}) := by
      intro w hwD
      have hzw : G.Reachable z w := reachable_mono hD.le (hD.connected.reachable hzD hwD)
      have hwv : w ≠ v := fun hw ↦
        hzv ((isClosedSubgraph_mem_iff_of_reachable hiso hzw).mpr (by simpa using hw))
      rw [Graph.vertexSet_deleteVerts]
      exact ⟨hD.le.vertexSet_mono hwD, hwv⟩
    have hDle : D ≤ G.deleteVerts {v} := by
      refine ⟨hsub, fun e x y he ↦ ?_⟩
      have hx := hsub he.left_mem
      have hy := hsub he.right_mem
      rw [Graph.vertexSet_deleteVerts] at hx hy
      rw [Graph.deleteVerts_isLink]
      exact ⟨he.mono hD.le, hx.2, hy.2⟩
    exact hdel.isAlmostRForest_of_isConnectedComponentOf
      (isConnectedComponentOf_of_isClosedSubgraph_of_connected
        (isClosedSubgraph_of_le_of_le hD.isClosedSubgraph hDle Graph.deleteVerts_le)
        hD.connected)

private theorem isRPseudoforest_iff_deleteVerts_singleton_of_isLeaf [Finite V(G)] [Finite E(G)]
    {v : α} (hv : v ∈ V(G)) (hdeg : G.degree v = 1) :
    IsRPseudoforest r G ↔ IsRPseudoforest r (G.deleteVerts {v}) := by
  refine ⟨fun h ↦ h.deleteVerts {v}, fun hdel ↦ ?_⟩
  have hleaf : G.IsLeaf v := (G.isLeaf_iff_degree_eq_one (G.finite_incidenceSet v)).mpr hdeg
  obtain ⟨⟨e₀, he₀inc, he₀uniq⟩, hloop⟩ :=
    Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hleaf
  obtain ⟨u, he₀link⟩ := he₀inc
  have huv : u ≠ v := fun h ↦ hloop e₀ (h ▸ he₀link)
  let C₀ := G.connectedComponentOf v hv
  have hVC₀ : Finite V(C₀.1) := (Set.toFinite V(G)).subset C₀.property.le.vertexSet_mono
  have hEC₀ : Finite E(C₀.1) := (Set.toFinite E(G)).subset C₀.property.le.edgeSet_mono
  have hvC₀ : v ∈ V(C₀.1) := G.mem_vertexSet_connectedComponentOf_self hv
  have huC₀ : u ∈ V(C₀.1) :=
    (G.mem_vertexSet_connectedComponentOf_iff hv).mpr he₀link.reachable
  have hleafC₀ : C₀.1.IsLeaf v := by
    refine (C₀.1.isLeaf_iff_degree_eq_one (C₀.1.finite_incidenceSet v)).mpr ?_
    rw [degree_eq_of_isClosedSubgraph C₀.property.isClosedSubgraph hvC₀, hdeg]
  have hneC₀ : (V(C₀.1) \ {v}).Nonempty := ⟨u, huC₀, huv⟩
  let C₀' := C₀.1.deleteVerts {v}
  have hC₀'conn : C₀'.Connected :=
    C₀.property.connected.connected_deleteVerts_singleton_of_isLeaf hleafC₀ hneC₀
  have hC₀'closed : C₀' ≤c G.deleteVerts {v} := by
    refine Graph.IsClosedSubgraph.mk'
      (deleteVerts_mono_left C₀.property.le {v}) fun e x hex hx ↦ ?_
    rw [Graph.vertexSet_deleteVerts] at hx
    rw [deleteVerts_inc] at hex
    obtain ⟨y, hexG, _, hynv⟩ := hex
    have hexG' : G.IsLink e x y := hexG
    have heC₀ : e ∈ E(C₀.1) := C₀.property.isClosedSubgraph.closed hexG'.inc_left hx.1
    obtain ⟨a, b, hab⟩ := C₀.1.exists_isLink_of_mem_edgeSet heC₀
    have hav : a ≠ v := by
      intro hav
      have he0 : e = e₀ := he₀uniq e (hav ▸ (hab.mono C₀.property.le).inc_left)
      have heG0 : G.IsLink e₀ x y := he0 ▸ hexG'
      rcases heG0.left_eq_or_eq he₀link with hxv | hxu
      · exact hx.2 hxv
      · exact hynv ((hxu ▸ heG0).right_unique he₀link.symm)
    have hbv : b ≠ v := by
      intro hbv
      have he0 : e = e₀ := he₀uniq e (hbv ▸ (hab.mono C₀.property.le).inc_right)
      have heG0 : G.IsLink e₀ x y := he0 ▸ hexG'
      rcases heG0.left_eq_or_eq he₀link with hxv | hxu
      · exact hx.2 hxv
      · exact hynv ((hxu ▸ heG0).right_unique he₀link.symm)
    exact ((C₀.1.deleteVerts_isLink {v}).mpr ⟨hab, hav, hbv⟩).edge_mem
  have hC₀'le : C₀' ≤ G.deleteVerts {v} := deleteVerts_mono_left C₀.property.le {v}
  have hVC₀' : Finite V(C₀') := by rw [Graph.vertexSet_deleteVerts]; infer_instance
  have hEdel : (E(G.deleteVerts {v})).Finite :=
    (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono
  have hEC₀' : Finite E(C₀') := (hEdel.subset hC₀'le.edgeSet_mono).to_subtype
  have hC₀'comp : C₀'.IsConnectedComponentOf (G.deleteVerts {v}) :=
    isConnectedComponentOf_of_isClosedSubgraph_of_connected hC₀'closed hC₀'conn
  have hC₀'ps : IsRPseudoforest r C₀' :=
    (connected_isRPseudoforest_iff_isAlmostRForest hC₀'conn).mpr
      ((hdel.anti hC₀'le).isAlmostRForest_of_isConnectedComponentOf
        (Graph.connected_iff_isConnectedComponentOf_self.mp hC₀'conn))
  have hcardC₀' := (connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le hC₀'conn).mp hC₀'ps
  have hVstep : V(C₀').ncard + 1 = V(C₀.1).ncard := by
    rw [Graph.vertexSet_deleteVerts]
    exact ncard_sdiff_singleton_add_one hvC₀ (Set.toFinite V(C₀.1))
  have he₀C₀ : e₀ ∈ E(C₀.1) :=
    (C₀.property.isClosedSubgraph.isLink_congr hvC₀).mpr he₀link |>.edge_mem
  have hEeq : E(C₀') = E(C₀.1) \ {e₀} := by
    ext e
    rw [mem_sdiff, mem_singleton_iff]
    refine ⟨fun he ↦ ?_, fun ⟨heC₀, he0⟩ ↦ ?_⟩
    · obtain ⟨x, y, hxy⟩ := C₀'.exists_isLink_of_mem_edgeSet he
      rw [Graph.deleteVerts_isLink] at hxy
      refine ⟨hxy.1.edge_mem, fun he0 ↦ ?_⟩
      obtain rfl : e = e₀ := he0
      rcases (hxy.1.mono C₀.property.le).left_eq_or_eq he₀link with hxv | hxu
      · exact hxy.2.1 hxv
      · exact hxy.2.2 ((hxu ▸ (hxy.1.mono C₀.property.le)).right_unique he₀link.symm)
    · obtain ⟨x, y, hxy⟩ := C₀.1.exists_isLink_of_mem_edgeSet heC₀
      have hxv : x ≠ v := fun h ↦ he0 (he₀uniq e (h ▸ (hxy.mono C₀.property.le).inc_left))
      have hyv : y ≠ v := fun h ↦ he0 (he₀uniq e (h ▸ (hxy.mono C₀.property.le).inc_right))
      exact ((C₀.1.deleteVerts_isLink {v}).mpr ⟨hxy, hxv, hyv⟩).edge_mem
  have hEstep : E(C₀').ncard + 1 = E(C₀.1).ncard := by
    rw [hEeq]
    exact ncard_sdiff_singleton_add_one he₀C₀ (Set.toFinite E(C₀.1))
  have hC₀ps : IsRPseudoforest r C₀.1 :=
    (connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le C₀.property.connected).mpr
      (by omega)
  rw [isRPseudoforest_iff_forall_isConnectedComponentOf]
  intro D hD
  obtain ⟨z, hzD⟩ := hD.nonempty
  by_cases hzC₀ : z ∈ V(C₀.1)
  · have hDC₀ : D = C₀.1 := hD.eq_of_mem_of_mem C₀.property hzD hzC₀
    rw [hDC₀]
    exact (connected_isRPseudoforest_iff_isAlmostRForest C₀.property.connected).mp hC₀ps
  · have hsub : V(D) ⊆ V(G.deleteVerts {v}) := by
      intro w hwD
      have hzw : G.Reachable z w := reachable_mono hD.le (hD.connected.reachable hzD hwD)
      have hwC₀ : w ∉ V(C₀.1) := fun hw ↦
        hzC₀ ((isClosedSubgraph_mem_iff_of_reachable C₀.property.isClosedSubgraph hzw).mpr hw)
      rw [Graph.vertexSet_deleteVerts]
      exact ⟨hD.le.vertexSet_mono hwD, fun hwv ↦ hwC₀ (hwv ▸ hvC₀)⟩
    have hDle : D ≤ G.deleteVerts {v} := by
      refine ⟨hsub, fun e x y he ↦ ?_⟩
      have hx := hsub he.left_mem
      have hy := hsub he.right_mem
      rw [Graph.vertexSet_deleteVerts] at hx hy
      rw [Graph.deleteVerts_isLink]
      exact ⟨he.mono hD.le, hx.2, hy.2⟩
    exact hdel.isAlmostRForest_of_isConnectedComponentOf
      (isConnectedComponentOf_of_isClosedSubgraph_of_connected
        (isClosedSubgraph_of_le_of_le hD.isClosedSubgraph hDle Graph.deleteVerts_le)
        hD.connected)

/-- **Reduction Rule 4 (graph-level permanence)**: deleting a vertex `v` of
degree at most `1` preserves whether `G` is an `r`-pseudoforest. -/
theorem isRPseudoforest_iff_deleteVerts_singleton_of_degree_le_one [Finite V(G)] [Finite E(G)]
    {v : α} (hv : v ∈ V(G)) (hdeg : G.degree v ≤ 1) :
    IsRPseudoforest r G ↔ IsRPseudoforest r (G.deleteVerts {v}) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
  · exact isRPseudoforest_iff_deleteVerts_singleton_of_degree_zero hv h0
  · exact isRPseudoforest_iff_deleteVerts_singleton_of_isLeaf hv h1

/-- **Reduction Rule 4 (`arXiv:2011.12500v1`)**: deleting a vertex `v` of
degree at most `1` yields an equivalent instance `(G.deleteVerts {v}, r, k)`. -/
theorem reductionRule4_safe [Finite V(G)] [Finite E(G)]
    {v : α} (hv : v ∈ V(G)) (hdeg : G.degree v ≤ 1) (k : ℤ) :
    IsYesInstance (G.deleteVerts {v}) r k ↔ IsYesInstance G r k := by
  constructor
  · rintro ⟨X', hX'⟩
    have hvX' : v ∉ X' := fun h ↦ by
      have hmem := hX'.vertexSet_subset h
      rw [Graph.vertexSet_deleteVerts] at hmem
      exact hmem.2 (mem_singleton v)
    have hsub : X' ⊆ V(G) := hX'.vertexSet_subset.trans (by simp)
    have hV' : Finite V(G.deleteVerts X') := by rw [Graph.vertexSet_deleteVerts]; infer_instance
    have hE' : Finite E(G.deleteVerts X') :=
      (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono
    have hdeg' : (G.deleteVerts X').degree v ≤ 1 := by
      have hinc : (G.deleteVerts X').incidenceSet v ⊆ G.incidenceSet v := by
        intro e he
        rw [Graph.mem_incidenceSet, deleteVerts_inc] at he
        obtain ⟨y, hy⟩ := he
        exact (G.mem_incidenceSet v e).mpr hy.1.inc_left
      have hloop : (G.deleteVerts X').loopSet v ⊆ G.loopSet v := by
        intro e he
        rw [Graph.mem_loopSet, ← Graph.isLink_self_iff, Graph.deleteVerts_isLink] at he
        exact (G.mem_loopSet v e).mpr he.1
      rw [Graph.degree_eq_ncard_add_ncard ((G.finite_incidenceSet v).subset hinc)]
      have hdeg0 := hdeg
      rw [Graph.degree_eq_ncard_add_ncard (G.finite_incidenceSet v)] at hdeg0
      have h1 := ncard_le_ncard hinc (G.finite_incidenceSet v)
      have h2 := ncard_le_ncard hloop (G.finite_loopSet v)
      omega
    have hv' : v ∈ V(G.deleteVerts X') := by
      rw [Graph.vertexSet_deleteVerts]
      exact ⟨hv, hvX'⟩
    have hdel : IsRPseudoforest r (G.deleteVerts X') := by
      rw [isRPseudoforest_iff_deleteVerts_singleton_of_degree_le_one hv' hdeg',
        deleteVerts_comm]
      exact hX'.isRPseudoforest
    exact isYesInstance_of_deletionSet
      (isRPseudoforestDeletionSet_mk hsub hX'.finite hX'.ncard_le hdel)
  · rintro ⟨X, hX⟩
    have hfin : (X \ {v}).Finite := hX.finite.subset sdiff_subset
    have hcard : ((X \ {v}).ncard : ℤ) ≤ k := by
      have hle := ncard_le_ncard (Set.sdiff_subset : X \ {v} ⊆ X) hX.finite
      have := hX.ncard_le
      omega
    have hsub : X \ {v} ⊆ V(G.deleteVerts {v}) := by
      rw [Graph.vertexSet_deleteVerts]
      exact sdiff_subset_sdiff_left hX.vertexSet_subset
    have hdel : IsRPseudoforest r ((G.deleteVerts {v}).deleteVerts (X \ {v})) := by
      rw [deleteVerts_comm, deleteVerts_deleteVerts, Set.sdiff_union_self,
        ← deleteVerts_deleteVerts]
      exact hX.isRPseudoforest.deleteVerts {v}
    exact isYesInstance_of_deletionSet
      (isRPseudoforestDeletionSet_mk hsub hfin hcard hdel)

end Rules1To4

section Rule5Bypass

variable {α β : Type*} {r : ℕ} {G : Graph α β}

/-- Bypassing a degree-`2` vertex `v` with neighbors `u, w` replaces `v` and its two incident
edges by a single edge `eNew` linking `u` and `w` (forming a self-loop at `u` when `u = w`). -/
def bypassVertex (G : Graph α β) (v u w : α) (eNew : β) : Graph α β where
  vertexSet := V(G) \ {v}
  IsLink e x y :=
    (e = eNew ∧ u ∈ V(G) \ {v} ∧ w ∈ V(G) \ {v} ∧ s(x, y) = s(u, w)) ∨
      (e ≠ eNew ∧ x ≠ v ∧ y ≠ v ∧ G.IsLink e x y)
  isLink_symm e he := by
    refine ⟨fun x y h ↦ ?_⟩
    rcases h with ⟨rfl, hu, hw, hxy⟩ | ⟨hne, hxv, hyv, hxy⟩
    · exact Or.inl ⟨rfl, hu, hw, Sym2.eq_swap.trans hxy⟩
    · exact Or.inr ⟨hne, hyv, hxv, hxy.symm⟩
  eq_or_eq_of_isLink_of_isLink e x y x' y' h h' := by
    rcases h with ⟨rfl, _, _, hxy⟩ | ⟨hne, _, _, hxy⟩ <;>
      rcases h' with ⟨h2, _, _, hx'y'⟩ | ⟨hne', _, _, hx'y'⟩
    · exact (Sym2.eq_iff.mp (hxy.trans hx'y'.symm)).imp And.left And.left
    · exact False.elim (hne' rfl)
    · exact False.elim (hne h2)
    · exact hxy.left_eq_or_eq hx'y'
  left_mem_of_isLink e x y h := by
    rcases h with ⟨_, hu, hw, hxy⟩ | ⟨_, hxv, _, hxy⟩
    · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · exact ⟨hxy.left_mem, hxv⟩

@[simp]
theorem vertexSet_bypassVertex (G : Graph α β) (v u w : α) (eNew : β) :
    V(bypassVertex G v u w eNew) = V(G) \ {v} :=
  rfl

@[simp]
theorem bypassVertex_isLink (G : Graph α β) (v u w : α) (eNew : β) (e : β) (x y : α) :
    (bypassVertex G v u w eNew).IsLink e x y ↔
      (e = eNew ∧ u ∈ V(G) \ {v} ∧ w ∈ V(G) \ {v} ∧ s(x, y) = s(u, w)) ∨
        (e ≠ eNew ∧ x ≠ v ∧ y ≠ v ∧ G.IsLink e x y) :=
  Iff.rfl

/-- Finiteness of `V(bypassVertex G v u w eNew)` under `Finite V(G)`. -/
theorem finite_vertexSet_bypassVertex (G : Graph α β) [Finite V(G)] (v u w : α) (eNew : β) :
    Finite V(bypassVertex G v u w eNew) := by
  rw [vertexSet_bypassVertex]
  infer_instance

/-- Finiteness of `E(bypassVertex G v u w eNew)` under `Finite E(G)`. -/
theorem finite_edgeSet_bypassVertex (G : Graph α β) [Finite E(G)] (v u w : α) (eNew : β) :
    Finite E(bypassVertex G v u w eNew) := by
  have hsub : E(bypassVertex G v u w eNew) ⊆ insert eNew E(G) := by
    intro e he
    obtain ⟨x, y, hxy⟩ := (bypassVertex G v u w eNew).exists_isLink_of_mem_edgeSet he
    rw [bypassVertex_isLink] at hxy
    rcases hxy with ⟨rfl, _⟩ | ⟨_, _, _, hxy⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem eNew hxy.edge_mem
  exact Set.Finite.to_subtype ((Set.toFinite E(G)).insert eNew |>.subset hsub)

/-- For any loopless vertex `v` of degree `2`, there exist distinct incident edges `e₁ ≠ e₂` and
neighbors `u, w` (possibly `u = w`) such that `G.incidenceSet v = {e₁, e₂}` and `G.IsLink e₁ v u`,
`G.IsLink e₂ v w`. -/
theorem exists_degree_two_neighbors [Finite E(G)] {v : α}
    (hloop : G.loopSet v = ∅) (hdeg : G.degree v = 2) :
    ∃ u w e₁ e₂, e₁ ≠ e₂ ∧ G.incidenceSet v = {e₁, e₂} ∧
      G.IsLink e₁ v u ∧ G.IsLink e₂ v w := by
  have hfin : (G.incidenceSet v).Finite := G.finite_incidenceSet v
  rw [G.degree_eq_ncard_add_ncard hfin, hloop, ncard_empty, add_zero] at hdeg
  obtain ⟨e₁, e₂, he₁₂, hinc⟩ := ncard_eq_two.mp hdeg
  have he₁ : G.Inc e₁ v := (G.mem_incidenceSet v e₁).mp (hinc ▸ mem_insert e₁ {e₂})
  have he₂ : G.Inc e₂ v := (G.mem_incidenceSet v e₂).mp (hinc ▸ mem_insert_of_mem e₁ rfl)
  obtain ⟨u, h₁⟩ := he₁
  obtain ⟨w, h₂⟩ := he₂
  exact ⟨u, w, e₁, e₂, he₁₂, hinc, h₁, h₂⟩

private theorem deleteVerts_bypassVertex_eq_of_mem {G : Graph α β} {v u w : α} {eNew : β}
    (heNew : eNew ∉ E(G)) {X : Set α} (huw : u ∈ X ∨ w ∈ X) :
    (bypassVertex G v u w eNew).deleteVerts X = (G.deleteVerts X).deleteVerts {v} := by
  refine Graph.ext ?_ fun e x y ↦ ?_
  · rw [Graph.vertexSet_deleteVerts, vertexSet_bypassVertex, deleteVerts_comm,
      Graph.vertexSet_deleteVerts, Graph.vertexSet_deleteVerts]
  · simp only [Graph.deleteVerts_isLink, bypassVertex_isLink, mem_singleton_iff]
    constructor
    · rintro ⟨⟨rfl, _, _, hxy⟩ | ⟨_, hxv, hyv, heG⟩, hxX, hyX⟩
      · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases huw with hu | hw <;> simp_all
      · exact ⟨⟨heG, hxX, hyX⟩, hxv, hyv⟩
    · rintro ⟨⟨heG, hxX, hyX⟩, hxv, hyv⟩
      have heNew' : e ≠ eNew := fun h ↦ heNew (h ▸ heG.edge_mem)
      exact ⟨Or.inr ⟨heNew', hxv, hyv, heG⟩, hxX, hyX⟩

private theorem deleteVerts_bypassVertex_eq_bypassVertex_deleteVerts {G : Graph α β}
    {v u w : α} {eNew : β} (X : Set α) :
    (bypassVertex G v u w eNew).deleteVerts X = bypassVertex (G.deleteVerts X) v u w eNew := by
  refine Graph.ext ?_ fun e x y ↦ ?_
  · simp only [Graph.vertexSet_deleteVerts, vertexSet_bypassVertex]
    ext z
    simp only [mem_sdiff, mem_singleton_iff]
    tauto
  · simp only [Graph.deleteVerts_isLink, bypassVertex_isLink, Graph.vertexSet_deleteVerts,
      mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨rfl, hu, hw, hxy⟩ | ⟨hne, hxv, hyv, heG⟩, hxX, hyX⟩
      · refine Or.inl ⟨rfl, ⟨⟨hu.1, ?_⟩, hu.2⟩, ⟨⟨hw.1, ?_⟩, hw.2⟩, hxy⟩
        · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      · exact Or.inr ⟨hne, hxv, hyv, heG, hxX, hyX⟩
    · rintro (⟨rfl, hu, hw, hxy⟩ | ⟨hne, hxv, hyv, heG, hxX, hyX⟩)
      · refine ⟨Or.inl ⟨rfl, ⟨hu.1.1, hu.2⟩, ⟨hw.1.1, hw.2⟩, hxy⟩, ?_, ?_⟩
        · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hu.1.2, hw.1.2]
        · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hw.1.2, hu.1.2]
      · exact ⟨Or.inr ⟨hne, hxv, hyv, heG⟩, hxX, hyX⟩

private theorem neighbor_eq_u_or_w {G : Graph α β} {v u w a : α} {e e₁ e₂ : β}
    (hinc : G.incidenceSet v = {e₁, e₂}) (h₁ : G.IsLink e₁ v u)
    (h₂ : G.IsLink e₂ v w) (he : G.IsLink e a v) : a = u ∨ a = w := by
  have hemem : e ∈ G.incidenceSet v := (G.mem_incidenceSet v e).mpr he.inc_right
  rw [hinc, mem_insert_iff, mem_singleton_iff] at hemem
  rcases hemem with rfl | rfl
  · exact Or.inl (h₁.right_unique he.symm).symm
  · exact Or.inr (h₂.right_unique he.symm).symm

private theorem reachable_bypassVertex_of_walk_len {G : Graph α β} {v u w : α} {eNew e₁ e₂ : β}
    (hloop : G.loopSet v = ∅) (hinc : G.incidenceSet v = {e₁, e₂})
    (h₁ : G.IsLink e₁ v u) (h₂ : G.IsLink e₂ v w) (heNew : eNew ∉ E(G)) :
    ∀ n : ℕ, ∀ {a b : α} (p : G.Walk a b), p.length ≤ n →
      a ∈ V(G) → a ≠ v → b ≠ v → (bypassVertex G v u w eNew).Reachable a b
  | 0, a, b, p, hlen, haV, ha, _ => by
    obtain rfl : a = b := Graph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact Graph.Reachable.refl ⟨haV, ha⟩
  | n + 1, a, b, p, hlen, haV, ha, hb => by
    have huG : u ∈ V(G) \ {v} :=
      ⟨h₁.right_mem, fun h ↦ by simpa [hloop] using (G.mem_loopSet v e₁).mpr (h ▸ h₁)⟩
    have hwG : w ∈ V(G) \ {v} :=
      ⟨h₂.right_mem, fun h ↦ by simpa [hloop] using (G.mem_loopSet v e₂).mpr (h ▸ h₂)⟩
    have heNew_link : (bypassVertex G v u w eNew).IsLink eNew u w :=
      (bypassVertex_isLink G v u w eNew eNew u w).mpr (Or.inl ⟨rfl, huG, hwG, rfl⟩)
    cases p with
    | nil => exact Graph.Reachable.refl ⟨haV, ha⟩
    | @cons a c b e hac pcb =>
      simp only [Graph.Walk.length_cons] at hlen
      by_cases hcv : c = v
      · cases pcb with
        | nil => exact (hb hcv).elim
        | @cons _ d b e' hvd pdb =>
          simp only [Graph.Walk.length_cons] at hlen
          rw [hcv] at hac hvd
          have hdv : d ≠ v := fun h ↦ by
            simpa [hloop] using (G.mem_loopSet v e').mpr (h ▸ hvd)
          have had : (bypassVertex G v u w eNew).Reachable a d := by
            rcases neighbor_eq_u_or_w hinc h₁ h₂ hac with rfl | rfl <;>
              rcases neighbor_eq_u_or_w hinc h₁ h₂ hvd.symm with rfl | rfl
            · exact Graph.Reachable.refl huG
            · exact heNew_link.reachable
            · exact heNew_link.symm.reachable
            · exact Graph.Reachable.refl hwG
          exact had.trans (reachable_bypassVertex_of_walk_len hloop hinc h₁ h₂ heNew
            n pdb (by omega) hvd.right_mem hdv hb)
      · have hene : e ≠ eNew := fun h ↦ heNew (h ▸ hac.edge_mem)
        have hacH : (bypassVertex G v u w eNew).IsLink e a c :=
          (bypassVertex_isLink G v u w eNew e a c).mpr (Or.inr ⟨hene, ha, hcv, hac⟩)
        exact hacH.reachable.trans
          (reachable_bypassVertex_of_walk_len hloop hinc h₁ h₂ heNew n pcb (by omega)
            hac.right_mem hcv hb)

private theorem reachable_of_walk_bypassVertex_len {G : Graph α β} {v u w : α} {eNew e₁ e₂ : β}
    (h₁ : G.IsLink e₁ v u) (h₂ : G.IsLink e₂ v w) :
    ∀ n : ℕ, ∀ {a b : α} (p : (bypassVertex G v u w eNew).Walk a b), p.length ≤ n →
      a ∈ V(bypassVertex G v u w eNew) → G.Reachable a b
  | 0, a, b, p, hlen, haH => by
    obtain rfl : a = b := Graph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact Graph.Reachable.refl haH.1
  | n + 1, a, b, p, hlen, haH => by
    cases p with
    | nil => exact Graph.Reachable.refl haH.1
    | @cons a c b e hac pcb =>
      simp only [Graph.Walk.length_cons] at hlen
      have hac' := hac
      rw [bypassVertex_isLink] at hac'
      have hacG : G.Reachable a c := by
        rcases hac' with ⟨_, _, _, hxy⟩ | ⟨_, _, _, heG⟩
        · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h₁.symm.reachable.trans h₂.reachable
          · exact h₂.symm.reachable.trans h₁.reachable
        · exact heG.reachable
      exact hacG.trans
        (reachable_of_walk_bypassVertex_len h₁ h₂ n pcb (by omega) hac.right_mem)

private theorem reachable_of_reachable_bypassVertex {G : Graph α β} {v u w : α} {eNew e₁ e₂ : β}
    (h₁ : G.IsLink e₁ v u) (h₂ : G.IsLink e₂ v w) {a b : α}
    (hab : (bypassVertex G v u w eNew).Reachable a b) :
    G.Reachable a b := by
  obtain ⟨haH, ⟨p⟩⟩ := Graph.reachable_def.mp hab
  exact reachable_of_walk_bypassVertex_len h₁ h₂ p.length p le_rfl haH

private theorem reachable_bypassVertex_iff {G : Graph α β} {v u w : α} {eNew e₁ e₂ : β}
    (hloop : G.loopSet v = ∅) (hinc : G.incidenceSet v = {e₁, e₂})
    (h₁ : G.IsLink e₁ v u) (h₂ : G.IsLink e₂ v w) (heNew : eNew ∉ E(G))
    {a b : α} (ha : a ∈ V(G) \ {v}) (hb : b ∈ V(G) \ {v}) :
    (bypassVertex G v u w eNew).Reachable a b ↔ G.Reachable a b := by
  refine ⟨reachable_of_reachable_bypassVertex h₁ h₂, fun hab ↦ ?_⟩
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hab
  exact reachable_bypassVertex_of_walk_len hloop hinc h₁ h₂ heNew p.length p le_rfl ha.1 ha.2 hb.2

private theorem isRPseudoforest_bypassVertex_iff [Finite V(G)] [Finite E(G)]
    {v u w : α} {eNew e₁ e₂ : β}
    (hv : v ∈ V(G)) (hloop : G.loopSet v = ∅) (he₁₂ : e₁ ≠ e₂)
    (hinc : G.incidenceSet v = {e₁, e₂}) (h₁ : G.IsLink e₁ v u) (h₂ : G.IsLink e₂ v w)
    (heNew : eNew ∉ E(G)) :
    IsRPseudoforest r (bypassVertex G v u w eNew) ↔ IsRPseudoforest r G := by
  let H := bypassVertex G v u w eNew
  have hVH : Finite V(H) := finite_vertexSet_bypassVertex G v u w eNew
  have hEH : Finite E(H) := finite_edgeSet_bypassVertex G v u w eNew
  have huH : u ∈ V(H) :=
    ⟨h₁.right_mem, fun h ↦ by simpa [hloop] using (G.mem_loopSet v e₁).mpr (h ▸ h₁)⟩
  have hwH : w ∈ V(H) :=
    ⟨h₂.right_mem, fun h ↦ by simpa [hloop] using (G.mem_loopSet v e₂).mpr (h ▸ h₂)⟩
  have heNewH : H.IsLink eNew u w :=
    (bypassVertex_isLink G v u w eNew eNew u w).mpr (Or.inl ⟨rfl, huH, hwH, rfl⟩)
  let CH := H.connectedComponentOf u huH
  let CG := G.connectedComponentOf v hv
  have hVCH : V(CH.1) = V(CG.1) \ {v} := by
    ext z
    rw [H.mem_vertexSet_connectedComponentOf_iff huH, mem_sdiff,
      G.mem_vertexSet_connectedComponentOf_iff hv]
    constructor
    · intro huz
      have hzH : z ∈ V(H) := huz.right_mem
      rw [vertexSet_bypassVertex] at hzH
      refine ⟨?_, hzH.2⟩
      exact h₁.reachable.trans ((reachable_bypassVertex_iff hloop hinc h₁ h₂ heNew huH hzH).mp huz)
    · rintro ⟨hvz, hzv⟩
      have hzH : z ∈ V(H) := ⟨hvz.right_mem, hzv⟩
      exact (reachable_bypassVertex_iff hloop hinc h₁ h₂ heNew huH hzH).mpr
        (h₁.symm.reachable.trans hvz)
  have hvCG : v ∈ V(CG.1) := G.mem_vertexSet_connectedComponentOf_self hv
  have he₁CG : e₁ ∈ E(CG.1) :=
    (CG.property.isClosedSubgraph.isLink_congr hvCG).mpr h₁ |>.edge_mem
  have he₂CG : e₂ ∈ E(CG.1) :=
    (CG.property.isClosedSubgraph.isLink_congr hvCG).mpr h₂ |>.edge_mem
  have heNewCG : eNew ∉ E(CG.1) := fun h ↦ heNew (CG.property.le.edgeSet_mono h)
  have hECH : E(CH.1) = insert eNew (E(CG.1) \ {e₁, e₂}) := by
    ext e
    simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
    constructor
    · intro heCH
      obtain ⟨x, y, hxy⟩ := CH.1.exists_isLink_of_mem_edgeSet heCH
      have hxCH : x ∈ V(CH.1) := hxy.left_mem
      have hxyH : H.IsLink e x y := hxy.mono CH.property.le
      rw [bypassVertex_isLink] at hxyH
      rcases hxyH with ⟨rfl, _⟩ | ⟨_, hxv, hyv, hxyG⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨?_, fun h ↦ ?_⟩
        · rw [hVCH] at hxCH
          exact (CG.property.isClosedSubgraph.isLink_congr hxCH.1).mpr hxyG |>.edge_mem
        · have heinc : G.Inc e v := by
            rw [← G.mem_incidenceSet, hinc, mem_insert_iff, mem_singleton_iff]
            exact h
          rcases heinc.eq_or_eq_of_isLink hxyG with rfl | rfl
          · exact hxv rfl
          · exact hyv rfl
    · rintro (rfl | ⟨heCG, he12⟩)
      · have huCH : u ∈ V(CH.1) := H.mem_vertexSet_connectedComponentOf_self huH
        exact (CH.property.isClosedSubgraph.isLink_congr huCH).mpr heNewH |>.edge_mem
      · obtain ⟨x, y, hxyCG⟩ := CG.1.exists_isLink_of_mem_edgeSet heCG
        have hxyG : G.IsLink e x y := hxyCG.mono CG.property.le
        have hxv : x ≠ v := fun h ↦ by
          have heinc : e ∈ G.incidenceSet v := (G.mem_incidenceSet v e).mpr (h ▸ hxyG.inc_left)
          rw [hinc, mem_insert_iff, mem_singleton_iff] at heinc
          exact he12 heinc
        have hyv : y ≠ v := fun h ↦ by
          have heinc : e ∈ G.incidenceSet v := (G.mem_incidenceSet v e).mpr (h ▸ hxyG.inc_right)
          rw [hinc, mem_insert_iff, mem_singleton_iff] at heinc
          exact he12 heinc
        have hene : e ≠ eNew := fun h ↦ heNew (h ▸ hxyG.edge_mem)
        have hxyH : H.IsLink e x y :=
          (bypassVertex_isLink G v u w eNew e x y).mpr (Or.inr ⟨hene, hxv, hyv, hxyG⟩)
        have hxCH : x ∈ V(CH.1) := by rw [hVCH]; exact ⟨hxyCG.left_mem, hxv⟩
        exact (CH.property.isClosedSubgraph.isLink_congr hxCH).mpr hxyH |>.edge_mem
  have hCH_iff_CG :
      E(CH.1).ncard + 1 ≤ V(CH.1).ncard + r ↔ E(CG.1).ncard + 1 ≤ V(CG.1).ncard + r := by
    have hVCGfin : V(CG.1).Finite := (Set.toFinite V(G)).subset CG.property.le.vertexSet_mono
    have hECGfin : E(CG.1).Finite := (Set.toFinite E(G)).subset CG.property.le.edgeSet_mono
    have hVstep : V(CH.1).ncard + 1 = V(CG.1).ncard := by
      rw [hVCH]
      exact ncard_sdiff_singleton_add_one hvCG hVCGfin
    have hsub12 : ({e₁, e₂} : Set β) ⊆ E(CG.1) :=
      insert_subset he₁CG (singleton_subset_iff.mpr he₂CG)
    have hE12 : (E(CG.1) \ {e₁, e₂}).ncard + 2 = E(CG.1).ncard := by
      have h := ncard_sdiff_add_ncard_of_subset hsub12 hECGfin
      rwa [ncard_pair he₁₂] at h
    have heNew_not : eNew ∉ E(CG.1) \ {e₁, e₂} := fun h ↦ heNewCG h.1
    have hEstep : E(CH.1).ncard = (E(CG.1) \ {e₁, e₂}).ncard + 1 := by
      rw [hECH]
      exact ncard_insert_of_notMem heNew_not (hECGfin.subset sdiff_subset)
    omega
  change IsRPseudoforest r H ↔ IsRPseudoforest r G
  rw [isRPseudoforest_iff_forall_component_ncard_edgeSet_add_one_le,
    isRPseudoforest_iff_forall_component_ncard_edgeSet_add_one_le]
  constructor
  · intro hHall D
    by_cases hDCG : D = CG
    · subst hDCG
      exact hCH_iff_CG.mp (hHall CH)
    · have hvD : v ∉ V(D.1) := fun hv' ↦
        hDCG (Graph.ConnectedComponent.eq_of_mem_of_mem hv' hvCG)
      have hDclosedH : D.1 ≤c H := by
        refine Graph.IsClosedSubgraph.mk'
          ⟨fun x hx ↦ ⟨D.property.le.vertexSet_mono hx, fun hxv ↦ hvD (hxv ▸ hx)⟩,
            fun e x y hxy ↦ ?_⟩
          fun e x hex hxD ↦ ?_
        · have hxyG : G.IsLink e x y := hxy.mono D.property.le
          have hene : e ≠ eNew := fun h ↦ heNew (h ▸ hxyG.edge_mem)
          exact (bypassVertex_isLink G v u w eNew e x y).mpr
            (Or.inr ⟨hene, fun h ↦ hvD (h ▸ hxy.left_mem),
              fun h ↦ hvD (h ▸ hxy.right_mem), hxyG⟩)
        · obtain ⟨y, hxyH⟩ := hex
          rw [bypassVertex_isLink] at hxyH
          rcases hxyH with ⟨rfl, _, _, hxy⟩ | ⟨_, _, _, hxyG⟩
          · have hxCG : x ∈ V(CG.1) := by
              rw [G.mem_vertexSet_connectedComponentOf_iff hv]
              rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h₁.reachable
              · exact h₂.reachable
            exact False.elim (hDCG (Graph.ConnectedComponent.eq_of_mem_of_mem hxD hxCG))
          · exact (D.property.isClosedSubgraph.isLink_congr hxD).mpr hxyG |>.edge_mem
      have hDcompH : D.1.IsConnectedComponentOf H :=
        isConnectedComponentOf_of_isClosedSubgraph_of_connected hDclosedH D.property.connected
      exact hHall ⟨D.1, hDcompH⟩
  · intro hGall D
    by_cases hDCH : D = CH
    · subst hDCH
      exact hCH_iff_CG.mpr (hGall CG)
    · have huD : u ∉ V(D.1) := fun hu' ↦
        hDCH (Graph.ConnectedComponent.eq_of_mem_of_mem hu'
          (H.mem_vertexSet_connectedComponentOf_self huH))
      have hwD : w ∉ V(D.1) := fun hw' ↦
        hDCH (Graph.ConnectedComponent.eq_of_mem_of_mem hw'
          ((H.mem_vertexSet_connectedComponentOf_iff huH).mpr heNewH.reachable))
      have hDclosedG : D.1 ≤c G := by
        refine Graph.IsClosedSubgraph.mk'
          ⟨fun x hx ↦ (D.property.le.vertexSet_mono hx).1, fun e x y hxy ↦ ?_⟩
          fun e x hex hxD ↦ ?_
        · have hxyH : H.IsLink e x y := hxy.mono D.property.le
          rw [bypassVertex_isLink] at hxyH
          rcases hxyH with ⟨rfl, _, _, hxy'⟩ | ⟨_, _, _, hxyG⟩
          · rcases Sym2.eq_iff.mp hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact False.elim (huD hxy.left_mem)
            · exact False.elim (hwD hxy.left_mem)
          · exact hxyG
        · obtain ⟨y, hxyG⟩ := hex
          have hxH := D.property.le.vertexSet_mono hxD
          have hxv : x ≠ v := hxH.2
          have hyv : y ≠ v := fun h ↦ by
            rcases neighbor_eq_u_or_w hinc h₁ h₂ (h ▸ hxyG) with rfl | rfl
            · exact huD hxD
            · exact hwD hxD
          have hene : e ≠ eNew := fun h ↦ heNew (h ▸ hxyG.edge_mem)
          have hxyH : H.IsLink e x y :=
            (bypassVertex_isLink G v u w eNew e x y).mpr (Or.inr ⟨hene, hxv, hyv, hxyG⟩)
          exact (D.property.isClosedSubgraph.isLink_congr hxD).mpr hxyH |>.edge_mem
      have hDcompG : D.1.IsConnectedComponentOf G :=
        isConnectedComponentOf_of_isClosedSubgraph_of_connected hDclosedG D.property.connected
      exact hGall ⟨D.1, hDcompG⟩

/-- **Lemma 1 (Reduction Rule 5, `arXiv:2011.12500v1`)**: bypassing a degree-`2` vertex `v`
with incident edges `e₁ ≠ e₂` to neighbors `u, w` and fresh edge `eNew ∉ E(G)` yields an equivalent
instance `(bypassVertex G v u w eNew, r, k)`. -/
theorem bypassVertex_safe [Finite V(G)] [Finite E(G)]
    {v u w : α} {e₁ e₂ eNew : β}
    (hv : v ∈ V(G)) (hloop : G.loopSet v = ∅) (he₁₂ : e₁ ≠ e₂)
    (hinc : G.incidenceSet v = {e₁, e₂}) (h₁ : G.IsLink e₁ v u) (h₂ : G.IsLink e₂ v w)
    (heNew : eNew ∉ E(G)) (k : ℤ) :
    IsYesInstance (bypassVertex G v u w eNew) r k ↔ IsYesInstance G r k := by
  let H := bypassVertex G v u w eNew
  have hVH : Finite V(H) := finite_vertexSet_bypassVertex G v u w eNew
  have hEH : Finite E(H) := finite_edgeSet_bypassVertex G v u w eNew
  have huv : u ≠ v := fun h ↦ by simpa [hloop] using (G.mem_loopSet v e₁).mpr (h ▸ h₁)
  have hwv : w ≠ v := fun h ↦ by simpa [hloop] using (G.mem_loopSet v e₂).mpr (h ▸ h₂)
  constructor
  · rintro ⟨X, hX⟩
    have hvX : v ∉ X := fun h ↦ (hX.vertexSet_subset h).2 (mem_singleton v)
    have hsubG : X ⊆ V(G) := hX.vertexSet_subset.trans (by simp)
    have hdelG : IsRPseudoforest r (G.deleteVerts X) := by
      by_cases huw : u ∈ X ∨ w ∈ X
      · have hV' : Finite V(G.deleteVerts X) := by
          rw [Graph.vertexSet_deleteVerts]; infer_instance
        have hE' : Finite E(G.deleteVerts X) :=
          (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono
        have hdeg' : (G.deleteVerts X).degree v ≤ 1 := by
          have hinc' : (G.deleteVerts X).incidenceSet v ⊆ {e₁, e₂} := by
            intro e he
            rw [Graph.mem_incidenceSet, deleteVerts_inc] at he
            obtain ⟨y, hy⟩ := he
            rw [← hinc, Graph.mem_incidenceSet]
            exact hy.1.inc_left
          have hnot_both : ¬ (e₁ ∈ (G.deleteVerts X).incidenceSet v ∧
              e₂ ∈ (G.deleteVerts X).incidenceSet v) := by
            rintro ⟨he1', he2'⟩
            rw [Graph.mem_incidenceSet, deleteVerts_inc] at he1' he2'
            obtain ⟨y₁, hy₁⟩ := he1'
            obtain ⟨y₂, hy₂⟩ := he2'
            obtain rfl : y₁ = u := hy₁.1.right_unique h₁
            obtain rfl : y₂ = w := hy₂.1.right_unique h₂
            rcases huw with hu | hw
            · exact hy₁.2.2 hu
            · exact hy₂.2.2 hw
          have hsub_single : ∃ e₀, (G.deleteVerts X).incidenceSet v ⊆ {e₀} := by
            by_cases he1' : e₁ ∈ (G.deleteVerts X).incidenceSet v
            · refine ⟨e₁, fun e he ↦ ?_⟩
              have he12 := hinc' he
              rw [mem_insert_iff, mem_singleton_iff] at he12
              rcases he12 with rfl | rfl
              · exact mem_singleton _
              · exact False.elim (hnot_both ⟨he1', he⟩)
            · refine ⟨e₂, fun e he ↦ ?_⟩
              have he12 := hinc' he
              rw [mem_insert_iff, mem_singleton_iff] at he12
              rcases he12 with rfl | rfl
              · exact False.elim (he1' he)
              · exact mem_singleton _
          obtain ⟨e₀, he₀⟩ := hsub_single
          have hloop' : (G.deleteVerts X).loopSet v = ∅ := by
            ext e
            simp only [Graph.mem_loopSet, ← Graph.isLink_self_iff, Graph.deleteVerts_isLink,
              mem_empty_iff_false, iff_false, not_and]
            intro hvv _ _
            have hmem : e ∈ G.loopSet v := (G.mem_loopSet v e).mpr hvv
            rw [hloop] at hmem
            exact hmem
          have hfin' : ((G.deleteVerts X).incidenceSet v).Finite :=
            (G.finite_incidenceSet v).subset (fun e he ↦ by
              rw [Graph.mem_incidenceSet, deleteVerts_inc] at he
              obtain ⟨y, hy⟩ := he
              exact (G.mem_incidenceSet v e).mpr hy.1.inc_left)
          rw [Graph.degree_eq_ncard_add_ncard hfin', hloop', ncard_empty, add_zero]
          exact (ncard_le_ncard he₀ (finite_singleton e₀)).trans (by simp)
        have hvG' : v ∈ V(G.deleteVerts X) := by
          rw [Graph.vertexSet_deleteVerts]
          exact ⟨hv, hvX⟩
        rw [isRPseudoforest_iff_deleteVerts_singleton_of_degree_le_one hvG' hdeg',
          ← deleteVerts_bypassVertex_eq_of_mem heNew huw]
        exact hX.isRPseudoforest
      · push Not at huw
        obtain ⟨huX, hwX⟩ := huw
        let G' := G.deleteVerts X
        have hVG' : Finite V(G') := by rw [Graph.vertexSet_deleteVerts]; infer_instance
        have hEG' : Finite E(G') := (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono
        have hvG' : v ∈ V(G') := by
          rw [Graph.vertexSet_deleteVerts]
          exact ⟨hv, hvX⟩
        have hloopG' : G'.loopSet v = ∅ := by
          ext e
          simp only [G', Graph.mem_loopSet, ← Graph.isLink_self_iff, Graph.deleteVerts_isLink,
            mem_empty_iff_false, iff_false, not_and]
          intro hvv _ _
          have hmem : e ∈ G.loopSet v := (G.mem_loopSet v e).mpr hvv
          rw [hloop] at hmem
          exact hmem
        have h₁G' : G'.IsLink e₁ v u := (G.deleteVerts_isLink X).mpr ⟨h₁, hvX, huX⟩
        have h₂G' : G'.IsLink e₂ v w := (G.deleteVerts_isLink X).mpr ⟨h₂, hvX, hwX⟩
        have hincG' : G'.incidenceSet v = {e₁, e₂} := by
          ext e
          simp only [G', Graph.mem_incidenceSet, deleteVerts_inc, mem_insert_iff,
            mem_singleton_iff]
          constructor
          · rintro ⟨y, hy, _, _⟩
            have heG : e ∈ G.incidenceSet v := (G.mem_incidenceSet v e).mpr hy.inc_left
            rwa [hinc, mem_insert_iff, mem_singleton_iff] at heG
          · rintro (rfl | rfl)
            · exact ⟨u, h₁, hvX, huX⟩
            · exact ⟨w, h₂, hvX, hwX⟩
        have heNewG' : eNew ∉ E(G') := fun h ↦ heNew (Graph.deleteVerts_le.edgeSet_mono h)
        have hiso :=
          isRPseudoforest_bypassVertex_iff (r := r) hvG' hloopG' he₁₂ hincG' h₁G' h₂G' heNewG'
        rw [← deleteVerts_bypassVertex_eq_bypassVertex_deleteVerts] at hiso
        exact hiso.mp hX.isRPseudoforest
    exact isYesInstance_of_deletionSet
      (isRPseudoforestDeletionSet_mk hsubG hX.finite hX.ncard_le hdelG)
  · rintro ⟨X, hX⟩
    by_cases hvX : v ∈ X
    · let X' := insert u (X \ {v})
      have hvX' : v ∉ X' := by simp [X', huv.symm]
      have hsubH : X' ⊆ V(H) := by
        intro z hz
        rw [vertexSet_bypassVertex, mem_sdiff, mem_singleton_iff]
        rcases mem_insert_iff.mp hz with rfl | hz'
        · exact ⟨h₁.right_mem, huv⟩
        · exact ⟨hX.vertexSet_subset hz'.1, hz'.2⟩
      have hfinX' : X'.Finite := (hX.finite.subset sdiff_subset).insert u
      have hcardX' : (X'.ncard : ℤ) ≤ k := by
        have h1 : (insert u (X \ {v})).ncard ≤ (X \ {v}).ncard + 1 :=
          ncard_insert_le u (X \ {v})
        have h2 : (X \ {v}).ncard + 1 = X.ncard :=
          ncard_sdiff_singleton_add_one hvX hX.finite
        have := hX.ncard_le
        dsimp only [X']
        omega
      have hdelH : IsRPseudoforest r (H.deleteVerts X') := by
        have huX' : u ∈ X' := mem_insert u (X \ {v})
        rw [deleteVerts_bypassVertex_eq_of_mem heNew (Or.inl huX')]
        have heq : (G.deleteVerts X').deleteVerts {v} = (G.deleteVerts X).deleteVerts {u} := by
          rw [deleteVerts_deleteVerts, deleteVerts_deleteVerts]
          congr 1
          ext z
          simp only [X', mem_union, mem_insert_iff, mem_sdiff, mem_singleton_iff]
          by_cases hzv : z = v
          · subst hzv
            tauto
          · tauto
        rw [heq]
        exact hX.isRPseudoforest.deleteVerts {u}
      exact isYesInstance_of_deletionSet
        (isRPseudoforestDeletionSet_mk hsubH hfinX' hcardX' hdelH)
    · have hsubH : X ⊆ V(H) := fun z hz ↦ ⟨hX.vertexSet_subset hz, fun hzv ↦ hvX (hzv ▸ hz)⟩
      have hdelH : IsRPseudoforest r (H.deleteVerts X) := by
        by_cases huw : u ∈ X ∨ w ∈ X
        · rw [deleteVerts_bypassVertex_eq_of_mem heNew huw]
          exact hX.isRPseudoforest.deleteVerts {v}
        · push Not at huw
          obtain ⟨huX, hwX⟩ := huw
          let G' := G.deleteVerts X
          have hVG' : Finite V(G') := by rw [Graph.vertexSet_deleteVerts]; infer_instance
          have hEG' : Finite E(G') := (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono
          have hvG' : v ∈ V(G') := by
            rw [Graph.vertexSet_deleteVerts]
            exact ⟨hv, hvX⟩
          have hloopG' : G'.loopSet v = ∅ := by
            ext e
            simp only [G', Graph.mem_loopSet, ← Graph.isLink_self_iff, Graph.deleteVerts_isLink,
              mem_empty_iff_false, iff_false, not_and]
            intro hvv _ _
            have hmem : e ∈ G.loopSet v := (G.mem_loopSet v e).mpr hvv
            rw [hloop] at hmem
            exact hmem
          have h₁G' : G'.IsLink e₁ v u := (G.deleteVerts_isLink X).mpr ⟨h₁, hvX, huX⟩
          have h₂G' : G'.IsLink e₂ v w := (G.deleteVerts_isLink X).mpr ⟨h₂, hvX, hwX⟩
          have hincG' : G'.incidenceSet v = {e₁, e₂} := by
            ext e
            simp only [G', Graph.mem_incidenceSet, deleteVerts_inc, mem_insert_iff,
              mem_singleton_iff]
            constructor
            · rintro ⟨y, hy, _, _⟩
              have heG : e ∈ G.incidenceSet v := (G.mem_incidenceSet v e).mpr hy.inc_left
              rwa [hinc, mem_insert_iff, mem_singleton_iff] at heG
            · rintro (rfl | rfl)
              · exact ⟨u, h₁, hvX, huX⟩
              · exact ⟨w, h₂, hvX, hwX⟩
          have heNewG' : eNew ∉ E(G') := fun h ↦ heNew (Graph.deleteVerts_le.edgeSet_mono h)
          have hiso :=
            isRPseudoforest_bypassVertex_iff (r := r) hvG' hloopG' he₁₂ hincG' h₁G' h₂G' heNewG'
          rw [← deleteVerts_bypassVertex_eq_bypassVertex_deleteVerts] at hiso
          exact hiso.mpr hX.isRPseudoforest
      exact isYesInstance_of_deletionSet
        (isRPseudoforestDeletionSet_mk hsubH hX.finite hX.ncard_le hdelH)

end Rule5Bypass

section Rule6AndReduced

variable {α β : Type*} {r : ℕ} {k : ℤ} {G : Graph α β}

/-- **Reduction Rule 6 (`arXiv:2011.12500v1`)**: if `k < 0`, `(G, r, k)` is a
no-instance. -/
theorem reductionRule6_safe (hk : k < 0) : ¬ IsYesInstance G r k :=
  not_isYesInstance_of_neg hk

/-- An instance `(G, r, k)` is reduced if none of Reduction Rules 1–6 applies to it:
1. No connected component of `G` is an `r`-pseudoforest;
2. Every vertex `v ∈ V(G)` carries at most `r` loops;
3. Every pair of vertices `u, v ∈ V(G)` has edge multiplicity at most `r + 2`;
4. Every vertex `v ∈ V(G)` has degree at least `2`;
5. Every vertex `v ∈ V(G)` of degree `2` carries a self-loop (so no loopless degree-`2` vertex can
   be bypassed);
6. `0 ≤ k`. -/
def IsReduced (G : Graph α β) (r : ℕ) (k : ℤ) : Prop :=
  (∀ C : G.ConnectedComponent, ¬ IsRPseudoforest r C.1) ∧
  (∀ v ∈ V(G), (G.loopSet v).ncard ≤ r) ∧
  (∀ u ∈ V(G), ∀ v ∈ V(G), G.edgeMultiplicity u v ≤ r + 2) ∧
  (∀ v ∈ V(G), 2 ≤ G.degree v) ∧
  (∀ v ∈ V(G), G.degree v = 2 → (G.loopSet v).Nonempty) ∧
  0 ≤ k

/-- Unfolding characterization of `IsReduced`. -/
theorem isReduced_def (G : Graph α β) (r : ℕ) (k : ℤ) :
    IsReduced G r k ↔
      (∀ C : G.ConnectedComponent, ¬ IsRPseudoforest r C.1) ∧
      (∀ v ∈ V(G), (G.loopSet v).ncard ≤ r) ∧
      (∀ u ∈ V(G), ∀ v ∈ V(G), G.edgeMultiplicity u v ≤ r + 2) ∧
      (∀ v ∈ V(G), 2 ≤ G.degree v) ∧
      (∀ v ∈ V(G), G.degree v = 2 → (G.loopSet v).Nonempty) ∧
      0 ≤ k :=
  Iff.rfl

/-- In a reduced instance, no connected component of `G` is an `r`-pseudoforest. -/
theorem IsReduced.not_isRPseudoforest_component (hred : IsReduced G r k)
    (C : G.ConnectedComponent) : ¬ IsRPseudoforest r C.1 :=
  hred.1 C

/-- **Property `(P3)` (`arXiv:2011.12500v1`)**: in a reduced instance `(G, r, k)`, every vertex
`v ∈ V(G)` has at most `r` loops. -/
theorem IsReduced.ncard_loopSet_le (hred : IsReduced G r k) {v : α} (hv : v ∈ V(G)) :
    (G.loopSet v).ncard ≤ r :=
  hred.2.1 v hv

/-- **Property `(P1)` (`arXiv:2011.12500v1`)**: in a reduced instance `(G, r, k)`, every edge `uv`
has multiplicity at most `r + 2`. -/
theorem IsReduced.edgeMultiplicity_le (hred : IsReduced G r k) {u v : α}
    (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    G.edgeMultiplicity u v ≤ r + 2 :=
  hred.2.2.1 u hu v hv

/-- In a reduced instance `(G, r, k)`, the parameter `k` is nonnegative. -/
theorem IsReduced.nonneg_k (hred : IsReduced G r k) : 0 ≤ k :=
  hred.2.2.2.2.2

private theorem walk_end_eq_of_nonloopIncidenceCount_zero {G : Graph α β} [Finite E(G)]
    {v : α} (hnon : G.nonloopIncidenceCount v = 0) :
    ∀ {a b : α}, G.Walk a b → a = v → b = v
  | _, _, .nil, hav => hav
  | a, b, .cons e hac pcb, hav => by
    subst a
    have hfin : (G.incidenceSet v \ G.loopSet v).Finite :=
      (G.finite_incidenceSet v).subset sdiff_subset
    have hnon' := hnon
    rw [G.nonloopIncidenceCount_def] at hnon'
    have hempty : G.incidenceSet v \ G.loopSet v = ∅ :=
      (ncard_eq_zero hfin).mp hnon'
    have hloop_e : G.IsLoopAt e v := by
      by_contra hl
      have hmem : e ∈ G.incidenceSet v \ G.loopSet v :=
        ⟨(G.mem_incidenceSet v e).mpr hac.inc_left, hl⟩
      rw [hempty] at hmem
      exact hmem
    exact walk_end_eq_of_nonloopIncidenceCount_zero hnon pcb (hac.right_unique hloop_e)

/-- **Property `(P2)` (`arXiv:2011.12500v1`)**: in any finite reduced instance `(G, r, k)`,
every vertex `v ∈ V(G)` has degree at least `3`. -/
theorem IsReduced.three_le_degree [Finite V(G)] [Finite E(G)] (hred : IsReduced G r k)
    {v : α} (hv : v ∈ V(G)) :
    3 ≤ G.degree v := by
  by_contra hlt
  have hge2 : 2 ≤ G.degree v := hred.2.2.2.1 v hv
  have hdeg2 : G.degree v = 2 := by omega
  obtain ⟨e₀, he₀⟩ := hred.2.2.2.2.1 v hv hdeg2
  have hloop_pos : 1 ≤ (G.loopSet v).ncard :=
    Nat.succ_le_of_lt ((ncard_pos (G.finite_loopSet v)).mpr ⟨e₀, he₀⟩)
  have hsplit := G.degree_eq_nonloopIncidenceCount_add_two_mul (G.finite_incidenceSet v)
  have hnon0 : G.nonloopIncidenceCount v = 0 := by omega
  have hloop1 : (G.loopSet v).ncard = 1 := by omega
  let C := G.connectedComponentOf v hv
  have hVC : V(C.1) = {v} := by
    ext w
    rw [G.mem_vertexSet_connectedComponentOf_iff hv, mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun h ↦ h.symm ▸ Graph.Reachable.refl hv⟩
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hw
    exact walk_end_eq_of_nonloopIncidenceCount_zero hnon0 p rfl
  have hEC : E(C.1) = G.loopSet v := by
    ext e
    refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · obtain ⟨x, y, hxy⟩ := C.1.exists_isLink_of_mem_edgeSet he
      have hx : x ∈ V(C.1) := hxy.left_mem
      have hy : y ∈ V(C.1) := hxy.right_mem
      rw [hVC, mem_singleton_iff] at hx hy
      rw [hx, hy] at hxy
      exact (G.mem_loopSet v e).mpr (hxy.mono C.property.le)
    · have hvC : v ∈ V(C.1) := G.mem_vertexSet_connectedComponentOf_self hv
      exact (C.property.isClosedSubgraph.isLink_congr hvC).mpr
        ((G.mem_loopSet v e).mp he) |>.edge_mem
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have := hred.ncard_loopSet_le hv
    omega
  · have hVCfin : Finite V(C.1) := (Set.toFinite V(G)).subset C.property.le.vertexSet_mono
    have hECfin : Finite E(C.1) := (Set.toFinite E(G)).subset C.property.le.edgeSet_mono
    have hCps : IsRPseudoforest r C.1 := by
      rw [connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le C.property.connected, hVC, hEC,
        ncard_singleton, hloop1]
      omega
    exact hred.not_isRPseudoforest_component C hCps

end Rule6AndReduced

end Papers.arxiv_2011_12500
