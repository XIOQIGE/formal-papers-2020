module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean T. Vittadello, Michael P. H. Stumpf,
   "Model comparison via simplicial complexes and persistent homology", arXiv:2012.13039,
   https://arxiv.org/abs/2012.13039, DOI: https://doi.org/10.1098/rsos.211361. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2012_13039.EquivalenceOperations

/-!
# Mutual-Inverse Constructions and Obstructions for Equivalence Operations

This module formalizes mutual-inverse constructions for Operations 1–5 on supported clique
complexes and the connected-component obstruction to Operation 2 (`subsec:Equivalence` in
`arXiv:2012.13039`) under standard Lean axioms. Building on
`Papers.arxiv_2012_13039.EquivalenceOperations`, we prove that nonadjacent-vertex identification
cannot merge non-isolated vertices in distinct connected components of the `1`-skeleton, establish
mutual-inverse vertex substitutions, construct the twin-split graph `splitGraph` witnessing the
duality between vertex splits and adjacent-vertex identifications, and show that nonadjacent twin
cloning pairs subcomplex inclusion with nonadjacent-vertex identification into reversible
admissible steps.

## Main declarations

- `Papers.arxiv_2012_13039.adjVertices_ne_of_not_reachable`,
  `Papers.arxiv_2012_13039.not_isNonadjacentVertexId_of_not_reachable`:
  disconnected-component obstruction to Operation 2.
- `Papers.arxiv_2012_13039.isVertexSub_map_subMap`,
  `Papers.arxiv_2012_13039.isVertexSub_symm_map_subMap`,
  `Papers.arxiv_2012_13039.reversibleAdmissibleStep_map_subMap`,
  `Papers.arxiv_2012_13039.supportedCliqueComplex_map_subMap`:
  mutual-inverse vertex substitution and its action on supported clique complexes.
- `Papers.arxiv_2012_13039.splitGraph`,
  `Papers.arxiv_2012_13039.isVertexSplit_supportedCliqueComplex`,
  `Papers.arxiv_2012_13039.isAdjacentVertexId_supportedCliqueComplex`,
  `Papers.arxiv_2012_13039.reversibleAdmissibleStep_split_supportedCliqueComplex`:
  twin-split graph construction pairing Operation 3 and Operation 1.
- `Papers.arxiv_2012_13039.isInclusionOp_clone_supportedCliqueComplex`,
  `Papers.arxiv_2012_13039.isNonadjacentVertexId_clone_supportedCliqueComplex`,
  `Papers.arxiv_2012_13039.reversibleAdmissibleStep_clone_supportedCliqueComplex`:
  nonadjacent twin cloning pairing Operation 4 and Operation 2.

## Source correspondence

-  (`arXiv:2012.13039`):
  - Connected-component obstruction for Operation 2: `adjVertices_ne_of_not_reachable`,
    `not_isNonadjacentVertexId_of_not_reachable`.
  - Mutual-inverse operations on supported clique complexes: `isVertexSub_map_subMap`,
    `isVertexSub_symm_map_subMap`, `reversibleAdmissibleStep_map_subMap`,
    `supportedCliqueComplex_map_subMap`, `splitGraph`, `isVertexSplit_supportedCliqueComplex`,
    `isAdjacentVertexId_supportedCliqueComplex`,
    `reversibleAdmissibleStep_split_supportedCliqueComplex`,
    `isInclusionOp_clone_supportedCliqueComplex`,
    `isNonadjacentVertexId_clone_supportedCliqueComplex`,
    `reversibleAdmissibleStep_clone_supportedCliqueComplex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13039

/-! ### Mutual-inverse constructions and Operation 2 component obstruction -/

section MutualInversesAndObstructions

variable {α : Type*}

/-- If `u` and `v` lie in distinct connected components of `K.oneSkeleton` and `u` has at least one
neighbor in `K`, then `adjVertices K u ≠ adjVertices K v`. -/
theorem adjVertices_ne_of_not_reachable {K : PreAbstractSimplicialComplex α} {u v : α}
    (hunreach : ¬ K.oneSkeleton.Reachable u v) (hne : (adjVertices K u).Nonempty) :
    adjVertices K u ≠ adjVertices K v := by
  intro heq
  obtain ⟨w, hwu⟩ := hne
  have hwv : w ∈ adjVertices K v := heq ▸ hwu
  exact hunreach ((mem_adjVertices_iff.mp hwu).reachable.trans
    (mem_adjVertices_iff.mp hwv).symm.reachable)

/-- **Operation 2 disjoint-component obstruction**: no nonadjacent-vertex identification can
identify two vertices `u` and `v` in distinct connected components of `K.oneSkeleton` when `u` is
non-isolated (`(adjVertices K u).Nonempty`). -/
theorem not_isNonadjacentVertexId_of_not_reachable [DecidableEq α]
    {K L : PreAbstractSimplicialComplex α} {u v c : α} {π : α → α}
    (hunreach : ¬ K.oneSkeleton.Reachable u v) (hne : (adjVertices K u).Nonempty) :
    ¬ IsNonadjacentVertexId K L u v c π :=
  fun h ↦ adjVertices_ne_of_not_reachable hunreach hne h.2.2.2.2.1

private lemma subMap_left_inv_on [DecidableEq α] {K : PreAbstractSimplicialComplex α} {u c : α}
    (hc : c ∉ vertexSet K \ {u}) {z : α} (hz : z ∈ vertexSet K) :
    subMap c u (subMap u c z) = z := by
  by_cases hzu : z = u
  · subst hzu; simp
  · have hzc : z ≠ c := fun h ↦ hc ⟨h ▸ hz, fun hcu ↦ hzu (h.trans hcu)⟩
    rw [subMap_of_ne hzu, subMap_of_ne hzc]

/-- Replacing `u ∈ vertexSet K` by `c ∉ vertexSet K \ {u}` yields a vertex substitution. -/
theorem isVertexSub_map_subMap [DecidableEq α] {K : PreAbstractSimplicialComplex α}
    {u c : α} (hu : u ∈ vertexSet K) (hc : c ∉ vertexSet K \ {u}) :
    IsVertexSub K (K.map (subMap u c)) u c (subMap u c) := by
  refine ⟨hu, ?_, fun _ _ ↦ rfl, ?_, rfl⟩
  · rw [vertexSet_map]; exact ⟨u, hu, subMap_self u c⟩
  · rw [vertexSet_map]
    refine ⟨Set.mapsTo_image _ _, ?_, Set.surjOn_image _ _⟩
    intro x hx y hy hxy
    rw [← subMap_left_inv_on hc hx, ← subMap_left_inv_on hc hy, hxy]

/-- The inverse substitution `subMap c u` transforms `K.map (subMap u c)` back to `K`. -/
theorem isVertexSub_symm_map_subMap [DecidableEq α] {K : PreAbstractSimplicialComplex α}
    {u c : α} (hu : u ∈ vertexSet K) (hc : c ∉ vertexSet K \ {u}) :
    IsVertexSub (K.map (subMap u c)) K c u (subMap c u) := by
  have hmap : (K.map (subMap u c)).map (subMap c u) = K := by
    rw [PreAbstractSimplicialComplex.map_map]
    exact (map_congr_on_vertexSet (g := id) fun z hz ↦ subMap_left_inv_on hc hz).trans
      PreAbstractSimplicialComplex.map_id
  have hcL : c ∈ vertexSet (K.map (subMap u c)) := by
    rw [vertexSet_map]; exact ⟨u, hu, subMap_self u c⟩
  have hu_not : u ∉ vertexSet (K.map (subMap u c)) \ {c} := by
    rintro ⟨huL, huc⟩
    rw [vertexSet_map] at huL
    obtain ⟨z, _, hzu⟩ := huL
    by_cases h : z = u
    · subst h; rw [subMap_self] at hzu; exact huc hzu.symm
    · rw [subMap_of_ne h] at hzu; exact h hzu
  have hsymm := isVertexSub_map_subMap hcL hu_not
  rwa [hmap] at hsymm

/-- Mutual-inverse vertex substitutions yield a `ReversibleAdmissibleStep`. -/
theorem reversibleAdmissibleStep_map_subMap [DecidableEq α] {EquivConcept : α → α → Prop}
    {S : Set (PreAbstractSimplicialComplex α)} {K : PreAbstractSimplicialComplex α} {u c : α}
    (hKS : K ∈ S) (hLS : K.map (subMap u c) ∈ S)
    (hu : u ∈ vertexSet K) (hc : c ∉ vertexSet K \ {u})
    (huc : EquivConcept u c) (hcu : EquivConcept c u) :
    ReversibleAdmissibleStep EquivConcept S K (K.map (subMap u c)) :=
  ⟨hKS, hLS, .vertexSub (isVertexSub_map_subMap hu hc) huc,
    .vertexSub (isVertexSub_symm_map_subMap hu hc) hcu⟩

/-- Image of `G.supportedCliqueComplex V` under `subMap u c` (`u ∈ V`, `c ∉ V \ {u}`). -/
theorem supportedCliqueComplex_map_subMap [DecidableEq α] (G : SimpleGraph α) {V : Set α}
    {u c : α} (hu : u ∈ V) (hc : c ∉ V \ {u}) :
    (G.supportedCliqueComplex V).map (subMap u c) =
      (G.comap (Equiv.swap u c)).supportedCliqueComplex (insert c (V \ {u})) := by
  have heq_on : ∀ z ∈ V, subMap u c z = Equiv.swap u c z := by
    intro z hz
    by_cases hzu : z = u
    · subst hzu; simp
    · have hzc : z ≠ c := fun h ↦ hc ⟨h ▸ hz, fun hcu ↦ hzu (h.trans hcu)⟩
      rw [subMap_of_ne hzu, Equiv.swap_apply_of_ne_of_ne hzu hzc]
  have himgV : (Equiv.swap u c) '' V = insert c (V \ {u}) := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      by_cases hzu : z = u
      · rw [hzu, Equiv.swap_apply_left]; exact Set.mem_insert _ _
      · have hzc : z ≠ c := fun h ↦ hc ⟨h ▸ hz, fun hcu ↦ hzu (h.trans hcu)⟩
        rw [Equiv.swap_apply_of_ne_of_ne hzu hzc]; exact Set.mem_insert_of_mem _ ⟨hz, hzu⟩
    · rintro (hxc | ⟨hxV, hxu⟩)
      · rw [hxc]; exact ⟨u, hu, Equiv.swap_apply_left u c⟩
      · have hxc : x ≠ c := fun h ↦ hc ⟨h ▸ hxV, fun hcu ↦ hxu (h.trans hcu)⟩
        exact ⟨x, hxV, Equiv.swap_apply_of_ne_of_ne hxu hxc⟩
  refine (map_congr_on_vertexSet (g := Equiv.swap u c) fun z hz ↦ ?_).trans ?_
  · rw [vertexSet_supportedCliqueComplex] at hz; exact heq_on z hz
  · refine SetLike.ext fun τ ↦ ?_
    rw [PreAbstractSimplicialComplex.mem_map_iff, SimpleGraph.mem_supportedCliqueComplex_iff,
      ← himgV]
    refine ⟨?_, ?_⟩
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨hσne, hσV, hσcl⟩ := SimpleGraph.mem_supportedCliqueComplex_iff.mp hσ
      refine ⟨hσne.image _, ?_, fun x hx y hy hne ↦ ?_⟩
      · rw [Finset.coe_image]; exact Set.image_mono hσV
      · rw [Finset.mem_coe, Finset.mem_image] at hx hy
        obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
        simp only [SimpleGraph.comap_adj, Equiv.swap_apply_self]
        exact hσcl hx₀ hy₀ fun h ↦ hne (congrArg _ h)
    · rintro ⟨hτne, hτV, hτcl⟩
      refine ⟨τ.image (Equiv.swap u c), SimpleGraph.mem_supportedCliqueComplex_iff.mpr
        ⟨hτne.image _, ?_, fun x hx y hy hne ↦ ?_⟩, ?_⟩
      · intro z hz
        rw [Finset.mem_coe, Finset.mem_image] at hz
        obtain ⟨w, hw, rfl⟩ := hz; obtain ⟨z₀, hz₀, rfl⟩ := hτV hw
        simpa using hz₀
      · rw [Finset.mem_coe, Finset.mem_image] at hx hy
        obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
        exact hτcl hx₀ hy₀ fun h ↦ hne (congrArg _ h)
      · rw [Finset.image_image]
        have hcomp : (Equiv.swap u c) ∘ (Equiv.swap u c) = id := by ext x; simp
        rw [hcomp, Finset.image_id]

/-- Graph obtained from `G` by splitting `u` into an adjacent twin pair `{c, d}`. -/
def splitGraph [DecidableEq α] (G : SimpleGraph α) (u c d : α) : SimpleGraph α where
  Adj x y := x ≠ y ∧
    (pairIdMap c d u x = pairIdMap c d u y ∨ G.Adj (pairIdMap c d u x) (pairIdMap c d u y))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma splitGraph_def [DecidableEq α] (G : SimpleGraph α) (u c d : α) :
    splitGraph G u c d =
      { Adj := fun x y ↦ x ≠ y ∧
          (pairIdMap c d u x = pairIdMap c d u y ∨
            G.Adj (pairIdMap c d u x) (pairIdMap c d u y))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] theorem splitGraph_adj [DecidableEq α] {G : SimpleGraph α} {u c d x y : α} :
    (splitGraph G u c d).Adj x y ↔
      x ≠ y ∧ (pairIdMap c d u x = pairIdMap c d u y ∨
        G.Adj (pairIdMap c d u x) (pairIdMap c d u y)) := Iff.rfl

private lemma mem_split_supportedCliqueComplex_iff [DecidableEq α] {G : SimpleGraph α}
    {V : Set α} {u c d : α} (hu : u ∈ V) {τ : Finset α} :
    τ ∈ (splitGraph G u c d).supportedCliqueComplex (insert c (insert d (V \ {u}))) ↔
      τ.Nonempty ∧ (τ : Set α) ⊆ insert c (insert d (V \ {u})) ∧
        τ.image (pairIdMap c d u) ∈ G.supportedCliqueComplex V := by
  rw [SimpleGraph.mem_supportedCliqueComplex_iff, SimpleGraph.mem_supportedCliqueComplex_iff]
  refine and_congr_right fun hτne ↦ and_congr_right fun hτsub ↦ ?_
  have himgsub : ((τ.image (pairIdMap c d u) : Finset α) : Set α) ⊆ V := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rcases hτsub hx with rfl | rfl | ⟨hxV, _⟩
    · simp [hu]
    · simp [hu]
    · by_cases hxc : x = c ∨ x = d <;> simp [hxc, hu, hxV]
  rw [and_iff_right (hτne.image _), and_iff_right himgsub]
  refine ⟨fun hcl a ha b hb hab ↦ ?_, fun hcl x hx y hy hxy ↦ ⟨hxy, ?_⟩⟩
  · rw [Finset.mem_coe, Finset.mem_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
    exact (hcl hx hy fun h ↦ hab (congrArg _ h)).2.resolve_left hab
  · by_cases hp : pairIdMap c d u x = pairIdMap c d u y
    · exact Or.inl hp
    · exact Or.inr (hcl (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) hp)

private lemma adjVertices_split_diff_left [DecidableEq α] {G : SimpleGraph α} {V : Set α}
    {u c d : α} (hu : u ∈ V) (hc : c ∉ V) (hd : d ∉ V) :
    adjVertices ((splitGraph G u c d).supportedCliqueComplex
      (insert c (insert d (V \ {u})))) c \ {d} =
      adjVertices (G.supportedCliqueComplex V) u := by
  have hc_mem : c ∈ (insert c (insert d (V \ {u})) : Set α) := Set.mem_insert _ _
  rw [adjVertices_supportedCliqueComplex _ _ hc_mem, adjVertices_supportedCliqueComplex _ _ hu]
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨hcz, hp_or_adj⟩, rfl | rfl | ⟨hzV, hzu⟩⟩, hzd⟩
    · exact (hcz rfl).elim
    · exact (hzd rfl).elim
    · have hzc : z ≠ c := fun h ↦ hc (h ▸ hzV)
      have hzd' : z ≠ d := fun h ↦ hd (h ▸ hzV)
      rw [pairIdMap_left, pairIdMap_of_ne hzc hzd'] at hp_or_adj
      exact ⟨hp_or_adj.resolve_left (Ne.symm hzu), hzV⟩
  · rintro ⟨hadj, hzV⟩
    have hzu : z ≠ u := hadj.ne.symm
    have hzc : z ≠ c := fun h ↦ hc (h ▸ hzV)
    have hzd : z ≠ d := fun h ↦ hd (h ▸ hzV)
    refine ⟨⟨⟨hzc.symm, Or.inr ?_⟩, Or.inr (Or.inr ⟨hzV, hzu⟩)⟩, hzd⟩
    rwa [pairIdMap_left, pairIdMap_of_ne hzc hzd]

private lemma adjVertices_split_diff_right [DecidableEq α] {G : SimpleGraph α} {V : Set α}
    {u c d : α} (hu : u ∈ V) (hc : c ∉ V) (hd : d ∉ V) :
    adjVertices ((splitGraph G u c d).supportedCliqueComplex
      (insert c (insert d (V \ {u})))) d \ {c} =
      adjVertices (G.supportedCliqueComplex V) u := by
  have hgraph : splitGraph G u c d = splitGraph G u d c := by
    ext x y; simp only [splitGraph_adj, pairIdMap_apply, or_comm]
  have hset : (insert c (insert d (V \ {u})) : Set α) = insert d (insert c (V \ {u})) :=
    Set.insert_comm c d _
  rw [hgraph, hset]; exact adjVertices_split_diff_left hu hd hc

private lemma notMem_ne_of_mem {V : Set α} {x v : α} (hx : x ∈ V) (hv : v ∉ V) : x ≠ v :=
  fun h ↦ hv (h ▸ hx)

private lemma image_insert_pairIdMap [DecidableEq α] {V : Set α} {u c d a : α}
    (hc : c ∉ V) (hd : d ∉ V) (ha : a = c ∨ a = d) {W : Finset α}
    (hWV : (W : Set α) ⊆ V \ {u}) :
    (insert a W).image (pairIdMap c d u) = insert u W := by
  have hpa : pairIdMap c d u a = u := by
    rcases ha with hac | had
    · rw [hac]; exact pairIdMap_left c d u
    · rw [had]; exact pairIdMap_right c d u
  rw [Finset.image_insert, hpa]; congr 1
  refine (Finset.image_congr (g := id) fun z hz ↦ ?_).trans Finset.image_id
  exact pairIdMap_of_ne (notMem_ne_of_mem (hWV hz).1 hc) (notMem_ne_of_mem (hWV hz).1 hd)

private lemma biUnion_splitMultimap_image_pairIdMap [DecidableEq α] {V : Set α}
    (u : α) {c d : α} (hc : c ∉ V) (hd : d ∉ V) {W : Finset α} (hWV : (W : Set α) ⊆ V) :
    (W.biUnion (splitMultimap u c d)).image (pairIdMap c d u) = W := by
  ext z; simp only [Finset.mem_image, Finset.mem_biUnion]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨x, ⟨w, hw, hxw⟩, rfl⟩
    by_cases hwu : w = u
    · subst hwu; rw [splitMultimap_self] at hxw
      rcases Finset.mem_insert.mp hxw with rfl | hxd
      · rw [pairIdMap_left]; exact hw
      · rw [Finset.mem_singleton.mp hxd, pairIdMap_right]; exact hw
    · rw [splitMultimap_of_ne hwu] at hxw
      rw [Finset.mem_singleton.mp hxw,
        pairIdMap_of_ne (notMem_ne_of_mem (hWV hw) hc) (notMem_ne_of_mem (hWV hw) hd)]
      exact hw
  · by_cases hzu : z = u
    · subst hzu; exact ⟨c, ⟨z, hz, by rw [splitMultimap_self]; simp⟩, pairIdMap_left c d z⟩
    · exact ⟨z, ⟨z, hz, by rw [splitMultimap_of_ne hzu]; simp⟩,
        pairIdMap_of_ne (notMem_ne_of_mem (hWV hz) hc) (notMem_ne_of_mem (hWV hz) hd)⟩

private lemma subset_diff_of_subset_adjVertices_supportedCliqueComplex {G : SimpleGraph α}
    {V : Set α} {u : α} {W : Finset α}
    (hW : (W : Set α) ⊆ adjVertices (G.supportedCliqueComplex V) u) :
    (W : Set α) ⊆ V \ {u} := by
  intro z hz
  have hzV : z ∈ vertexSet (G.supportedCliqueComplex V) := adjVertices_subset_vertexSet _ u (hW hz)
  rw [vertexSet_supportedCliqueComplex] at hzV
  exact ⟨hzV, fun hzu ↦ notMem_adjVertices_self _ u (hzu ▸ hW hz)⟩

/-- Splitting `u ∈ V` into fresh vertices `c, d ∉ V` (`c ≠ d`) in `G.supportedCliqueComplex V`
satisfies `IsVertexSplit`. -/
theorem isVertexSplit_supportedCliqueComplex [DecidableEq α] (G : SimpleGraph α) {V : Set α}
    {u c d : α} (hu : u ∈ V) (hc : c ∉ V) (hd : d ∉ V) (hcd : c ≠ d) :
    IsVertexSplit (G.supportedCliqueComplex V)
      ((splitGraph G u c d).supportedCliqueComplex (insert c (insert d (V \ {u}))))
      u c d (splitMultimap u c d) := by
  have huc := notMem_ne_of_mem hu hc
  have hud := notMem_ne_of_mem hu hd
  have hadj_c := adjVertices_split_diff_left (G := G) (d := d) hu hc hd
  have hadj_d := adjVertices_split_diff_right (G := G) (c := c) hu hc hd
  have hsub_ins : ∀ {a : α} {W : Finset α}, (a = c ∨ a = d) → (W : Set α) ⊆ V \ {u} →
      ((insert a W : Finset α) : Set α) ⊆ insert c (insert d (V \ {u})) := by
    intro a W ha hWV z hz
    rcases Finset.mem_insert.mp hz with rfl | hzW
    · rcases ha with rfl | rfl <;> simp
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hWV hzW))
  refine ⟨by simp [hu], ⟨by simp, by simp [hc]⟩, ⟨by simp, by simp [hd]⟩,
    huc, hud, hcd, ?_, hadj_c.trans hadj_d.symm, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
  · rw [oneSkeleton_adj_supportedCliqueComplex]
    exact ⟨by simp, by simp, ⟨hcd, Or.inl (by simp)⟩⟩
  · intro W _ hWadj hWmem
    have hWV := subset_diff_of_subset_adjVertices_supportedCliqueComplex hWadj
    refine ⟨W, hadj_c.symm ▸ hWadj, rfl, rfl, ?_, ?_⟩
    · rw [mem_split_supportedCliqueComplex_iff hu, image_insert_pairIdMap hc hd (Or.inl rfl) hWV]
      exact ⟨Finset.insert_nonempty c W, hsub_ins (Or.inl rfl) hWV, hWmem⟩
    · rw [mem_split_supportedCliqueComplex_iff hu, image_insert_pairIdMap hc hd (Or.inr rfl) hWV]
      exact ⟨Finset.insert_nonempty d W, hsub_ins (Or.inr rfl) hWV, hWmem⟩
  · intro X _ hXadj hXc _
    have hXadjK : (X : Set α) ⊆ adjVertices (G.supportedCliqueComplex V) u := hadj_c ▸ hXadj
    have hXV := subset_diff_of_subset_adjVertices_supportedCliqueComplex hXadjK
    have hmem := ((mem_split_supportedCliqueComplex_iff hu).mp hXc).2.2
    rw [image_insert_pairIdMap hc hd (Or.inl rfl) hXV] at hmem
    exact ⟨X, hXadjK, rfl, rfl, hmem⟩
  · rw [isSimplicialMultivaluedMap_iff_biUnion]
    intro W hW
    obtain ⟨hWne, hWV, _⟩ := SimpleGraph.mem_supportedCliqueComplex_iff.mp hW
    rw [mem_split_supportedCliqueComplex_iff hu, biUnion_splitMultimap_image_pairIdMap u hc hd hWV]
    refine ⟨?_, ?_, hW⟩
    · obtain ⟨w, hw⟩ := hWne
      refine ⟨if w = u then c else w, Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩⟩
      by_cases hwu : w = u <;> simp [hwu]
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_biUnion] at hx
      obtain ⟨w, hw, hxw⟩ := hx
      by_cases hwu : w = u
      · subst hwu; rw [splitMultimap_self] at hxw
        rcases Finset.mem_insert.mp hxw with rfl | hxd
        · exact Set.mem_insert _ _
        · rw [Finset.mem_singleton.mp hxd]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [splitMultimap_of_ne hwu] at hxw; rw [Finset.mem_singleton.mp hxw]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hWV hw, hwu⟩)
  · rw [isSurjective_iff, vertexSet_supportedCliqueComplex, vertexSet_supportedCliqueComplex]
    ext x; simp only [Set.mem_iUnion, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, hxv⟩
      by_cases hvu : v = u
      · subst hvu; rw [splitMultimap_self] at hxv
        rcases Finset.mem_insert.mp hxv with rfl | hxd
        · exact Set.mem_insert _ _
        · rw [Finset.mem_singleton.mp hxd]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [splitMultimap_of_ne hvu] at hxv; rw [Finset.mem_singleton.mp hxv]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hv, hvu⟩)
    · rintro (rfl | rfl | ⟨hxV, hxu⟩)
      · exact ⟨u, hu, by rw [splitMultimap_self]; simp⟩
      · exact ⟨u, hu, by rw [splitMultimap_self]; simp⟩
      · have hxu' : x ≠ u := hxu
        exact ⟨x, hxV, by rw [splitMultimap_of_ne hxu']; simp⟩
  · rw [isAbsolutelyInjective_iff, vertexSet_supportedCliqueComplex]
    intro v hv w hw ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    by_cases hvu : v = u <;> by_cases hwu : w = u
    · exact hvu.trans hwu.symm
    · subst hvu; rw [splitMultimap_self, splitMultimap_of_ne hwu] at hx
      rw [Finset.mem_singleton.mp hx.2] at hx
      rcases Finset.mem_insert.mp hx.1 with rfl | hwd
      · exact (hc hw).elim
      · exact (hd (Finset.mem_singleton.mp hwd ▸ hw)).elim
    · subst hwu; rw [splitMultimap_of_ne hvu, splitMultimap_self] at hx
      rw [Finset.mem_singleton.mp hx.1] at hx
      rcases Finset.mem_insert.mp hx.2 with rfl | hvd
      · exact (hc hv).elim
      · exact (hd (Finset.mem_singleton.mp hvd ▸ hv)).elim
    · rw [splitMultimap_of_ne hvu, splitMultimap_of_ne hwu] at hx
      exact (Finset.mem_singleton.mp hx.1).symm.trans (Finset.mem_singleton.mp hx.2)

/-- Identifying the split pair `{c, d}` back to `u` via `pairIdMap c d u` yields an
adjacent-vertex identification back onto `G.supportedCliqueComplex V`. -/
theorem isAdjacentVertexId_supportedCliqueComplex [DecidableEq α] (G : SimpleGraph α)
    {V : Set α} {u c d : α} (hu : u ∈ V) (hc : c ∉ V) (hd : d ∉ V) (hcd : c ≠ d) :
    IsAdjacentVertexId
      ((splitGraph G u c d).supportedCliqueComplex (insert c (insert d (V \ {u}))))
      (G.supportedCliqueComplex V) c d u (pairIdMap c d u) := by
  have hadj_c := adjVertices_split_diff_left (G := G) (d := d) hu hc hd
  have hadj_d := adjVertices_split_diff_right (G := G) (c := c) hu hc hd
  have hmap : ((splitGraph G u c d).supportedCliqueComplex
      (insert c (insert d (V \ {u})))).map (pairIdMap c d u) = G.supportedCliqueComplex V := by
    refine SetLike.ext fun σ ↦ ?_
    rw [PreAbstractSimplicialComplex.mem_map_iff]
    refine ⟨fun ⟨τ, hτ, hστ⟩ ↦ hστ ▸ ((mem_split_supportedCliqueComplex_iff hu).mp hτ).2.2,
      fun hσ ↦ ?_⟩
    obtain ⟨_, hσV, _⟩ := SimpleGraph.mem_supportedCliqueComplex_iff.mp hσ
    exact ⟨σ.biUnion (splitMultimap u c d),
      (isVertexSplit_supportedCliqueComplex G hu hc hd hcd).biUnion_mem hσ,
      biUnion_splitMultimap_image_pairIdMap u hc hd hσV⟩
  have hsub_ins : ∀ {a : α} {W : Finset α}, (a = c ∨ a = d) → (W : Set α) ⊆ V \ {u} →
      ((insert a W : Finset α) : Set α) ⊆ insert c (insert d (V \ {u})) := by
    intro a W ha hWV z hz
    rcases Finset.mem_insert.mp hz with rfl | hzW
    · rcases ha with rfl | rfl <;> simp
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hWV hzW))
  refine ⟨?_, hadj_c.trans hadj_d.symm, ?_, by simp [hu],
    fun _ _ ↦ rfl, ?_, ?_, ?_, hmap⟩
  · rw [oneSkeleton_adj_supportedCliqueComplex]
    exact ⟨by simp, by simp, ⟨hcd, Or.inl (by simp)⟩⟩
  · intro W _ hWadj
    have hWadjK : (W : Set α) ⊆ adjVertices (G.supportedCliqueComplex V) u := hadj_c ▸ hWadj
    have hWV := subset_diff_of_subset_adjVertices_supportedCliqueComplex hWadjK
    rw [mem_split_supportedCliqueComplex_iff hu, mem_split_supportedCliqueComplex_iff hu,
      image_insert_pairIdMap hc hd (Or.inl rfl) hWV,
      image_insert_pairIdMap hc hd (Or.inr rfl) hWV,
      and_iff_right (Finset.insert_nonempty c W), and_iff_right (Finset.insert_nonempty d W),
      and_iff_right (hsub_ins (Or.inl rfl) hWV), and_iff_right (hsub_ins (Or.inr rfl) hWV)]
  · rw [← vertexSet_map, hmap]
  · rw [vertexSet_supportedCliqueComplex]
    intro x hx y hy hxy
    have hxc : x ≠ c := fun h ↦ hx.2 (by simp [h])
    have hxd : x ≠ d := fun h ↦ hx.2 (by simp [h])
    have hyc : y ≠ c := fun h ↦ hy.2 (by simp [h])
    have hyd : y ≠ d := fun h ↦ hy.2 (by simp [h])
    rwa [pairIdMap_of_ne hxc hxd, pairIdMap_of_ne hyc hyd] at hxy
  · rw [vertexSet_supportedCliqueComplex, vertexSet_supportedCliqueComplex]
    intro x hx
    have hxc : x ≠ c := fun h ↦ hx.2 (by simp [h])
    have hxd : x ≠ d := fun h ↦ hx.2 (by simp [h])
    rcases hx.1 with rfl | rfl | ⟨hxV, hxu⟩
    · exact (hxc rfl).elim
    · exact (hxd rfl).elim
    · rw [pairIdMap_of_ne hxc hxd]; exact ⟨hxV, hxu⟩

/-- Splitting `u ↦ {c, d}` in a supported clique complex and identifying `{c, d} ↦ u` back forms a
`ReversibleAdmissibleStep` whenever `{u, c, d}` are pairwise conceptually equivalent. -/
theorem reversibleAdmissibleStep_split_supportedCliqueComplex [DecidableEq α]
    {EquivConcept : α → α → Prop} {S : Set (PreAbstractSimplicialComplex α)}
    (G : SimpleGraph α) {V : Set α} {u c d : α}
    (hu : u ∈ V) (hc : c ∉ V) (hd : d ∉ V) (hcd : c ≠ d)
    (hKS : G.supportedCliqueComplex V ∈ S)
    (hLS : (splitGraph G u c d).supportedCliqueComplex (insert c (insert d (V \ {u}))) ∈ S)
    (huc : EquivConcept u c) (hud : EquivConcept u d) (heq_cd : EquivConcept c d)
    (hcu : EquivConcept c u) (hdu : EquivConcept d u) :
    ReversibleAdmissibleStep EquivConcept S (G.supportedCliqueComplex V)
      ((splitGraph G u c d).supportedCliqueComplex (insert c (insert d (V \ {u})))) :=
  ⟨hKS, hLS,
    .vertexSplit (isVertexSplit_supportedCliqueComplex G hu hc hd hcd) huc hud heq_cd,
    .adjId (isAdjacentVertexId_supportedCliqueComplex G hu hc hd hcd)
      heq_cd hcu hdu⟩

private lemma pairIdMap_self_eq [DecidableEq α] (u v z : α) :
    pairIdMap u v u z = subMap v u z := by
  by_cases hzu : z = u <;> by_cases hzv : z = v <;> simp [hzu, hzv]

private lemma isClique_comap_iff_of_injOn {G : SimpleGraph α} {f : α → α} {s : Set α}
    (hf : Set.InjOn f s) : (G.comap f).IsClique s ↔ G.IsClique (f '' s) := by
  refine ⟨fun hcl a ha b hb hab ↦ ?_, fun hcl x hx y hy hxy ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
    exact hcl hx hy fun h ↦ hab (congrArg f h)
  · exact hcl (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy) fun h ↦ hxy (hf hx hy h)

/-- Cloning `u ∈ V` to a fresh nonadjacent twin `v ∉ V` in `G.supportedCliqueComplex V` gives an
inclusion `IsInclusionOp` into `(G.comap (pairIdMap u v u)).supportedCliqueComplex (insert v V)`. -/
theorem isInclusionOp_clone_supportedCliqueComplex [DecidableEq α] (G : SimpleGraph α)
    {V : Set α} {u v : α} (hv : v ∉ V) :
    IsInclusionOp (G.supportedCliqueComplex V)
      ((G.comap (pairIdMap u v u)).supportedCliqueComplex (insert v V)) id := by
  rw [isInclusionOp_id_iff]
  intro σ hσ
  obtain ⟨hσne, hσV, hσcl⟩ := SimpleGraph.mem_supportedCliqueComplex_iff.mp hσ
  refine SimpleGraph.mem_supportedCliqueComplex_iff.mpr
    ⟨hσne, hσV.trans (Set.subset_insert v V), fun x hx y hy hxy ↦ ?_⟩
  rw [SimpleGraph.comap_adj, pairIdMap_self_eq, pairIdMap_self_eq,
    subMap_of_ne (notMem_ne_of_mem (hσV hx) hv), subMap_of_ne (notMem_ne_of_mem (hσV hy) hv)]
  exact hσcl hx hy hxy

/-- Identifying a cloned nonadjacent twin `v ∉ V` back onto `u ∈ V` via `pairIdMap u v u` gives a
nonadjacent-vertex identification onto `G.supportedCliqueComplex V`. -/
theorem isNonadjacentVertexId_clone_supportedCliqueComplex [DecidableEq α]
    (G : SimpleGraph α) {V : Set α} {u v : α} (hu : u ∈ V) (hv : v ∉ V) :
    IsNonadjacentVertexId
      ((G.comap (pairIdMap u v u)).supportedCliqueComplex (insert v V))
      (G.supportedCliqueComplex V) u v u (pairIdMap u v u) := by
  have huv := notMem_ne_of_mem hu hv
  have hmap : ((G.comap (pairIdMap u v u)).supportedCliqueComplex (insert v V)).map
      (pairIdMap u v u) = G.supportedCliqueComplex V := by
    refine SetLike.ext fun σ ↦ ?_
    rw [PreAbstractSimplicialComplex.mem_map_iff]
    refine ⟨?_, fun hσ ↦ ?_⟩
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨hτne, hτV, hτcl⟩ := SimpleGraph.mem_supportedCliqueComplex_iff.mp hτ
      refine SimpleGraph.mem_supportedCliqueComplex_iff.mpr ⟨hτne.image _, ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_coe, Finset.mem_image] at hz
        obtain ⟨x, hx, rfl⟩ := hz; rw [pairIdMap_self_eq]
        rcases hτV hx with rfl | hxV
        · rw [subMap_self]; exact hu
        · by_cases hxv : x = v <;> simp [hxv, hu, hxV]
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_image] at ha hb
        obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
        exact hτcl hx hy fun h ↦ hab (congrArg _ h)
    · have hinc := (isInclusionOp_clone_supportedCliqueComplex G (u := u) hv).2 hσ
      obtain ⟨_, hσV, _⟩ := SimpleGraph.mem_supportedCliqueComplex_iff.mp hσ
      refine ⟨σ, hinc, (Finset.image_congr (g := id) fun z hz ↦ ?_).trans Finset.image_id⟩
      rw [pairIdMap_self_eq, subMap_of_ne (notMem_ne_of_mem (hσV hz) hv)]; rfl
  have hadj_a : ∀ a : α, a ∈ (insert v V : Set α) → pairIdMap u v u a = u →
      adjVertices ((G.comap (pairIdMap u v u)).supportedCliqueComplex (insert v V)) a =
        adjVertices (G.supportedCliqueComplex V) u := by
    intro a ha hpa
    rw [adjVertices_supportedCliqueComplex _ _ ha, adjVertices_supportedCliqueComplex _ _ hu]
    ext z
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, hpa,
      Set.mem_insert_iff]
    refine ⟨?_, fun ⟨hadj, hzV⟩ ↦ ?_⟩
    · rintro ⟨hadj, rfl | hzV⟩
      · rw [pairIdMap_right] at hadj; exact (G.loopless.irrefl u hadj).elim
      · rw [pairIdMap_self_eq, subMap_of_ne (notMem_ne_of_mem hzV hv)] at hadj; exact ⟨hadj, hzV⟩
    · rw [pairIdMap_self_eq, subMap_of_ne (notMem_ne_of_mem hzV hv)]; exact ⟨hadj, Or.inr hzV⟩
  have hadjL_u := hadj_a u (Set.mem_insert_of_mem v hu) (pairIdMap_left u v u)
  have hadjL_v := hadj_a v (Set.mem_insert v V) (pairIdMap_right u v u)
  refine ⟨by simp [hu], by simp, huv, ?_, hadjL_u.trans hadjL_v.symm, ?_,
    by simp [hu], fun _ _ ↦ rfl, ?_, ?_, ?_, hmap⟩
  · rw [oneSkeleton_adj_supportedCliqueComplex]
    rintro ⟨_, _, hadj⟩
    rw [SimpleGraph.comap_adj, pairIdMap_left, pairIdMap_right] at hadj
    exact G.loopless.irrefl u hadj
  · intro W _ hWadj
    have hWadjK : (W : Set α) ⊆ adjVertices (G.supportedCliqueComplex V) u := hadjL_u ▸ hWadj
    have hWV := subset_diff_of_subset_adjVertices_supportedCliqueComplex hWadjK
    have hcl_eq : ∀ a : α, a ∈ (insert v V : Set α) → pairIdMap u v u a = u →
        (insert a W ∈ (G.comap (pairIdMap u v u)).supportedCliqueComplex (insert v V) ↔
          G.IsClique ((insert u W : Finset α) : Set α)) := by
      intro a ha hpa
      have haW_sub : ((insert a W : Finset α) : Set α) ⊆ insert v V := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzW
        · exact ha
        · exact Set.mem_insert_of_mem v (hWV hzW).1
      have hinj : Set.InjOn (pairIdMap u v u) ((insert a W : Finset α) : Set α) := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxW <;>
          rcases Finset.mem_insert.mp hy with rfl | hyW
        · rfl
        · rw [hpa, pairIdMap_self_eq, subMap_of_ne (notMem_ne_of_mem (hWV hyW).1 hv)] at hxy
          exact ((hWV hyW).2 hxy.symm).elim
        · rw [hpa, pairIdMap_self_eq, subMap_of_ne (notMem_ne_of_mem (hWV hxW).1 hv)] at hxy
          exact ((hWV hxW).2 hxy).elim
        · rwa [pairIdMap_self_eq, subMap_of_ne (notMem_ne_of_mem (hWV hxW).1 hv),
            pairIdMap_self_eq, subMap_of_ne (notMem_ne_of_mem (hWV hyW).1 hv)] at hxy
      have himg : pairIdMap u v u '' ((insert a W : Finset α) : Set α) =
          ((insert u W : Finset α) : Set α) := by
        rw [Finset.coe_insert, Set.image_insert_eq, hpa, Finset.coe_insert]; congr 1
        ext z; simp only [Set.mem_image, Finset.mem_coe]
        refine ⟨?_, fun hz ↦ ⟨z, hz, by rw [pairIdMap_self_eq,
          subMap_of_ne (notMem_ne_of_mem (hWV hz).1 hv)]⟩⟩
        rintro ⟨x, hx, rfl⟩
        rwa [pairIdMap_self_eq, subMap_of_ne (notMem_ne_of_mem (hWV hx).1 hv)]
      rw [SimpleGraph.mem_supportedCliqueComplex_iff, and_iff_right (Finset.insert_nonempty a W),
        and_iff_right haW_sub, isClique_comap_iff_of_injOn hinj, himg]
    rw [hcl_eq u (Set.mem_insert_of_mem v hu) (pairIdMap_left u v u),
      hcl_eq v (Set.mem_insert v V) (pairIdMap_right u v u)]
  · rw [← vertexSet_map, hmap]
  · rw [vertexSet_supportedCliqueComplex]
    intro x hx y hy hxy
    have hxv : x ≠ v := fun h ↦ hx.2 (Or.inr h)
    have hyv : y ≠ v := fun h ↦ hy.2 (Or.inr h)
    rwa [pairIdMap_self_eq, subMap_of_ne hxv, pairIdMap_self_eq, subMap_of_ne hyv] at hxy
  · rw [vertexSet_supportedCliqueComplex, vertexSet_supportedCliqueComplex]
    intro x hx
    have hxu : x ≠ u := fun h ↦ hx.2 (Or.inl h)
    have hxv : x ≠ v := fun h ↦ hx.2 (Or.inr h)
    rcases hx.1 with rfl | hxV
    · exact (hxv rfl).elim
    · rw [pairIdMap_self_eq, subMap_of_ne hxv]; exact ⟨hxV, hxu⟩

/-- Nonadjacent vertex cloning (`IsInclusionOp`) and identification (`IsNonadjacentVertexId`) form
a `ReversibleAdmissibleStep` whenever `u` and `v` satisfy the admissibility relation. -/
theorem reversibleAdmissibleStep_clone_supportedCliqueComplex [DecidableEq α]
    {EquivConcept : α → α → Prop} {S : Set (PreAbstractSimplicialComplex α)}
    (G : SimpleGraph α) {V : Set α} {u v : α}
    (hu : u ∈ V) (hv : v ∉ V)
    (hKS : G.supportedCliqueComplex V ∈ S)
    (hLS : (G.comap (pairIdMap u v u)).supportedCliqueComplex (insert v V) ∈ S)
    (huv : EquivConcept u v) (huu : EquivConcept u u) (hvu : EquivConcept v u) :
    ReversibleAdmissibleStep EquivConcept S (G.supportedCliqueComplex V)
      ((G.comap (pairIdMap u v u)).supportedCliqueComplex (insert v V)) :=
  ⟨hKS, hLS,
    .inclusion (isInclusionOp_clone_supportedCliqueComplex G hv),
    .nonadjId (isNonadjacentVertexId_clone_supportedCliqueComplex G hu hv)
      huv huu hvu⟩

end MutualInversesAndObstructions

end Papers.arxiv_2012_13039
