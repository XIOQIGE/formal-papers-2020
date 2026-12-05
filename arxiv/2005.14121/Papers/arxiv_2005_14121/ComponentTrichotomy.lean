module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Gaar, Daniel Krenn, "A
   characterization of graphs with regular distance-$2$ graphs", arXiv:2005.14121 (v6),
   https://arxiv.org/abs/2005.14121, DOI: https://doi.org/10.1016/j.dam.2022.09.020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_14121.Defs

import PaperLib.Combinatorics.SimpleGraph.GallaiTree

/-!
# Metamour Component Trichotomy and Generic Join Construction

Structural theory of $k$-metamour-regular graphs and connected graphs of bounded maximum
metamour-degree, formalized under standard Lean axioms inside
`namespace Papers.arxiv_2005_14121`:

1. **Cycle decomposition for $2$-metamour-regularity**: a finite graph is $2$-metamour-regular if
   and only if every connected component of its metamour graph is isomorphic to a cycle
   `cycleGraph n` with $n \ge 3$.
2. **Generic join construction**: for any graph `M` with at least two connected components, the
   join `componentComplJoin M` of component complements has metamour graph isomorphic to `M`, and
   is $k$-metamour-regular whenever `M` is $k$-regular; specialized to cycle-complement joins
   `cycleComplJoin` and complements `(cycleGraph n)ᶜ` for $n \ge 5$.
3. **Metamour-respecting cuts and the component trichotomy**: for a finite connected graph `G` of
   maximum metamour-degree `k`, `metamourGraph G` is either connected, disconnected with some
   metamour-respecting cut `IsMetamourCut G U` inducing a connected subgraph (yielding
   `metamourGraph G = Gᶜ` and `G ≃g componentComplJoin (metamourGraph G)`), or disconnected with
   every metamour-respecting cut inducing a disconnected subgraph (forcing
   `Nat.card (metamourGraph G).ConnectedComponent = 2` and six structural properties on
   `componentCutGraph G`).
4. **Three-component join corollary**: if `metamourGraph G` has at least three connected
   components on a finite connected graph `G`, then `metamourGraph G = Gᶜ` and
   `G ≃g componentComplJoin (metamourGraph G)`.

## Main declarations

- `Papers.arxiv_2005_14121.isMetamourRegular_two_iff_components_cycle`,
  `Papers.arxiv_2005_14121.nonempty_metamourGraph_iso_cycleGraph_of_connected`
- `Papers.arxiv_2005_14121.metamourGraphComponentComplJoinIsoOfNontrivial`,
  `Papers.arxiv_2005_14121.metamourGraphComponentComplJoinIso`,
  `Papers.arxiv_2005_14121.isMetamourRegular_componentComplJoin`,
  `Papers.arxiv_2005_14121.metamourGraph_compl_cycleGraph`,
  `Papers.arxiv_2005_14121.isMetamourRegular_compl_cycleGraph`,
  `Papers.arxiv_2005_14121.isMetamourRegular_cycleComplJoin`,
  `Papers.arxiv_2005_14121.isMetamourRegular_cycleComplJoin_of_sum_ge_five`
- `Papers.arxiv_2005_14121.IsMetamourCut`,
  `Papers.arxiv_2005_14121.isCompleteBetween_of_isMetamourCut_of_setAdj`,
  `Papers.arxiv_2005_14121.metamourGraph_eq_compl_of_isMetamourCut_of_connected`,
  `Papers.arxiv_2005_14121.isMetamour_of_isMetamourCut_of_setAdj_both`,
  `Papers.arxiv_2005_14121.card_supp_le_and_subset_component_of_isMetamourCut`,
  `Papers.arxiv_2005_14121.shortest_walk_alternating_of_isMetamourCut`,
  `Papers.arxiv_2005_14121.card_connectedComponent_metamourGraph_eq_two`,
  `Papers.arxiv_2005_14121.componentCutGraph_card_supp_le`,
  `Papers.arxiv_2005_14121.componentCutGraph_induce_isRegular`,
  `Papers.arxiv_2005_14121.compl_componentCutGraph_induce_supp`,
  `Papers.arxiv_2005_14121.componentCutGraph_isCompleteBetween_of_setAdj`,
  `Papers.arxiv_2005_14121.componentCutGraph_isMetamour_of_common_neighbor`,
  `Papers.arxiv_2005_14121.componentCutGraph_card_setAdj_le`,
  `Papers.arxiv_2005_14121.metamourGraph_component_trichotomy`,
  `Papers.arxiv_2005_14121.metamourGraph_eq_compl_trichotomy`
- `Papers.arxiv_2005_14121.three_le_components_imp_iso_componentComplJoin`

## Source correspondence

Section 3.4 (`obs:2mr_metamour-graph-consists-of-cycles`:
`isMetamourRegular_two_iff_components_cycle`,
`nonempty_metamourGraph_iso_cycleGraph_of_connected`), Section 3.5
(`pro:join-of-complements-is-kmr`: `metamourGraphComponentComplJoinIsoOfNontrivial`,
`metamourGraphComponentComplJoinIso`, `isMetamourRegular_componentComplJoin`,
`metamourGraph_compl_cycleGraph`, `isMetamourRegular_compl_cycleGraph`,
`isMetamourRegular_cycleComplJoin`, `isMetamourRegular_cycleComplJoin_of_sum_ge_five`;
`thm:kmmr:metamour-graph-not-connected`: `metamourGraph_component_trichotomy`,
`metamourGraph_eq_compl_trichotomy`; `cor:kmmr:3cc-implies-join`:
`three_le_components_imp_iso_componentComplJoin`), and Section 5 (`sec:proofs:k-mmr`, Claims A–H:
`beh:kmmr:one-edge-implies-all-edges`, `beh:kmmr:one-graph-connected`,
`beh:kmmr:metamour-components-are-metamours`,
`beh:kmmr:connected-components-at-most-k-vertices`, `beh:kmmr:shortest-path-alternating`,
`beh:kmmr:not-connected-metamour-graph-2-components`, `beh:kmmr:connected-component-is-regular`,
`beh:kmmr:not-adjacent-to-too-many-components`) of Gaar–Krenn (`arXiv:2005.14121v6`).

## Formalization notes

In `thm:kmmr:metamour-graph-not-connected` (`arXiv:2005.14121v6`, Theorem 3.20):
1. The boundary between cases (b) and (c) is stated in Section 3.5 in terms of single components
   $G[V(M_i)]$, whereas Claim D (`beh:kmmr:connected-components-at-most-k-vertices`) and Claim F
   (`beh:kmmr:not-connected-metamour-graph-2-components`) apply connectedness/disconnectedness to
   an arbitrary metamour-respecting cut $G' = G[V']$ (`IsMetamourCut G U`). Indeed, for
   $G = K_{2,2,2} = \overline{K_2} \nabla \overline{K_2} \nabla \overline{K_2}$ ($k = 1$) or
   $G = \overline{C_4} \nabla \overline{C_4} \nabla \overline{C_4}$ ($k = 2$), every single
   component $G[V(M_i)]$ is disconnected yet $M$ has $3 \ne 2$ connected components because a
   two-component cut $V' = V(M_1) \cup V(M_2)$ induces a connected join (handled by Claim B).
   Stating the (b)/(c) dichotomy on `IsMetamourCut G U` (and providing the companion generic-join
   trichotomy `metamourGraph_eq_compl_trichotomy`) makes the theorem universally sound while
   preserving `two_components_and_forall_not_connected_iff_forall_isMetamourCut` and the literal
   statement of `cor:kmmr:3cc-implies-join` (`three_le_components_imp_iso_componentComplJoin`).
2. In item (c)(v) (`it:metamour-components-contain-metamours`), we include the non-adjacency
   condition `¬SetAdj G C₁.supp C₂.supp` from Claim C
   (`beh:kmmr:metamour-components-are-metamours`, where $G^\ast_1, G^\ast_2$ lie on the same side
   of the cut), since adjacent components with an internal edge share a common neighbor while
   being completely adjacent rather than metamours; and in item (c)(vi)
   (`it:not-too-many-components`), we count `{C | C ≠ C₁ ∧ SetAdj G C₁.supp C.supp}` matching
   Claim H (`beh:kmmr:not-adjacent-to-too-many-components`).
-/

public section

namespace Papers.arxiv_2005_14121

open SimpleGraph

variable {V : Type*}

/-! ### 1. Cycle Components of $2$-Metamour-Regular Graphs -/

private lemma connected_induce_connectedComponent_supp {H : SimpleGraph V}
    (C : H.ConnectedComponent) : (H.induce C.supp).Connected :=
  C.maximal_connected_induce_supp.prop

private lemma degree_induce_connectedComponent_supp [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (C : H.ConnectedComponent) [Fintype C.supp] (x : C.supp) :
    (H.induce C.supp).degree x = H.degree x.1 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext w
  simp only [Set.mem_image, mem_neighborSet, induce_adj]
  refine ⟨fun ⟨y, hadj, hy⟩ ↦ hy ▸ hadj, fun hadj ↦ ?_⟩
  have hxC : H.connectedComponentMk x.1 = C := (C.mem_supp_iff x.1).mp x.2
  exact ⟨⟨w, (C.mem_supp_iff w).mpr ((ConnectedComponent.eq.mpr hadj.symm.reachable).trans hxC)⟩,
    hadj, rfl⟩

/-- A finite graph `G` is `2`-metamour-regular if and only if every connected component of
`metamourGraph G` is isomorphic to a cycle `cycleGraph n` with `3 ≤ n`. -/
theorem isMetamourRegular_two_iff_components_cycle [Finite V] {G : SimpleGraph V} :
    IsMetamourRegular G 2 ↔
      ∀ C : (metamourGraph G).ConnectedComponent,
        ∃ n : ℕ, 3 ≤ n ∧ Nonempty ((metamourGraph G).induce C.supp ≃g cycleGraph n) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [isMetamourRegular_iff_metamourGraph_isRegularOfDegree]
  refine ⟨fun hreg C ↦ ?_, fun hcomp v ↦ ?_⟩
  · have hcreg : ((metamourGraph G).induce C.supp).IsRegularOfDegree 2 :=
      fun x ↦ (degree_induce_connectedComponent_supp C x).trans (hreg x.1)
    exact connected_and_isRegularOfDegree_two_iff_nonempty_iso_cycleGraph.mp
      ⟨connected_induce_connectedComponent_supp C, hcreg⟩
  · let C := (metamourGraph G).connectedComponentMk v
    have hv : v ∈ C.supp := (C.mem_supp_iff v).mpr rfl
    have hcreg : ((metamourGraph G).induce C.supp).IsRegularOfDegree 2 :=
      (connected_and_isRegularOfDegree_two_iff_nonempty_iso_cycleGraph.mpr (hcomp C)).2
    exact (degree_induce_connectedComponent_supp C ⟨v, hv⟩).symm.trans (hcreg ⟨v, hv⟩)

/-- If `G` is a finite `2`-metamour-regular graph whose metamour graph is connected, then
`3 ≤ Fintype.card V` and `metamourGraph G` is isomorphic to `cycleGraph (Fintype.card V)`. -/
theorem nonempty_metamourGraph_iso_cycleGraph_of_connected [Fintype V] {G : SimpleGraph V}
    (hreg : IsMetamourRegular G 2) (hM : (metamourGraph G).Connected) :
    3 ≤ Fintype.card V ∧ Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)) := by
  classical
  exact nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hM
    (isMetamourRegular_iff_metamourGraph_isRegularOfDegree.mp hreg)

/-! ### 2. Generic Join Construction and Cycle-Complement Joins -/

private lemma nontrivial_connectedComponent_of_two_le_card [Finite V] {M : SimpleGraph V}
    (hcard : 2 ≤ Nat.card M.ConnectedComponent) : Nontrivial M.ConnectedComponent :=
  Finite.one_lt_card_iff_nontrivial.mp (by omega)

/-- When `M` has at least two connected components, `componentComplJoin M` is connected. -/
theorem connected_componentComplJoin_of_nontrivial {M : SimpleGraph V}
    (hnt : Nontrivial M.ConnectedComponent) : (componentComplJoin M).Connected := by
  have : ∀ C : M.ConnectedComponent, Nonempty C.supp := fun C ↦ C.nonempty_supp.to_subtype
  rw [componentComplJoin_def]; exact @connected_sigmaJoin _ hnt _ _ _

/-- On a finite vertex type, if `M` has at least two connected components, then
`componentComplJoin M` is connected. -/
theorem connected_componentComplJoin [Finite V] {M : SimpleGraph V}
    (hcard : 2 ≤ Nat.card M.ConnectedComponent) : (componentComplJoin M).Connected :=
  connected_componentComplJoin_of_nontrivial (nontrivial_connectedComponent_of_two_le_card hcard)

/-- When `M` has at least two connected components, the metamour graph of `componentComplJoin M`
equals its complement `(componentComplJoin M)ᶜ`. -/
theorem metamourGraph_componentComplJoin_of_nontrivial {M : SimpleGraph V}
    (hnt : Nontrivial M.ConnectedComponent) :
    metamourGraph (componentComplJoin M) = (componentComplJoin M)ᶜ := by
  have : ∀ C : M.ConnectedComponent, Nonempty C.supp := fun C ↦ C.nonempty_supp.to_subtype
  rw [componentComplJoin_def]; exact @metamourGraph_sigmaJoin _ hnt _ _ _

/-- On a finite vertex type, if `M` has at least two connected components, then the metamour graph
of `componentComplJoin M` equals `(componentComplJoin M)ᶜ`. -/
theorem metamourGraph_componentComplJoin [Finite V] {M : SimpleGraph V}
    (hcard : 2 ≤ Nat.card M.ConnectedComponent) :
    metamourGraph (componentComplJoin M) = (componentComplJoin M)ᶜ :=
  metamourGraph_componentComplJoin_of_nontrivial
    (nontrivial_connectedComponent_of_two_le_card hcard)

/-- Canonical isomorphism identifying `metamourGraph (componentComplJoin M)` with `M` via vertex
projection `⟨C, ⟨v, _⟩⟩ ↦ v` whenever `M.ConnectedComponent` is nontrivial. -/
def metamourGraphComponentComplJoinIsoOfNontrivial {M : SimpleGraph V}
    (hnt : Nontrivial M.ConnectedComponent) :
    metamourGraph (componentComplJoin M) ≃g M where
  toFun x := x.2.1
  invFun v := ⟨M.connectedComponentMk v, ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
  left_inv := by
    rintro ⟨C, ⟨v, hv⟩⟩
    have hC : M.connectedComponentMk v = C := (C.mem_supp_iff v).mp hv
    subst hC; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y; dsimp
    rw [metamourGraph_componentComplJoin_of_nontrivial hnt, compl_adj,
      ← componentComplJoinIsoCompl_apply M x, ← componentComplJoinIsoCompl_apply M y,
      ← (componentComplJoinIsoCompl M).injective.ne_iff,
      ← (componentComplJoinIsoCompl M).map_adj_iff, compl_adj]
    exact ⟨fun hadj ↦ ⟨M.ne_of_adj hadj, fun ⟨_, hnadj⟩ ↦ hnadj hadj⟩,
      fun ⟨hne, hn⟩ ↦ by_contra fun hnadj ↦ hn ⟨hne, hnadj⟩⟩

@[simp] theorem metamourGraphComponentComplJoinIsoOfNontrivial_apply {M : SimpleGraph V}
    (hnt : Nontrivial M.ConnectedComponent) (x : Σ C : M.ConnectedComponent, C.supp) :
    metamourGraphComponentComplJoinIsoOfNontrivial hnt x = x.2.1 := by rfl

@[simp] theorem metamourGraphComponentComplJoinIsoOfNontrivial_symm_apply {M : SimpleGraph V}
    (hnt : Nontrivial M.ConnectedComponent) (v : V) :
    (metamourGraphComponentComplJoinIsoOfNontrivial hnt).symm v =
      ⟨M.connectedComponentMk v, ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩ := by rfl

/-- Canonical isomorphism identifying `metamourGraph (componentComplJoin M)` with `M` on a finite
graph `M` having at least two connected components. -/
def metamourGraphComponentComplJoinIso [Finite V] {M : SimpleGraph V}
    (hcard : 2 ≤ Nat.card M.ConnectedComponent) :
    metamourGraph (componentComplJoin M) ≃g M :=
  metamourGraphComponentComplJoinIsoOfNontrivial
    (nontrivial_connectedComponent_of_two_le_card hcard)

@[simp] theorem metamourGraphComponentComplJoinIso_apply [Finite V] {M : SimpleGraph V}
    (hcard : 2 ≤ Nat.card M.ConnectedComponent) (x : Σ C : M.ConnectedComponent, C.supp) :
    metamourGraphComponentComplJoinIso hcard x = x.2.1 := by rfl

@[simp] theorem metamourGraphComponentComplJoinIso_symm_apply [Finite V] {M : SimpleGraph V}
    (hcard : 2 ≤ Nat.card M.ConnectedComponent) (v : V) :
    (metamourGraphComponentComplJoinIso hcard).symm v =
      ⟨M.connectedComponentMk v, ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩ := by rfl

private lemma ncard_neighborSet_map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (φ v)).ncard := by
  rw [← Set.ncard_image_of_injective _ φ.injective]
  congr 1; ext w; simp only [Set.mem_image, mem_neighborSet]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ φ.map_adj_iff.mpr hu,
    fun hw ↦ ⟨φ.symm w, by rw [← φ.map_adj_iff]; simpa using hw, φ.apply_symm_apply w⟩⟩

/-- If `M` is a finite `k`-regular graph with nontrivial `M.ConnectedComponent`, then
`componentComplJoin M` is `k`-metamour-regular. -/
theorem isMetamourRegular_componentComplJoin_of_nontrivial [Fintype V] {M : SimpleGraph V}
    [DecidableRel M.Adj] (hnt : Nontrivial M.ConnectedComponent) {k : ℕ}
    (hreg : M.IsRegularOfDegree k) : IsMetamourRegular (componentComplJoin M) k := by
  rw [isMetamourRegular_iff]; intro x
  rw [metamourDegree_def,
    ncard_neighborSet_map_iso (metamourGraphComponentComplJoinIsoOfNontrivial hnt),
    ncard_neighborSet]
  exact hreg _

/-- If `M` is a finite `k`-regular graph with at least two connected components, then the generic
join `componentComplJoin M` is `k`-metamour-regular. -/
theorem isMetamourRegular_componentComplJoin [Fintype V] {M : SimpleGraph V}
    [DecidableRel M.Adj] {k : ℕ} (hcard : 2 ≤ Nat.card M.ConnectedComponent)
    (hreg : M.IsRegularOfDegree k) : IsMetamourRegular (componentComplJoin M) k :=
  isMetamourRegular_componentComplJoin_of_nontrivial
    (nontrivial_connectedComponent_of_two_le_card hcard) hreg

private lemma cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

/-- For `5 ≤ n`, the metamour graph of `(cycleGraph n)ᶜ` equals `cycleGraph n`. -/
theorem metamourGraph_compl_cycleGraph {n : ℕ} (hn : 5 ≤ n) :
    metamourGraph ((cycleGraph n)ᶜ) = cycleGraph n := by
  refine le_antisymm (by simpa only [compl_compl] using metamourGraph_le_compl ((cycleGraph n)ᶜ))
    fun u v hadj ↦ ?_
  rw [metamourGraph_adj, isMetamour_iff]
  refine ⟨(cycleGraph n).ne_of_adj hadj, fun hc ↦ by rw [compl_adj] at hc; exact hc.2 hadj, ?_⟩
  let S : Finset (Fin n) := (cycleGraph n).neighborFinset u ∪ (cycleGraph n).neighborFinset v
  have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
    have hle := Finset.card_union_le ((cycleGraph n).neighborFinset u)
      ((cycleGraph n).neighborFinset v)
    change S.card ≤ (cycleGraph n).degree u + (cycleGraph n).degree v at hle
    rw [cycleGraph_degree_eq_two (by omega), cycleGraph_degree_eq_two (by omega)] at hle
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨w, _, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hwu : w ∉ (cycleGraph n).neighborFinset u := fun h ↦ hwS (Finset.mem_union_left _ h)
  have hwv : w ∉ (cycleGraph n).neighborFinset v := fun h ↦ hwS (Finset.mem_union_right _ h)
  have hne_uw : u ≠ w := fun h ↦ hwv (h ▸ (mem_neighborFinset _ _ _).mpr hadj.symm)
  have hne_wv : w ≠ v := fun h ↦ hwu (h ▸ (mem_neighborFinset _ _ _).mpr hadj)
  rw [mem_neighborFinset] at hwu hwv
  exact ⟨w, by rw [compl_adj]; exact ⟨hne_uw, hwu⟩,
    by rw [compl_adj]; exact ⟨hne_wv, fun hvw ↦ hwv hvw.symm⟩⟩

/-- For `5 ≤ n`, the cycle complement `(cycleGraph n)ᶜ` is connected. -/
theorem connected_compl_cycleGraph {n : ℕ} (hn : 5 ≤ n) : ((cycleGraph n)ᶜ).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl _
  · by_cases hadj : ((cycleGraph n)ᶜ).Adj u v
    · exact hadj.reachable
    · have hcyc : (cycleGraph n).Adj u v :=
        by_contra fun hnc ↦ hadj (by rw [compl_adj]; exact ⟨huv, hnc⟩)
      have hm : (metamourGraph ((cycleGraph n)ᶜ)).Adj u v := by
        rwa [metamourGraph_compl_cycleGraph hn]
      obtain ⟨_, _, w, huw, hwv⟩ := isMetamour_iff.mp (metamourGraph_adj.mp hm)
      exact huw.reachable.trans hwv.reachable

/-- For `5 ≤ n`, the cycle complement `(cycleGraph n)ᶜ` is `2`-metamour-regular. -/
theorem isMetamourRegular_compl_cycleGraph {n : ℕ} (hn : 5 ≤ n) :
    IsMetamourRegular ((cycleGraph n)ᶜ) 2 := by
  rw [isMetamourRegular_iff]; intro v
  rw [metamourDegree_def, metamourGraph_compl_cycleGraph hn, ncard_neighborSet]
  exact cycleGraph_degree_eq_two (by omega) v

/-- For `2 ≤ t` and `∀ i, 1 ≤ ns i`, `cycleComplJoin ns` is connected. -/
theorem connected_cycleComplJoin_of_two_le {t : ℕ} {ns : Fin t → ℕ} (ht : 2 ≤ t)
    (hns : ∀ i, 1 ≤ ns i) : (cycleComplJoin ns).Connected := by
  have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr ht
  have : ∀ i, Nonempty (Fin (ns i)) := fun i ↦ ⟨⟨0, hns i⟩⟩
  rw [cycleComplJoin_def]; exact connected_sigmaJoin _

/-- For `2 ≤ t` and `∀ i, 1 ≤ ns i`, the metamour graph of `cycleComplJoin ns` equals its
complement. -/
theorem metamourGraph_cycleComplJoin_of_two_le {t : ℕ} {ns : Fin t → ℕ} (ht : 2 ≤ t)
    (hns : ∀ i, 1 ≤ ns i) : metamourGraph (cycleComplJoin ns) = (cycleComplJoin ns)ᶜ := by
  have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr ht
  have : ∀ i, Nonempty (Fin (ns i)) := fun i ↦ ⟨⟨0, hns i⟩⟩
  rw [cycleComplJoin_def]; exact metamourGraph_sigmaJoin _

/-- For `2 ≤ t` and `∀ i, 3 ≤ ns i`, `cycleComplJoin ns` is `2`-metamour-regular. -/
theorem isMetamourRegular_cycleComplJoin {t : ℕ} {ns : Fin t → ℕ} (ht : 2 ≤ t)
    (hns : ∀ i, 3 ≤ ns i) : IsMetamourRegular (cycleComplJoin ns) 2 := by
  rw [isMetamourRegular_iff]; rintro ⟨i, v⟩
  rw [metamourDegree_def,
    metamourGraph_cycleComplJoin_of_two_le ht (fun j ↦ by have := hns j; omega),
    compl_cycleComplJoin]
  have heq : (sigmaSum fun j ↦ cycleGraph (ns j)).neighborSet ⟨i, v⟩ =
      Sigma.mk i '' (cycleGraph (ns i)).neighborSet v := by
    ext ⟨j, w⟩; simp only [mem_neighborSet, sigmaSum_adj, Set.mem_image]
    exact ⟨by rintro ⟨rfl, hadj⟩; exact ⟨w, hadj, rfl⟩,
      by rintro ⟨u, hu, hmk⟩; cases hmk; exact ⟨rfl, hu⟩⟩
  rw [heq, Set.ncard_image_of_injective _ sigma_mk_injective, ncard_neighborSet]
  exact cycleGraph_degree_eq_two (hns i) v

private def cycleComplJoinOneIso (ns : Fin 1 → ℕ) :
    cycleComplJoin ns ≃g (cycleGraph (ns 0))ᶜ where
  toFun x := (Fin.eq_zero x.1).symm ▸ x.2
  invFun v := ⟨0, v⟩
  left_inv := fun ⟨i, _⟩ ↦ by cases Fin.eq_zero i; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨i, _⟩ ⟨j, _⟩
    cases Fin.eq_zero i; cases Fin.eq_zero j; simp [cycleComplJoin_adj]

/-- For `1 ≤ t`, `∀ i, 3 ≤ ns i`, and `5 ≤ ∑ i, ns i`, `cycleComplJoin ns` is connected. -/
theorem connected_cycleComplJoin {t : ℕ} {ns : Fin t → ℕ} (ht : 1 ≤ t)
    (hns : ∀ i, 3 ≤ ns i) (hsum : 5 ≤ ∑ i, ns i) : (cycleComplJoin ns).Connected := by
  rcases (by omega : t = 1 ∨ 2 ≤ t) with rfl | ht2
  · exact (cycleComplJoinOneIso ns).connected_iff.mpr
      (connected_compl_cycleGraph (by simpa using hsum))
  · exact connected_cycleComplJoin_of_two_le ht2 (fun i ↦ by have := hns i; omega)

/-- For `1 ≤ t`, `∀ i, 3 ≤ ns i`, and `5 ≤ ∑ i, ns i`, the metamour graph of `cycleComplJoin ns`
equals `(cycleComplJoin ns)ᶜ`. -/
theorem metamourGraph_cycleComplJoin {t : ℕ} {ns : Fin t → ℕ} (ht : 1 ≤ t)
    (hns : ∀ i, 3 ≤ ns i) (hsum : 5 ≤ ∑ i, ns i) :
    metamourGraph (cycleComplJoin ns) = (cycleComplJoin ns)ᶜ := by
  rcases (by omega : t = 1 ∨ 2 ≤ t) with rfl | ht2
  · have hn0 : 5 ≤ ns 0 := by simpa using hsum
    let φ := cycleComplJoinOneIso ns
    ext x y
    rw [metamourGraph_adj, ← iso_isMetamour_iff φ, ← metamourGraph_adj,
      metamourGraph_compl_cycleGraph hn0, compl_adj, ← φ.map_adj_iff, ← φ.injective.ne_iff,
      compl_adj]
    exact ⟨fun h ↦ ⟨(cycleGraph (ns 0)).ne_of_adj h, fun ⟨_, hc⟩ ↦ hc h⟩,
      fun ⟨hne, hn⟩ ↦ by_contra fun hc ↦ hn ⟨hne, hc⟩⟩
  · exact metamourGraph_cycleComplJoin_of_two_le ht2 (fun i ↦ by have := hns i; omega)

/-- For `1 ≤ t`, `∀ i, 3 ≤ ns i`, and `5 ≤ ∑ i, ns i`, `cycleComplJoin ns` is
`2`-metamour-regular. -/
theorem isMetamourRegular_cycleComplJoin_of_sum_ge_five {t : ℕ} {ns : Fin t → ℕ} (ht : 1 ≤ t)
    (hns : ∀ i, 3 ≤ ns i) (hsum : 5 ≤ ∑ i, ns i) :
    IsMetamourRegular (cycleComplJoin ns) 2 := by
  rcases (by omega : t = 1 ∨ 2 ≤ t) with rfl | ht2
  · exact (iso_isMetamourRegular_iff (cycleComplJoinOneIso ns)).mpr
      (isMetamourRegular_compl_cycleGraph (by simpa using hsum))
  · exact isMetamourRegular_cycleComplJoin ht2 hns

/-! ### 3. Metamour-Respecting Cuts and the Component Trichotomy -/

/-- A subset `U ⊆ V` is a metamour-respecting cut of `G` if both `U` and `Uᶜ` are nonempty and
`U` is closed under reachability in `metamourGraph G`. -/
def IsMetamourCut (G : SimpleGraph V) (U : Set V) : Prop :=
  U.Nonempty ∧ Uᶜ.Nonempty ∧
    ∀ ⦃u : V⦄, u ∈ U → ∀ ⦃v : V⦄, (metamourGraph G).Reachable u v → v ∈ U

/-- Definitional expansion of `IsMetamourCut`. -/
theorem isMetamourCut_def (G : SimpleGraph V) (U : Set V) :
    IsMetamourCut G U =
      (U.Nonempty ∧ Uᶜ.Nonempty ∧
        ∀ ⦃u : V⦄, u ∈ U → ∀ ⦃v : V⦄, (metamourGraph G).Reachable u v → v ∈ U) := by rfl

@[grind =] theorem isMetamourCut_iff {G : SimpleGraph V} {U : Set V} :
    IsMetamourCut G U ↔
      U.Nonempty ∧ Uᶜ.Nonempty ∧
        ∀ ⦃u : V⦄, u ∈ U → ∀ ⦃v : V⦄, (metamourGraph G).Reachable u v → v ∈ U := by rfl

/-- Symmetry of metamour-respecting cuts under set complementation. -/
theorem IsMetamourCut.compl {G : SimpleGraph V} {U : Set V} (hU : IsMetamourCut G U) :
    IsMetamourCut G Uᶜ := by
  rw [isMetamourCut_iff] at hU ⊢
  exact ⟨hU.2.1, by simpa using hU.1, fun u hu v hr hv ↦ hu (hU.2.2 hv hr.symm)⟩

/-- No vertex in `U` can reach a vertex outside `U` in `metamourGraph G`. -/
theorem IsMetamourCut.not_reachable_of_mem_notMem {G : SimpleGraph V} {U : Set V}
    (hU : IsMetamourCut G U) {u v : V} (hu : u ∈ U) (hv : v ∉ U) :
    ¬(metamourGraph G).Reachable u v :=
  fun hr ↦ hv ((isMetamourCut_iff.mp hU).2.2 hu hr)

/-- No vertex in `U` is a metamour of a vertex outside `U`. -/
theorem IsMetamourCut.not_isMetamour_of_mem_notMem {G : SimpleGraph V} {U : Set V}
    (hU : IsMetamourCut G U) {u v : V} (hu : u ∈ U) (hv : v ∉ U) :
    ¬IsMetamour G u v :=
  fun hm ↦ hU.not_reachable_of_mem_notMem hu hv (metamourGraph_adj.mpr hm).reachable

/-- When `metamourGraph G` is disconnected, the support of any connected component of
`metamourGraph G` forms a metamour-respecting cut. -/
theorem isMetamourCut_connectedComponent_supp {G : SimpleGraph V}
    (hM : ¬(metamourGraph G).Connected) (C : (metamourGraph G).ConnectedComponent) :
    IsMetamourCut G C.supp := by
  refine isMetamourCut_iff.mpr ⟨C.nonempty_supp, ?_, fun u hu v hr ↦ ?_⟩
  · by_contra hemp
    obtain ⟨v₀, _⟩ := C.nonempty_supp
    have : Nonempty V := ⟨v₀⟩
    refine hM ⟨fun a b ↦ ?_⟩
    have ha : a ∈ C.supp := by_contra fun hna ↦ hemp ⟨a, hna⟩
    have hb : b ∈ C.supp := by_contra fun hnb ↦ hemp ⟨b, hnb⟩
    exact ConnectedComponent.eq.mp
      (((C.mem_supp_iff a).mp ha).trans ((C.mem_supp_iff b).mp hb).symm)
  · exact (C.mem_supp_iff v).mpr
      ((ConnectedComponent.eq.mpr hr.symm).trans ((C.mem_supp_iff u).mp hu))

private lemma nontrivial_connectedComponent_of_not_connected {H : SimpleGraph V} [Nonempty V]
    (hH : ¬H.Connected) : Nontrivial H.ConnectedComponent := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact hH ⟨fun a b ↦ ConnectedComponent.eq.mp (Subsingleton.elim _ _)⟩

private lemma not_connected_of_nontrivial_connectedComponent {H : SimpleGraph V}
    [Nontrivial H.ConnectedComponent] : ¬H.Connected := fun hc ↦ by
  obtain ⟨C₁, C₂, hne⟩ := exists_pair_ne H.ConnectedComponent
  obtain ⟨v₁, hv₁⟩ := C₁.nonempty_supp
  obtain ⟨v₂, hv₂⟩ := C₂.nonempty_supp
  exact hne (((C₁.mem_supp_iff v₁).mp hv₁).symm.trans
    ((ConnectedComponent.eq.mpr (hc v₁ v₂)).trans ((C₂.mem_supp_iff v₂).mp hv₂)))

private lemma adj_of_closed_metamour_right {G : SimpleGraph V} {U : Set V}
    (hcl : ∀ ⦃u : V⦄, u ∈ U → ∀ ⦃v : V⦄, (metamourGraph G).Reachable u v → v ∈ U)
    {u : V} (hu : u ∈ U) {x y : ↥Uᶜ} (hreach : (G.induce Uᶜ).Reachable x y)
    (hadj : G.Adj u x.1) : G.Adj u y.1 := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact hadj
  | @cons a b _ hab _ ih =>
    apply ih
    by_contra hnadj
    have hne : u ≠ b.1 := fun h ↦ b.2 (h ▸ hu)
    have hm : IsMetamour G u b.1 := isMetamour_iff.mpr ⟨hne, hnadj, a.1, hadj, hab⟩
    exact b.2 (hcl hu (metamourGraph_adj.mpr hm).reachable)

private lemma adj_of_closed_metamour_left {G : SimpleGraph V} {S : Set V}
    (hcl : ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, (metamourGraph G).Reachable u v → v ∈ S)
    {x y : S} {w : V} (hw : w ∉ S) (hreach : (G.induce S).Reachable x y)
    (hadj : G.Adj x.1 w) : G.Adj y.1 w := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact hadj
  | @cons a b _ hab _ ih =>
    apply ih
    by_contra hnadj
    have hne : b.1 ≠ w := fun h ↦ hw (h ▸ b.2)
    have hm : IsMetamour G b.1 w := isMetamour_iff.mpr ⟨hne, hnadj, a.1, hab.symm, hadj⟩
    exact hw (hcl b.2 (metamourGraph_adj.mpr hm).reachable)

/-- Across a metamour-respecting cut `U`, if a connected component `C₁` of `G.induce U` is
`G`-adjacent to a connected component `C₂` of `G.induce Uᶜ`, then `C₁` and `C₂` are completely
adjacent in `G`. -/
theorem isCompleteBetween_of_isMetamourCut_of_setAdj {G : SimpleGraph V} {U : Set V}
    (hU : IsMetamourCut G U) (C₁ : (G.induce U).ConnectedComponent)
    (C₂ : (G.induce Uᶜ).ConnectedComponent)
    (hadj : SetAdj G (Subtype.val '' C₁.supp) (Subtype.val '' C₂.supp)) :
    G.IsCompleteBetween (Subtype.val '' C₁.supp) (Subtype.val '' C₂.supp) := by
  have hcl := (isMetamourCut_iff.mp hU).2.2
  obtain ⟨_, ⟨u₀, hu₀, rfl⟩, _, ⟨v₀, hv₀, rfl⟩, huv₀⟩ := setAdj_iff.mp hadj
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have hrv : (G.induce Uᶜ).Reachable v₀ v := ConnectedComponent.eq.mp
    (((C₂.mem_supp_iff v₀).mp hv₀).trans ((C₂.mem_supp_iff v).mp hv).symm)
  have hru : (G.induce U).Reachable u₀ u := ConnectedComponent.eq.mp
    (((C₁.mem_supp_iff u₀).mp hu₀).trans ((C₁.mem_supp_iff u).mp hu).symm)
  exact adj_of_closed_metamour_left hcl v.2 hru (adj_of_closed_metamour_right hcl u₀.2 hrv huv₀)

private lemma exists_setAdj_across_partition {G : SimpleGraph V} (hconn : G.Connected)
    {A B : Set V} (hpart : ∀ x, x ∈ A ↔ x ∉ B) (hB : B.Nonempty)
    (CA : (G.induce A).ConnectedComponent) :
    ∃ CB : (G.induce B).ConnectedComponent,
      SetAdj G (Subtype.val '' CA.supp) (Subtype.val '' CB.supp) := by
  obtain ⟨u₀, hu₀⟩ := CA.nonempty_supp
  obtain ⟨v₀, hv₀⟩ := hB
  obtain ⟨p⟩ := hconn u₀.1 v₀
  suffices ∀ {x : V} (q : G.Walk x v₀), (∃ u ∈ CA.supp, u.1 = x) →
      ∃ CB : (G.induce B).ConnectedComponent,
        SetAdj G (Subtype.val '' CA.supp) (Subtype.val '' CB.supp) from
    this p ⟨u₀, hu₀, rfl⟩
  intro x q hx
  clear p
  induction q with
  | nil =>
    obtain ⟨u, _, rfl⟩ := hx
    exact False.elim (((hpart u.1).mp u.2) hv₀)
  | @cons _ y _ hxy _ ih =>
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases hyB : y ∈ B
    · let CB := (G.induce B).connectedComponentMk ⟨y, hyB⟩
      exact ⟨CB, setAdj_iff.mpr ⟨u.1, ⟨u, hu, rfl⟩, y,
        ⟨⟨y, hyB⟩, (CB.mem_supp_iff _).mpr rfl, rfl⟩, hxy⟩⟩
    · have hyA : y ∈ A := (hpart y).mpr hyB
      have hyCA : ⟨y, hyA⟩ ∈ CA.supp := by
        have hreach : (G.induce A).Reachable ⟨y, hyA⟩ u := (induce_adj.mpr hxy.symm).reachable
        exact (CA.mem_supp_iff _).mpr ((ConnectedComponent.eq.mpr hreach).trans
          ((CA.mem_supp_iff u).mp hu))
      exact ih hv₀ ⟨⟨y, hyA⟩, hyCA, rfl⟩

private noncomputable def isoJoinOfIsCompleteBetween {G : SimpleGraph V} {U : Set V}
    (hcomp : G.IsCompleteBetween U Uᶜ) :
    G ≃g (G.induce U).join (G.induce Uᶜ) where
  toFun v := by classical exact if hv : v ∈ U then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
  invFun
    | Sum.inl u => u.1
    | Sum.inr v => v.1
  left_inv v := by classical dsimp; split_ifs <;> rfl
  right_inv := by
    classical
    rintro (⟨u, hu⟩ | ⟨v, hv⟩)
    · simp [hu]
    · have hnu : v ∉ U := hv; simp [hnu]
  map_rel_iff' := by
    classical
    intro a b; dsimp
    split_ifs with ha hb hb
    · simp
    · simp [join_adj, hcomp ha hb]
    · simp [join_adj, (hcomp hb ha).symm]
    · simp

/-- If `G` is connected and `G.induce U` is connected for a metamour-respecting cut `U`, then `G`
is complete between `U` and `Uᶜ`. -/
theorem isCompleteBetween_of_isMetamourCut_of_connected {G : SimpleGraph V} {U : Set V}
    (hconn : G.Connected) (hU : IsMetamourCut G U) (hUconn : (G.induce U).Connected) :
    G.IsCompleteBetween U Uᶜ := by
  intro u hu v hv
  let C₂ := (G.induce Uᶜ).connectedComponentMk ⟨v, hv⟩
  obtain ⟨C₁, hadj⟩ := exists_setAdj_across_partition hconn (A := Uᶜ) (B := U)
    (fun _ ↦ Iff.rfl) (isMetamourCut_iff.mp hU).1 C₂
  obtain ⟨u₁, hu₁⟩ := C₁.nonempty_supp
  have huC₁ : ⟨u, hu⟩ ∈ C₁.supp :=
    (C₁.mem_supp_iff _).mpr ((ConnectedComponent.eq.mpr (hUconn ⟨u, hu⟩ u₁)).trans
      ((C₁.mem_supp_iff u₁).mp hu₁))
  exact isCompleteBetween_of_isMetamourCut_of_setAdj hU C₁ C₂ hadj.symm
    ⟨⟨u, hu⟩, huC₁, rfl⟩ ⟨⟨v, hv⟩, (C₂.mem_supp_iff _).mpr rfl, rfl⟩

/-- On a finite connected graph `G`, if `G.induce U` is connected for some metamour-respecting cut
`U`, then `metamourGraph G` has at least two connected components, `metamourGraph G = Gᶜ`, and
`G ≃g componentComplJoin (metamourGraph G)`. -/
theorem metamourGraph_eq_compl_of_isMetamourCut_of_connected [Finite V] {G : SimpleGraph V}
    {U : Set V} (hconn : G.Connected) (hU : IsMetamourCut G U)
    (hUconn : (G.induce U).Connected) :
    2 ≤ Nat.card (metamourGraph G).ConnectedComponent ∧
      metamourGraph G = Gᶜ ∧
      Nonempty (G ≃g componentComplJoin (metamourGraph G)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcomp := isCompleteBetween_of_isMetamourCut_of_connected hconn hU hUconn
  have htfae := metamourGraph_eq_compl_and_two_le_components_tfae hconn
  have h3 : ∃ (W₁ W₂ : Type _) (_ : Nonempty W₁) (_ : Nonempty W₂)
      (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂), Nonempty (G ≃g G₁.join G₂) :=
    ⟨↥U, ↥Uᶜ, (isMetamourCut_iff.mp hU).1.to_subtype,
      (isMetamourCut_iff.mp hU).2.1.to_subtype,
      G.induce U, G.induce Uᶜ, ⟨isoJoinOfIsCompleteBetween hcomp⟩⟩
  have h1 := (htfae.out 3 1).mp h3
  have h2 := (htfae.out 3 2).mp h3
  exact ⟨h1.2, h1.1, h2.2⟩

/-- If `metamourGraph G` is disconnected on a finite connected graph `G` and some connected
component `C` of `metamourGraph G` induces a connected subgraph `G.induce C.supp`, then `G`
arises from the generic join construction. -/
theorem metamourGraph_eq_compl_of_exists_component_connected [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hM : ¬(metamourGraph G).Connected)
    (hex : ∃ C : (metamourGraph G).ConnectedComponent, (G.induce C.supp).Connected) :
    2 ≤ Nat.card (metamourGraph G).ConnectedComponent ∧
      metamourGraph G = Gᶜ ∧
      Nonempty (G ≃g componentComplJoin (metamourGraph G)) := by
  obtain ⟨C, hC⟩ := hex
  exact metamourGraph_eq_compl_of_isMetamourCut_of_connected hconn
    (isMetamourCut_connectedComponent_supp hM C) hC

/-- If `metamourGraph G ≠ Gᶜ` on a finite connected graph `G`, then every metamour-respecting cut
`U` induces a disconnected subgraph `G.induce U`. -/
theorem forall_isMetamourCut_not_connected_of_metamourGraph_ne_compl [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hne : metamourGraph G ≠ Gᶜ) :
    ∀ U : Set V, IsMetamourCut G U → ¬(G.induce U).Connected :=
  fun _ hU hUc ↦ hne (metamourGraph_eq_compl_of_isMetamourCut_of_connected hconn hU hUc).2.1

private lemma not_adj_of_ne_connectedComponent_induce {G : SimpleGraph V} {S : Set V}
    {C₁ C₂ : (G.induce S).ConnectedComponent} (hne : C₁ ≠ C₂) {x y : S}
    (hx : x ∈ C₁.supp) (hy : y ∈ C₂.supp) : x.1 ≠ y.1 ∧ ¬G.Adj x.1 y.1 := by
  have hxC : (G.induce S).connectedComponentMk x = C₁ := (C₁.mem_supp_iff x).mp hx
  have hyC : (G.induce S).connectedComponentMk y = C₂ := (C₂.mem_supp_iff y).mp hy
  refine ⟨fun heq ↦ hne (hxC.symm.trans ((congrArg _ (Subtype.ext heq)).trans hyC)), ?_⟩
  exact fun hadj ↦ hne
    (hxC.symm.trans ((ConnectedComponent.eq.mpr (induce_adj.mpr hadj).reachable).trans hyC))

/-- If two distinct connected components `C₁ ≠ C₂` of `G.induce Uᶜ` are both `G`-adjacent to a
connected component `C'` of `G.induce U` across a metamour-respecting cut `U`, then every vertex
of `C₁` is a metamour of every vertex of `C₂`. -/
theorem isMetamour_of_isMetamourCut_of_setAdj_both {G : SimpleGraph V} {U : Set V}
    (hU : IsMetamourCut G U) {C' : (G.induce U).ConnectedComponent}
    {C₁ C₂ : (G.induce Uᶜ).ConnectedComponent} (hne : C₁ ≠ C₂)
    (h₁ : SetAdj G (Subtype.val '' C'.supp) (Subtype.val '' C₁.supp))
    (h₂ : SetAdj G (Subtype.val '' C'.supp) (Subtype.val '' C₂.supp)) :
    ∀ u ∈ Subtype.val '' C₁.supp, ∀ v ∈ Subtype.val '' C₂.supp, IsMetamour G u v := by
  have hc₁ := isCompleteBetween_of_isMetamourCut_of_setAdj hU C' C₁ h₁
  have hc₂ := isCompleteBetween_of_isMetamourCut_of_setAdj hU C' C₂ h₂
  obtain ⟨w, hw⟩ := C'.nonempty_supp
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨hnxy, hnadj⟩ := not_adj_of_ne_connectedComponent_induce hne hx hy
  exact isMetamour_iff.mpr ⟨hnxy, hnadj, w.1,
    (hc₁ ⟨w, hw, rfl⟩ ⟨x, hx, rfl⟩).symm, hc₂ ⟨w, hw, rfl⟩ ⟨y, hy, rfl⟩⟩

private lemma isMetamour_of_isMetamourCut_of_setAdj_both_left {G : SimpleGraph V} {U : Set V}
    (hU : IsMetamourCut G U) {C₁ C₂ : (G.induce U).ConnectedComponent} (hne : C₁ ≠ C₂)
    {Cy : (G.induce Uᶜ).ConnectedComponent}
    (h₁ : SetAdj G (Subtype.val '' C₁.supp) (Subtype.val '' Cy.supp))
    (h₂ : SetAdj G (Subtype.val '' C₂.supp) (Subtype.val '' Cy.supp)) :
    ∀ u ∈ Subtype.val '' C₁.supp, ∀ v ∈ Subtype.val '' C₂.supp, IsMetamour G u v := by
  have hc₁ := isCompleteBetween_of_isMetamourCut_of_setAdj hU C₁ Cy h₁
  have hc₂ := isCompleteBetween_of_isMetamourCut_of_setAdj hU C₂ Cy h₂
  obtain ⟨w, hw⟩ := Cy.nonempty_supp
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨hnxy, hnadj⟩ := not_adj_of_ne_connectedComponent_induce hne hx hy
  exact isMetamour_iff.mpr ⟨hnxy, hnadj, w.1,
    hc₁ ⟨x, hx, rfl⟩ ⟨w, hw, rfl⟩, (hc₂ ⟨y, hy, rfl⟩ ⟨w, hw, rfl⟩).symm⟩

private lemma first_reentry_in_U {G : SimpleGraph V} {U : Set V}
    {Cy : (G.induce Uᶜ).ConnectedComponent} {z y : V} (hy : y ∈ U) (q : G.Walk z y)
    (hz : ∃ v ∈ Cy.supp, v.1 = z) :
    ∃ (w : V) (hw : w ∈ U) (r : G.Walk w y),
      r.length ≤ q.length ∧
      SetAdj G (Subtype.val '' ((G.induce U).connectedComponentMk ⟨w, hw⟩).supp)
        (Subtype.val '' Cy.supp) := by
  induction q with
  | nil =>
    obtain ⟨v, _, rfl⟩ := hz; exact False.elim (v.2 hy)
  | @cons _ t _ hzt r' ih =>
    obtain ⟨v, hv, rfl⟩ := hz
    by_cases ht : t ∈ U
    · let Ct := (G.induce U).connectedComponentMk ⟨t, ht⟩
      exact ⟨t, ht, r', Nat.le_succ _, setAdj_iff.mpr
        ⟨t, ⟨⟨t, ht⟩, (Ct.mem_supp_iff _).mpr rfl, rfl⟩, v.1, ⟨v, hv, rfl⟩, hzt.symm⟩⟩
    · have htC : ⟨t, ht⟩ ∈ Cy.supp := by
        have hr : (G.induce Uᶜ).Reachable ⟨t, ht⟩ v := (induce_adj.mpr hzt.symm).reachable
        exact (Cy.mem_supp_iff _).mpr ((ConnectedComponent.eq.mpr hr).trans
          ((Cy.mem_supp_iff v).mp hv))
      obtain ⟨w, hw, r, hlen, hadj⟩ := ih hy ⟨⟨t, ht⟩, htC, rfl⟩
      exact ⟨w, hw, r, hlen.trans (Nat.le_succ _), hadj⟩

private lemma exists_other_component_common_adj {G : SimpleGraph V} {U : Set V}
    (hconn : G.Connected) (hdisc : ¬(G.induce U).Connected)
    (C₁ : (G.induce U).ConnectedComponent) :
    ∃ (C₂ : (G.induce U).ConnectedComponent) (Cy : (G.induce Uᶜ).ConnectedComponent),
      C₂ ≠ C₁ ∧
      SetAdj G (Subtype.val '' C₁.supp) (Subtype.val '' Cy.supp) ∧
      SetAdj G (Subtype.val '' C₂.supp) (Subtype.val '' Cy.supp) := by
  obtain ⟨u₁, hu₁⟩ := C₁.nonempty_supp
  have : Nonempty U := ⟨u₁⟩
  have hex : ∃ u₂ : U, u₂ ∉ C₁.supp := by
    by_contra hall; push Not at hall
    exact hdisc ⟨fun a b ↦ ConnectedComponent.eq.mp
      (((C₁.mem_supp_iff a).mp (hall a)).trans ((C₁.mem_supp_iff b).mp (hall b)).symm)⟩
  obtain ⟨u₂, hu₂⟩ := hex
  obtain ⟨p₀⟩ := hconn u₁.1 u₂.1
  suffices ∀ n : ℕ, ∀ {x : V} (p : G.Walk x u₂.1), p.length = n →
      (∃ u ∈ C₁.supp, u.1 = x) →
      ∃ (C₂ : (G.induce U).ConnectedComponent) (Cy : (G.induce Uᶜ).ConnectedComponent),
        C₂ ≠ C₁ ∧
        SetAdj G (Subtype.val '' C₁.supp) (Subtype.val '' Cy.supp) ∧
        SetAdj G (Subtype.val '' C₂.supp) (Subtype.val '' Cy.supp) from
    this p₀.length p₀ rfl ⟨u₁, hu₁, rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x p hp hx
    cases p with
    | nil =>
      obtain ⟨u, hu, heq⟩ := hx; exact False.elim (hu₂ (Subtype.ext heq ▸ hu))
    | @cons _ z _ hxz q =>
      simp only [Walk.length_cons] at hp
      obtain ⟨u, hu, rfl⟩ := hx
      by_cases hz : z ∈ U
      · have hzC₁ : ⟨z, hz⟩ ∈ C₁.supp := by
          have hr : (G.induce U).Reachable ⟨z, hz⟩ u := (induce_adj.mpr hxz.symm).reachable
          exact (C₁.mem_supp_iff _).mpr ((ConnectedComponent.eq.mpr hr).trans
            ((C₁.mem_supp_iff u).mp hu))
        exact ih q.length (by omega) q rfl ⟨⟨z, hz⟩, hzC₁, rfl⟩
      · let Cy := (G.induce Uᶜ).connectedComponentMk ⟨z, hz⟩
        have hadj₁ : SetAdj G (Subtype.val '' C₁.supp) (Subtype.val '' Cy.supp) :=
          setAdj_iff.mpr ⟨u.1, ⟨u, hu, rfl⟩, z, ⟨⟨z, hz⟩, (Cy.mem_supp_iff _).mpr rfl, rfl⟩, hxz⟩
        obtain ⟨w, hw, r, hlen, hadjw⟩ :=
          first_reentry_in_U (Cy := Cy) u₂.2 q ⟨⟨z, hz⟩, (Cy.mem_supp_iff _).mpr rfl, rfl⟩
        by_cases hwC₁ : ⟨w, hw⟩ ∈ C₁.supp
        · exact ih r.length (by omega) r rfl ⟨⟨w, hw⟩, hwC₁, rfl⟩
        · let C₂ := (G.induce U).connectedComponentMk ⟨w, hw⟩
          exact ⟨C₂, Cy, fun heq ↦ hwC₁ ((C₁.mem_supp_iff _).mpr heq), hadj₁, hadjw⟩

private lemma exists_common_metamour_of_isMetamourCut {G : SimpleGraph V} {U : Set V}
    (hconn : G.Connected) (hU : IsMetamourCut G U) (hdisc : ¬(G.induce U).Connected)
    (C₁ : (G.induce U).ConnectedComponent) :
    ∃ w : V, Subtype.val '' C₁.supp ⊆ (metamourGraph G).neighborSet w := by
  obtain ⟨C₂, Cy, hne, h₁, h₂⟩ := exists_other_component_common_adj hconn hdisc C₁
  have hm := isMetamour_of_isMetamourCut_of_setAdj_both_left hU hne.symm h₁ h₂
  obtain ⟨w, hw⟩ := C₂.nonempty_supp
  refine ⟨w.1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_neighborSet, metamourGraph_adj]
  exact (hm u.1 ⟨u, hu, rfl⟩ w.1 ⟨w, hw, rfl⟩).symm

/-- When `G` is connected and `G.induce U` is disconnected for a metamour-respecting cut `U`,
every connected component of `G.induce U` is contained in a single connected component of
`metamourGraph G`. -/
theorem exists_component_metamourGraph_subset_of_isMetamourCut {G : SimpleGraph V} {U : Set V}
    (hconn : G.Connected) (hU : IsMetamourCut G U) (hdisc : ¬(G.induce U).Connected)
    (C₁ : (G.induce U).ConnectedComponent) :
    ∃ CM : (metamourGraph G).ConnectedComponent, Subtype.val '' C₁.supp ⊆ CM.supp := by
  obtain ⟨w, hsub⟩ := exists_common_metamour_of_isMetamourCut hconn hU hdisc C₁
  exact ⟨(metamourGraph G).connectedComponentMk w, fun u hu ↦
    ((metamourGraph G).connectedComponentMk w |>.mem_supp_iff u).mpr
      (ConnectedComponent.eq.mpr (hsub hu).symm.reachable)⟩

/-- On a finite connected graph `G` with `maxMetamourDegree G ≤ k`, if `G.induce U` is
disconnected for a metamour-respecting cut `U`, then every connected component of `G.induce U`
has at most `k` vertices and lies in a single connected component of `metamourGraph G`. -/
theorem card_supp_le_and_subset_component_of_isMetamourCut [Fintype V] {G : SimpleGraph V}
    {U : Set V} {k : ℕ} (hconn : G.Connected) (hmax : maxMetamourDegree G ≤ k)
    (hU : IsMetamourCut G U) (hdisc : ¬(G.induce U).Connected)
    (C₁ : (G.induce U).ConnectedComponent) :
    Nat.card C₁.supp ≤ k ∧
      ∃ CM : (metamourGraph G).ConnectedComponent, Subtype.val '' C₁.supp ⊆ CM.supp := by
  refine ⟨?_, exists_component_metamourGraph_subset_of_isMetamourCut hconn hU hdisc C₁⟩
  obtain ⟨w, hsub⟩ := exists_common_metamour_of_isMetamourCut hconn hU hdisc C₁
  calc Nat.card C₁.supp
    _ = (Subtype.val '' C₁.supp).ncard := by
      rw [Nat.card_coe_set_eq, Set.ncard_image_of_injective _ Subtype.val_injective]
    _ ≤ ((metamourGraph G).neighborSet w).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = metamourDegree G w := (metamourDegree_def G w).symm
    _ ≤ maxMetamourDegree G := metamourDegree_le_maxMetamourDegree G w
    _ ≤ k := hmax

private lemma induce_reachable_of_subwalk_mem {G : SimpleGraph V} {S : Set V} {a b : V}
    (q : G.Walk a b) {i : ℕ} :
    ∀ {d : ℕ} (_ : i + d ≤ q.length) (hmem : ∀ r ≤ d, q.getVert (i + r) ∈ S),
      (G.induce S).Reachable ⟨q.getVert i, hmem 0 (Nat.zero_le _)⟩
        ⟨q.getVert (i + d), hmem d le_rfl⟩
  | 0, _, _ => Reachable.refl _
  | d + 1, hd, hmem => by
    have hprev := induce_reachable_of_subwalk_mem q (d := d) (by omega)
      (fun r hr ↦ hmem r (by omega))
    have hadj : G.Adj (q.getVert (i + d)) (q.getVert (i + (d + 1))) := by
      simpa [Nat.add_assoc] using q.adj_getVert_succ (i := i + d) (by omega)
    exact hprev.trans (induce_adj.mpr hadj).reachable

private lemma mem_of_shortest_walk_adj_same {G : SimpleGraph V} {S : Set V}
    (hcl : ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, (metamourGraph G).Reachable u v → v ∈ S)
    {a b : V} (q : G.Walk a b) (hq : q.length = G.dist a b) {i : ℕ} (hi : i < q.length)
    (hi0 : q.getVert i ∈ S) (hi1 : q.getVert (i + 1) ∈ S) :
    ∀ m, i ≤ m → m ≤ q.length → q.getVert m ∈ S := by
  suffices ∀ d : ℕ, ∀ r ≤ d, i + r ≤ q.length → q.getVert (i + r) ∈ S by
    intro m him hmq
    simpa [Nat.add_sub_of_le him] using this (m - i) (m - i) le_rfl (by omega)
  intro d
  induction d with
  | zero =>
    intro r hr _; obtain rfl : r = 0 := by omega
    simpa using hi0
  | succ d ih =>
    rcases d with _ | d
    · intro r hr _
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · simpa using hi0
      · exact hi1
    · intro r hr hle
      by_cases hrd : r ≤ d + 1
      · exact ih r hrd hle
      · obtain rfl : r = d + 2 := by omega
        by_contra hnot
        have hmem_prev : ∀ s ≤ d + 1, q.getVert (i + s) ∈ S := fun s hs ↦ ih s hs (by omega)
        have hreach :=
          induce_reachable_of_subwalk_mem q (i := i) (d := d + 1) (by omega) hmem_prev
        have hadj_step : G.Adj (q.getVert (i + (d + 1))) (q.getVert (i + (d + 2))) := by
          simpa [Nat.add_assoc] using q.adj_getVert_succ (i := i + (d + 1)) (by omega)
        have hshort : G.Adj (q.getVert i) (q.getVert (i + (d + 2))) :=
          adj_of_closed_metamour_left hcl hnot hreach.symm hadj_step
        let w₁ : G.Walk a (q.getVert i) := (q.take i).copy rfl rfl
        let w₂ : G.Walk (q.getVert (i + (d + 2))) b := q.drop (i + (d + 2))
        let w : G.Walk a b := w₁.append (Walk.cons hshort w₂)
        have hw_lt : w.length < q.length := by
          simp [w, w₁, w₂, Nat.min_eq_left (by omega : i ≤ q.length)]; omega
        have hdist_le : G.dist a b ≤ w.length := G.dist_le w
        omega

/-- Across a metamour-respecting cut `U`, every shortest walk in `G` between two vertices
`v₁, v₂ ∈ U` lying in different connected components of `G.induce U` alternates between `U` and
`Uᶜ`. -/
theorem shortest_walk_alternating_of_isMetamourCut {G : SimpleGraph V} {U : Set V}
    (hU : IsMetamourCut G U) {v₁ v₂ : V} (hv₁ : v₁ ∈ U) (hv₂ : v₂ ∈ U)
    (hdiff : ¬(G.induce U).Reachable ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩)
    (p : G.Walk v₁ v₂) (hp : p.length = G.dist v₁ v₂) :
    ∀ i < p.length, p.getVert i ∈ U ↔ p.getVert (i + 1) ∉ U := by
  have hclU := (isMetamourCut_iff.mp hU).2.2
  have hclUc := (isMetamourCut_iff.mp hU.compl).2.2
  intro i hi
  refine ⟨fun hi0 hi1 ↦ ?_, fun hni1 ↦ by_contra fun hni0 ↦ ?_⟩
  · have hfwd := mem_of_shortest_walk_adj_same hclU p hp hi hi0 hi1
    have hrev_len : p.reverse.length = G.dist v₂ v₁ := by rw [Walk.length_reverse, hp, dist_comm]
    let j := p.length - 1 - i
    have hj : j < p.reverse.length := by rw [Walk.length_reverse]; omega
    have hj0 : p.reverse.getVert j ∈ U := by
      rw [Walk.getVert_reverse]; convert hi1 using 2; omega
    have hj1 : p.reverse.getVert (j + 1) ∈ U := by
      rw [Walk.getVert_reverse]; convert hi0 using 2; omega
    have hbwd := mem_of_shortest_walk_adj_same hclU p.reverse hrev_len hj hj0 hj1
    have hall : ∀ m ≤ p.length, p.getVert m ∈ U := fun m hm ↦ by
      by_cases hmi : i ≤ m
      · exact hfwd m hmi hm
      · have hrm := hbwd (p.length - m) (by omega) (by rw [Walk.length_reverse]; omega)
        rw [Walk.getVert_reverse] at hrm; convert hrm using 2; omega
    have hreach := induce_reachable_of_subwalk_mem p (i := 0) (d := p.length) (by simp)
      (fun r hr ↦ by simpa using hall r hr)
    apply hdiff; convert hreach using 1 <;> ext <;> simp
  · have hlast := mem_of_shortest_walk_adj_same (S := Uᶜ) hclUc p hp hi hni0 hni1
      p.length (by omega) le_rfl
    rw [Walk.getVert_length] at hlast
    exact hlast hv₂

/-- On a finite connected graph `G` with disconnected `metamourGraph G`, if every
metamour-respecting cut `U` induces a disconnected subgraph `G.induce U`, then `metamourGraph G`
has exactly two connected components. -/
theorem card_connectedComponent_metamourGraph_eq_two [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hM : ¬(metamourGraph G).Connected)
    (hcut : ∀ U : Set V, IsMetamourCut G U → ¬(G.induce U).Connected) :
    Nat.card (metamourGraph G).ConnectedComponent = 2 := by
  classical
  have : Nonempty V := hconn.nonempty
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (metamourGraph G).ConnectedComponent := Fintype.ofFinite _
  have hnt := nontrivial_connectedComponent_of_not_connected hM
  have hge2 : 2 ≤ Nat.card (metamourGraph G).ConnectedComponent :=
    Nat.succ_le_of_lt Finite.one_lt_card
  by_contra hne2
  have hge3 : 3 ≤ Fintype.card (metamourGraph G).ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card]; omega
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let C₀ := (metamourGraph G).connectedComponentMk v₀
  have herase : 1 < (Finset.univ.erase C₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ C₀), Finset.card_univ]; omega
  obtain ⟨C₁, C₂, hC₁, hC₂, hC₁₂⟩ := Finset.one_lt_card_iff.mp herase
  have hC₁₀ : C₁ ≠ C₀ := (Finset.mem_erase.mp hC₁).1
  have hC₂₀ : C₂ ≠ C₀ := (Finset.mem_erase.mp hC₂).1
  let U : Set V := (C₀.supp)ᶜ
  have hU : IsMetamourCut G U := (isMetamourCut_connectedComponent_supp hM C₀).compl
  obtain ⟨v₁, hv₁C⟩ := C₁.nonempty_supp
  obtain ⟨v₂, hv₂C⟩ := C₂.nonempty_supp
  have hv₁ : v₁ ∈ U := fun hv₀' ↦ hC₁₀ (((C₁.mem_supp_iff v₁).mp hv₁C).symm.trans
    ((C₀.mem_supp_iff v₁).mp hv₀'))
  have hv₂ : v₂ ∈ U := fun hv₀' ↦ hC₂₀ (((C₂.mem_supp_iff v₂).mp hv₂C).symm.trans
    ((C₀.mem_supp_iff v₂).mp hv₀'))
  have hnot_M : ¬(metamourGraph G).Reachable v₁ v₂ := fun hr ↦
    hC₁₂ (((C₁.mem_supp_iff v₁).mp hv₁C).symm.trans
      ((ConnectedComponent.eq.mpr hr).trans ((C₂.mem_supp_iff v₂).mp hv₂C)))
  have hsub_M := exists_component_metamourGraph_subset_of_isMetamourCut hconn hU (hcut U hU)
  have hreach_M_of_U : ∀ {a b : V} (ha : a ∈ U) (hb : b ∈ U),
      (G.induce U).Reachable ⟨a, ha⟩ ⟨b, hb⟩ → (metamourGraph G).Reachable a b := by
    intro a b ha hb hr
    let C' := (G.induce U).connectedComponentMk ⟨a, ha⟩
    obtain ⟨CM, hCM⟩ := hsub_M C'
    have haM : a ∈ CM.supp := hCM ⟨⟨a, ha⟩, (C'.mem_supp_iff _).mpr rfl, rfl⟩
    have hbM : b ∈ CM.supp :=
      hCM ⟨⟨b, hb⟩, (C'.mem_supp_iff _).mpr (ConnectedComponent.eq.mpr hr.symm), rfl⟩
    exact ConnectedComponent.eq.mp
      (((CM.mem_supp_iff a).mp haM).trans ((CM.mem_supp_iff b).mp hbM).symm)
  have hdiff : ¬(G.induce U).Reachable ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ :=
    fun hr ↦ hnot_M (hreach_M_of_U hv₁ hv₂ hr)
  obtain ⟨p, hp⟩ := (hconn v₁ v₂).exists_walk_length_eq_dist
  have halt := shortest_walk_alternating_of_isMetamourCut hU hv₁ hv₂ hdiff p hp
  have heven_mem : ∀ m ≤ p.length, (p.getVert m ∈ U ↔ Even m) := by
    intro m; induction m with
    | zero => intro _; simp [hv₁]
    | succ m ih =>
      intro hm
      have halt_m := halt m (by omega)
      have ihm := ih (by omega)
      rw [Nat.even_add_one]
      exact ⟨fun h hev ↦ (halt_m.mp (ihm.mpr hev)) h,
        fun hnev ↦ by_contra fun hnU ↦ hnev (ihm.mp (halt_m.mpr hnU))⟩
  obtain ⟨r, hr_len⟩ : Even p.length :=
    (heven_mem p.length le_rfl).mp (by rw [Walk.getVert_length]; exact hv₂)
  have hreach_step : ∀ s ≤ r, (metamourGraph G).Reachable v₁ (p.getVert (s + s)) := by
    intro s; induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      let x := p.getVert (s + s)
      let y := p.getVert (s + s + 1)
      let z := p.getVert ((s + 1) + (s + 1))
      have hx : x ∈ U := (heven_mem (s + s) (by omega)).mpr ⟨s, rfl⟩
      have hz : z ∈ U := (heven_mem ((s + 1) + (s + 1)) (by omega)).mpr ⟨s + 1, rfl⟩
      have hxy : G.Adj x y := p.adj_getVert_succ (i := s + s) (by omega)
      have hyz : G.Adj y z := by
        have hidx : s + s + 1 + 1 = (s + 1) + (s + 1) := by omega
        simpa [y, z, hidx] using p.adj_getVert_succ (i := s + s + 1) (by omega)
      have hxz_M : (metamourGraph G).Reachable x z := by
        by_cases hrz : (G.induce U).Reachable ⟨x, hx⟩ ⟨z, hz⟩
        · exact hreach_M_of_U hx hz hrz
        · have hne_xz : x ≠ z := fun heq ↦ by
            have hsub_eq : (⟨x, hx⟩ : ↥U) = ⟨z, hz⟩ := Subtype.ext heq
            exact hrz (hsub_eq ▸ Reachable.refl _)
          have hnadj_xz : ¬G.Adj x z := fun hadj ↦ hrz (induce_adj.mpr hadj).reachable
          exact (metamourGraph_adj.mpr
            (isMetamour_iff.mpr ⟨hne_xz, hnadj_xz, y, hxy, hyz⟩)).reachable
      exact (ih (by omega)).trans hxz_M
  have hfinal := hreach_step r le_rfl
  rw [← hr_len, Walk.getVert_length] at hfinal
  exact hnot_M hfinal

/-- Equivalence between the two-component single-component-disconnected condition and the
all-metamour-cuts-disconnected condition on a finite connected graph. -/
theorem two_components_and_forall_not_connected_iff_forall_isMetamourCut [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    (Nat.card (metamourGraph G).ConnectedComponent = 2 ∧
      ∀ C : (metamourGraph G).ConnectedComponent, ¬(G.induce C.supp).Connected) ↔
      (¬(metamourGraph G).Connected ∧
        ∀ U : Set V, IsMetamourCut G U → ¬(G.induce U).Connected) := by
  refine ⟨fun ⟨h2, hdisc⟩ ↦ ?_, fun ⟨hM, hcut⟩ ↦
    ⟨card_connectedComponent_metamourGraph_eq_two hconn hM hcut,
      fun C ↦ hcut C.supp (isMetamourCut_connectedComponent_supp hM C)⟩⟩
  classical
  have := nontrivial_connectedComponent_of_two_le_card (M := metamourGraph G) (by omega)
  refine ⟨not_connected_of_nontrivial_connectedComponent, fun U hU ↦ ?_⟩
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (metamourGraph G).ConnectedComponent := Fintype.ofFinite _
  obtain ⟨u₀, hu₀⟩ := (isMetamourCut_iff.mp hU).1
  obtain ⟨v₀, hv₀⟩ := (isMetamourCut_iff.mp hU).2.1
  let C₀ := (metamourGraph G).connectedComponentMk u₀
  let C₁ := (metamourGraph G).connectedComponentMk v₀
  have hC₀_sub : C₀.supp ⊆ U := fun x hx ↦
    (isMetamourCut_iff.mp hU).2.2 hu₀ (ConnectedComponent.eq.mp ((C₀.mem_supp_iff x).mp hx).symm)
  have hC₁_sub : C₁.supp ⊆ Uᶜ := fun x hx ↦
    (isMetamourCut_iff.mp hU.compl).2.2 hv₀
      (ConnectedComponent.eq.mp ((C₁.mem_supp_iff x).mp hx).symm)
  have hne : C₀ ≠ C₁ := fun heq ↦ hv₀ (hC₀_sub (heq ▸ (C₁.mem_supp_iff v₀).mpr rfl))
  have huniv : ({C₀, C₁} : Finset (metamourGraph G).ConnectedComponent) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne, ← Nat.card_eq_fintype_card, h2]
  have hU_eq : U = C₀.supp := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) hC₀_sub
    have hmem : (metamourGraph G).connectedComponentMk x ∈ ({C₀, C₁} : Finset _) :=
      huniv.symm ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hmem with heq | hmem₁
    · exact (C₀.mem_supp_iff x).mpr heq
    · exact False.elim (hC₁_sub ((C₁.mem_supp_iff x).mpr (Finset.mem_singleton.mp hmem₁)) hx)
  rw [hU_eq]; exact hdisc C₀

/-! #### Component-Cut Graph $G^M$ Structural Properties -/

private lemma reachable_metamourGraph_of_reachable_componentCutGraph {G : SimpleGraph V}
    {u v : V} (hr : (componentCutGraph G).Reachable u v) :
    (metamourGraph G).Reachable u v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (componentCutGraph_adj.mp hadj).2.trans ih

/-- On any connected component `CM` of `metamourGraph G`, `componentCutGraph G` and `G` induce the
same subgraph. -/
theorem componentCutGraph_induce_component_supp (G : SimpleGraph V)
    (CM : (metamourGraph G).ConnectedComponent) :
    (componentCutGraph G).induce CM.supp = G.induce CM.supp := by
  ext x y
  simp only [induce_adj, componentCutGraph_adj, and_iff_left_iff_imp]
  exact fun _ ↦ ConnectedComponent.eq.mp
    (((CM.mem_supp_iff x.1).mp x.2).trans ((CM.mem_supp_iff y.1).mp y.2).symm)

/-- Every connected component of `componentCutGraph G` is contained in a connected component of
`metamourGraph G`. -/
theorem exists_metamourComponent_supp_subset (G : SimpleGraph V)
    (C : (componentCutGraph G).ConnectedComponent) :
    ∃ CM : (metamourGraph G).ConnectedComponent, C.supp ⊆ CM.supp := by
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  let CM := (metamourGraph G).connectedComponentMk x₀
  refine ⟨CM, fun x hx ↦ ?_⟩
  have hr : (componentCutGraph G).Reachable x₀ x :=
    ConnectedComponent.eq.mp (((C.mem_supp_iff x₀).mp hx₀).trans ((C.mem_supp_iff x).mp hx).symm)
  exact (CM.mem_supp_iff x).mpr
    (ConnectedComponent.eq.mpr (reachable_metamourGraph_of_reachable_componentCutGraph hr).symm)

/-- On every connected component `C` of `componentCutGraph G`, `componentCutGraph G` and `G`
induce the same subgraph. -/
theorem componentCutGraph_induce_supp_eq (G : SimpleGraph V)
    (C : (componentCutGraph G).ConnectedComponent) :
    (componentCutGraph G).induce C.supp = G.induce C.supp := by
  obtain ⟨CM, hsub⟩ := exists_metamourComponent_supp_subset G C
  ext x y
  simp only [induce_adj, componentCutGraph_adj, and_iff_left_iff_imp]
  exact fun _ ↦ ConnectedComponent.eq.mp (((CM.mem_supp_iff x.1).mp (hsub x.2)).trans
    ((CM.mem_supp_iff y.1).mp (hsub y.2)).symm)

private lemma exists_induce_set_component_eq_supp {G : SimpleGraph V}
    (C : (componentCutGraph G).ConnectedComponent) {S : Set V}
    (hsub : C.supp ⊆ S)
    (hcl : ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, (metamourGraph G).Reachable u v → v ∈ S)
    (hpair : ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → (metamourGraph G).Reachable u v) :
    ∃ C' : (G.induce S).ConnectedComponent, C.supp = Subtype.val '' C'.supp := by
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  let C' := (G.induce S).connectedComponentMk ⟨x₀, hsub hx₀⟩
  have hiff : ∀ (x y : S),
      (componentCutGraph G).Reachable x.1 y.1 ↔ (G.induce S).Reachable x y := by
    intro x y
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · obtain ⟨p⟩ := hr
      suffices ∀ {a b : V} (q : (componentCutGraph G).Walk a b) (ha : a ∈ S) (hb : b ∈ S),
          (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from this p x.2 y.2
      intro a b q ha hb
      induction q with
      | nil => exact Reachable.refl _
      | @cons a d _ had _ ih =>
        have hd : d ∈ S := hcl ha (componentCutGraph_adj.mp had).2
        exact (induce_adj.mpr (componentCutGraph_adj.mp had).1).reachable.trans (ih hd hb)
    · obtain ⟨p⟩ := hr
      induction p with
      | nil => exact Reachable.refl _
      | @cons a d _ had _ ih =>
        exact ((componentCutGraph_adj (G := G)).mpr ⟨had, hpair a.2 d.2⟩).reachable.trans ih
  refine ⟨C', Set.Subset.antisymm (fun x hx ↦ ?_) ?_⟩
  · have hr : (componentCutGraph G).Reachable x₀ x := ConnectedComponent.eq.mp
      (((C.mem_supp_iff x₀).mp hx₀).trans ((C.mem_supp_iff x).mp hx).symm)
    have hr' := (hiff ⟨x₀, hsub hx₀⟩ ⟨x, hsub hx⟩).mp hr
    exact ⟨⟨x, hsub hx⟩, (C'.mem_supp_iff _).mpr (ConnectedComponent.eq.mpr hr'.symm), rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hr' : (G.induce S).Reachable ⟨x₀, hsub hx₀⟩ y :=
      ConnectedComponent.eq.mp ((C'.mem_supp_iff y).mp hy).symm
    have hr := (hiff ⟨x₀, hsub hx₀⟩ y).mpr hr'
    exact (C.mem_supp_iff y.1).mpr ((ConnectedComponent.eq.mpr hr.symm).trans
      ((C.mem_supp_iff x₀).mp hx₀))

private lemma exists_induce_component_eq_supp {G : SimpleGraph V}
    (C : (componentCutGraph G).ConnectedComponent) :
    ∃ (CM : (metamourGraph G).ConnectedComponent)
      (C' : (G.induce CM.supp).ConnectedComponent),
      C.supp = Subtype.val '' C'.supp := by
  obtain ⟨CM, hsub⟩ := exists_metamourComponent_supp_subset G C
  obtain ⟨C', hsupp⟩ := exists_induce_set_component_eq_supp C hsub
    (fun u hu v hr ↦ (CM.mem_supp_iff v).mpr
      ((ConnectedComponent.eq.mpr hr.symm).trans ((CM.mem_supp_iff u).mp hu)))
    (fun u hu v hv ↦ ConnectedComponent.eq.mp
      (((CM.mem_supp_iff u).mp hu).trans ((CM.mem_supp_iff v).mp hv).symm))
  exact ⟨CM, C', hsupp⟩

private lemma ne_metamourComponent_of_ne_of_setAdj {G : SimpleGraph V}
    {C₁ C₂ : (componentCutGraph G).ConnectedComponent} (hne : C₁ ≠ C₂)
    (hadj : SetAdj G C₁.supp C₂.supp) {CM₁ CM₂ : (metamourGraph G).ConnectedComponent}
    (h₁ : C₁.supp ⊆ CM₁.supp) (h₂ : C₂.supp ⊆ CM₂.supp) : CM₁ ≠ CM₂ := by
  rintro rfl
  obtain ⟨u, hu, v, hv, huv⟩ := setAdj_iff.mp hadj
  have hrM : (metamourGraph G).Reachable u v := ConnectedComponent.eq.mp
    (((CM₁.mem_supp_iff u).mp (h₁ hu)).trans ((CM₁.mem_supp_iff v).mp (h₂ hv)).symm)
  exact hne (((C₁.mem_supp_iff u).mp hu).symm.trans
    ((ConnectedComponent.eq.mpr (componentCutGraph_adj.mpr ⟨huv, hrM⟩).reachable).trans
      ((C₂.mem_supp_iff v).mp hv)))

/-- When `G` is a finite connected graph with `maxMetamourDegree G ≤ k`, disconnected
`metamourGraph G`, and every metamour-respecting cut inducing a disconnected subgraph, every
connected component of `componentCutGraph G` has at most `k` vertices. -/
theorem componentCutGraph_card_supp_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hconn : G.Connected) (hmax : maxMetamourDegree G ≤ k)
    (hM : ¬(metamourGraph G).Connected)
    (hcut : ∀ U : Set V, IsMetamourCut G U → ¬(G.induce U).Connected)
    (C : (componentCutGraph G).ConnectedComponent) :
    Nat.card C.supp ≤ k := by
  obtain ⟨CM, C', hsupp⟩ := exists_induce_component_eq_supp C
  have hU := isMetamourCut_connectedComponent_supp hM CM
  have hle := (card_supp_le_and_subset_component_of_isMetamourCut hconn hmax hU
    (hcut CM.supp hU) C').1
  rwa [Nat.card_coe_set_eq, hsupp, Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Nat.card_coe_set_eq]

/-- For every connected graph `G` with disconnected `metamourGraph G`, each connected component
`C` of `componentCutGraph G` satisfies
`((componentCutGraph G).induce C.supp)ᶜ = (metamourGraph G).induce C.supp`. -/
theorem compl_componentCutGraph_induce_supp {G : SimpleGraph V} (hconn : G.Connected)
    (hM : ¬(metamourGraph G).Connected) (C : (componentCutGraph G).ConnectedComponent) :
    ((componentCutGraph G).induce C.supp)ᶜ = (metamourGraph G).induce C.supp := by
  rw [componentCutGraph_induce_supp_eq]
  obtain ⟨CM, C', hsupp⟩ := exists_induce_component_eq_supp C
  have hU := isMetamourCut_connectedComponent_supp hM CM
  obtain ⟨Cy, hadj⟩ := exists_setAdj_across_partition hconn (A := CM.supp) (B := (CM.supp)ᶜ)
    (fun _ ↦ not_not.symm) (isMetamourCut_iff.mp hU).2.1 C'
  have hcomp := isCompleteBetween_of_isMetamourCut_of_setAdj hU C' Cy hadj
  obtain ⟨z, hz⟩ := Cy.nonempty_supp
  ext x y
  rw [compl_adj, induce_adj, induce_adj, metamourGraph_adj]
  simp only [ne_eq, Subtype.ext_iff]
  refine ⟨fun ⟨hne, hnadj⟩ ↦ isMetamour_iff.mpr ⟨hne, hnadj, z.1,
    hcomp (hsupp ▸ x.2) ⟨z, hz, rfl⟩, (hcomp (hsupp ▸ y.2) ⟨z, hz, rfl⟩).symm⟩,
    fun hm ↦ ⟨hm.ne, hm.not_adj⟩⟩

/-- On a finite connected `k`-metamour-regular graph `G` with disconnected `metamourGraph G`,
every connected component of `componentCutGraph G` induces a regular graph. -/
theorem componentCutGraph_induce_isRegular [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.Connected) (hM : ¬(metamourGraph G).Connected) (hreg : IsMetamourRegular G k)
    (C : (componentCutGraph G).ConnectedComponent) :
    ∃ r : ℕ, ((componentCutGraph G).induce C.supp).IsRegularOfDegree r := by
  obtain ⟨CM, C', hsupp⟩ := exists_induce_component_eq_supp C
  have hU := isMetamourCut_connectedComponent_supp hM CM
  let Sout : Set V := {w : V | w ∉ C.supp ∧ ∃ x ∈ C.supp, IsMetamour G x w}
  have hout_eq : ∀ x ∈ C.supp, {w : V | w ∉ C.supp ∧ IsMetamour G x w} = Sout := by
    intro x hx; ext w; dsimp [Sout]
    refine ⟨fun ⟨hw, hxw⟩ ↦ ⟨hw, x, hx, hxw⟩, fun ⟨hw, x₀, hx₀, hx₀w⟩ ↦ ⟨hw, ?_⟩⟩
    obtain ⟨u₀, hu₀, rfl⟩ : x₀ ∈ Subtype.val '' C'.supp := hsupp ▸ hx₀
    obtain ⟨u, hu, rfl⟩ : x ∈ Subtype.val '' C'.supp := hsupp ▸ hx
    have hwCM : w ∈ CM.supp := (isMetamourCut_iff.mp hU).2.2 u₀.2
      (metamourGraph_adj.mpr hx₀w).reachable
    let C'' := (G.induce CM.supp).connectedComponentMk ⟨w, hwCM⟩
    have hne : C'' ≠ C' := fun heq ↦ hw (hsupp ▸ ⟨⟨w, hwCM⟩, (C'.mem_supp_iff _).mpr heq, rfl⟩)
    obtain ⟨_, _, y, huy, hyw⟩ := isMetamour_iff.mp hx₀w
    have hy_notCM : y ∉ CM.supp := fun hyCM ↦ by
      have hwy : (G.induce CM.supp).Adj ⟨w, hwCM⟩ ⟨y, hyCM⟩ := hyw.symm
      have hyu : (G.induce CM.supp).Adj ⟨y, hyCM⟩ u₀ := huy.symm
      exact hne ((ConnectedComponent.eq.mpr (hwy.reachable.trans hyu.reachable)).trans
        ((C'.mem_supp_iff u₀).mp hu₀))
    let Cy := (G.induce (CM.supp)ᶜ).connectedComponentMk ⟨y, hy_notCM⟩
    have hadj₁ : SetAdj G (Subtype.val '' C'.supp) (Subtype.val '' Cy.supp) :=
      setAdj_iff.mpr ⟨u₀.1, ⟨u₀, hu₀, rfl⟩, y, ⟨⟨y, hy_notCM⟩, (Cy.mem_supp_iff _).mpr rfl, rfl⟩,
        huy⟩
    have hadj₂ : SetAdj G (Subtype.val '' C''.supp) (Subtype.val '' Cy.supp) :=
      setAdj_iff.mpr ⟨w, ⟨⟨w, hwCM⟩, (C''.mem_supp_iff _).mpr rfl, rfl⟩, y,
        ⟨⟨y, hy_notCM⟩, (Cy.mem_supp_iff _).mpr rfl, rfl⟩, hyw.symm⟩
    exact isMetamour_of_isMetamourCut_of_setAdj_both_left hU hne.symm hadj₁ hadj₂
      u.1 ⟨u, hu, rfl⟩ w ⟨⟨w, hwCM⟩, (C''.mem_supp_iff _).mpr rfl, rfl⟩
  have hcompl_reg :
      (((componentCutGraph G).induce C.supp)ᶜ).IsRegularOfDegree (k - Sout.ncard) := by
    intro x
    have hpart : (metamourGraph G).neighborSet x.1 =
        (Subtype.val '' (((metamourGraph G).induce C.supp).neighborSet x)) ∪ Sout := by
      rw [← hout_eq x.1 x.2]; ext w
      simp only [mem_neighborSet, metamourGraph_adj, Set.mem_union, Set.mem_image, induce_adj,
        Set.mem_ofPred]
      by_cases hw : w ∈ C.supp
      · exact ⟨fun h ↦ Or.inl ⟨⟨w, hw⟩, h, rfl⟩,
          fun h ↦ h.elim (by rintro ⟨y, hy, rfl⟩; exact hy) (fun h' ↦ False.elim (h'.1 hw))⟩
      · exact ⟨fun h ↦ Or.inr ⟨hw, h⟩,
          fun h ↦ h.elim (by rintro ⟨y, _, rfl⟩; exact False.elim (hw y.2)) And.right⟩
    have hdisj : Disjoint
        (Subtype.val '' (((metamourGraph G).induce C.supp).neighborSet x)) Sout :=
      Set.disjoint_left.mpr (by rintro _ ⟨y, _, rfl⟩ hy; exact hy.1 y.2)
    have hdeg_sum : k = (((componentCutGraph G).induce C.supp)ᶜ).degree x + Sout.ncard := by
      have hk := (hreg.metamourDegree_eq x.1).symm
      rw [metamourDegree_def, hpart,
        Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ Subtype.val_injective, ncard_neighborSet] at hk
      have hce : (((componentCutGraph G).induce C.supp)ᶜ).degree x =
          ((metamourGraph G).induce C.supp).degree x := by
        rw [← ncard_neighborSet, ← ncard_neighborSet,
          compl_componentCutGraph_induce_supp hconn hM C]
      omega
    omega
  refine ⟨Fintype.card C.supp - 1 - (k - Sout.ncard), fun x ↦ ?_⟩
  have hx := hcompl_reg.compl x
  rwa [← ncard_neighborSet, compl_compl, ncard_neighborSet] at hx

private lemma eq_compl_supp_of_card_two [Finite V] {G : SimpleGraph V}
    (h2 : Nat.card (metamourGraph G).ConnectedComponent = 2)
    {CM₁ CM₂ : (metamourGraph G).ConnectedComponent} (hne : CM₁ ≠ CM₂) :
    CM₂.supp = (CM₁.supp)ᶜ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (metamourGraph G).ConnectedComponent := Fintype.ofFinite _
  have huniv : ({CM₁, CM₂} : Finset (metamourGraph G).ConnectedComponent) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne, ← Nat.card_eq_fintype_card, h2]
  ext x; simp only [Set.mem_compl_iff]
  refine ⟨fun hx₂ hx₁ ↦ hne (((CM₁.mem_supp_iff x).mp hx₁).symm.trans
    ((CM₂.mem_supp_iff x).mp hx₂)), fun hnx₁ ↦ ?_⟩
  have hmem : (metamourGraph G).connectedComponentMk x ∈ ({CM₁, CM₂} : Finset _) :=
    huniv.symm ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp hmem with heq₁ | hmem₂
  · exact False.elim (hnx₁ ((CM₁.mem_supp_iff x).mpr heq₁))
  · exact (CM₂.mem_supp_iff x).mpr (Finset.mem_singleton.mp hmem₂)

/-- When `metamourGraph G` has two connected components on a finite graph `G`, any two distinct
connected components of `componentCutGraph G` that are adjacent in `G` are completely adjacent in
`G`. -/
theorem componentCutGraph_isCompleteBetween_of_setAdj [Finite V] {G : SimpleGraph V}
    (h2 : Nat.card (metamourGraph G).ConnectedComponent = 2)
    {C₁ C₂ : (componentCutGraph G).ConnectedComponent} (hne : C₁ ≠ C₂)
    (hadj : SetAdj G C₁.supp C₂.supp) :
    G.IsCompleteBetween C₁.supp C₂.supp := by
  obtain ⟨CM₁, C₁', hsupp₁⟩ := exists_induce_component_eq_supp C₁
  obtain ⟨CM₂, hsub₂⟩ := exists_metamourComponent_supp_subset G C₂
  have hsub₁ : C₁.supp ⊆ CM₁.supp := by rw [hsupp₁]; rintro _ ⟨x, _, rfl⟩; exact x.2
  have hneM : CM₁ ≠ CM₂ := ne_metamourComponent_of_ne_of_setAdj hne hadj hsub₁ hsub₂
  have : Nontrivial (metamourGraph G).ConnectedComponent := ⟨⟨CM₁, CM₂, hneM⟩⟩
  have hU := isMetamourCut_connectedComponent_supp not_connected_of_nontrivial_connectedComponent
    CM₁
  have hCM₂_eq : CM₂.supp = (CM₁.supp)ᶜ := eq_compl_supp_of_card_two h2 hneM
  obtain ⟨C₂'', hsupp₂''⟩ := exists_induce_set_component_eq_supp C₂ (hCM₂_eq ▸ hsub₂)
    (isMetamourCut_iff.mp hU.compl).2.2
    (fun u hu v hv ↦ ConnectedComponent.eq.mp
      (((CM₂.mem_supp_iff u).mp (hCM₂_eq.symm ▸ hu)).trans
        ((CM₂.mem_supp_iff v).mp (hCM₂_eq.symm ▸ hv)).symm))
  rw [hsupp₁, hsupp₂''] at hadj ⊢
  exact isCompleteBetween_of_isMetamourCut_of_setAdj hU C₁' C₂'' hadj

/-- If two distinct, non-`G`-adjacent connected components `C₁, C₂` of `componentCutGraph G`
contain vertices sharing a common neighbor in `G` (with disconnected `metamourGraph G`), then
every vertex of `C₁` is a metamour of every vertex of `C₂`. -/
theorem componentCutGraph_isMetamour_of_common_neighbor {G : SimpleGraph V}
    (hM : ¬(metamourGraph G).Connected) {C₁ C₂ : (componentCutGraph G).ConnectedComponent}
    (hne : C₁ ≠ C₂) (hnadj : ¬SetAdj G C₁.supp C₂.supp)
    (hcom : ∃ u ∈ C₁.supp, ∃ v ∈ C₂.supp, ∃ w : V, G.Adj u w ∧ G.Adj w v) :
    ∀ x ∈ C₁.supp, ∀ y ∈ C₂.supp, IsMetamour G x y := by
  obtain ⟨u, hu, v, hv, w, huw, hwv⟩ := hcom
  have huv_ne : u ≠ v := fun heq ↦ hne (((C₁.mem_supp_iff u).mp hu).symm.trans
    (heq ▸ (C₂.mem_supp_iff v).mp hv))
  have huv_mm : IsMetamour G u v :=
    isMetamour_iff.mpr ⟨huv_ne, not_setAdj_iff.mp hnadj u hu v hv, w, huw, hwv⟩
  obtain ⟨CM, C₁', hsupp₁⟩ := exists_induce_component_eq_supp C₁
  obtain ⟨CM₂, C₂', hsupp₂⟩ := exists_induce_component_eq_supp C₂
  have huM : u ∈ CM.supp := by rw [hsupp₁] at hu; obtain ⟨a, _, rfl⟩ := hu; exact a.2
  have hvM₂ : v ∈ CM₂.supp := by rw [hsupp₂] at hv; obtain ⟨b, _, rfl⟩ := hv; exact b.2
  have hvM : v ∈ CM.supp := (CM.mem_supp_iff v).mpr
    ((ConnectedComponent.eq.mpr (metamourGraph_adj.mpr huv_mm).symm.reachable).trans
      ((CM.mem_supp_iff u).mp huM))
  have hCM_eq : CM = CM₂ := ((CM.mem_supp_iff v).mp hvM).symm.trans ((CM₂.mem_supp_iff v).mp hvM₂)
  cases hCM_eq
  have hw_notM : w ∉ CM.supp := fun hwM ↦ by
    have hr₁ : (metamourGraph G).Reachable u w := ConnectedComponent.eq.mp
      (((CM.mem_supp_iff u).mp huM).trans ((CM.mem_supp_iff w).mp hwM).symm)
    have hr₂ : (metamourGraph G).Reachable w v := ConnectedComponent.eq.mp
      (((CM.mem_supp_iff w).mp hwM).trans ((CM.mem_supp_iff v).mp hvM).symm)
    have hrc : (componentCutGraph G).Reachable u v :=
      (componentCutGraph_adj.mpr ⟨huw, hr₁⟩).reachable.trans
        (componentCutGraph_adj.mpr ⟨hwv, hr₂⟩).reachable
    exact hne (((C₁.mem_supp_iff u).mp hu).symm.trans
      ((ConnectedComponent.eq.mpr hrc).trans ((C₂.mem_supp_iff v).mp hv)))
  have hU := isMetamourCut_connectedComponent_supp hM CM
  let Cw := (G.induce (CM.supp)ᶜ).connectedComponentMk ⟨w, hw_notM⟩
  have hne' : C₁' ≠ C₂' := fun heq ↦ hne (by
    obtain ⟨x₀, hx₀⟩ := C₁.nonempty_supp
    have hx₂ : x₀ ∈ C₂.supp := by rwa [hsupp₂, ← heq, ← hsupp₁]
    exact ((C₁.mem_supp_iff x₀).mp hx₀).symm.trans ((C₂.mem_supp_iff x₀).mp hx₂))
  have hadj₁ : SetAdj G (Subtype.val '' C₁'.supp) (Subtype.val '' Cw.supp) :=
    setAdj_iff.mpr ⟨u, hsupp₁ ▸ hu, w, ⟨⟨w, hw_notM⟩, (Cw.mem_supp_iff _).mpr rfl, rfl⟩, huw⟩
  have hadj₂ : SetAdj G (Subtype.val '' C₂'.supp) (Subtype.val '' Cw.supp) :=
    setAdj_iff.mpr ⟨v, hsupp₂ ▸ hv, w, ⟨⟨w, hw_notM⟩, (Cw.mem_supp_iff _).mpr rfl, rfl⟩, hwv.symm⟩
  rw [hsupp₁, hsupp₂]
  exact isMetamour_of_isMetamourCut_of_setAdj_both_left hU hne' hadj₁ hadj₂

/-- On a finite connected graph `G` with `maxMetamourDegree G ≤ k`, disconnected
`metamourGraph G`, and every metamour-respecting cut inducing a disconnected subgraph, if
`C₁ ≠ C₂` are `G`-adjacent connected components of `componentCutGraph G` with
`Nat.card C₂.supp = k - d`, then `C₁` is `G`-adjacent to at most `d + 2` other connected
components of `componentCutGraph G`. -/
theorem componentCutGraph_card_setAdj_le [Fintype V] {G : SimpleGraph V} {k d : ℕ}
    (hconn : G.Connected) (hmax : maxMetamourDegree G ≤ k)
    (hM : ¬(metamourGraph G).Connected)
    (hcut : ∀ U : Set V, IsMetamourCut G U → ¬(G.induce U).Connected)
    {C₁ C₂ : (componentCutGraph G).ConnectedComponent} (hne : C₁ ≠ C₂)
    (hadj₁₂ : SetAdj G C₁.supp C₂.supp) (hcard₂ : Nat.card C₂.supp = k - d) :
    Nat.card {C : (componentCutGraph G).ConnectedComponent | C ≠ C₁ ∧ SetAdj G C₁.supp C.supp} ≤
      d + 2 := by
  classical
  have h2 := card_connectedComponent_metamourGraph_eq_two hconn hM hcut
  let _ : Fintype (componentCutGraph G).ConnectedComponent := Fintype.ofFinite _
  obtain ⟨CM₁, hsub₁⟩ := exists_metamourComponent_supp_subset G C₁
  let S : Finset (componentCutGraph G).ConnectedComponent :=
    Finset.univ.filter fun C ↦ C ≠ C₁ ∧ SetAdj G C₁.supp C.supp
  have hmemS : ∀ {C}, C ∈ S ↔ C ≠ C₁ ∧ SetAdj G C₁.supp C.supp := by simp [S]
  have hcard_S : Nat.card {C : (componentCutGraph G).ConnectedComponent |
      C ≠ C₁ ∧ SetAdj G C₁.supp C.supp} = S.card := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_of_subtype S fun _ ↦ hmemS
  rw [hcard_S]
  have hC₂_mem : C₂ ∈ S := hmemS.mpr ⟨hne.symm, hadj₁₂⟩
  have hC₂_pos : 1 ≤ Nat.card C₂.supp := by
    have : Nonempty C₂.supp := C₂.nonempty_supp.to_subtype
    exact Nat.succ_le_of_lt Nat.card_pos
  by_contra hgt
  have herase₂ : 0 < (S.erase C₂).card := by
    rw [Finset.card_erase_of_mem hC₂_mem]; omega
  obtain ⟨C₃, hC₃_er⟩ := Finset.card_pos.mp herase₂
  have hC₃_ne₂ : C₃ ≠ C₂ := (Finset.mem_erase.mp hC₃_er).1
  have hC₃_mem : C₃ ∈ S := (Finset.mem_erase.mp hC₃_er).2
  obtain ⟨v₃, hv₃⟩ := C₃.nonempty_supp
  obtain ⟨u₁, hu₁⟩ := C₁.nonempty_supp
  have hc₁₃ := componentCutGraph_isCompleteBetween_of_setAdj h2 (hmemS.mp hC₃_mem).1.symm
    (hmemS.mp hC₃_mem).2
  have hpair_mm : ∀ {C : (componentCutGraph G).ConnectedComponent},
      C ∈ S → C ≠ C₃ → ∀ w ∈ C.supp, IsMetamour G v₃ w := by
    intro C hCS hCne₃ w hw
    obtain ⟨hCne₁, hadjC⟩ := hmemS.mp hCS
    have hnadj_C₃C : ¬SetAdj G C₃.supp C.supp := fun hadj₃ ↦ by
      obtain ⟨CM₃, hsub₃⟩ := exists_metamourComponent_supp_subset G C₃
      obtain ⟨CMC, hsubC⟩ := exists_metamourComponent_supp_subset G C
      have hne₁₃ := ne_metamourComponent_of_ne_of_setAdj
        (hmemS.mp hC₃_mem).1.symm (hmemS.mp hC₃_mem).2 hsub₁ hsub₃
      have hne₁C := ne_metamourComponent_of_ne_of_setAdj hCne₁.symm hadjC hsub₁ hsubC
      have hCM_eq : CM₃ = CMC := by
        obtain ⟨z, hz⟩ := CM₃.nonempty_supp
        have hzC : z ∈ CMC.supp :=
          (eq_compl_supp_of_card_two h2 hne₁C).symm ▸ (eq_compl_supp_of_card_two h2 hne₁₃) ▸ hz
        exact ((CM₃.mem_supp_iff z).mp hz).symm.trans ((CMC.mem_supp_iff z).mp hzC)
      exact ne_metamourComponent_of_ne_of_setAdj hCne₃.symm hadj₃ hsub₃ (hCM_eq ▸ hsubC) rfl
    have hc₁C := componentCutGraph_isCompleteBetween_of_setAdj h2 hCne₁.symm hadjC
    exact componentCutGraph_isMetamour_of_common_neighbor hM hCne₃.symm hnadj_C₃C
      ⟨v₃, hv₃, w, hw, u₁, (hc₁₃ hu₁ hv₃).symm, hc₁C hu₁ hw⟩ v₃ hv₃ w hw
  let F : Finset (componentCutGraph G).ConnectedComponent := (S.erase C₃).erase C₂
  have hF_card : d + 1 ≤ F.card := by
    have hC₂_in_er : C₂ ∈ S.erase C₃ := Finset.mem_erase.mpr ⟨hC₃_ne₂.symm, hC₂_mem⟩
    rw [Finset.card_erase_of_mem hC₂_in_er, Finset.card_erase_of_mem hC₃_mem]; omega
  let rep : (componentCutGraph G).ConnectedComponent → V := fun C ↦ C.nonempty_supp.some
  have hrep_mem : ∀ C, rep C ∈ C.supp := fun C ↦ C.nonempty_supp.some_mem
  have hrep_inj : Function.Injective rep := fun C C' h ↦ by
    rw [← (C.mem_supp_iff _).mp (hrep_mem C), ← (C'.mem_supp_iff _).mp (hrep_mem C'), h]
  let A : Finset V := C₂.supp.toFinset
  let B : Finset V := F.image rep
  have hA_card : A.card = k - d := by
    rw [← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq]; exact hcard₂
  have hB_card : B.card = F.card := Finset.card_image_of_injective F hrep_inj
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    obtain ⟨C, hCF, rfl⟩ := Finset.mem_image.mp hxB
    exact (Finset.mem_erase.mp hCF).1 (((C.mem_supp_iff _).mp (hrep_mem C)).symm.trans
      ((C₂.mem_supp_iff _).mp (Set.mem_toFinset.mp hxA)))
  have hsub_nb : A ∪ B ⊆ (metamourGraph G).neighborFinset v₃ := fun x hx ↦ by
    rw [mem_neighborFinset, metamourGraph_adj]
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact hpair_mm hC₂_mem hC₃_ne₂.symm x (Set.mem_toFinset.mp hxA)
    · obtain ⟨C, hCF, rfl⟩ := Finset.mem_image.mp hxB
      have hCS := Finset.mem_erase.mp (Finset.mem_erase.mp hCF).2
      exact hpair_mm hCS.2 hCS.1 (rep C) (hrep_mem C)
  have hdeg_le : (A ∪ B).card ≤ k := by
    calc (A ∪ B).card
      _ ≤ ((metamourGraph G).neighborFinset v₃).card := Finset.card_le_card hsub_nb
      _ = metamourDegree G v₃ := (metamourDegree_eq_degree G v₃).symm
      _ ≤ maxMetamourDegree G := metamourDegree_le_maxMetamourDegree G v₃
      _ ≤ k := hmax
  rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card] at hdeg_le
  omega

/-- For any finite connected graph `G` with `maxMetamourDegree G = k`, the metamour graph
`M = metamourGraph G` satisfies a mutually exclusive trichotomy:
- `M` is connected;
- `M` is disconnected and some metamour-respecting cut `IsMetamourCut G U` induces a connected
  subgraph `G.induce U`, yielding `2 ≤ Nat.card M.ConnectedComponent`, `M = Gᶜ`, and
  `G ≃g componentComplJoin M`;
- `M` is disconnected and every metamour-respecting cut induces a disconnected subgraph, forcing
  `Nat.card M.ConnectedComponent = 2`, disconnectedness of every `G.induce CM.supp`, and the six
  structural properties on connected components of `componentCutGraph G`. -/
theorem metamourGraph_component_trichotomy [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.Connected) (hmax : maxMetamourDegree G = k) :
    (¬((metamourGraph G).Connected ∧ ¬(metamourGraph G).Connected) ∧
      ¬((∃ U : Set V, IsMetamourCut G U ∧ (G.induce U).Connected) ∧
        ∀ U : Set V, IsMetamourCut G U → ¬(G.induce U).Connected)) ∧
    ((metamourGraph G).Connected ∨
      ((¬(metamourGraph G).Connected ∧
          ∃ U : Set V, IsMetamourCut G U ∧ (G.induce U).Connected) ∧
        2 ≤ Nat.card (metamourGraph G).ConnectedComponent ∧
        metamourGraph G = Gᶜ ∧
        Nonempty (G ≃g componentComplJoin (metamourGraph G))) ∨
      ((¬(metamourGraph G).Connected ∧
          ∀ U : Set V, IsMetamourCut G U → ¬(G.induce U).Connected) ∧
        Nat.card (metamourGraph G).ConnectedComponent = 2 ∧
        (∀ CM : (metamourGraph G).ConnectedComponent, ¬(G.induce CM.supp).Connected) ∧
        (∀ C : (componentCutGraph G).ConnectedComponent, Nat.card C.supp ≤ k) ∧
        (IsMetamourRegular G k →
          ∀ C : (componentCutGraph G).ConnectedComponent,
            ∃ r : ℕ, ((componentCutGraph G).induce C.supp).IsRegularOfDegree r) ∧
        (∀ C : (componentCutGraph G).ConnectedComponent,
          ((componentCutGraph G).induce C.supp)ᶜ = (metamourGraph G).induce C.supp) ∧
        (∀ C₁ C₂ : (componentCutGraph G).ConnectedComponent,
          C₁ ≠ C₂ → SetAdj G C₁.supp C₂.supp → G.IsCompleteBetween C₁.supp C₂.supp) ∧
        (∀ C₁ C₂ : (componentCutGraph G).ConnectedComponent,
          C₁ ≠ C₂ → ¬SetAdj G C₁.supp C₂.supp →
          (∃ u ∈ C₁.supp, ∃ v ∈ C₂.supp, ∃ w : V, G.Adj u w ∧ G.Adj w v) →
          ∀ x ∈ C₁.supp, ∀ y ∈ C₂.supp, IsMetamour G x y) ∧
        (∀ (C₁ C₂ : (componentCutGraph G).ConnectedComponent) (d : ℕ),
          C₁ ≠ C₂ → SetAdj G C₁.supp C₂.supp → Nat.card C₂.supp = k - d →
          Nat.card {C : (componentCutGraph G).ConnectedComponent |
            C ≠ C₁ ∧ SetAdj G C₁.supp C.supp} ≤ d + 2))) := by
  refine ⟨⟨fun ⟨h, hn⟩ ↦ hn h, fun ⟨⟨U, hU, hc⟩, hall⟩ ↦ hall U hU hc⟩, ?_⟩
  by_cases hM : (metamourGraph G).Connected
  · exact Or.inl hM
  · by_cases hex : ∃ U : Set V, IsMetamourCut G U ∧ (G.induce U).Connected
    · obtain ⟨U, hU, hUc⟩ := hex
      obtain ⟨h2, hcompl, hiso⟩ :=
        metamourGraph_eq_compl_of_isMetamourCut_of_connected hconn hU hUc
      exact Or.inr (Or.inl ⟨⟨hM, U, hU, hUc⟩, h2, hcompl, hiso⟩)
    · have hcut : ∀ U : Set V, IsMetamourCut G U → ¬(G.induce U).Connected :=
        fun U hU hc ↦ hex ⟨U, hU, hc⟩
      have h2 := card_connectedComponent_metamourGraph_eq_two hconn hM hcut
      exact Or.inr (Or.inr
        ⟨⟨hM, hcut⟩, h2,
          fun CM ↦ hcut CM.supp (isMetamourCut_connectedComponent_supp hM CM),
          componentCutGraph_card_supp_le hconn hmax.le hM hcut,
          fun hreg ↦ componentCutGraph_induce_isRegular hconn hM hreg,
          compl_componentCutGraph_induce_supp hconn hM,
          fun _ _ hne hadj ↦ componentCutGraph_isCompleteBetween_of_setAdj h2 hne hadj,
          fun _ _ hne hnadj hcom ↦
            componentCutGraph_isMetamour_of_common_neighbor hM hne hnadj hcom,
          fun _ _ _ hne hadj hcard₂ ↦
            componentCutGraph_card_setAdj_le hconn hmax.le hM hcut hne hadj hcard₂⟩)

/-- For any finite connected graph `G`, either `metamourGraph G` is connected, or
`metamourGraph G = Gᶜ` with `2 ≤ Nat.card (metamourGraph G).ConnectedComponent` and
`G ≃g componentComplJoin (metamourGraph G)`, or `metamourGraph G ≠ Gᶜ` with
`Nat.card (metamourGraph G).ConnectedComponent = 2` and every metamour-respecting cut inducing a
disconnected subgraph. -/
theorem metamourGraph_eq_compl_trichotomy [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    (metamourGraph G).Connected ∨
      (2 ≤ Nat.card (metamourGraph G).ConnectedComponent ∧
        metamourGraph G = Gᶜ ∧
        Nonempty (G ≃g componentComplJoin (metamourGraph G))) ∨
      (metamourGraph G ≠ Gᶜ ∧
        Nat.card (metamourGraph G).ConnectedComponent = 2 ∧
        ∀ U : Set V, IsMetamourCut G U → ¬(G.induce U).Connected) := by
  by_cases hM : (metamourGraph G).Connected
  · exact Or.inl hM
  · by_cases hcompl : metamourGraph G = Gᶜ
    · have : Nonempty V := hconn.nonempty
      have hnt := nontrivial_connectedComponent_of_not_connected hM
      have h2 : 2 ≤ Nat.card (metamourGraph G).ConnectedComponent :=
        Nat.succ_le_of_lt Finite.one_lt_card
      have hMc : (metamourGraph G)ᶜ = G := by rw [hcompl, compl_compl]
      exact Or.inr (Or.inl ⟨h2, hcompl,
        ⟨(hMc ▸ componentComplJoinIsoCompl (metamourGraph G)).symm⟩⟩)
    · have hcut := forall_isMetamourCut_not_connected_of_metamourGraph_ne_compl hconn hcompl
      exact Or.inr (Or.inr ⟨hcompl, card_connectedComponent_metamourGraph_eq_two hconn hM hcut,
        hcut⟩)

/-! ### 4. Three or More Metamour Components -/

/-- If `G` is a finite connected graph whose metamour graph has at least `3` connected components,
then `metamourGraph G = Gᶜ` and `G` is isomorphic to `componentComplJoin (metamourGraph G)`. -/
theorem three_le_components_imp_iso_componentComplJoin [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (h3 : 3 ≤ Nat.card (metamourGraph G).ConnectedComponent) :
    metamourGraph G = Gᶜ ∧ Nonempty (G ≃g componentComplJoin (metamourGraph G)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rcases (metamourGraph_component_trichotomy hconn (k := maxMetamourDegree G) rfl).2 with
    hM | ⟨_, _, hcompl, hiso⟩ | ⟨_, h2, _⟩
  · have := nontrivial_connectedComponent_of_two_le_card (M := metamourGraph G) (by omega)
    exact False.elim (not_connected_of_nontrivial_connectedComponent hM)
  · exact ⟨hcompl, hiso⟩
  · omega

end Papers.arxiv_2005_14121
