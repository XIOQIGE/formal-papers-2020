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

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2005_14121.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn

/-!
# Characterizations and Enumeration of $0$- and $1$-Metamour-Regular Graphs

Complete structural characterizations, complement criteria, and exact unlabeled enumerations for
$0$-metamour-regular and $1$-metamour-regular graphs, formalized under standard Lean axioms inside
`namespace Papers.arxiv_2005_14121`:

1. **Component decomposition of metamour-degrees**: canonical isomorphism between any graph `G`
   and the disjoint union `sigmaSum` of its connected components, showing that metamour-degrees
   and $k$-metamour-regularity decompose componentwise.
2. **$0$-metamour-regular graphs**: walk-induction proof that a vertex without metamours in a
   connected graph is adjacent to every other vertex; equivalence of $0$-metamour-regularity with
   completeness (`G = ⊤` and isomorphism to `⊤` on `Fin (Fintype.card V)`), with
   `metamourGraph G = Gᶜ ∧ metamourGraph G = ⊥`, connected count $m_{=0}(n) = 1$ for $n \ge 1$,
   and disconnected count $m'_{=0}(n) = p(n)$ via an explicit bijection with `n.Partition`.
3. **$1$-metamour-regular graphs**: matching and perfect-matching structure of `metamourGraph G`,
   $1$-metamour-regularity of `pathGraph 4` and of cocktail-party graphs
   `(⊤ : SimpleGraph V).deleteEdges μ`, full structural classification of connected
   $1$-metamour-regular graphs, complement criterion for $n \ge 5$, exact connected counts
   $m_{=1}(n)$, and the explicit bijection between unlabeled `1`-metamour-regular graphs on $2n$
   vertices and integer partitions of $n + 2$ with smallest part equal to $2$ and one marked
   part $2$.

## Main declarations

- `Papers.arxiv_2005_14121.adj_of_forall_not_isMetamour`,
  `Papers.arxiv_2005_14121.adj_of_metamourDegree_eq_zero`
- `Papers.arxiv_2005_14121.isMetamourRegular_zero_iff_eq_top`,
  `Papers.arxiv_2005_14121.isMetamourRegular_zero_iff`,
  `Papers.arxiv_2005_14121.isMetamourRegular_zero_iff_compl`
- `Papers.arxiv_2005_14121.countConnectedMetamourRegular_zero`,
  `Papers.arxiv_2005_14121.unlabeledZeroMetamourRegularEquivPartition`,
  `Papers.arxiv_2005_14121.countMetamourRegular_zero`
- `Papers.arxiv_2005_14121.isMatchingSet_metamourGraph_of_forall_le_one`,
  `Papers.arxiv_2005_14121.even_and_isPerfectEdgeMatching_of_isMetamourRegular_one`
- `Papers.arxiv_2005_14121.isMetamourRegular_pathGraph_four`,
  `Papers.arxiv_2005_14121.connected_deleteEdges_top_of_three_le`,
  `Papers.arxiv_2005_14121.metamourDegree_deleteEdges_top_le_one`,
  `Papers.arxiv_2005_14121.isMetamourRegular_deleteEdges_top_one`
- `Papers.arxiv_2005_14121.isMetamourRegular_one_iff`,
  `Papers.arxiv_2005_14121.isMetamourRegular_one_iff_compl`
- `Papers.arxiv_2005_14121.countConnectedMetamourRegular_one_of_odd`,
  `Papers.arxiv_2005_14121.countConnectedMetamourRegular_one_two`,
  `Papers.arxiv_2005_14121.countConnectedMetamourRegular_one_four`,
  `Papers.arxiv_2005_14121.countConnectedMetamourRegular_one_of_even_six_le`
- `Papers.arxiv_2005_14121.unlabeledOneMetamourRegularEquiv`,
  `Papers.arxiv_2005_14121.countMetamourRegular_one_two_mul`

## Source correspondence

Sections 3.1 (`sec:results:0mr`), 3.2 (`sec:results:1mr`), 6 (`sec:proofs:0-mmr`), and 7
(`sec:proofs:1-mmr`) of Gaar–Krenn (`arXiv:2005.14121v6`): `lem:noMetamour_adjacentToAll`
(`adj_of_forall_not_isMetamour`, `adj_of_metamourDegree_eq_zero`), `thm:0mr`
(`isMetamourRegular_zero_iff_eq_top`, `isMetamourRegular_zero_iff`), `cor:0mmr-complement`
(`isMetamourRegular_zero_iff_compl`), `cor:0mmr-counting` (`countConnectedMetamourRegular_zero`,
`countMetamourRegular_zero`), `pro:1mr_evenNrVertices_perfectMatching`
(`isMatchingSet_metamourGraph_of_forall_le_one`,
`even_and_isPerfectEdgeMatching_of_isMetamourRegular_one`), `proposition:P4-1mmr`
(`isMetamourRegular_pathGraph_four`), `proposition:Kn-minus-M-le1mmr`
(`metamourDegree_deleteEdges_top_le_one`), `proposition:Kn-minus-M-1mmr`
(`isMetamourRegular_deleteEdges_top_one`), `thm:1mr` (`isMetamourRegular_one_iff`),
`cor:1mmr-complement` (`isMetamourRegular_one_iff_compl`), `cor:1mmr-counting`
(`countConnectedMetamourRegular_one_of_odd`, `countConnectedMetamourRegular_one_two`,
`countConnectedMetamourRegular_one_four`, `countConnectedMetamourRegular_one_of_even_six_le`,
`countConnectedMetamourRegular_one_small`), and `cor:1mmr-bijection:nnc`
(`unlabeledOneMetamourRegularEquiv`, `countMetamourRegular_one_two_mul`).
-/

public section

namespace Papers.arxiv_2005_14121

open SimpleGraph

variable {V W : Type*}

/-! ### 1. Componentwise Metamour Decomposition and Counting Helpers -/

/-- Canonical graph isomorphism between the disjoint union of the connected components of `G` and
`G` itself. -/
def sigmaSumComponentIso (G : SimpleGraph V) :
    sigmaSum (fun C : G.ConnectedComponent ↦ C.toSimpleGraph) ≃g G where
  toFun x := x.2.1
  invFun v := ⟨G.connectedComponentMk v, ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
  left_inv := by
    rintro ⟨C, ⟨v, hv⟩⟩
    have hC : G.connectedComponentMk v = C := (C.mem_supp_iff v).mp hv
    subst hC; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨C₁, ⟨u, hu⟩⟩ ⟨C₂, ⟨v, hv⟩⟩
    rw [sigmaSum_adj]; dsimp only
    refine ⟨fun hadj ↦ ?_, fun ⟨hC, hadj⟩ ↦ ?_⟩
    · have hCu : G.connectedComponentMk u = C₁ := (C₁.mem_supp_iff u).mp hu
      have hCv : G.connectedComponentMk v = C₂ := (C₂.mem_supp_iff v).mp hv
      have hC : C₁ = C₂ := hCu.symm.trans ((ConnectedComponent.eq.mpr hadj.reachable).trans hCv)
      subst hC
      exact ⟨rfl, (C₁.toSimpleGraph_adj hu hv).mpr hadj⟩
    · subst hC; exact (C₁.toSimpleGraph_adj hu hv).mp hadj

@[simp] theorem sigmaSumComponentIso_apply (G : SimpleGraph V)
    (x : Σ C : G.ConnectedComponent, C) : sigmaSumComponentIso G x = x.2.1 := by rfl

@[simp] theorem sigmaSumComponentIso_symm_apply (G : SimpleGraph V) (v : V) :
    (sigmaSumComponentIso G).symm v =
      ⟨G.connectedComponentMk v, ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩ := by rfl

/-- Two vertices in an indexed disjoint union `sigmaSum K` are metamours if and only if they lie
in the same fiber and are metamours in that fiber graph. -/
theorem isMetamour_sigmaSum_iff {ι : Type*} {F : ι → Type*} {K : ∀ i, SimpleGraph (F i)}
    {x y : Σ i, F i} :
    IsMetamour (sigmaSum K) x y ↔ ∃ h : x.1 = y.1, IsMetamour (K y.1) (h ▸ x.2) y.2 := by
  rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
  dsimp only
  simp only [isMetamour_iff]
  refine ⟨fun ⟨hne, hnadj, ⟨l, z⟩, h1, h2⟩ ↦ ?_, fun ⟨hij, hne, hnadj, z, h1, h2⟩ ↦ ?_⟩
  · rw [sigmaSum_adj] at h1 h2; dsimp only at h1 h2
    rcases h1 with ⟨rfl, h1'⟩
    rcases h2 with ⟨rfl, h2'⟩
    refine ⟨rfl, ?_, fun h ↦ hnadj (sigmaSum_adj_mk_same.mpr h), z, h1', h2'⟩
    intro huv; exact hne (congrArg (Sigma.mk i) huv)
  · subst hij
    refine ⟨fun h ↦ hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2), ?_, ⟨i, z⟩,
      sigmaSum_adj_mk_same.mpr h1, sigmaSum_adj_mk_same.mpr h2⟩
    intro hadj; exact hnadj (sigmaSum_adj_mk_same.mp hadj)

/-- Metamour-degree in `sigmaSum K` agrees fiberwise with metamour-degree in `K i`. -/
theorem metamourDegree_sigmaSum {ι : Type*} {F : ι → Type*} (K : ∀ i, SimpleGraph (F i))
    (i : ι) (u : F i) :
    metamourDegree (sigmaSum K) ⟨i, u⟩ = metamourDegree (K i) u := by
  rw [metamourDegree_def, metamourDegree_def]
  have hinj : Function.Injective (fun v : F i ↦ (⟨i, v⟩ : Σ j, F j)) := fun _ _ h ↦
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1; ext ⟨j, v⟩
  simp only [Set.mem_image, mem_neighborSet, metamourGraph_adj, isMetamour_sigmaSum_iff]
  refine ⟨fun ⟨hij, hv⟩ ↦ ?_, ?_⟩
  · subst hij; exact ⟨v, hv, rfl⟩
  · rintro ⟨w, hw, hw_eq⟩
    obtain ⟨rfl, hw'⟩ := Sigma.mk.inj_iff.mp hw_eq
    cases hw'; exact ⟨rfl, hw⟩

/-- An indexed disjoint union `sigmaSum K` is `k`-metamour-regular if and only if each fiber graph
`K i` is `k`-metamour-regular. -/
theorem isMetamourRegular_sigmaSum_iff {ι : Type*} {F : ι → Type*} {K : ∀ i, SimpleGraph (F i)}
    {k : ℕ} :
    IsMetamourRegular (sigmaSum K) k ↔ ∀ i, IsMetamourRegular (K i) k := by
  simp_rw [isMetamourRegular_iff]
  exact ⟨fun h i u ↦ by rw [← metamourDegree_sigmaSum K i u]; exact h ⟨i, u⟩,
    fun h ⟨i, u⟩ ↦ by rw [metamourDegree_sigmaSum K i u]; exact h i u⟩

/-- Metamour-degree on an induced connected component equals metamour-degree in `G`. -/
theorem metamourDegree_toSimpleGraph (G : SimpleGraph V) (C : G.ConnectedComponent) (v : C) :
    metamourDegree C.toSimpleGraph v = metamourDegree G v.1 := by
  have h := iso_metamourDegree_eq (sigmaSumComponentIso G) ⟨C, v⟩
  rw [sigmaSumComponentIso_apply, metamourDegree_sigmaSum] at h
  exact h.symm

/-- A graph `G` is `k`-metamour-regular if and only if every connected component of `G` is
`k`-metamour-regular. -/
theorem isMetamourRegular_iff_forall_connectedComponent {G : SimpleGraph V} {k : ℕ} :
    IsMetamourRegular G k ↔ ∀ C : G.ConnectedComponent, IsMetamourRegular C.toSimpleGraph k := by
  rw [iso_isMetamourRegular_iff (sigmaSumComponentIso G).symm, isMetamourRegular_sigmaSum_iff]

/-- A graph isomorphism restricts to an isomorphism between corresponding connected components. -/
def isoConnectedComponentToSimpleGraph {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (C : G.ConnectedComponent) :
    C.toSimpleGraph ≃g (φ.connectedComponentEquiv C).toSimpleGraph where
  toEquiv := C.isoEquivSupp φ
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    exact (ConnectedComponent.toSimpleGraph_adj _ _ _).trans
      (φ.map_adj_iff.trans (ConnectedComponent.toSimpleGraph_adj _ hu hv).symm)

private noncomputable def sigmaSumReindexIso {ι κ : Type*} {F : ι → Type*} {F' : κ → Type*}
    {K : ∀ i, SimpleGraph (F i)} {K' : ∀ j, SimpleGraph (F' j)}
    (e : ι ≃ κ) (φ : ∀ i, K i ≃g K' (e i)) :
    sigmaSum K ≃g sigmaSum K' where
  toEquiv := Equiv.sigmaCongr e fun i ↦ (φ i).toEquiv
  map_rel_iff' := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
    dsimp [Equiv.sigmaCongr, Equiv.sigmaCongrRight, Equiv.sigmaCongrLeft]
    simp only [sigmaSum_adj, e.apply_eq_iff_eq]
    exact ⟨fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, (φ i₁).map_adj_iff.mp hadj⟩,
      fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, (φ i₁).map_adj_iff.mpr hadj⟩⟩

private noncomputable def compUniv [Finite V] (G : SimpleGraph V) : Finset G.ConnectedComponent :=
  @Finset.univ G.ConnectedComponent (Fintype.ofFinite _)

private lemma compUniv_eq_univ [Finite V] (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    compUniv G = Finset.univ := by
  ext C; simp [compUniv]

private lemma univ_val_map_getElem {α : Type*} (l : List α) :
    (Finset.univ : Finset (Fin l.length)).val.map (fun i ↦ l[i.1]) = Multiset.ofList l := by
  rw [Fin.univ_def]
  change (Multiset.ofList (List.finRange l.length)).map l.get = Multiset.ofList l
  rw [Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]

private lemma fin_sum_getElem (l : List ℕ) : (∑ i : Fin l.length, l[i.1]) = l.sum := by
  rw [Finset.sum_eq_multiset_sum, univ_val_map_getElem, Multiset.sum_coe]

private lemma multiset_count_univ_map {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (b : β) :
    (Finset.univ.val.map f).count b = (Finset.univ.filter fun a : α ↦ f a = b).card := by
  rw [Multiset.count_map]
  change (Finset.univ.val.filter fun a ↦ b = f a).card =
    (Finset.univ.filter fun a ↦ f a = b).val.card
  rw [Finset.filter_val]; congr 2; ext a; exact eq_comm

private lemma exists_equiv_of_multiset_map_eq {α γ β : Type*} [Fintype α] [Fintype γ]
    {f : α → β} {g : γ → β} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : α ≃ γ, ∀ a, g (e a) = f a := by
  classical
  have hcard : ∀ b : β, Fintype.card {a : α // f a = b} = Fintype.card {c : γ // g c = b} := by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype, ← multiset_count_univ_map f b,
      ← multiset_count_univ_map g b, h]
  let efib : ∀ b : β, {a : α // f a = b} ≃ {c : γ // g c = b} :=
    fun b ↦ Fintype.equivOfCardEq (hcard b)
  let e : α ≃ γ := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight efib).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun a ↦ (efib (f a) ⟨a, rfl⟩).2⟩

private lemma connectedComponentEquiv_sigmaSum {ι : Type*} {F : ι → Type*}
    {K : ∀ i, SimpleGraph (F i)} (hconn : ∀ i, (K i).Connected) :
    ∃ (e : ι ≃ (sigmaSum K).ConnectedComponent),
      ∀ i, Nonempty (K i ≃g (e i).toSimpleGraph) := by
  classical
  have hne : ∀ i, Nonempty (F i) := fun i ↦ (hconn i).nonempty
  have hreach_iff : ∀ (x y : Σ i, F i), (sigmaSum K).Reachable x y ↔ x.1 = y.1 := by
    intro x y
    refine ⟨fun hr ↦ ?_, fun hij ↦ ?_⟩
    · obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (sigmaSum_adj.mp hadj).1.trans ih
    · rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
      dsimp only at hij; subst hij
      exact ((hconn i) u v).map (Embedding.sigmaSumIn i).toHom
  let f : ι → (sigmaSum K).ConnectedComponent :=
    fun i ↦ (sigmaSum K).connectedComponentMk ⟨i, Classical.arbitrary (F i)⟩
  have hf_inj : Function.Injective f := fun _ _ hij ↦
    (hreach_iff _ _).mp (ConnectedComponent.eq.mp hij)
  have hf_surj : Function.Surjective f := fun C ↦ by
    obtain ⟨⟨i, u⟩, rfl⟩ := C.exists_rep
    exact ⟨i, ConnectedComponent.eq.mpr ((hreach_iff _ _).mpr rfl)⟩
  let e : ι ≃ (sigmaSum K).ConnectedComponent := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨e, fun i ↦ ?_⟩
  have hmem : ∀ u : F i, (⟨i, u⟩ : Σ j, F j) ∈ e i := fun u ↦ by
    change (sigmaSum K).connectedComponentMk ⟨i, u⟩ = f i
    exact ConnectedComponent.eq.mpr ((hreach_iff _ _).mpr rfl)
  refine ⟨{
    toFun := fun u ↦ ⟨⟨i, u⟩, hmem u⟩
    invFun := fun x ↦ by
      have hx : x.1.1 = i := (hreach_iff _ _).mp (ConnectedComponent.eq.mp x.2)
      exact hx ▸ x.1.2
    left_inv := fun _ ↦ rfl
    right_inv := by
      rintro ⟨⟨j, v⟩, hv⟩
      have hji : j = i := (hreach_iff _ _).mp (ConnectedComponent.eq.mp hv)
      subst hji; rfl
    map_rel_iff' := fun {u v} ↦
      (ConnectedComponent.toSimpleGraph_adj (e i) (hmem u) (hmem v)).trans sigmaSum_adj_mk_same }⟩

/-! ### 2. $0$-Metamour-Regular Graphs -/

/-- On a finite graph, a vertex has metamour-degree `0` if and only if it has no metamours. -/
theorem metamourDegree_eq_zero_iff [Finite V] {G : SimpleGraph V} {v : V} :
    metamourDegree G v = 0 ↔ ∀ x : V, ¬IsMetamour G v x := by
  rw [metamourDegree_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  simp

private lemma adj_of_reachable_of_forall_not_isMetamour {G : SimpleGraph V} {v w : V}
    (hr : G.Reachable v w) (hv : ∀ x : V, ¬IsMetamour G v x) (hne : v ≠ w) : G.Adj v w := by
  obtain ⟨p⟩ := hr
  have hstep : ∀ i : ℕ, p.getVert i = v ∨ G.Adj v (p.getVert i) := by
    intro i
    induction i with
    | zero => exact Or.inl p.getVert_zero
    | succ i ih =>
      by_cases hi : i < p.length
      · have hadj : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi
        rcases ih with heq | hadj_v
        · rw [heq] at hadj; exact Or.inr hadj
        · by_cases hx : p.getVert (i + 1) = v
          · exact Or.inl hx
          · refine Or.inr (by_contra fun hnadj ↦ hv (p.getVert (i + 1)) ?_)
            exact isMetamour_iff.mpr ⟨Ne.symm hx, hnadj, p.getVert i, hadj_v, hadj⟩
      · have hlen : p.length ≤ i := Nat.not_lt.mp hi
        rw [p.getVert_of_length_le (Nat.le_succ_of_le hlen), ← p.getVert_of_length_le hlen]
        exact ih
  rcases hstep p.length with heq | hadj
  · rw [p.getVert_length] at heq; exact False.elim (hne heq.symm)
  · rwa [p.getVert_length] at hadj

/-- In a connected graph `G`, any vertex `v` having no metamours is adjacent to every other vertex
of `G`. -/
theorem adj_of_forall_not_isMetamour {G : SimpleGraph V} (hconn : G.Connected) {v : V}
    (hv : ∀ x : V, ¬IsMetamour G v x) {w : V} (hne : v ≠ w) : G.Adj v w :=
  adj_of_reachable_of_forall_not_isMetamour (hconn v w) hv hne

/-- In a finite connected graph `G`, any vertex `v` of metamour-degree `0` is adjacent to every
other vertex of `G`. -/
theorem adj_of_metamourDegree_eq_zero [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {v : V} (hv : metamourDegree G v = 0) {w : V} (hne : v ≠ w) : G.Adj v w :=
  adj_of_forall_not_isMetamour hconn (metamourDegree_eq_zero_iff.mp hv) hne

/-- The complete graph `⊤` on any vertex type is `0`-metamour-regular. -/
@[simp] theorem isMetamourRegular_top : IsMetamourRegular (⊤ : SimpleGraph V) 0 := by
  rw [isMetamourRegular_iff]; intro v; rw [metamourDegree_def, metamourGraph_top]; simp

/-- A finite connected graph `G` is `0`-metamour-regular if and only if `G = ⊤`. -/
theorem isMetamourRegular_zero_iff_eq_top [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    IsMetamourRegular G 0 ↔ G = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isMetamourRegular_top⟩
  ext v w; rw [top_adj]
  exact ⟨G.ne_of_adj, adj_of_metamourDegree_eq_zero hconn (isMetamourRegular_iff.mp h v)⟩

/-- A finite connected graph `G` is `0`-metamour-regular if and only if it is isomorphic to the
complete graph `⊤` on `Fin (Fintype.card V)`. -/
theorem isMetamourRegular_zero_iff [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    IsMetamourRegular G 0 ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  rw [isMetamourRegular_zero_iff_eq_top hconn, eq_top_iff_nonempty_iso_top_fin]

/-- A finite connected graph `G` is `0`-metamour-regular if and only if its metamour graph equals
its complement and has no edges. -/
theorem isMetamourRegular_zero_iff_compl [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    IsMetamourRegular G 0 ↔ metamourGraph G = Gᶜ ∧ metamourGraph G = ⊥ := by
  rw [isMetamourRegular_zero_iff_eq_top hconn]
  refine ⟨by rintro rfl; simp, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [← compl_compl G, h1.symm.trans h2, compl_bot]

/-- There are no connected `0`-metamour-regular graphs on `0` vertices. -/
@[simp] theorem countConnectedMetamourRegular_zero_zero :
    countConnectedMetamourRegular 0 0 = 0 := by
  rw [countConnectedMetamourRegular_def]
  have : IsEmpty {g : UnlabeledGraph 0 // g.Connected ∧ g.IsMetamourRegular 0} :=
    ⟨fun ⟨g, hg, _⟩ ↦ Quotient.inductionOn g
      (fun G hG ↦ Fin.elim0 ((UnlabeledGraph.connected_mk G).mp hG).nonempty.some) hg⟩
  simp

/-- For `n ≥ 1`, there is a unique unlabeled connected `0`-metamour-regular graph on `n` vertices,
namely the complete graph. -/
theorem countConnectedMetamourRegular_zero {n : ℕ} (hn : 1 ≤ n) :
    countConnectedMetamourRegular 0 n = 1 := by
  rw [countConnectedMetamourRegular_def]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g₀ : {g : UnlabeledGraph n // g.Connected ∧ g.IsMetamourRegular 0} :=
    ⟨Quotient.mk (isoSetoid (Fin n)) ⊤, by simp [connected_top]⟩
  refine Nat.card_eq_one_iff_exists.mpr ⟨g₀, fun ⟨g, hgconn, hgreg⟩ ↦ Subtype.ext ?_⟩
  change g = Quotient.mk (isoSetoid (Fin n)) ⊤
  refine Quotient.inductionOn g (fun G hGconn hGreg ↦ ?_) hgconn hgreg
  rw [UnlabeledGraph.connected_mk] at hGconn
  rw [UnlabeledGraph.isMetamourRegular_mk] at hGreg
  rw [(isMetamourRegular_zero_iff_eq_top hGconn).mp hGreg]

private noncomputable def componentSizePartition {n : ℕ} (G : SimpleGraph (Fin n)) :
    n.Partition where
  parts := (compUniv G).val.map fun C : G.ConnectedComponent ↦ Nat.card C
  parts_pos := by
    intro m hm
    obtain ⟨C, _, rfl⟩ := Multiset.mem_map.mp hm
    have : Nonempty C := C.nonempty_supp.to_subtype
    exact Nat.card_pos
  parts_sum := by
    classical
    rw [compUniv_eq_univ, ← Finset.sum_eq_multiset_sum, ← Nat.card_sigma]
    exact (Nat.card_congr (sigmaSumComponentIso G).toEquiv).trans (Nat.card_fin n)

private lemma componentSizePartition_congr {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (φ : G₁ ≃g G₂) : componentSizePartition G₁ = componentSizePartition G₂ := by
  classical
  ext1; dsimp [componentSizePartition]
  rw [compUniv_eq_univ, compUniv_eq_univ]
  have hmap : (Finset.univ : Finset G₂.ConnectedComponent).val =
      (Finset.univ : Finset G₁.ConnectedComponent).val.map φ.connectedComponentEquiv :=
    congrArg Finset.val (Finset.map_univ_equiv φ.connectedComponentEquiv).symm
  rw [hmap, Multiset.map_map]; congr 1; ext C
  exact Nat.card_congr (C.isoEquivSupp φ)

private lemma unlabeledZeroReg_injective {n : ℕ} :
    Function.Injective
      (fun g : {g : UnlabeledGraph n // g.IsMetamourRegular 0} ↦
        Quotient.liftOn g.1 componentSizePartition
          fun _ _ ⟨φ⟩ ↦ componentSizePartition_congr φ) := by
  rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq
  refine Subtype.ext ?_; change g₁ = g₂
  refine Quotient.inductionOn₂ g₁ g₂ (fun G₁ G₂ h₁ h₂ hp ↦ ?_) hg₁ hg₂ heq
  classical
  rw [UnlabeledGraph.isMetamourRegular_mk] at h₁ h₂
  rw [UnlabeledGraph.mk_eq_mk_iff]
  have hm :
      (Finset.univ : Finset G₁.ConnectedComponent).val.map
          (fun C : G₁.ConnectedComponent ↦ Nat.card C) =
        (Finset.univ : Finset G₂.ConnectedComponent).val.map
          (fun C : G₂.ConnectedComponent ↦ Nat.card C) := by
    have hp' := congrArg Nat.Partition.parts hp
    dsimp [componentSizePartition] at hp'
    rwa [compUniv_eq_univ, compUniv_eq_univ] at hp'
  obtain ⟨eC, heC⟩ := exists_equiv_of_multiset_map_eq hm
  have hcompIso (C : G₁.ConnectedComponent) : C.toSimpleGraph ≃g (eC C).toSimpleGraph := by
    have htop₁ : C.toSimpleGraph = ⊤ :=
      (isMetamourRegular_zero_iff_eq_top C.connected_toSimpleGraph).mp
        (isMetamourRegular_iff_forall_connectedComponent.mp h₁ C)
    have htop₂ : (eC C).toSimpleGraph = ⊤ :=
      (isMetamourRegular_zero_iff_eq_top (eC C).connected_toSimpleGraph).mp
        (isMetamourRegular_iff_forall_connectedComponent.mp h₂ (eC C))
    let eV : C ≃ eC C := Fintype.equivOfCardEq (by
      simp_rw [← Nat.card_eq_fintype_card]; exact (heC C).symm)
    exact {
      toEquiv := eV
      map_rel_iff' := by intro a b; rw [htop₁, htop₂]; simp [eV.injective.ne_iff] }
  exact ⟨(sigmaSumComponentIso G₁).symm.trans
    ((sigmaSumReindexIso eC hcompIso).trans (sigmaSumComponentIso G₂))⟩

private lemma unlabeledZeroReg_surjective {n : ℕ} :
    Function.Surjective
      (fun g : {g : UnlabeledGraph n // g.IsMetamourRegular 0} ↦
        Quotient.liftOn g.1 componentSizePartition
          fun _ _ ⟨φ⟩ ↦ componentSizePartition_congr φ) := by
  intro p; classical
  let l : List ℕ := p.parts.toList
  have hl_parts : Multiset.ofList l = p.parts := Multiset.coe_toList p.parts
  have hl_pos : ∀ i : Fin l.length, 0 < l[i.1] := fun i ↦ by
    have hmem : l[i.1] ∈ Multiset.ofList l := Multiset.mem_coe.mpr (List.getElem_mem i.2)
    rw [hl_parts] at hmem; exact p.parts_pos hmem
  let K : ∀ i : Fin l.length, SimpleGraph (Fin l[i.1]) := fun _ ↦ ⊤
  have hK_conn : ∀ i : Fin l.length, (K i).Connected := fun i ↦ by
    have : Nonempty (Fin l[i.1]) := ⟨⟨0, hl_pos i⟩⟩
    exact connected_top
  have hcard : Fintype.card (Σ i : Fin l.length, Fin l[i.1]) = n := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    rw [fin_sum_getElem l, ← Multiset.sum_coe, hl_parts, p.parts_sum]
  let eFin : (Σ i : Fin l.length, Fin l[i.1]) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin n) := (sigmaSum K).map eFin.toEmbedding
  have φ : sigmaSum K ≃g G := Iso.map eFin (sigmaSum K)
  have hG_reg : IsMetamourRegular G 0 :=
    (iso_isMetamourRegular_iff φ).mp
      (isMetamourRegular_sigmaSum_iff.mpr fun _ ↦ isMetamourRegular_top)
  refine ⟨⟨Quotient.mk (isoSetoid (Fin n)) G,
    (UnlabeledGraph.isMetamourRegular_mk G 0).mpr hG_reg⟩, ?_⟩
  obtain ⟨eC, heC⟩ := connectedComponentEquiv_sigmaSum hK_conn
  ext1; dsimp [componentSizePartition]; rw [compUniv_eq_univ]
  let eCG : Fin l.length ≃ G.ConnectedComponent := eC.trans φ.connectedComponentEquiv
  have hmap : (Finset.univ : Finset G.ConnectedComponent).val =
      (Finset.univ : Finset (Fin l.length)).val.map eCG :=
    congrArg Finset.val (Finset.map_univ_equiv eCG).symm
  rw [hmap, Multiset.map_map, Function.comp_def]
  have hcard_i : (fun i : Fin l.length ↦ Nat.card (eCG i)) = fun i ↦ l[i.1] := by
    ext i; obtain ⟨ψ⟩ := heC i
    have h1 : Nat.card (eCG i) = Nat.card (eC i) :=
      Nat.card_congr ((eC i).isoEquivSupp φ).symm
    have h2 : Nat.card (eC i) = Nat.card (Fin l[i.1]) := Nat.card_congr ψ.toEquiv.symm
    rw [h1, h2, Nat.card_fin]
  rw [hcard_i, univ_val_map_getElem, hl_parts]

/-- Explicit bijection between unlabeled (not necessarily connected) `0`-metamour-regular graphs
on `n` vertices and integer partitions of `n`, sending a graph to the multiset of vertex counts
of its connected components. -/
noncomputable def unlabeledZeroMetamourRegularEquivPartition (n : ℕ) :
    {g : UnlabeledGraph n // g.IsMetamourRegular 0} ≃ n.Partition :=
  Equiv.ofBijective
    (fun g ↦ Quotient.liftOn g.1 componentSizePartition
      fun _ _ ⟨φ⟩ ↦ componentSizePartition_congr φ)
    ⟨unlabeledZeroReg_injective, unlabeledZeroReg_surjective⟩

/-- The number $m'_{=0}(n)$ of unlabeled (not necessarily connected) `0`-metamour-regular graphs
on `n` vertices equals the partition number `Fintype.card n.Partition`. -/
theorem countMetamourRegular_zero (n : ℕ) :
    countMetamourRegular 0 n = Fintype.card n.Partition := by
  rw [countMetamourRegular_def,
    Nat.card_congr (unlabeledZeroMetamourRegularEquivPartition n), Nat.card_eq_fintype_card]

/-! ### 3. $1$-Metamour-Regular Graphs: Matchings, $P_4$, and Cocktail-Party Graphs -/

/-- On a finite graph, a vertex has metamour-degree at most `1` if and only if its set of
metamours is a subsingleton. -/
theorem metamourDegree_le_one_iff [Finite V] {G : SimpleGraph V} {v : V} :
    metamourDegree G v ≤ 1 ↔ ((metamourGraph G).neighborSet v).Subsingleton := by
  rw [metamourDegree_def, Set.ncard_le_one_iff_subsingleton]

/-- A vertex has metamour-degree `1` if and only if it has a unique metamour (since an infinite
set has `Set.ncard = 0 ≠ 1`). -/
theorem metamourDegree_eq_one_iff {G : SimpleGraph V} {v : V} :
    metamourDegree G v = 1 ↔ ∃! w : V, IsMetamour G v w := by
  rw [metamourDegree_def, Set.ncard_eq_one]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_, fun u hu ↦ ?_⟩, fun ⟨w, hw, huniq⟩ ↦ ⟨w, ?_⟩⟩
  · have : w ∈ (metamourGraph G).neighborSet v := by rw [hw]; exact Set.mem_singleton w
    simpa using this
  · have : u ∈ (metamourGraph G).neighborSet v := by simpa using hu
    rw [hw] at this; exact Set.mem_singleton_iff.mp this
  · ext u; simp only [mem_neighborSet, metamourGraph_adj, Set.mem_singleton_iff]
    exact ⟨fun hu ↦ huniq u hu, by rintro rfl; exact hw⟩

/-- If every vertex of a finite graph `G` has metamour-degree at most `1`, then any two metamours
both have metamour-degree `1` and are each other's unique metamour. -/
theorem metamourDegree_eq_one_of_isMetamour_of_forall_le_one [Finite V] {G : SimpleGraph V}
    (h : ∀ v : V, metamourDegree G v ≤ 1) {v w : V} (hvw : IsMetamour G v w) :
    metamourDegree G v = 1 ∧ metamourDegree G w = 1 := by
  have hpos : ∀ {x y : V}, IsMetamour G x y → 0 < metamourDegree G x := fun {x y} hxy ↦ by
    rw [metamourDegree_def]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, by simpa using hxy⟩
  have hv1 := h v; have hw1 := h w
  have hv0 := hpos hvw; have hw0 := hpos hvw.symm
  omega

/-- If every vertex of a finite graph `G` has at most one metamour, then the edges of
`metamourGraph G` form a matching set in `(⊤ : SimpleGraph V)`. -/
theorem isMatchingSet_metamourGraph_of_forall_le_one [Finite V] {G : SimpleGraph V}
    (h : ∀ v : V, metamourDegree G v ≤ 1) :
    (⊤ : SimpleGraph V).IsMatchingSet (metamourGraph G).edgeSet := by
  rw [isMatchingSet_iff_unique_endpoint]
  refine ⟨edgeSet_mono le_top, fun v u w hu hw ↦ ?_⟩
  rw [mem_edgeSet, metamourGraph_adj] at hu hw
  exact (metamourDegree_le_one_iff.mp (h v)) (by simpa using hu) (by simpa using hw)

/-- On any `1`-metamour-regular graph `G`, `(⊤ : Subgraph (metamourGraph G))` is a perfect
matching. -/
theorem isPerfectMatching_top_metamourGraph_of_isMetamourRegular_one {G : SimpleGraph V}
    (h : IsMetamourRegular G 1) : (⊤ : Subgraph (metamourGraph G)).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  simpa using metamourDegree_eq_one_iff.mp (isMetamourRegular_iff.mp h v)

/-- If a finite graph `G` is `1`-metamour-regular, then its vertex count is even and the edges of
`metamourGraph G` form a perfect matching in `(⊤ : SimpleGraph V)`. -/
theorem even_and_isPerfectEdgeMatching_of_isMetamourRegular_one [Fintype V] {G : SimpleGraph V}
    (h : IsMetamourRegular G 1) :
    Even (Fintype.card V) ∧
      IsPerfectEdgeMatching (⊤ : SimpleGraph V) (metamourGraph G).edgeSet := by
  refine ⟨even_card_of_isMetamourRegular_odd odd_one h, ?_⟩
  rw [isPerfectEdgeMatching_iff]
  refine ⟨edgeSet_mono le_top, fun v ↦ ?_⟩
  simpa [mem_edgeSet] using metamourDegree_eq_one_iff.mp (isMetamourRegular_iff.mp h v)

/-- The $4$-vertex path graph `pathGraph 4` is connected. -/
theorem connected_pathGraph_four : (pathGraph 4).Connected := connected_pathGraph_add_one 3

/-- The $4$-vertex path graph `pathGraph 4` is `1`-metamour-regular. -/
theorem isMetamourRegular_pathGraph_four : IsMetamourRegular (pathGraph 4) 1 := by decide

private lemma exists_vert_ne_pair [Fintype V] (hcard : 3 ≤ Fintype.card V) (u v : V) :
    ∃ w : V, w ≠ u ∧ w ≠ v := by
  classical
  have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
    have hle : ({u, v} : Finset V).card ≤ 2 := Finset.card_insert_le u {v}
    rw [Finset.card_univ]; omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact ⟨w, hw⟩

/-- Removing any matching `μ` from `(⊤ : SimpleGraph V)` on at least `3` vertices yields a
connected graph. -/
theorem connected_deleteEdges_top_of_three_le [Fintype V] {μ : Set (Sym2 V)}
    (hcard : 3 ≤ Fintype.card V) (hμ : (⊤ : SimpleGraph V).IsMatchingSet μ) :
    ((⊤ : SimpleGraph V).deleteEdges μ).Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl u
  · by_cases hmem : s(u, v) ∈ μ
    · obtain ⟨w, hwu, hwv⟩ := exists_vert_ne_pair hcard u v
      have huw : s(u, w) ∉ μ := fun h ↦ hwv ((isMatchingSet_iff_unique_endpoint.mp hμ).2 h hmem)
      have hvw : s(w, v) ∉ μ := fun h ↦ by
        rw [Sym2.eq_swap] at hmem h
        exact hwu ((isMatchingSet_iff_unique_endpoint.mp hμ).2 h hmem)
      exact (Adj.reachable (deleteEdges_adj.mpr ⟨by simp [hwu.symm], huw⟩)).trans
        (Adj.reachable (deleteEdges_adj.mpr ⟨by simp [hwv], hvw⟩))
    · exact Adj.reachable (deleteEdges_adj.mpr ⟨by simp [huv], hmem⟩)

/-- For `3 ≤ Fintype.card V` and a matching `μ` of `⊤`, two vertices of
`(⊤ : SimpleGraph V).deleteEdges μ` are metamours if and only if `s(v, w) ∈ μ`. -/
theorem isMetamour_deleteEdges_top_iff [Fintype V] {μ : Set (Sym2 V)}
    (hcard : 3 ≤ Fintype.card V) (hμ : (⊤ : SimpleGraph V).IsMatchingSet μ) {v w : V} :
    IsMetamour ((⊤ : SimpleGraph V).deleteEdges μ) v w ↔ s(v, w) ∈ μ := by
  rw [isMetamour_iff]
  refine ⟨fun ⟨hne, hnadj, _⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · rw [deleteEdges_adj, top_adj, not_and, not_not] at hnadj
    exact hnadj hne
  · have hne : v ≠ w := ne_of_mem_of_isMatchingSet hμ hmem
    obtain ⟨u, huv, huw⟩ := exists_vert_ne_pair hcard v w
    have hvu_not : s(v, u) ∉ μ := fun h ↦ huw ((isMatchingSet_iff_unique_endpoint.mp hμ).2 h hmem)
    have huw_not : s(u, w) ∉ μ := fun h ↦ by
      rw [Sym2.eq_swap] at hmem h
      exact huv ((isMatchingSet_iff_unique_endpoint.mp hμ).2 h hmem)
    refine ⟨hne, fun h ↦ (deleteEdges_adj.mp h).2 hmem, u,
      deleteEdges_adj.mpr ⟨by simp [huv.symm], hvu_not⟩,
      deleteEdges_adj.mpr ⟨by simp [huw], huw_not⟩⟩

/-- For `3 ≤ Fintype.card V` and a matching `μ` of `⊤`, the metamour graph of
`(⊤ : SimpleGraph V).deleteEdges μ` equals `fromEdgeSet μ` (and equals its complement). -/
theorem metamourGraph_deleteEdges_top [Fintype V] {μ : Set (Sym2 V)}
    (hcard : 3 ≤ Fintype.card V) (hμ : (⊤ : SimpleGraph V).IsMatchingSet μ) :
    metamourGraph ((⊤ : SimpleGraph V).deleteEdges μ) = fromEdgeSet μ := by
  ext v w
  rw [metamourGraph_adj, isMetamour_deleteEdges_top_iff hcard hμ, fromEdgeSet_adj]
  exact ⟨fun h ↦ ⟨h, ne_of_mem_of_isMatchingSet hμ h⟩, And.left⟩

/-- On at least `3` vertices, removing any matching `μ` from `(⊤ : SimpleGraph V)` yields a graph
in which every vertex has metamour-degree at most `1`. -/
theorem metamourDegree_deleteEdges_top_le_one [Fintype V] {μ : Set (Sym2 V)}
    (hcard : 3 ≤ Fintype.card V) (hμ : (⊤ : SimpleGraph V).IsMatchingSet μ) (v : V) :
    metamourDegree ((⊤ : SimpleGraph V).deleteEdges μ) v ≤ 1 := by
  rw [metamourDegree_le_one_iff]
  intro u hu w hw
  rw [mem_neighborSet, metamourGraph_adj, isMetamour_deleteEdges_top_iff hcard hμ] at hu hw
  exact (isMatchingSet_iff_unique_endpoint.mp hμ).2 hu hw

/-- On at least `4` vertices, removing any perfect matching `μ` from `(⊤ : SimpleGraph V)` yields
a `1`-metamour-regular graph. -/
theorem isMetamourRegular_deleteEdges_top_one [Fintype V] {μ : Set (Sym2 V)}
    (hcard : 4 ≤ Fintype.card V) (hμ : IsPerfectEdgeMatching (⊤ : SimpleGraph V) μ) :
    IsMetamourRegular ((⊤ : SimpleGraph V).deleteEdges μ) 1 := by
  rw [isMetamourRegular_iff]
  intro v
  rw [metamourDegree_eq_one_iff]
  have h3 : 3 ≤ Fintype.card V := by omega
  simp_rw [isMetamour_deleteEdges_top_iff h3 hμ.isMatchingSet]
  exact (isPerfectEdgeMatching_iff.mp hμ).2 v

/-! ### 4. Structural Characterization and Complement Criterion for $1$-Metamour-Regularity -/

private lemma subset_of_adj_closed {G : SimpleGraph V} (hconn : G.Connected) {S : Set V}
    {v₀ : V} (hv₀ : v₀ ∈ S) (hclosed : ∀ ⦃a b : V⦄, a ∈ S → G.Adj a b → b ∈ S) :
    ∀ x : V, x ∈ S := by
  intro x
  obtain ⟨p⟩ := hconn v₀ x
  induction p with
  | nil => exact hv₀
  | cons hadj _ ih => exact ih (hclosed hv₀ hadj)

/-- Characterization of connected `1`-metamour-regular graphs: a finite connected graph `G` is
`1`-metamour-regular if and only if `Fintype.card V ≥ 4` is even and either `G ≃g pathGraph 4` or
`G = (⊤ : SimpleGraph V).deleteEdges μ` for some perfect matching `μ` of `⊤`. -/
theorem isMetamourRegular_one_iff [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    IsMetamourRegular G 1 ↔
      4 ≤ Fintype.card V ∧ Even (Fintype.card V) ∧
        (Nonempty (G ≃g pathGraph 4) ∨
          ∃ μ : Set (Sym2 V),
            IsPerfectEdgeMatching (⊤ : SimpleGraph V) μ ∧
              G = (⊤ : SimpleGraph V).deleteEdges μ) := by
  refine ⟨fun hreg ↦ ?_, fun ⟨hcard, _, hcases⟩ ↦ ?_⟩
  · obtain ⟨heven, hM_pm⟩ := even_and_isPerfectEdgeMatching_of_isMetamourRegular_one hreg
    have huniq : ∀ x : V, ∃! y : V, IsMetamour G x y :=
      fun x ↦ metamourDegree_eq_one_iff.mp (isMetamourRegular_iff.mp hreg x)
    let μfn : V → V := fun x ↦ (huniq x).choose
    have hμ_mm : ∀ x : V, IsMetamour G x (μfn x) := fun x ↦ (huniq x).choose_spec.1
    have hμ_eq : ∀ {x y : V}, IsMetamour G x y → y = μfn x :=
      fun {x y} hxy ↦ (huniq x).choose_spec.2 y hxy
    have hμ_inv : ∀ x : V, μfn (μfn x) = x := fun x ↦ (hμ_eq (hμ_mm x).symm).symm
    have hcard4 : 4 ≤ Fintype.card V := by
      classical
      obtain ⟨v₀⟩ := hconn.nonempty
      obtain ⟨hne_vw, _, u, hvu, huw⟩ := isMetamour_iff.mp (hμ_mm v₀)
      have h3 : 3 = ({v₀, μfn v₀, u} : Finset V).card := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact Finset.notMem_singleton.mpr (G.ne_of_adj huw).symm
        · simp [hne_vw, G.ne_of_adj hvu]
      have hle : ({v₀, μfn v₀, u} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      obtain ⟨m, hm⟩ := heven
      omega
    refine ⟨hcard4, heven, ?_⟩
    by_cases hMc : metamourGraph G = Gᶜ
    · refine Or.inr ⟨(metamourGraph G).edgeSet, hM_pm, ?_⟩
      ext x y
      rw [deleteEdges_adj, top_adj, mem_edgeSet, ← compl_adj, hMc, compl_compl]
    · refine Or.inl ?_
      have hex_asym : ∃ u z : V, G.Adj u z ∧ ¬G.Adj (μfn u) z := by
        by_contra hall
        push Not at hall
        apply hMc
        refine le_antisymm (metamourGraph_le_compl G) fun u y huy ↦ ?_
        let S : Set V := {u, μfn u} ∪ G.neighborSet u
        have hS_all : ∀ x : V, x ∈ S := by
          refine subset_of_adj_closed hconn (v₀ := u) (Or.inl (Or.inl rfl)) fun a b ha hab ↦ ?_
          rcases ha with (rfl | rfl) | hua
          · exact Or.inr hab
          · have hub : G.Adj u b := by
              have := hall (μfn u) b hab; rwa [hμ_inv] at this
            exact Or.inr hub
          · by_cases hbu : b = u
            · exact Or.inl (Or.inl hbu)
            · by_cases hub : G.Adj u b
              · exact Or.inr hub
              · have hmm : IsMetamour G u b :=
                  isMetamour_iff.mpr ⟨Ne.symm hbu, hub, a, hua, hab⟩
                exact Or.inl (Or.inr (hμ_eq hmm))
        rw [compl_adj] at huy
        rw [metamourGraph_adj]
        rcases hS_all y with (hyu | hyμ) | hyn
        · exact False.elim (huy.1 hyu.symm)
        · rw [hyμ]; exact hμ_mm u
        · exact False.elim (huy.2 hyn)
      obtain ⟨u, z, huz, hu'z⟩ := hex_asym
      obtain ⟨huu', hnuu', v, huv, hvu'⟩ := isMetamour_iff.mp (hμ_mm u)
      set u' := μfn u
      have hzu : z ≠ u := (G.ne_of_adj huz).symm
      have hzu' : z ≠ u' := by rintro rfl; exact hnuu' huz
      have hzv_ne : z ≠ v := by rintro rfl; exact hu'z hvu'.symm
      have huv_ne : u ≠ v := G.ne_of_adj huv
      have hvu'_ne : v ≠ u' := G.ne_of_adj hvu'
      have hnzv : ¬G.Adj z v := fun hzv ↦ by
        have hmm : IsMetamour G u' z :=
          isMetamour_iff.mpr ⟨hzu'.symm, hu'z, v, hvu'.symm, hzv.symm⟩
        exact hzu ((hμ_eq hmm).trans (hμ_inv u))
      have hzv_mm : IsMetamour G z v :=
        isMetamour_iff.mpr ⟨hzv_ne, hnzv, u, huz.symm, huv⟩
      have hμz : μfn z = v := (hμ_eq hzv_mm).symm
      have hμv : μfn v = z := (hμ_eq hzv_mm.symm).symm
      have hN_z : ∀ w : V, G.Adj z w ↔ w = u := by
        intro w
        refine ⟨fun hzw ↦ by_contra fun hwu ↦ ?_, by rintro rfl; exact huz.symm⟩
        have hwz : w ≠ z := (G.ne_of_adj hzw).symm
        have hwv : w ≠ v := by rintro rfl; exact hnzv hzw
        have hwu' : w ≠ u' := by rintro rfl; exact hu'z hzw.symm
        by_cases huw : G.Adj u w
        · have hnwu' : ¬G.Adj w u' := fun hwu'_adj ↦ by
            have hmm : IsMetamour G u' z :=
              isMetamour_iff.mpr ⟨hzu'.symm, hu'z, w, hwu'_adj.symm, hzw.symm⟩
            exact hzu ((hμ_eq hmm).trans (hμ_inv u))
          have hnwv : ¬G.Adj w v := fun hwv_adj ↦ by
            have hmm : IsMetamour G u' w :=
              isMetamour_iff.mpr ⟨hwu'.symm, fun h ↦ hnwu' h.symm, v, hvu'.symm, hwv_adj.symm⟩
            exact hwu ((hμ_eq hmm).trans (hμ_inv u))
          have hmm : IsMetamour G v w :=
            isMetamour_iff.mpr ⟨hwv.symm, fun h ↦ hnwv h.symm, u, huv.symm, huw⟩
          exact hwz ((hμ_eq hmm).trans hμv)
        · have hmm : IsMetamour G u w :=
            isMetamour_iff.mpr ⟨Ne.symm hwu, huw, z, huz, hzw⟩
          exact hwu' (hμ_eq hmm)
      have hN_u : ∀ y : V, G.Adj u y ↔ y = z ∨ y = v := by
        intro y
        refine ⟨fun huy ↦ ?_, ?_⟩
        · by_cases hyz : y = z
          · exact Or.inl hyz
          · have hnzy : ¬G.Adj z y := fun hzy ↦ G.ne_of_adj huy ((hN_z y).mp hzy).symm
            have hmm : IsMetamour G z y :=
              isMetamour_iff.mpr ⟨Ne.symm hyz, hnzy, u, huz.symm, huy⟩
            exact Or.inr ((hμ_eq hmm).trans hμz)
        · rintro (rfl | rfl)
          · exact huz
          · exact huv
      have hN_v : ∀ y : V, G.Adj v y ↔ y = u ∨ y = u' := by
        intro y
        refine ⟨fun hvy ↦ ?_, ?_⟩
        · by_cases hyu : y = u
          · exact Or.inl hyu
          · have hyz : y ≠ z := by rintro rfl; exact hnzv hvy.symm
            have hyv : y ≠ v := (G.ne_of_adj hvy).symm
            have hnuy : ¬G.Adj u y := fun huy ↦ ((hN_u y).mp huy).elim hyz hyv
            have hmm : IsMetamour G u y :=
              isMetamour_iff.mpr ⟨Ne.symm hyu, hnuy, v, huv, hvy⟩
            exact Or.inr (hμ_eq hmm)
        · rintro (rfl | rfl)
          · exact huv.symm
          · exact hvu'
      have hN_u' : ∀ y : V, G.Adj u' y ↔ y = v := by
        intro y
        refine ⟨fun hu'y ↦ by_contra fun hyv ↦ ?_, by rintro rfl; exact hvu'.symm⟩
        have hyu' : y ≠ u' := (G.ne_of_adj hu'y).symm
        have hyu : y ≠ u := by rintro rfl; exact hnuu' hu'y.symm
        have hyz : y ≠ z := by rintro rfl; exact hu'z hu'y
        have hnvy : ¬G.Adj v y := fun hvy ↦ ((hN_v y).mp hvy).elim hyu hyu'
        have hmm : IsMetamour G v y :=
          isMetamour_iff.mpr ⟨Ne.symm hyv, hnvy, u', hvu', hu'y⟩
        exact hyz ((hμ_eq hmm).trans hμv)
      have hall4 : ∀ x : V, x ∈ ({z, u, v, u'} : Set V) := by
        refine subset_of_adj_closed hconn (v₀ := z) (by simp) fun a b ha hab ↦ ?_
        rcases ha with rfl | rfl | rfl | rfl
        · rw [(hN_z b).mp hab]; simp
        · rcases (hN_u b).mp hab with rfl | rfl <;> simp
        · rcases (hN_v b).mp hab with rfl | rfl <;> simp
        · rw [(hN_u' b).mp hab]; simp
      let f : Fin 4 → V := ![z, u, v, u']
      have hf_inj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [f, hzu.symm, hzv_ne.symm, hzu'.symm, huv_ne.symm, huu'.symm, hvu'_ne.symm]
      have hf_surj : Function.Surjective f := fun x ↦ by
        rcases hall4 x with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      let e4 : Fin 4 ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      have hadj4 : ∀ i j : Fin 4, G.Adj (e4 i) (e4 j) ↔ (pathGraph 4).Adj i j := by
        intro i j
        change G.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j
        have hnzv' : ¬G.Adj v z := fun h ↦ hnzv h.symm
        have hnu'z' : ¬G.Adj z u' := fun h ↦ hu'z h.symm
        have hnuu'' : ¬G.Adj u' u := fun h ↦ hnuu' h.symm
        fin_cases i <;> fin_cases j <;>
          simp [f, pathGraph_adj, huz, huz.symm, huv, huv.symm, hvu', hvu'.symm,
            hnzv, hnzv', hu'z, hnu'z', hnuu', hnuu'']
      exact ⟨{
        toEquiv := e4.symm
        map_rel_iff' := by intro a b; simpa using (hadj4 (e4.symm a) (e4.symm b)).symm }⟩
  · rcases hcases with hφ | ⟨μ, hμ, rfl⟩
    · obtain ⟨φ⟩ := hφ
      exact (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_pathGraph_four
    · exact isMetamourRegular_deleteEdges_top_one hcard hμ

/-- On at least `5` vertices, a connected graph `G` is `1`-metamour-regular if and only if its
metamour graph equals its complement and is `1`-regular. -/
theorem isMetamourRegular_one_iff_compl [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 5 ≤ Fintype.card V) :
    IsMetamourRegular G 1 ↔ metamourGraph G = Gᶜ ∧ (metamourGraph G).IsRegularOfDegree 1 := by
  refine ⟨fun hreg ↦ ?_, fun ⟨_, hreg1⟩ ↦
    isMetamourRegular_iff_metamourGraph_isRegularOfDegree.mpr hreg1⟩
  refine ⟨?_, isMetamourRegular_iff_metamourGraph_isRegularOfDegree.mp hreg⟩
  obtain ⟨_, _, hcases⟩ := (isMetamourRegular_one_iff hconn).mp hreg
  rcases hcases with hφ | ⟨μ, hμ, rfl⟩
  · obtain ⟨φ⟩ := hφ
    have h4 : Fintype.card V = 4 := (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 4)
    omega
  · rw [metamourGraph_deleteEdges_top (by omega) hμ.isMatchingSet, compl_deleteEdges_top]

/-! ### 5. Enumeration of Connected and Disconnected $1$-Metamour-Regular Graphs -/

private lemma isPerfectEdgeMatching_of_involution {f : V → V} (hinv : ∀ v, f (f v) = v)
    (hne : ∀ v, f v ≠ v) :
    IsPerfectEdgeMatching (⊤ : SimpleGraph V) {e : Sym2 V | ∃ v : V, e = s(v, f v)} := by
  rw [isPerfectEdgeMatching_iff]
  refine ⟨?_, fun v ↦ ⟨f v, ⟨v, rfl⟩, fun w ⟨u, hu⟩ ↦ ?_⟩⟩
  · rintro _ ⟨v, rfl⟩
    rw [mem_edgeSet, top_adj]; exact (hne v).symm
  · rcases Sym2.eq_iff.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hinv w).symm

private noncomputable def canonicalMatching {n : ℕ} (heven : Even n) : Set (Sym2 (Fin n)) :=
  let m := heven.choose
  let e : Fin (m + m) ≃ Fin n := finCongr heven.choose_spec.symm
  let f : Fin n → Fin n := fun i ↦ e (finSumFinEquiv (Sum.swap (finSumFinEquiv.symm (e.symm i))))
  {edge : Sym2 (Fin n) | ∃ i : Fin n, edge = s(i, f i)}

private lemma isPerfectEdgeMatching_canonicalMatching {n : ℕ} (heven : Even n) :
    IsPerfectEdgeMatching (⊤ : SimpleGraph (Fin n)) (canonicalMatching heven) := by
  dsimp [canonicalMatching]
  set m := heven.choose
  let e : Fin (m + m) ≃ Fin n := finCongr heven.choose_spec.symm
  refine isPerfectEdgeMatching_of_involution (fun i ↦ by simp) (fun i h ↦ ?_)
  have h' : e (finSumFinEquiv (Sum.swap (finSumFinEquiv.symm (e.symm i)))) =
      e (finSumFinEquiv (finSumFinEquiv.symm (e.symm i))) := h.trans (by simp)
  have hswap : Sum.swap (finSumFinEquiv.symm (e.symm i)) = finSumFinEquiv.symm (e.symm i) :=
    finSumFinEquiv.injective (e.injective h')
  cases hx : finSumFinEquiv.symm (e.symm i) <;> rw [hx] at hswap <;> cases hswap

private lemma card_matching_edges_mul_two [Finite V] {μ : Set (Sym2 V)}
    (hμ : IsPerfectEdgeMatching (⊤ : SimpleGraph V) μ) :
    ∃ (π : V → {e : Sym2 V // e ∈ μ}),
      (∀ e : {e : Sym2 V // e ∈ μ}, Nat.card {x : V // π x = e} = 2) ∧
      (∀ x y : V, x ≠ y → (s(x, y) ∈ μ ↔ π x = π y)) := by
  classical
  let _ := Fintype.ofFinite V
  have hu := (isPerfectEdgeMatching_iff.mp hμ).2
  let f : V → V := fun v ↦ (hu v).choose
  have hf_mem : ∀ v, s(v, f v) ∈ μ := fun v ↦ (hu v).choose_spec.1
  have hf_eq : ∀ {v w}, s(v, w) ∈ μ → w = f v := fun {v w} h ↦ (hu v).choose_spec.2 w h
  let π : V → {e : Sym2 V // e ∈ μ} := fun v ↦ ⟨s(v, f v), hf_mem v⟩
  have hiff : ∀ x y : V, x ≠ y → (s(x, y) ∈ μ ↔ π x = π y) := by
    intro x y hxy
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hy : y = f x := hf_eq h
      have hx : x = f y := hf_eq (by rwa [Sym2.eq_swap])
      refine Subtype.ext ?_
      change s(x, f x) = s(y, f y)
      rw [← hy, ← hx, Sym2.eq_swap]
    · have hs : s(x, f x) = s(y, f y) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨_, hfx⟩
      · exact False.elim (hxy rfl)
      · rw [← hfx]; exact hf_mem x
  have hfib_e : ∀ e : {e : Sym2 V // e ∈ μ}, Nat.card {x : V // π x = e} = 2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := ne_of_mem_of_isMatchingSet hμ.isMatchingSet he
    have hb : b = f a := hf_eq he
    have ha : a = f b := hf_eq (by rwa [Sym2.eq_swap])
    have hmem_iff : ∀ x : V, x ∈ ({a, b} : Finset V) ↔ π x = ⟨s(a, b), he⟩ := by
      intro x
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, π]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro (rfl | rfl)
        · rw [← hb]
        · rw [← ha, Sym2.eq_swap]
      · rcases Sym2.eq_iff.mp hx with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype ({a, b} : Finset V) hmem_iff,
      Finset.card_pair hab]
  exact ⟨π, hfib_e, hiff⟩

private lemma nonempty_iso_deleteEdges_of_isPerfectEdgeMatching [Fintype V] [Fintype W]
    {μ₁ : Set (Sym2 V)} {μ₂ : Set (Sym2 W)} (hcard : Fintype.card V = Fintype.card W)
    (h₁ : IsPerfectEdgeMatching (⊤ : SimpleGraph V) μ₁)
    (h₂ : IsPerfectEdgeMatching (⊤ : SimpleGraph W) μ₂) :
    Nonempty ((⊤ : SimpleGraph V).deleteEdges μ₁ ≃g (⊤ : SimpleGraph W).deleteEdges μ₂) := by
  classical
  obtain ⟨π₁, hfib₁, hiff₁⟩ := card_matching_edges_mul_two h₁
  obtain ⟨π₂, hfib₂, hiff₂⟩ := card_matching_edges_mul_two h₂
  have hc₁ : Fintype.card V = Fintype.card {e : Sym2 V // e ∈ μ₁} * 2 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.sigmaFiberEquiv π₁), Nat.card_sigma]
    simp_rw [hfib₁]
    simp
  have hc₂ : Fintype.card W = Fintype.card {e : Sym2 W // e ∈ μ₂} * 2 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.sigmaFiberEquiv π₂), Nat.card_sigma]
    simp_rw [hfib₂]
    simp
  have hcE : Fintype.card {e : Sym2 V // e ∈ μ₁} = Fintype.card {e : Sym2 W // e ∈ μ₂} := by
    omega
  let eE : {e : Sym2 V // e ∈ μ₁} ≃ {e : Sym2 W // e ∈ μ₂} := Fintype.equivOfCardEq hcE
  let eFib : ∀ e, {x : V // π₁ x = e} ≃ {y : W // π₂ y = eE e} := fun e ↦
    Fintype.equivOfCardEq (by
      simp_rw [← Nat.card_eq_fintype_card]; exact (hfib₁ e).trans (hfib₂ (eE e)).symm)
  let eVW : V ≃ W :=
    (Equiv.sigmaFiberEquiv π₁).symm.trans ((Equiv.sigmaCongr eE eFib).trans
      (Equiv.sigmaFiberEquiv π₂))
  have hπ : ∀ x : V, π₂ (eVW x) = eE (π₁ x) := fun x ↦ (eFib (π₁ x) ⟨x, rfl⟩).2
  refine ⟨{
    toEquiv := eVW
    map_rel_iff' := fun {a b} ↦ by
      rw [deleteEdges_adj, deleteEdges_adj, top_adj, top_adj, eVW.injective.ne_iff]
      refine and_congr_right fun hab ↦ not_congr ?_
      rw [hiff₂ (eVW a) (eVW b) (eVW.injective.ne hab), hiff₁ a b hab, hπ a, hπ b,
        eE.apply_eq_iff_eq] }⟩

private lemma not_nonempty_iso_pathGraph_four_deleteEdges {μ : Set (Sym2 V)}
    (hμ : IsPerfectEdgeMatching (⊤ : SimpleGraph V) μ) :
    ¬Nonempty ((⊤ : SimpleGraph V).deleteEdges μ ≃g pathGraph 4) := by
  rintro ⟨φ⟩
  classical
  let _ : Fintype V := Fintype.ofEquiv (Fin 4) φ.toEquiv.symm
  have hcard : Fintype.card V = 4 := (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 4)
  let x : V := φ.symm 0
  obtain ⟨y, _, hy_uniq⟩ := (isPerfectEdgeMatching_iff.mp hμ).2 x
  obtain ⟨z₁, hz₁x, hz₁y⟩ := exists_vert_ne_pair (by omega) x y
  have hlt : ({x, y, z₁} : Finset V).card < (Finset.univ : Finset V).card := by
    have hle : ({x, y, z₁} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le x {y, z₁}).trans (Nat.succ_le_succ (Finset.card_insert_le y {z₁}))
    rw [Finset.card_univ, hcard]; omega
  obtain ⟨z₂, _, hz₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₂
  obtain ⟨hz₂x, hz₂y, hz₂z₁⟩ := hz₂
  have hadj₁ : ((⊤ : SimpleGraph V).deleteEdges μ).Adj x z₁ :=
    deleteEdges_adj.mpr ⟨by simp [Ne.symm hz₁x], fun h ↦ hz₁y (hy_uniq z₁ h)⟩
  have hadj₂ : ((⊤ : SimpleGraph V).deleteEdges μ).Adj x z₂ :=
    deleteEdges_adj.mpr ⟨by simp [Ne.symm hz₂x], fun h ↦ hz₂y (hy_uniq z₂ h)⟩
  have hp₁ : (pathGraph 4).Adj 0 (φ z₁) := by
    have := φ.map_adj_iff.mpr hadj₁; rwa [φ.apply_symm_apply] at this
  have hp₂ : (pathGraph 4).Adj 0 (φ z₂) := by
    have := φ.map_adj_iff.mpr hadj₂; rwa [φ.apply_symm_apply] at this
  have h0 : ∀ i : Fin 4, (pathGraph 4).Adj 0 i → i = 1 := by decide
  exact hz₂z₁ (φ.injective ((h0 _ hp₂).trans (h0 _ hp₁).symm))

/-- There are no connected `1`-metamour-regular graphs on `0` vertices. -/
@[simp] theorem countConnectedMetamourRegular_one_zero :
    countConnectedMetamourRegular 1 0 = 0 := by
  rw [countConnectedMetamourRegular_def]
  have : IsEmpty {g : UnlabeledGraph 0 // g.Connected ∧ g.IsMetamourRegular 1} :=
    ⟨fun ⟨g, hg, _⟩ ↦ Quotient.inductionOn g
      (fun G hG ↦ Fin.elim0 ((UnlabeledGraph.connected_mk G).mp hG).nonempty.some) hg⟩
  simp

/-- For odd `n`, there are no connected `1`-metamour-regular graphs on `n` vertices. -/
theorem countConnectedMetamourRegular_one_of_odd {n : ℕ} (hn : Odd n) :
    countConnectedMetamourRegular 1 n = 0 := by
  rw [countConnectedMetamourRegular_def]
  have : IsEmpty {g : UnlabeledGraph n // g.Connected ∧ g.IsMetamourRegular 1} :=
    ⟨fun ⟨g, _, hreg⟩ ↦ Quotient.inductionOn g (fun G hG ↦ by
      have hev := even_card_of_isMetamourRegular_odd odd_one
        ((UnlabeledGraph.isMetamourRegular_mk G 1).mp hG)
      rw [Fintype.card_fin] at hev
      exact (Nat.not_even_iff_odd.mpr hn) hev) hreg⟩
  simp

/-- On `2` vertices, there are no connected `1`-metamour-regular graphs. -/
theorem countConnectedMetamourRegular_one_two : countConnectedMetamourRegular 1 2 = 0 := by
  rw [countConnectedMetamourRegular_def]
  have : IsEmpty {g : UnlabeledGraph 2 // g.Connected ∧ g.IsMetamourRegular 1} :=
    ⟨fun ⟨g, hc, hr⟩ ↦ Quotient.inductionOn g (fun G hGc hGr ↦ by
      have h4 := ((isMetamourRegular_one_iff ((UnlabeledGraph.connected_mk G).mp hGc)).mp
        ((UnlabeledGraph.isMetamourRegular_mk G 1).mp hGr)).1
      rw [Fintype.card_fin] at h4; omega) hc hr⟩
  simp

/-- On `4` vertices, there are exactly `2` unlabeled connected `1`-metamour-regular graphs
(`pathGraph 4` and `cycleGraph 4`). -/
theorem countConnectedMetamourRegular_one_four : countConnectedMetamourRegular 1 4 = 2 := by
  rw [countConnectedMetamourRegular_def]
  have hev4 : Even 4 := by decide
  have hμ4 := isPerfectEdgeMatching_canonicalMatching hev4
  let G₄ : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges (canonicalMatching hev4)
  let x₁ : {g : UnlabeledGraph 4 // g.Connected ∧ g.IsMetamourRegular 1} :=
    ⟨Quotient.mk (isoSetoid (Fin 4)) (pathGraph 4),
      ⟨(UnlabeledGraph.connected_mk _).mpr connected_pathGraph_four,
       (UnlabeledGraph.isMetamourRegular_mk _ 1).mpr isMetamourRegular_pathGraph_four⟩⟩
  let x₂ : {g : UnlabeledGraph 4 // g.Connected ∧ g.IsMetamourRegular 1} :=
    ⟨Quotient.mk (isoSetoid (Fin 4)) G₄,
      ⟨(UnlabeledGraph.connected_mk _).mpr
         (connected_deleteEdges_top_of_three_le (by decide) hμ4.isMatchingSet),
       (UnlabeledGraph.isMetamourRegular_mk _ 1).mpr
         (isMetamourRegular_deleteEdges_top_one (by decide) hμ4)⟩⟩
  have hne12 : x₁ ≠ x₂ := fun h ↦ by
    have hmk : Quotient.mk (isoSetoid (Fin 4)) (pathGraph 4) =
        Quotient.mk (isoSetoid (Fin 4)) G₄ := congrArg Subtype.val h
    obtain ⟨φ⟩ := UnlabeledGraph.mk_eq_mk_iff.mp hmk
    exact not_nonempty_iso_pathGraph_four_deleteEdges hμ4 ⟨φ.symm⟩
  have htwo : ∀ x : {g : UnlabeledGraph 4 // g.Connected ∧ g.IsMetamourRegular 1},
      x = x₁ ∨ x = x₂ := by
    rintro ⟨g, hgc, hgr⟩
    refine Quotient.inductionOn g (fun G hGc hGr ↦ ?_) hgc hgr
    rw [UnlabeledGraph.connected_mk] at hGc
    rw [UnlabeledGraph.isMetamourRegular_mk] at hGr
    obtain ⟨_, _, hcases⟩ := (isMetamourRegular_one_iff hGc).mp hGr
    rcases hcases with hφ | ⟨μ, hμ, rfl⟩
    · exact Or.inl (Subtype.ext (UnlabeledGraph.mk_eq_mk_iff.mpr hφ))
    · exact Or.inr (Subtype.ext (UnlabeledGraph.mk_eq_mk_iff.mpr
        (nonempty_iso_deleteEdges_of_isPerfectEdgeMatching rfl hμ hμ4)))
  let eBool : Bool ≃ {g : UnlabeledGraph 4 // g.Connected ∧ g.IsMetamourRegular 1} :=
    Equiv.ofBijective (fun b ↦ if b then x₁ else x₂) ⟨by
      rintro (_ | _) (_ | _) h <;> simp_all,
      fun x ↦ (htwo x).elim (fun hx ↦ ⟨true, hx.symm⟩) (fun hx ↦ ⟨false, hx.symm⟩)⟩
  rw [← Nat.card_congr eBool]; simp

/-- For even `n ≥ 6`, there is a unique unlabeled connected `1`-metamour-regular graph on `n`
vertices (the cocktail-party graph). -/
theorem countConnectedMetamourRegular_one_of_even_six_le {n : ℕ} (heven : Even n) (hn : 6 ≤ n) :
    countConnectedMetamourRegular 1 n = 1 := by
  rw [countConnectedMetamourRegular_def]
  have hμ0 := isPerfectEdgeMatching_canonicalMatching heven
  let G₀ : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin n)).deleteEdges (canonicalMatching heven)
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  let x₀ : {g : UnlabeledGraph n // g.Connected ∧ g.IsMetamourRegular 1} :=
    ⟨Quotient.mk (isoSetoid (Fin n)) G₀,
      ⟨(UnlabeledGraph.connected_mk _).mpr
         (connected_deleteEdges_top_of_three_le (by omega) hμ0.isMatchingSet),
       (UnlabeledGraph.isMetamourRegular_mk _ 1).mpr
         (isMetamourRegular_deleteEdges_top_one (by omega) hμ0)⟩⟩
  refine Nat.card_eq_one_iff_exists.mpr ⟨x₀, fun ⟨g, hgc, hgr⟩ ↦ Subtype.ext ?_⟩
  change g = Quotient.mk (isoSetoid (Fin n)) G₀
  refine Quotient.inductionOn g (fun G hGc hGr ↦ ?_) hgc hgr
  rw [UnlabeledGraph.connected_mk] at hGc
  rw [UnlabeledGraph.isMetamourRegular_mk] at hGr
  obtain ⟨_, _, hcases⟩ := (isMetamourRegular_one_iff hGc).mp hGr
  rcases hcases with hφ | ⟨μ, hμ, rfl⟩
  · obtain ⟨φ⟩ := hφ
    have h4 : n = 4 :=
      hcard.symm.trans ((Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 4))
    omega
  · exact UnlabeledGraph.mk_eq_mk_iff.mpr
      (nonempty_iso_deleteEdges_of_isPerfectEdgeMatching rfl hμ hμ0)

/-- Values of $m_{=1}(n)$ for $1 \le n \le 10$. -/
theorem countConnectedMetamourRegular_one_small :
    List.map (countConnectedMetamourRegular 1) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] =
      [0, 0, 0, 2, 0, 1, 0, 1, 0, 1] := by
  have hodd : ∀ m, Odd m → countConnectedMetamourRegular 1 m = 0 :=
    fun _ ↦ countConnectedMetamourRegular_one_of_odd
  have hev : ∀ m, Even m → 6 ≤ m → countConnectedMetamourRegular 1 m = 1 :=
    fun _ ↦ countConnectedMetamourRegular_one_of_even_six_le
  simp only [List.map_cons, List.map_nil, countConnectedMetamourRegular_one_two,
    countConnectedMetamourRegular_one_four,
    hodd 1 (by decide), hodd 3 (by decide), hodd 5 (by decide), hodd 7 (by decide),
    hodd 9 (by decide), hev 6 (by decide) (by decide), hev 8 (by decide) (by decide),
    hev 10 (by decide) (by decide)]

/-! ### 6. Disconnected $1$-Metamour-Regular Graphs and Marked Partitions -/

/-- For odd `m`, there are no `1`-metamour-regular graphs on `m` vertices. -/
theorem countMetamourRegular_one_of_odd {m : ℕ} (hm : Odd m) :
    countMetamourRegular 1 m = 0 := by
  rw [countMetamourRegular_def]
  have : IsEmpty {g : UnlabeledGraph m // g.IsMetamourRegular 1} :=
    ⟨fun ⟨g, hreg⟩ ↦ Quotient.inductionOn g (fun G hG ↦ by
      have hev := even_card_of_isMetamourRegular_odd odd_one
        ((UnlabeledGraph.isMetamourRegular_mk G 1).mp hG)
      rw [Fintype.card_fin] at hev
      exact (Nat.not_even_iff_odd.mpr hm) hev) hreg⟩
  simp

private noncomputable def oneRegHalfPartition {n : ℕ} (G : SimpleGraph (Fin (2 * n)))
    (hG : IsMetamourRegular G 1) : {q : n.Partition // ∀ x ∈ q.parts, 2 ≤ x} := by
  classical
  have hcomp : ∀ C : G.ConnectedComponent,
      4 ≤ Nat.card C ∧ Even (Nat.card C) := fun C ↦ by
    have hC := (isMetamourRegular_one_iff C.connected_toSimpleGraph).mp
      (isMetamourRegular_iff_forall_connectedComponent.mp hG C)
    rw [← Nat.card_eq_fintype_card] at hC
    exact ⟨hC.1, hC.2.1⟩
  refine ⟨{
    parts := (compUniv G).val.map fun C : G.ConnectedComponent ↦ Nat.card C / 2
    parts_pos := fun {m} hm ↦ by
      obtain ⟨C, _, rfl⟩ := Multiset.mem_map.mp hm
      have := (hcomp C).1; omega
    parts_sum := by
      rw [compUniv_eq_univ, ← Finset.sum_eq_multiset_sum]
      have htot : (∑ C : G.ConnectedComponent, Nat.card C) = 2 * n := by
        rw [← Nat.card_sigma]
        exact (Nat.card_congr (sigmaSumComponentIso G).toEquiv).trans (Nat.card_fin _)
      have h2 : ∀ C : G.ConnectedComponent, 2 * (Nat.card C / 2) = Nat.card C := fun C ↦ by
        obtain ⟨k, hk⟩ := (hcomp C).2; omega
      have hmul : 2 * ∑ C : G.ConnectedComponent, Nat.card C / 2 = 2 * n := by
        rw [Finset.mul_sum]; simp only [h2]; exact htot
      omega }, fun x hx ↦ ?_⟩
  obtain ⟨C, _, rfl⟩ := Multiset.mem_map.mp hx
  have := (hcomp C).1; omega

private noncomputable def oneRegPathFourCount {n : ℕ} (G : SimpleGraph (Fin (2 * n))) : ℕ :=
  Nat.card {C : G.ConnectedComponent // Nonempty (C.toSimpleGraph ≃g pathGraph 4)}

private lemma oneRegPathFourCount_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin (2 * n)))
    [Fintype G.ConnectedComponent]
    [DecidablePred fun C : G.ConnectedComponent ↦ Nonempty (C.toSimpleGraph ≃g pathGraph 4)] :
    oneRegPathFourCount G =
      (Finset.univ.filter fun C : G.ConnectedComponent ↦
        Nonempty (C.toSimpleGraph ≃g pathGraph 4)).card := by
  rw [oneRegPathFourCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma oneRegPathFourCount_le {n : ℕ} (G : SimpleGraph (Fin (2 * n)))
    (hG : IsMetamourRegular G 1) :
    oneRegPathFourCount G ≤ (oneRegHalfPartition G hG).1.parts.count 2 := by
  classical
  rw [oneRegPathFourCount_eq_card_filter]
  have hparts : (oneRegHalfPartition G hG).1.parts =
      (Finset.univ : Finset G.ConnectedComponent).val.map
        (fun C : G.ConnectedComponent ↦ Nat.card C / 2) := by
    dsimp [oneRegHalfPartition]; rw [compUniv_eq_univ]
  rw [hparts, multiset_count_univ_map]
  refine Finset.card_le_card fun C hC ↦ ?_
  rw [Finset.mem_filter] at hC ⊢
  obtain ⟨φ⟩ := hC.2
  have h4 : Nat.card C = 4 := (Nat.card_congr φ.toEquiv).trans (Nat.card_fin 4)
  exact ⟨Finset.mem_univ C, by omega⟩

private noncomputable def oneRegToPair {n : ℕ}
    (G : SimpleGraph (Fin (2 * n))) (hG : IsMetamourRegular G 1) :
    Σ q : {q : n.Partition // ∀ x ∈ q.parts, 2 ≤ x}, Fin (q.1.parts.count 2 + 1) :=
  ⟨oneRegHalfPartition G hG,
    ⟨oneRegPathFourCount G, Nat.lt_succ_of_le (oneRegPathFourCount_le G hG)⟩⟩

private lemma oneRegToPair_congr {n : ℕ} {G₁ G₂ : SimpleGraph (Fin (2 * n))}
    (h₁ : IsMetamourRegular G₁ 1) (h₂ : IsMetamourRegular G₂ 1) (φ : G₁ ≃g G₂) :
    oneRegToPair G₁ h₁ = oneRegToPair G₂ h₂ := by
  classical
  have hq : oneRegHalfPartition G₁ h₁ = oneRegHalfPartition G₂ h₂ := by
    apply Subtype.ext; ext1; dsimp [oneRegHalfPartition]
    rw [compUniv_eq_univ, compUniv_eq_univ]
    have hmap : (Finset.univ : Finset G₂.ConnectedComponent).val =
        (Finset.univ : Finset G₁.ConnectedComponent).val.map φ.connectedComponentEquiv :=
      congrArg Finset.val (Finset.map_univ_equiv φ.connectedComponentEquiv).symm
    rw [hmap, Multiset.map_map]; congr 1; ext C; dsimp
    exact congrArg (· / 2) (Nat.card_congr (C.isoEquivSupp φ))
  have hs : oneRegPathFourCount G₁ = oneRegPathFourCount G₂ := by
    rw [oneRegPathFourCount_eq_card_filter, oneRegPathFourCount_eq_card_filter]
    refine Finset.card_bij (fun C _ ↦ φ.connectedComponentEquiv C)
      (fun C hC ↦ ?_) (fun _ _ _ _ h ↦ φ.connectedComponentEquiv.injective h) (fun D hD ↦ ?_)
    · rw [Finset.mem_filter] at hC ⊢; obtain ⟨ψ⟩ := hC.2
      exact ⟨Finset.mem_univ _, ⟨(isoConnectedComponentToSimpleGraph φ C).symm.trans ψ⟩⟩
    · rw [Finset.mem_filter] at hD; obtain ⟨ψ⟩ := hD.2
      refine ⟨φ.connectedComponentEquiv.symm D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        φ.connectedComponentEquiv.apply_symm_apply D⟩
      have hsymm : φ.symm.connectedComponentEquiv D = φ.connectedComponentEquiv.symm D := by
        rw [Iso.connectedComponentEquiv_symm]
      rw [← hsymm]; exact ⟨(isoConnectedComponentToSimpleGraph φ.symm D).symm.trans ψ⟩
  exact Sigma.ext hq (Fin.heq_ext_iff (congrArg (fun q ↦ q.1.parts.count 2 + 1) hq) |>.mpr hs)

private noncomputable def unlabeledOneRegMap (n : ℕ) :
    {g : UnlabeledGraph (2 * n) // g.IsMetamourRegular 1} →
      Σ q : {q : n.Partition // ∀ x ∈ q.parts, 2 ≤ x}, Fin (q.1.parts.count 2 + 1) :=
  fun ⟨g, hg⟩ ↦ Quotient.hrecOn g
    (fun G hG ↦ oneRegToPair G ((UnlabeledGraph.isMetamourRegular_mk G 1).mp hG))
    (fun G₁ G₂ ⟨φ⟩ ↦ Function.hfunext
      (propext ((UnlabeledGraph.isMetamourRegular_mk G₁ 1).trans
        ((iso_isMetamourRegular_iff φ).trans (UnlabeledGraph.isMetamourRegular_mk G₂ 1).symm)))
      fun h₁ h₂ _ ↦ heq_of_eq (oneRegToPair_congr
        ((UnlabeledGraph.isMetamourRegular_mk G₁ 1).mp h₁)
        ((UnlabeledGraph.isMetamourRegular_mk G₂ 1).mp h₂) φ)) hg

private lemma unlabeledOneRegMap_injective {n : ℕ} :
    Function.Injective (unlabeledOneRegMap n) := by
  classical
  rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq
  refine Subtype.ext ?_; change g₁ = g₂
  refine Quotient.inductionOn₂ g₁ g₂ (fun G₁ G₂ h₁' h₂' hp ↦ ?_) hg₁ hg₂ heq
  have h₁ : IsMetamourRegular G₁ 1 := (UnlabeledGraph.isMetamourRegular_mk G₁ 1).mp h₁'
  have h₂ : IsMetamourRegular G₂ 1 := (UnlabeledGraph.isMetamourRegular_mk G₂ 1).mp h₂'
  change oneRegToPair G₁ h₁ = oneRegToPair G₂ h₂ at hp
  have hq_parts : (oneRegHalfPartition G₁ h₁).1.parts = (oneRegHalfPartition G₂ h₂).1.parts :=
    congrArg (fun x ↦ x.1.1.parts) hp
  have hs_eq : oneRegPathFourCount G₁ = oneRegPathFourCount G₂ :=
    (Fin.heq_ext_iff (congrArg (fun q ↦ q.1.parts.count 2 + 1) (Sigma.mk.inj_iff.mp hp).1)).mp
      (Sigma.mk.inj_iff.mp hp).2
  let tag₁ : G₁.ConnectedComponent → ℕ × Bool := fun C ↦
    (Nat.card C / 2, decide (Nonempty (C.toSimpleGraph ≃g pathGraph 4)))
  let tag₂ : G₂.ConnectedComponent → ℕ × Bool := fun C ↦
    (Nat.card C / 2, decide (Nonempty (C.toSimpleGraph ≃g pathGraph 4)))
  have htag_eq :
      (Finset.univ : Finset G₁.ConnectedComponent).val.map tag₁ =
        (Finset.univ : Finset G₂.ConnectedComponent).val.map tag₂ := by
    refine Multiset.ext.mpr fun ⟨m, b⟩ ↦ ?_
    have hc1 : ∀ (G : SimpleGraph (Fin (2 * n))) (hG : IsMetamourRegular G 1),
        ((Finset.univ : Finset G.ConnectedComponent).val.map
          fun C : G.ConnectedComponent ↦
            (Nat.card C / 2, decide (Nonempty (C.toSimpleGraph ≃g pathGraph 4)))).count (m, b) =
          if m = 2 then
            if b then oneRegPathFourCount G
            else (oneRegHalfPartition G hG).1.parts.count 2 - oneRegPathFourCount G
          else if b then 0 else (oneRegHalfPartition G hG).1.parts.count m := by
      intro G hG; rw [multiset_count_univ_map]
      have hp4_imp : ∀ C : G.ConnectedComponent,
          Nonempty (C.toSimpleGraph ≃g pathGraph 4) → Nat.card C / 2 = 2 := by
        rintro C ⟨ψ⟩
        have h4 : Nat.card C = 4 := (Nat.card_congr ψ.toEquiv).trans (Nat.card_fin 4)
        omega
      have hparts : (oneRegHalfPartition G hG).1.parts =
          (Finset.univ : Finset G.ConnectedComponent).val.map
            (fun C : G.ConnectedComponent ↦ Nat.card C / 2) := by
        dsimp [oneRegHalfPartition]; rw [compUniv_eq_univ]
      split_ifs with hm2 hb hb
      · subst hm2 hb; rw [oneRegPathFourCount_eq_card_filter]
        congr 1; ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          decide_eq_true_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp4_imp C h, h⟩⟩
      · subst hm2; rw [hparts, multiset_count_univ_map, oneRegPathFourCount_eq_card_filter]
        have hs_sub : (Finset.univ.filter fun C : G.ConnectedComponent ↦
            Nonempty (C.toSimpleGraph ≃g pathGraph 4)) ⊆
            (Finset.univ.filter fun C : G.ConnectedComponent ↦ Nat.card C / 2 = 2) := by
          intro C hC; rw [Finset.mem_filter] at hC ⊢; exact ⟨Finset.mem_univ _, hp4_imp C hC.2⟩
        have hdiff : (Finset.univ.filter fun C : G.ConnectedComponent ↦
            (Nat.card C / 2, decide (Nonempty (C.toSimpleGraph ≃g pathGraph 4))) = (2, b)) =
            (Finset.univ.filter fun C : G.ConnectedComponent ↦ Nat.card C / 2 = 2) \
            (Finset.univ.filter fun C : G.ConnectedComponent ↦
              Nonempty (C.toSimpleGraph ≃g pathGraph 4)) := by
          cases b
          · ext C; simp
          · exact False.elim (hb rfl)
        rw [hdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hs_sub]
      · subst hb; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro C _ h; obtain ⟨hmC, hp4⟩ := Prod.mk.inj h
        exact hm2 ((hp4_imp C (of_decide_eq_true hp4)).symm.trans hmC).symm
      · have hb' : b = false := Bool.eq_false_iff.mpr hb
        subst hb'; rw [hparts, multiset_count_univ_map]; congr 1; ext C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          decide_eq_false_iff_not]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hp4 ↦ hm2 (h.symm.trans (hp4_imp C hp4))⟩⟩
    rw [hc1 G₁ h₁, hc1 G₂ h₂, hq_parts, hs_eq]
  obtain ⟨eC, heC⟩ := exists_equiv_of_multiset_map_eq htag_eq
  have hcompIso : ∀ C : G₁.ConnectedComponent,
      Nonempty (C.toSimpleGraph ≃g (eC C).toSimpleGraph) := fun C ↦ by
    have hC₁ := (isMetamourRegular_one_iff C.connected_toSimpleGraph).mp
      (isMetamourRegular_iff_forall_connectedComponent.mp h₁ C)
    have hC₂ := (isMetamourRegular_one_iff (eC C).connected_toSimpleGraph).mp
      (isMetamourRegular_iff_forall_connectedComponent.mp h₂ (eC C))
    have htagC := heC C
    have hhalf : Nat.card (eC C) / 2 = Nat.card C / 2 := (Prod.mk.inj htagC).1
    have hcard_eq : Fintype.card C = Fintype.card (eC C) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hhalf
      obtain ⟨k₁, hk₁⟩ := hC₁.2.1; obtain ⟨k₂, hk₂⟩ := hC₂.2.1; omega
    have hp4_iff : Nonempty (C.toSimpleGraph ≃g pathGraph 4) ↔
        Nonempty ((eC C).toSimpleGraph ≃g pathGraph 4) :=
      decide_eq_decide.mp (Prod.mk.inj htagC).2.symm
    by_cases hp4 : Nonempty (C.toSimpleGraph ≃g pathGraph 4)
    · obtain ⟨ψ₁⟩ := hp4; obtain ⟨ψ₂⟩ := hp4_iff.mp ⟨ψ₁⟩
      exact ⟨ψ₁.trans ψ₂.symm⟩
    · have hp4' : ¬Nonempty ((eC C).toSimpleGraph ≃g pathGraph 4) := fun h ↦ hp4 (hp4_iff.mpr h)
      obtain ⟨μ₁, hμ₁, hG₁C⟩ := hC₁.2.2.resolve_left hp4
      obtain ⟨μ₂, hμ₂, hG₂C⟩ := hC₂.2.2.resolve_left hp4'
      rw [hG₁C, hG₂C]
      exact nonempty_iso_deleteEdges_of_isPerfectEdgeMatching hcard_eq hμ₁ hμ₂
  rw [UnlabeledGraph.mk_eq_mk_iff]
  exact ⟨(sigmaSumComponentIso G₁).symm.trans
    ((sigmaSumReindexIso eC fun C ↦ (hcompIso C).some).trans (sigmaSumComponentIso G₂))⟩

private lemma unlabeledOneRegMap_surjective {n : ℕ} :
    Function.Surjective (unlabeledOneRegMap n) := by
  classical
  rintro ⟨⟨q, hq_ge2⟩, s⟩
  let r : ℕ := q.parts.count 2
  have hs_le : s.val ≤ r := Nat.lt_succ_iff.mp s.isLt
  let l : List ℕ := List.replicate r 2 ++ (q.parts.filter (· ≠ 2)).toList
  have hl_mset : Multiset.ofList l = q.parts := by
    change Multiset.ofList (List.replicate r 2 ++ (q.parts.filter (· ≠ 2)).toList) = q.parts
    rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_toList]
    have hfilt := Multiset.filter_add_not (· = 2) q.parts
    have heq2 : q.parts.filter (· = 2) = Multiset.replicate r 2 := Multiset.filter_eq' q.parts 2
    simpa [heq2, r] using hfilt
  have hl_ge2 : ∀ i : Fin l.length, 2 ≤ l[i.1] := fun i ↦ by
    have hmem : l[i.1] ∈ Multiset.ofList l := Multiset.mem_coe.mpr (List.getElem_mem i.2)
    rw [hl_mset] at hmem; exact hq_ge2 _ hmem
  have hs_len : s.val ≤ l.length := by
    simp only [l, List.length_append, List.length_replicate]; omega
  have hl_two : ∀ i : Fin l.length, i.val < s.val → l[i.1] = 2 := fun i hi ↦ by
    have hi_r : i.val < (List.replicate r 2).length := by simp; omega
    have hget : l[i.1] = (List.replicate r 2)[i.1] := List.getElem_append_left hi_r
    exact hget.trans (List.getElem_replicate hi_r)
  have hev2 : ∀ m : ℕ, Even (2 * m) := fun m ↦ ⟨m, Nat.two_mul m⟩
  let pieceGraph : ∀ i : Fin l.length, SimpleGraph (Fin (2 * l[i.1])) := fun i ↦
    if h : i.val < s.val then
      (pathGraph 4).map (finCongr (by rw [hl_two i h])).toEmbedding
    else
      (⊤ : SimpleGraph (Fin (2 * l[i.1]))).deleteEdges (canonicalMatching (hev2 l[i.1]))
  have hpiece_conn : ∀ i : Fin l.length, (pieceGraph i).Connected := fun i ↦ by
    dsimp [pieceGraph]; split_ifs with h
    · exact (Iso.map (finCongr (by rw [hl_two i h])) (pathGraph 4)).connected_iff.mp
        connected_pathGraph_four
    · have hge := hl_ge2 i
      exact connected_deleteEdges_top_of_three_le (by rw [Fintype.card_fin]; omega)
        (isPerfectEdgeMatching_canonicalMatching _).isMatchingSet
  have hpiece_reg : ∀ i : Fin l.length, IsMetamourRegular (pieceGraph i) 1 := fun i ↦ by
    dsimp [pieceGraph]; split_ifs with h
    · exact (iso_isMetamourRegular_iff
        (Iso.map (finCongr (by rw [hl_two i h])) (pathGraph 4))).mp
        isMetamourRegular_pathGraph_four
    · have hge := hl_ge2 i
      exact isMetamourRegular_deleteEdges_top_one (by rw [Fintype.card_fin]; omega)
        (isPerfectEdgeMatching_canonicalMatching _)
  have hpiece_p4 : ∀ i : Fin l.length,
      Nonempty (pieceGraph i ≃g pathGraph 4) ↔ i.val < s.val := fun i ↦ by
    dsimp [pieceGraph]; split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦
        ⟨(Iso.map (finCongr (by rw [hl_two i h])) (pathGraph 4)).symm⟩⟩
    · exact ⟨fun hp4 ↦ False.elim (not_nonempty_iso_pathGraph_four_deleteEdges
        (isPerfectEdgeMatching_canonicalMatching _) hp4), fun hi ↦ False.elim (h hi)⟩
  have hcard_tot : Fintype.card (Σ i : Fin l.length, Fin (2 * l[i.1])) = 2 * n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, ← Finset.mul_sum]
    rw [fin_sum_getElem l, ← Multiset.sum_coe, hl_mset, q.parts_sum]
  let eFin : (Σ i : Fin l.length, Fin (2 * l[i.1])) ≃ Fin (2 * n) :=
    Fintype.equivFinOfCardEq hcard_tot
  let G : SimpleGraph (Fin (2 * n)) := (sigmaSum pieceGraph).map eFin.toEmbedding
  have φ : sigmaSum pieceGraph ≃g G := Iso.map eFin (sigmaSum pieceGraph)
  have hG_reg : IsMetamourRegular G 1 :=
    (iso_isMetamourRegular_iff φ).mp (isMetamourRegular_sigmaSum_iff.mpr hpiece_reg)
  refine ⟨⟨Quotient.mk (isoSetoid (Fin (2 * n))) G,
    (UnlabeledGraph.isMetamourRegular_mk G 1).mpr hG_reg⟩, ?_⟩
  change oneRegToPair G hG_reg = ⟨⟨q, hq_ge2⟩, s⟩
  obtain ⟨eC, heC⟩ := connectedComponentEquiv_sigmaSum hpiece_conn
  let eCG : Fin l.length ≃ G.ConnectedComponent := eC.trans φ.connectedComponentEquiv
  have hcomp_iso : ∀ i : Fin l.length,
      Nonempty (pieceGraph i ≃g (eCG i).toSimpleGraph) := fun i ↦ by
    obtain ⟨ψ⟩ := heC i
    exact ⟨ψ.trans (isoConnectedComponentToSimpleGraph φ (eC i))⟩
  have hq_out : oneRegHalfPartition G hG_reg = ⟨q, hq_ge2⟩ := by
    apply Subtype.ext; ext1; dsimp [oneRegHalfPartition]; rw [compUniv_eq_univ]
    have hmap : (Finset.univ : Finset G.ConnectedComponent).val =
        (Finset.univ : Finset (Fin l.length)).val.map eCG :=
      congrArg Finset.val (Finset.map_univ_equiv eCG).symm
    rw [hmap, Multiset.map_map, Function.comp_def]
    have hhalf_i : (fun i : Fin l.length ↦ Nat.card (eCG i) / 2) = fun i ↦ l[i.1] := by
      ext i; obtain ⟨ψ⟩ := hcomp_iso i
      have hc : Nat.card (eCG i) = 2 * l[i.1] :=
        (Nat.card_congr ψ.toEquiv.symm).trans (Nat.card_fin _)
      rw [hc]; omega
    rw [hhalf_i, univ_val_map_getElem, hl_mset]
  have hs_out : oneRegPathFourCount G = s.val := by
    rw [oneRegPathFourCount_eq_card_filter]
    have hcard_p4 : (Finset.univ.filter fun C : G.ConnectedComponent ↦
        Nonempty (C.toSimpleGraph ≃g pathGraph 4)).card =
        (Finset.univ.filter fun i : Fin l.length ↦ i.val < s.val).card := by
      refine Finset.card_bij (fun C _ ↦ eCG.symm C) (fun C hC ↦ ?_)
        (fun _ _ _ _ h ↦ eCG.symm.injective h) (fun i hi ↦ ?_)
      · rw [Finset.mem_filter] at hC ⊢
        obtain ⟨ψ₁⟩ := hcomp_iso (eCG.symm C)
        obtain ⟨ψ₂⟩ := hC.2
        have hEq : eCG (eCG.symm C) = C := eCG.apply_symm_apply C
        have hψ₃ : (eCG (eCG.symm C)).toSimpleGraph ≃g C.toSimpleGraph := by
          rw [hEq]
        exact ⟨Finset.mem_univ _, (hpiece_p4 _).mp ⟨ψ₁.trans (hψ₃.trans ψ₂)⟩⟩
      · rw [Finset.mem_filter] at hi
        obtain ⟨ψ₁⟩ := hcomp_iso i
        obtain ⟨ψ₂⟩ := (hpiece_p4 i).mpr hi.2
        exact ⟨eCG i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ψ₁.symm.trans ψ₂⟩⟩,
          eCG.symm_apply_apply i⟩
    rw [hcard_p4]
    refine (Finset.card_bij (fun (i : Fin l.length) hi ↦
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin s.val))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i j _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_).trans (Finset.card_fin s.val)
    exact fun j _ ↦ ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hs_len⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  exact Sigma.ext hq_out
    (Fin.heq_ext_iff (congrArg (fun x ↦ x.1.parts.count 2 + 1) hq_out) |>.mpr hs_out)

private noncomputable def unlabeledOneRegStep1Equiv (n : ℕ) :
    {g : UnlabeledGraph (2 * n) // g.IsMetamourRegular 1} ≃
      Σ q : {q : n.Partition // ∀ x ∈ q.parts, 2 ≤ x}, Fin (q.1.parts.count 2 + 1) :=
  Equiv.ofBijective (unlabeledOneRegMap n)
    ⟨unlabeledOneRegMap_injective, unlabeledOneRegMap_surjective⟩

private noncomputable def partitionAddTwoEquiv (n : ℕ) :
    {q : n.Partition // ∀ x ∈ q.parts, 2 ≤ x} ≃
      {p : (n + 2).Partition // (∀ x ∈ p.parts, 2 ≤ x) ∧ 2 ∈ p.parts} where
  toFun q := ⟨{
    parts := 2 ::ₘ q.1.parts
    parts_pos := fun {i} hi ↦ by
      rcases Multiset.mem_cons.mp hi with rfl | hi'
      · omega
      · exact q.1.parts_pos hi'
    parts_sum := by rw [Multiset.sum_cons, q.1.parts_sum]; omega },
    ⟨fun x hx ↦ by
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · exact q.2 x hx',
     Multiset.mem_cons_self 2 _⟩⟩
  invFun p := ⟨{
    parts := p.1.parts.erase 2
    parts_pos := fun {i} hi ↦ p.1.parts_pos (Multiset.mem_of_mem_erase hi)
    parts_sum := by
      have hcons := Multiset.cons_erase p.2.2
      have hsum : (2 ::ₘ p.1.parts.erase 2).sum = n + 2 := by rw [hcons, p.1.parts_sum]
      rw [Multiset.sum_cons] at hsum; omega },
    fun x hx ↦ p.2.1 x (Multiset.mem_of_mem_erase hx)⟩
  left_inv q := by apply Subtype.ext; ext1; exact Multiset.erase_cons_head 2 q.1.parts
  right_inv p := by apply Subtype.ext; ext1; exact Multiset.cons_erase p.2.2

/-- Explicit bijection between unlabeled `1`-metamour-regular graphs on `2 * n` vertices and
partitions of `n + 2` with smallest part equal to `2` and one part `2` marked. -/
noncomputable def unlabeledOneMetamourRegularEquiv (n : ℕ) :
    {g : UnlabeledGraph (2 * n) // g.IsMetamourRegular 1} ≃
      Σ p : {p : (n + 2).Partition // (∀ x ∈ p.parts, 2 ≤ x) ∧ 2 ∈ p.parts},
        Fin (p.1.parts.count 2) :=
  (unlabeledOneRegStep1Equiv n).trans
    (Equiv.sigmaCongr (partitionAddTwoEquiv n) fun q ↦
      finCongr (by
        change q.1.parts.count 2 + 1 = (2 ::ₘ q.1.parts).count 2
        exact (Multiset.count_cons_self 2 q.1.parts).symm))

/-- The number $m'_{=1}(2n)$ of unlabeled `1`-metamour-regular graphs on `2 * n` vertices equals
the total multiplicity of part `2` across all integer partitions of `n + 2` whose parts are at
least `2`. -/
theorem countMetamourRegular_one_two_mul (n : ℕ) :
    countMetamourRegular 1 (2 * n) =
      ∑ p ∈ (Finset.univ : Finset (n + 2).Partition).filter (fun p ↦ ∀ x ∈ p.parts, 2 ≤ x),
        p.parts.count 2 := by
  classical
  rw [countMetamourRegular_def, Nat.card_congr (unlabeledOneMetamourRegularEquiv n),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsub : (∑ x : {p : (n + 2).Partition // (∀ y ∈ p.parts, 2 ≤ y) ∧ 2 ∈ p.parts},
      x.1.parts.count 2) =
      ∑ p ∈ (Finset.univ : Finset (n + 2).Partition).filter
        (fun p ↦ (∀ y ∈ p.parts, 2 ≤ y) ∧ 2 ∈ p.parts), p.parts.count 2 :=
    Finset.sum_bij (fun x _ ↦ x.1)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub]
  refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
  · rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, hp.2.1⟩
  · rw [Finset.mem_filter] at hp hnot
    push Not at hnot
    exact Multiset.count_eq_zero_of_notMem (hnot (Finset.mem_univ _) hp.2)

end Papers.arxiv_2005_14121
