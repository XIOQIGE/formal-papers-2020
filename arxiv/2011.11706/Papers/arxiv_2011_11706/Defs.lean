module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "An Estimator for Matching
   Size in Low Arboricity Graphs with Two Applications", arXiv:2011.11706,
   https://arxiv.org/abs/2011.11706. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Locally Superior Vertices, Matchings, and Arboricity

This module introduces the core graph-theoretic definitions used throughout our formalization of
Hossein Jowhari, *An Estimator for Matching Size in Low Arboricity Graphs with Two Applications*
(`arXiv:2011.11706`, Sections 1--2):

## Main definitions

* `Papers.arxiv_2011_11706.IsLocallySuperior`: a vertex `u` of a simple graph `G` is locally
  superior if it has a neighbor `v` with `deg(v) ≤ deg(u)` (Definition, `main.tex:215-220`).
* `Papers.arxiv_2011_11706.locallySuperiorSet`,
  `Papers.arxiv_2011_11706.locallySuperiorCount`: the set and cardinality `ℓ(G)` of locally
  superior vertices.
* `Papers.arxiv_2011_11706.matchingSize`: the maximum cardinality `m(G)` of a matching subgraph
  `M : G.Subgraph` with `M.IsMatching`.
* `Papers.arxiv_2011_11706.HasArboricityLE`: edge-partition of `G` into at most `α` pairwise
  edge-disjoint acyclic spanning subgraphs (forests).

## Main results

* `Papers.arxiv_2011_11706.exists_max_matching`: existence of a maximum matching in any finite
  simple graph.
* `Papers.arxiv_2011_11706.matchingSize_le_locallySuperiorCount`: the universal lower bound
  `m(G) ≤ ℓ(G)` (left-hand inequality of Lemma `lem:locally superior`, `main.tex:290-299`).
* `Papers.arxiv_2011_11706.matchingSize_le_two_mul_maximal`: a maximal matching has size at
  least `m(G) / 2` (`main.tex:932-933`).
* `Papers.arxiv_2011_11706.not_augmenting_path_3`,
  `Papers.arxiv_2011_11706.not_augmenting_path_5`,
  `Papers.arxiv_2011_11706.not_augmenting_path_7`: absence of alternating augmenting paths of
  lengths 3, 5, and 7 for a maximum matching.
* `Papers.arxiv_2011_11706.HasArboricityLE.ncard_edgeSet_le`: edge bound `|E| ≤ α |V|` for
  graphs of arboricity at most `α`.
-/

public section

namespace Papers.arxiv_2011_11706

open SimpleGraph

section CoreDefs

variable {V : Type*}

/-- A vertex `u` in a simple graph `G` is **locally superior** if `u` has a neighbor `v` whose
degree is at most the degree of `u` (Definition, `main.tex:215-220`). -/
def IsLocallySuperior (G : SimpleGraph V) (u : V) : Prop :=
  ∃ v : V, G.Adj u v ∧ (G.neighborSet v).ncard ≤ (G.neighborSet u).ncard

/-- Extract a witnessing neighbor of smaller or equal degree from `IsLocallySuperior`. -/
theorem IsLocallySuperior.exists_adj_le {G : SimpleGraph V} {u : V}
    (hu : IsLocallySuperior G u) :
    ∃ v : V, G.Adj u v ∧ (G.neighborSet v).ncard ≤ (G.neighborSet u).ncard := by
  exact hu

/-- No vertex is locally superior in the empty graph `⊥`. -/
@[simp]
theorem not_isLocallySuperior_bot (u : V) : ¬IsLocallySuperior (⊥ : SimpleGraph V) u := by
  rintro ⟨_, huv, -⟩
  exact huv

/-- Characterization of `IsLocallySuperior` using `SimpleGraph.degree` on finite graphs. -/
theorem isLocallySuperior_iff_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) :
    IsLocallySuperior G u ↔ ∃ v : V, G.Adj u v ∧ G.degree v ≤ G.degree u := by
  simp only [IsLocallySuperior, ← G.coe_neighborFinset, Set.ncard_coe_finset,
    G.card_neighborFinset_eq_degree]

/-- The set of locally superior vertices of `G`. -/
def locallySuperiorSet (G : SimpleGraph V) : Set V :=
  {u : V | IsLocallySuperior G u}

/-- Membership in `locallySuperiorSet G`. -/
@[simp]
theorem mem_locallySuperiorSet_iff (G : SimpleGraph V) (u : V) :
    u ∈ locallySuperiorSet G ↔ IsLocallySuperior G u :=
  Iff.rfl

/-- The locally superior set of the empty graph `⊥` is empty. -/
@[simp]
theorem locallySuperiorSet_bot : locallySuperiorSet (⊥ : SimpleGraph V) = ∅ := by
  ext u
  simp [locallySuperiorSet]

/-- The number `ℓ(G)` of locally superior vertices in `G` (Definition, `main.tex:218-220`). -/
noncomputable def locallySuperiorCount (G : SimpleGraph V) : ℕ :=
  (locallySuperiorSet G).ncard

/-- `locallySuperiorCount G` equals `(locallySuperiorSet G).ncard`. -/
theorem locallySuperiorCount_eq_ncard (G : SimpleGraph V) :
    locallySuperiorCount G = (locallySuperiorSet G).ncard := by
  rfl

/-- The locally superior count of the empty graph `⊥` is `0`. -/
@[simp]
theorem locallySuperiorCount_bot : locallySuperiorCount (⊥ : SimpleGraph V) = 0 := by
  simp [locallySuperiorCount]

/-- On a finite type, `locallySuperiorCount G ≤ Fintype.card V`. -/
theorem locallySuperiorCount_le_card [Fintype V] (G : SimpleGraph V) :
    locallySuperiorCount G ≤ Fintype.card V := by
  rw [locallySuperiorCount, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- For every edge of `G`, at least one endpoint is locally superior (`main.tex:297-298`). -/
theorem isLocallySuperior_or_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    IsLocallySuperior G u ∨ IsLocallySuperior G v := by
  rcases le_total (G.neighborSet v).ncard (G.neighborSet u).ncard with hle | hle
  · exact Or.inl ⟨v, h, hle⟩
  · exact Or.inr ⟨u, h.symm, hle⟩

/-- A locally superior vertex has at least one neighbor, hence positive degree in a finite graph. -/
theorem IsLocallySuperior.pos_ncard_neighborSet [Finite V] {G : SimpleGraph V} {u : V}
    (hu : IsLocallySuperior G u) : 0 < (G.neighborSet u).ncard := by
  obtain ⟨v, huv, _⟩ := hu
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, huv⟩

/-- The matching size `m(G)` of a simple graph `G`: the supremum of `M.edgeSet.ncard` over all
matching subgraphs `M : G.Subgraph` (`main.tex:115-120`). -/
noncomputable def matchingSize (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}

/-- A simple graph `G` has **arboricity at most `α`** if its edge set can be partitioned into `α`
pairwise edge-disjoint acyclic spanning subgraphs (forests) (`main.tex:130-131`). -/
def HasArboricityLE (G : SimpleGraph V) (α : ℕ) : Prop :=
  ∃ F : Fin α → SimpleGraph V,
    (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
      Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)

/-- Characterization of `HasArboricityLE G α`. -/
theorem hasArboricityLE_iff (G : SimpleGraph V) (α : ℕ) :
    HasArboricityLE G α ↔
      ∃ F : Fin α → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  rfl

end CoreDefs

section MatchingAPI

variable {V : Type*}

/-- Every edge in a matching subgraph `M` corresponds to two distinct matched vertices, and the
set of matched vertices has cardinality `2 * M.edgeSet.ncard`. -/
theorem isMatching_ncard_verts_eq_two_mul_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset V := M.verts.toFinset
  let E : Finset (Sym2 V) := M.edgeSet.toFinset
  have hS : M.verts.ncard = S.card := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hE : M.edgeSet.ncard = E.card := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  rw [hS, hE]
  have hbij : ∑ e ∈ E, (S.filter fun v ↦ v ∈ e).card = ∑ v ∈ S, (E.filter fun e ↦ v ∈ e).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlhs : ∑ e ∈ E, (S.filter fun v ↦ v ∈ e).card = 2 * E.card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heM : e ∈ M.edgeSet := (Set.mem_toFinset.mp he)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : M.Adj u v := heM
      have hne : u ≠ v := huv.ne
      have hfilt : (S.filter fun w ↦ w ∈ s(u, v)) = {u, v} := by
        ext w
        simp only [Finset.mem_filter, Set.mem_toFinset, Sym2.mem_iff, Finset.mem_insert,
          Finset.mem_singleton, S]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun hw ↦ hw ▸ M.edge_vert huv)
          (fun hw ↦ hw ▸ M.edge_vert huv.symm), h⟩⟩
      rw [hfilt, Finset.card_pair hne]
  have hrhs : ∑ v ∈ S, (E.filter fun e ↦ v ∈ e).card = S.card := by
    calc
      ∑ v ∈ S, (E.filter fun e ↦ v ∈ e).card = ∑ _ ∈ S, 1 := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvM : v ∈ M.verts := Set.mem_toFinset.mp hv
        obtain ⟨w, hvw, huniq⟩ := hM hvM
        have hfilt : (E.filter fun e ↦ v ∈ e) = {s(v, w)} := by
          ext e
          simp only [Finset.mem_filter, Set.mem_toFinset, Finset.mem_singleton, E]
          constructor
          · rintro ⟨he, hve⟩
            induction e using Sym2.ind with
            | _ a b =>
              have hab : M.Adj a b := he
              rcases Sym2.mem_iff.mp hve with rfl | rfl
              · rw [huniq b hab]
              · rw [huniq a hab.symm, Sym2.eq_swap]
          · rintro rfl
            exact ⟨hvw, Sym2.mem_mk_left v w⟩
        rw [hfilt, Finset.card_singleton]
      _ = S.card := by simp
  linarith

/-- The set of matching cardinalities of a finite graph is bounded above by `Nat.card V`. -/
theorem matchingSize_bddAbove [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k} := by
  refine ⟨Nat.card V, ?_⟩
  rintro k ⟨M, hM, rfl⟩
  have h1 := isMatching_ncard_verts_eq_two_mul_ncard_edgeSet hM
  have h2 : M.verts.ncard ≤ Nat.card V := by
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  omega

/-- Every matching subgraph of a finite graph has at most `matchingSize G` edges. -/
theorem ncard_edgeSet_le_matchingSize [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ matchingSize G :=
  le_csSup (matchingSize_bddAbove G) ⟨M, hM, rfl⟩

/-- Every finite simple graph possesses a maximum matching achieving `matchingSize G`. -/
theorem exists_max_matching [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = matchingSize G := by
  have hne : {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}.Nonempty := by
    refine ⟨0, ⊥, ?_, by simp⟩
    intro v hv
    exact False.elim hv
  exact Nat.sSup_mem hne (matchingSize_bddAbove G)

/-- Every finite simple graph satisfies `2 * matchingSize G ≤ Nat.card V`. -/
theorem two_mul_matchingSize_le_card [Finite V] (G : SimpleGraph V) :
    2 * matchingSize G ≤ Nat.card V := by
  obtain ⟨M, hM, hcard⟩ := exists_max_matching G
  rw [← hcard, ← isMatching_ncard_verts_eq_two_mul_ncard_edgeSet hM, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- Monotonicity of `matchingSize` under spanning subgraphs `H ≤ G`. -/
theorem matchingSize_mono [Finite V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    matchingSize H ≤ matchingSize G := by
  obtain ⟨M, hM, hcard⟩ := exists_max_matching H
  let M' : G.Subgraph :=
    { verts := M.verts
      Adj := M.Adj
      adj_sub := fun huv ↦ hHG (M.adj_sub huv)
      edge_vert := M.edge_vert
      symm := M.symm }
  have hM' : M'.IsMatching := hM
  have hedge : M'.edgeSet = M.edgeSet := rfl
  rw [← hcard, ← hedge]
  exact ncard_edgeSet_le_matchingSize hM'

/-- The unique partner `M(v)` of a matched vertex `v ∈ M.verts` in a matching `M`. -/
noncomputable def matchingPartner {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    (v : V) : V := by
  classical
  exact if hv : v ∈ M.verts then Classical.choose (hM hv) else v

/-- For `v ∈ M.verts`, `M` connects `v` to `matchingPartner hM v`. -/
theorem matchingPartner_adj {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) {v : V}
    (hv : v ∈ M.verts) : M.Adj v (matchingPartner hM v) := by
  classical
  simp only [matchingPartner, dite_eq_left hv]
  exact (Classical.choose_spec (hM hv)).1

/-- For `v ∈ M.verts`, `matchingPartner hM v` is adjacent to `v` in `G`. -/
theorem matchingPartner_adj_G {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) {v : V}
    (hv : v ∈ M.verts) : G.Adj v (matchingPartner hM v) :=
  M.adj_sub (matchingPartner_adj hM hv)

/-- For `v ∈ M.verts`, `matchingPartner hM v ∈ M.verts`. -/
theorem matchingPartner_mem {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) {v : V}
    (hv : v ∈ M.verts) : matchingPartner hM v ∈ M.verts :=
  M.edge_vert (matchingPartner_adj hM hv).symm

/-- For `v ∈ M.verts`, `matchingPartner hM v ≠ v`. -/
theorem matchingPartner_ne {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) {v : V}
    (hv : v ∈ M.verts) : matchingPartner hM v ≠ v :=
  (matchingPartner_adj hM hv).ne.symm

/-- Uniqueness of the matching partner: if `M.Adj v w`, then `w = matchingPartner hM v`. -/
theorem eq_matchingPartner_of_adj {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {v w : V} (hvw : M.Adj v w) : w = matchingPartner hM v := by
  classical
  have hv : v ∈ M.verts := M.edge_vert hvw
  simp only [matchingPartner, dite_eq_left hv]
  exact (Classical.choose_spec (hM hv)).2 w hvw

/-- Involution law: `M(M(v)) = v` for every matched vertex `v ∈ M.verts`. -/
theorem matchingPartner_involutive {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {v : V} (hv : v ∈ M.verts) : matchingPartner hM (matchingPartner hM v) = v :=
  (eq_matchingPartner_of_adj hM (matchingPartner_adj hM hv).symm).symm

/-- Injectivity of `matchingPartner hM` on `M.verts`. -/
theorem matchingPartner_injOn {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    Set.InjOn (matchingPartner hM) M.verts := by
  intro u hu v hv heq
  rw [← matchingPartner_involutive hM hu, ← matchingPartner_involutive hM hv, heq]

/-- Helper: two matching edges sharing a vertex are equal. -/
private lemma matching_edge_eq_of_mem {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M.edgeSet) (he₂ : e₂ ∈ M.edgeSet) {v : V}
    (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hab : M.Adj a b := he₁
      have hcd : M.Adj c d := he₂
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
      · have h := (hM (M.edge_vert hab)).unique hab hcd; subst h; rfl
      · have h := (hM (M.edge_vert hab)).unique hab hcd.symm; subst h; exact Sym2.eq_swap
      · have h := (hM (M.edge_vert hab.symm)).unique hab.symm hcd; subst h; exact Sym2.eq_swap
      · have h := (hM (M.edge_vert hab.symm)).unique hab.symm hcd.symm; subst h; rfl

/-- Universal lower bound `m(G) ≤ ℓ(G)` (left-hand side of Lemma `lem:locally superior`,
`main.tex:290-299`). -/
theorem matchingSize_le_locallySuperiorCount [Finite V] (G : SimpleGraph V) :
    matchingSize G ≤ locallySuperiorCount G := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_max_matching G
  rw [← hcard, locallySuperiorCount]
  have hex : ∀ e : M.edgeSet, ∃ v : V, v ∈ e.1 ∧ IsLocallySuperior G v := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases isLocallySuperior_or_of_adj (M.adj_sub he) with hu | hv
      · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
      · exact ⟨v, Sym2.mem_mk_right u v, hv⟩
  let pick : M.edgeSet → locallySuperiorSet G := fun e ↦
    ⟨Classical.choose (hex e), (Classical.choose_spec (hex e)).2⟩
  have hpick_inj : Function.Injective pick := by
    intro e₁ e₂ heq
    have hv1 : (pick e₁).1 ∈ e₁.1 := (Classical.choose_spec (hex e₁)).1
    have hv2 : (pick e₁).1 ∈ e₂.1 := congrArg Subtype.val heq ▸ (Classical.choose_spec (hex e₂)).1
    exact Subtype.ext (matching_edge_eq_of_mem hM e₁.2 e₂.2 hv1 hv2)
  have hle := Nat.card_le_card_of_injective pick hpick_inj
  rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle

/-- Every maximal matching of a finite graph has size at least `matchingSize G / 2`
(`main.tex:932-933`). -/
theorem matchingSize_le_two_mul_maximal [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (hmax : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ M.verts ∨ v ∈ M.verts) :
    matchingSize G ≤ 2 * M.edgeSet.ncard := by
  classical
  obtain ⟨M', hM', hcard'⟩ := exists_max_matching G
  rw [← hcard', ← isMatching_ncard_verts_eq_two_mul_ncard_edgeSet hM]
  have hex : ∀ e : M'.edgeSet, ∃ v : V, v ∈ e.1 ∧ v ∈ M.verts := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases hmax (M'.adj_sub he) with hu | hv
      · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
      · exact ⟨v, Sym2.mem_mk_right u v, hv⟩
  let pick : M'.edgeSet → M.verts := fun e ↦
    ⟨Classical.choose (hex e), (Classical.choose_spec (hex e)).2⟩
  have hpick_inj : Function.Injective pick := by
    intro e₁ e₂ heq
    have hv1 : (pick e₁).1 ∈ e₁.1 := (Classical.choose_spec (hex e₁)).1
    have hv2 : (pick e₁).1 ∈ e₂.1 := congrArg Subtype.val heq ▸ (Classical.choose_spec (hex e₂)).1
    exact Subtype.ext (matching_edge_eq_of_mem hM' e₁.2 e₂.2 hv1 hv2)
  have hle := Nat.card_le_card_of_injective pick hpick_inj
  rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle

/-- Construct a matching subgraph from a finite set of pairwise vertex-disjoint edges of `G`. -/
def matchingOfEdgeFinset (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, e ∈ G.edgeSet) : G.Subgraph where
  verts := {v : V | ∃ e ∈ E, v ∈ e}
  Adj u v := s(u, v) ∈ E
  adj_sub := fun {u v} huv ↦ G.mem_edgeSet.mp (hE s(u, v) huv)
  edge_vert := fun {u v} huv ↦ ⟨s(u, v), huv, Sym2.mem_mk_left u v⟩
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩

/-- The edge set of `matchingOfEdgeFinset G E hE` equals `(E : Set (Sym2 V))`. -/
theorem edgeSet_matchingOfEdgeFinset (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, e ∈ G.edgeSet) :
    (matchingOfEdgeFinset G E hE).edgeSet = (E : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    change s(u, v) ∈ E ↔ s(u, v) ∈ (E : Set (Sym2 V))
    exact Finset.mem_coe.symm

/-- Membership in the vertex set of `matchingOfEdgeFinset G E hE`. -/
theorem mem_verts_matchingOfEdgeFinset_iff (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, e ∈ G.edgeSet) (v : V) :
    v ∈ (matchingOfEdgeFinset G E hE).verts ↔ ∃ e ∈ E, v ∈ e := by
  rfl

/-- If the edges in `E` are pairwise vertex-disjoint edges of `G`, then
`matchingOfEdgeFinset G E hE` is a matching of `G`. -/
theorem isMatching_matchingOfEdgeFinset (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, e ∈ G.edgeSet)
    (hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) :
    (matchingOfEdgeFinset G E hE).IsMatching := by
  intro v hv
  obtain ⟨e, heE, hve⟩ : ∃ e ∈ E, v ∈ e := hv
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp (hE s(a, b) heE)
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · refine ⟨b, heE, fun w hw ↦ ?_⟩
      have heq : s(v, w) = s(v, b) :=
        hdisj s(v, w) hw s(v, b) heE v (Sym2.mem_mk_left v w) (Sym2.mem_mk_left v b)
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hvw⟩
      · rfl
      · exact False.elim ((G.mem_edgeSet.mp (hE s(v, w) hw)).ne hvw.symm)
    · refine ⟨a, show s(v, a) ∈ E from Sym2.eq_swap.symm ▸ heE, fun w hw ↦ ?_⟩
      have heq : s(v, w) = s(a, v) :=
        hdisj s(v, w) hw s(a, v) heE v (Sym2.mem_mk_left v w) (Sym2.mem_mk_right a v)
      rcases Sym2.eq_iff.mp heq with ⟨_, hvw⟩ | ⟨_, rfl⟩
      · exact False.elim ((G.mem_edgeSet.mp (hE s(v, w) hw)).ne hvw.symm)
      · rfl

/-- General augmenting-swap lemma: replacing `rem ⊆ M.edgeSet` by `add ⊆ G.edgeSet` (with
`|rem| < |add|`) yields a strictly larger matching whenever `add` is pairwise vertex-disjoint
and disjoint from the remaining edges `M.edgeSet \ rem`. -/
theorem not_augmenting_swap [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (hmax : M.edgeSet.ncard = matchingSize G)
    (rem add : Finset (Sym2 V))
    (hrem_sub : ∀ e ∈ rem, e ∈ M.edgeSet)
    (hadd_sub : ∀ e ∈ add, e ∈ G.edgeSet)
    (hadd_disj : ∀ e₁ ∈ add, ∀ e₂ ∈ add, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂)
    (hcross : ∀ e₁ ∈ add, ∀ e₂ ∈ M.edgeSet, e₂ ∉ rem → ∀ v : V, v ∈ e₁ → v ∈ e₂ → False)
    (hcard : rem.card < add.card) : False := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let E_M : Finset (Sym2 V) := M.edgeSet.toFinset
  let E_new : Finset (Sym2 V) := (E_M \ rem) ∪ add
  have hE_new_sub : ∀ e ∈ E_new, e ∈ G.edgeSet := by
    intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · exact M.edgeSet_subset (Set.mem_toFinset.mp (Finset.mem_sdiff.mp he1).1)
    · exact hadd_sub e he2
  have hE_new_disj : ∀ e₁ ∈ E_new, ∀ e₂ ∈ E_new, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ v hv₁ hv₂
    rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
    · exact matching_edge_eq_of_mem hM (Set.mem_toFinset.mp (Finset.mem_sdiff.mp h1).1)
        (Set.mem_toFinset.mp (Finset.mem_sdiff.mp h2).1) hv₁ hv₂
    · exact False.elim (hcross e₂ h2 e₁ (Set.mem_toFinset.mp (Finset.mem_sdiff.mp h1).1)
        (Finset.mem_sdiff.mp h1).2 v hv₂ hv₁)
    · exact False.elim (hcross e₁ h1 e₂ (Set.mem_toFinset.mp (Finset.mem_sdiff.mp h2).1)
        (Finset.mem_sdiff.mp h2).2 v hv₁ hv₂)
    · exact hadd_disj e₁ h1 e₂ h2 v hv₁ hv₂
  have hdisj_sets : Disjoint (E_M \ rem) add := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have heM : e ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_sdiff.mp he1).1
    induction e using Sym2.ind with
    | _ u v =>
      exact hcross s(u, v) he2 s(u, v) heM (Finset.mem_sdiff.mp he1).2 u
        (Sym2.mem_mk_left u v) (Sym2.mem_mk_left u v)
  have hrem_E : rem ⊆ E_M := fun e he ↦ Set.mem_toFinset.mpr (hrem_sub e he)
  have hcard_new : E_new.card = E_M.card - rem.card + add.card := by
    rw [Finset.card_union_of_disjoint hdisj_sets, Finset.card_sdiff_of_subset hrem_E]
  have hcard_M : M.edgeSet.ncard = E_M.card := by
    rw [← Set.ncard_coe_finset E_M, Set.coe_toFinset]
  have hrem_le : rem.card ≤ E_M.card := Finset.card_le_card hrem_E
  let M' := matchingOfEdgeFinset G E_new hE_new_sub
  have hM' : M'.IsMatching := isMatching_matchingOfEdgeFinset G E_new hE_new_sub hE_new_disj
  have hle := ncard_edgeSet_le_matchingSize hM'
  rw [edgeSet_matchingOfEdgeFinset, Set.ncard_coe_finset, ← hmax, hcard_M] at hle
  omega

/-- No edge of `G` has both endpoints outside a maximum matching `M` (augmenting path of
length 1, `main.tex:311-313`). -/
theorem not_adj_of_notMem_max_matching [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (hmax : M.edgeSet.ncard = matchingSize G)
    {u v : V} (huv : G.Adj u v) (hu : u ∉ M.verts) (hv : v ∉ M.verts) : False := by
  classical
  refine not_augmenting_swap hM hmax ∅ {s(u, v)} (by simp) (by simpa using huv) ?_ ?_ (by simp)
  · intro e₁ he₁ e₂ he₂ _ _ _
    simp only [Finset.mem_singleton] at he₁ he₂
    rw [he₁, he₂]
  · intro e₁ he₁ e₂ he₂ _ w hw₁ hw₂
    simp only [Finset.mem_singleton] at he₁
    subst he₁
    have hwM : w ∈ M.verts := by
      induction e₂ using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
        · exact M.edge_vert he₂
        · exact M.edge_vert he₂.symm
    rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
    · exact hu hwM
    · exact hv hwM

/-- Helper: if `e ∈ M.edgeSet` and `v ∈ e` with `M.Adj a b` and `v = a` or `v = b`, then
`e = s(a, b)`. -/
private lemma eq_edge_of_mem_matching {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {a b : V} (hab : M.Adj a b) {e : Sym2 V} (he : e ∈ M.edgeSet) {v : V}
    (hv : v = a ∨ v = b) (hve : v ∈ e) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ c d =>
    have hcd : M.Adj c d := he
    rcases hv with rfl | rfl <;> rcases Sym2.mem_iff.mp hve with rfl | rfl
    · rw [(hM (M.edge_vert hab)).unique hcd hab]
    · rw [(hM (M.edge_vert hab)).unique hcd.symm hab, Sym2.eq_swap]
    · rw [(hM (M.edge_vert hab.symm)).unique hcd hab.symm, Sym2.eq_swap]
    · rw [(hM (M.edge_vert hab.symm)).unique hcd.symm hab.symm]

/-- Absence of a length-3 augmenting path `x₁ - y₁ = y₁' - x₂` for a maximum matching `M`
(`main.tex:335-336`, `365-367`). -/
theorem not_augmenting_path_3 [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (hmax : M.edgeSet.ncard = matchingSize G)
    {x₁ x₂ y₁ y₁' : V} (hx₁ : x₁ ∉ M.verts) (hx₂ : x₂ ∉ M.verts) (hx : x₁ ≠ x₂)
    (hy₁ : M.Adj y₁ y₁') (h1 : G.Adj x₁ y₁) (h2 : G.Adj y₁' x₂) : False := by
  classical
  have hne_y : y₁ ≠ y₁' := hy₁.ne
  have hx₁y₁ : x₁ ≠ y₁ := fun h ↦ hx₁ (h ▸ M.edge_vert hy₁)
  have hx₁y₁' : x₁ ≠ y₁' := fun h ↦ hx₁ (h ▸ M.edge_vert hy₁.symm)
  have hx₂y₁ : x₂ ≠ y₁ := fun h ↦ hx₂ (h ▸ M.edge_vert hy₁)
  have hx₂y₁' : x₂ ≠ y₁' := fun h ↦ hx₂ (h ▸ M.edge_vert hy₁.symm)
  have he_ne : s(x₁, y₁) ≠ s(y₁', x₂) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact hx₁y₁' h'
    · exact hx h'
  refine not_augmenting_swap hM hmax {s(y₁, y₁')} {s(x₁, y₁), s(y₁', x₂)}
    (by simpa using hy₁) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact G.mem_edgeSet.mpr h1
    · exact G.mem_edgeSet.mpr h2
  · intro e₁ he₁ e₂ he₂ v hv₁ hv₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    · rfl
    · rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h
      · exact False.elim (hx₁y₁' h)
      · exact False.elim (hx h)
      · exact False.elim (hne_y h)
      · exact False.elim (hx₂y₁ h.symm)
    · rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h
      · exact False.elim (hx₁y₁' h.symm)
      · exact False.elim (hne_y h.symm)
      · exact False.elim (hx h.symm)
      · exact False.elim (hx₂y₁ h)
    · rfl
  · intro e₁ he₁ e₂ he₂ he₂_nrem v hv₁ hv₂
    have hvM : v ∈ M.verts := by
      induction e₂ using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
        · exact M.edge_vert he₂
        · exact M.edge_vert he₂.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at he₁
    simp only [Finset.mem_singleton] at he₂_nrem
    rcases he₁ with rfl | rfl
    · rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
      · exact hx₁ hvM
      · exact he₂_nrem (eq_edge_of_mem_matching hM hy₁ he₂ (Or.inl rfl) hv₂)
    · rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
      · exact he₂_nrem (eq_edge_of_mem_matching hM hy₁ he₂ (Or.inr rfl) hv₂)
      · exact hx₂ hvM
  · rw [Finset.card_singleton, Finset.card_pair he_ne]
    omega

/-- Absence of a length-5 augmenting path `x₁ - y₁ = y₁' - y₂' = y₂ - x₂` for a maximum matching
`M` (`main.tex:538-540`). -/
theorem not_augmenting_path_5 [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (hmax : M.edgeSet.ncard = matchingSize G)
    {x₁ x₂ y₁ y₁' y₂ y₂' : V} (hx₁ : x₁ ∉ M.verts) (hx₂ : x₂ ∉ M.verts) (hx : x₁ ≠ x₂)
    (hy₁ : M.Adj y₁ y₁') (hy₂ : M.Adj y₂ y₂') (hsep : s(y₁, y₁') ≠ s(y₂, y₂'))
    (h1 : G.Adj x₁ y₁) (h2 : G.Adj y₁' y₂') (h3 : G.Adj y₂ x₂) : False := by
  classical
  have hdisj_y : ∀ u ∈ s(y₁, y₁'), ∀ v ∈ s(y₂, y₂'), u ≠ v := by
    intro u hu v hv heq
    subst heq
    have h1' : u = y₁ ∨ u = y₁' := Sym2.mem_iff.mp hu
    have h2' : u = y₂ ∨ u = y₂' := Sym2.mem_iff.mp hv
    exact hsep (eq_edge_of_mem_matching hM hy₂ hy₁ h2' hu)
  have hny1y1' : y₁ ≠ y₁' := hy₁.ne
  have hny2y2' : y₂ ≠ y₂' := hy₂.ne
  have hny1y2 : y₁ ≠ y₂ := hdisj_y y₁ (Sym2.mem_mk_left _ _) y₂ (Sym2.mem_mk_left _ _)
  have hny1y2' : y₁ ≠ y₂' := hdisj_y y₁ (Sym2.mem_mk_left _ _) y₂' (Sym2.mem_mk_right _ _)
  have hny1'y2 : y₁' ≠ y₂ := hdisj_y y₁' (Sym2.mem_mk_right _ _) y₂ (Sym2.mem_mk_left _ _)
  have hny1'y2' : y₁' ≠ y₂' := hdisj_y y₁' (Sym2.mem_mk_right _ _) y₂' (Sym2.mem_mk_right _ _)
  have hnx : ∀ z, z ∈ M.verts → x₁ ≠ z ∧ x₂ ≠ z := fun z hz ↦
    ⟨fun h ↦ hx₁ (h ▸ hz), fun h ↦ hx₂ (h ▸ hz)⟩
  have hx1_y1 : x₁ ≠ y₁ := (hnx _ (M.edge_vert hy₁)).1
  have hx1_y1' : x₁ ≠ y₁' := (hnx _ (M.edge_vert hy₁.symm)).1
  have hx1_y2 : x₁ ≠ y₂ := (hnx _ (M.edge_vert hy₂)).1
  have hx1_y2' : x₁ ≠ y₂' := (hnx _ (M.edge_vert hy₂.symm)).1
  have hx2_y1 : x₂ ≠ y₁ := (hnx _ (M.edge_vert hy₁)).2
  have hx2_y1' : x₂ ≠ y₁' := (hnx _ (M.edge_vert hy₁.symm)).2
  have hx2_y2 : x₂ ≠ y₂ := (hnx _ (M.edge_vert hy₂)).2
  have hx2_y2' : x₂ ≠ y₂' := (hnx _ (M.edge_vert hy₂.symm)).2
  let e1 : Sym2 V := s(x₁, y₁)
  let e2 : Sym2 V := s(y₁', y₂')
  let e3 : Sym2 V := s(y₂, x₂)
  have hdisj_pair : ∀ {a b c d : V}, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ∀ v : V, v ∈ s(a, b) → v ∈ s(c, d) → False := by
    intro a b c d hac had hbc hbd v hv1 hv2
    rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h | h
    · exact hac h
    · exact had h
    · exact hbc h
    · exact hbd h
  have h12_v : ∀ v, v ∈ e1 → v ∈ e2 → False := hdisj_pair hx1_y1' hx1_y2' hny1y1' hny1y2'
  have h13_v : ∀ v, v ∈ e1 → v ∈ e3 → False := hdisj_pair hx1_y2 hx hny1y2 hx2_y1.symm
  have h23_v : ∀ v, v ∈ e2 → v ∈ e3 → False :=
    hdisj_pair hny1'y2 hx2_y1'.symm hny2y2'.symm hx2_y2'.symm
  have hadd_disj : ∀ a ∈ ({e1, e2, e3} : Finset (Sym2 V)),
      ∀ b ∈ ({e1, e2, e3} : Finset (Sym2 V)), ∀ v : V, v ∈ a → v ∈ b → a = b := by
    intro a ha b hb v hva hvb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · rfl
    · exact False.elim (h12_v v hva hvb)
    · exact False.elim (h13_v v hva hvb)
    · exact False.elim (h12_v v hvb hva)
    · rfl
    · exact False.elim (h23_v v hva hvb)
    · exact False.elim (h13_v v hvb hva)
    · exact False.elim (h23_v v hvb hva)
    · rfl
  have h12 : e1 ≠ e2 := fun h ↦ by
    have : x₁ ∈ e2 := h ▸ Sym2.mem_mk_left x₁ y₁
    rcases Sym2.mem_iff.mp this with h' | h'
    · exact hx1_y1' h'
    · exact hx1_y2' h'
  have h13 : e1 ≠ e3 := fun h ↦ by
    have : x₁ ∈ e3 := h ▸ Sym2.mem_mk_left x₁ y₁
    rcases Sym2.mem_iff.mp this with h' | h'
    · exact hx1_y2 h'
    · exact hx h'
  have h23 : e2 ≠ e3 := fun h ↦ by
    have : y₁' ∈ e3 := h ▸ Sym2.mem_mk_left y₁' y₂'
    rcases Sym2.mem_iff.mp this with h' | h'
    · exact hny1'y2 h'
    · exact hx2_y1' h'.symm
  refine not_augmenting_swap hM hmax {s(y₁, y₁'), s(y₂, y₂')} {e1, e2, e3} ?_ ?_ hadd_disj ?_ ?_
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact G.mem_edgeSet.mpr h1
    · exact G.mem_edgeSet.mpr h2
    · exact G.mem_edgeSet.mpr h3
  · intro a ha e he he_nrem v hva hve
    have hvM : v ∈ M.verts := by
      induction e using Sym2.ind with
      | _ c d =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact M.edge_vert he
        · exact M.edge_vert he.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_nrem
    rcases ha with rfl | rfl | rfl
    · rcases Sym2.mem_iff.mp hva with rfl | rfl
      · exact hx₁ hvM
      · exact he_nrem.1 (eq_edge_of_mem_matching hM hy₁ he (Or.inl rfl) hve)
    · rcases Sym2.mem_iff.mp hva with rfl | rfl
      · exact he_nrem.1 (eq_edge_of_mem_matching hM hy₁ he (Or.inr rfl) hve)
      · exact he_nrem.2 (eq_edge_of_mem_matching hM hy₂ he (Or.inr rfl) hve)
    · rcases Sym2.mem_iff.mp hva with rfl | rfl
      · exact he_nrem.2 (eq_edge_of_mem_matching hM hy₂ he (Or.inl rfl) hve)
      · exact hx₂ hvM
  · rw [Finset.card_pair hsep, Finset.card_insert_of_notMem, Finset.card_pair h23]
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, h13⟩

/-- Absence of a length-7 augmenting path `x₁ - y₁ = y₁' - z = z' - y₂' = y₂ - x₂` for a maximum
matching `M` (`main.tex:516-518`, `533-535`). -/
theorem not_augmenting_path_7 [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (hmax : M.edgeSet.ncard = matchingSize G)
    {x₁ x₂ y₁ y₁' z z' y₂ y₂' : V} (hx₁ : x₁ ∉ M.verts) (hx₂ : x₂ ∉ M.verts) (hx : x₁ ≠ x₂)
    (hy₁ : M.Adj y₁ y₁') (hz : M.Adj z z') (hy₂ : M.Adj y₂ y₂')
    (hsep1z : s(y₁, y₁') ≠ s(z, z')) (hsep2z : s(y₂, y₂') ≠ s(z, z'))
    (hsep12 : s(y₁, y₁') ≠ s(y₂, y₂'))
    (h1 : G.Adj x₁ y₁) (h2 : G.Adj y₁' z) (h3 : G.Adj z' y₂') (h4 : G.Adj y₂ x₂) : False := by
  classical
  have hdisj : ∀ {a b c d : V}, M.Adj a b → M.Adj c d → s(a, b) ≠ s(c, d) →
      ∀ u ∈ s(a, b), ∀ v ∈ s(c, d), u ≠ v := by
    intro a b c d hab hcd hne u hu v hv heq
    subst heq
    exact hne (eq_edge_of_mem_matching hM hcd hab (Sym2.mem_iff.mp hv) hu)
  have hnx : ∀ w, w ∈ M.verts → x₁ ≠ w ∧ x₂ ≠ w := fun w hw ↦
    ⟨fun h ↦ hx₁ (h ▸ hw), fun h ↦ hx₂ (h ▸ hw)⟩
  let e1 : Sym2 V := s(x₁, y₁)
  let e2 : Sym2 V := s(y₁', z)
  let e3 : Sym2 V := s(z', y₂')
  let e4 : Sym2 V := s(y₂, x₂)
  have hdisj_pair : ∀ {a b c d : V}, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ∀ v : V, v ∈ s(a, b) → v ∈ s(c, d) → False := by
    intro a b c d hac had hbc hbd v hv1 hv2
    rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h | h
    · exact hac h
    · exact had h
    · exact hbc h
    · exact hbd h
  have h12_v : ∀ v, v ∈ e1 → v ∈ e2 → False := hdisj_pair
    (hnx _ (M.edge_vert hy₁.symm)).1 (hnx _ (M.edge_vert hz)).1
    hy₁.ne (hdisj hy₁ hz hsep1z _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_left _ _))
  have h13_v : ∀ v, v ∈ e1 → v ∈ e3 → False := hdisj_pair
    (hnx _ (M.edge_vert hz.symm)).1 (hnx _ (M.edge_vert hy₂.symm)).1
    (hdisj hy₁ hz hsep1z _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _))
    (hdisj hy₁ hy₂ hsep12 _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _))
  have h14_v : ∀ v, v ∈ e1 → v ∈ e4 → False := hdisj_pair
    (hnx _ (M.edge_vert hy₂)).1 hx
    (hdisj hy₁ hy₂ hsep12 _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_left _ _))
    (hnx _ (M.edge_vert hy₁)).2.symm
  have h23_v : ∀ v, v ∈ e2 → v ∈ e3 → False := hdisj_pair
    (hdisj hy₁ hz hsep1z _ (Sym2.mem_mk_right _ _) _ (Sym2.mem_mk_right _ _))
    (hdisj hy₁ hy₂ hsep12 _ (Sym2.mem_mk_right _ _) _ (Sym2.mem_mk_right _ _))
    hz.ne (hdisj hz hy₂ hsep2z.symm _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _))
  have h24_v : ∀ v, v ∈ e2 → v ∈ e4 → False := hdisj_pair
    (hdisj hy₁ hy₂ hsep12 _ (Sym2.mem_mk_right _ _) _ (Sym2.mem_mk_left _ _))
    (hnx _ (M.edge_vert hy₁.symm)).2.symm
    (hdisj hz hy₂ hsep2z.symm _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_left _ _))
    (hnx _ (M.edge_vert hz)).2.symm
  have h34_v : ∀ v, v ∈ e3 → v ∈ e4 → False := hdisj_pair
    (hdisj hz hy₂ hsep2z.symm _ (Sym2.mem_mk_right _ _) _ (Sym2.mem_mk_left _ _))
    (hnx _ (M.edge_vert hz.symm)).2.symm
    hy₂.ne.symm (hnx _ (M.edge_vert hy₂.symm)).2.symm
  have hne_of_v : ∀ {a b : Sym2 V}, (∃ v, v ∈ a) → (∀ v, v ∈ a → v ∈ b → False) → a ≠ b :=
    fun ⟨v, hv⟩ h hab ↦ h v hv (hab ▸ hv)
  have h12 : e1 ≠ e2 := hne_of_v ⟨x₁, Sym2.mem_mk_left _ _⟩ h12_v
  have h13 : e1 ≠ e3 := hne_of_v ⟨x₁, Sym2.mem_mk_left _ _⟩ h13_v
  have h14 : e1 ≠ e4 := hne_of_v ⟨x₁, Sym2.mem_mk_left _ _⟩ h14_v
  have h23 : e2 ≠ e3 := hne_of_v ⟨y₁', Sym2.mem_mk_left _ _⟩ h23_v
  have h24 : e2 ≠ e4 := hne_of_v ⟨y₁', Sym2.mem_mk_left _ _⟩ h24_v
  have h34 : e3 ≠ e4 := hne_of_v ⟨z', Sym2.mem_mk_left _ _⟩ h34_v
  refine not_augmenting_swap hM hmax {s(y₁, y₁'), s(z, z'), s(y₂, y₂')} {e1, e2, e3, e4}
    ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact G.mem_edgeSet.mpr h1
    · exact G.mem_edgeSet.mpr h2
    · exact G.mem_edgeSet.mpr h3
    · exact G.mem_edgeSet.mpr h4
  · intro a ha b hb v hva hvb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (h12_v v hva hvb)
    · exact False.elim (h13_v v hva hvb)
    · exact False.elim (h14_v v hva hvb)
    · exact False.elim (h12_v v hvb hva)
    · rfl
    · exact False.elim (h23_v v hva hvb)
    · exact False.elim (h24_v v hva hvb)
    · exact False.elim (h13_v v hvb hva)
    · exact False.elim (h23_v v hvb hva)
    · rfl
    · exact False.elim (h34_v v hva hvb)
    · exact False.elim (h14_v v hvb hva)
    · exact False.elim (h24_v v hvb hva)
    · exact False.elim (h34_v v hvb hva)
    · rfl
  · intro a ha e he he_nrem v hva hve
    have hvM : v ∈ M.verts := by
      induction e using Sym2.ind with
      | _ c d =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact M.edge_vert he
        · exact M.edge_vert he.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_nrem
    rcases ha with rfl | rfl | rfl | rfl
    · rcases Sym2.mem_iff.mp hva with rfl | rfl
      · exact hx₁ hvM
      · exact he_nrem.1 (eq_edge_of_mem_matching hM hy₁ he (Or.inl rfl) hve)
    · rcases Sym2.mem_iff.mp hva with rfl | rfl
      · exact he_nrem.1 (eq_edge_of_mem_matching hM hy₁ he (Or.inr rfl) hve)
      · exact he_nrem.2.1 (eq_edge_of_mem_matching hM hz he (Or.inl rfl) hve)
    · rcases Sym2.mem_iff.mp hva with rfl | rfl
      · exact he_nrem.2.1 (eq_edge_of_mem_matching hM hz he (Or.inr rfl) hve)
      · exact he_nrem.2.2 (eq_edge_of_mem_matching hM hy₂ he (Or.inr rfl) hve)
    · rcases Sym2.mem_iff.mp hva with rfl | rfl
      · exact he_nrem.2.2 (eq_edge_of_mem_matching hM hy₂ he (Or.inl rfl) hve)
      · exact hx₂ hvM
  · have hrem_card : ({s(y₁, y₁'), s(z, z'), s(y₂, y₂')} : Finset (Sym2 V)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hsep2z.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hsep1z, hsep12⟩
    have hadd_card : ({e1, e2, e3, e4} : Finset (Sym2 V)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h23, h24⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h12, h13, h14⟩
    omega

end MatchingAPI

section ArboricityAPI

variable {V : Type*}

/-- Spanning subgraphs inherit arboricity bounds. -/
theorem HasArboricityLE.mono {H G : SimpleGraph V} {α : ℕ} (hHG : H ≤ G)
    (hG : HasArboricityLE G α) : HasArboricityLE H α := by
  obtain ⟨F, hAcyc, hLe, hSup, hDisj⟩ := hG
  refine ⟨fun i ↦ F i ⊓ H, fun i ↦ (hAcyc i).anti inf_le_left, fun i ↦ inf_le_right, ?_, ?_⟩
  · ext u v
    simp only [iSup_adj, inf_adj]
    constructor
    · rintro ⟨_, _, huv⟩
      exact huv
    · intro huv
      have hGuv : G.Adj u v := hHG huv
      rw [← hSup, iSup_adj] at hGuv
      obtain ⟨i, hi⟩ := hGuv
      exact ⟨i, hi, huv⟩
  · intro i j hij
    exact (hDisj hij).mono (edgeSet_mono inf_le_left) (edgeSet_mono inf_le_left)

/-- Induced subgraphs inherit arboricity bounds. -/
theorem HasArboricityLE.induce {G : SimpleGraph V} {α : ℕ} (hG : HasArboricityLE G α)
    (S : Set V) : HasArboricityLE (G.induce S) α := by
  obtain ⟨F, hAcyc, hLe, hSup, hDisj⟩ := hG
  refine ⟨fun i ↦ (F i).induce S, fun i ↦ (hAcyc i).induce S,
    fun i u v huv ↦ hLe i huv, ?_, ?_⟩
  · ext u v
    simp only [iSup_adj, induce_adj]
    rw [← hSup, iSup_adj]
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    induction e using Sym2.ind with
    | _ u v =>
      exact Set.disjoint_left.mp (hDisj hij) (show s(u.1, v.1) ∈ (F i).edgeSet from hei)
        (show s(u.1, v.1) ∈ (F j).edgeSet from hej)

/-- Every finite graph of arboricity at most `α` has at most `α * Nat.card V` edges
(`main.tex:133-134`, `406`). -/
theorem HasArboricityLE.ncard_edgeSet_le [Finite V] {G : SimpleGraph V} {α : ℕ}
    (hG : HasArboricityLE G α) : G.edgeSet.ncard ≤ α * Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨F, hAcyc, _, hSup, _⟩ := hG
  have hsub : G.edgeFinset ⊆ Finset.univ.biUnion fun i : Fin α ↦ (F i).edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, ← hSup, iSup_adj] at he
      obtain ⟨i, hi⟩ := he
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_edgeFinset.mpr hi⟩
  have hle_sum : G.edgeSet.ncard ≤ ∑ i : Fin α, (F i).edgeSet.ncard := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (F i).coe_edgeFinset, Set.ncard_coe_finset]
  have h_each : ∀ i : Fin α, (F i).edgeSet.ncard ≤ Nat.card V := fun i ↦ by
    have hEq := (hAcyc i).ncard_edgeSet_add_card_connectedComponent
    omega
  calc
    G.edgeSet.ncard ≤ ∑ i : Fin α, (F i).edgeSet.ncard := hle_sum
    _ ≤ ∑ _ : Fin α, Nat.card V := Finset.sum_le_sum fun i _ ↦ h_each i
    _ = α * Nat.card V := by simp

/-- A graph of arboricity `0` has no edges, hence `matchingSize G = 0` and
`locallySuperiorCount G = 0`. -/
theorem HasArboricityLE.eq_bot_of_zero {G : SimpleGraph V} (hG : HasArboricityLE G 0) :
    G = ⊥ := by
  obtain ⟨_, _, _, hSup, _⟩ := hG
  rw [← hSup, iSup_of_empty]

/-- A graph of arboricity at most `1` is acyclic (a forest). -/
theorem HasArboricityLE.isAcyclic_of_one {G : SimpleGraph V} (hG : HasArboricityLE G 1) :
    G.IsAcyclic := by
  obtain ⟨F, hAcyc, _, hSup, _⟩ := hG
  have hEq : F 0 = G := by
    rw [← hSup]
    ext u v
    simp only [iSup_adj, Unique.exists_iff]
    rfl
  exact hEq ▸ hAcyc 0

end ArboricityAPI

end Papers.arxiv_2011_11706
