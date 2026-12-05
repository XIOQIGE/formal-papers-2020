module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Symbolic powers in weighted oriented graphs", arXiv:2006.16748v1,
   https://arxiv.org/abs/2006.16748. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import PaperLib.RingTheory.MvPolynomial.WeightedEdgeIdeal
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Ring

/-!
# Strong Vertex Covers, Primary Decomposition, and Naturally Oriented Unicyclic Graphs

This module formalizes the combinatorial and commutative-algebraic foundations of strong vertex
covers of vertex-weighted digraphs for `arXiv:2006.16748v1` under standard Lean axioms, developing
the partition of any vertex cover into three directed neighborhood layers, the minimal-strong
property when vertices of nontrivial weight are sinks, the irredundant primary decomposition and
associated primes of `MvPolynomial.weightedEdgeIdeal`, and Pitones et al.'s criterion for the full
vertex set to form a strong vertex cover under a partition into naturally oriented unicyclic
subdigraphs.

## Main declarations

- `Papers.arxiv_2006_16748.nonTrivialVertices`,
  `Papers.arxiv_2006_16748.IsVertexCoverD`,
  `Papers.arxiv_2006_16748.IsMinimalVertexCoverD`,
  `Papers.arxiv_2006_16748.isVertexCoverD_iff_isVertexCover`,
  `Papers.arxiv_2006_16748.isMinimalVertexCoverD_iff_isMinimalVertexCover`:
  nontrivial-weight vertex set $V^+(D)$ and equivalence between directed and underlying undirected
  (minimal) vertex covers on loopless digraphs.
- `Papers.arxiv_2006_16748.neighborSetD`,
  `Papers.arxiv_2006_16748.degreeD`,
  `Papers.arxiv_2006_16748.isSource_iff_neighborSetD_eq_outNeighborSet`,
  `Papers.arxiv_2006_16748.isSink_iff_neighborSetD_eq_inNeighborSet`:
  total directed neighborhood, total degree, and source/sink neighborhood characterizations.
- `Papers.arxiv_2006_16748.coverLayer1`,
  `Papers.arxiv_2006_16748.coverLayer2`,
  `Papers.arxiv_2006_16748.coverLayer3`,
  `Papers.arxiv_2006_16748.coverLayer3_eq_empty_iff_isMinimalVertexCoverD`:
  the three-layer decomposition $C = L_1(C) \sqcup L_2(C) \sqcup L_3(C)$ and the characterization
  of minimal vertex covers via $L_3(C) = \varnothing$.
- `Papers.arxiv_2006_16748.IsStrongVertexCover`,
  `Papers.arxiv_2006_16748.HasMinimalStrongProperty`,
  `Papers.arxiv_2006_16748.hasMinimalStrongProperty_of_sinks`,
  `Papers.arxiv_2006_16748.strongCoverIdeal`,
  `Papers.arxiv_2006_16748.strongCoverIdeal_eq_of_sinks`:
  strong vertex covers, the minimal-strong property when $V^+(D)$ consists of sinks, and the
  associated monomial ideals $I_C$.
- `Papers.arxiv_2006_16748.strongCoverExponent`,
  `Papers.arxiv_2006_16748.strongCoverIdeal_eq_purePowerIdeal`,
  `Papers.arxiv_2006_16748.radical_strongCoverIdeal`,
  `Papers.arxiv_2006_16748.isPPrimary_strongCoverIdeal`,
  `Papers.arxiv_2006_16748.weightedEdgeIdeal_eq_iInf_strongCoverIdeal`,
  `Papers.arxiv_2006_16748.not_iInf_ne_le_strongCoverIdeal`,
  `Papers.arxiv_2006_16748.isMinimalPrimaryDecomposition_weightedEdgeIdeal`,
  `Papers.arxiv_2006_16748.mem_associatedPrimes_weightedEdgeIdeal_iff`:
  irredundant irreducible primary decomposition and associated primes of `weightedEdgeIdeal`.
- `Papers.arxiv_2006_16748.IsNaturallyOrientedUnicyclic`,
  `Papers.arxiv_2006_16748.IsNaturallyOrientedUnicyclic.isUnicyclic`,
  `Papers.arxiv_2006_16748.isNaturallyOrientedUnicyclic_of_directedCycle`,
  `Papers.arxiv_2006_16748.isStrongVertexCover_univ_of_naturallyOrientedUnicyclic_partition`:
  naturally oriented unicyclic digraphs, connection to `SimpleGraph.IsUnicyclic`, and Pitones et
  al.'s full-vertex-set strong vertex cover theorem.

## Source correspondence

- `main.tex` (`arXiv:2006.16748v1`), Section 1 (line 196) and
  Section 2 (lines 239–288):
  - `\label{s.v.00}`: `isVertexCoverD_iff_isVertexCover`,
    `isMinimalVertexCoverD_iff_isMinimalVertexCover`.
  - Lines 247–257: `neighborSetD`, `degreeD`, `isSource_iff_neighborSetD_eq_outNeighborSet`,
    `isSink_iff_neighborSetD_eq_inNeighborSet`, `coverLayer1`, `coverLayer2`, `coverLayer3`.
  - `\label{s.v.0}`: `coverLayer3_eq_empty_iff_isMinimalVertexCoverD`.
  - Lines 263–277, `\label{s.v.4}`: `IsStrongVertexCover`, `HasMinimalStrongProperty`,
    `hasMinimalStrongProperty_of_sinks`, `strongCoverIdeal_eq_of_sinks`.
  - `\label{s.v.2}`: `strongCoverIdeal`, `weightedEdgeIdeal_eq_iInf_strongCoverIdeal`,
    `not_iInf_ne_le_strongCoverIdeal`, `isMinimalPrimaryDecomposition_weightedEdgeIdeal`.
  - `\label{s.v.3}`: `mem_associatedPrimes_weightedEdgeIdeal_iff`.
- `main.tex`, Section 3 (line 317 and Pitones et al. Proposition 15
  cited in `\label{unicycle}`):
  - `IsNaturallyOrientedUnicyclic`, `IsNaturallyOrientedUnicyclic.isUnicyclic`,
    `isNaturallyOrientedUnicyclic_of_directedCycle`,
    `isStrongVertexCover_univ_of_naturallyOrientedUnicyclic_partition`.
-/

@[expose] public section

namespace Papers.arxiv_2006_16748

/-! ### 1. Vertex weights, directed vertex covers, neighborhoods, and cover layers -/

section CoversAndLayers

variable {V : Type*}

/-- The set $V^+(D) = \{x \in V \mid w(x) \neq 1\}$ of vertices carrying a nontrivial weight. -/
def nonTrivialVertices (w : V → ℕ) : Set V := {x : V | w x ≠ 1}
/-- Definitional unfolding of `nonTrivialVertices`. -/
lemma nonTrivialVertices_def (w : V → ℕ) : nonTrivialVertices w = {x : V | w x ≠ 1} := rfl
/-- A vertex belongs to `nonTrivialVertices w` if and only if its weight is different from `1`. -/
@[simp, grind =] theorem mem_nonTrivialVertices_iff {w : V → ℕ} {x : V} :
    x ∈ nonTrivialVertices w ↔ w x ≠ 1 := Iff.rfl

/-- A subset `C : Set V` is a vertex cover of a digraph `D` if every directed arc `(x, y)` of `D`
has at least one endpoint in `C`. -/
def IsVertexCoverD (D : Digraph V) (C : Set V) : Prop := ∀ ⦃x y : V⦄, D.Adj x y → x ∈ C ∨ y ∈ C
/-- Definitional unfolding of `IsVertexCoverD`. -/
lemma isVertexCoverD_def (D : Digraph V) (C : Set V) :
    IsVertexCoverD D C = ∀ ⦃x y : V⦄, D.Adj x y → x ∈ C ∨ y ∈ C := rfl
/-- Characterization of `IsVertexCoverD`: every arc of `D` meets `C`. -/
@[simp, grind =] theorem isVertexCoverD_iff {D : Digraph V} {C : Set V} :
    IsVertexCoverD D C ↔ ∀ ⦃x y : V⦄, D.Adj x y → x ∈ C ∨ y ∈ C := Iff.rfl
/-- The full vertex set `Set.univ` is a vertex cover of every digraph. -/
theorem isVertexCoverD_univ (D : Digraph V) : IsVertexCoverD D Set.univ :=
  fun _ _ _ ↦ Or.inl (Set.mem_univ _)

/-- A subset `C : Set V` is a minimal vertex cover of a digraph `D` if it is inclusion-minimal
among vertex covers of `D`. -/
def IsMinimalVertexCoverD (D : Digraph V) (C : Set V) : Prop := Minimal (IsVertexCoverD D) C
/-- Definitional unfolding of `IsMinimalVertexCoverD`. -/
lemma isMinimalVertexCoverD_def (D : Digraph V) (C : Set V) :
    IsMinimalVertexCoverD D C = Minimal (IsVertexCoverD D) C := rfl
/-- Characterization of `IsMinimalVertexCoverD` via `IsVertexCoverD` and minimality under subset
inclusion. -/
@[simp, grind =] theorem isMinimalVertexCoverD_iff {D : Digraph V} {C : Set V} :
    IsMinimalVertexCoverD D C ↔
      IsVertexCoverD D C ∧ ∀ ⦃C' : Set V⦄, IsVertexCoverD D C' → C' ⊆ C → C ⊆ C' := Iff.rfl
/-- Every minimal vertex cover of `D` is a vertex cover of `D`. -/
theorem IsMinimalVertexCoverD.isVertexCoverD {D : Digraph V} {C : Set V}
    (hC : IsMinimalVertexCoverD D C) : IsVertexCoverD D C := hC.1

/-- Every vertex cover of `D` is a vertex cover of the inclusive underlying simple graph
`D.toSimpleGraphInclusive`. -/
theorem IsVertexCoverD.isVertexCover_toSimpleGraphInclusive {D : Digraph V} {C : Set V}
    (hC : IsVertexCoverD D C) : D.toSimpleGraphInclusive.IsVertexCover C := by
  intro x y hxy
  exact hxy.2.elim (fun h ↦ hC h) fun h ↦ (hC h).symm

/-- On a loopless digraph `D`, vertex covers of `D` coincide with vertex covers of the inclusive
underlying simple graph `D.toSimpleGraphInclusive`. -/
theorem isVertexCoverD_iff_isVertexCover {D : Digraph V} (hD : D.IsLoopless) {C : Set V} :
    IsVertexCoverD D C ↔ D.toSimpleGraphInclusive.IsVertexCover C :=
  ⟨IsVertexCoverD.isVertexCover_toSimpleGraphInclusive,
    fun hC _ _ hxy ↦ hC ⟨hD.ne_of_adj hxy, Or.inl hxy⟩⟩

/-- On a loopless digraph `D`, minimal vertex covers of `D` coincide with minimal vertex covers of
`D.toSimpleGraphInclusive`. -/
theorem isMinimalVertexCoverD_iff_isMinimalVertexCover {D : Digraph V} (hD : D.IsLoopless)
    {C : Set V} :
    IsMinimalVertexCoverD D C ↔ D.toSimpleGraphInclusive.IsMinimalVertexCover C := by
  have heq : IsVertexCoverD D = D.toSimpleGraphInclusive.IsVertexCover :=
    funext fun _ ↦ propext (isVertexCoverD_iff_isVertexCover hD)
  rw [isMinimalVertexCoverD_def, SimpleGraph.isMinimalVertexCover_def, heq]

/-- The total neighborhood $N_D(x) = N_D^+(x) \cup N_D^-(x)$ of a vertex `x` in a digraph `D`. -/
def neighborSetD (D : Digraph V) (x : V) : Set V := D.outNeighborSet x ∪ D.inNeighborSet x
/-- Definitional unfolding of `neighborSetD`. -/
lemma neighborSetD_def (D : Digraph V) (x : V) :
    neighborSetD D x = D.outNeighborSet x ∪ D.inNeighborSet x := rfl
/-- A vertex `y` lies in `neighborSetD D x` iff `D.Adj x y` or `D.Adj y x`. -/
@[simp, grind =] theorem mem_neighborSetD_iff {D : Digraph V} {x y : V} :
    y ∈ neighborSetD D x ↔ D.Adj x y ∨ D.Adj y x := Iff.rfl

/-- On a loopless digraph `D`, `neighborSetD D x` coincides with the neighbor set of `x` in
`D.toSimpleGraphInclusive`. -/
theorem neighborSetD_eq_neighborSet_toSimpleGraphInclusive {D : Digraph V} (hD : D.IsLoopless)
    (x : V) : neighborSetD D x = D.toSimpleGraphInclusive.neighborSet x := by
  ext y
  simp only [mem_neighborSetD_iff, SimpleGraph.mem_neighborSet, Digraph.toSimpleGraphInclusive,
    SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ ⟨h.elim hD.ne_of_adj fun hyx ↦ (hD.ne_of_adj hyx).symm, h⟩, fun h ↦ h.2⟩

/-- The total degree $\deg_D(x) = |N_D(x)|$ of a vertex `x` in a finite digraph `D`. -/
noncomputable def degreeD [Fintype V] (D : Digraph V) (x : V) : ℕ :=
  (neighborSetD D x).toFinite.toFinset.card
/-- Definitional unfolding of `degreeD`. -/
lemma degreeD_def [Fintype V] (D : Digraph V) (x : V) :
    degreeD D x = (neighborSetD D x).toFinite.toFinset.card := rfl
/-- `degreeD D x` equals `(neighborSetD D x).ncard`. -/
theorem degreeD_eq_ncard [Fintype V] (D : Digraph V) (x : V) :
    degreeD D x = (neighborSetD D x).ncard := by
  rw [degreeD_def, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- On a loopless finite digraph `D`, `degreeD D x` coincides with the degree of `x` in
`D.toSimpleGraphInclusive`. -/
theorem degreeD_eq_degree_toSimpleGraphInclusive [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    (x : V) [Fintype (D.toSimpleGraphInclusive.neighborSet x)] :
    degreeD D x = D.toSimpleGraphInclusive.degree x := by
  rw [degreeD_eq_ncard, neighborSetD_eq_neighborSet_toSimpleGraphInclusive hD x,
    Set.ncard_eq_toFinset_card', Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree]

/-- On a finite oriented digraph `D`, `degreeD D x` equals `D.outDegree x + D.inDegree x`. -/
theorem degreeD_eq_outDegree_add_inDegree [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (x : V) : degreeD D x = D.outDegree x + D.inDegree x := by
  rw [degreeD_eq_ncard, Digraph.outDegree_eq_ncard, Digraph.inDegree_eq_ncard, neighborSetD_def]
  exact Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hxy hyx ↦ hD hxy hyx)
    (Set.toFinite _) (Set.toFinite _)

/-- In an oriented digraph `D`, `x` is a source vertex iff `neighborSetD D x = D.outNeighborSet x`.
-/
theorem isSource_iff_neighborSetD_eq_outNeighborSet {D : Digraph V} (hD : D.IsOriented) {x : V} :
    D.IsSource x ↔ neighborSetD D x = D.outNeighborSet x := by
  rw [Digraph.isSource_iff_inNeighborSet_eq_empty, neighborSetD_def]
  exact ⟨fun h ↦ by rw [h, Set.union_empty],
    fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun y hyx ↦
      hD (h ▸ Or.inr hyx : y ∈ D.outNeighborSet x) hyx⟩

/-- In an oriented digraph `D`, `x` is a sink vertex iff `neighborSetD D x = D.inNeighborSet x`. -/
theorem isSink_iff_neighborSetD_eq_inNeighborSet {D : Digraph V} (hD : D.IsOriented) {x : V} :
    D.IsSink x ↔ neighborSetD D x = D.inNeighborSet x := by
  rw [Digraph.isSink_iff_outNeighborSet_eq_empty, neighborSetD_def]
  exact ⟨fun h ↦ by rw [h, Set.empty_union],
    fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun y hxy ↦
      hD hxy (h ▸ Or.inl hxy : y ∈ D.inNeighborSet x)⟩

/-- First layer $L_1(C) = \{x \in C \mid N_D^+(x) \cap C^c \neq \varnothing\}$ of a vertex subset
`C` in `D`. -/
def coverLayer1 (D : Digraph V) (C : Set V) : Set V :=
  {x ∈ C | (D.outNeighborSet x ∩ Cᶜ).Nonempty}
/-- Second layer $L_2(C) = \{x \in C \mid x \notin L_1(C) \text{ and }
N_D^-(x) \cap C^c \neq \varnothing\}$ of a vertex subset `C` in `D`. -/
def coverLayer2 (D : Digraph V) (C : Set V) : Set V :=
  {x ∈ C | x ∉ coverLayer1 D C ∧ (D.inNeighborSet x ∩ Cᶜ).Nonempty}
/-- Third layer $L_3(C) = C \setminus (L_1(C) \cup L_2(C))$ of a vertex subset `C` in `D`. -/
def coverLayer3 (D : Digraph V) (C : Set V) : Set V :=
  C \ (coverLayer1 D C ∪ coverLayer2 D C)
/-- Definitional unfolding of `coverLayer1`. -/
lemma coverLayer1_def (D : Digraph V) (C : Set V) :
    coverLayer1 D C = {x ∈ C | (D.outNeighborSet x ∩ Cᶜ).Nonempty} := rfl
/-- Definitional unfolding of `coverLayer2`. -/
lemma coverLayer2_def (D : Digraph V) (C : Set V) :
    coverLayer2 D C = {x ∈ C | x ∉ coverLayer1 D C ∧ (D.inNeighborSet x ∩ Cᶜ).Nonempty} := rfl
/-- Definitional unfolding of `coverLayer3`. -/
lemma coverLayer3_def (D : Digraph V) (C : Set V) :
    coverLayer3 D C = C \ (coverLayer1 D C ∪ coverLayer2 D C) := rfl

/-- Membership characterization for `coverLayer1 D C`. -/
@[simp, grind =] theorem mem_coverLayer1_iff {D : Digraph V} {C : Set V} {x : V} :
    x ∈ coverLayer1 D C ↔ x ∈ C ∧ ∃ y ∉ C, D.Adj x y := by
  simp only [coverLayer1_def, Set.mem_sep_iff, Set.Nonempty, Set.mem_inter_iff,
    Digraph.mem_outNeighborSet_iff, Set.mem_compl_iff]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦ and_comm

/-- Membership characterization for `coverLayer2 D C`. -/
@[simp, grind =] theorem mem_coverLayer2_iff {D : Digraph V} {C : Set V} {x : V} :
    x ∈ coverLayer2 D C ↔ x ∈ C ∧ (∀ y, D.Adj x y → y ∈ C) ∧ ∃ y ∉ C, D.Adj y x := by
  rw [coverLayer2_def]
  refine ⟨fun ⟨hxC, hnot1, y, hyx, hyC⟩ ↦
      ⟨hxC, fun z hxz ↦ by_contra fun hzC ↦ hnot1 (mem_coverLayer1_iff.mpr ⟨hxC, z, hzC, hxz⟩),
        y, hyC, hyx⟩,
    fun ⟨hxC, hout, y, hyC, hyx⟩ ↦
      ⟨hxC, fun h1 ↦ by
        obtain ⟨_, z, hzC, hxz⟩ := mem_coverLayer1_iff.mp h1
        exact hzC (hout z hxz), y, hyx, hyC⟩⟩

/-- Membership characterization for `coverLayer3 D C`. -/
@[simp, grind =] theorem mem_coverLayer3_iff {D : Digraph V} {C : Set V} {x : V} :
    x ∈ coverLayer3 D C ↔
      x ∈ C ∧ (∀ y, D.Adj x y → y ∈ C) ∧ ∀ y, D.Adj y x → y ∈ C := by
  rw [coverLayer3_def, Set.mem_sdiff, Set.mem_union, mem_coverLayer1_iff, mem_coverLayer2_iff]
  refine ⟨fun ⟨hxC, hnot⟩ ↦
      have hout : ∀ y, D.Adj x y → y ∈ C :=
        fun y hxy ↦ by_contra fun hyC ↦ hnot (Or.inl ⟨hxC, y, hyC, hxy⟩)
      ⟨hxC, hout, fun y hyx ↦ by_contra fun hyC ↦ hnot (Or.inr ⟨hxC, hout, y, hyC, hyx⟩)⟩,
    fun ⟨hxC, hout, hin⟩ ↦ ⟨hxC, fun h12 ↦
      h12.elim (fun ⟨_, y, hyC, hxy⟩ ↦ hyC (hout y hxy))
        (fun ⟨_, _, y, hyC, hyx⟩ ↦ hyC (hin y hyx))⟩⟩

/-- Every element of `coverLayer1 D C` belongs to `C`. -/
theorem coverLayer1_subset (D : Digraph V) (C : Set V) : coverLayer1 D C ⊆ C := fun _ hx ↦ hx.1
/-- Every element of `coverLayer2 D C` belongs to `C`. -/
theorem coverLayer2_subset (D : Digraph V) (C : Set V) : coverLayer2 D C ⊆ C := fun _ hx ↦ hx.1
/-- Every element of `coverLayer3 D C` belongs to `C`. -/
theorem coverLayer3_subset (D : Digraph V) (C : Set V) : coverLayer3 D C ⊆ C := Set.sdiff_subset
/-- `coverLayer1 D C` and `coverLayer2 D C` are disjoint. -/
theorem disjoint_coverLayer1_coverLayer2 (D : Digraph V) (C : Set V) :
    Disjoint (coverLayer1 D C) (coverLayer2 D C) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2.1 hx1
/-- `coverLayer1 D C` and `coverLayer3 D C` are disjoint. -/
theorem disjoint_coverLayer1_coverLayer3 (D : Digraph V) (C : Set V) :
    Disjoint (coverLayer1 D C) (coverLayer3 D C) :=
  Set.disjoint_left.mpr fun _ hx1 hx3 ↦ hx3.2 (Or.inl hx1)
/-- `coverLayer2 D C` and `coverLayer3 D C` are disjoint. -/
theorem disjoint_coverLayer2_coverLayer3 (D : Digraph V) (C : Set V) :
    Disjoint (coverLayer2 D C) (coverLayer3 D C) :=
  Set.disjoint_left.mpr fun _ hx2 hx3 ↦ hx3.2 (Or.inr hx2)
/-- The three layers `coverLayer1 D C`, `coverLayer2 D C`, and `coverLayer3 D C` union to `C`. -/
theorem coverLayer1_union_coverLayer2_union_coverLayer3 (D : Digraph V) (C : Set V) :
    coverLayer1 D C ∪ coverLayer2 D C ∪ coverLayer3 D C = C :=
  Set.union_sdiff_cancel (Set.union_subset (coverLayer1_subset D C) (coverLayer2_subset D C))
/-- Every `x ∈ C` belongs either to `coverLayer1 D C` or to `coverLayer2 D C ∪ coverLayer3 D C`. -/
theorem mem_coverLayer1_or_mem_coverLayer2_union_coverLayer3 {D : Digraph V} {C : Set V} {x : V}
    (hx : x ∈ C) : x ∈ coverLayer1 D C ∨ x ∈ coverLayer2 D C ∪ coverLayer3 D C := by
  rw [← Set.mem_union, ← Set.union_assoc, coverLayer1_union_coverLayer2_union_coverLayer3]; exact hx
/-- For `Set.univ`, `coverLayer1` is empty. -/
@[simp] theorem coverLayer1_univ (D : Digraph V) : coverLayer1 D Set.univ = ∅ := by ext x; simp
/-- For `Set.univ`, `coverLayer2` is empty. -/
@[simp] theorem coverLayer2_univ (D : Digraph V) : coverLayer2 D Set.univ = ∅ := by ext x; simp
/-- For `Set.univ`, `coverLayer3` is `Set.univ`. -/
@[simp] theorem coverLayer3_univ (D : Digraph V) : coverLayer3 D Set.univ = Set.univ := by
  ext x; simp

private lemma isVertexCoverD_sdiff_singleton_of_mem_coverLayer3 {D : Digraph V} (hD : D.IsLoopless)
    {C : Set V} (hC : IsVertexCoverD D C) {x : V} (hx : x ∈ coverLayer3 D C) :
    IsVertexCoverD D (C \ {x}) := by
  obtain ⟨_, hout, hin⟩ := mem_coverLayer3_iff.mp hx
  intro u v huv
  by_cases hux : u = x
  · subst hux; exact Or.inr ⟨hout v huv, (hD.ne_of_adj huv).symm⟩
  · by_cases hvx : v = x
    · subst hvx; exact Or.inl ⟨hin u huv, hD.ne_of_adj huv⟩
    · exact (hC huv).imp (fun hu ↦ ⟨hu, hux⟩) (fun hv ↦ ⟨hv, hvx⟩)

/-- For a vertex cover `C` of a loopless digraph `D`, the third layer `coverLayer3 D C` is empty
if and only if `C` is a minimal vertex cover of `D`. -/
theorem coverLayer3_eq_empty_iff_isMinimalVertexCoverD {D : Digraph V} (hD : D.IsLoopless)
    {C : Set V} (hC : IsVertexCoverD D C) :
    coverLayer3 D C = ∅ ↔ IsMinimalVertexCoverD D C := by
  refine ⟨fun h3 ↦ ⟨hC, fun C' hC' hsub x hxC ↦ ?_⟩, fun hmin ↦ ?_⟩
  · rcases mem_coverLayer1_or_mem_coverLayer2_union_coverLayer3 hxC with hx1 | (hx2 | hx3)
    · obtain ⟨_, y, hyC, hxy⟩ := mem_coverLayer1_iff.mp hx1
      exact (hC' hxy).resolve_right fun hyC' ↦ hyC (hsub hyC')
    · obtain ⟨_, _, y, hyC, hyx⟩ := mem_coverLayer2_iff.mp hx2
      exact (hC' hyx).resolve_left fun hyC' ↦ hyC (hsub hyC')
    · rw [h3] at hx3; exact False.elim hx3
  · refine Set.eq_empty_iff_forall_notMem.mpr fun x hx3 ↦ ?_
    have hC' := isVertexCoverD_sdiff_singleton_of_mem_coverLayer3 hD hC hx3
    exact (hmin.2 hC' Set.sdiff_subset hx3.1).2 rfl

/-- A subset `C : Set V` is a strong vertex cover of `(D, w)` if `C` is a vertex cover of `D` and
every `x ∈ coverLayer3 D C` has an incoming arc from some `y ∈ coverLayer2 D C ∪ coverLayer3 D C`
with nontrivial weight `w y ≠ 1`. -/
def IsStrongVertexCover (D : Digraph V) (w : V → ℕ) (C : Set V) : Prop :=
  IsVertexCoverD D C ∧
    ∀ x ∈ coverLayer3 D C,
      ∃ y ∈ coverLayer2 D C ∪ coverLayer3 D C, D.Adj y x ∧ y ∈ nonTrivialVertices w
/-- Definitional unfolding of `IsStrongVertexCover`. -/
lemma isStrongVertexCover_def (D : Digraph V) (w : V → ℕ) (C : Set V) :
    IsStrongVertexCover D w C =
      (IsVertexCoverD D C ∧
        ∀ x ∈ coverLayer3 D C,
          ∃ y ∈ coverLayer2 D C ∪ coverLayer3 D C, D.Adj y x ∧ y ∈ nonTrivialVertices w) := rfl
/-- Characterization of `IsStrongVertexCover`. -/
@[simp, grind =] theorem isStrongVertexCover_iff {D : Digraph V} {w : V → ℕ} {C : Set V} :
    IsStrongVertexCover D w C ↔
      IsVertexCoverD D C ∧
        ∀ x ∈ coverLayer3 D C,
          ∃ y ∈ coverLayer2 D C ∪ coverLayer3 D C, D.Adj y x ∧ y ∈ nonTrivialVertices w :=
  Iff.rfl
/-- Every strong vertex cover of `(D, w)` is a vertex cover of `D`. -/
theorem IsStrongVertexCover.isVertexCoverD {D : Digraph V} {w : V → ℕ} {C : Set V}
    (hC : IsStrongVertexCover D w C) : IsVertexCoverD D C := hC.1

/-- On a loopless digraph `D`, every minimal vertex cover is a strong vertex cover for any weight
function `w`. -/
theorem IsMinimalVertexCoverD.isStrongVertexCover {D : Digraph V} {w : V → ℕ} {C : Set V}
    (hD : D.IsLoopless) (hC : IsMinimalVertexCoverD D C) :
    IsStrongVertexCover D w C := by
  refine ⟨hC.1, ?_⟩
  rw [(coverLayer3_eq_empty_iff_isMinimalVertexCoverD hD hC.1).mpr hC]
  exact fun _ hx ↦ False.elim hx

/-- A weighted digraph `(D, w)` has the minimal-strong property if every strong vertex cover of
`(D, w)` is a minimal vertex cover of `D`. -/
def HasMinimalStrongProperty (D : Digraph V) (w : V → ℕ) : Prop :=
  ∀ ⦃C : Set V⦄, IsStrongVertexCover D w C → IsMinimalVertexCoverD D C
/-- Definitional unfolding of `HasMinimalStrongProperty`. -/
lemma hasMinimalStrongProperty_def (D : Digraph V) (w : V → ℕ) :
    HasMinimalStrongProperty D w =
      ∀ ⦃C : Set V⦄, IsStrongVertexCover D w C → IsMinimalVertexCoverD D C := rfl
/-- Characterization of `HasMinimalStrongProperty`. -/
@[simp, grind =] theorem hasMinimalStrongProperty_iff {D : Digraph V} {w : V → ℕ} :
    HasMinimalStrongProperty D w ↔
      ∀ ⦃C : Set V⦄, IsStrongVertexCover D w C → IsMinimalVertexCoverD D C := Iff.rfl

/-- If every vertex in `nonTrivialVertices w` is a sink of `D`, then every strong vertex cover `C`
satisfies `coverLayer3 D C = ∅`. -/
theorem coverLayer3_eq_empty_of_sinks {D : Digraph V} {w : V → ℕ}
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {C : Set V}
    (hC : IsStrongVertexCover D w C) : coverLayer3 D C = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨y, _, hyx, hyw⟩ := hC.2 x hx; exact hsink y hyw x hyx

/-- On a loopless digraph `D`, if every vertex in `nonTrivialVertices w` is a sink, then `(D, w)`
has the minimal-strong property. -/
theorem hasMinimalStrongProperty_of_sinks {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ}
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) : HasMinimalStrongProperty D w :=
  fun _ hC ↦ (coverLayer3_eq_empty_iff_isMinimalVertexCoverD hD hC.1).mp
    (coverLayer3_eq_empty_of_sinks hsink hC)

/-- When every vertex in `nonTrivialVertices w` is a sink of `D`, `coverLayer1 D C` is contained
in `C \ nonTrivialVertices w`. -/
theorem coverLayer1_subset_sdiff_nonTrivialVertices_of_sinks {D : Digraph V} {w : V → ℕ}
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (C : Set V) :
    coverLayer1 D C ⊆ C \ nonTrivialVertices w := by
  intro x hx
  obtain ⟨hxC, y, _, hxy⟩ := mem_coverLayer1_iff.mp hx
  exact ⟨hxC, fun hxw ↦ hsink x hxw y hxy⟩

/-- When every vertex in `nonTrivialVertices w` is a sink of `D` and `C` is a strong vertex cover,
`C ∩ nonTrivialVertices w ⊆ coverLayer2 D C`. -/
theorem inter_nonTrivialVertices_subset_coverLayer2_of_sinks {D : Digraph V} {w : V → ℕ}
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {C : Set V}
    (hC : IsStrongVertexCover D w C) : C ∩ nonTrivialVertices w ⊆ coverLayer2 D C := by
  intro x ⟨hxC, hxw⟩
  have hx_not1 : x ∉ coverLayer1 D C :=
    fun hx1 ↦ (coverLayer1_subset_sdiff_nonTrivialVertices_of_sinks hsink C hx1).2 hxw
  rcases mem_coverLayer1_or_mem_coverLayer2_union_coverLayer3 hxC with hx1 | (hx2 | hx3)
  · exact False.elim (hx_not1 hx1)
  · exact hx2
  · rw [coverLayer3_eq_empty_of_sinks hsink hC] at hx3; exact False.elim hx3

end CoversAndLayers

/-! ### 2. Strong cover ideals, irredundant primary decomposition, and associated primes -/

section PrimaryDecomposition

variable {V : Type*}

/-- The pure variable-power monomial ideal
$I_C = (\{x \mid x \in L_1(C)\} \cup \{x^{w(x)} \mid x \in L_2(C) \cup L_3(C)\})$
associated to a vertex subset `C` of `(D, w)`. -/
noncomputable def strongCoverIdeal (R : Type*) [CommSemiring R] (D : Digraph V) (w : V → ℕ)
    (C : Set V) : Ideal (MvPolynomial V R) :=
  Ideal.span ((MvPolynomial.X '' coverLayer1 D C) ∪
    {p : MvPolynomial V R |
      ∃ x ∈ coverLayer2 D C ∪ coverLayer3 D C, p = MvPolynomial.X x ^ w x})

/-- Definitional unfolding of `strongCoverIdeal`. -/
lemma strongCoverIdeal_def (R : Type*) [CommSemiring R] (D : Digraph V) (w : V → ℕ) (C : Set V) :
    strongCoverIdeal R D w C =
      Ideal.span ((MvPolynomial.X '' coverLayer1 D C) ∪
        {p : MvPolynomial V R |
          ∃ x ∈ coverLayer2 D C ∪ coverLayer3 D C, p = MvPolynomial.X x ^ w x}) := rfl

/-- Every `strongCoverIdeal R D w C` is a monomial ideal. -/
theorem isMonomialIdeal_strongCoverIdeal (R : Type*) [CommSemiring R] (D : Digraph V) (w : V → ℕ)
    (C : Set V) : MvPolynomial.IsMonomialIdeal (strongCoverIdeal R D w C) := by
  have heq :
      (MvPolynomial.X '' coverLayer1 D C) ∪
          {p : MvPolynomial V R |
            ∃ x ∈ coverLayer2 D C ∪ coverLayer3 D C, p = MvPolynomial.X x ^ w x} =
        (fun m : V →₀ ℕ ↦ MvPolynomial.monomial m (1 : R)) ''
          (((fun x : V ↦ Finsupp.single x 1) '' coverLayer1 D C) ∪
            ((fun x : V ↦ Finsupp.single x (w x)) '' (coverLayer2 D C ∪ coverLayer3 D C))) := by
    ext p
    rw [Set.image_union, Set.image_image, Set.image_image, Set.mem_union, Set.mem_union]
    refine or_congr ?_ ?_
    · simp only [Set.mem_image, MvPolynomial.X]
    · simp only [Set.mem_ofPred_eq, Set.mem_image, MvPolynomial.X_pow_eq_monomial]
      exact ⟨fun ⟨x, hx, hp⟩ ↦ ⟨x, hx, hp.symm⟩, fun ⟨x, hx, hp⟩ ↦ ⟨x, hx, hp.symm⟩⟩
  rw [strongCoverIdeal_def, heq]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- When every vertex in `nonTrivialVertices w` is a sink of `D` and `C` is a strong vertex cover,
`strongCoverIdeal R D w C` simplifies to the ideal generated by `X x` for
`x ∈ C \ nonTrivialVertices w` and `X x ^ w x` for `x ∈ C ∩ nonTrivialVertices w`, unconditionally
even when sinks of weight `1` are present. -/
theorem strongCoverIdeal_eq_of_sinks (R : Type*) [CommSemiring R] {D : Digraph V} {w : V → ℕ}
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {C : Set V}
    (hC : IsStrongVertexCover D w C) :
    strongCoverIdeal R D w C =
      Ideal.span ((MvPolynomial.X '' (C \ nonTrivialVertices w)) ∪
        {p : MvPolynomial V R |
          ∃ x ∈ C ∩ nonTrivialVertices w, p = MvPolynomial.X x ^ w x}) := by
  rw [strongCoverIdeal_def]
  congr 1
  have h3 : coverLayer3 D C = ∅ := coverLayer3_eq_empty_of_sinks hsink hC
  ext p
  simp only [h3, Set.union_empty, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨x, hx1, rfl⟩ | ⟨x, hx2, rfl⟩)
    · exact Or.inl ⟨x, coverLayer1_subset_sdiff_nonTrivialVertices_of_sinks hsink C hx1, rfl⟩
    · by_cases hxw : x ∈ nonTrivialVertices w
      · exact Or.inr ⟨x, ⟨coverLayer2_subset D C hx2, hxw⟩, rfl⟩
      · have hw1 : w x = 1 := not_not.mp hxw
        exact Or.inl ⟨x, ⟨coverLayer2_subset D C hx2, hxw⟩, by rw [hw1, pow_one]⟩
  · rintro (⟨x, ⟨hxC, hxw⟩, rfl⟩ | ⟨x, hx_inter, rfl⟩)
    · rcases mem_coverLayer1_or_mem_coverLayer2_union_coverLayer3 hxC with hx1 | (hx2 | hx3)
      · exact Or.inl ⟨x, hx1, rfl⟩
      · have hw1 : w x = 1 := not_not.mp hxw
        exact Or.inr ⟨x, hx2, by rw [hw1, pow_one]⟩
      · rw [h3] at hx3; exact False.elim hx3
    · exact Or.inr ⟨x, inter_nonTrivialVertices_subset_coverLayer2_of_sinks hsink hC hx_inter, rfl⟩

/-- For any vertex cover `C` of `D` and positive weight function `w` (`1 ≤ w x`),
`weightedEdgeIdeal R D w ≤ strongCoverIdeal R D w C`. -/
theorem weightedEdgeIdeal_le_strongCoverIdeal (R : Type*) [CommSemiring R] {D : Digraph V}
    {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) {C : Set V} (hC : IsVertexCoverD D C) :
    MvPolynomial.weightedEdgeIdeal R D w ≤ strongCoverIdeal R D w C := by
  rw [MvPolynomial.weightedEdgeIdeal_def, Ideal.span_le]
  rintro _ ⟨u, v, huv, rfl⟩
  rw [MvPolynomial.weightedEdgeMonomial_def]
  by_cases hu1 : u ∈ coverLayer1 D C
  · refine Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl ⟨u, hu1, rfl⟩))
  · have hvC : v ∈ C := by
      by_cases huC : u ∈ C
      · by_contra hvC
        exact hu1 (mem_coverLayer1_iff.mpr ⟨huC, v, hvC, huv⟩)
      · exact (hC huv).resolve_left huC
    rcases mem_coverLayer1_or_mem_coverLayer2_union_coverLayer3 hvC with hv1 | hv23
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hw v))
      rw [hk, pow_succ]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨v, hv1, rfl⟩)))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨v, hv23, rfl⟩))

/-- The exponent profile of `strongCoverIdeal` on a finite vertex type `V`, mapping
`x ∈ coverLayer1 D C` to `1`, `x ∈ coverLayer2 D C ∪ coverLayer3 D C` to `w x`, and `x ∉ C` to `0`.
-/
noncomputable def strongCoverExponent [Fintype V] (D : Digraph V) (w : V → ℕ) (C : Set V) :
    V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x ↦
    @ite ℕ (x ∈ coverLayer1 D C) (Classical.propDecidable _) 1
      (@ite ℕ (x ∈ coverLayer2 D C ∪ coverLayer3 D C) (Classical.propDecidable _) (w x) 0)
/-- Definitional unfolding of `strongCoverExponent`. -/
lemma strongCoverExponent_def [Fintype V] (D : Digraph V) (w : V → ℕ) (C : Set V) :
    strongCoverExponent D w C =
      Finsupp.equivFunOnFinite.symm fun x ↦
        @ite ℕ (x ∈ coverLayer1 D C) (Classical.propDecidable _) 1
          (@ite ℕ (x ∈ coverLayer2 D C ∪ coverLayer3 D C) (Classical.propDecidable _) (w x) 0) :=
  rfl
/-- Evaluation of `strongCoverExponent D w C` on `coverLayer1 D C` yields `1`. -/
@[simp, grind =] theorem strongCoverExponent_apply_of_mem_coverLayer1 [Fintype V] {D : Digraph V}
    {w : V → ℕ} {C : Set V} {x : V} (hx : x ∈ coverLayer1 D C) :
    strongCoverExponent D w C x = 1 := by
  classical change (if x ∈ coverLayer1 D C then 1 else _) = 1; exact ite_eq_left hx
/-- Evaluation of `strongCoverExponent D w C` on `coverLayer2 D C ∪ coverLayer3 D C` yields `w x`.
-/
theorem strongCoverExponent_apply_of_mem_coverLayer2_union_coverLayer3 [Fintype V] {D : Digraph V}
    {w : V → ℕ} {C : Set V} {x : V} (hx : x ∈ coverLayer2 D C ∪ coverLayer3 D C) :
    strongCoverExponent D w C x = w x := by
  have hx1 : x ∉ coverLayer1 D C := fun h1 ↦
    hx.elim (Set.disjoint_left.mp (disjoint_coverLayer1_coverLayer2 D C) h1)
      (Set.disjoint_left.mp (disjoint_coverLayer1_coverLayer3 D C) h1)
  change (@ite ℕ (x ∈ coverLayer1 D C) (Classical.propDecidable _) 1
    (@ite ℕ (x ∈ coverLayer2 D C ∪ coverLayer3 D C) (Classical.propDecidable _) (w x) 0)) = w x
  rw [ite_eq_right hx1, ite_eq_left hx]
/-- Evaluation of `strongCoverExponent D w C` outside `C` yields `0`. -/
@[simp, grind =] theorem strongCoverExponent_apply_of_notMem [Fintype V] {D : Digraph V}
    {w : V → ℕ} {C : Set V} {x : V} (hx : x ∉ C) : strongCoverExponent D w C x = 0 := by
  have hx1 : x ∉ coverLayer1 D C := fun h1 ↦ hx (coverLayer1_subset D C h1)
  have hx23 : x ∉ coverLayer2 D C ∪ coverLayer3 D C := fun h23 ↦
    hx (h23.elim (fun h2 ↦ coverLayer2_subset D C h2) (fun h3 ↦ coverLayer3_subset D C h3))
  change (@ite ℕ (x ∈ coverLayer1 D C) (Classical.propDecidable _) 1
    (@ite ℕ (x ∈ coverLayer2 D C ∪ coverLayer3 D C) (Classical.propDecidable _) (w x) 0)) = 0
  rw [ite_eq_right hx1, ite_eq_right hx23]

/-- Under positive weights `1 ≤ w x`, the support of `strongCoverExponent D w C` is `C`. -/
theorem support_strongCoverExponent [Fintype V] (D : Digraph V) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (C : Set V) : ((strongCoverExponent D w C).support : Set V) = C := by
  ext x; rw [Finset.mem_coe, Finsupp.mem_support_iff]
  by_cases hxC : x ∈ C
  · refine iff_of_true ?_ hxC
    rcases mem_coverLayer1_or_mem_coverLayer2_union_coverLayer3 hxC with hx1 | hx23
    · rw [strongCoverExponent_apply_of_mem_coverLayer1 hx1]; exact one_ne_zero
    · rw [strongCoverExponent_apply_of_mem_coverLayer2_union_coverLayer3 hx23]
      exact Nat.ne_of_gt (hw x)
  · exact iff_of_false (not_not.mpr (strongCoverExponent_apply_of_notMem hxC)) hxC

/-- Under positive weights `1 ≤ w x`, `strongCoverIdeal R D w C` coincides with
`MvPolynomial.purePowerIdeal R (strongCoverExponent D w C)`. -/
theorem strongCoverIdeal_eq_purePowerIdeal (R : Type*) [CommSemiring R] [Fintype V]
    (D : Digraph V) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) (C : Set V) :
    strongCoverIdeal R D w C = MvPolynomial.purePowerIdeal R (strongCoverExponent D w C) := by
  rw [strongCoverIdeal_def, MvPolynomial.purePowerIdeal_def, support_strongCoverExponent D hw C]
  congr 1; ext p; simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro (⟨x, hx1, rfl⟩ | ⟨x, hx23, rfl⟩)
    · exact ⟨x, coverLayer1_subset D C hx1,
        by rw [strongCoverExponent_apply_of_mem_coverLayer1 hx1, pow_one]⟩
    · exact ⟨x, hx23.elim (fun h ↦ coverLayer2_subset D C h) (fun h ↦ coverLayer3_subset D C h),
        by rw [strongCoverExponent_apply_of_mem_coverLayer2_union_coverLayer3 hx23]⟩
  · rintro ⟨x, hxC, rfl⟩
    rcases mem_coverLayer1_or_mem_coverLayer2_union_coverLayer3 hxC with hx1 | hx23
    · exact Or.inl ⟨x, hx1, by rw [strongCoverExponent_apply_of_mem_coverLayer1 hx1, pow_one]⟩
    · exact Or.inr ⟨x, hx23,
        by rw [strongCoverExponent_apply_of_mem_coverLayer2_union_coverLayer3 hx23]⟩

/-- Monic monomial membership characterization for `strongCoverIdeal R D w C` over `[Nontrivial R]`
with positive weights `1 ≤ w x`. -/
theorem monomial_one_mem_strongCoverIdeal_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    [Finite V] {D : Digraph V} {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) {C : Set V} {a : V →₀ ℕ} :
    MvPolynomial.monomial a (1 : R) ∈ strongCoverIdeal R D w C ↔
      (∃ x ∈ coverLayer1 D C, 1 ≤ a x) ∨
        ∃ x ∈ coverLayer2 D C ∪ coverLayer3 D C, w x ≤ a x := by
  cases nonempty_fintype V
  rw [strongCoverIdeal_eq_purePowerIdeal R D hw C, MvPolynomial.monomial_one_mem_purePowerIdeal_iff]
  have hsupp := support_strongCoverExponent D hw C
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx_supp, hle⟩
    rcases mem_coverLayer1_or_mem_coverLayer2_union_coverLayer3
        (hsupp ▸ Finset.mem_coe.mpr hx_supp) with hx1 | hx23
    · exact Or.inl ⟨x, hx1, by rwa [strongCoverExponent_apply_of_mem_coverLayer1 hx1] at hle⟩
    · exact Or.inr ⟨x, hx23,
        by rwa [strongCoverExponent_apply_of_mem_coverLayer2_union_coverLayer3 hx23] at hle⟩
  · rintro (⟨x, hx1, hle⟩ | ⟨x, hx23, hle⟩)
    · refine ⟨x, Finset.mem_coe.mp (hsupp.symm ▸ coverLayer1_subset D C hx1), ?_⟩
      rwa [strongCoverExponent_apply_of_mem_coverLayer1 hx1]
    · have hxC : x ∈ C :=
        hx23.elim (fun h ↦ coverLayer2_subset D C h) (fun h ↦ coverLayer3_subset D C h)
      refine ⟨x, Finset.mem_coe.mp (hsupp.symm ▸ hxC), ?_⟩
      rwa [strongCoverExponent_apply_of_mem_coverLayer2_union_coverLayer3 hx23]

/-- Over a reduced commutative ring `R`, the radical of `strongCoverIdeal R D w C` (under `1 ≤ w x`)
is the coordinate prime ideal `MvPolynomial.coordVarIdeal R C`. -/
@[simp, grind =] theorem radical_strongCoverIdeal (R : Type*) [CommRing R] [IsReduced R]
    [Finite V] (D : Digraph V) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) (C : Set V) :
    (strongCoverIdeal R D w C).radical = MvPolynomial.coordVarIdeal R C := by
  cases nonempty_fintype V
  rw [strongCoverIdeal_eq_purePowerIdeal R D hw C, MvPolynomial.radical_purePowerIdeal,
    support_strongCoverExponent D hw C]
/-- Over an integral domain `R`, `strongCoverIdeal R D w C` (under `1 ≤ w x`) is primary with
radical `MvPolynomial.coordVarIdeal R C`. -/
theorem isPPrimary_strongCoverIdeal (R : Type*) [CommRing R] [IsDomain R] [Finite V]
    (D : Digraph V) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) (C : Set V) :
    (strongCoverIdeal R D w C).IsPPrimary (MvPolynomial.coordVarIdeal R C) := by
  cases nonempty_fintype V
  have hp := MvPolynomial.isPPrimary_purePowerIdeal R (strongCoverExponent D w C)
  rwa [← strongCoverIdeal_eq_purePowerIdeal R D hw C, support_strongCoverExponent D hw C] at hp
/-- Over an integral domain `R`, `strongCoverIdeal R D w C` (under `1 ≤ w x`) is a primary ideal. -/
theorem isPrimary_strongCoverIdeal (R : Type*) [CommRing R] [IsDomain R] [Finite V]
    (D : Digraph V) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) (C : Set V) :
    (strongCoverIdeal R D w C).IsPrimary := (isPPrimary_strongCoverIdeal R D hw C).isPrimary

/-- The `Finset` of finite strong vertex covers of `(D, w)` on a finite vertex type `V`. -/
noncomputable def strongVertexCoversFinset [Fintype V] (D : Digraph V) (w : V → ℕ) :
    Finset (Finset V) :=
  @Finset.filter (Finset V) (fun C ↦ IsStrongVertexCover D w (C : Set V))
    (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `strongVertexCoversFinset`. -/
lemma strongVertexCoversFinset_def [Fintype V] (D : Digraph V) (w : V → ℕ) :
    strongVertexCoversFinset D w =
      @Finset.filter (Finset V) (fun C ↦ IsStrongVertexCover D w (C : Set V))
        (Classical.decPred _) Finset.univ := rfl
/-- Membership characterization for `strongVertexCoversFinset D w`. -/
@[simp, grind =] theorem mem_strongVertexCoversFinset_iff [Fintype V] {D : Digraph V} {w : V → ℕ}
    {C : Finset V} : C ∈ strongVertexCoversFinset D w ↔ IsStrongVertexCover D w (C : Set V) := by
  simp [strongVertexCoversFinset_def]

private lemma weightedEdgeMonomial_mem_of_exponent_le {R : Type*} [CommSemiring R] {D : Digraph V}
    {w : V → ℕ} {u v : V} (huv : D.Adj u v) (hne : u ≠ v) {a : V →₀ ℕ}
    (hu : 1 ≤ a u) (hv : w v ≤ a v) :
    MvPolynomial.monomial a (1 : R) ∈ MvPolynomial.weightedEdgeIdeal R D w := by
  have hle : MvPolynomial.weightedEdgeExponent w u v ≤ a := fun z ↦ by
    by_cases hzu : z = u
    · subst hzu; rwa [MvPolynomial.weightedEdgeExponent_apply_left hne]
    · by_cases hzv : z = v
      · subst hzv; rwa [MvPolynomial.weightedEdgeExponent_apply_right hne]
      · rw [MvPolynomial.weightedEdgeExponent_apply_of_ne w hzu hzv]; exact Nat.zero_le _
  refine MvPolynomial.monomial_one_mem_of_le hle ?_
  rw [← MvPolynomial.weightedEdgeMonomial_eq_monomial]
  exact MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w huv

/-- Intersection decomposition of `weightedEdgeIdeal R D w` over all strong vertex covers of
`(D, w)` on a finite loopless digraph with positive weights `1 ≤ w x`. -/
theorem weightedEdgeIdeal_eq_iInf_strongCoverIdeal (R : Type*) [CommSemiring R] [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) :
    MvPolynomial.weightedEdgeIdeal R D w =
      ⨅ C ∈ {C : Set V | IsStrongVertexCover D w C}, strongCoverIdeal R D w C := by
  cases nonempty_fintype V
  rcases subsingleton_or_nontrivial R with _ | _
  · ext f
    have hf : f = 0 := Subsingleton.elim f 0
    subst hf; simp
  have hR : MvPolynomial.IsMonomialIdeal
      (⨅ C ∈ {C : Set V | IsStrongVertexCover D w C}, strongCoverIdeal R D w C) :=
    MvPolynomial.isMonomialIdeal_iInf fun C ↦
      MvPolynomial.isMonomialIdeal_iInf fun _ ↦ isMonomialIdeal_strongCoverIdeal R D w C
  refine le_antisymm
    (le_iInf₂ fun C hC ↦ weightedEdgeIdeal_le_strongCoverIdeal R hw hC.1) ?_
  rw [← hR.monomialUpperSet_subset_iff]
  intro a ha_inf
  rw [SetLike.mem_coe, MvPolynomial.mem_monomialUpperSet_iff] at ha_inf ⊢
  by_contra ha_not
  classical
  let B₀ : Set V := {x : V | a x < w x}
  have hB₀_cov : IsVertexCoverD D B₀ := by
    intro u v huv
    by_contra! hnot
    obtain ⟨hu, hv⟩ := hnot
    simp only [B₀, Set.mem_ofPred_eq, not_lt] at hu hv
    exact ha_not (weightedEdgeMonomial_mem_of_exponent_le huv (hD.ne_of_adj huv)
      ((hw u).trans hu) hv)
  have hB₀_notMem : MvPolynomial.monomial a (1 : R) ∉ strongCoverIdeal R D w B₀ := by
    rw [monomial_one_mem_strongCoverIdeal_iff hw]
    rintro (⟨x, hx1, hax⟩ | ⟨x, hx23, hax⟩)
    · obtain ⟨hxB₀, v, hvB₀, hxv⟩ := mem_coverLayer1_iff.mp hx1
      have hne : x ≠ v := fun h ↦ hvB₀ (h ▸ hxB₀)
      have hvw : w v ≤ a v := not_lt.mp hvB₀
      exact ha_not (weightedEdgeMonomial_mem_of_exponent_le hxv hne hax hvw)
    · have hxB₀ : x ∈ B₀ :=
        hx23.elim (fun h ↦ coverLayer2_subset D B₀ h) (fun h ↦ coverLayer3_subset D B₀ h)
      exact absurd hax (not_le_of_gt hxB₀)
  let F : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦
      IsVertexCoverD D (S : Set V) ∧
        MvPolynomial.monomial a (1 : R) ∉ strongCoverIdeal R D w (S : Set V)
  have hF_ne : F.Nonempty := ⟨B₀.toFinite.toFinset, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [Set.Finite.coe_toFinset]; exact ⟨hB₀_cov, hB₀_notMem⟩⟩⟩
  obtain ⟨S, hSF, hS_min⟩ := F.exists_min_image Finset.card hF_ne
  obtain ⟨hS_cov, hS_notMem⟩ := (Finset.mem_filter.mp hSF).2
  set C : Set V := (S : Set V)
  have hC_strong : IsStrongVertexCover D w C := by
    refine ⟨hS_cov, fun x hx3 ↦ ?_⟩
    have hxS : x ∈ S := Finset.mem_coe.mp (coverLayer3_subset D C hx3)
    have hcard_lt : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hxS
    have herase_cov : IsVertexCoverD D ((S.erase x : Finset V) : Set V) := by
      rw [Finset.coe_erase]
      exact isVertexCoverD_sdiff_singleton_of_mem_coverLayer3 hD hS_cov hx3
    have herase_mem :
        MvPolynomial.monomial a (1 : R) ∈
          strongCoverIdeal R D w ((S.erase x : Finset V) : Set V) := by
      by_contra hnot_mem
      have hmemF : S.erase x ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, herase_cov, hnot_mem⟩
      exact absurd (hS_min (S.erase x) hmemF) (not_le_of_gt hcard_lt)
    rw [Finset.coe_erase, monomial_one_mem_strongCoverIdeal_iff hw] at herase_mem
    have hnot_C := mt (monomial_one_mem_strongCoverIdeal_iff hw).mpr hS_notMem
    push Not at hnot_C
    rcases herase_mem with ⟨y, hy1', hay⟩ | ⟨y, hy23', hay⟩
    · obtain ⟨⟨hyC, _⟩, z, hz_not, hyz⟩ := mem_coverLayer1_iff.mp hy1'
      have hy_not1 : y ∉ coverLayer1 D C := fun hy1 ↦ absurd hay (not_le_of_gt (hnot_C.1 y hy1))
      have hy23 : y ∈ coverLayer2 D C ∪ coverLayer3 D C :=
        (mem_coverLayer1_or_mem_coverLayer2_union_coverLayer3 hyC).resolve_left hy_not1
      have hay_lt : a y < w y := hnot_C.2 y hy23
      have hwy : y ∈ nonTrivialVertices w := by rw [mem_nonTrivialVertices_iff]; omega
      have hzC : z ∈ C := by
        by_contra hznotC; exact hy_not1 (mem_coverLayer1_iff.mpr ⟨hyC, z, hznotC, hyz⟩)
      have hzx : z = x := by by_contra hzx; exact hz_not ⟨hzC, hzx⟩
      exact ⟨y, hy23, hzx ▸ hyz, hwy⟩
    · have hyC' : y ∈ C \ {x} :=
        hy23'.elim (fun h ↦ coverLayer2_subset D (C \ {x}) h)
          (fun h ↦ coverLayer3_subset D (C \ {x}) h)
      have hy_not1' : y ∉ coverLayer1 D (C \ {x}) := fun h1' ↦
        hy23'.elim
          (Set.disjoint_left.mp (disjoint_coverLayer1_coverLayer2 D (C \ {x})) h1')
          (Set.disjoint_left.mp (disjoint_coverLayer1_coverLayer3 D (C \ {x})) h1')
      have hy_not1 : y ∉ coverLayer1 D C := fun hy1 ↦ by
        obtain ⟨_, z, hzC, hyz⟩ := mem_coverLayer1_iff.mp hy1
        exact hy_not1' (mem_coverLayer1_iff.mpr ⟨hyC', z, fun hz' ↦ hzC hz'.1, hyz⟩)
      have hy23 : y ∈ coverLayer2 D C ∪ coverLayer3 D C :=
        (mem_coverLayer1_or_mem_coverLayer2_union_coverLayer3 hyC'.1).resolve_left hy_not1
      exact False.elim (not_le_of_gt (hnot_C.2 y hy23) hay)
  exact hS_notMem (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp ha_inf C) hC_strong)

/-- `Finset.inf` formulation of `weightedEdgeIdeal_eq_iInf_strongCoverIdeal` over
`strongVertexCoversFinset D w`. -/
theorem weightedEdgeIdeal_eq_finsetInf_strongCoverIdeal (R : Type*) [CommSemiring R] [Fintype V]
    {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) :
    MvPolynomial.weightedEdgeIdeal R D w =
      (strongVertexCoversFinset D w).inf (fun C ↦ strongCoverIdeal R D w (C : Set V)) := by
  rw [weightedEdgeIdeal_eq_iInf_strongCoverIdeal R hD hw, Finset.inf_eq_iInf]
  refine le_antisymm
    (le_iInf₂ fun C hC ↦ iInf₂_le (C : Set V) (mem_strongVertexCoversFinset_iff.mp hC))
    (le_iInf₂ fun C hC ↦ ?_)
  have hmem : C.toFinite.toFinset ∈ strongVertexCoversFinset D w := by
    rw [mem_strongVertexCoversFinset_iff, Set.Finite.coe_toFinset]; exact hC
  exact (iInf₂_le C.toFinite.toFinset hmem).trans_eq (by rw [Set.Finite.coe_toFinset])

/-- Irredundancy of the strong vertex cover decomposition: over `[Nontrivial R]` with positive
weights `1 ≤ w x`, no `strongCoverIdeal R D w C` (`IsStrongVertexCover D w C`) contains the
intersection of the remaining strong cover ideals. -/
theorem not_iInf_ne_le_strongCoverIdeal (R : Type*) [CommSemiring R] [Nontrivial R] [Finite V]
    {D : Digraph V} {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) {C : Set V}
    (hC : IsStrongVertexCover D w C) :
    ¬ (⨅ C' ∈ {C' : Set V | IsStrongVertexCover D w C' ∧ C' ≠ C}, strongCoverIdeal R D w C') ≤
        strongCoverIdeal R D w C := by
  cases nonempty_fintype V; classical
  let a : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦
    if x ∈ coverLayer1 D C then 0
    else if x ∈ coverLayer2 D C ∪ coverLayer3 D C then w x - 1 else w x
  have ha_apply_1 {x : V} (hx : x ∈ coverLayer1 D C) : a x = 0 := by
    change (if x ∈ coverLayer1 D C then 0 else _) = 0; exact ite_eq_left hx
  have ha_apply_23 {x : V} (hx : x ∈ coverLayer2 D C ∪ coverLayer3 D C) : a x = w x - 1 := by
    have hx1 : x ∉ coverLayer1 D C := fun h1 ↦
      hx.elim (Set.disjoint_left.mp (disjoint_coverLayer1_coverLayer2 D C) h1)
        (Set.disjoint_left.mp (disjoint_coverLayer1_coverLayer3 D C) h1)
    change (if x ∈ coverLayer1 D C then 0
      else if x ∈ coverLayer2 D C ∪ coverLayer3 D C then w x - 1 else w x) = w x - 1
    rw [ite_eq_right hx1, ite_eq_left hx]
  have ha_apply_compl {x : V} (hx : x ∉ C) : a x = w x := by
    have hx1 : x ∉ coverLayer1 D C := fun h1 ↦ hx (coverLayer1_subset D C h1)
    have hx23 : x ∉ coverLayer2 D C ∪ coverLayer3 D C := fun h23 ↦
      hx (h23.elim (fun h2 ↦ coverLayer2_subset D C h2) (fun h3 ↦ coverLayer3_subset D C h3))
    change (if x ∈ coverLayer1 D C then 0
      else if x ∈ coverLayer2 D C ∪ coverLayer3 D C then w x - 1 else w x) = w x
    rw [ite_eq_right hx1, ite_eq_right hx23]
  have ha_not_C : MvPolynomial.monomial a (1 : R) ∉ strongCoverIdeal R D w C := by
    rw [monomial_one_mem_strongCoverIdeal_iff hw]
    rintro (⟨x, hx1, hle⟩ | ⟨x, hx23, hle⟩)
    · rw [ha_apply_1 hx1] at hle; omega
    · rw [ha_apply_23 hx23] at hle; have := hw x; omega
  have ha_mem_other : ∀ C' : Set V, IsStrongVertexCover D w C' → C' ≠ C →
      MvPolynomial.monomial a (1 : R) ∈ strongCoverIdeal R D w C' := by
    intro C' hC' hne; by_contra ha_not_C'
    have hnot' := mt (monomial_one_mem_strongCoverIdeal_iff hw).mpr ha_not_C'
    push Not at hnot'
    have hsub : C' ⊆ C := fun z hzC' ↦ by
      by_contra hzC
      have haz : a z = w z := ha_apply_compl hzC
      rcases mem_coverLayer1_or_mem_coverLayer2_union_coverLayer3 hzC' with hz1 | hz23
      · have := hnot'.1 z hz1; have := hw z; omega
      · have := hnot'.2 z hz23; omega
    obtain ⟨u, huC, huC'⟩ :=
      Set.not_subset.mp fun hCC' ↦ hne (Set.Subset.antisymm hsub hCC')
    have hu_not1 : u ∉ coverLayer1 D C := fun hu1 ↦ by
      obtain ⟨_, v, hvC, huv⟩ := mem_coverLayer1_iff.mp hu1
      exact (hC'.1 huv).elim huC' fun hvC' ↦ hvC (hsub hvC')
    have hu_not2 : u ∉ coverLayer2 D C := fun hu2 ↦ by
      obtain ⟨_, _, v, hvC, hvu⟩ := mem_coverLayer2_iff.mp hu2
      exact (hC'.1 hvu).elim (fun hvC' ↦ hvC (hsub hvC')) huC'
    obtain ⟨y, hy23, hyu, hyw⟩ := hC.2 u ⟨huC, fun h12 ↦ h12.elim hu_not1 hu_not2⟩
    have hyC' : y ∈ C' := (hC'.1 hyu).resolve_right huC'
    have hay_lt : a y < 1 := hnot'.1 y (mem_coverLayer1_iff.mpr ⟨hyC', u, huC', hyu⟩)
    have := ha_apply_23 hy23; have := hw y; have : w y ≠ 1 := hyw; omega
  exact fun hle ↦ ha_not_C (hle (Ideal.mem_iInf.mpr fun C' ↦
    Ideal.mem_iInf.mpr fun ⟨hC', hne⟩ ↦ ha_mem_other C' hC' hne))

private lemma coordVarIdeal_injective (R : Type*) [CommSemiring R] [Nontrivial R] :
    Function.Injective (MvPolynomial.coordVarIdeal R : Set V → Ideal (MvPolynomial V R)) := by
  intro S₁ S₂ heq; ext x
  have hmem_iff (S : Set V) : MvPolynomial.X x ∈ MvPolynomial.coordVarIdeal R S ↔ x ∈ S := by
    rw [MvPolynomial.mem_coordVarIdeal_iff, MvPolynomial.X]
    have hsupp : (MvPolynomial.monomial (Finsupp.single x 1) (1 : R)).support =
        {Finsupp.single x 1} := by
      classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
    rw [hsupp]; simp only [Finset.mem_singleton, forall_eq, ne_eq]
    refine ⟨fun ⟨i, hiS, hne⟩ ↦ by_contra fun hxi ↦ ?_, fun hxS ↦ ⟨x, hxS, by simp⟩⟩
    exact hne (Finsupp.single_eq_of_ne fun h ↦ hxi (h.symm ▸ hiS))
  rw [← hmem_iff S₁, ← hmem_iff S₂, heq]

/-- The finite collection of primary ideals `{strongCoverIdeal R D w C | C ∈ strongVertexCovers}`
for a finite weighted digraph `(D, w)`. -/
noncomputable def strongCoverDecompositionFinset (R : Type*) [CommSemiring R] [Fintype V]
    (D : Digraph V) (w : V → ℕ) : Finset (Ideal (MvPolynomial V R)) :=
  @Finset.image (Finset V) (Ideal (MvPolynomial V R)) (Classical.decEq _)
    (fun C ↦ strongCoverIdeal R D w (C : Set V)) (strongVertexCoversFinset D w)
/-- Definitional unfolding of `strongCoverDecompositionFinset`. -/
lemma strongCoverDecompositionFinset_def (R : Type*) [CommSemiring R] [Fintype V]
    (D : Digraph V) (w : V → ℕ) :
    strongCoverDecompositionFinset R D w =
      @Finset.image (Finset V) (Ideal (MvPolynomial V R)) (Classical.decEq _)
        (fun C ↦ strongCoverIdeal R D w (C : Set V)) (strongVertexCoversFinset D w) := rfl

/-- Over an integral domain `R`, `strongCoverDecompositionFinset R D w` is a minimal primary
decomposition of `MvPolynomial.weightedEdgeIdeal R D w` for any finite loopless digraph `D` with
positive weights `1 ≤ w x`. -/
theorem isMinimalPrimaryDecomposition_weightedEdgeIdeal (R : Type*) [CommRing R] [IsDomain R]
    [Fintype V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) :
    (MvPolynomial.weightedEdgeIdeal R D w).IsMinimalPrimaryDecomposition
      (strongCoverDecompositionFinset R D w) := by
  classical
  let f : Finset V → Ideal (MvPolynomial V R) := fun C ↦ strongCoverIdeal R D w (C : Set V)
  have ht_eq : strongCoverDecompositionFinset R D w = (strongVertexCoversFinset D w).image f := by
    rw [strongCoverDecompositionFinset_def]; congr
  rw [ht_eq, Ideal.isMinimalPrimaryDecomposition_iff_ideal]
  have hf_inj : Function.Injective f := fun C₁ C₂ h12 ↦ by
    have hrad : (f C₁).radical = (f C₂).radical := congrArg Ideal.radical h12
    rw [radical_strongCoverIdeal R D hw, radical_strongCoverIdeal R D hw] at hrad
    exact Finset.coe_injective (coordVarIdeal_injective R hrad)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.inf_image, Function.id_comp,
      ← weightedEdgeIdeal_eq_finsetInf_strongCoverIdeal R hD hw]
  · intro Q hQ
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hQ
    exact isPrimary_strongCoverIdeal R D hw (C : Set V)
  · intro Q₁ hQ₁ Q₂ hQ₂ hne hrad_eq
    obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
    rw [radical_strongCoverIdeal R D hw, radical_strongCoverIdeal R D hw] at hrad_eq
    exact hne (congrArg f (Finset.coe_injective (coordVarIdeal_injective R hrad_eq)))
  · intro Q hQ hle
    obtain ⟨C, hC_mem, rfl⟩ := Finset.mem_image.mp hQ
    have hC : IsStrongVertexCover D w (C : Set V) := mem_strongVertexCoversFinset_iff.mp hC_mem
    rw [← Finset.image_erase hf_inj, Finset.inf_image, Function.id_comp] at hle
    refine not_iInf_ne_le_strongCoverIdeal R hw hC (le_trans ?_ hle)
    rw [Finset.inf_eq_iInf]
    refine le_iInf₂ fun C' hC'_mem ↦ ?_
    obtain ⟨hC'_ne, hC'_strong⟩ := Finset.mem_erase.mp hC'_mem
    refine iInf₂_le (C' : Set V)
      ⟨mem_strongVertexCoversFinset_iff.mp hC'_strong, fun heq ↦ hC'_ne (Finset.coe_injective heq)⟩

/-- Over an integral domain `R`, the associated primes of `MvPolynomial.weightedEdgeIdeal R D w`
on a finite loopless digraph `D` with positive weights `1 ≤ w x` are precisely the coordinate
prime ideals `MvPolynomial.coordVarIdeal R C` of strong vertex covers `C` of `(D, w)`. -/
theorem mem_associatedPrimes_weightedEdgeIdeal_iff (R : Type*) [CommRing R] [IsDomain R]
    [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    {P : Ideal (MvPolynomial V R)} :
    P ∈ (MvPolynomial.weightedEdgeIdeal R D w).associatedPrimes ↔
      ∃ C : Set V, IsStrongVertexCover D w C ∧ P = MvPolynomial.coordVarIdeal R C := by
  cases nonempty_fintype V
  rw [← Ideal.image_radical_eq_associatedPrimes_ideal
    (isMinimalPrimaryDecomposition_weightedEdgeIdeal R hD hw)]
  simp only [Set.mem_image, Finset.mem_coe, strongCoverDecompositionFinset_def, Finset.mem_image,
    mem_strongVertexCoversFinset_iff]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨(C : Set V), hC, radical_strongCoverIdeal R D hw (C : Set V)⟩
  · rintro ⟨C, hC, rfl⟩
    refine ⟨strongCoverIdeal R D w C, ⟨C.toFinite.toFinset, ?_, ?_⟩,
      radical_strongCoverIdeal R D hw C⟩
    · simpa [Set.Finite.coe_toFinset] using hC
    · simp [Set.Finite.coe_toFinset]

end PrimaryDecomposition

/-! ### 3. Naturally oriented unicyclic digraphs -/

section NaturallyOrientedUnicyclic

/-- A digraph `D` on `U` is naturally oriented unicyclic if `D` is oriented, possesses a directed
cycle `c : ZMod m ↪ U` (`3 ≤ m`) whose edge `{c 0, c 1}` cuts `D.toSimpleGraphInclusive` into a
tree, and every simple path in `D.toSimpleGraphInclusive \ E(c)` starting at a cycle vertex is
oriented away from the cycle. -/
def IsNaturallyOrientedUnicyclic {U : Type*} (D : Digraph U) : Prop :=
  D.IsOriented ∧
    ∃ m : ℕ, 3 ≤ m ∧ ∃ c : ZMod m ↪ U,
      (∀ i : ZMod m, D.Adj (c i) (c (i + 1))) ∧
      (D.toSimpleGraphInclusive.deleteEdges {s(c 0, c 1)}).IsTree ∧
      ∀ r ∈ Set.range c, ∀ (z : U)
        (p : (D.toSimpleGraphInclusive.deleteEdges
          {e | ∃ i : ZMod m, e = s(c i, c (i + 1))}).Walk r z),
        p.IsPath → ∀ d ∈ p.darts, D.Adj d.fst d.snd
/-- Definitional unfolding of `IsNaturallyOrientedUnicyclic`. -/
lemma isNaturallyOrientedUnicyclic_def {U : Type*} (D : Digraph U) :
    IsNaturallyOrientedUnicyclic D =
      (D.IsOriented ∧
        ∃ m : ℕ, 3 ≤ m ∧ ∃ c : ZMod m ↪ U,
          (∀ i : ZMod m, D.Adj (c i) (c (i + 1))) ∧
          (D.toSimpleGraphInclusive.deleteEdges {s(c 0, c 1)}).IsTree ∧
          ∀ r ∈ Set.range c, ∀ (z : U)
            (p : (D.toSimpleGraphInclusive.deleteEdges
              {e | ∃ i : ZMod m, e = s(c i, c (i + 1))}).Walk r z),
            p.IsPath → ∀ d ∈ p.darts, D.Adj d.fst d.snd) := rfl
/-- Characterization of `IsNaturallyOrientedUnicyclic`. -/
@[simp, grind =] theorem isNaturallyOrientedUnicyclic_iff {U : Type*} {D : Digraph U} :
    IsNaturallyOrientedUnicyclic D ↔
      D.IsOriented ∧
        ∃ m : ℕ, 3 ≤ m ∧ ∃ c : ZMod m ↪ U,
          (∀ i : ZMod m, D.Adj (c i) (c (i + 1))) ∧
          (D.toSimpleGraphInclusive.deleteEdges {s(c 0, c 1)}).IsTree ∧
          ∀ r ∈ Set.range c, ∀ (z : U)
            (p : (D.toSimpleGraphInclusive.deleteEdges
              {e | ∃ i : ZMod m, e = s(c i, c (i + 1))}).Walk r z),
            p.IsPath → ∀ d ∈ p.darts, D.Adj d.fst d.snd := Iff.rfl

/-- Every finite naturally oriented unicyclic digraph has a unicyclic underlying simple graph
(`SimpleGraph.IsUnicyclic`). -/
theorem IsNaturallyOrientedUnicyclic.isUnicyclic {U : Type*} [Fintype U] {D : Digraph U}
    (hD : IsNaturallyOrientedUnicyclic D) [DecidableRel D.toSimpleGraphInclusive.Adj] :
    D.toSimpleGraphInclusive.IsUnicyclic := by
  classical
  obtain ⟨hor, m, _, c, hc_adj, htree, _⟩ := hD
  have hadj01 : D.Adj (c 0) (c 1) := by simpa using hc_adj 0
  have hG_adj : D.toSimpleGraphInclusive.Adj (c 0) (c 1) :=
    ⟨hor.isLoopless.ne_of_adj hadj01, Or.inl hadj01⟩
  have _ : Nonempty U := htree.connected.nonempty
  refine SimpleGraph.isUnicyclic_iff.mpr
    ⟨⟨htree.connected.preconnected.mono (SimpleGraph.deleteEdges_le _)⟩, ?_⟩
  have hcard_tree := htree.card_edgeFinset
  have hmem : s(c 0, c 1) ∈ D.toSimpleGraphInclusive.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr hG_adj
  have hdel : (D.toSimpleGraphInclusive.deleteEdges {s(c 0, c 1)}).edgeFinset =
      D.toSimpleGraphInclusive.edgeFinset.erase s(c 0, c 1) := by
    ext e; simp [SimpleGraph.mem_edgeFinset, and_comm]
  rw [hdel, Finset.card_erase_add_one hmem] at hcard_tree
  exact hcard_tree

private lemma zmod_two_ne_zero {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m) ≠ 0 := fun h2 ↦ by
  have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 m).mp (by exact_mod_cast h2))
  omega

/-- Every directed cycle of length `m ≥ 3` is naturally oriented unicyclic. -/
theorem isNaturallyOrientedUnicyclic_of_directedCycle {U : Type*} {D : Digraph U}
    (hD : D.IsOriented) {m : ℕ} (hm : 3 ≤ m) (c : ZMod m ≃ U)
    (hG : D.toSimpleGraphInclusive =
      SimpleGraph.fromRel (fun x y ↦ c.symm y = c.symm x + 1 ∨ c.symm x = c.symm y + 1))
    (hc : ∀ i : ZMod m, D.Adj (c i) (c (i + 1))) : IsNaturallyOrientedUnicyclic D := by
  refine ⟨hD, m, hm, c.toEmbedding, hc, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    let _ : NeZero (k + 3) := ⟨by omega⟩
    let e₀ : Fin (k + 3) ≃ ZMod (k + 3) :=
      { toFun := fun i ↦ (i.val : ZMod (k + 3)) + 1
        invFun := fun z ↦ ⟨(z - 1).val, ZMod.val_lt (z - 1)⟩
        left_inv := fun i ↦ by
          ext; simp only [add_sub_cancel_right]; exact ZMod.val_natCast_of_lt i.isLt
        right_inv := fun z ↦ by simp only [ZMod.natCast_zmod_val, sub_add_cancel] }
    have he₀_apply (i : Fin (k + 3)) : e₀ i = (i.val : ZMod (k + 3)) + 1 := rfl
    have he₀_eq_zero_iff (i : Fin (k + 3)) : e₀ i = 0 ↔ i.val = k + 2 := by
      rw [he₀_apply, show (i.val : ZMod (k + 3)) + 1 = ((i.val + 1 : ℕ) : ZMod (k + 3)) by
        push_cast; rfl, ZMod.natCast_eq_zero_iff]
      refine ⟨fun hdvd ↦ ?_, fun h ↦ ⟨1, by omega⟩⟩
      have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd; have := i.isLt; omega
    have he₀_eq_one_iff (i : Fin (k + 3)) : e₀ i = 1 ↔ i.val = 0 := by
      rw [he₀_apply, add_eq_right, ZMod.natCast_eq_zero_iff]
      refine ⟨fun hdvd ↦ ?_, fun h ↦ by simp [h]⟩
      by_contra hne0
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdvd; have := i.isLt; omega
    have hstep_iff (i j : Fin (k + 3)) :
        (e₀ j = e₀ i + 1 ∧ ¬ ((e₀ i = 0 ∧ e₀ j = 1) ∨ (e₀ i = 1 ∧ e₀ j = 0))) ↔
          i.val + 1 = j.val := by
      refine ⟨?_, fun hij ↦ ⟨by simp only [he₀_apply]; rw [← hij]; push_cast; ring, ?_⟩⟩
      · rintro ⟨heq, hnot⟩
        have heq' : ((j.val : ℕ) : ZMod (k + 3)) = ((i.val + 1 : ℕ) : ZMod (k + 3)) := by
          have hsub := congrArg (fun z : ZMod (k + 3) ↦ z - 1) heq
          simp only [he₀_apply, add_sub_cancel_right] at hsub; push_cast; exact hsub
        by_cases hik : i.val = k + 2
        · have hi0 : e₀ i = 0 := (he₀_eq_zero_iff i).mpr hik
          exact False.elim (hnot (Or.inl ⟨hi0, by rw [heq, hi0, zero_add]⟩))
        · have hilt : i.val + 1 < k + 3 := by have := i.isLt; omega
          have hval := congrArg ZMod.val heq'
          rwa [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt hilt, eq_comm] at hval
      · rw [he₀_eq_zero_iff, he₀_eq_one_iff, he₀_eq_one_iff, he₀_eq_zero_iff]
        have := j.isLt; omega
    let iso : SimpleGraph.pathGraph (k + 3) ≃g
        D.toSimpleGraphInclusive.deleteEdges {s(c 0, c 1)} :=
      { toEquiv := e₀.trans c
        map_rel_iff' := by
          intro i j
          rw [SimpleGraph.deleteEdges_adj, hG, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
          simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Set.mem_singleton_iff,
            Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq]
          refine ⟨?_, ?_⟩
          · rintro ⟨⟨_, (h1 | h2) | (h2 | h1)⟩, hnot01⟩
            · exact Or.inl ((hstep_iff i j).mp ⟨h1, hnot01⟩)
            · exact Or.inr ((hstep_iff j i).mp
                ⟨h2, fun h ↦ hnot01 (h.symm.imp And.symm And.symm)⟩)
            · exact Or.inr ((hstep_iff j i).mp
                ⟨h2, fun h ↦ hnot01 (h.symm.imp And.symm And.symm)⟩)
            · exact Or.inl ((hstep_iff i j).mp ⟨h1, hnot01⟩)
          · rintro (h1 | h2)
            · obtain ⟨heq, hnot⟩ := (hstep_iff i j).mpr h1
              exact ⟨⟨fun h ↦ by have := e₀.injective (c.injective h); omega,
                Or.inl (Or.inl heq)⟩, hnot⟩
            · obtain ⟨heq, hnot⟩ := (hstep_iff j i).mpr h2
              exact ⟨⟨fun h ↦ by have := e₀.injective (c.injective h); omega,
                Or.inl (Or.inr heq)⟩, fun h ↦ hnot (h.symm.imp And.symm And.symm)⟩ }
    exact iso.isTree_iff.mp (SimpleGraph.isTree_pathGraph_add_one (k + 2))
  · rintro r _ z p _ ⟨⟨u, v⟩, hadj⟩ _
    exfalso
    rw [SimpleGraph.deleteEdges_adj, hG, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨⟨_, hrel⟩, hnot_cyc⟩ := hadj
    have hcyc : ∀ a b : U, (c.symm b = c.symm a + 1 ∨ c.symm a = c.symm b + 1) →
        s(a, b) ∈ {e : Sym2 U | ∃ i : ZMod m, e = s(c i, c (i + 1))} := by
      rintro a b (hab | hba)
      · exact ⟨c.symm a, by rw [c.apply_symm_apply, ← hab, c.apply_symm_apply]⟩
      · exact ⟨c.symm b, by rw [c.apply_symm_apply, ← hba, c.apply_symm_apply, Sym2.eq_swap]⟩
    exact hnot_cyc (hcyc u v (hrel.elim id fun h ↦ h.symm))

private lemma degreeD_gt_one_of_two_mem {U : Type*} [Fintype U] {H : Digraph U} {y u₁ u₂ : U}
    (hne : u₁ ≠ u₂) (hu₁ : u₁ ∈ neighborSetD H y) (hu₂ : u₂ ∈ neighborSetD H y) :
    1 < degreeD H y := by
  classical
  rw [degreeD_def]
  have hsub : ({u₁, u₂} : Finset U) ⊆ (neighborSetD H y).toFinite.toFinset := fun z hz ↦ by
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hu₁) fun h ↦ Finset.mem_singleton.mp h ▸ hu₂
  have hcard := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hcard; omega

private lemma last_dart_mem_darts_concat {U : Type*} {G : SimpleGraph U} {r y x : U}
    (q : G.Walk r y) (hyx : G.Adj y x) :
    (⟨(y, x), hyx⟩ : G.Dart) ∈ (q.concat hyx).darts := by
  induction q with
  | nil => simp [SimpleGraph.Walk.concat_nil]
  | cons _ _ ih =>
    rw [SimpleGraph.Walk.concat_cons, SimpleGraph.Walk.darts_cons]
    exact List.mem_cons_of_mem _ (ih hyx)

private lemma exists_path_from_cycle_in_forest {U : Type*} {G : SimpleGraph U} {m : ℕ}
    (c : ZMod m ↪ U) {x : U} (hx : x ∉ Set.range c) :
    ∀ (n : ℕ) {u : U}, u ∈ Set.range c → ∀ (q : G.Walk u x), q.IsPath → q.length ≤ n →
      ∃ r ∈ Set.range c,
        ∃ p : (G.deleteEdges {e | ∃ i : ZMod m, e = s(c i, c (i + 1))}).Walk r x, p.IsPath := by
  classical
  intro n; induction n with
  | zero =>
    intro u hu q _ hlen
    exact False.elim (hx (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.mp hlen) ▸ hu))
  | succ n ih =>
    intro u hu q hq hlen
    cases q with
    | nil => exact False.elim (hx hu)
    | @cons _ w _ hadj q' =>
      have hq' : q'.IsPath := hq.of_cons
      have hlen' : q'.length ≤ n := by rw [SimpleGraph.Walk.length_cons] at hlen; omega
      by_cases hhit : ∃ v ∈ q'.support, v ∈ Set.range c
      · obtain ⟨v, hv_supp, hv_cyc⟩ := hhit
        refine ih hv_cyc (q'.dropUntil v hv_supp) (hq'.dropUntil hv_supp) ?_
        rw [SimpleGraph.Walk.length_dropUntil]; omega
      · push Not at hhit
        have hno_cyc : ∀ e ∈ (SimpleGraph.Walk.cons hadj q').edges,
            e ∉ {e : Sym2 U | ∃ i : ZMod m, e = s(c i, c (i + 1))} := by
          rintro e he ⟨i, rfl⟩
          rcases List.mem_cons.mp (SimpleGraph.Walk.edges_cons hadj q' ▸ he) with heq | he'
          · rcases Sym2.eq_iff.mp heq with ⟨_, hcw⟩ | ⟨hcw, _⟩
            · exact hhit w q'.start_mem_support ⟨i + 1, hcw⟩
            · exact hhit w q'.start_mem_support ⟨i, hcw⟩
          · refine hhit (c i) (SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr ?_) ⟨i, rfl⟩
            exact Or.inr ⟨s(c i, c (i + 1)), he', Sym2.mem_mk_left _ _⟩
        exact ⟨u, hu, (SimpleGraph.Walk.cons hadj q').toDeleteEdges _ hno_cyc, hq.transfer _⟩

/-- In any naturally oriented unicyclic digraph `H`, every vertex `x` has an in-neighbor `y`
satisfying `1 < degreeD H y`. -/
theorem exists_adj_degreeD_gt_one_of_isNaturallyOrientedUnicyclic {U : Type*} [Fintype U]
    {H : Digraph U} (hH : IsNaturallyOrientedUnicyclic H) (x : U) :
    ∃ y : U, H.Adj y x ∧ 1 < degreeD H y := by
  classical
  obtain ⟨_, m, hm, c, hc_adj, htree, haway⟩ := hH
  by_cases hx_cyc : x ∈ Set.range c
  · obtain ⟨k, rfl⟩ := hx_cyc
    let j : ZMod m := k - 1
    refine ⟨c j, sub_add_cancel k 1 ▸ hc_adj j, ?_⟩
    have hu₁ : c (j - 1) ∈ neighborSetD H (c j) :=
      mem_neighborSetD_iff.mpr (Or.inr (by simpa [sub_add_cancel] using hc_adj (j - 1)))
    have hu₂ : c (j + 1) ∈ neighborSetD H (c j) := mem_neighborSetD_iff.mpr (Or.inl (hc_adj j))
    refine degreeD_gt_one_of_two_mem (fun heq ↦ zmod_two_ne_zero hm ?_) hu₁ hu₂
    have hadd := congrArg (fun z : ZMod m ↦ z - j + 1) (c.injective heq)
    ring_nf at hadd; exact hadd.symm
  · obtain ⟨q₀, hq₀⟩ :=
      ((htree.connected.preconnected (c 0) x).mono (SimpleGraph.deleteEdges_le _)).exists_isPath
    obtain ⟨r, hr_cyc, p, hp⟩ :=
      exists_path_from_cycle_in_forest c hx_cyc q₀.length ⟨0, rfl⟩ q₀ hq₀ le_rfl
    obtain ⟨w₀, hw₀, p₀, rfl⟩ :=
      SimpleGraph.Walk.exists_eq_cons_of_ne (fun h : r = x ↦ hx_cyc (h ▸ hr_cyc)) p
    obtain ⟨y, q, hyx_F, hp_eq⟩ := SimpleGraph.Walk.exists_cons_eq_concat hw₀ p₀
    rw [hp_eq] at hp
    have hyx : H.Adj y x :=
      haway r hr_cyc x (q.concat hyx_F) hp ⟨(y, x), hyx_F⟩ (last_dart_mem_darts_concat q hyx_F)
    refine ⟨y, hyx, ?_⟩
    have hx_mem : x ∈ neighborSetD H y := mem_neighborSetD_iff.mpr (Or.inl hyx)
    have hnodup : (q.support ++ [x]).Nodup := by
      simpa [SimpleGraph.Walk.support_concat] using hp.support_nodup
    have hx_not_q : x ∉ q.support := fun hxq ↦
      (List.nodup_append.mp hnodup).2.2 x hxq x (List.mem_singleton_self x) rfl
    by_cases hry : r = y
    · subst hry; obtain ⟨j, rfl⟩ := hr_cyc
      refine degreeD_gt_one_of_two_mem (fun h ↦ hx_cyc ⟨j - 1, h⟩) ?_ hx_mem
      exact mem_neighborSetD_iff.mpr (Or.inr (by simpa [sub_add_cancel] using hc_adj (j - 1)))
    · obtain ⟨w₁, hw₁, q₁, rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hry q
      obtain ⟨z, q₂, hzy_F, hq_eq⟩ := SimpleGraph.Walk.exists_cons_eq_concat hw₁ q₁
      have hz_mem : z ∈ neighborSetD H y :=
        mem_neighborSetD_iff.mpr (SimpleGraph.deleteEdges_adj.mp hzy_F).1.2.symm
      have hz_in_q : z ∈ (SimpleGraph.Walk.cons hw₁ q₁).support := by
        rw [hq_eq, SimpleGraph.Walk.support_concat]; exact List.mem_append_left _ q₂.end_mem_support
      exact degreeD_gt_one_of_two_mem (fun h : z = x ↦ hx_not_q (h ▸ hz_in_q)) hz_mem hx_mem

/-- If `V` is covered by subsets `V_part i` (`i ∈ t`) carrying subdigraphs
`D_part i ≤ D.induce (V_part i)` that are naturally oriented unicyclic and satisfy `w x ≠ 1`
whenever `1 < degreeD (D_part i) x`, then `Set.univ` is a strong vertex cover of `(D, w)`. -/
theorem isStrongVertexCover_univ_of_naturallyOrientedUnicyclic_cover {V ι : Type*}
    {D : Digraph V} {w : V → ℕ} {t : Finset ι} {V_part : ι → Set V}
    [∀ i, Fintype (V_part i)] {D_part : ∀ i, Digraph (V_part i)}
    (hunion : ⋃ i ∈ t, V_part i = Set.univ)
    (hle : ∀ i ∈ t, D_part i ≤ D.induce (V_part i))
    (huni : ∀ i ∈ t, IsNaturallyOrientedUnicyclic (D_part i))
    (hw : ∀ i ∈ t, ∀ x : V_part i, 1 < degreeD (D_part i) x → w x.1 ≠ 1) :
    IsStrongVertexCover D w Set.univ := by
  refine ⟨isVertexCoverD_univ D, fun x _ ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hunion.symm ▸ Set.mem_univ x)
  obtain ⟨y, hyx, hy_deg⟩ :=
    exists_adj_degreeD_gt_one_of_isNaturallyOrientedUnicyclic (huni i hi) ⟨x, hxi⟩
  exact ⟨y.1, by simp, Digraph.induce_adj.mp (hle i hi hyx), hw i hi y hy_deg⟩

/-- **Pitones et al.'s strong vertex cover criterion**: if `V` is partitioned into finite subsets
`V_part i` (`i ∈ t`) equipped with naturally oriented unicyclic subdigraphs
`D_part i ≤ D.induce (V_part i)` such that every vertex of degree strictly greater than `1` in
`D_part i` has weight different from `1`, then `Set.univ` is a strong vertex cover of `(D, w)`. -/
theorem isStrongVertexCover_univ_of_naturallyOrientedUnicyclic_partition {V ι : Type*}
    {D : Digraph V} {w : V → ℕ} {t : Finset ι} {V_part : ι → Set V}
    [∀ i, Fintype (V_part i)] {D_part : ∀ i, Digraph (V_part i)}
    (hpart : (t : Set ι).PairwiseDisjoint V_part ∧ ⋃ i ∈ t, V_part i = Set.univ)
    (hle : ∀ i ∈ t, D_part i ≤ D.induce (V_part i))
    (huni : ∀ i ∈ t, IsNaturallyOrientedUnicyclic (D_part i))
    (hw : ∀ i ∈ t, ∀ x : V_part i, 1 < degreeD (D_part i) x → w x.1 ≠ 1) :
    IsStrongVertexCover D w Set.univ :=
  isStrongVertexCover_univ_of_naturallyOrientedUnicyclic_cover hpart.2 hle huni hw

end NaturallyOrientedUnicyclic

end Papers.arxiv_2006_16748
