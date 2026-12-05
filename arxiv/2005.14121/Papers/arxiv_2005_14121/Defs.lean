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

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph
public import Mathlib.Combinatorics.SimpleGraph.Matching

import PaperLib.Combinatorics.StructuralDecomposition.Split
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Foundational Definitions and Structural Equivalences for Metamour Graphs

Foundational graph-theoretic definitions, constructions, and equivalences for metamours, metamour
graphs, metamour-regularity, graph joins, component-cut graphs, and isomorphism-class counting
carriers on `SimpleGraph V`, formalized under standard Lean axioms inside
`namespace Papers.arxiv_2005_14121`:

1. **Vertex-set adjacency (`SetAdj`)** alongside `SimpleGraph.IsCompleteBetween`.
2. **Edge-set matchings (`SimpleGraph.IsMatchingSet`, `IsPerfectEdgeMatching`)** bridged to
   `Subgraph.IsMatching`, `Subgraph.IsPerfectMatching`, and `SimpleGraph.deleteEdges`.
3. **Metamours and the metamour graph (`IsMetamour`, `metamourGraph`)**: extended-distance-$2$
   relation via `SimpleGraph.distGraph`, common-neighbor and connected-distance characterizations,
   computable decidability, isomorphism functoriality, $M \le G^{\mathrm{c}}$, and diameter bounds.
4. **Metamour-degree and $k$-metamour-regularity (`metamourDegree`, `maxMetamourDegree`,
   `IsMetamourRegular`)**: $k$-regularity of $M$, even vertex count for odd $k$, and
   $\deg_G(v) + \deg_M(v) = \lvert V \rvert - 1$.
5. **Cycle complements, joins, and the component-cut graph (`componentComplJoin`,
   `cycleComplJoin`, `componentCutGraph`)** reusing `SimpleGraph.join` and
   `SimpleGraph.sigmaJoin`: complements of $C_3, C_4, C_5$, complete multipartite $K_{3,\dots,3}$,
   $M^{\mathrm{c}}$ isomorphism, $G^M$, and TFAE characterizations of $M = G^{\mathrm{c}}$.
6. **Unlabeled graphs and counting functions (`isoSetoid`, `UnlabeledGraph`,
   `countConnectedMetamourRegular`, `countMetamourRegular`,
   `countConnectedAtMostOneMetamour`, `countAtMostOneMetamour`)**.

## Main declarations

- `Papers.arxiv_2005_14121.SetAdj`, `Papers.arxiv_2005_14121.isMatchingSet_iff_unique_endpoint`,
  `Papers.arxiv_2005_14121.IsPerfectEdgeMatching`, `Papers.arxiv_2005_14121.edgeSubgraph`
- `Papers.arxiv_2005_14121.IsMetamour`, `Papers.arxiv_2005_14121.metamourGraph`,
  `Papers.arxiv_2005_14121.isMetamour_iff`, `Papers.arxiv_2005_14121.isMetamour_iff_dist`,
  `Papers.arxiv_2005_14121.isoMetamourGraph`, `Papers.arxiv_2005_14121.metamourGraph_le_compl`,
  `Papers.arxiv_2005_14121.metamourGraph_eq_compl_iff_diam`
- `Papers.arxiv_2005_14121.metamourDegree`, `Papers.arxiv_2005_14121.maxMetamourDegree`,
  `Papers.arxiv_2005_14121.IsMetamourRegular`,
  `Papers.arxiv_2005_14121.isMetamourRegular_iff_metamourGraph_isRegularOfDegree`,
  `Papers.arxiv_2005_14121.even_card_of_isMetamourRegular_odd`,
  `Papers.arxiv_2005_14121.metamourGraph_eq_compl_iff_degree_add_metamourDegree`
- `Papers.arxiv_2005_14121.compl_cycleGraph_three`,
  `Papers.arxiv_2005_14121.nonempty_compl_cycleGraph_four_iso`,
  `Papers.arxiv_2005_14121.nonempty_compl_cycleGraph_five_iso`,
  `Papers.arxiv_2005_14121.cycleComplJoin_three_eq_completeMultipartiteGraph`,
  `Papers.arxiv_2005_14121.componentComplJoin`,
  `Papers.arxiv_2005_14121.componentComplJoinIsoCompl`,
  `Papers.arxiv_2005_14121.cycleComplJoin`, `Papers.arxiv_2005_14121.componentCutGraph`,
  `Papers.arxiv_2005_14121.metamourGraph_eq_compl_and_two_le_components_tfae`,
  `Papers.arxiv_2005_14121.isMetamourRegular_metamourGraph_eq_compl_tfae`,
  `Papers.arxiv_2005_14121.isMetamourRegular_iso_top_iff_zero`
- `Papers.arxiv_2005_14121.isoSetoid`, `Papers.arxiv_2005_14121.UnlabeledGraph`,
  `Papers.arxiv_2005_14121.countConnectedMetamourRegular`,
  `Papers.arxiv_2005_14121.countMetamourRegular`,
  `Papers.arxiv_2005_14121.countConnectedAtMostOneMetamour`,
  `Papers.arxiv_2005_14121.countAtMostOneMetamour`

## Source correspondence

Section 2 (`sec:formal-stuff`) and Section 4 (`sec:proof:foundations`) of Gaar–Krenn
(`arXiv:2005.14121v6`): `sec:definitions` (`SetAdj`, `SimpleGraph.IsMatchingSet`,
`IsPerfectEdgeMatching`), `rem:frequently-used-complements` (`compl_cycleGraph_three`,
`nonempty_compl_cycleGraph_four_iso`, `nonempty_compl_cycleGraph_five_iso`,
`cycleComplJoin_three_eq_completeMultipartiteGraph`), Section 2.2 (`IsMetamour`, `metamourGraph`),
`observation:mm-subgraph-complement` (`metamourGraph_le_compl`), `pro:mm-eq-complement:diameter`
(`metamourGraph_eq_compl_iff_diam_or_eq_top`, `metamourGraph_eq_compl_iff_diam`), `def:mm-degree`
(`metamourDegree`, `maxMetamourDegree`, `IsMetamourRegular`), `obs:kmr-iff-metamourgraphkr`
(`isMetamourRegular_iff_metamourGraph_isRegularOfDegree`), Section 2.3 parity observation
(`even_card_of_isMetamourRegular_odd`), `pro:mm-eq-complement:degree`
(`metamourGraph_eq_compl_iff_degree_add_metamourDegree`), `sec:joins` (`connected_join`,
`metamourGraph_join`, `componentComplJoin`, `componentComplJoinIsoCompl`, `cycleComplJoin`),
`pro:join-and-mm-graphs` (`metamourGraph_eq_compl_and_two_le_components_tfae`),
`pro:regular-join-and-mm-graphs` (`isMetamourRegular_metamourGraph_eq_compl_tfae`,
`isMetamourRegular_iso_top_iff_zero`), `thm:kmmr:metamour-graph-not-connected`
(`componentCutGraph`), and `cor:0mmr-counting` / `cor:1mmr-counting` / `cor:max1mm-counting` /
`cor:2mmr:counting` (`UnlabeledGraph`, `countConnectedMetamourRegular`, `countMetamourRegular`,
`countConnectedAtMostOneMetamour`, `countAtMostOneMetamour`).
-/

public section

namespace Papers.arxiv_2005_14121

open SimpleGraph

variable {V W : Type*}

/-! ### 1. Set Adjacency -/

/-- Subset `W₁` is adjacent to `W₂` in `G` when some vertex in `W₁` is adjacent to some vertex
in `W₂`. Complete adjacency between `W₁` and `W₂` is `SimpleGraph.IsCompleteBetween`. -/
def SetAdj (G : SimpleGraph V) (W₁ W₂ : Set V) : Prop := ∃ v₁ ∈ W₁, ∃ v₂ ∈ W₂, G.Adj v₁ v₂

/-- Definitional expansion of `SetAdj`. -/
theorem setAdj_def (G : SimpleGraph V) (W₁ W₂ : Set V) :
    SetAdj G W₁ W₂ = (∃ v₁ ∈ W₁, ∃ v₂ ∈ W₂, G.Adj v₁ v₂) := by rfl

@[grind =] theorem setAdj_iff {G : SimpleGraph V} {W₁ W₂ : Set V} :
    SetAdj G W₁ W₂ ↔ ∃ v₁ ∈ W₁, ∃ v₂ ∈ W₂, G.Adj v₁ v₂ := by rfl

/-- Negation of subset adjacency: no vertex of `W₁` is adjacent in `G` to any vertex of `W₂`. -/
theorem not_setAdj_iff {G : SimpleGraph V} {W₁ W₂ : Set V} :
    ¬SetAdj G W₁ W₂ ↔ ∀ v₁ ∈ W₁, ∀ v₂ ∈ W₂, ¬G.Adj v₁ v₂ := by
  simp [setAdj_iff]

/-- Symmetry of subset adjacency `SetAdj`. -/
@[symm] theorem SetAdj.symm {G : SimpleGraph V} {W₁ W₂ : Set V} (h : SetAdj G W₁ W₂) :
    SetAdj G W₂ W₁ := by
  rw [setAdj_iff] at h ⊢
  obtain ⟨v₁, hv₁, v₂, hv₂, hadj⟩ := h
  exact ⟨v₂, hv₂, v₁, hv₁, hadj.symm⟩

/-- Subset adjacency `SetAdj` is symmetric in its two vertex sets. -/
theorem setAdj_comm {G : SimpleGraph V} {W₁ W₂ : Set V} :
    SetAdj G W₁ W₂ ↔ SetAdj G W₂ W₁ :=
  ⟨SetAdj.symm, SetAdj.symm⟩

/-- Complete adjacency between nonempty vertex sets implies existential subset adjacency. -/
theorem isCompleteBetween_imp_setAdj {G : SimpleGraph V} {W₁ W₂ : Set V}
    (h : G.IsCompleteBetween W₁ W₂) (h₁ : W₁.Nonempty) (h₂ : W₂.Nonempty) : SetAdj G W₁ W₂ := by
  obtain ⟨v₁, hv₁⟩ := h₁
  obtain ⟨v₂, hv₂⟩ := h₂
  exact setAdj_iff.mpr ⟨v₁, hv₁, v₂, hv₂, h hv₁ hv₂⟩

@[simp] theorem setAdj_empty_left (G : SimpleGraph V) (W : Set V) : ¬SetAdj G ∅ W := by
  rw [setAdj_iff]; rintro ⟨_, ⟨⟩, _⟩

@[simp] theorem setAdj_empty_right (G : SimpleGraph V) (W : Set V) : ¬SetAdj G W ∅ := by
  rw [setAdj_iff]; rintro ⟨_, _, _, ⟨⟩, _⟩

@[simp] theorem setAdj_singleton_left {G : SimpleGraph V} {v : V} {W : Set V} :
    SetAdj G {v} W ↔ ∃ w ∈ W, G.Adj v w := by simp [setAdj_iff]

@[simp] theorem setAdj_singleton_right {G : SimpleGraph V} {W : Set V} {w : V} :
    SetAdj G W {w} ↔ ∃ v ∈ W, G.Adj v w := by simp [setAdj_iff]

/-- Monotonicity of `SetAdj` in both subset arguments. -/
theorem SetAdj.mono {G : SimpleGraph V} {W₁ W₁' W₂ W₂' : Set V}
    (h₁ : W₁ ⊆ W₁') (h₂ : W₂ ⊆ W₂') (h : SetAdj G W₁ W₂) : SetAdj G W₁' W₂' := by
  rw [setAdj_iff] at h ⊢
  obtain ⟨v₁, hv₁, v₂, hv₂, hadj⟩ := h
  exact ⟨v₁, h₁ hv₁, v₂, h₂ hv₂, hadj⟩

/-! ### 2. Edge-Set Matchings -/

/-- Endpoint-uniqueness characterization of `SimpleGraph.IsMatchingSet`: `μ ⊆ G.edgeSet` and every
vertex of `G` is incident to at most one edge in `μ`. -/
theorem isMatchingSet_iff_unique_endpoint {G : SimpleGraph V} {μ : Set (Sym2 V)} :
    G.IsMatchingSet μ ↔
      μ ⊆ G.edgeSet ∧ ∀ ⦃v u w : V⦄, s(v, u) ∈ μ → s(v, w) ∈ μ → u = w := by
  rw [isMatchingSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun hpair v u w hu hw ↦ ?_, fun huniq e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · by_cases heq : s(v, u) = s(v, w)
    · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · exact False.elim (Set.disjoint_left.mp (hpair hu hw heq) (Sym2.mem_mk_left v u)
        (Sym2.mem_mk_left v w))
  · dsimp only
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
    exact hne (congrArg (s(v, ·)) (huniq he₁ he₂))

/-- A set of edges `μ ⊆ G.edgeSet` is a perfect matching in `G` if every vertex of `G` is incident
to a unique edge in `μ`. -/
def IsPerfectEdgeMatching (G : SimpleGraph V) (μ : Set (Sym2 V)) : Prop :=
  μ ⊆ G.edgeSet ∧ ∀ v : V, ∃! w : V, s(v, w) ∈ μ

/-- Definitional expansion of `IsPerfectEdgeMatching`. -/
theorem isPerfectEdgeMatching_def (G : SimpleGraph V) (μ : Set (Sym2 V)) :
    IsPerfectEdgeMatching G μ = (μ ⊆ G.edgeSet ∧ ∀ v : V, ∃! w : V, s(v, w) ∈ μ) := by rfl

@[grind =] theorem isPerfectEdgeMatching_iff {G : SimpleGraph V} {μ : Set (Sym2 V)} :
    IsPerfectEdgeMatching G μ ↔ μ ⊆ G.edgeSet ∧ ∀ v : V, ∃! w : V, s(v, w) ∈ μ := by rfl

/-- Every perfect edge-set matching is a matching set in `G`. -/
theorem IsPerfectEdgeMatching.isMatchingSet {G : SimpleGraph V} {μ : Set (Sym2 V)}
    (h : IsPerfectEdgeMatching G μ) : G.IsMatchingSet μ := by
  rw [isPerfectEdgeMatching_iff] at h
  exact isMatchingSet_iff_unique_endpoint.mpr ⟨h.1, fun v _ _ hu hw ↦ (h.2 v).unique hu hw⟩

/-- No diagonal element `s(v, v)` lies in a matching set of `G`. -/
theorem ne_of_mem_of_isMatchingSet {G : SimpleGraph V} {μ : Set (Sym2 V)}
    (h : G.IsMatchingSet μ) {v w : V} (hvw : s(v, w) ∈ μ) : v ≠ w :=
  G.ne_of_adj (h.1 hvw)

/-- Complement of `(⊤ : SimpleGraph V).deleteEdges μ`: its off-diagonal edges are those in `μ`. -/
theorem compl_deleteEdges_top (μ : Set (Sym2 V)) :
    ((⊤ : SimpleGraph V).deleteEdges μ)ᶜ = fromEdgeSet μ := by
  ext v w
  rw [compl_adj, deleteEdges_adj, top_adj, fromEdgeSet_adj]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨by_contra fun hn ↦ h ⟨hne, hn⟩, hne⟩,
    fun ⟨hm, hne⟩ ↦ ⟨hne, fun ⟨_, hn⟩ ↦ hn hm⟩⟩

/-- The subgraph of `G` spanned by the endpoints of `μ ∩ G.edgeSet` with edges from `μ`. -/
def edgeSubgraph (G : SimpleGraph V) (μ : Set (Sym2 V)) : Subgraph G where
  verts := {v : V | ∃ w : V, s(v, w) ∈ μ ∧ G.Adj v w}
  Adj v w := s(v, w) ∈ μ ∧ G.Adj v w
  adj_sub h := h.2
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun {_ _} h ↦ ⟨by rw [Sym2.eq_swap]; exact h.1, h.2.symm⟩⟩

/-- Definitional expansion of `edgeSubgraph`. -/
theorem edgeSubgraph_def (G : SimpleGraph V) (μ : Set (Sym2 V)) :
    edgeSubgraph G μ =
      { verts := {v : V | ∃ w : V, s(v, w) ∈ μ ∧ G.Adj v w}
        Adj := fun v w ↦ s(v, w) ∈ μ ∧ G.Adj v w
        adj_sub := fun h ↦ h.2, edge_vert := fun h ↦ ⟨_, h⟩
        symm := ⟨fun {_ _} h ↦ ⟨by rw [Sym2.eq_swap]; exact h.1, h.2.symm⟩⟩ } := by rfl

@[simp] theorem edgeSubgraph_verts (G : SimpleGraph V) (μ : Set (Sym2 V)) :
    (edgeSubgraph G μ).verts = {v : V | ∃ w : V, s(v, w) ∈ μ ∧ G.Adj v w} := by rfl

@[simp, grind =] theorem edgeSubgraph_adj {G : SimpleGraph V} {μ : Set (Sym2 V)} {v w : V} :
    (edgeSubgraph G μ).Adj v w ↔ s(v, w) ∈ μ ∧ G.Adj v w := by rfl

@[simp] theorem edgeSubgraph_edgeSet (G : SimpleGraph V) (μ : Set (Sym2 V)) :
    (edgeSubgraph G μ).edgeSet = μ ∩ G.edgeSet := by
  ext e; induction e using Sym2.ind with | _ v w => simp

/-- Bridge equivalence between `G.IsMatchingSet μ` and `Subgraph.IsMatching` on
`edgeSubgraph G μ`. -/
theorem isMatchingSet_iff_isMatching_edgeSubgraph {G : SimpleGraph V} {μ : Set (Sym2 V)} :
    G.IsMatchingSet μ ↔ μ ⊆ G.edgeSet ∧ (edgeSubgraph G μ).IsMatching := by
  rw [isMatchingSet_iff_unique_endpoint]
  exact ⟨fun ⟨hsub, huniq⟩ ↦
      ⟨hsub, fun _ ⟨w, hwμ, hwadj⟩ ↦ ⟨w, edgeSubgraph_adj.mpr ⟨hwμ, hwadj⟩,
        fun _ hy ↦ huniq (edgeSubgraph_adj.mp hy).1 hwμ⟩⟩,
    fun ⟨hsub, hm⟩ ↦ ⟨hsub, fun _ _ _ hu hw ↦
      hm.eq_of_adj_left (edgeSubgraph_adj.mpr ⟨hu, hsub hu⟩)
        (edgeSubgraph_adj.mpr ⟨hw, hsub hw⟩)⟩⟩

/-- Bridge equivalence between `IsPerfectEdgeMatching G μ` and `Subgraph.IsPerfectMatching` on
`(⊤ : Subgraph (fromEdgeSet μ))`. -/
theorem isPerfectEdgeMatching_iff_isPerfectMatching_top {G : SimpleGraph V} {μ : Set (Sym2 V)} :
    IsPerfectEdgeMatching G μ ↔
      μ ⊆ G.edgeSet ∧ (⊤ : Subgraph (fromEdgeSet μ)).IsPerfectMatching := by
  rw [isPerfectEdgeMatching_iff, Subgraph.isPerfectMatching_iff]
  refine and_congr_right fun hsub ↦ forall_congr' fun v ↦ existsUnique_congr fun w ↦ ?_
  rw [Subgraph.top_adj, fromEdgeSet_adj]
  exact ⟨fun hμ ↦ ⟨hμ, G.ne_of_adj (hsub hμ)⟩, And.left⟩

/-- When `μ ⊆ G.edgeSet`, `IsPerfectEdgeMatching G μ` is equivalent to
`(⊤ : Subgraph (fromEdgeSet μ)).IsPerfectMatching`. -/
theorem isPerfectEdgeMatching_iff_of_subset {G : SimpleGraph V} {μ : Set (Sym2 V)}
    (hμ : μ ⊆ G.edgeSet) :
    IsPerfectEdgeMatching G μ ↔ (⊤ : Subgraph (fromEdgeSet μ)).IsPerfectMatching := by
  rw [isPerfectEdgeMatching_iff_isPerfectMatching_top, and_iff_right hμ]

/-- Every subgraph matching `M : Subgraph G` yields a matching set `M.edgeSet` in `G`. -/
theorem isMatchingSet_of_isMatching {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) : G.IsMatchingSet M.edgeSet :=
  isMatchingSet_iff_unique_endpoint.mpr
    ⟨M.edgeSet_subset, fun _ _ _ hu hw ↦ hM.eq_of_adj_left hu hw⟩

/-- Every perfect subgraph matching `M : Subgraph G` yields a perfect edge-set matching
`M.edgeSet`. -/
theorem isPerfectEdgeMatching_of_isPerfectMatching {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsPerfectMatching) : IsPerfectEdgeMatching G M.edgeSet :=
  isPerfectEdgeMatching_iff.mpr ⟨M.edgeSet_subset, Subgraph.isPerfectMatching_iff.mp hM⟩

/-! ### 3. Metamours and the Metamour Graph -/

/-- Vertex `v` is a metamour of `w` in `G` if their extended graph distance in `G` is `2`. -/
def IsMetamour (G : SimpleGraph V) (v w : V) : Prop := G.edist v w = 2

/-- Definitional expansion of `IsMetamour`. -/
theorem isMetamour_def (G : SimpleGraph V) (v w : V) :
    IsMetamour G v w = (G.edist v w = 2) := by rfl

/-- Characterization of `IsMetamour` via `G.edist v w = 2`. -/
theorem isMetamour_iff_edist {G : SimpleGraph V} {v w : V} :
    IsMetamour G v w ↔ G.edist v w = 2 := by rfl

/-- The metamour graph of `G` has vertex type `V` and joins vertices at extended distance `2`. -/
def metamourGraph (G : SimpleGraph V) : SimpleGraph V := G.distGraph 2

/-- Definitional expansion of `metamourGraph`. -/
theorem metamourGraph_def (G : SimpleGraph V) : metamourGraph G = G.distGraph 2 := by rfl

/-- Distinctness of metamour pairs. -/
theorem IsMetamour.ne {G : SimpleGraph V} {v w : V} (h : IsMetamour G v w) : v ≠ w := by
  rintro rfl; rw [isMetamour_iff_edist, edist_self] at h; norm_num at h

/-- No vertex is a metamour of itself. -/
@[simp] theorem not_isMetamour_self (G : SimpleGraph V) (v : V) : ¬IsMetamour G v v :=
  fun h ↦ h.ne rfl

/-- Metamours in `G` are never directly adjacent in `G`. -/
theorem IsMetamour.not_adj {G : SimpleGraph V} {v w : V} (h : IsMetamour G v w) : ¬G.Adj v w := by
  intro hadj
  have h1 : G.edist v w = 1 := edist_eq_one_iff_adj.mpr hadj
  rw [isMetamour_iff_edist, h1] at h; norm_num at h

/-- Symmetry of the metamour relation. -/
@[symm] theorem IsMetamour.symm {G : SimpleGraph V} {v w : V} (h : IsMetamour G v w) :
    IsMetamour G w v := by rw [isMetamour_iff_edist, edist_comm]; exact h

/-- The metamour relation is symmetric. -/
theorem isMetamour_comm {G : SimpleGraph V} {v w : V} :
    IsMetamour G v w ↔ IsMetamour G w v :=
  ⟨IsMetamour.symm, IsMetamour.symm⟩

@[simp, grind =] theorem metamourGraph_adj {G : SimpleGraph V} {v w : V} :
    (metamourGraph G).Adj v w ↔ IsMetamour G v w := by
  rw [metamourGraph_def, distGraph_adj, Nat.cast_ofNat, ← isMetamour_iff_edist,
    and_iff_right_iff_imp]
  exact IsMetamour.ne

/-- Two vertices are metamours in `G` if and only if they are distinct, non-adjacent in `G`, and
share a common neighbor in `G`. -/
theorem isMetamour_iff {G : SimpleGraph V} {v w : V} :
    IsMetamour G v w ↔ v ≠ w ∧ ¬G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj u w := by
  rw [isMetamour_iff_edist, edist_eq_two_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    simp only [Set.Nonempty, mem_commonNeighbors, adj_comm (G := G) (u := w)]

/-- On a connected graph `G`, `v` and `w` are metamours if and only if `G.dist v w = 2`. -/
theorem isMetamour_iff_dist {G : SimpleGraph V} (hG : G.Connected) {v w : V} :
    IsMetamour G v w ↔ G.dist v w = 2 := by
  rw [← metamourGraph_adj, metamourGraph_def, hG.distGraph_adj_iff_of_pos (by omega)]

/-- Computable decidability of adjacency in `metamourGraph G` on a finite decidable graph. -/
instance instDecidableRelMetamourGraphAdj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (metamourGraph G).Adj :=
  fun v w ↦ decidable_of_iff (v ≠ w ∧ ¬G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj u w)
    (by rw [metamourGraph_adj, isMetamour_iff])

/-- Computable decidability of `IsMetamour G` on a finite decidable graph. -/
instance instDecidableRelIsMetamour [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (IsMetamour G) :=
  fun v w ↦ decidable_of_iff ((metamourGraph G).Adj v w) metamourGraph_adj

/-- A graph isomorphism `G ≃g H` induces an isomorphism `metamourGraph G ≃g metamourGraph H`. -/
def isoMetamourGraph {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    metamourGraph G ≃g metamourGraph H := by
  rw [metamourGraph_def, metamourGraph_def]
  exact φ.distGraph 2

@[simp] theorem isoMetamourGraph_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (v : V) : isoMetamourGraph φ v = φ v := by rfl

@[simp] theorem isoMetamourGraph_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (w : W) : (isoMetamourGraph φ).symm w = φ.symm w := by rfl

/-- Graph isomorphisms preserve and reflect the metamour relation. -/
theorem iso_isMetamour_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {v w : V} :
    IsMetamour H (φ v) (φ w) ↔ IsMetamour G v w := by
  rw [← metamourGraph_adj, ← metamourGraph_adj]
  exact (isoMetamourGraph φ).map_adj_iff

/-- The metamour graph of any simple graph `G` is a subgraph of its complement `Gᶜ`. -/
theorem metamourGraph_le_compl (G : SimpleGraph V) : metamourGraph G ≤ Gᶜ := by
  intro v w h; rw [metamourGraph_adj] at h; rw [compl_adj]; exact ⟨h.ne, h.not_adj⟩

@[simp] theorem metamourGraph_bot : metamourGraph (⊥ : SimpleGraph V) = ⊥ := by
  ext v w; simp [isMetamour_iff]

@[simp] theorem metamourGraph_top : metamourGraph (⊤ : SimpleGraph V) = ⊥ :=
  eq_bot_iff.mpr (by simpa only [compl_top] using metamourGraph_le_compl (⊤ : SimpleGraph V))

/-- Equivalence between `G = ⊤` and isomorphism to the complete graph on `Fin (Fintype.card V)`. -/
theorem eq_top_iff_nonempty_iso_top_fin [Fintype V] {G : SimpleGraph V} :
    G = ⊤ ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  refine ⟨fun h ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩
  · subst h; exact ⟨{ toEquiv := Fintype.equivFin V, map_rel_iff' := by simp }⟩
  · ext a b; rw [top_adj, ← φ.map_adj_iff, top_adj, φ.injective.ne_iff]

private lemma diam_eq_two_or_eq_top_of_ediam_le_two [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hediam_le : G.ediam ≤ 2) : G.diam = 2 ∨ G = ⊤ := by
  have : Nonempty V := hG.nonempty
  cases subsingleton_or_nontrivial V
  · have : Subsingleton (SimpleGraph V) := SimpleGraph.subsingleton_iff.mpr ‹Subsingleton V›
    exact Or.inr (Subsingleton.elim _ _)
  · have hediam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
    have hcast : (G.diam : ℕ∞) = G.ediam := natCast_diam_eq_ediam_iff.mpr hediam
    have hdiam_pos : G.diam ≠ 0 := diam_ne_zero_of_ediam_ne_top hediam
    have hdiam_le : G.diam ≤ 2 := by rw [← hcast] at hediam_le; exact_mod_cast hediam_le
    rcases (by omega : G.diam = 2 ∨ G.diam = 1) with hd2 | hd1
    · exact Or.inl hd2
    · exact Or.inr (diam_eq_one.mp hd1)

/-- On a finite connected graph `G`, the metamour graph equals the complement `Gᶜ` if and only if
`G` has diameter `2` or `G = ⊤`. -/
theorem metamourGraph_eq_compl_iff_diam_or_eq_top [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : metamourGraph G = Gᶜ ↔ G.diam = 2 ∨ G = ⊤ := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun hM ↦ diam_eq_two_or_eq_top_of_ediam_le_two hG ?_, fun h ↦ ?_⟩
  · refine ediam_le_of_edist_le fun u v ↦ ?_
    by_cases huv : u = v
    · simp [huv]
    · by_cases hadj : G.Adj u v
      · rw [edist_eq_one_iff_adj.mpr hadj]; norm_num
      · have hm : (metamourGraph G).Adj u v := by rw [hM, compl_adj]; exact ⟨huv, hadj⟩
        rw [metamourGraph_adj, isMetamour_iff_edist] at hm; rw [hm]
  · cases subsingleton_or_nontrivial V
    · have : Subsingleton (SimpleGraph V) := SimpleGraph.subsingleton_iff.mpr ‹Subsingleton V›
      exact Subsingleton.elim _ _
    · have hediam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
      have hcast : (G.diam : ℕ∞) = G.ediam := natCast_diam_eq_ediam_iff.mpr hediam
      have hediam_le : G.ediam ≤ 2 := by
        rcases h with hd2 | rfl
        · rw [← hcast, hd2]; norm_num
        · rw [ediam_top]; norm_num
      refine le_antisymm (metamourGraph_le_compl G) fun u v huv ↦ ?_
      rw [compl_adj] at huv; rw [metamourGraph_adj, isMetamour_iff_edist]
      have hle : G.edist u v ≤ 2 := edist_le_ediam.trans hediam_le
      have hne0 : G.edist u v ≠ 0 := edist_eq_zero_iff.not.mpr huv.1
      have hne1 : G.edist u v ≠ 1 := edist_eq_one_iff_adj.not.mpr huv.2
      have hne_top : G.edist u v ≠ ⊤ := fun ht ↦ by rw [ht, top_le_iff] at hle; norm_num at hle
      have hcoe : ((G.edist u v).toNat : ℕ∞) = G.edist u v := ENat.natCast_toNat hne_top
      rw [← hcoe] at hle hne0 hne1 ⊢
      have hle' : (G.edist u v).toNat ≤ 2 := by exact_mod_cast hle
      have hne0' : (G.edist u v).toNat ≠ 0 := by exact_mod_cast hne0
      have hne1' : (G.edist u v).toNat ≠ 1 := by exact_mod_cast hne1
      exact_mod_cast (by omega : (G.edist u v).toNat = 2)

/-- On a finite connected graph `G`, the metamour graph equals the complement `Gᶜ` if and only if
`G` has diameter `2` or is isomorphic to the complete graph on `Fin (Fintype.card V)`. -/
theorem metamourGraph_eq_compl_iff_diam [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    metamourGraph G = Gᶜ ↔
      G.diam = 2 ∨ Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  rw [metamourGraph_eq_compl_iff_diam_or_eq_top hG, eq_top_iff_nonempty_iso_top_fin]

/-! ### 4. Metamour-Degree and $k$-Metamour-Regularity -/

/-- The metamour-degree of a vertex `v` in `G` is the cardinality of its set of metamours. -/
noncomputable def metamourDegree (G : SimpleGraph V) (v : V) : ℕ :=
  ((metamourGraph G).neighborSet v).ncard

/-- Definitional expansion of `metamourDegree`. -/
theorem metamourDegree_def (G : SimpleGraph V) (v : V) :
    metamourDegree G v = ((metamourGraph G).neighborSet v).ncard := by rfl

/-- The maximum metamour-degree over all vertices of a finite graph `G` (`0` when `V` is empty). -/
noncomputable def maxMetamourDegree [Fintype V] (G : SimpleGraph V) : ℕ :=
  WithBot.unbotD 0 (Finset.univ.image (metamourDegree G)).max

/-- Definitional expansion of `maxMetamourDegree`. -/
theorem maxMetamourDegree_def [Fintype V] (G : SimpleGraph V) :
    maxMetamourDegree G = WithBot.unbotD 0 (Finset.univ.image (metamourDegree G)).max := by rfl

/-- A graph `G` is `k`-metamour-regular if every vertex of `G` has metamour-degree `k`. -/
def IsMetamourRegular (G : SimpleGraph V) (k : ℕ) : Prop := ∀ v : V, metamourDegree G v = k

/-- Definitional expansion of `IsMetamourRegular`. -/
theorem isMetamourRegular_def (G : SimpleGraph V) (k : ℕ) :
    IsMetamourRegular G k = (∀ v : V, metamourDegree G v = k) := by rfl

@[grind =] theorem isMetamourRegular_iff {G : SimpleGraph V} {k : ℕ} :
    IsMetamourRegular G k ↔ ∀ v : V, metamourDegree G v = k := by rfl

/-- Pointwise evaluation of `IsMetamourRegular`. -/
theorem IsMetamourRegular.metamourDegree_eq {G : SimpleGraph V} {k : ℕ}
    (h : IsMetamourRegular G k) (v : V) : metamourDegree G v = k := h v

@[simp] theorem metamourDegree_eq_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : metamourDegree G v = (metamourGraph G).degree v := by
  rw [metamourDegree_def, ncard_neighborSet]

@[simp] theorem maxMetamourDegree_eq_maxDegree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : maxMetamourDegree G = (metamourGraph G).maxDegree := by
  rw [maxMetamourDegree_def, maxDegree]; congr 3; ext v; exact metamourDegree_eq_degree G v

/-- Every vertex's metamour-degree is bounded above by `maxMetamourDegree G`. -/
theorem metamourDegree_le_maxMetamourDegree [Fintype V] (G : SimpleGraph V) (v : V) :
    metamourDegree G v ≤ maxMetamourDegree G := by
  classical
  simp only [metamourDegree_eq_degree, maxMetamourDegree_eq_maxDegree]
  exact (metamourGraph G).degree_le_maxDegree v

/-- `maxMetamourDegree G ≤ k` holds if and only if every vertex has metamour-degree at most `k`. -/
theorem maxMetamourDegree_le_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    maxMetamourDegree G ≤ k ↔ ∀ v : V, metamourDegree G v ≤ k := by
  classical
  simp only [maxMetamourDegree_eq_maxDegree, metamourDegree_eq_degree]
  exact ⟨fun h v ↦ ((metamourGraph G).degree_le_maxDegree v).trans h,
    (metamourGraph G).maxDegree_le_of_forall_degree_le k⟩

/-- Every nonempty finite graph admits a vertex attaining `maxMetamourDegree G`. -/
theorem exists_metamourDegree_eq_maxMetamourDegree [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, metamourDegree G v = maxMetamourDegree G := by
  classical
  obtain ⟨v, hv⟩ := (metamourGraph G).exists_maximal_degree_vertex
  exact ⟨v, by simp [hv]⟩

/-- On a nonempty finite `k`-metamour-regular graph, `maxMetamourDegree G = k`. -/
theorem IsMetamourRegular.maxMetamourDegree_eq [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {k : ℕ} (h : IsMetamourRegular G k) : maxMetamourDegree G = k := by
  obtain ⟨v, hv⟩ := exists_metamourDegree_eq_maxMetamourDegree G
  rw [← hv, h.metamourDegree_eq v]

/-- Every vertex of a finite graph has metamour-degree strictly less than `Fintype.card V`. -/
theorem metamourDegree_lt_card [Fintype V] (G : SimpleGraph V) (v : V) :
    metamourDegree G v < Fintype.card V := by
  classical rw [metamourDegree_eq_degree]; exact (metamourGraph G).degree_lt_card_verts v

private lemma iso_ncard_neighborSet_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (v : V) : (H.neighborSet (φ v)).ncard = (G.neighborSet v).ncard := by
  rw [← Set.ncard_image_of_injective _ φ.injective]
  congr 1; ext w; simp only [mem_neighborSet, Set.mem_image]
  refine ⟨fun hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩, ?_⟩
  · rw [← φ.map_adj_iff]; simpa using hw
  · rintro ⟨u, hu, rfl⟩; exact φ.map_adj_iff.mpr hu

/-- Graph isomorphisms preserve metamour-degrees. -/
theorem iso_metamourDegree_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (v : V) :
    metamourDegree H (φ v) = metamourDegree G v :=
  iso_ncard_neighborSet_eq (isoMetamourGraph φ) v

/-- Graph isomorphisms preserve maximum metamour-degree on finite graphs. -/
theorem iso_maxMetamourDegree_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : maxMetamourDegree G = maxMetamourDegree H := by
  refine le_antisymm (maxMetamourDegree_le_iff.mpr fun v ↦ ?_)
    (maxMetamourDegree_le_iff.mpr fun w ↦ ?_)
  · rw [← iso_metamourDegree_eq φ v]; exact metamourDegree_le_maxMetamourDegree H (φ v)
  · rw [← iso_metamourDegree_eq φ.symm w]; exact metamourDegree_le_maxMetamourDegree G (φ.symm w)

/-- Graph isomorphisms preserve `k`-metamour-regularity. -/
theorem iso_isMetamourRegular_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ} :
    IsMetamourRegular G k ↔ IsMetamourRegular H k := by
  rw [isMetamourRegular_iff, isMetamourRegular_iff]
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · have hw := h (φ.symm w); rwa [← iso_metamourDegree_eq φ (φ.symm w), φ.apply_symm_apply] at hw
  · rw [← iso_metamourDegree_eq φ v]; exact h (φ v)

/-- Graph isomorphisms preserve uniform upper bounds on metamour-degrees. -/
theorem iso_forall_metamourDegree_le_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {k : ℕ} : (∀ v, metamourDegree G v ≤ k) ↔ ∀ w, metamourDegree H w ≤ k := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · have hw := h (φ.symm w); rwa [← iso_metamourDegree_eq φ (φ.symm w), φ.apply_symm_apply] at hw
  · rw [← iso_metamourDegree_eq φ v]; exact h (φ v)

/-- A finite graph `G` is `k`-metamour-regular if and only if its metamour graph `metamourGraph G`
is `k`-regular. -/
theorem isMetamourRegular_iff_metamourGraph_isRegularOfDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    IsMetamourRegular G k ↔ (metamourGraph G).IsRegularOfDegree k := by
  simp only [isMetamourRegular_iff, IsRegularOfDegree, metamourDegree_eq_degree]

/-- Computable decidability of `IsMetamourRegular G k` on a finite decidable graph. -/
instance instDecidableIsMetamourRegular [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Decidable (IsMetamourRegular G k) :=
  decidable_of_iff (∀ v : V, (metamourGraph G).degree v = k)
    (by simp [isMetamourRegular_iff])

/-- For odd `k`, every finite `k`-metamour-regular graph has an even number of vertices. -/
theorem even_card_of_isMetamourRegular_odd [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : Odd k) (hG : IsMetamourRegular G k) : Even (Fintype.card V) := by
  classical
  have hreg : (metamourGraph G).IsRegularOfDegree k :=
    isMetamourRegular_iff_metamourGraph_isRegularOfDegree.mp hG
  have hsum := (metamourGraph G).sum_degrees_eq_twice_card_edges
  simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have heven : Even (Fintype.card V * k) := ⟨(metamourGraph G).edgeFinset.card, by omega⟩
  exact (Nat.even_mul.mp heven).resolve_right (Nat.not_even_iff_odd.mpr hk)

/-- On a finite connected graph `G`, `metamourGraph G = Gᶜ` holds if and only if every vertex's
degree and metamour-degree sum to `Fintype.card V - 1`. -/
theorem metamourGraph_eq_compl_iff_degree_add_metamourDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    metamourGraph G = Gᶜ ↔ ∀ v : V, G.degree v + metamourDegree G v = Fintype.card V - 1 := by
  classical
  refine ⟨fun hM v ↦ ?_, fun hdeg ↦ ?_⟩
  · rw [metamourDegree_def, hM, ncard_neighborSet, degree_compl]
    have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    omega
  · have hM_sub : ∀ v : V, (metamourGraph G).neighborFinset v = Gᶜ.neighborFinset v := fun v ↦ by
      refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
      · rw [mem_neighborFinset] at hw ⊢; exact metamourGraph_le_compl G hw
      · rw [← degree, ← degree, degree_compl]
        have hv := hdeg v; rw [metamourDegree_eq_degree] at hv; omega
    refine (metamourGraph_eq_compl_iff_diam_or_eq_top hG).mpr
      (diam_eq_two_or_eq_top_of_ediam_le_two hG (ediam_le_of_edist_le fun u v ↦ ?_))
    by_cases huv : u = v
    · simp [huv]
    · by_cases hadj : G.Adj u v
      · rw [edist_eq_one_iff_adj.mpr hadj]; norm_num
      · have hm : v ∈ (metamourGraph G).neighborFinset u := by
          rw [hM_sub u, mem_neighborFinset, compl_adj]; exact ⟨huv, hadj⟩
        rw [mem_neighborFinset, metamourGraph_adj, isMetamour_iff_edist] at hm; rw [hm]

/-! ### 5. Cycle Complements, Joins, and the Component-Cut Graph -/

/-- The complement of the $3$-cycle `cycleGraph 3` is the edgeless graph `⊥` on `Fin 3`. -/
theorem compl_cycleGraph_three : (cycleGraph 3)ᶜ = ⊥ := by
  rw [cycleGraph_three_eq_top, compl_top]

/-- The complement of the $4$-cycle `cycleGraph 4` is isomorphic to $K_2 \oplus K_2$. -/
theorem nonempty_compl_cycleGraph_four_iso :
    Nonempty ((cycleGraph 4)ᶜ ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) :=
  ⟨twoK2GraphIsoComplCycleFour.symm.trans (by rw [twoK2Graph_def])⟩

/-- The $5$-cycle `cycleGraph 5` is self-complementary (`(cycleGraph 5)ᶜ ≃g cycleGraph 5`). -/
theorem nonempty_compl_cycleGraph_five_iso : Nonempty ((cycleGraph 5)ᶜ ≃g cycleGraph 5) :=
  ⟨cycleGraphFiveIsoCompl.symm⟩

/-- The join of any two graphs on nonempty vertex types is connected. -/
theorem connected_join {V₁ V₂ : Type*} [Nonempty V₁] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : (G₁.join G₂).Connected := by
  obtain ⟨v₁₀⟩ := ‹Nonempty V₁›; obtain ⟨v₂₀⟩ := ‹Nonempty V₂›
  refine ⟨by rintro (u | u) (v | v) <;> [
    exact (Adj.reachable (v := Sum.inr v₂₀) (by simp)).trans (Adj.reachable (by simp));
    exact Adj.reachable (by simp); exact Adj.reachable (by simp);
    exact (Adj.reachable (v := Sum.inl v₁₀) (by simp)).trans (Adj.reachable (by simp))]⟩

/-- For nonempty `V₁` and `V₂`, the metamour graph of `G₁.join G₂` coincides with its complement. -/
theorem metamourGraph_join {V₁ V₂ : Type*} [Nonempty V₁] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    metamourGraph (G₁.join G₂) = (G₁.join G₂)ᶜ := by
  obtain ⟨v₁₀⟩ := ‹Nonempty V₁›; obtain ⟨v₂₀⟩ := ‹Nonempty V₂›
  refine le_antisymm (metamourGraph_le_compl _) ?_
  rintro (u | u) (v | v) h
  · rw [compl_adj] at h; rw [metamourGraph_adj, isMetamour_iff]
    exact ⟨h.1, h.2, Sum.inr v₂₀, by simp, by simp⟩
  · simp at h
  · simp at h
  · rw [compl_adj] at h; rw [metamourGraph_adj, isMetamour_iff]
    exact ⟨h.1, h.2, Sum.inl v₁₀, by simp, by simp⟩

/-- An indexed complete join `sigmaJoin K` over at least two nonempty fibers is connected. -/
theorem connected_sigmaJoin {ι : Type*} [Nontrivial ι] {F : ι → Type*} [∀ i, Nonempty (F i)]
    (K : ∀ i, SimpleGraph (F i)) : (sigmaJoin K).Connected := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  have : Nonempty (Σ i, F i) := ⟨⟨i₀, Classical.arbitrary (F i₀)⟩⟩
  refine ⟨fun ⟨i, u⟩ ⟨j, v⟩ ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hik⟩ : ∃ k, i ≠ k :=
      if hi₀ : i = i₀ then ⟨i₁, hi₀ ▸ hne⟩ else ⟨i₀, hi₀⟩
    let w : Σ idx, F idx := ⟨k, Classical.arbitrary (F k)⟩
    exact (Adj.reachable (v := w) (sigmaJoin_adj.mpr (Or.inl hik))).trans
      (Adj.reachable (sigmaJoin_adj.mpr (Or.inl hik.symm)))
  · exact Adj.reachable (sigmaJoin_adj.mpr (Or.inl hij))

/-- Over at least two nonempty fibers, the metamour graph of `sigmaJoin K` equals its complement. -/
theorem metamourGraph_sigmaJoin {ι : Type*} [Nontrivial ι] {F : ι → Type*} [∀ i, Nonempty (F i)]
    (K : ∀ i, SimpleGraph (F i)) :
    metamourGraph (sigmaJoin K) = (sigmaJoin K)ᶜ := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  refine le_antisymm (metamourGraph_le_compl _) ?_
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  rw [compl_adj] at h
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hik⟩ : ∃ k, i ≠ k :=
      if hi₀ : i = i₀ then ⟨i₁, hi₀ ▸ hne⟩ else ⟨i₀, hi₀⟩
    rw [metamourGraph_adj, isMetamour_iff]
    exact ⟨h.1, h.2, ⟨k, Classical.arbitrary (F k)⟩,
      sigmaJoin_adj.mpr (Or.inl hik), sigmaJoin_adj.mpr (Or.inl hik.symm)⟩
  · exact False.elim (h.2 (sigmaJoin_adj.mpr (Or.inl hij)))

/-- The join $\bigtriangledown_{C \in \mathcal{C}(M)} (M[C])^{\mathrm{c}}$ of the complements of
the connected components of `M`. -/
def componentComplJoin (M : SimpleGraph V) : SimpleGraph (Σ C : M.ConnectedComponent, C.supp) :=
  sigmaJoin fun C : M.ConnectedComponent ↦ (M.induce C.supp)ᶜ

/-- Definitional expansion of `componentComplJoin`. -/
theorem componentComplJoin_def (M : SimpleGraph V) :
    componentComplJoin M = sigmaJoin fun C : M.ConnectedComponent ↦ (M.induce C.supp)ᶜ := by rfl

@[simp, grind =] theorem componentComplJoin_adj {M : SimpleGraph V}
    {x y : Σ C : M.ConnectedComponent, C.supp} :
    (componentComplJoin M).Adj x y ↔
      x.1 ≠ y.1 ∨ ∃ h : x.1 = y.1, ((M.induce y.1.supp)ᶜ).Adj (h ▸ x.2) y.2 := by
  rw [componentComplJoin_def, sigmaJoin_adj]

/-- Canonical graph isomorphism identifying `componentComplJoin M` with `Mᶜ` via vertex
projection `⟨C, ⟨v, _⟩⟩ ↦ v`. -/
def componentComplJoinIsoCompl (M : SimpleGraph V) : componentComplJoin M ≃g Mᶜ where
  toFun x := x.2.1
  invFun v := ⟨M.connectedComponentMk v, ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
  left_inv := by
    rintro ⟨C, ⟨v, hv⟩⟩; have hC : M.connectedComponentMk v = C := (C.mem_supp_iff v).mp hv
    subst hC; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨C₁, ⟨u, hu⟩⟩ ⟨C₂, ⟨v, hv⟩⟩
    rw [componentComplJoin_adj, compl_adj]; dsimp
    by_cases hC : C₁ = C₂
    · subst hC; simp [compl_adj]
    · simp only [hC, not_false_eq_true, true_or, iff_true]
      have hCu : M.connectedComponentMk u = C₁ := (C₁.mem_supp_iff u).mp hu
      have hCv : M.connectedComponentMk v = C₂ := (C₂.mem_supp_iff v).mp hv
      exact ⟨by rintro rfl; exact hC (hCu.symm.trans hCv),
        fun hadj ↦ hC (hCu.symm.trans ((ConnectedComponent.eq.mpr hadj.reachable).trans hCv))⟩

@[simp] theorem componentComplJoinIsoCompl_apply (M : SimpleGraph V)
    (x : Σ C : M.ConnectedComponent, C.supp) : componentComplJoinIsoCompl M x = x.2.1 := by rfl

@[simp] theorem componentComplJoinIsoCompl_symm_apply (M : SimpleGraph V) (v : V) :
    (componentComplJoinIsoCompl M).symm v =
      ⟨M.connectedComponentMk v, ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩ := by rfl

/-- The indexed join $\bigtriangledown_{i < t} (C_{n_i})^{\mathrm{c}}$ of cycle complements. -/
def cycleComplJoin {t : ℕ} (ns : Fin t → ℕ) : SimpleGraph (Σ i : Fin t, Fin (ns i)) :=
  sigmaJoin fun i ↦ (cycleGraph (ns i))ᶜ

/-- Definitional expansion of `cycleComplJoin`. -/
theorem cycleComplJoin_def {t : ℕ} (ns : Fin t → ℕ) :
    cycleComplJoin ns = sigmaJoin fun i ↦ (cycleGraph (ns i))ᶜ := by rfl

@[simp, grind =] theorem cycleComplJoin_adj {t : ℕ} {ns : Fin t → ℕ}
    {x y : Σ i : Fin t, Fin (ns i)} :
    (cycleComplJoin ns).Adj x y ↔
      x.1 ≠ y.1 ∨ ∃ h : x.1 = y.1, ((cycleGraph (ns y.1))ᶜ).Adj (h ▸ x.2) y.2 := by
  rw [cycleComplJoin_def, sigmaJoin_adj]

@[simp] theorem compl_cycleComplJoin {t : ℕ} (ns : Fin t → ℕ) :
    (cycleComplJoin ns)ᶜ = sigmaSum fun i ↦ cycleGraph (ns i) := by
  simp [cycleComplJoin_def]

/-- The join of `t` copies of `(cycleGraph 3)ᶜ` equals the complete multipartite graph
$K_{3,\dots,3}$. -/
theorem cycleComplJoin_three_eq_completeMultipartiteGraph (t : ℕ) :
    cycleComplJoin (fun _ : Fin t ↦ 3) = completeMultipartiteGraph (fun _ : Fin t ↦ Fin 3) := by
  simp [cycleComplJoin_def, compl_cycleGraph_three]

/-- Computable decidability of adjacency in `cycleComplJoin ns`. -/
instance instDecidableRelCycleComplJoinAdj {t : ℕ} (ns : Fin t → ℕ) :
    DecidableRel (cycleComplJoin ns).Adj :=
  fun x y ↦
    if h : x.1 = y.1 then
      decidable_of_iff (((cycleGraph (ns y.1))ᶜ).Adj (h ▸ x.2) y.2)
        (by rw [cycleComplJoin_adj]; exact ⟨fun hadj ↦ Or.inr ⟨h, hadj⟩, fun hadj ↦ by
          rcases hadj with hne | ⟨h', hadj'⟩
          · exact False.elim (hne h)
          · have heq : h' = h := Subsingleton.elim _ _; rwa [← heq]⟩)
    else isTrue (cycleComplJoin_adj.mpr (Or.inl h))

/-- The component-cut subgraph $G^M$ of `G`, retaining edges of `G` whose endpoints belong to the
same connected component of `metamourGraph G`. -/
def componentCutGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (metamourGraph G).Reachable u v
  symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

/-- Definitional expansion of `componentCutGraph`. -/
theorem componentCutGraph_def (G : SimpleGraph V) :
    componentCutGraph G =
      { Adj := fun u v ↦ G.Adj u v ∧ (metamourGraph G).Reachable u v
        symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, h.2.symm⟩⟩,
        loopless := ⟨fun _ h ↦ G.irrefl h.1⟩ } := by rfl

@[simp, grind =] theorem componentCutGraph_adj {G : SimpleGraph V} {u v : V} :
    (componentCutGraph G).Adj u v ↔ G.Adj u v ∧ (metamourGraph G).Reachable u v := by rfl

/-- `componentCutGraph G` is a subgraph of `G`. -/
theorem componentCutGraph_le (G : SimpleGraph V) : componentCutGraph G ≤ G :=
  fun _ _ h ↦ (componentCutGraph_adj.mp h).1

/-- Computable decidability of adjacency in `componentCutGraph G` on a finite decidable graph. -/
instance instDecidableRelComponentCutGraphAdj [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (componentCutGraph G).Adj :=
  fun u v ↦
    decidable_of_iff (G.Adj u v ∧ (metamourGraph G).Reachable u v) componentCutGraph_adj.symm

private noncomputable def componentComplJoinSplitIso (M : SimpleGraph V)
    (C₀ : M.ConnectedComponent) :
    componentComplJoin M ≃g
      ((M.induce C₀.supp)ᶜ).join
        (sigmaJoin fun C : {C : M.ConnectedComponent // C ≠ C₀} ↦ (M.induce C.1.supp)ᶜ) where
  toFun x := by classical exact if h : x.1 = C₀ then Sum.inl (h ▸ x.2) else Sum.inr ⟨⟨x.1, h⟩, x.2⟩
  invFun
    | Sum.inl y => ⟨C₀, y⟩
    | Sum.inr ⟨⟨C, _⟩, y⟩ => ⟨C, y⟩
  left_inv := by
    rintro ⟨C, y⟩; classical dsimp
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv := by classical rintro (y | ⟨⟨C, hC⟩, y⟩) <;> simp [*]
  map_rel_iff' := by
    classical
    rintro ⟨C₁, u⟩ ⟨C₂, v⟩; dsimp
    split_ifs with h₁ h₂ h₂
    · subst h₁; subst h₂; simp [componentComplJoin_adj]
    · have hne : C₁ ≠ C₂ := fun h ↦ h₂ (h ▸ h₁); simp [componentComplJoin_adj, hne]
    · have hne : C₁ ≠ C₂ := fun h ↦ h₁ (h.trans h₂); simp [componentComplJoin_adj, hne]
    · simp only [join_adj, reduceCtorEq, false_and, exists_false, Sum.inr.injEq,
        exists_and_left, exists_eq_left', false_or, or_false, sigmaJoin_adj,
        componentComplJoin_adj, ne_eq, Subtype.ext_iff]
      exact or_congr_right ⟨by rintro ⟨h, hadj⟩; subst h; exact ⟨rfl, hadj⟩,
        by rintro ⟨h, hadj⟩; subst h; exact ⟨rfl, hadj⟩⟩

/-- On a finite connected graph `G` with metamour graph `M = metamourGraph G`, the following are
equivalent:
1. `M = Gᶜ` and `M` has at least `2` connected components;
2. `M` has at least `2` connected components and `G` is isomorphic to `componentComplJoin M`;
3. `G` is isomorphic to a binary join `G₁.join G₂` of two nonempty graphs. -/
theorem metamourGraph_eq_compl_and_two_le_components_tfae.{u} {V : Type u} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) :
    List.TFAE
      [metamourGraph G = Gᶜ ∧ 2 ≤ Nat.card (metamourGraph G).ConnectedComponent,
       2 ≤ Nat.card (metamourGraph G).ConnectedComponent ∧
         Nonempty (G ≃g componentComplJoin (metamourGraph G)),
       ∃ (W₁ W₂ : Type u) (_ : Nonempty W₁) (_ : Nonempty W₂)
         (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂), Nonempty (G ≃g G₁.join G₂)] := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  tfae_have 1 → 2 := fun ⟨hM, hcard⟩ ↦ by
    have hMc : (metamourGraph G)ᶜ = G := by rw [hM, compl_compl]
    exact ⟨hcard, ⟨(hMc ▸ componentComplJoinIsoCompl (metamourGraph G)).symm⟩⟩
  tfae_have 2 → 3 := fun ⟨hcard, ⟨φ⟩⟩ ↦ by
    let _ : Fintype (metamourGraph G).ConnectedComponent := Fintype.ofFinite _
    have hnt : Nontrivial (metamourGraph G).ConnectedComponent := by
      rw [← Finite.one_lt_card_iff_nontrivial]; omega
    obtain ⟨C₀, C₁, hne⟩ := exists_pair_ne (metamourGraph G).ConnectedComponent
    obtain ⟨v₁, hv₁⟩ := C₁.nonempty_supp
    exact ⟨C₀.supp, Σ C : {C : (metamourGraph G).ConnectedComponent // C ≠ C₀}, C.1.supp,
      C₀.nonempty_supp.to_subtype, ⟨⟨⟨C₁, hne.symm⟩, ⟨v₁, hv₁⟩⟩⟩,
      ((metamourGraph G).induce C₀.supp)ᶜ,
      sigmaJoin fun C ↦ ((metamourGraph G).induce C.1.supp)ᶜ,
      ⟨φ.trans (componentComplJoinSplitIso (metamourGraph G) C₀)⟩⟩
  tfae_have 3 → 1 := by
    rintro ⟨W₁, W₂, hW₁, hW₂, G₁, G₂, ⟨φ⟩⟩
    have : Finite (W₁ ⊕ W₂) := Finite.of_equiv V φ.toEquiv
    let J := G₁.join G₂
    have hJ_conn : J.Connected := connected_join G₁ G₂
    have hJ_mm : metamourGraph J = Jᶜ := metamourGraph_join G₁ G₂
    have hG_diam_top : G.diam = 2 ∨ G = ⊤ := by
      rcases (metamourGraph_eq_compl_iff_diam_or_eq_top hJ_conn).mp hJ_mm with hd2 | htop
      · exact Or.inl (φ.diam_eq.trans hd2)
      · refine Or.inr ?_; ext u v
        have hadj : J.Adj (φ u) (φ v) ↔ (⊤ : SimpleGraph (W₁ ⊕ W₂)).Adj (φ u) (φ v) := by rw [htop]
        rw [← φ.map_adj_iff]; exact hadj.trans (by simp [φ.injective.ne_iff])
    refine ⟨(metamourGraph_eq_compl_iff_diam_or_eq_top hG).mpr hG_diam_top, ?_⟩
    obtain ⟨w₁⟩ := hW₁; obtain ⟨w₂⟩ := hW₂
    have hnot_reach :
        ¬(metamourGraph G).Reachable (φ.symm (Sum.inl w₁)) (φ.symm (Sum.inr w₂)) := by
      intro hr
      have hr' : (metamourGraph J).Reachable (Sum.inl w₁) (Sum.inr w₂) := by
        simpa using hr.map (isoMetamourGraph φ).toHom
      rw [hJ_mm, compl_join_eq_sum_compl] at hr'
      exact not_reachable_sum_inl_inr w₁ w₂ hr'
    have hnt : Nontrivial (metamourGraph G).ConnectedComponent :=
      ⟨⟨(metamourGraph G).connectedComponentMk (φ.symm (Sum.inl w₁)),
        (metamourGraph G).connectedComponentMk (φ.symm (Sum.inr w₂)),
        fun heq ↦ hnot_reach (ConnectedComponent.eq.mp heq)⟩⟩
    exact Nat.succ_le_of_lt Finite.one_lt_card
  tfae_finish

/-- On a finite connected `k`-metamour-regular graph `G`, `G` is isomorphic to the complete graph
`⊤` on `Fin (Fintype.card V)` if and only if `k = 0`. -/
theorem isMetamourRegular_iso_top_iff_zero [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hconn : G.Connected) (hreg : IsMetamourRegular G k) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) ↔ k = 0 := by
  rw [← eq_top_iff_nonempty_iso_top_fin]
  obtain ⟨v₀⟩ := hconn.nonempty
  refine ⟨fun htop ↦ ?_, fun hk0 ↦ ?_⟩
  · subst htop; have hv := hreg.metamourDegree_eq v₀
    rw [metamourDegree_def, metamourGraph_top] at hv
    simpa using hv.symm
  · subst hk0; by_contra hne_top
    have hex : ∃ u w : V, u ≠ w ∧ ¬G.Adj u w := by
      by_contra hall; push Not at hall; apply hne_top; ext u w
      exact ⟨fun h ↦ h.ne, fun hne ↦ hall u w hne⟩
    obtain ⟨u, w, hne, hnadj⟩ := hex
    obtain ⟨p, hp⟩ := (hconn u w).exists_walk_length_eq_dist
    have hd_pos : 0 < G.dist u w := (hconn u w).pos_dist_of_ne hne
    have hd_ne1 : G.dist u w ≠ 1 := fun hd1 ↦ hnadj (p.adj_of_length_eq_one (hp.trans hd1))
    have hd_ge2 : 2 ≤ p.length := by omega
    let x := p.getVert 2
    have hux_le : G.dist u x ≤ 2 := by
      have hlen : ((p.take 2).copy rfl rfl : G.Walk u x).length = 2 := by
        simp [Nat.min_eq_left hd_ge2]
      exact (G.dist_le ((p.take 2).copy rfl rfl)).trans hlen.le
    have hxw_le : G.dist x w ≤ p.length - 2 := (G.dist_le (p.drop 2)).trans (by simp)
    have htri : G.dist u w ≤ G.dist u x + G.dist x w := by
      obtain ⟨q₁, hq₁⟩ := (hconn u x).exists_walk_length_eq_dist
      obtain ⟨q₂, hq₂⟩ := (hconn x w).exists_walk_length_eq_dist
      exact (G.dist_le (q₁.append q₂)).trans (by rw [Walk.length_append, hq₁, hq₂])
    have hm : x ∈ (metamourGraph G).neighborSet u := by
      rw [mem_neighborSet, metamourGraph_adj, isMetamour_iff_dist hconn]; omega
    have hpos : 0 < metamourDegree G u :=
      by rw [metamourDegree_def]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hm⟩
    have hz := hreg.metamourDegree_eq u; omega

/-- On a finite connected `k`-metamour-regular graph `G`, the following are equivalent:
1. `metamourGraph G = Gᶜ`;
2. `G.diam = 2` or `G` is isomorphic to the complete graph on `Fin (Fintype.card V)`;
3. `G` is isomorphic to `componentComplJoin (metamourGraph G)`;
4. `G` is `(Fintype.card V - 1 - k)`-regular. -/
theorem isMetamourRegular_metamourGraph_eq_compl_tfae [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected)
    (hreg : IsMetamourRegular G k) :
    List.TFAE
      [metamourGraph G = Gᶜ,
       G.diam = 2 ∨ Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))),
       Nonempty (G ≃g componentComplJoin (metamourGraph G)),
       G.IsRegularOfDegree (Fintype.card V - 1 - k)] := by
  classical
  tfae_have 1 ↔ 2 := metamourGraph_eq_compl_iff_diam hconn
  tfae_have 1 → 3 := fun hM ↦ by
    have hMc : (metamourGraph G)ᶜ = G := by rw [hM, compl_compl]
    exact ⟨(hMc ▸ componentComplJoinIsoCompl (metamourGraph G)).symm⟩
  tfae_have 3 → 4 := by
    rintro ⟨φ⟩
    let ψ : G ≃g (metamourGraph G)ᶜ := φ.trans (componentComplJoinIsoCompl (metamourGraph G))
    have hMc_reg : ((metamourGraph G)ᶜ).IsRegularOfDegree (Fintype.card V - 1 - k) :=
      (isMetamourRegular_iff_metamourGraph_isRegularOfDegree.mp hreg).compl
    intro v
    rw [← ncard_neighborSet, ← iso_ncard_neighborSet_eq ψ v, ncard_neighborSet, hMc_reg (ψ v)]
  tfae_have 4 → 1 := fun hG_reg ↦
    (metamourGraph_eq_compl_iff_degree_add_metamourDegree hconn).mpr fun v ↦ by
      have hk_lt : k < Fintype.card V := hreg.metamourDegree_eq v ▸ metamourDegree_lt_card G v
      have hdv := hG_reg v; have hmv := hreg.metamourDegree_eq v; omega
  tfae_finish

/-! ### 6. Unlabeled Graphs and Counting Functions -/

/-- The graph-isomorphism equivalence relation on `SimpleGraph V`. -/
@[expose] def isoSetoid (V : Type*) : Setoid (SimpleGraph V) where
  r G₁ G₂ := Nonempty (G₁ ≃g G₂)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

/-- Definitional expansion of `isoSetoid`. -/
theorem isoSetoid_def (V : Type*) :
    isoSetoid V =
      { r := fun G₁ G₂ ↦ Nonempty (G₁ ≃g G₂)
        iseqv := ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩ } := rfl

@[simp, grind =] theorem isoSetoid_rel {G₁ G₂ : SimpleGraph V} :
    (isoSetoid V).r G₁ G₂ ↔ Nonempty (G₁ ≃g G₂) := Iff.rfl

/-- Isomorphism classes of simple graphs on `Fin n`. -/
abbrev UnlabeledGraph (n : ℕ) : Type := Quotient (isoSetoid (Fin n))

namespace UnlabeledGraph

@[simp] theorem mk_eq_mk_iff {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} :
    Quotient.mk (isoSetoid (Fin n)) G₁ = Quotient.mk (isoSetoid (Fin n)) G₂ ↔
      Nonempty (G₁ ≃g G₂) :=
  Quotient.eq

/-- Connectedness lifted to isomorphism classes of graphs on `Fin n`. -/
def Connected {n : ℕ} (g : UnlabeledGraph n) : Prop :=
  Quotient.liftOn g SimpleGraph.Connected fun _ _ ⟨φ⟩ ↦ propext φ.connected_iff

/-- Definitional expansion of `UnlabeledGraph.Connected`. -/
theorem connected_def {n : ℕ} (g : UnlabeledGraph n) :
    g.Connected = Quotient.liftOn g SimpleGraph.Connected fun _ _ ⟨φ⟩ ↦ propext φ.connected_iff :=
  by rfl

@[simp, grind =] theorem connected_mk {n : ℕ} (G : SimpleGraph (Fin n)) :
    Connected (Quotient.mk (isoSetoid (Fin n)) G) ↔ G.Connected := by rfl

/-- `k`-metamour-regularity lifted to isomorphism classes of graphs on `Fin n`. -/
def IsMetamourRegular {n : ℕ} (g : UnlabeledGraph n) (k : ℕ) : Prop :=
  Quotient.liftOn g (fun G ↦ Papers.arxiv_2005_14121.IsMetamourRegular G k)
    fun _ _ ⟨φ⟩ ↦ propext (iso_isMetamourRegular_iff φ)

/-- Definitional expansion of `UnlabeledGraph.IsMetamourRegular`. -/
theorem isMetamourRegular_def {n : ℕ} (g : UnlabeledGraph n) (k : ℕ) :
    g.IsMetamourRegular k =
      Quotient.liftOn g (fun G ↦ Papers.arxiv_2005_14121.IsMetamourRegular G k)
        fun _ _ ⟨φ⟩ ↦ propext (iso_isMetamourRegular_iff φ) := by rfl

@[simp, grind =] theorem isMetamourRegular_mk {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    IsMetamourRegular (Quotient.mk (isoSetoid (Fin n)) G) k ↔
      Papers.arxiv_2005_14121.IsMetamourRegular G k := by rfl

/-- The property that every vertex has metamour-degree at most `1`, lifted to isomorphism classes
of graphs on `Fin n`. -/
def AtMostOneMetamour {n : ℕ} (g : UnlabeledGraph n) : Prop :=
  Quotient.liftOn g (fun G ↦ ∀ v, metamourDegree G v ≤ 1)
    fun _ _ ⟨φ⟩ ↦ propext (iso_forall_metamourDegree_le_iff φ)

/-- Definitional expansion of `UnlabeledGraph.AtMostOneMetamour`. -/
theorem atMostOneMetamour_def {n : ℕ} (g : UnlabeledGraph n) :
    g.AtMostOneMetamour =
      Quotient.liftOn g (fun G ↦ ∀ v, metamourDegree G v ≤ 1)
        fun _ _ ⟨φ⟩ ↦ propext (iso_forall_metamourDegree_le_iff φ) := by rfl

@[simp, grind =] theorem atMostOneMetamour_mk {n : ℕ} (G : SimpleGraph (Fin n)) :
    AtMostOneMetamour (Quotient.mk (isoSetoid (Fin n)) G) ↔ ∀ v, metamourDegree G v ≤ 1 := by
  rfl

end UnlabeledGraph

/-- Number $m_{=k}(n)$ of unlabeled connected `k`-metamour-regular graphs on `n` vertices. -/
noncomputable def countConnectedMetamourRegular (k n : ℕ) : ℕ :=
  Nat.card {g : UnlabeledGraph n // g.Connected ∧ g.IsMetamourRegular k}

/-- Definitional expansion of `countConnectedMetamourRegular`. -/
theorem countConnectedMetamourRegular_def (k n : ℕ) :
    countConnectedMetamourRegular k n =
      Nat.card {g : UnlabeledGraph n // g.Connected ∧ g.IsMetamourRegular k} := by rfl

/-- Number $m'_{=k}(n)$ of unlabeled (not necessarily connected) `k`-metamour-regular graphs on `n`
vertices. -/
noncomputable def countMetamourRegular (k n : ℕ) : ℕ :=
  Nat.card {g : UnlabeledGraph n // g.IsMetamourRegular k}

/-- Definitional expansion of `countMetamourRegular`. -/
theorem countMetamourRegular_def (k n : ℕ) :
    countMetamourRegular k n = Nat.card {g : UnlabeledGraph n // g.IsMetamourRegular k} := by rfl

/-- Number $m_{\le 1}(n)$ of unlabeled connected graphs on `n` vertices in which every vertex has
metamour-degree at most `1`. -/
noncomputable def countConnectedAtMostOneMetamour (n : ℕ) : ℕ :=
  Nat.card {g : UnlabeledGraph n // g.Connected ∧ g.AtMostOneMetamour}

/-- Definitional expansion of `countConnectedAtMostOneMetamour`. -/
theorem countConnectedAtMostOneMetamour_def (n : ℕ) :
    countConnectedAtMostOneMetamour n =
      Nat.card {g : UnlabeledGraph n // g.Connected ∧ g.AtMostOneMetamour} := by rfl

/-- Number $m'_{\le 1}(n)$ of unlabeled (not necessarily connected) graphs on `n` vertices in which
every vertex has metamour-degree at most `1`. -/
noncomputable def countAtMostOneMetamour (n : ℕ) : ℕ :=
  Nat.card {g : UnlabeledGraph n // g.AtMostOneMetamour}

/-- Definitional expansion of `countAtMostOneMetamour`. -/
theorem countAtMostOneMetamour_def (n : ℕ) :
    countAtMostOneMetamour n = Nat.card {g : UnlabeledGraph n // g.AtMostOneMetamour} := by rfl

end Papers.arxiv_2005_14121
