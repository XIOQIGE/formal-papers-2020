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

/-!
# The 17 Exceptional $2$-Metamour-Regular Graphs and Their Invariants

Explicit constructions, structural properties, and isomorphism-invariant signatures for the $17$
sporadic connected $2$-metamour-regular graphs of orders $6$, $7$, and $8$, formalized under
standard Lean axioms inside `namespace Papers.arxiv_2005_14121`:

1. **Computable edge-list graph constructor (`edgeListGraph`)** on `Fin n` with decidable
   adjacency.
2. **The $17$ exceptional graphs**:
   - Order $6$: `graphH6a`, `graphH6b`, `graphH6c`, `graphH33a`, `graphH33b`, `graphH33c`,
     `graphH33d`, `graphH33e`.
   - Order $7$: `graphH7a`, `graphH7b`, `graphH43a`, `graphH43b`, `graphH43c`, `graphH43d`.
   - Order $8$: `graphH44a`, `graphH44b`, `graphH44c`.
3. **Exceptional-graph predicate (`IsExceptionalTwoMetamourGraph`)** up to graph isomorphism
   `≃g`, together with isomorphism invariance and vertex-count bounds (`6`, `7`, or `8`).
4. **Structural properties**: connectedness, $2$-metamour-regularity, proper containment
   `metamourGraph G < Gᶜ`, diameter bound `2 < G.diam`, and connectedness/disconnectedness of
   `metamourGraph H`.
5. **Invariant-based pairwise non-isomorphism**: the triple
   `(Connected (metamourGraph G), #G.edgeFinset, G.minDegree)` distinguishes all exceptional
   graphs of each order from one another and from `cycleGraph n`, yielding duplicate-free
   unlabeled lists `exceptionalClasses6`, `exceptionalClasses7`, and `exceptionalClasses8`, as
   well as `¬IsExceptionalTwoMetamourGraph (cycleGraph n)` for every `n`.

## Main declarations

- `Papers.arxiv_2005_14121.edgeListGraph`,
  `Papers.arxiv_2005_14121.instDecidableRelEdgeListGraphAdj`
- `Papers.arxiv_2005_14121.graphH6a` .. `Papers.arxiv_2005_14121.graphH33e`,
  `Papers.arxiv_2005_14121.graphH7a` .. `Papers.arxiv_2005_14121.graphH43d`,
  `Papers.arxiv_2005_14121.graphH44a` .. `Papers.arxiv_2005_14121.graphH44c`
- `Papers.arxiv_2005_14121.IsExceptionalTwoMetamourGraph`,
  `Papers.arxiv_2005_14121.iso_isExceptionalTwoMetamourGraph_iff`,
  `Papers.arxiv_2005_14121.IsExceptionalTwoMetamourGraph.connected`,
  `Papers.arxiv_2005_14121.IsExceptionalTwoMetamourGraph.isMetamourRegular`,
  `Papers.arxiv_2005_14121.IsExceptionalTwoMetamourGraph.card_mem`,
  `Papers.arxiv_2005_14121.IsExceptionalTwoMetamourGraph.metamourGraph_lt_compl`,
  `Papers.arxiv_2005_14121.IsExceptionalTwoMetamourGraph.two_lt_diam`,
  `Papers.arxiv_2005_14121.IsExceptionalTwoMetamourGraph.connected_metamourGraph_iff`
- `Papers.arxiv_2005_14121.HasGraphSignature`, `Papers.arxiv_2005_14121.unlabeledSignature`,
  `Papers.arxiv_2005_14121.exceptionalClasses6`,
  `Papers.arxiv_2005_14121.exceptionalClasses7`,
  `Papers.arxiv_2005_14121.exceptionalClasses8`,
  `Papers.arxiv_2005_14121.not_isExceptionalTwoMetamourGraph_cycleGraph`

## Source correspondence

Section 3.4 (`sec:results:2mr`) and `figures-2mmr.tex` of Gaar–Krenn (`arXiv:2005.14121v6`):
`thm:2mriff`(`it:thm-2mmr:exceptional`), `fig:graphs-6`, `fig:graphs-7`, `fig:graphs-8`,
`cor:2mm:collect-non-standard-cases`, `cor:2mm:mm-ne-complement`, and `cor:2mmr:counting`.
-/

public section

namespace Papers.arxiv_2005_14121

open SimpleGraph

/-! ### 1. Computable Edge-List Graph Constructor -/

/-- Finite simple graph on `Fin n` generated symmetrically from an explicit list of off-diagonal
vertex pairs. -/
@[expose] def edgeListGraph (n : ℕ) (L : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ L ∨ (v, u) ∈ L)
  symm := ⟨fun {_ _} ⟨hne, hmem⟩ ↦ ⟨hne.symm, hmem.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `edgeListGraph`. -/
theorem edgeListGraph_def (n : ℕ) (L : List (Fin n × Fin n)) :
    edgeListGraph n L =
      { Adj := fun u v ↦ u ≠ v ∧ ((u, v) ∈ L ∨ (v, u) ∈ L)
        symm := ⟨fun {_ _} ⟨hne, hmem⟩ ↦ ⟨hne.symm, hmem.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =] theorem edgeListGraph_adj {n : ℕ} {L : List (Fin n × Fin n)} {u v : Fin n} :
    (edgeListGraph n L).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ L ∨ (v, u) ∈ L) := Iff.rfl

/-- Computable decidability of adjacency in `edgeListGraph n L`. -/
instance instDecidableRelEdgeListGraphAdj (n : ℕ) (L : List (Fin n × Fin n)) :
    DecidableRel (edgeListGraph n L).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-! ### 2. The 17 Exceptional $2$-Metamour-Regular Graphs -/

/-- Exceptional $2$-metamour-regular graph $H_6^a$ on `Fin 6` ($6$ edges, connected metamour
graph; the $3$-sunlet graph). -/
@[expose] def graphH6a : SimpleGraph (Fin 6) :=
  edgeListGraph 6 [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5)]

/-- Definitional expansion of `graphH6a`. -/
theorem graphH6a_def :
    graphH6a = edgeListGraph 6 [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5)] := rfl

/-- Computable decidability of adjacency in `graphH6a`. -/
instance instDecidableRelGraphH6aAdj : DecidableRel graphH6a.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_6^b$ on `Fin 6` ($7$ edges, connected metamour
graph). -/
@[expose] def graphH6b : SimpleGraph (Fin 6) :=
  edgeListGraph 6 [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5), (4, 5)]

/-- Definitional expansion of `graphH6b`. -/
theorem graphH6b_def :
    graphH6b = edgeListGraph 6 [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5), (4, 5)] := rfl

/-- Computable decidability of adjacency in `graphH6b`. -/
instance instDecidableRelGraphH6bAdj : DecidableRel graphH6b.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_6^c$ on `Fin 6` ($8$ edges, connected metamour
graph; triangular prism minus one rung). -/
@[expose] def graphH6c : SimpleGraph (Fin 6) :=
  edgeListGraph 6 [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (1, 4), (2, 5)]

/-- Definitional expansion of `graphH6c`. -/
theorem graphH6c_def :
    graphH6c =
      edgeListGraph 6 [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (1, 4), (2, 5)] := rfl

/-- Computable decidability of adjacency in `graphH6c`. -/
instance instDecidableRelGraphH6cAdj : DecidableRel graphH6c.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_{3,3}^a$ on `Fin 6` ($8$ edges, disconnected
metamour graph; $C_6$ with two main diagonals). -/
@[expose] def graphH33a : SimpleGraph (Fin 6) :=
  edgeListGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (2, 5), (1, 4)]

/-- Definitional expansion of `graphH33a`. -/
theorem graphH33a_def :
    graphH33a =
      edgeListGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (2, 5), (1, 4)] := rfl

/-- Computable decidability of adjacency in `graphH33a`. -/
instance instDecidableRelGraphH33aAdj : DecidableRel graphH33a.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_{3,3}^b$ on `Fin 6` ($7$ edges, disconnected
metamour graph, minimum degree $2$; $C_6$ with one main diagonal). -/
@[expose] def graphH33b : SimpleGraph (Fin 6) :=
  edgeListGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3)]

/-- Definitional expansion of `graphH33b`. -/
theorem graphH33b_def :
    graphH33b = edgeListGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3)] := rfl

/-- Computable decidability of adjacency in `graphH33b`. -/
instance instDecidableRelGraphH33bAdj : DecidableRel graphH33b.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_{3,3}^c$ on `Fin 6` ($7$ edges, disconnected
metamour graph, minimum degree $1$; $K_{3,2}$ with one pendant edge). -/
@[expose] def graphH33c : SimpleGraph (Fin 6) :=
  edgeListGraph 6 [(0, 2), (0, 3), (1, 2), (1, 3), (4, 2), (4, 3), (4, 5)]

/-- Definitional expansion of `graphH33c`. -/
theorem graphH33c_def :
    graphH33c = edgeListGraph 6 [(0, 2), (0, 3), (1, 2), (1, 3), (4, 2), (4, 3), (4, 5)] := rfl

/-- Computable decidability of adjacency in `graphH33c`. -/
instance instDecidableRelGraphH33cAdj : DecidableRel graphH33c.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_{3,3}^d$ on `Fin 6` ($6$ edges, disconnected
metamour graph, minimum degree $1$). -/
@[expose] def graphH33d : SimpleGraph (Fin 6) :=
  edgeListGraph 6 [(4, 5), (0, 5), (3, 5), (1, 4), (2, 4), (2, 3)]

/-- Definitional expansion of `graphH33d`. -/
theorem graphH33d_def :
    graphH33d = edgeListGraph 6 [(4, 5), (0, 5), (3, 5), (1, 4), (2, 4), (2, 3)] := rfl

/-- Computable decidability of adjacency in `graphH33d`. -/
instance instDecidableRelGraphH33dAdj : DecidableRel graphH33d.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_{3,3}^e$ on `Fin 6` ($5$ edges, disconnected
metamour graph; symmetric double-star tree). -/
@[expose] def graphH33e : SimpleGraph (Fin 6) :=
  edgeListGraph 6 [(4, 5), (0, 5), (3, 5), (1, 4), (2, 4)]

/-- Definitional expansion of `graphH33e`. -/
theorem graphH33e_def :
    graphH33e = edgeListGraph 6 [(4, 5), (0, 5), (3, 5), (1, 4), (2, 4)] := rfl

/-- Computable decidability of adjacency in `graphH33e`. -/
instance instDecidableRelGraphH33eAdj : DecidableRel graphH33e.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_7^a$ on `Fin 7` ($9$ edges, connected metamour
graph). -/
@[expose] def graphH7a : SimpleGraph (Fin 7) :=
  edgeListGraph 7 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 4), (1, 3), (3, 5)]

/-- Definitional expansion of `graphH7a`. -/
theorem graphH7a_def :
    graphH7a =
      edgeListGraph 7
        [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 4), (1, 3), (3, 5)] := rfl

/-- Computable decidability of adjacency in `graphH7a`. -/
instance instDecidableRelGraphH7aAdj : DecidableRel graphH7a.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_7^b$ on `Fin 7` ($11$ edges, connected metamour
graph). -/
@[expose] def graphH7b : SimpleGraph (Fin 7) :=
  edgeListGraph 7
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (0, 2), (2, 4), (4, 6), (1, 3), (3, 5)]

/-- Definitional expansion of `graphH7b`. -/
theorem graphH7b_def :
    graphH7b =
      edgeListGraph 7
        [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (0, 2), (2, 4), (4, 6), (1, 3),
          (3, 5)] := rfl

/-- Computable decidability of adjacency in `graphH7b`. -/
instance instDecidableRelGraphH7bAdj : DecidableRel graphH7b.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_{4,3}^a$ on `Fin 7` ($12$ edges, disconnected
metamour graph). -/
@[expose] def graphH43a : SimpleGraph (Fin 7) :=
  edgeListGraph 7
    [(0, 1), (1, 3), (3, 5), (0, 2), (2, 4), (4, 6), (1, 2), (5, 6), (1, 4), (4, 5), (2, 3),
      (3, 6)]

/-- Definitional expansion of `graphH43a`. -/
theorem graphH43a_def :
    graphH43a =
      edgeListGraph 7
        [(0, 1), (1, 3), (3, 5), (0, 2), (2, 4), (4, 6), (1, 2), (5, 6), (1, 4), (4, 5),
          (2, 3), (3, 6)] := rfl

/-- Computable decidability of adjacency in `graphH43a`. -/
instance instDecidableRelGraphH43aAdj : DecidableRel graphH43a.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_{4,3}^b$ on `Fin 7` ($10$ edges, disconnected
metamour graph, minimum degree $2$). -/
@[expose] def graphH43b : SimpleGraph (Fin 7) :=
  edgeListGraph 7
    [(0, 2), (2, 3), (3, 5), (1, 2), (2, 4), (4, 6), (0, 1), (3, 4), (3, 6), (4, 5)]

/-- Definitional expansion of `graphH43b`. -/
theorem graphH43b_def :
    graphH43b =
      edgeListGraph 7
        [(0, 2), (2, 3), (3, 5), (1, 2), (2, 4), (4, 6), (0, 1), (3, 4), (3, 6), (4, 5)] := rfl

/-- Computable decidability of adjacency in `graphH43b`. -/
instance instDecidableRelGraphH43bAdj : DecidableRel graphH43b.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_{4,3}^c$ on `Fin 7` ($10$ edges, disconnected
metamour graph, minimum degree $1$). -/
@[expose] def graphH43c : SimpleGraph (Fin 7) :=
  edgeListGraph 7
    [(0, 1), (1, 2), (2, 4), (4, 6), (1, 3), (3, 5), (5, 6), (2, 5), (3, 4), (2, 3)]

/-- Definitional expansion of `graphH43c`. -/
theorem graphH43c_def :
    graphH43c =
      edgeListGraph 7
        [(0, 1), (1, 2), (2, 4), (4, 6), (1, 3), (3, 5), (5, 6), (2, 5), (3, 4), (2, 3)] := rfl

/-- Computable decidability of adjacency in `graphH43c`. -/
instance instDecidableRelGraphH43cAdj : DecidableRel graphH43c.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_{4,3}^d$ on `Fin 7` ($9$ edges, disconnected
metamour graph). -/
@[expose] def graphH43d : SimpleGraph (Fin 7) :=
  edgeListGraph 7 [(0, 1), (1, 3), (3, 5), (0, 2), (2, 4), (4, 6), (1, 2), (1, 4), (2, 3)]

/-- Definitional expansion of `graphH43d`. -/
theorem graphH43d_def :
    graphH43d =
      edgeListGraph 7
        [(0, 1), (1, 3), (3, 5), (0, 2), (2, 4), (4, 6), (1, 2), (1, 4), (2, 3)] := rfl

/-- Computable decidability of adjacency in `graphH43d`. -/
instance instDecidableRelGraphH43dAdj : DecidableRel graphH43d.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_{4,4}^a$ on `Fin 8` ($16$ edges, disconnected
metamour graph). -/
@[expose] def graphH44a : SimpleGraph (Fin 8) :=
  edgeListGraph 8
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5),
      (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

/-- Definitional expansion of `graphH44a`. -/
theorem graphH44a_def :
    graphH44a =
      edgeListGraph 8
        [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5),
          (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] := rfl

/-- Computable decidability of adjacency in `graphH44a`. -/
instance instDecidableRelGraphH44aAdj : DecidableRel graphH44a.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_{4,4}^b$ on `Fin 8` ($15$ edges, disconnected
metamour graph). -/
@[expose] def graphH44b : SimpleGraph (Fin 8) :=
  edgeListGraph 8
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5),
      (6, 0), (6, 1), (7, 4), (7, 5)]

/-- Definitional expansion of `graphH44b`. -/
theorem graphH44b_def :
    graphH44b =
      edgeListGraph 8
        [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5),
          (4, 5), (6, 0), (6, 1), (7, 4), (7, 5)] := rfl

/-- Computable decidability of adjacency in `graphH44b`. -/
instance instDecidableRelGraphH44bAdj : DecidableRel graphH44b.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-- Exceptional $2$-metamour-regular graph $H_{4,4}^c$ on `Fin 8` ($12$ edges, disconnected
metamour graph). -/
@[expose] def graphH44c : SimpleGraph (Fin 8) :=
  edgeListGraph 8
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 0), (4, 1), (4, 5), (6, 2), (6, 3),
      (6, 7)]

/-- Definitional expansion of `graphH44c`. -/
theorem graphH44c_def :
    graphH44c =
      edgeListGraph 8
        [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 0), (4, 1), (4, 5), (6, 2),
          (6, 3), (6, 7)] := rfl

/-- Computable decidability of adjacency in `graphH44c`. -/
instance instDecidableRelGraphH44cAdj : DecidableRel graphH44c.Adj :=
  instDecidableRelEdgeListGraphAdj _ _

/-! ### 3. Exceptional-Graph Predicate -/

/-- A simple graph `G` is an exceptional $2$-metamour-regular graph if it is isomorphic to one of
the $17$ sporadic graphs of orders $6$, $7$, and $8$. -/
def IsExceptionalTwoMetamourGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g graphH44a) ∨ Nonempty (G ≃g graphH44b) ∨ Nonempty (G ≃g graphH44c) ∨
    Nonempty (G ≃g graphH7a) ∨ Nonempty (G ≃g graphH7b) ∨ Nonempty (G ≃g graphH43a) ∨
    Nonempty (G ≃g graphH43b) ∨ Nonempty (G ≃g graphH43c) ∨ Nonempty (G ≃g graphH43d) ∨
    Nonempty (G ≃g graphH6a) ∨ Nonempty (G ≃g graphH6b) ∨ Nonempty (G ≃g graphH6c) ∨
    Nonempty (G ≃g graphH33a) ∨ Nonempty (G ≃g graphH33b) ∨ Nonempty (G ≃g graphH33c) ∨
    Nonempty (G ≃g graphH33d) ∨ Nonempty (G ≃g graphH33e)

/-- Definitional expansion of `IsExceptionalTwoMetamourGraph`. -/
theorem isExceptionalTwoMetamourGraph_def {V : Type*} (G : SimpleGraph V) :
    IsExceptionalTwoMetamourGraph G =
      (Nonempty (G ≃g graphH44a) ∨ Nonempty (G ≃g graphH44b) ∨ Nonempty (G ≃g graphH44c) ∨
        Nonempty (G ≃g graphH7a) ∨ Nonempty (G ≃g graphH7b) ∨ Nonempty (G ≃g graphH43a) ∨
        Nonempty (G ≃g graphH43b) ∨ Nonempty (G ≃g graphH43c) ∨ Nonempty (G ≃g graphH43d) ∨
        Nonempty (G ≃g graphH6a) ∨ Nonempty (G ≃g graphH6b) ∨ Nonempty (G ≃g graphH6c) ∨
        Nonempty (G ≃g graphH33a) ∨ Nonempty (G ≃g graphH33b) ∨ Nonempty (G ≃g graphH33c) ∨
        Nonempty (G ≃g graphH33d) ∨ Nonempty (G ≃g graphH33e)) := by rfl

@[grind =] theorem isExceptionalTwoMetamourGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsExceptionalTwoMetamourGraph G ↔
      Nonempty (G ≃g graphH44a) ∨ Nonempty (G ≃g graphH44b) ∨ Nonempty (G ≃g graphH44c) ∨
        Nonempty (G ≃g graphH7a) ∨ Nonempty (G ≃g graphH7b) ∨ Nonempty (G ≃g graphH43a) ∨
        Nonempty (G ≃g graphH43b) ∨ Nonempty (G ≃g graphH43c) ∨ Nonempty (G ≃g graphH43d) ∨
        Nonempty (G ≃g graphH6a) ∨ Nonempty (G ≃g graphH6b) ∨ Nonempty (G ≃g graphH6c) ∨
        Nonempty (G ≃g graphH33a) ∨ Nonempty (G ≃g graphH33b) ∨ Nonempty (G ≃g graphH33c) ∨
        Nonempty (G ≃g graphH33d) ∨ Nonempty (G ≃g graphH33e) := by rfl

private lemma iso_nonempty_iso_iff {V W U : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (H : SimpleGraph U) : Nonempty (G ≃g H) ↔ Nonempty (G' ≃g H) :=
  ⟨fun ⟨ψ⟩ ↦ ⟨φ.symm.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

private lemma nonempty_iso_refl {V : Type*} (G : SimpleGraph V) : Nonempty (G ≃g G) :=
  ⟨Iso.refl⟩

/-- Graph isomorphisms preserve `IsExceptionalTwoMetamourGraph`. -/
theorem iso_isExceptionalTwoMetamourGraph_iff {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph W} (φ : G ≃g G') :
    IsExceptionalTwoMetamourGraph G ↔ IsExceptionalTwoMetamourGraph G' := by
  simp only [isExceptionalTwoMetamourGraph_iff, iso_nonempty_iso_iff φ]

@[simp] theorem isExceptionalTwoMetamourGraph_graphH44a :
    IsExceptionalTwoMetamourGraph graphH44a :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH44b :
    IsExceptionalTwoMetamourGraph graphH44b :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH44c :
    IsExceptionalTwoMetamourGraph graphH44c :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH7a :
    IsExceptionalTwoMetamourGraph graphH7a :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH7b :
    IsExceptionalTwoMetamourGraph graphH7b :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH43a :
    IsExceptionalTwoMetamourGraph graphH43a :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH43b :
    IsExceptionalTwoMetamourGraph graphH43b :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH43c :
    IsExceptionalTwoMetamourGraph graphH43c :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH43d :
    IsExceptionalTwoMetamourGraph graphH43d :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH6a :
    IsExceptionalTwoMetamourGraph graphH6a :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH6b :
    IsExceptionalTwoMetamourGraph graphH6b :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH6c :
    IsExceptionalTwoMetamourGraph graphH6c :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH33a :
    IsExceptionalTwoMetamourGraph graphH33a :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH33b :
    IsExceptionalTwoMetamourGraph graphH33b :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH33c :
    IsExceptionalTwoMetamourGraph graphH33c :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH33d :
    IsExceptionalTwoMetamourGraph graphH33d :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

@[simp] theorem isExceptionalTwoMetamourGraph_graphH33e :
    IsExceptionalTwoMetamourGraph graphH33e :=
  isExceptionalTwoMetamourGraph_iff.mpr (by simp [nonempty_iso_refl])

private lemma elim_exceptional {V : Type*} {G : SimpleGraph V} {Q : Prop}
    (hG : IsExceptionalTwoMetamourGraph G)
    (h44a : (G ≃g graphH44a) → Q) (h44b : (G ≃g graphH44b) → Q)
    (h44c : (G ≃g graphH44c) → Q) (h7a : (G ≃g graphH7a) → Q)
    (h7b : (G ≃g graphH7b) → Q) (h43a : (G ≃g graphH43a) → Q)
    (h43b : (G ≃g graphH43b) → Q) (h43c : (G ≃g graphH43c) → Q)
    (h43d : (G ≃g graphH43d) → Q) (h6a : (G ≃g graphH6a) → Q)
    (h6b : (G ≃g graphH6b) → Q) (h6c : (G ≃g graphH6c) → Q)
    (h33a : (G ≃g graphH33a) → Q) (h33b : (G ≃g graphH33b) → Q)
    (h33c : (G ≃g graphH33c) → Q) (h33d : (G ≃g graphH33d) → Q)
    (h33e : (G ≃g graphH33e) → Q) : Q := by
  rcases isExceptionalTwoMetamourGraph_iff.mp hG with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h.elim h44a
  · exact h.elim h44b
  · exact h.elim h44c
  · exact h.elim h7a
  · exact h.elim h7b
  · exact h.elim h43a
  · exact h.elim h43b
  · exact h.elim h43c
  · exact h.elim h43d
  · exact h.elim h6a
  · exact h.elim h6b
  · exact h.elim h6c
  · exact h.elim h33a
  · exact h.elim h33b
  · exact h.elim h33c
  · exact h.elim h33d
  · exact h.elim h33e

/-! ### 4. Connectedness, $2$-Metamour-Regularity, Vertex Bounds, and Diameter -/

private def reachStep {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (S : Finset (Fin m)) : Finset (Fin m) :=
  S ∪ Finset.univ.filter fun v ↦ ∃ u ∈ S, G.Adj u v

private lemma reachable_of_mem_reachStep_iterate {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    [DecidableRel G.Adj] :
    ∀ (k : ℕ) {v : Fin (m + 1)}, v ∈ (reachStep G)^[k] {0} → G.Reachable 0 v
  | 0, v, hv => by
    rw [Function.iterate_zero_apply, Finset.mem_singleton] at hv
    subst hv
    exact Reachable.refl 0
  | k + 1, v, hv => by
    rw [Function.iterate_succ_apply'] at hv
    rcases Finset.mem_union.mp hv with hvS | hvF
    · exact reachable_of_mem_reachStep_iterate k hvS
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvF
      obtain ⟨u, huS, hadj⟩ := hvF
      exact (reachable_of_mem_reachStep_iterate k huS).trans hadj.reachable

private lemma connected_of_reachStep {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    [DecidableRel G.Adj] (h : (reachStep G)^[m] {0} = Finset.univ) : G.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hu : G.Reachable 0 u :=
    reachable_of_mem_reachStep_iterate m (h.symm ▸ Finset.mem_univ u)
  have hv : G.Reachable 0 v :=
    reachable_of_mem_reachStep_iterate m (h.symm ▸ Finset.mem_univ v)
  exact hu.symm.trans hv

private lemma mem_of_walk_closed {m : ℕ} {G : SimpleGraph (Fin m)} {S : Finset (Fin m)}
    (hclosed : ∀ x ∈ S, ∀ y : Fin m, G.Adj x y → y ∈ S) {u w : Fin m}
    (p : G.Walk u w) (hu : u ∈ S) : w ∈ S := by
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)

private lemma not_connected_of_cut {m : ℕ} {G : SimpleGraph (Fin m)}
    (S : Finset (Fin m)) (u v : Fin m)
    (h : u ∈ S ∧ v ∉ S ∧ ∀ x ∈ S, ∀ y : Fin m, G.Adj x y → y ∈ S) : ¬G.Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn u v
  exact h.2.1 (mem_of_walk_closed h.2.2 p h.1)

theorem connected_graphH6a : graphH6a.Connected := connected_of_reachStep (by decide)
theorem connected_graphH6b : graphH6b.Connected := connected_of_reachStep (by decide)
theorem connected_graphH6c : graphH6c.Connected := connected_of_reachStep (by decide)
theorem connected_graphH33a : graphH33a.Connected := connected_of_reachStep (by decide)
theorem connected_graphH33b : graphH33b.Connected := connected_of_reachStep (by decide)
theorem connected_graphH33c : graphH33c.Connected := connected_of_reachStep (by decide)
theorem connected_graphH33d : graphH33d.Connected := connected_of_reachStep (by decide)
theorem connected_graphH33e : graphH33e.Connected := connected_of_reachStep (by decide)
theorem connected_graphH7a : graphH7a.Connected := connected_of_reachStep (by decide)
theorem connected_graphH7b : graphH7b.Connected := connected_of_reachStep (by decide)
theorem connected_graphH43a : graphH43a.Connected := connected_of_reachStep (by decide)
theorem connected_graphH43b : graphH43b.Connected := connected_of_reachStep (by decide)
theorem connected_graphH43c : graphH43c.Connected := connected_of_reachStep (by decide)
theorem connected_graphH43d : graphH43d.Connected := connected_of_reachStep (by decide)
theorem connected_graphH44a : graphH44a.Connected := connected_of_reachStep (by decide)
theorem connected_graphH44b : graphH44b.Connected := connected_of_reachStep (by decide)
theorem connected_graphH44c : graphH44c.Connected := connected_of_reachStep (by decide)

/-- Every exceptional $2$-metamour-regular graph is connected. -/
theorem IsExceptionalTwoMetamourGraph.connected {V : Type*} {G : SimpleGraph V}
    (hG : IsExceptionalTwoMetamourGraph G) : G.Connected :=
  elim_exceptional hG
    (fun φ ↦ φ.connected_iff.mpr connected_graphH44a)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH44b)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH44c)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH7a)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH7b)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH43a)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH43b)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH43c)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH43d)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH6a)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH6b)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH6c)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH33a)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH33b)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH33c)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH33d)
    (fun φ ↦ φ.connected_iff.mpr connected_graphH33e)

theorem isMetamourRegular_graphH6a : IsMetamourRegular graphH6a 2 := by decide
theorem isMetamourRegular_graphH6b : IsMetamourRegular graphH6b 2 := by decide
theorem isMetamourRegular_graphH6c : IsMetamourRegular graphH6c 2 := by decide
theorem isMetamourRegular_graphH33a : IsMetamourRegular graphH33a 2 := by decide
theorem isMetamourRegular_graphH33b : IsMetamourRegular graphH33b 2 := by decide
theorem isMetamourRegular_graphH33c : IsMetamourRegular graphH33c 2 := by decide
theorem isMetamourRegular_graphH33d : IsMetamourRegular graphH33d 2 := by decide
theorem isMetamourRegular_graphH33e : IsMetamourRegular graphH33e 2 := by decide
theorem isMetamourRegular_graphH7a : IsMetamourRegular graphH7a 2 := by decide
theorem isMetamourRegular_graphH7b : IsMetamourRegular graphH7b 2 := by decide
theorem isMetamourRegular_graphH43a : IsMetamourRegular graphH43a 2 := by decide
theorem isMetamourRegular_graphH43b : IsMetamourRegular graphH43b 2 := by decide
theorem isMetamourRegular_graphH43c : IsMetamourRegular graphH43c 2 := by decide
theorem isMetamourRegular_graphH43d : IsMetamourRegular graphH43d 2 := by decide
theorem isMetamourRegular_graphH44a : IsMetamourRegular graphH44a 2 := by decide
theorem isMetamourRegular_graphH44b : IsMetamourRegular graphH44b 2 := by decide
theorem isMetamourRegular_graphH44c : IsMetamourRegular graphH44c 2 := by decide

/-- Every exceptional $2$-metamour-regular graph is $2$-metamour-regular. -/
theorem IsExceptionalTwoMetamourGraph.isMetamourRegular {V : Type*} {G : SimpleGraph V}
    (hG : IsExceptionalTwoMetamourGraph G) : IsMetamourRegular G 2 :=
  elim_exceptional hG
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH44a)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH44b)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH44c)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH7a)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH7b)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH43a)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH43b)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH43c)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH43d)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH6a)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH6b)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH6c)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH33a)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH33b)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH33c)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH33d)
    (fun φ ↦ (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_graphH33e)

private lemma card_eq_of_iso {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    {H : SimpleGraph (Fin m)} (φ : G ≃g H) : Fintype.card V = m := by
  simpa using Fintype.card_congr φ.toEquiv

/-- Every exceptional $2$-metamour-regular graph on a `Fintype` vertex set has $6$, $7$, or $8$
vertices. -/
theorem IsExceptionalTwoMetamourGraph.card_mem {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsExceptionalTwoMetamourGraph G) :
    Fintype.card V = 6 ∨ Fintype.card V = 7 ∨ Fintype.card V = 8 :=
  elim_exceptional hG
    (fun φ ↦ Or.inr (Or.inr (card_eq_of_iso φ)))
    (fun φ ↦ Or.inr (Or.inr (card_eq_of_iso φ)))
    (fun φ ↦ Or.inr (Or.inr (card_eq_of_iso φ)))
    (fun φ ↦ Or.inr (Or.inl (card_eq_of_iso φ)))
    (fun φ ↦ Or.inr (Or.inl (card_eq_of_iso φ)))
    (fun φ ↦ Or.inr (Or.inl (card_eq_of_iso φ)))
    (fun φ ↦ Or.inr (Or.inl (card_eq_of_iso φ)))
    (fun φ ↦ Or.inr (Or.inl (card_eq_of_iso φ)))
    (fun φ ↦ Or.inr (Or.inl (card_eq_of_iso φ)))
    (fun φ ↦ Or.inl (card_eq_of_iso φ))
    (fun φ ↦ Or.inl (card_eq_of_iso φ))
    (fun φ ↦ Or.inl (card_eq_of_iso φ))
    (fun φ ↦ Or.inl (card_eq_of_iso φ))
    (fun φ ↦ Or.inl (card_eq_of_iso φ))
    (fun φ ↦ Or.inl (card_eq_of_iso φ))
    (fun φ ↦ Or.inl (card_eq_of_iso φ))
    (fun φ ↦ Or.inl (card_eq_of_iso φ))

/-- Every exceptional $2$-metamour-regular graph has at least $5$ vertices. -/
theorem IsExceptionalTwoMetamourGraph.five_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsExceptionalTwoMetamourGraph G) : 5 ≤ Fintype.card V := by
  rcases hG.card_mem with h | h | h <;> omega

/-- Every exceptional $2$-metamour-regular graph has at most $8$ vertices. -/
theorem IsExceptionalTwoMetamourGraph.card_le_eight {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsExceptionalTwoMetamourGraph G) : Fintype.card V ≤ 8 := by
  rcases hG.card_mem with h | h | h <;> omega

/-- No graph on $9$ or more vertices is an exceptional $2$-metamour-regular graph. -/
theorem not_isExceptionalTwoMetamourGraph_of_nine_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 9 ≤ Fintype.card V) : ¬IsExceptionalTwoMetamourGraph G := by
  intro hG; have := hG.card_le_eight; omega

/-- No graph on $5$ or fewer vertices is an exceptional $2$-metamour-regular graph. -/
theorem not_isExceptionalTwoMetamourGraph_of_card_le_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : Fintype.card V ≤ 5) : ¬IsExceptionalTwoMetamourGraph G := by
  intro hG; rcases hG.card_mem with h | h | h <;> omega

private lemma metamourGraph_lt_compl_of_witness {V : Type*} {G : SimpleGraph V} (u v : V)
    (h : Gᶜ.Adj u v ∧ ¬(metamourGraph G).Adj u v) : metamourGraph G < Gᶜ :=
  lt_of_le_not_ge (metamourGraph_le_compl G) fun hle ↦ h.2 (hle h.1)

private lemma iso_metamourGraph_lt_compl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hlt : metamourGraph H < Hᶜ) : metamourGraph G < Gᶜ := by
  refine lt_of_le_of_ne (metamourGraph_le_compl G) fun heq ↦ hlt.ne ?_
  refine le_antisymm (metamourGraph_le_compl H) fun u v huv ↦ ?_
  rw [compl_adj] at huv
  have hG_compl : Gᶜ.Adj (φ.symm u) (φ.symm v) := by
    rw [compl_adj]
    exact ⟨φ.symm.injective.ne huv.1, fun hadj ↦ huv.2 (by simpa using φ.map_adj_iff.mpr hadj)⟩
  have hG_mm : (metamourGraph G).Adj (φ.symm u) (φ.symm v) := heq ▸ hG_compl
  simpa using (isoMetamourGraph φ).map_adj_iff.mpr hG_mm

theorem metamourGraph_lt_compl_graphH6a : metamourGraph graphH6a < graphH6aᶜ :=
  metamourGraph_lt_compl_of_witness 3 4 (by decide)

theorem metamourGraph_lt_compl_graphH6b : metamourGraph graphH6b < graphH6bᶜ :=
  metamourGraph_lt_compl_of_witness 3 4 (by decide)

theorem metamourGraph_lt_compl_graphH6c : metamourGraph graphH6c < graphH6cᶜ :=
  metamourGraph_lt_compl_of_witness 0 3 (by decide)

theorem metamourGraph_lt_compl_graphH33a : metamourGraph graphH33a < graphH33aᶜ :=
  metamourGraph_lt_compl_of_witness 0 3 (by decide)

theorem metamourGraph_lt_compl_graphH33b : metamourGraph graphH33b < graphH33bᶜ :=
  metamourGraph_lt_compl_of_witness 1 4 (by decide)

theorem metamourGraph_lt_compl_graphH33c : metamourGraph graphH33c < graphH33cᶜ :=
  metamourGraph_lt_compl_of_witness 0 5 (by decide)

theorem metamourGraph_lt_compl_graphH33d : metamourGraph graphH33d < graphH33dᶜ :=
  metamourGraph_lt_compl_of_witness 0 1 (by decide)

theorem metamourGraph_lt_compl_graphH33e : metamourGraph graphH33e < graphH33eᶜ :=
  metamourGraph_lt_compl_of_witness 0 1 (by decide)

theorem metamourGraph_lt_compl_graphH7a : metamourGraph graphH7a < graphH7aᶜ :=
  metamourGraph_lt_compl_of_witness 0 6 (by decide)

theorem metamourGraph_lt_compl_graphH7b : metamourGraph graphH7b < graphH7bᶜ :=
  metamourGraph_lt_compl_of_witness 0 6 (by decide)

theorem metamourGraph_lt_compl_graphH43a : metamourGraph graphH43a < graphH43aᶜ :=
  metamourGraph_lt_compl_of_witness 0 5 (by decide)

theorem metamourGraph_lt_compl_graphH43b : metamourGraph graphH43b < graphH43bᶜ :=
  metamourGraph_lt_compl_of_witness 0 5 (by decide)

theorem metamourGraph_lt_compl_graphH43c : metamourGraph graphH43c < graphH43cᶜ :=
  metamourGraph_lt_compl_of_witness 0 4 (by decide)

theorem metamourGraph_lt_compl_graphH43d : metamourGraph graphH43d < graphH43dᶜ :=
  metamourGraph_lt_compl_of_witness 0 5 (by decide)

theorem metamourGraph_lt_compl_graphH44a : metamourGraph graphH44a < graphH44aᶜ :=
  metamourGraph_lt_compl_of_witness 0 6 (by decide)

theorem metamourGraph_lt_compl_graphH44b : metamourGraph graphH44b < graphH44bᶜ :=
  metamourGraph_lt_compl_of_witness 6 7 (by decide)

theorem metamourGraph_lt_compl_graphH44c : metamourGraph graphH44c < graphH44cᶜ :=
  metamourGraph_lt_compl_of_witness 5 7 (by decide)

/-- For every exceptional $2$-metamour-regular graph `G`, `metamourGraph G` is a strict subgraph
of `Gᶜ`. -/
theorem IsExceptionalTwoMetamourGraph.metamourGraph_lt_compl {V : Type*} {G : SimpleGraph V}
    (hG : IsExceptionalTwoMetamourGraph G) : metamourGraph G < Gᶜ :=
  elim_exceptional hG
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH44a)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH44b)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH44c)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH7a)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH7b)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH43a)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH43b)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH43c)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH43d)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH6a)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH6b)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH6c)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH33a)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH33b)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH33c)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH33d)
    (fun φ ↦ iso_metamourGraph_lt_compl φ metamourGraph_lt_compl_graphH33e)

/-- For every exceptional $2$-metamour-regular graph `G`, `metamourGraph G ≠ Gᶜ`. -/
theorem IsExceptionalTwoMetamourGraph.metamourGraph_ne_compl {V : Type*} {G : SimpleGraph V}
    (hG : IsExceptionalTwoMetamourGraph G) : metamourGraph G ≠ Gᶜ :=
  hG.metamourGraph_lt_compl.ne

private lemma two_lt_diam_of_lt_compl {m : ℕ} {H : SimpleGraph (Fin (m + 2))}
    (hconn : H.Connected) (hlt : metamourGraph H < Hᶜ) : 2 < H.diam := by
  have hediam : H.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hd0 : H.diam ≠ 0 := diam_ne_zero_of_ediam_ne_top hediam
  have hd1 : H.diam ≠ 1 := fun h1 ↦
    hlt.ne ((metamourGraph_eq_compl_iff_diam_or_eq_top hconn).mpr (Or.inr (diam_eq_one.mp h1)))
  have hd2 : H.diam ≠ 2 := fun h2 ↦
    hlt.ne ((metamourGraph_eq_compl_iff_diam_or_eq_top hconn).mpr (Or.inl h2))
  omega

/-- Every exceptional $2$-metamour-regular graph has diameter strictly greater than $2$. -/
theorem IsExceptionalTwoMetamourGraph.two_lt_diam {V : Type*} {G : SimpleGraph V}
    (hG : IsExceptionalTwoMetamourGraph G) : 2 < G.diam :=
  elim_exceptional hG
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH44a metamourGraph_lt_compl_graphH44a)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH44b metamourGraph_lt_compl_graphH44b)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH44c metamourGraph_lt_compl_graphH44c)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH7a metamourGraph_lt_compl_graphH7a)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH7b metamourGraph_lt_compl_graphH7b)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH43a metamourGraph_lt_compl_graphH43a)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH43b metamourGraph_lt_compl_graphH43b)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH43c metamourGraph_lt_compl_graphH43c)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH43d metamourGraph_lt_compl_graphH43d)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH6a metamourGraph_lt_compl_graphH6a)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH6b metamourGraph_lt_compl_graphH6b)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH6c metamourGraph_lt_compl_graphH6c)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH33a metamourGraph_lt_compl_graphH33a)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH33b metamourGraph_lt_compl_graphH33b)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH33c metamourGraph_lt_compl_graphH33c)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH33d metamourGraph_lt_compl_graphH33d)
    (fun φ ↦ φ.diam_eq.symm ▸
      two_lt_diam_of_lt_compl connected_graphH33e metamourGraph_lt_compl_graphH33e)

/-! ### 5. Metamour-Graph Connectedness -/

theorem connected_metamourGraph_graphH6a : (metamourGraph graphH6a).Connected :=
  connected_of_reachStep (by decide)

theorem connected_metamourGraph_graphH6b : (metamourGraph graphH6b).Connected :=
  connected_of_reachStep (by decide)

theorem connected_metamourGraph_graphH6c : (metamourGraph graphH6c).Connected :=
  connected_of_reachStep (by decide)

theorem connected_metamourGraph_graphH7a : (metamourGraph graphH7a).Connected :=
  connected_of_reachStep (by decide)

theorem connected_metamourGraph_graphH7b : (metamourGraph graphH7b).Connected :=
  connected_of_reachStep (by decide)

theorem not_connected_metamourGraph_graphH33a : ¬(metamourGraph graphH33a).Connected :=
  not_connected_of_cut {0, 2, 4} 0 1 (by decide)

theorem not_connected_metamourGraph_graphH33b : ¬(metamourGraph graphH33b).Connected :=
  not_connected_of_cut {0, 2, 4} 0 1 (by decide)

theorem not_connected_metamourGraph_graphH33c : ¬(metamourGraph graphH33c).Connected :=
  not_connected_of_cut {0, 1, 4} 0 2 (by decide)

theorem not_connected_metamourGraph_graphH33d : ¬(metamourGraph graphH33d).Connected :=
  not_connected_of_cut {0, 3, 4} 0 1 (by decide)

theorem not_connected_metamourGraph_graphH33e : ¬(metamourGraph graphH33e).Connected :=
  not_connected_of_cut {0, 3, 4} 0 1 (by decide)

theorem not_connected_metamourGraph_graphH43a : ¬(metamourGraph graphH43a).Connected :=
  not_connected_of_cut {0, 3, 4} 0 1 (by decide)

theorem not_connected_metamourGraph_graphH43b : ¬(metamourGraph graphH43b).Connected :=
  not_connected_of_cut {0, 1, 3, 4} 0 2 (by decide)

theorem not_connected_metamourGraph_graphH43c : ¬(metamourGraph graphH43c).Connected :=
  not_connected_of_cut {0, 2, 3, 6} 0 1 (by decide)

theorem not_connected_metamourGraph_graphH43d : ¬(metamourGraph graphH43d).Connected :=
  not_connected_of_cut {0, 3, 4} 0 1 (by decide)

theorem not_connected_metamourGraph_graphH44a : ¬(metamourGraph graphH44a).Connected :=
  not_connected_of_cut {0, 1, 4, 5} 0 2 (by decide)

theorem not_connected_metamourGraph_graphH44b : ¬(metamourGraph graphH44b).Connected :=
  not_connected_of_cut {0, 1, 4, 5} 0 2 (by decide)

theorem not_connected_metamourGraph_graphH44c : ¬(metamourGraph graphH44c).Connected :=
  not_connected_of_cut {0, 1, 5, 6} 0 2 (by decide)

/-- Among the $17$ exceptional $2$-metamour-regular graphs, `metamourGraph G` is connected if and
only if `G` is isomorphic to $H_6^a$, $H_6^b$, $H_6^c$, $H_7^a$, or $H_7^b$. -/
theorem IsExceptionalTwoMetamourGraph.connected_metamourGraph_iff {V : Type*}
    {G : SimpleGraph V} (hG : IsExceptionalTwoMetamourGraph G) :
    (metamourGraph G).Connected ↔
      Nonempty (G ≃g graphH6a) ∨ Nonempty (G ≃g graphH6b) ∨ Nonempty (G ≃g graphH6c) ∨
        Nonempty (G ≃g graphH7a) ∨ Nonempty (G ≃g graphH7b) := by
  refine ⟨fun hM ↦ elim_exceptional hG
    (fun φ ↦ False.elim (not_connected_metamourGraph_graphH44a
      ((isoMetamourGraph φ).connected_iff.mp hM)))
    (fun φ ↦ False.elim (not_connected_metamourGraph_graphH44b
      ((isoMetamourGraph φ).connected_iff.mp hM)))
    (fun φ ↦ False.elim (not_connected_metamourGraph_graphH44c
      ((isoMetamourGraph φ).connected_iff.mp hM)))
    (fun φ ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨φ⟩))))
    (fun φ ↦ Or.inr (Or.inr (Or.inr (Or.inr ⟨φ⟩))))
    (fun φ ↦ False.elim (not_connected_metamourGraph_graphH43a
      ((isoMetamourGraph φ).connected_iff.mp hM)))
    (fun φ ↦ False.elim (not_connected_metamourGraph_graphH43b
      ((isoMetamourGraph φ).connected_iff.mp hM)))
    (fun φ ↦ False.elim (not_connected_metamourGraph_graphH43c
      ((isoMetamourGraph φ).connected_iff.mp hM)))
    (fun φ ↦ False.elim (not_connected_metamourGraph_graphH43d
      ((isoMetamourGraph φ).connected_iff.mp hM)))
    (fun φ ↦ Or.inl ⟨φ⟩)
    (fun φ ↦ Or.inr (Or.inl ⟨φ⟩))
    (fun φ ↦ Or.inr (Or.inr (Or.inl ⟨φ⟩)))
    (fun φ ↦ False.elim (not_connected_metamourGraph_graphH33a
      ((isoMetamourGraph φ).connected_iff.mp hM)))
    (fun φ ↦ False.elim (not_connected_metamourGraph_graphH33b
      ((isoMetamourGraph φ).connected_iff.mp hM)))
    (fun φ ↦ False.elim (not_connected_metamourGraph_graphH33c
      ((isoMetamourGraph φ).connected_iff.mp hM)))
    (fun φ ↦ False.elim (not_connected_metamourGraph_graphH33d
      ((isoMetamourGraph φ).connected_iff.mp hM)))
    (fun φ ↦ False.elim (not_connected_metamourGraph_graphH33e
      ((isoMetamourGraph φ).connected_iff.mp hM))), fun h5 ↦ ?_⟩
  rcases h5 with h | h | h | h | h
  · exact h.elim fun φ ↦ (isoMetamourGraph φ).connected_iff.mpr connected_metamourGraph_graphH6a
  · exact h.elim fun φ ↦ (isoMetamourGraph φ).connected_iff.mpr connected_metamourGraph_graphH6b
  · exact h.elim fun φ ↦ (isoMetamourGraph φ).connected_iff.mpr connected_metamourGraph_graphH6c
  · exact h.elim fun φ ↦ (isoMetamourGraph φ).connected_iff.mpr connected_metamourGraph_graphH7a
  · exact h.elim fun φ ↦ (isoMetamourGraph φ).connected_iff.mpr connected_metamourGraph_graphH7b

/-! ### 6. Isomorphism-Invariant Signatures, Unlabeled Classes, and Cycle Non-Exceptionality -/

/-- Graph isomorphisms preserve connectedness of the metamour graph, edge count, and minimum
degree. -/
theorem iso_invariants_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) :
    ((metamourGraph G).Connected ↔ (metamourGraph H).Connected) ∧
      G.edgeFinset.card = H.edgeFinset.card ∧ G.minDegree = H.minDegree :=
  ⟨(isoMetamourGraph φ).connected_iff, φ.card_edgeFinset_eq, φ.minDegree_eq⟩

/-- Concrete invariant signature `(connM, edges, minDeg)` of a finite decidable graph `G`. -/
def HasGraphSignature {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (connM : Bool) (edges minDeg : ℕ) : Prop :=
  ((metamourGraph G).Connected ↔ connM = true) ∧
    G.edgeFinset.card = edges ∧ G.minDegree = minDeg

/-- Definitional expansion of `HasGraphSignature`. -/
theorem hasGraphSignature_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (connM : Bool) (edges minDeg : ℕ) :
    HasGraphSignature G connM edges minDeg =
      (((metamourGraph G).Connected ↔ connM = true) ∧
        G.edgeFinset.card = edges ∧ G.minDegree = minDeg) := by rfl

@[grind =] theorem hasGraphSignature_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {connM : Bool} {edges minDeg : ℕ} :
    HasGraphSignature G connM edges minDeg ↔
      ((metamourGraph G).Connected ↔ connM = true) ∧
        G.edgeFinset.card = edges ∧ G.minDegree = minDeg := by rfl

/-- Isomorphism-invariant signature `(decide (metamourGraph G).Connected, #G.edgeFinset,
G.minDegree)` lifted to unlabeled graphs `UnlabeledGraph n`. -/
noncomputable def unlabeledSignature {n : ℕ} (g : UnlabeledGraph n) : Bool × ℕ × ℕ :=
  Quotient.liftOn g
    (fun G ↦ by
      classical
      exact (decide (metamourGraph G).Connected, G.edgeFinset.card, G.minDegree))
    fun _ _ ⟨φ⟩ ↦ by
      classical
      obtain ⟨hc, he, hd⟩ := iso_invariants_eq φ
      exact Prod.ext (decide_eq_decide.mpr hc) (Prod.ext he hd)

/-- Definitional expansion of `unlabeledSignature`. -/
theorem unlabeledSignature_def {n : ℕ} (g : UnlabeledGraph n) :
    unlabeledSignature g =
      Quotient.liftOn g
        (fun G ↦ by
          classical
          exact (decide (metamourGraph G).Connected, G.edgeFinset.card, G.minDegree))
        (fun _ _ ⟨φ⟩ ↦ by
          classical
          obtain ⟨hc, he, hd⟩ := iso_invariants_eq φ
          exact Prod.ext (decide_eq_decide.mpr hc) (Prod.ext he hd)) := by rfl

/-- Evaluation of `unlabeledSignature` on a concrete graph `G` from `HasGraphSignature`. -/
theorem unlabeledSignature_mk_of_hasGraphSignature {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {c : Bool} {e d : ℕ} (h : HasGraphSignature G c e d) :
    unlabeledSignature (Quotient.mk (isoSetoid (Fin n)) G) = (c, e, d) := by
  rw [hasGraphSignature_iff] at h
  rw [unlabeledSignature_def, Quotient.liftOn_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · cases c
    · simp [show ¬(metamourGraph G).Connected from fun hconn ↦ Bool.noConfusion (h.1.mp hconn)]
    · simp [h.1.mpr rfl]
  · dsimp only
    rw [← h.2.1]
    exact congrArg Finset.card (congrArg (@edgeFinset (Fin n) G) (Subsingleton.elim _ _))
  · dsimp only
    rw [← h.2.2]
    congr 1

/-- Distinct `HasGraphSignature` triples rule out graph isomorphism. -/
theorem not_nonempty_iso_of_hasGraphSignature_ne {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {c₁ c₂ : Bool} {e₁ e₂ d₁ d₂ : ℕ}
    (hG : HasGraphSignature G c₁ e₁ d₁) (hH : HasGraphSignature H c₂ e₂ d₂)
    (hne : (c₁, e₁, d₁) ≠ (c₂, e₂, d₂)) : ¬Nonempty (G ≃g H) := by
  rintro ⟨φ⟩
  rw [hasGraphSignature_iff] at hG hH
  obtain ⟨hc, he, hd⟩ := iso_invariants_eq φ
  have hc_eq : c₁ = c₂ := by cases c₁ <;> cases c₂ <;> simp_all
  exact hne (Prod.ext hc_eq (Prod.ext (hG.2.1.symm.trans (he.trans hH.2.1))
    (hG.2.2.symm.trans (hd.trans hH.2.2))))

theorem hasGraphSignature_graphH6a : HasGraphSignature graphH6a true 6 1 :=
  hasGraphSignature_iff.mpr ⟨iff_of_true connected_metamourGraph_graphH6a rfl, by decide⟩

theorem hasGraphSignature_graphH6b : HasGraphSignature graphH6b true 7 1 :=
  hasGraphSignature_iff.mpr ⟨iff_of_true connected_metamourGraph_graphH6b rfl, by decide⟩

theorem hasGraphSignature_graphH6c : HasGraphSignature graphH6c true 8 2 :=
  hasGraphSignature_iff.mpr ⟨iff_of_true connected_metamourGraph_graphH6c rfl, by decide⟩

theorem hasGraphSignature_graphH33a : HasGraphSignature graphH33a false 8 2 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false not_connected_metamourGraph_graphH33a Bool.noConfusion, by decide⟩

theorem hasGraphSignature_graphH33b : HasGraphSignature graphH33b false 7 2 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false not_connected_metamourGraph_graphH33b Bool.noConfusion, by decide⟩

theorem hasGraphSignature_graphH33c : HasGraphSignature graphH33c false 7 1 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false not_connected_metamourGraph_graphH33c Bool.noConfusion, by decide⟩

theorem hasGraphSignature_graphH33d : HasGraphSignature graphH33d false 6 1 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false not_connected_metamourGraph_graphH33d Bool.noConfusion, by decide⟩

theorem hasGraphSignature_graphH33e : HasGraphSignature graphH33e false 5 1 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false not_connected_metamourGraph_graphH33e Bool.noConfusion, by decide⟩

theorem hasGraphSignature_graphH7a : HasGraphSignature graphH7a true 9 1 :=
  hasGraphSignature_iff.mpr ⟨iff_of_true connected_metamourGraph_graphH7a rfl, by decide⟩

theorem hasGraphSignature_graphH7b : HasGraphSignature graphH7b true 11 2 :=
  hasGraphSignature_iff.mpr ⟨iff_of_true connected_metamourGraph_graphH7b rfl, by decide⟩

theorem hasGraphSignature_graphH43a : HasGraphSignature graphH43a false 12 2 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false not_connected_metamourGraph_graphH43a Bool.noConfusion, by decide⟩

theorem hasGraphSignature_graphH43b : HasGraphSignature graphH43b false 10 2 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false not_connected_metamourGraph_graphH43b Bool.noConfusion, by decide⟩

theorem hasGraphSignature_graphH43c : HasGraphSignature graphH43c false 10 1 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false not_connected_metamourGraph_graphH43c Bool.noConfusion, by decide⟩

theorem hasGraphSignature_graphH43d : HasGraphSignature graphH43d false 9 1 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false not_connected_metamourGraph_graphH43d Bool.noConfusion, by decide⟩

theorem hasGraphSignature_graphH44a : HasGraphSignature graphH44a false 16 3 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false not_connected_metamourGraph_graphH44a Bool.noConfusion, by decide⟩

theorem hasGraphSignature_graphH44b : HasGraphSignature graphH44b false 15 2 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false not_connected_metamourGraph_graphH44b Bool.noConfusion, by decide⟩

theorem hasGraphSignature_graphH44c : HasGraphSignature graphH44c false 12 1 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false not_connected_metamourGraph_graphH44c Bool.noConfusion, by decide⟩

private lemma not_nonempty_iso_of_card_ne {m k : ℕ} {G : SimpleGraph (Fin m)}
    {H : SimpleGraph (Fin k)} (hne : m ≠ k) : ¬Nonempty (G ≃g H) := by
  rintro ⟨φ⟩
  exact hne (by simpa using card_eq_of_iso φ)

/-- The $8$ unlabeled exceptional $2$-metamour-regular graphs of order $6$. -/
def exceptionalClasses6 : List (UnlabeledGraph 6) :=
  [Quotient.mk (isoSetoid (Fin 6)) graphH6a,
   Quotient.mk (isoSetoid (Fin 6)) graphH6b,
   Quotient.mk (isoSetoid (Fin 6)) graphH6c,
   Quotient.mk (isoSetoid (Fin 6)) graphH33a,
   Quotient.mk (isoSetoid (Fin 6)) graphH33b,
   Quotient.mk (isoSetoid (Fin 6)) graphH33c,
   Quotient.mk (isoSetoid (Fin 6)) graphH33d,
   Quotient.mk (isoSetoid (Fin 6)) graphH33e]

/-- Definitional expansion of `exceptionalClasses6`. -/
theorem exceptionalClasses6_def :
    exceptionalClasses6 =
      [Quotient.mk (isoSetoid (Fin 6)) graphH6a,
       Quotient.mk (isoSetoid (Fin 6)) graphH6b,
       Quotient.mk (isoSetoid (Fin 6)) graphH6c,
       Quotient.mk (isoSetoid (Fin 6)) graphH33a,
       Quotient.mk (isoSetoid (Fin 6)) graphH33b,
       Quotient.mk (isoSetoid (Fin 6)) graphH33c,
       Quotient.mk (isoSetoid (Fin 6)) graphH33d,
       Quotient.mk (isoSetoid (Fin 6)) graphH33e] := by rfl

@[simp] theorem length_exceptionalClasses6 : exceptionalClasses6.length = 8 := by
  rw [exceptionalClasses6_def]; rfl

private lemma map_unlabeledSignature_exceptionalClasses6 :
    exceptionalClasses6.map unlabeledSignature =
      [(true, 6, 1), (true, 7, 1), (true, 8, 2), (false, 8, 2),
       (false, 7, 2), (false, 7, 1), (false, 6, 1), (false, 5, 1)] := by
  simp [exceptionalClasses6_def,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH6a,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH6b,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH6c,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH33a,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH33b,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH33c,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH33d,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH33e]

/-- The $8$ order-$6$ exceptional graphs are pairwise non-isomorphic. -/
theorem nodup_exceptionalClasses6 : exceptionalClasses6.Nodup :=
  List.Nodup.of_map unlabeledSignature
    (map_unlabeledSignature_exceptionalClasses6 ▸ by decide)

/-- Membership in `exceptionalClasses6` characterizes `IsExceptionalTwoMetamourGraph` on
`Fin 6`. -/
theorem mem_exceptionalClasses6_iff {G : SimpleGraph (Fin 6)} :
    Quotient.mk (isoSetoid (Fin 6)) G ∈ exceptionalClasses6 ↔
      IsExceptionalTwoMetamourGraph G := by
  have h8 : ∀ H : SimpleGraph (Fin 8), ¬Nonempty (G ≃g H) := fun _ ↦
    not_nonempty_iso_of_card_ne (by decide)
  have h7 : ∀ H : SimpleGraph (Fin 7), ¬Nonempty (G ≃g H) := fun _ ↦
    not_nonempty_iso_of_card_ne (by decide)
  rw [exceptionalClasses6_def, isExceptionalTwoMetamourGraph_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, UnlabeledGraph.mk_eq_mk_iff,
    h8, h7, false_or]

/-- The $6$ unlabeled exceptional $2$-metamour-regular graphs of order $7$. -/
def exceptionalClasses7 : List (UnlabeledGraph 7) :=
  [Quotient.mk (isoSetoid (Fin 7)) graphH7a,
   Quotient.mk (isoSetoid (Fin 7)) graphH7b,
   Quotient.mk (isoSetoid (Fin 7)) graphH43a,
   Quotient.mk (isoSetoid (Fin 7)) graphH43b,
   Quotient.mk (isoSetoid (Fin 7)) graphH43c,
   Quotient.mk (isoSetoid (Fin 7)) graphH43d]

/-- Definitional expansion of `exceptionalClasses7`. -/
theorem exceptionalClasses7_def :
    exceptionalClasses7 =
      [Quotient.mk (isoSetoid (Fin 7)) graphH7a,
       Quotient.mk (isoSetoid (Fin 7)) graphH7b,
       Quotient.mk (isoSetoid (Fin 7)) graphH43a,
       Quotient.mk (isoSetoid (Fin 7)) graphH43b,
       Quotient.mk (isoSetoid (Fin 7)) graphH43c,
       Quotient.mk (isoSetoid (Fin 7)) graphH43d] := by rfl

@[simp] theorem length_exceptionalClasses7 : exceptionalClasses7.length = 6 := by
  rw [exceptionalClasses7_def]; rfl

private lemma map_unlabeledSignature_exceptionalClasses7 :
    exceptionalClasses7.map unlabeledSignature =
      [(true, 9, 1), (true, 11, 2), (false, 12, 2),
       (false, 10, 2), (false, 10, 1), (false, 9, 1)] := by
  simp [exceptionalClasses7_def,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH7a,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH7b,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH43a,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH43b,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH43c,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH43d]

/-- The $6$ order-$7$ exceptional graphs are pairwise non-isomorphic. -/
theorem nodup_exceptionalClasses7 : exceptionalClasses7.Nodup :=
  List.Nodup.of_map unlabeledSignature
    (map_unlabeledSignature_exceptionalClasses7 ▸ by decide)

/-- Membership in `exceptionalClasses7` characterizes `IsExceptionalTwoMetamourGraph` on
`Fin 7`. -/
theorem mem_exceptionalClasses7_iff {G : SimpleGraph (Fin 7)} :
    Quotient.mk (isoSetoid (Fin 7)) G ∈ exceptionalClasses7 ↔
      IsExceptionalTwoMetamourGraph G := by
  have h8 : ∀ H : SimpleGraph (Fin 8), ¬Nonempty (G ≃g H) := fun _ ↦
    not_nonempty_iso_of_card_ne (by decide)
  have h6 : ∀ H : SimpleGraph (Fin 6), ¬Nonempty (G ≃g H) := fun _ ↦
    not_nonempty_iso_of_card_ne (by decide)
  rw [exceptionalClasses7_def, isExceptionalTwoMetamourGraph_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, UnlabeledGraph.mk_eq_mk_iff,
    h8, h6, false_or]

/-- The $3$ unlabeled exceptional $2$-metamour-regular graphs of order $8$. -/
def exceptionalClasses8 : List (UnlabeledGraph 8) :=
  [Quotient.mk (isoSetoid (Fin 8)) graphH44a,
   Quotient.mk (isoSetoid (Fin 8)) graphH44b,
   Quotient.mk (isoSetoid (Fin 8)) graphH44c]

/-- Definitional expansion of `exceptionalClasses8`. -/
theorem exceptionalClasses8_def :
    exceptionalClasses8 =
      [Quotient.mk (isoSetoid (Fin 8)) graphH44a,
       Quotient.mk (isoSetoid (Fin 8)) graphH44b,
       Quotient.mk (isoSetoid (Fin 8)) graphH44c] := by rfl

@[simp] theorem length_exceptionalClasses8 : exceptionalClasses8.length = 3 := by
  rw [exceptionalClasses8_def]; rfl

private lemma map_unlabeledSignature_exceptionalClasses8 :
    exceptionalClasses8.map unlabeledSignature =
      [(false, 16, 3), (false, 15, 2), (false, 12, 1)] := by
  simp [exceptionalClasses8_def,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH44a,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH44b,
    unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_graphH44c]

/-- The $3$ order-$8$ exceptional graphs are pairwise non-isomorphic. -/
theorem nodup_exceptionalClasses8 : exceptionalClasses8.Nodup :=
  List.Nodup.of_map unlabeledSignature
    (map_unlabeledSignature_exceptionalClasses8 ▸ by decide)

/-- Membership in `exceptionalClasses8` characterizes `IsExceptionalTwoMetamourGraph` on
`Fin 8`. -/
theorem mem_exceptionalClasses8_iff {G : SimpleGraph (Fin 8)} :
    Quotient.mk (isoSetoid (Fin 8)) G ∈ exceptionalClasses8 ↔
      IsExceptionalTwoMetamourGraph G := by
  have h7 : ∀ H : SimpleGraph (Fin 7), ¬Nonempty (G ≃g H) := fun _ ↦
    not_nonempty_iso_of_card_ne (by decide)
  have h6 : ∀ H : SimpleGraph (Fin 6), ¬Nonempty (G ≃g H) := fun _ ↦
    not_nonempty_iso_of_card_ne (by decide)
  rw [exceptionalClasses8_def, isExceptionalTwoMetamourGraph_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, UnlabeledGraph.mk_eq_mk_iff, h7, h6]

private lemma hasGraphSignature_cycleGraph_six : HasGraphSignature (cycleGraph 6) false 6 2 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false (not_connected_of_cut {0, 2, 4} 0 1 (by decide)) Bool.noConfusion, by decide⟩

private lemma hasGraphSignature_cycleGraph_seven : HasGraphSignature (cycleGraph 7) true 7 2 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_true (connected_of_reachStep (by decide)) rfl, by decide⟩

private lemma hasGraphSignature_cycleGraph_eight : HasGraphSignature (cycleGraph 8) false 8 2 :=
  hasGraphSignature_iff.mpr
    ⟨iff_of_false (not_connected_of_cut {0, 2, 4, 6} 0 1 (by decide)) Bool.noConfusion, by decide⟩

/-- No cycle graph `cycleGraph n` is an exceptional $2$-metamour-regular graph. -/
@[simp] theorem not_isExceptionalTwoMetamourGraph_cycleGraph (n : ℕ) :
    ¬IsExceptionalTwoMetamourGraph (cycleGraph n) := by
  intro hG
  have hcard := hG.card_mem
  simp only [Fintype.card_fin] at hcard
  rcases hcard with rfl | rfl | rfl
  · have hsig : unlabeledSignature (Quotient.mk (isoSetoid (Fin 6)) (cycleGraph 6)) ∈
        exceptionalClasses6.map unlabeledSignature :=
      List.mem_map_of_mem (mem_exceptionalClasses6_iff.mpr hG)
    rw [unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_cycleGraph_six,
      map_unlabeledSignature_exceptionalClasses6] at hsig
    exact (by decide : (false, 6, 2) ∉
      [(true, 6, 1), (true, 7, 1), (true, 8, 2), (false, 8, 2),
       (false, 7, 2), (false, 7, 1), (false, 6, 1), (false, 5, 1)]) hsig
  · have hsig : unlabeledSignature (Quotient.mk (isoSetoid (Fin 7)) (cycleGraph 7)) ∈
        exceptionalClasses7.map unlabeledSignature :=
      List.mem_map_of_mem (mem_exceptionalClasses7_iff.mpr hG)
    rw [unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_cycleGraph_seven,
      map_unlabeledSignature_exceptionalClasses7] at hsig
    exact (by decide : (true, 7, 2) ∉
      [(true, 9, 1), (true, 11, 2), (false, 12, 2),
       (false, 10, 2), (false, 10, 1), (false, 9, 1)]) hsig
  · have hsig : unlabeledSignature (Quotient.mk (isoSetoid (Fin 8)) (cycleGraph 8)) ∈
        exceptionalClasses8.map unlabeledSignature :=
      List.mem_map_of_mem (mem_exceptionalClasses8_iff.mpr hG)
    rw [unlabeledSignature_mk_of_hasGraphSignature hasGraphSignature_cycleGraph_eight,
      map_unlabeledSignature_exceptionalClasses8] at hsig
    exact (by decide : (false, 8, 2) ∉ [(false, 16, 3), (false, 15, 2), (false, 12, 1)]) hsig

end Papers.arxiv_2005_14121
