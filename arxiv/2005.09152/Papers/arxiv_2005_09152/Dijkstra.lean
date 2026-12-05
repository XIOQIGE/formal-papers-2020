module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Amirhossein Taghvaei, Tryphon T.
   Georgiou, "Lasso formulation of the shortest path problem", arXiv:2005.09152v1 (2020-05-18),
   https://arxiv.org/abs/2005.09152. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Papers.arxiv_2005_09152.TreePseudoinverse

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dijkstra's Algorithm and Shortest-Path Tree Machinery

This module formalizes Dijkstra's shortest-path algorithm and the shortest-path tree
characterization, extension, merging, frontier minimization, and subpath uniqueness results for
Dong, Taghvaei, and Georgiou (*Lasso formulation of the shortest path problem*,
`arXiv:2005.09152v1`), stated on canonical `SimpleGraph`, `SimpleGraph.IsPosEdgeWeight`,
`SimpleGraph.weightedDist`, and `SimpleGraph.IsTree` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_09152.dijkstraInit`, `dijkstraPickMin`, `dijkstraRelax`, `dijkstraStep`,
  `dijkstraSeq`, `dijkstraVisited`, `dijkstraDist`, `dijkstraQueue`: functional specification of
  Dijkstra's algorithm via `(visited, dist)` pairs in `Finset V × (V → WithTop ℝ)`.
* `Papers.arxiv_2005_09152.dijkstraVisited_card`, `dijkstraVisited_mono`,
  `dijkstraDist_eq_weightedDist_of_mem`, `dijkstraDist_ge_weightedDist`,
  `dijkstraDist_le_of_adj_mem`, `dijkstraVisited_prefix_order`, `dijkstra_terminates_correct`:
  invariants, nondecreasing shortest-path prefix ordering, and finite termination correctness of
  Dijkstra's algorithm.
* `Papers.arxiv_2005_09152.IsShortestPathTree`, `isShortestPathTree_singleton`,
  `isShortestPathTree_extend_one`, `isShortestPathTree_extend_batch`,
  `isShortestPathTree_merge_edge`: rooted shortest-path tree predicate on active edge sets and
  single-edge, batch, and two-tree bridge extension theorems.
* `Papers.arxiv_2005_09152.frontier_min_eq_outside_min`,
  `unique_shortestPath_subpath_mem_tree`: frontier minimizer characterization and uniqueness of
  shortest paths inside a shortest-path tree under `HasUniqueShortestPaths`.

## Source correspondence

* Section 2.3 (`main-ArXiv.tex:499-544`, Algorithm 1): Dijkstra's algorithm, tentative distances,
  visited vertex set, queue, and iterative construction of the rooted shortest-path tree.
* Section 5 (`main-ArXiv.tex:950-1175`): shortest-path tree invariants, cycle-free frontier
  additions under Assumption A1, and two-tree merging along a connecting edge.
-/

public section

namespace Papers.arxiv_2005_09152

open Matrix SimpleGraph

private lemma posEdgeWeight_nonneg {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y :=
  fun _ _ h ↦ hw.nonneg h

private lemma posEdgeWeight_pos {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) : ∀ ⦃x y : V⦄, G.Adj x y → 0 < w x y :=
  fun _ _ h ↦ hw.pos h

private lemma walk_exists_frontier_decomp {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {a b : V} (q : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, ∃ (hxy : G.Adj x y) (q₁ : G.Walk a x) (q₂ : G.Walk y b),
      q = q₁.append (Walk.cons hxy q₂) := by
  induction q with
  | nil => exact absurd ha hb
  | cons hac q' ih =>
    rename_i a' c b'
    by_cases hc : c ∈ S
    · obtain ⟨x, hx, y, hy, hxy, q₁, q₂, rfl⟩ := ih hc hb
      exact ⟨x, hx, y, hy, hxy, Walk.cons hac q₁, q₂, rfl⟩
    · exact ⟨a', ha, c, hc, hac, Walk.nil, q', rfl⟩

section DijkstraAlgorithm

variable {V : Type*}

/-- Initial visited vertex set and tentative distance array `(∅, dist⁽⁰⁾)` of Dijkstra's
algorithm from source `s`, setting `dist⁽⁰⁾ s = 0` and `dist⁽⁰⁾ v = ⊤` for `v ≠ s`. -/
noncomputable def dijkstraInit (s : V) : Finset V × (V → WithTop ℝ) :=
  (∅, by classical exact fun v ↦ if v = s then 0 else ⊤)

/-- The initial visited set of Dijkstra's algorithm is empty. -/
@[simp]
lemma dijkstraInit_fst (s : V) : (dijkstraInit s).1 = ∅ := by rfl

/-- Definitional formula for the initial tentative distance array of Dijkstra's algorithm. -/
lemma dijkstraInit_snd_def [DecidableEq V] (s : V) :
    (dijkstraInit s).2 = fun v ↦ if v = s then 0 else ⊤ := by
  ext v; unfold dijkstraInit; dsimp; split_ifs <;> rfl

/-- Evaluation of the initial tentative distance array of Dijkstra's algorithm. -/
lemma dijkstraInit_snd [DecidableEq V] (s v : V) :
    (dijkstraInit s).2 v = if v = s then 0 else ⊤ := by
  rw [dijkstraInit_snd_def]

/-- The initial tentative distance at the source vertex `s` is `0`. -/
@[simp]
lemma dijkstraInit_snd_self (s : V) : (dijkstraInit s).2 s = 0 := by
  classical simp [dijkstraInit_snd]

/-- The initial tentative distance at any vertex `v ≠ s` is `⊤`. -/
lemma dijkstraInit_snd_of_ne {s v : V} (hv : v ≠ s) : (dijkstraInit s).2 v = ⊤ := by
  classical simp [dijkstraInit_snd, hv]

/-- Minimum-distance vertex selection from the unvisited queue `V \ S`: returns `some u` for an
unvisited vertex `u ∉ S` minimizing `d u` when `V \ S` is nonempty, and `none` otherwise. -/
noncomputable def dijkstraPickMin [Fintype V] (S : Finset V) (d : V → WithTop ℝ) : Option V := by
  classical
  exact if h : ({v : V | v ∉ S} : Set V).Nonempty then
    some (Set.exists_min_image {v : V | v ∉ S} d (Set.toFinite _) h).choose
  else none

/-- `dijkstraPickMin S d` returns `none` if and only if `S = Finset.univ`. -/
lemma dijkstraPickMin_eq_none_iff_eq_univ [Fintype V] {S : Finset V} {d : V → WithTop ℝ} :
    dijkstraPickMin S d = none ↔ S = Finset.univ := by
  unfold dijkstraPickMin
  dsimp
  split_ifs with h
  · simp only [false_iff]
    rintro rfl
    obtain ⟨v, hv⟩ := h
    exact hv (Finset.mem_univ v)
  · simp only [true_iff]
    refine Finset.eq_univ_of_forall fun v ↦ ?_
    by_contra hv
    exact h ⟨v, hv⟩

/-- `dijkstraPickMin S d` returns `none` if and only if `Finset.univ \ S` is empty. -/
lemma dijkstraPickMin_eq_none_iff [Fintype V] [DecidableEq V] {S : Finset V}
    {d : V → WithTop ℝ} :
    dijkstraPickMin S d = none ↔ Finset.univ \ S = ∅ := by
  rw [dijkstraPickMin_eq_none_iff_eq_univ, Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h ↦ h ▸ Finset.Subset.rfl,
    fun h ↦ Finset.eq_univ_of_forall fun v ↦ h (Finset.mem_univ v)⟩

/-- `dijkstraPickMin S d` returns `some u` for some vertex `u` if and only if the unvisited set
`Finset.univ \ S` is nonempty. -/
lemma dijkstraPickMin_eq_some_iff [Fintype V] [DecidableEq V] {S : Finset V}
    {d : V → WithTop ℝ} :
    (∃ u, dijkstraPickMin S d = some u) ↔ (Finset.univ \ S).Nonempty := by
  rw [← Option.ne_none_iff_exists', ne_eq, dijkstraPickMin_eq_none_iff,
    Finset.nonempty_iff_ne_empty]

/-- Any vertex `u` selected by `dijkstraPickMin S d` does not belong to `S`. -/
lemma dijkstraPickMin_notMem [Fintype V] {S : Finset V} {d : V → WithTop ℝ} {u : V}
    (h : dijkstraPickMin S d = some u) : u ∉ S := by
  unfold dijkstraPickMin at h; dsimp at h; split_ifs at h with hne
  injection h with hu; rw [← hu]
  exact (Set.exists_min_image {v : V | v ∉ S} d (Set.toFinite _) hne).choose_spec.1

/-- Any vertex `u` selected by `dijkstraPickMin S d` belongs to `Finset.univ \ S`. -/
lemma dijkstraPickMin_mem [Fintype V] [DecidableEq V] {S : Finset V} {d : V → WithTop ℝ}
    {u : V} (h : dijkstraPickMin S d = some u) : u ∈ Finset.univ \ S :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, dijkstraPickMin_notMem h⟩

/-- Any vertex `u` selected by `dijkstraPickMin S d` minimizes `d` over vertices outside `S`. -/
lemma dijkstraPickMin_le_of_notMem [Fintype V] {S : Finset V} {d : V → WithTop ℝ} {u : V}
    (h : dijkstraPickMin S d = some u) {v : V} (hv : v ∉ S) : d u ≤ d v := by
  unfold dijkstraPickMin at h; dsimp at h; split_ifs at h with hne
  injection h with hu; rw [← hu]
  exact (Set.exists_min_image {v : V | v ∉ S} d (Set.toFinite _) hne).choose_spec.2 v hv

/-- Any vertex `u` selected by `dijkstraPickMin S d` minimizes `d` over `Finset.univ \ S`. -/
lemma dijkstraPickMin_le [Fintype V] [DecidableEq V] {S : Finset V} {d : V → WithTop ℝ}
    {u : V} (h : dijkstraPickMin S d = some u) {v : V} (hv : v ∈ Finset.univ \ S) :
    d u ≤ d v :=
  dijkstraPickMin_le_of_notMem h (Finset.mem_sdiff.mp hv).2

/-- Edge relaxation step of Dijkstra's algorithm from pivot vertex `u`, updating `d v` to
`min (d v) (d u + w u v)` for every neighbor `v` of `u`. -/
noncomputable def dijkstraRelax (G : SimpleGraph V) (w : V → V → ℝ) (u : V)
    (d : V → WithTop ℝ) : V → WithTop ℝ := by
  classical
  exact fun v ↦ if G.Adj u v then min (d v) (d u + (w u v : WithTop ℝ)) else d v

/-- Definitional formula for `dijkstraRelax`. -/
lemma dijkstraRelax_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (u : V)
    (d : V → WithTop ℝ) :
    dijkstraRelax G w u d =
      fun v ↦ if G.Adj u v then min (d v) (d u + (w u v : WithTop ℝ)) else d v := by
  ext v; unfold dijkstraRelax; split_ifs <;> rfl

/-- Evaluation of `dijkstraRelax` at vertex `v`. -/
@[simp]
lemma dijkstraRelax_apply (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (u : V)
    (d : V → WithTop ℝ) (v : V) :
    dijkstraRelax G w u d v =
      if G.Adj u v then min (d v) (d u + (w u v : WithTop ℝ)) else d v := by
  rw [dijkstraRelax_def]

/-- Evaluation of `dijkstraRelax` at an adjacent vertex `v`. -/
lemma dijkstraRelax_apply_of_adj {G : SimpleGraph V} {w : V → V → ℝ} {u v : V} (h : G.Adj u v)
    (d : V → WithTop ℝ) :
    dijkstraRelax G w u d v = min (d v) (d u + (w u v : WithTop ℝ)) := by
  classical simp [dijkstraRelax_apply, h]

/-- Evaluation of `dijkstraRelax` at a non-adjacent vertex `v`. -/
lemma dijkstraRelax_apply_of_not_adj {G : SimpleGraph V} {w : V → V → ℝ} {u v : V}
    (h : ¬ G.Adj u v) (d : V → WithTop ℝ) :
    dijkstraRelax G w u d v = d v := by
  classical simp [dijkstraRelax_apply, h]

/-- Relaxation never increases tentative distances. -/
lemma dijkstraRelax_le (G : SimpleGraph V) (w : V → V → ℝ) (u : V) (d : V → WithTop ℝ) (v : V) :
    dijkstraRelax G w u d v ≤ d v := by
  classical rw [dijkstraRelax_apply]; split_ifs; exacts [min_le_left _ _, le_rfl]

/-- Single iteration of Dijkstra's algorithm on a `(visited, dist)` pair, inserting the chosen
minimum-distance unvisited vertex `u` and relaxing edges incident to `u`. -/
noncomputable def dijkstraStep [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (p : Finset V × (V → WithTop ℝ)) : Finset V × (V → WithTop ℝ) := by
  classical
  exact match dijkstraPickMin p.1 p.2 with
    | none => p
    | some u => (insert u p.1, dijkstraRelax G w u p.2)

/-- Definitional formula for `dijkstraStep`. -/
lemma dijkstraStep_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    (p : Finset V × (V → WithTop ℝ)) :
    dijkstraStep G w p =
      match dijkstraPickMin p.1 p.2 with
      | none => p
      | some u => (insert u p.1, dijkstraRelax G w u p.2) := by
  unfold dijkstraStep
  cases dijkstraPickMin p.1 p.2 with
  | none => rfl
  | some u => refine Prod.ext ?_ rfl; ext x; simp [Finset.mem_insert]

/-- `dijkstraStep` fixes `p` when no unvisited vertices remain. -/
lemma dijkstraStep_of_none [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    {p : Finset V × (V → WithTop ℝ)} (h : dijkstraPickMin p.1 p.2 = none) :
    dijkstraStep G w p = p := by
  classical rw [dijkstraStep_def, h]

/-- `dijkstraStep` inserts `u` and relaxes from `u` when `dijkstraPickMin` returns `some u`. -/
lemma dijkstraStep_of_some [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    {p : Finset V × (V → WithTop ℝ)} {u : V} (h : dijkstraPickMin p.1 p.2 = some u) :
    dijkstraStep G w p = (insert u p.1, dijkstraRelax G w u p.2) := by
  rw [dijkstraStep_def, h]

/-- Iterates of Dijkstra's algorithm starting from `dijkstraInit s`. -/
noncomputable def dijkstraSeq [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V) :
    ℕ → Finset V × (V → WithTop ℝ)
  | 0 => dijkstraInit s
  | k + 1 => dijkstraStep G w (dijkstraSeq G w s k)

/-- Initial iterate of `dijkstraSeq`. -/
@[simp]
lemma dijkstraSeq_zero [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V) :
    dijkstraSeq G w s 0 = dijkstraInit s := by rfl

/-- Successor step of `dijkstraSeq`. -/
@[simp]
lemma dijkstraSeq_succ [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V) (k : ℕ) :
    dijkstraSeq G w s (k + 1) = dijkstraStep G w (dijkstraSeq G w s k) := by rfl

/-- Visited vertex set after `k` steps of Dijkstra's algorithm from source `s`. -/
noncomputable def dijkstraVisited [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V)
    (k : ℕ) : Finset V :=
  (dijkstraSeq G w s k).1

/-- Definitional formula for `dijkstraVisited`. -/
lemma dijkstraVisited_def [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V) (k : ℕ) :
    dijkstraVisited G w s k = (dijkstraSeq G w s k).1 := by rfl

/-- The visited set at iteration `0` is empty. -/
@[simp]
lemma dijkstraVisited_zero [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V) :
    dijkstraVisited G w s 0 = ∅ := by rfl

/-- Tentative distance array after `k` steps of Dijkstra's algorithm from source `s`. -/
noncomputable def dijkstraDist [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V)
    (k : ℕ) : V → WithTop ℝ :=
  (dijkstraSeq G w s k).2

/-- Definitional formula for `dijkstraDist`. -/
lemma dijkstraDist_def [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V) (k : ℕ) :
    dijkstraDist G w s k = (dijkstraSeq G w s k).2 := by rfl

/-- Initial tentative distance array at iteration `0`. -/
@[simp]
lemma dijkstraDist_zero [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V) :
    dijkstraDist G w s 0 = (dijkstraInit s).2 := by rfl

/-- Unvisited vertex queue `V \ S` after `k` steps of Dijkstra's algorithm from source `s`. -/
noncomputable def dijkstraQueue [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V)
    (k : ℕ) : Finset V := by
  classical exact Finset.univ \ dijkstraVisited G w s k

/-- Definitional formula for `dijkstraQueue`. -/
lemma dijkstraQueue_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V)
    (k : ℕ) :
    dijkstraQueue G w s k = Finset.univ \ dijkstraVisited G w s k := by
  ext v; unfold dijkstraQueue; simp

/-- Membership in `dijkstraQueue` is equivalent to non-membership in `dijkstraVisited`. -/
@[simp]
lemma mem_dijkstraQueue_iff [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V) (k : ℕ)
    (v : V) :
    v ∈ dijkstraQueue G w s k ↔ v ∉ dijkstraVisited G w s k := by
  classical rw [dijkstraQueue_def, Finset.mem_sdiff]; simp

/-- The visited vertex sets of Dijkstra's algorithm form a monotone sequence under inclusion. -/
theorem dijkstraVisited_mono [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V) :
    Monotone (dijkstraVisited G w s) := by
  classical
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [dijkstraVisited_def, dijkstraVisited_def, dijkstraSeq_succ]
  cases h : dijkstraPickMin (dijkstraSeq G w s k).1 (dijkstraSeq G w s k).2 with
  | none => rw [dijkstraStep_of_none G w h]
  | some u => rw [dijkstraStep_of_some G w h]; exact Finset.subset_insert u _

/-- After `k` iterations, Dijkstra's algorithm has visited exactly `min k (Fintype.card V)`
vertices. -/
theorem dijkstraVisited_card [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (s : V) (k : ℕ) :
    (dijkstraVisited G w s k).card = min k (Fintype.card V) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dijkstraVisited_def, dijkstraSeq_succ]
    by_cases hk : k < Fintype.card V
    · have hcard_k : (dijkstraSeq G w s k).1.card = k := by
        rw [← dijkstraVisited_def, ih, Nat.min_eq_left (Nat.le_of_lt hk)]
      have hne_univ : (dijkstraSeq G w s k).1 ≠ Finset.univ := by
        intro heq; rw [heq, Finset.card_univ] at hcard_k; omega
      have hne : (Finset.univ \ (dijkstraSeq G w s k).1).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
        intro hsub; exact hne_univ (Finset.eq_univ_of_forall fun v ↦ hsub (Finset.mem_univ v))
      obtain ⟨u, hu⟩ := dijkstraPickMin_eq_some_iff (d := (dijkstraSeq G w s k).2).mpr hne
      rw [dijkstraStep_of_some G w hu, Finset.card_insert_of_notMem (dijkstraPickMin_notMem hu),
        hcard_k, Nat.min_eq_left hk]
    · have hle : Fintype.card V ≤ k := Nat.le_of_not_lt hk
      have hcard_k : (dijkstraSeq G w s k).1.card = Fintype.card V := by
        rw [← dijkstraVisited_def, ih, Nat.min_eq_right hle]
      have huniv : (dijkstraSeq G w s k).1 = Finset.univ := Finset.eq_univ_of_card _ hcard_k
      have hnone : dijkstraPickMin (dijkstraSeq G w s k).1 (dijkstraSeq G w s k).2 = none :=
        dijkstraPickMin_eq_none_iff_eq_univ.mpr huniv
      rw [dijkstraStep_of_none G w hnone, hcard_k, Nat.min_eq_right (Nat.le_succ_of_le hle)]

/-- At every iteration, Dijkstra's tentative distance upper-bounds the true graph distance. -/
theorem dijkstraDist_ge_weightedDist [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (s : V) (k : ℕ) (v : V) :
    (G.weightedDist w s v : WithTop ℝ) ≤ dijkstraDist G w s k v := by
  classical
  have hwn := posEdgeWeight_nonneg hw
  induction k generalizing v with
  | zero =>
    by_cases hvs : v = s
    · rw [hvs]; simp [G.weightedDist_self hwn s]
    · simp [dijkstraInit_snd_of_ne hvs]
  | succ k ih =>
    rw [dijkstraDist_def, dijkstraSeq_succ]
    cases h : dijkstraPickMin (dijkstraSeq G w s k).1 (dijkstraSeq G w s k).2 with
    | none => rw [dijkstraStep_of_none G w h]; exact ih v
    | some u =>
      rw [dijkstraStep_of_some G w h]; dsimp; rw [dijkstraRelax_apply]
      split_ifs with hadj
      · refine le_min (ih v) ?_
        have ihu := ih u; rw [dijkstraDist_def] at ihu
        cases hdu : (dijkstraSeq G w s k).2 u with
        | top => simp
        | coe r =>
          rw [hdu] at ihu
          have hle_r : G.weightedDist w s u ≤ r := WithTop.coe_le_coe.mp ihu
          rw [← WithTop.coe_add]
          refine WithTop.coe_le_coe.mpr ?_
          have htri := G.weightedDist_triangle hG hwn s u v
          have hadj_le := G.weightedDist_adj_le hwn hadj
          linarith
      · exact ih v

private theorem dijkstra_invariant [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (s : V) (k : ℕ) :
    ((dijkstraVisited G w s k).Nonempty → s ∈ dijkstraVisited G w s k) ∧
    (∀ v ∈ dijkstraVisited G w s k,
      dijkstraDist G w s k v = (G.weightedDist w s v : WithTop ℝ)) ∧
    (∀ u ∈ dijkstraVisited G w s k, ∀ v : V, G.Adj u v →
      dijkstraDist G w s k v ≤ ((G.weightedDist w s u + w u v : ℝ) : WithTop ℝ)) ∧
    (∀ u ∈ dijkstraVisited G w s k, ∀ v ∉ dijkstraVisited G w s k,
      G.weightedDist w s u ≤ G.weightedDist w s v) := by
  classical
  have hwn := posEdgeWeight_nonneg hw
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ih_src, ih_eq, ih_adj, ih_pref⟩
    have hstep_eq : dijkstraSeq G w s (k + 1) = dijkstraStep G w (dijkstraSeq G w s k) := rfl
    cases hpick : dijkstraPickMin (dijkstraSeq G w s k).1 (dijkstraSeq G w s k).2 with
    | none =>
      have hvis : dijkstraVisited G w s (k + 1) = dijkstraVisited G w s k := by
        rw [dijkstraVisited_def, hstep_eq, dijkstraStep_of_none G w hpick, ← dijkstraVisited_def]
      have hdist : dijkstraDist G w s (k + 1) = dijkstraDist G w s k := by
        rw [dijkstraDist_def, hstep_eq, dijkstraStep_of_none G w hpick, ← dijkstraDist_def]
      rw [hvis, hdist]
      exact ⟨ih_src, ih_eq, ih_adj, ih_pref⟩
    | some u =>
      have hvis : dijkstraVisited G w s (k + 1) = insert u (dijkstraVisited G w s k) := by
        rw [dijkstraVisited_def, hstep_eq, dijkstraStep_of_some G w hpick, ← dijkstraVisited_def]
      have hdist : dijkstraDist G w s (k + 1) = dijkstraRelax G w u (dijkstraDist G w s k) := by
        rw [dijkstraDist_def, hstep_eq, dijkstraStep_of_some G w hpick, ← dijkstraDist_def]
      have hu_notMem : u ∉ dijkstraVisited G w s k := dijkstraPickMin_notMem hpick
      have hu_min : ∀ z ∉ dijkstraVisited G w s k,
          dijkstraDist G w s k u ≤ dijkstraDist G w s k z :=
        fun z hz ↦ dijkstraPickMin_le_of_notMem hpick hz
      by_cases hemp : dijkstraVisited G w s k = ∅
      · have hk0 : k = 0 := by
          by_contra hk_ne
          have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
          have hc := dijkstraVisited_card G w s k
          rw [hemp, Finset.card_empty] at hc; omega
        subst hk0
        have hus : u = s := by
          by_contra hne
          have hle := hu_min s (by simp)
          simp only [dijkstraDist_zero, dijkstraInit_snd_of_ne hne, dijkstraInit_snd_self,
            top_le_iff] at hle
          exact WithTop.zero_ne_top hle
        rw [hus] at hvis hdist
        rw [hvis, hemp, hdist]
        refine ⟨fun _ ↦ Finset.mem_singleton_self s, ?_, ?_, ?_⟩
        · intro v hv
          have hvs : v = s := by simpa using hv
          rw [hvs, dijkstraRelax_apply_of_not_adj (G.loopless.irrefl s)]
          simp [G.weightedDist_self hwn s]
        · intro x hx v hadj
          have hxs : x = s := by simpa using hx
          subst hxs
          rw [dijkstraRelax_apply_of_adj hadj]
          refine le_trans (min_le_right _ _) ?_
          simp [G.weightedDist_self hwn x]
        · intro x hx v _
          have hxs : x = s := by simpa using hx
          rw [hxs, G.weightedDist_self hwn s]
          exact G.weightedDist_nonneg hwn s v
      · have hne : (dijkstraVisited G w s k).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        have hs_mem : s ∈ dijkstraVisited G w s k := ih_src hne
        have hcross : ∀ z ∉ dijkstraVisited G w s k,
            dijkstraDist G w s k u ≤ (G.weightedDist w s z : WithTop ℝ) := by
          intro z hz
          obtain ⟨p, _, hpw⟩ := exists_shortestPath_finite hG hw s z
          obtain ⟨x, hx, y, hy, hxy, p₁, p₂, rfl⟩ := walk_exists_frontier_decomp p hs_mem hz
          have hdu_y : dijkstraDist G w s k u ≤ dijkstraDist G w s k y := hu_min y hy
          have hdy_bound : dijkstraDist G w s k y ≤
              ((G.weightedDist w s x + w x y : ℝ) : WithTop ℝ) := ih_adj x hx y hxy
          have hreal : G.weightedDist w s x + w x y ≤ G.weightedDist w s z := by
            have h1 : G.weightedDist w s x ≤ p₁.weight w := G.weightedDist_le_weight hwn p₁
            have h2 : 0 ≤ p₂.weight w := Walk.weight_nonneg hwn p₂
            rw [Walk.weight_append, Walk.weight_cons] at hpw; linarith
          exact le_trans hdu_y (le_trans hdy_bound (WithTop.coe_le_coe.mpr hreal))
        have hdu_eq : dijkstraDist G w s k u = (G.weightedDist w s u : WithTop ℝ) :=
          le_antisymm (hcross u hu_notMem) (dijkstraDist_ge_weightedDist hG hw s k u)
        rw [hvis]
        refine ⟨fun _ ↦ Finset.mem_insert_of_mem hs_mem, ?_, ?_, ?_⟩
        · intro v hv
          refine le_antisymm ?_ (dijkstraDist_ge_weightedDist hG hw s (k + 1) v)
          rw [hdist]
          refine le_trans (dijkstraRelax_le G w u (dijkstraDist G w s k) v) ?_
          rcases Finset.mem_insert.mp hv with rfl | hv_old
          · exact le_of_eq hdu_eq
          · exact le_of_eq (ih_eq v hv_old)
        · intro x hx v hadj
          rw [hdist]
          rcases Finset.mem_insert.mp hx with rfl | hx_old
          · rw [dijkstraRelax_apply_of_adj hadj]
            refine le_trans (min_le_right _ _) ?_
            rw [hdu_eq, ← WithTop.coe_add]
          · exact le_trans (dijkstraRelax_le G w u (dijkstraDist G w s k) v)
              (ih_adj x hx_old v hadj)
        · intro x hx z hz
          have hz_not : z ∉ dijkstraVisited G w s k := fun h ↦ hz (Finset.mem_insert_of_mem h)
          rcases Finset.mem_insert.mp hx with rfl | hx_old
          · exact WithTop.coe_le_coe.mp (hdu_eq ▸ hcross z hz_not)
          · exact ih_pref x hx_old z hz_not

/-- For every visited vertex `v ∈ dijkstraVisited G w s k`, Dijkstra's tentative distance equals
the exact shortest-path distance `G.weightedDist w s v`. -/
theorem dijkstraDist_eq_weightedDist_of_mem [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s v : V} {k : ℕ}
    (hv : v ∈ dijkstraVisited G w s k) :
    dijkstraDist G w s k v = (G.weightedDist w s v : WithTop ℝ) :=
  (dijkstra_invariant hG hw s k).2.1 v hv

/-- Every neighbor `v` of a visited vertex `u ∈ dijkstraVisited G w s k` has tentative distance
at most `G.weightedDist w s u + w u v`. -/
theorem dijkstraDist_le_of_adj_mem [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s u v : V} {k : ℕ}
    (hu : u ∈ dijkstraVisited G w s k) (hadj : G.Adj u v) :
    dijkstraDist G w s k v ≤ ((G.weightedDist w s u + w u v : ℝ) : WithTop ℝ) :=
  (dijkstra_invariant hG hw s k).2.2.1 u hu v hadj

/-- Dijkstra's algorithm visits vertices in nondecreasing order of true shortest-path distance
from `s`: every visited vertex is at least as close to `s` as every unvisited vertex. -/
theorem dijkstraVisited_prefix_order [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s u v : V} {k : ℕ}
    (hu : u ∈ dijkstraVisited G w s k) (hv : v ∉ dijkstraVisited G w s k) :
    G.weightedDist w s u ≤ G.weightedDist w s v :=
  (dijkstra_invariant hG hw s k).2.2.2 u hu v hv

/-- Dijkstra's algorithm visits any target vertex `t` within `Fintype.card V` steps and computes
its exact shortest-path distance `G.weightedDist w s t`. -/
theorem dijkstra_terminates_correct [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (s t : V) :
    ∃ k ≤ Fintype.card V,
      t ∈ dijkstraVisited G w s k ∧
        dijkstraDist G w s k t = (G.weightedDist w s t : WithTop ℝ) := by
  refine ⟨Fintype.card V, le_rfl, ?_⟩
  have hcard : (dijkstraVisited G w s (Fintype.card V)).card = Fintype.card V := by
    rw [dijkstraVisited_card, min_self]
  have ht : t ∈ dijkstraVisited G w s (Fintype.card V) := by
    rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ t
  exact ⟨ht, dijkstraDist_eq_weightedDist_of_mem hG hw ht⟩

end DijkstraAlgorithm

section ShortestPathTree

variable {V : Type*}

private abbrev inducedValHom (G : SimpleGraph V) (S : Finset V) (A : Finset G.edgeSet) :
    ((activeEdgeGraph G A).induce (S : Set V)) →g G where
  toFun := Subtype.val
  map_rel' h := activeEdgeGraph_le G A h

private lemma isPath_iff_nodup {W : Type*} {H : SimpleGraph W} {a b : W} {p : H.Walk a b} :
    p.IsPath ↔ p.support.Nodup := by
  rw [Walk.isPath_def]

private lemma isPath_loop_eq_nil {W : Type*} {H : SimpleGraph W} {a : W} {p : H.Walk a a}
    (hp : p.IsPath) : p = Walk.nil := by
  cases p with
  | nil => rfl
  | cons _ q =>
    rw [Walk.cons_isPath_iff] at hp
    exact absurd (Walk.end_mem_support q) hp.2

private lemma walk_map_reverse {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (f : G₁ →g G₂) {a b : W₁} (p : G₁.Walk a b) :
    p.reverse.map f = (p.map f).reverse := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    rw [Walk.reverse_cons, Walk.map_cons, Walk.reverse_cons, Walk.map_append, ih, Walk.map_cons,
      Walk.map_nil]

private lemma inducedActiveHom_eq_val_of_adj [Finite V] {G : SimpleGraph V}
    {S : Finset V} {A : Finset G.edgeSet} (hA : ∀ e ∈ A, ∀ v, v ∈ e.1 → v ∈ S)
    (hT : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)
    {x y : (S : Set V)} (hadj : ((activeEdgeGraph G A).induce (S : Set V)).Adj x y) :
    inducedActiveHom G S A x = x.1 ∧ inducedActiveHom G S A y = y.1 := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let o := G.defaultOrientation
  have hA' : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S := fun e he ↦
    ⟨hA e he _ (by rw [← o.mk_eq e]; exact Sym2.mem_mk_left _ _),
     hA e he _ (by rw [← o.mk_eq e]; exact Sym2.mem_mk_right _ _)⟩
  have hxS : x.1 ∈ S := x.2
  have hyS : y.1 ∈ S := y.2
  have hp0 : (Walk.cons hadj Walk.nil).IsPath := by
    rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp [hadj.ne]⟩
  have hpath : treeUniquePath hT x y = Walk.cons hadj Walk.nil :=
    treeUniquePath_eq_of_isPath hT hp0
  let f := inducedActiveHom G S A
  have hsub : ∀ e : A,
      subsetPathMatrix o S A hT y.1 hyS e x.1 = stepIndicator o (f x) (f y) e.1 := by
    intro e
    rw [subsetPathMatrix_apply_mem o S A hT y.1 hyS e hxS, hpath]
    change walkIncidence o (Walk.cons (f.map_rel hadj) Walk.nil) e.1 = _
    rw [walkIncidence_cons, walkIncidence_nil, add_zero]
  have hpinv_diff : ∀ e : A,
      (activeIncidence o A).pinv e x.1 - (activeIncidence o A).pinv e y.1 =
        stepIndicator o (f x) (f y) e.1 := by
    intro e
    rw [activeIncidence_pinv_of_singleTree o S A hA' hT y.1 hyS e x.1,
      activeIncidence_pinv_of_singleTree o S A hA' hT y.1 hyS e y.1]
    simp only [hxS, hyS, ↓reduceIte, subsetPathMatrix_apply_root, zero_sub]
    rw [← hsub e]; ring
  have hmul : activeIncidence o A *ᵥ (fun e : A ↦ stepIndicator o (f x) (f y) e.1) =
      demandVec x.1 y.1 := by
    ext z
    simp only [Matrix.mulVec, dotProduct, ← hpinv_diff, mul_sub, Finset.sum_sub_distrib]
    change (activeIncidence o A * (activeIncidence o A).pinv) z x.1 -
        (activeIncidence o A * (activeIncidence o A).pinv) z y.1 = demandVec x.1 y.1 z
    rw [activeIncidence_mul_pinv_of_singleTree o S A hA' hT z x.1,
      activeIncidence_mul_pinv_of_singleTree o S A hA' hT z y.1, demandVec_apply]
    by_cases hz : z ∈ S
    · simp only [hz, hxS, hyS, and_self, ↓reduceIte]; ring
    · have hzx : z ≠ x.1 := fun h ↦ hz (h ▸ hxS)
      have hzy : z ≠ y.1 := fun h ↦ hz (h ▸ hyS)
      simp [hz, hzx, hzy]
  have hadjG : G.Adj (f x) (f y) := f.map_rel hadj
  let eStar : G.edgeSet := ⟨s(f x, f y), G.mem_edgeSet.mpr hadjG⟩
  have hxy_ne : x.1 ≠ y.1 := fun h ↦ hadj.ne (Subtype.ext h)
  have heStar_mem : eStar ∈ A := by
    by_contra hnot
    have hzero : (activeIncidence o A *ᵥ (fun e : A ↦ stepIndicator o (f x) (f y) e.1)) x.1 =
        0 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : e.1.1 ≠ s(f x, f y) := by
        intro hEq
        have he_eq : e.1 = eStar := Subtype.ext hEq
        exact hnot (he_eq ▸ e.2)
      rw [stepIndicator_apply_of_ne o hne, mul_zero]
    rw [hmul, demandVec_apply_left hxy_ne] at hzero
    exact one_ne_zero hzero
  have hdemand : demandVec (f x) (f y) = demandVec x.1 y.1 := by
    rw [← incidenceMatrix_mulVec_stepIndicator o hadjG, ← hmul]
    ext z
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single eStar, Finset.sum_eq_single ⟨eStar, heStar_mem⟩]
    · rw [activeIncidence_apply]
    · intro e _ hne
      have hne' : e.1.1 ≠ s(f x, f y) := fun hEq ↦ hne (Subtype.ext (Subtype.ext hEq))
      rw [stepIndicator_apply_of_ne o hne', mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro e _ hne
      have hne' : e.1 ≠ s(f x, f y) := fun hEq ↦ hne (Subtype.ext hEq)
      rw [stepIndicator_apply_of_ne o hne', mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hfx : f x = x.1 := by
    have h1 := congrFun hdemand x.1
    rw [demandVec_apply_left hxy_ne, demandVec_apply] at h1
    by_contra hne
    have hne' : x.1 ≠ f x := Ne.symm hne
    simp only [hne', ↓reduceIte, zero_sub] at h1
    split_ifs at h1 <;> norm_num at h1
  have hfy : f y = y.1 := by
    have h2 := congrFun hdemand y.1
    rw [demandVec_apply_right hxy_ne, demandVec_apply] at h2
    by_contra hne
    have hne' : y.1 ≠ f y := Ne.symm hne
    simp only [hne', ↓reduceIte, sub_zero] at h2
    split_ifs at h2 <;> norm_num at h2
  exact ⟨hfx, hfy⟩

/-- On any finite vertex type, `inducedActiveHom G S A` acts as `Subtype.val` whenever `(S, A)`
forms a nontrivial induced tree. -/
theorem inducedActiveHom_apply_of_isTree [Finite V] {G : SimpleGraph V}
    {S : Finset V} {A : Finset G.edgeSet} (hA : ∀ e ∈ A, ∀ v, v ∈ e.1 → v ∈ S)
    (hT : ((activeEdgeGraph G A).induce (S : Set V)).IsTree) (hcard : 1 < S.card)
    (x : (S : Set V)) :
    inducedActiveHom G S A x = x.1 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  have hne : x ≠ ⟨a, ha⟩ ∨ x ≠ ⟨b, hb⟩ := by
    by_contra h; push Not at h; exact hab (congrArg Subtype.val (h.1.symm.trans h.2))
  rcases hne with hxa | hxb
  · obtain ⟨p⟩ := hT.connected x ⟨a, ha⟩
    cases p with
    | nil => exact absurd rfl hxa
    | cons hadj _ => exact (inducedActiveHom_eq_val_of_adj hA hT hadj).1
  · obtain ⟨p⟩ := hT.connected x ⟨b, hb⟩
    cases p with
    | nil => exact absurd rfl hxb
    | cons hadj _ => exact (inducedActiveHom_eq_val_of_adj hA hT hadj).1

private lemma walk_map_inducedActiveHom_weight_eq [Finite V] {G : SimpleGraph V}
    {S : Finset V} {A : Finset G.edgeSet} (hA : ∀ e ∈ A, ∀ v, v ∈ e.1 → v ∈ S)
    (hT : ((activeEdgeGraph G A).induce (S : Set V)).IsTree) (w : V → V → ℝ)
    {x y : (S : Set V)} (p : ((activeEdgeGraph G A).induce (S : Set V)).Walk x y) :
    (p.map (inducedActiveHom G S A)).weight w = (p.map (inducedValHom G S A)).weight w := by
  induction p with
  | nil => simp [Walk.weight_nil]
  | cons hadj _ ih =>
    have hxy := inducedActiveHom_eq_val_of_adj hA hT hadj
    simp only [Walk.map_cons, Walk.weight_cons, ih, hxy.1, hxy.2, inducedValHom]
    rfl

/-- Predicate that `(S, A)` forms a shortest-path tree of `(G, w)` rooted at `r`: `r ∈ S`, every
edge of `A` has both endpoints in `S`, the active edges `A` induce a tree on `S`, and the unique
tree path from every `v ∈ S` to `r` has weight equal to `G.weightedDist w r v`. -/
def IsShortestPathTree (G : SimpleGraph V) (w : V → V → ℝ) (r : V)
    (S : Finset V) (A : Finset G.edgeSet) : Prop :=
  ∃ (hr : r ∈ S) (hT : ((activeEdgeGraph G A).induce (S : Set V)).IsTree),
    (∀ e ∈ A, ∀ v, v ∈ e.1 → v ∈ S) ∧
    ∀ (v : V) (hv : v ∈ S),
      ((treeUniquePath hT ⟨v, hv⟩ ⟨r, hr⟩).map (inducedActiveHom G S A)).weight w =
        G.weightedDist w r v

/-- Definitional formula for `IsShortestPathTree`. -/
lemma isShortestPathTree_def (G : SimpleGraph V) (w : V → V → ℝ) (r : V)
    (S : Finset V) (A : Finset G.edgeSet) :
    IsShortestPathTree G w r S A =
      ∃ (hr : r ∈ S) (hT : ((activeEdgeGraph G A).induce (S : Set V)).IsTree),
        (∀ e ∈ A, ∀ v, v ∈ e.1 → v ∈ S) ∧
        ∀ (v : V) (hv : v ∈ S),
          ((treeUniquePath hT ⟨v, hv⟩ ⟨r, hr⟩).map (inducedActiveHom G S A)).weight w =
            G.weightedDist w r v := by rfl

/-- Logical characterization of `IsShortestPathTree`. -/
lemma isShortestPathTree_iff {G : SimpleGraph V} {w : V → V → ℝ} {r : V}
    {S : Finset V} {A : Finset G.edgeSet} :
    IsShortestPathTree G w r S A ↔
      ∃ (hr : r ∈ S) (hT : ((activeEdgeGraph G A).induce (S : Set V)).IsTree),
        (∀ e ∈ A, ∀ v, v ∈ e.1 → v ∈ S) ∧
        ∀ (v : V) (hv : v ∈ S),
          ((treeUniquePath hT ⟨v, hv⟩ ⟨r, hr⟩).map (inducedActiveHom G S A)).weight w =
            G.weightedDist w r v := by rfl

/-- Constructor for `IsShortestPathTree`. -/
lemma IsShortestPathTree.mk {G : SimpleGraph V} {w : V → V → ℝ} {r : V}
    {S : Finset V} {A : Finset G.edgeSet} (hr : r ∈ S)
    (hend : ∀ e ∈ A, ∀ v, v ∈ e.1 → v ∈ S)
    (hT : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)
    (hdist : ∀ (v : V) (hv : v ∈ S),
      ((treeUniquePath hT ⟨v, hv⟩ ⟨r, hr⟩).map (inducedActiveHom G S A)).weight w =
        G.weightedDist w r v) :
    IsShortestPathTree G w r S A :=
  ⟨hr, hT, hend, hdist⟩

/-- The root `r` belongs to the vertex set `S` of a shortest-path tree. -/
lemma IsShortestPathTree.root_mem {G : SimpleGraph V} {w : V → V → ℝ} {r : V}
    {S : Finset V} {A : Finset G.edgeSet} (h : IsShortestPathTree G w r S A) : r ∈ S :=
  h.1

/-- Every active edge in a shortest-path tree has both endpoints in `S`. -/
lemma IsShortestPathTree.endpoints_mem {G : SimpleGraph V} {w : V → V → ℝ} {r : V}
    {S : Finset V} {A : Finset G.edgeSet} (h : IsShortestPathTree G w r S A) :
    ∀ e ∈ A, ∀ v, v ∈ e.1 → v ∈ S :=
  h.2.2.1

/-- Under any edge orientation `o`, every edge of a shortest-path tree has both `o.src` and
`o.dst` in `S`. -/
lemma IsShortestPathTree.src_dst_mem {G : SimpleGraph V} {w : V → V → ℝ} {r : V}
    {S : Finset V} {A : Finset G.edgeSet} (h : IsShortestPathTree G w r S A)
    (o : EdgeOrientation G) :
    ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S := fun e he ↦
  ⟨h.endpoints_mem e he _ (by rw [← o.mk_eq e]; exact Sym2.mem_mk_left _ _),
   h.endpoints_mem e he _ (by rw [← o.mk_eq e]; exact Sym2.mem_mk_right _ _)⟩

/-- The induced active subgraph on `S` of a shortest-path tree is a tree. -/
lemma IsShortestPathTree.isTree {G : SimpleGraph V} {w : V → V → ℝ} {r : V}
    {S : Finset V} {A : Finset G.edgeSet} (h : IsShortestPathTree G w r S A) :
    ((activeEdgeGraph G A).induce (S : Set V)).IsTree :=
  h.2.1

/-- Every vertex `v ∈ S` in a shortest-path tree has tree-path weight equal to
`G.weightedDist w r v`. -/
lemma IsShortestPathTree.treeDist_eq_weightedDist {G : SimpleGraph V} {w : V → V → ℝ} {r : V}
    {S : Finset V} {A : Finset G.edgeSet} (h : IsShortestPathTree G w r S A)
    (v : V) (hv : v ∈ S) :
    ((treeUniquePath h.isTree ⟨v, hv⟩ ⟨r, h.root_mem⟩).map (inducedActiveHom G S A)).weight w =
      G.weightedDist w r v :=
  h.2.2.2 v hv

/-- Proof-irrelevant variant of `IsShortestPathTree.treeDist_eq_weightedDist` accepting arbitrary
witnesses `hT` and `hr`. -/
lemma IsShortestPathTree.treeDist_eq_weightedDist' {G : SimpleGraph V} {w : V → V → ℝ} {r : V}
    {S : Finset V} {A : Finset G.edgeSet} (h : IsShortestPathTree G w r S A)
    (hT : ((activeEdgeGraph G A).induce (S : Set V)).IsTree) (hr : r ∈ S)
    (v : V) (hv : v ∈ S) :
    ((treeUniquePath hT ⟨v, hv⟩ ⟨r, hr⟩).map (inducedActiveHom G S A)).weight w =
      G.weightedDist w r v := by
  cases Subsingleton.elim hT h.isTree
  cases Subsingleton.elim hr h.root_mem
  exact h.treeDist_eq_weightedDist v hv

/-- The singleton vertex `{r}` with empty active edge set forms a shortest-path tree rooted at
`r`. -/
theorem isShortestPathTree_singleton {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (r : V) :
    IsShortestPathTree G w r {r} ∅ := by
  have hr : r ∈ ({r} : Finset V) := Finset.mem_singleton_self r
  let : Nonempty (({r} : Finset V) : Set V) := ⟨⟨r, hr⟩⟩
  let : Subsingleton (({r} : Finset V) : Set V) :=
    ⟨fun a b ↦ Subtype.ext (by
      rw [Finset.mem_singleton.mp (Finset.mem_coe.mp a.2),
        Finset.mem_singleton.mp (Finset.mem_coe.mp b.2)])⟩
  have hT : ((activeEdgeGraph G ∅).induce (({r} : Finset V) : Set V)).IsTree :=
    SimpleGraph.IsTree.of_subsingleton
  refine IsShortestPathTree.mk hr (fun _ he ↦ absurd he (Finset.notMem_empty _)) hT ?_
  intro v hv
  have hvr : v = r := Finset.mem_singleton.mp hv
  subst hvr
  have hsub : (⟨v, hv⟩ : (({v} : Finset V) : Set V)) = ⟨v, hr⟩ := rfl
  rw [hsub, treeUniquePath_self, Walk.map_nil, Walk.weight_nil,
    G.weightedDist_self (posEdgeWeight_nonneg hw) v]

private lemma walk_forall_of_notMem_exit {W : Type*} {H : SimpleGraph W} {P : W → Prop} {u₀ : W}
    (hexit : ∀ {x y : W}, H.Adj x y → P x → ¬ P y → y = u₀)
    {a b : W} (q : H.Walk a b) (ha : P a) (hu₀ : u₀ ∉ q.support) :
    ∀ z ∈ q.support, P z := by
  induction q with
  | nil => intro z hz; rw [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]
  | cons hadj q' ih =>
    rename_i x c y
    rw [Walk.support_cons, List.mem_cons] at hu₀
    push Not at hu₀
    have hc : P c := by
      by_contra hnc; exact hu₀.2 (hexit hadj ha hnc ▸ Walk.start_mem_support q')
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ha
    · exact ih hc hu₀.2 z hz'

private lemma isPath_forall_of_unique_bridge {W : Type*} {H : SimpleGraph W} {P : W → Prop}
    {v₀ u₀ : W} (hbridge : ∀ {x y : W}, H.Adj x y → P x → ¬ P y → x = v₀ ∧ y = u₀)
    {a b : W} {p : H.Walk a b} (hp : p.IsPath) (ha : P a) (hb : P b) :
    ∀ z ∈ p.support, P z := by
  induction p with
  | nil => intro z hz; rw [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]
  | cons hadj q ih =>
    rename_i x c y
    rw [Walk.cons_isPath_iff] at hp
    by_cases hc : P c
    · intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ha
      · exact ih hp.1 hc hb z hz'
    · exfalso
      obtain ⟨hx_eq, _⟩ := hbridge hadj ha hc
      have hexit_rev : ∀ {x' y' : W}, H.Adj x' y' → ¬ P x' → ¬ ¬ P y' → y' = v₀ := by
        intro x' y' hxy' hnx' hny'
        exact (hbridge hxy'.symm (Classical.not_not.mp hny') hnx').1
      have hv₀_not : v₀ ∉ q.support := hx_eq ▸ hp.2
      exact walk_forall_of_notMem_exit (P := fun z ↦ ¬ P z) hexit_rev q hc hv₀_not y
        (Walk.end_mem_support q) hb

private abbrev subInduceHom {G : SimpleGraph V} {S S' : Finset V} (hsub : S ⊆ S')
    {A A' : Finset G.edgeSet}
    (hadj_mpr : ∀ (x y : V) (hx : x ∈ S) (hy : y ∈ S),
      ((activeEdgeGraph G A).induce (S : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ →
        ((activeEdgeGraph G A').induce (S' : Set V)).Adj ⟨x, hsub hx⟩ ⟨y, hsub hy⟩) :
    ((activeEdgeGraph G A).induce (S : Set V)) →g
      ((activeEdgeGraph G A').induce (S' : Set V)) where
  toFun z := ⟨z.1, hsub z.2⟩
  map_rel' {x y} h := hadj_mpr x.1 y.1 x.2 y.2 h

private lemma walk_map_subInduceHom_weight {G : SimpleGraph V} {S S' : Finset V}
    (hsub : S ⊆ S') {A A' : Finset G.edgeSet}
    (hadj_mpr : ∀ (x y : V) (hx : x ∈ S) (hy : y ∈ S),
      ((activeEdgeGraph G A).induce (S : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ →
        ((activeEdgeGraph G A').induce (S' : Set V)).Adj ⟨x, hsub hx⟩ ⟨y, hsub hy⟩)
    (w : V → V → ℝ) {x y : (S : Set V)}
    (p : ((activeEdgeGraph G A).induce (S : Set V)).Walk x y) :
    ((p.map (subInduceHom hsub hadj_mpr)).map (inducedValHom G S' A')).weight w =
      (p.map (inducedValHom G S A)).weight w := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [Walk.map_cons, Walk.weight_cons, ih]; rfl

private lemma lift_walk_of_forall_mem {G : SimpleGraph V} {S S' : Finset V} (hsub : S ⊆ S')
    {A A' : Finset G.edgeSet}
    (hadj_iff : ∀ (x y : V) (hx : x ∈ S) (hy : y ∈ S),
      ((activeEdgeGraph G A').induce (S' : Set V)).Adj ⟨x, hsub hx⟩ ⟨y, hsub hy⟩ ↔
        ((activeEdgeGraph G A).induce (S : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩)
    {a b : (S' : Set V)} (p : ((activeEdgeGraph G A').induce (S' : Set V)).Walk a b)
    (hmem : ∀ z ∈ p.support, z.1 ∈ S) (ha : a.1 ∈ S) (hb : b.1 ∈ S) :
    ∃ q : ((activeEdgeGraph G A).induce (S : Set V)).Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩,
      q.map (subInduceHom hsub fun x y hx hy h ↦ (hadj_iff x y hx hy).mpr h) = p := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | cons hadj p' ih =>
    rename_i x c y
    have hc : c.1 ∈ S := hmem c (List.mem_cons_of_mem x (Walk.start_mem_support p'))
    have hmem' : ∀ z ∈ p'.support, z.1 ∈ S := fun z hz ↦ hmem z (List.mem_cons_of_mem x hz)
    obtain ⟨q', hq'⟩ := ih hmem' hc hb
    have hadj_S : ((activeEdgeGraph G A).induce (S : Set V)).Adj ⟨x.1, ha⟩ ⟨c.1, hc⟩ :=
      (hadj_iff x.1 c.1 ha hc).mp hadj
    exact ⟨Walk.cons hadj_S q', by rw [Walk.map_cons, hq']⟩

private lemma lift_unique_path_of_bridge {G : SimpleGraph V} {S S' : Finset V} (hsub : S ⊆ S')
    {A A' : Finset G.edgeSet} (hT : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)
    (hadj_iff : ∀ (x y : V) (hx : x ∈ S) (hy : y ∈ S),
      ((activeEdgeGraph G A').induce (S' : Set V)).Adj ⟨x, hsub hx⟩ ⟨y, hsub hy⟩ ↔
        ((activeEdgeGraph G A).induce (S : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩)
    {v₀ u₀ : (S' : Set V)}
    (hbridge : ∀ {x y : (S' : Set V)},
      ((activeEdgeGraph G A').induce (S' : Set V)).Adj x y → x.1 ∈ S → y.1 ∉ S → x = v₀ ∧ y = u₀)
    {a b : (S' : Set V)} (ha : a.1 ∈ S) (hb : b.1 ∈ S)
    (p : ((activeEdgeGraph G A').induce (S' : Set V)).Walk a b) (hp : p.IsPath) :
    p = (treeUniquePath hT ⟨a.1, ha⟩ ⟨b.1, hb⟩).map
      (subInduceHom hsub fun x y hx hy h ↦ (hadj_iff x y hx hy).mpr h) := by
  have hmem := isPath_forall_of_unique_bridge (P := fun z : (S' : Set V) ↦ z.1 ∈ S)
    hbridge hp ha hb
  obtain ⟨q₀, hq₀⟩ := lift_walk_of_forall_mem hsub hadj_iff p hmem ha hb
  have hq₀_path : q₀.IsPath := by
    rw [isPath_iff_nodup]
    have hp_nodup := isPath_iff_nodup.mp hp
    rw [← hq₀, Walk.support_map] at hp_nodup
    exact List.Nodup.of_map _ hp_nodup
  rw [← hq₀, ← treeUniquePath_eq_of_isPath hT hq₀_path]

/-- Extending a shortest-path tree `(S, A)` by a single tight frontier edge `e` joining `u ∈ S` to
`v ∉ S` with `G.weightedDist w r u + w u v = G.weightedDist w r v` yields a shortest-path tree on
`(insert v S, insert e A)`. -/
theorem isShortestPathTree_extend_one [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {r u v : V} {S : Finset V}
    {A : Finset G.edgeSet} (hSPT : IsShortestPathTree G w r S A) (hu : u ∈ S) (hv : v ∉ S)
    {e : G.edgeSet} (he : e.1 = s(u, v))
    (hdist : G.weightedDist w r u + w u v = G.weightedDist w r v) :
    IsShortestPathTree G w r (insert v S) (insert e A) := by
  let S' := insert v S
  let A' := insert e A
  have hsub : S ⊆ S' := Finset.subset_insert v S
  have hr' : r ∈ S' := hsub hSPT.root_mem
  have hend' : ∀ e' ∈ A', ∀ x, x ∈ e'.1 → x ∈ S' := by
    intro e' he' x hx
    rcases Finset.mem_insert.mp he' with rfl | heA
    · rw [he, Sym2.mem_iff] at hx
      rcases hx with hxu | hxv
      · exact hxu ▸ hsub hu
      · exact hxv ▸ Finset.mem_insert_self v S
    · exact hsub (hSPT.endpoints_mem e' heA x hx)
  let T := (activeEdgeGraph G A).induce (S : Set V)
  let T' := (activeEdgeGraph G A').induce (S' : Set V)
  let u' : (S' : Set V) := ⟨u, hsub hu⟩
  let v' : (S' : Set V) := ⟨v, Finset.mem_insert_self v S⟩
  have hadj_vu : T'.Adj v' u' := by
    change (activeEdgeGraph G A').Adj v u
    rw [activeEdgeGraph_adj]
    exact ⟨e, Finset.mem_insert_self e A, by rw [he, Sym2.eq_swap]⟩
  have hleaf : ∀ z : (S' : Set V), T'.Adj v' z → z = u' := by
    intro z hz
    change (activeEdgeGraph G A').Adj v z.1 at hz
    rw [activeEdgeGraph_adj] at hz
    obtain ⟨e', he', hEq⟩ := hz
    rcases Finset.mem_insert.mp he' with rfl | heA
    · rw [he, Sym2.eq_iff] at hEq
      rcases hEq with ⟨huv, _⟩ | ⟨huz, _⟩
      · exact absurd (huv ▸ hu) hv
      · exact Subtype.ext huz.symm
    · exact absurd (hSPT.endpoints_mem e' heA v (by rw [hEq]; exact Sym2.mem_mk_left _ _)) hv
  have hadj_S : ∀ (x y : V) (hx : x ∈ S) (hy : y ∈ S),
      T'.Adj ⟨x, hsub hx⟩ ⟨y, hsub hy⟩ ↔ T.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy
    change (activeEdgeGraph G A').Adj x y ↔ (activeEdgeGraph G A).Adj x y
    rw [activeEdgeGraph_adj, activeEdgeGraph_adj]
    refine ⟨?_, fun ⟨e', he', hEq⟩ ↦ ⟨e', Finset.mem_insert_of_mem he', hEq⟩⟩
    rintro ⟨e', he', hEq⟩
    rcases Finset.mem_insert.mp he' with rfl | heA
    · exfalso; rw [he, Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, hvy⟩ | ⟨_, hvx⟩
      · exact hv (hvy ▸ hy)
      · exact hv (hvx ▸ hx)
    · exact ⟨e', heA, hEq⟩
  let ι : T →g T' := subInduceHom hsub fun x y hx hy h ↦ (hadj_S x y hx hy).mpr h
  have hι_inj : Function.Injective ι := fun a b h ↦
    Subtype.ext (congrArg (fun w : (S' : Set V) ↦ w.1) h)
  have hconn' : T'.Connected := by
    let : Nonempty (S' : Set V) := ⟨v'⟩
    refine ⟨fun a b ↦ ?_⟩
    have hreach_S : ∀ z : (S' : Set V), z.1 ∈ S → T'.Reachable ⟨r, hr'⟩ z := fun z hz ↦
      let ⟨p⟩ := hSPT.isTree.connected ⟨r, hSPT.root_mem⟩ ⟨z.1, hz⟩; ⟨p.map ι⟩
    have hreach_r : ∀ z : (S' : Set V), T'.Reachable ⟨r, hr'⟩ z := fun z ↦ by
      rcases Finset.mem_insert.mp z.2 with hzv | hzS
      · rw [show z = v' from Subtype.ext hzv]
        exact (hreach_S u' hu).trans hadj_vu.symm.reachable
      · exact hreach_S z hzS
    exact (hreach_r a).symm.trans (hreach_r b)
  have hbridge_S : ∀ {x y : (S' : Set V)}, T'.Adj x y → x.1 ∈ S → y.1 ∉ S → x = u' ∧ y = v' := by
    intro x y hxy _ hy_not
    rcases Finset.mem_insert.mp y.2 with hyv | hyS
    · have hyv' : y = v' := Subtype.ext hyv
      subst hyv'; exact ⟨hleaf x hxy.symm, rfl⟩
    · exact absurd hyS hy_not
  have huniq_S : ∀ {x y : (S' : Set V)} (hx : x.1 ∈ S) (hy : y.1 ∈ S)
      (r₁ : T'.Walk x y), r₁.IsPath →
        r₁ = (treeUniquePath hSPT.isTree ⟨x.1, hx⟩ ⟨y.1, hy⟩).map ι :=
    fun hx hy r₁ hr₁ ↦ lift_unique_path_of_bridge hsub hSPT.isTree hadj_S hbridge_S hx hy r₁ hr₁
  have hstep_v : ∀ {b : (S' : Set V)} (hbS : b.1 ∈ S) (r₁ : T'.Walk v' b), r₁.IsPath →
      r₁ = Walk.cons hadj_vu ((treeUniquePath hSPT.isTree ⟨u, hu⟩ ⟨b.1, hbS⟩).map ι) := by
    intro b hbS r₁ hr₁
    cases r₁ with
    | nil => exact absurd hbS hv
    | cons hadj₁ r₂ =>
      have hc : _ = u' := hleaf _ hadj₁
      subst hc; rw [Walk.cons_isPath_iff] at hr₁; rw [huniq_S hu hbS r₂ hr₁.1]
  have hacyc' : T'.IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_subsingleton_path]
    intro a b; refine ⟨fun p q ↦ ?_⟩; ext
    rcases Finset.mem_insert.mp a.2 with hav | haS <;>
      rcases Finset.mem_insert.mp b.2 with hbv | hbS
    · have hab : a = b := Subtype.ext (hav.trans hbv.symm)
      subst hab; rw [isPath_loop_eq_nil p.2, isPath_loop_eq_nil q.2]
    · have hav' : a = v' := Subtype.ext hav
      subst hav'; rw [hstep_v hbS p.1 p.2, hstep_v hbS q.1 q.2]
    · have hbv' : b = v' := Subtype.ext hbv
      subst hbv'
      have hpq := (hstep_v haS p.1.reverse p.2.reverse).trans
        (hstep_v haS q.1.reverse q.2.reverse).symm
      simpa using congrArg Walk.reverse hpq
    · rw [huniq_S haS hbS p.1 p.2, huniq_S haS hbS q.1 q.2]
  have hT' : T'.IsTree := ⟨hconn', hacyc'⟩
  refine IsShortestPathTree.mk hr' hend' hT' ?_
  intro x hx
  rw [walk_map_inducedActiveHom_weight_eq hend' hT']
  rcases Finset.mem_insert.mp hx with hxv_eq | hxS
  · subst hxv_eq
    have hp_u_path : ((treeUniquePath hSPT.isTree ⟨u, hu⟩ ⟨r, hSPT.root_mem⟩).map ι).IsPath :=
      isPath_iff_nodup.mpr (by
        rw [Walk.support_map]
        exact (isPath_iff_nodup.mp (treeUniquePath_isPath hSPT.isTree _ _)).map hι_inj)
    have hv_not : v' ∉
        ((treeUniquePath hSPT.isTree ⟨u, hu⟩ ⟨r, hSPT.root_mem⟩).map ι).support := by
      intro hmem; rw [Walk.support_map, List.mem_map] at hmem; obtain ⟨z, _, hz⟩ := hmem
      have hzx : z.1 = x := congrArg Subtype.val hz
      exact hv (hzx ▸ z.2)
    have hp_v_path :
        (Walk.cons hadj_vu
          ((treeUniquePath hSPT.isTree ⟨u, hu⟩ ⟨r, hSPT.root_mem⟩).map ι)).IsPath := by
      rw [Walk.cons_isPath_iff]; exact ⟨hp_u_path, hv_not⟩
    change ((treeUniquePath hT' v' (ι ⟨r, hSPT.root_mem⟩)).map (inducedValHom G S' A')).weight w =
      G.weightedDist w r x
    rw [treeUniquePath_eq_of_isPath hT' hp_v_path, Walk.map_cons, Walk.weight_cons]
    dsimp only [ι]
    rw [walk_map_subInduceHom_weight,
      ← walk_map_inducedActiveHom_weight_eq hSPT.endpoints_mem hSPT.isTree,
      hSPT.treeDist_eq_weightedDist u hu]
    change w x u + G.weightedDist w r u = G.weightedDist w r x
    rw [hw.symm x u, add_comm, hdist]
  · have hp_x_path : ((treeUniquePath hSPT.isTree ⟨x, hxS⟩ ⟨r, hSPT.root_mem⟩).map ι).IsPath :=
      isPath_iff_nodup.mpr (by
        rw [Walk.support_map]
        exact (isPath_iff_nodup.mp (treeUniquePath_isPath hSPT.isTree _ _)).map hι_inj)
    change ((treeUniquePath hT' (ι ⟨x, hxS⟩) (ι ⟨r, hSPT.root_mem⟩)).map
      (inducedValHom G S' A')).weight w = G.weightedDist w r x
    rw [treeUniquePath_eq_of_isPath hT' hp_x_path]
    dsimp only [ι]
    rw [walk_map_subInduceHom_weight,
      ← walk_map_inducedActiveHom_weight_eq hSPT.endpoints_mem hSPT.isTree,
      hSPT.treeDist_eq_weightedDist x hxS]

/-- Extending a shortest-path tree `(S, A)` by a batch `B` of tight frontier edges whose outer
endpoints `vOf e ∉ S` are pairwise distinct produces a shortest-path tree on
`(S ∪ B.image vOf, A ∪ B)`. -/
theorem isShortestPathTree_extend_batch [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {r : V} {S : Finset V}
    {A : Finset G.edgeSet} (hSPT : IsShortestPathTree G w r S A)
    (B : Finset G.edgeSet) (uOf vOf : G.edgeSet → V)
    (hu : ∀ e ∈ B, uOf e ∈ S) (hv : ∀ e ∈ B, vOf e ∉ S)
    (he : ∀ e ∈ B, e.1 = s(uOf e, vOf e))
    (hinj : Set.InjOn vOf (B : Set G.edgeSet))
    (hdist : ∀ e ∈ B, G.weightedDist w r (uOf e) + w (uOf e) (vOf e) =
      G.weightedDist w r (vOf e)) :
    IsShortestPathTree G w r (S ∪ B.image vOf) (A ∪ B) := by
  induction B using Finset.induction_on with
  | empty => simpa using hSPT
  | insert e₀ B₀ he₀ ih =>
    have hB₀_inj : Set.InjOn vOf (B₀ : Set G.edgeSet) := fun x hx y hy hxy ↦
      hinj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy))) hxy
    have h₀ : IsShortestPathTree G w r (S ∪ B₀.image vOf) (A ∪ B₀) :=
      ih (fun e h ↦ hu e (Finset.mem_insert_of_mem h))
        (fun e h ↦ hv e (Finset.mem_insert_of_mem h))
        (fun e h ↦ he e (Finset.mem_insert_of_mem h)) hB₀_inj
        (fun e h ↦ hdist e (Finset.mem_insert_of_mem h))
    have he₀_mem : e₀ ∈ insert e₀ B₀ := Finset.mem_insert_self e₀ B₀
    have hu₀ : uOf e₀ ∈ S ∪ B₀.image vOf := Finset.mem_union_left _ (hu e₀ he₀_mem)
    have hv₀ : vOf e₀ ∉ S ∪ B₀.image vOf := by
      rw [Finset.mem_union, Finset.mem_image]; push Not
      refine ⟨hv e₀ he₀_mem, fun e' he' hEq ↦ he₀ ?_⟩
      exact hinj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem he'))
        (Finset.mem_coe.mpr he₀_mem) hEq ▸ he'
    have hstep := isShortestPathTree_extend_one hw h₀ hu₀ hv₀ (he e₀ he₀_mem) (hdist e₀ he₀_mem)
    simpa only [Finset.image_insert, Finset.union_insert] using hstep

private lemma walk_cons_of_ne {W : Type*} {H : SimpleGraph W} {x y : W} (p : H.Walk x y)
    (hne : x ≠ y) : ∃ (c : W) (hadj : H.Adj x c) (q : H.Walk c y), p = Walk.cons hadj q := by
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj q => exact ⟨_, hadj, q, rfl⟩

/-- Merging two vertex-disjoint shortest-path trees `(Ts, As)` and `(Tt, At)` across a single
bridge edge `e` joining `u ∈ Ts` to `v ∈ Tt` produces a tree on `Ts ∪ Tt`, and the unique path
between `s` and `t` in the merged tree has weight
`G.weightedDist w s u + w u v + G.weightedDist w t v`. -/
theorem isShortestPathTree_merge_edge [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t u v : V}
    {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    (hs : IsShortestPathTree G w s Ts As) (ht : IsShortestPathTree G w t Tt At)
    (hdisj : Disjoint Ts Tt) (hu : u ∈ Ts) (hv : v ∈ Tt)
    {e : G.edgeSet} (he : e.1 = s(u, v)) :
    ∃ hT : ((activeEdgeGraph G (insert e (As ∪ At))).induce ((Ts ∪ Tt : Finset V) : Set V)).IsTree,
      ((treeUniquePath hT
          ⟨s, Finset.mem_union_left Tt hs.root_mem⟩
          ⟨t, Finset.mem_union_right Ts ht.root_mem⟩).map
        (inducedActiveHom G (Ts ∪ Tt) (insert e (As ∪ At)))).weight w =
        G.weightedDist w s u + w u v + G.weightedDist w t v := by
  let S := Ts ∪ Tt
  let A := insert e (As ∪ At)
  let Tm := (activeEdgeGraph G A).induce (S : Set V)
  let Gs := (activeEdgeGraph G As).induce (Ts : Set V)
  let Gt := (activeEdgeGraph G At).induce (Tt : Set V)
  have hend : ∀ e' ∈ A, ∀ z, z ∈ e'.1 → z ∈ S := by
    intro e' he' z hz
    rcases Finset.mem_insert.mp he' with rfl | he_union
    · rw [he, Sym2.mem_iff] at hz
      rcases hz with hzu | hzv
      · exact hzu ▸ Finset.mem_union_left Tt hu
      · exact hzv ▸ Finset.mem_union_right Ts hv
    · rcases Finset.mem_union.mp he_union with heAs | heAt
      · exact Finset.mem_union_left Tt (hs.endpoints_mem e' heAs z hz)
      · exact Finset.mem_union_right Ts (ht.endpoints_mem e' heAt z hz)
  have hsub_s : Ts ⊆ S := Finset.subset_union_left
  have hsub_t : Tt ⊆ S := Finset.subset_union_right
  have hadj_s : ∀ (x y : V) (hx : x ∈ Ts) (hy : y ∈ Ts),
      Tm.Adj ⟨x, hsub_s hx⟩ ⟨y, hsub_s hy⟩ ↔ Gs.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy
    change (activeEdgeGraph G A).Adj x y ↔ (activeEdgeGraph G As).Adj x y
    rw [activeEdgeGraph_adj, activeEdgeGraph_adj]
    refine ⟨?_, fun ⟨e', he', hEq⟩ ↦
      ⟨e', Finset.mem_insert_of_mem (Finset.mem_union_left At he'), hEq⟩⟩
    rintro ⟨e', he', hEq⟩
    rcases Finset.mem_insert.mp he' with rfl | he_union
    · exfalso; rw [he, Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, hvy⟩ | ⟨_, hvx⟩
      · exact Finset.disjoint_left.mp hdisj hy (hvy ▸ hv)
      · exact Finset.disjoint_left.mp hdisj hx (hvx ▸ hv)
    · rcases Finset.mem_union.mp he_union with heAs | heAt
      · exact ⟨e', heAs, hEq⟩
      · exact absurd (ht.endpoints_mem e' heAt x (by rw [hEq]; exact Sym2.mem_mk_left _ _))
          (Finset.disjoint_left.mp hdisj hx)
  have hadj_t : ∀ (x y : V) (hx : x ∈ Tt) (hy : y ∈ Tt),
      Tm.Adj ⟨x, hsub_t hx⟩ ⟨y, hsub_t hy⟩ ↔ Gt.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy
    change (activeEdgeGraph G A).Adj x y ↔ (activeEdgeGraph G At).Adj x y
    rw [activeEdgeGraph_adj, activeEdgeGraph_adj]
    refine ⟨?_, fun ⟨e', he', hEq⟩ ↦
      ⟨e', Finset.mem_insert_of_mem (Finset.mem_union_right As he'), hEq⟩⟩
    rintro ⟨e', he', hEq⟩
    rcases Finset.mem_insert.mp he' with rfl | he_union
    · exfalso; rw [he, Sym2.eq_iff] at hEq
      rcases hEq with ⟨hux, _⟩ | ⟨huy, _⟩
      · exact Finset.disjoint_left.mp hdisj hu (hux.symm ▸ hx)
      · exact Finset.disjoint_left.mp hdisj hu (huy.symm ▸ hy)
    · rcases Finset.mem_union.mp he_union with heAs | heAt
      · exact absurd (hs.endpoints_mem e' heAs x (by rw [hEq]; exact Sym2.mem_mk_left _ _))
          (Finset.disjoint_right.mp hdisj hx)
      · exact ⟨e', heAt, hEq⟩
  let ιs : Gs →g Tm := subInduceHom hsub_s fun x y hx hy h ↦ (hadj_s x y hx hy).mpr h
  let ιt : Gt →g Tm := subInduceHom hsub_t fun x y hx hy h ↦ (hadj_t x y hx hy).mpr h
  let u' : (S : Set V) := ⟨u, hsub_s hu⟩
  let v' : (S : Set V) := ⟨v, hsub_t hv⟩
  have hadj_uv : Tm.Adj u' v' := by
    change (activeEdgeGraph G A).Adj u v
    rw [activeEdgeGraph_adj]; exact ⟨e, Finset.mem_insert_self e _, he⟩
  have hbridge_s : ∀ {x y : (S : Set V)}, Tm.Adj x y → x.1 ∈ Ts → y.1 ∉ Ts →
      x = u' ∧ y = v' := by
    intro x y hxy hxTs hy_notTs
    change (activeEdgeGraph G A).Adj x.1 y.1 at hxy
    rw [activeEdgeGraph_adj] at hxy; obtain ⟨e', he', hEq⟩ := hxy
    rcases Finset.mem_insert.mp he' with rfl | he_union
    · rw [he, Sym2.eq_iff] at hEq
      rcases hEq with ⟨hxu, hyv⟩ | ⟨_, hvx⟩
      · exact ⟨Subtype.ext hxu.symm, Subtype.ext hyv.symm⟩
      · exact absurd (hvx.symm ▸ hxTs) (Finset.disjoint_right.mp hdisj hv)
    · rcases Finset.mem_union.mp he_union with heAs | heAt
      · exact absurd (hs.endpoints_mem e' heAs y.1 (by rw [hEq]; exact Sym2.mem_mk_right _ _))
          hy_notTs
      · exact absurd (ht.endpoints_mem e' heAt x.1 (by rw [hEq]; exact Sym2.mem_mk_left _ _))
          (Finset.disjoint_left.mp hdisj hxTs)
  have hbridge_t : ∀ {x y : (S : Set V)}, Tm.Adj x y → x.1 ∈ Tt → y.1 ∉ Tt →
      x = v' ∧ y = u' := by
    intro x y hxy hxTt hy_notTt
    have hyTs : y.1 ∈ Ts := (Finset.mem_union.mp y.2).resolve_right hy_notTt
    have h := hbridge_s hxy.symm hyTs (Finset.disjoint_right.mp hdisj hxTt)
    exact ⟨h.2, h.1⟩
  have hconn : Tm.Connected := by
    let : Nonempty (S : Set V) := ⟨u'⟩
    refine ⟨fun a b ↦ ?_⟩
    have hreach_u : ∀ z : (S : Set V), Tm.Reachable u' z := fun z ↦ by
      rcases Finset.mem_union.mp z.2 with hzTs | hzTt
      · obtain ⟨p⟩ := hs.isTree.connected ⟨u, hu⟩ ⟨z.1, hzTs⟩; exact ⟨p.map ιs⟩
      · obtain ⟨p⟩ := ht.isTree.connected ⟨v, hv⟩ ⟨z.1, hzTt⟩
        exact hadj_uv.reachable.trans ⟨p.map ιt⟩
    exact (hreach_u a).symm.trans (hreach_u b)
  have hpath_s_eq : ∀ {a b : (S : Set V)} (ha : a.1 ∈ Ts) (hb : b.1 ∈ Ts) (p : Tm.Walk a b),
      p.IsPath → p = (treeUniquePath hs.isTree ⟨a.1, ha⟩ ⟨b.1, hb⟩).map ιs :=
    fun ha hb p hp ↦ lift_unique_path_of_bridge hsub_s hs.isTree hadj_s hbridge_s ha hb p hp
  have hpath_t_eq : ∀ {a b : (S : Set V)} (ha : a.1 ∈ Tt) (hb : b.1 ∈ Tt) (p : Tm.Walk a b),
      p.IsPath → p = (treeUniquePath ht.isTree ⟨a.1, ha⟩ ⟨b.1, hb⟩).map ιt :=
    fun ha hb p hp ↦ lift_unique_path_of_bridge hsub_t ht.isTree hadj_t hbridge_t ha hb p hp
  have hpath_st_eq : ∀ {a b : (S : Set V)} (ha : a.1 ∈ Ts) (hb : b.1 ∈ Tt) (p : Tm.Walk a b),
      p.IsPath →
        p = ((treeUniquePath hs.isTree ⟨a.1, ha⟩ ⟨u, hu⟩).map ιs).append
          (Walk.cons hadj_uv ((treeUniquePath ht.isTree ⟨v, hv⟩ ⟨b.1, hb⟩).map ιt)) := by
    intro a b ha hb p hp
    have hv_mem : v' ∈ p.support := by
      by_contra hv_not
      have hbTs := walk_forall_of_notMem_exit (P := fun z : (S : Set V) ↦ z.1 ∈ Ts)
        (fun hxy hx hny ↦ (hbridge_s hxy hx hny).2) p ha hv_not b (Walk.end_mem_support p)
      exact Finset.disjoint_left.mp hdisj hbTs hb
    have hu_mem : u' ∈ (p.takeUntil v' hv_mem).support := by
      by_contra hu_not
      have hv_rev : u' ∉ (p.takeUntil v' hv_mem).reverse.support := by
        rwa [Walk.support_reverse, List.mem_reverse]
      have haTt := walk_forall_of_notMem_exit (P := fun z : (S : Set V) ↦ z.1 ∈ Tt)
        (fun hxy hx hny ↦ (hbridge_t hxy hx hny).2) (p.takeUntil v' hv_mem).reverse hv hv_rev
        a (Walk.end_mem_support _)
      exact Finset.disjoint_left.mp hdisj ha haTt
    have hu_p : u' ∈ p.support := Walk.support_takeUntil_subset_support p hv_mem hu_mem
    have hp₁ : (p.takeUntil u' hu_p).IsPath :=
      isPath_iff_nodup.mpr
        ((Walk.support_takeUntil_prefix_support p hu_p).sublist.nodup (isPath_iff_nodup.mp hp))
    have hp₂ : (p.dropUntil u' hu_p).IsPath :=
      isPath_iff_nodup.mpr
        ((Walk.support_dropUntil_suffix_support p hu_p).sublist.nodup (isPath_iff_nodup.mp hp))
    rw [← Walk.take_spec p hu_p, hpath_s_eq ha hu _ hp₁]; congr 1
    have hub_ne : u' ≠ b := by
      intro hub; have hub' : u = b.1 := congrArg (fun w : (S : Set V) ↦ w.1) hub
      exact Finset.disjoint_left.mp hdisj hu (hub'.symm ▸ hb)
    obtain ⟨c, hadj₁, q_rest, hdrop⟩ := walk_cons_of_ne (p.dropUntil u' hu_p) hub_ne
    rw [hdrop] at hp₂ ⊢; rw [Walk.cons_isPath_iff] at hp₂
    rcases Finset.mem_union.mp c.2 with hcTs | hcTt
    · exfalso
      have hu_rev : u' ∉ q_rest.reverse.support := by
        rw [Walk.support_reverse, List.mem_reverse]; exact hp₂.2
      have hstay := walk_forall_of_notMem_exit (P := fun z : (S : Set V) ↦ z.1 ∈ Tt)
        (fun hxy hx hny ↦ (hbridge_t hxy hx hny).2) q_rest.reverse hb hu_rev c
        (Walk.end_mem_support _)
      exact Finset.disjoint_left.mp hdisj hcTs hstay
    · have hcv : c = v' := (hbridge_s hadj₁ hu (Finset.disjoint_right.mp hdisj hcTt)).2
      subst hcv; rw [hpath_t_eq hv hb q_rest hp₂.1]
  have hacyc : Tm.IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_subsingleton_path]; intro a b; refine ⟨fun p q ↦ ?_⟩; ext
    rcases Finset.mem_union.mp a.2 with haTs | haTt <;>
      rcases Finset.mem_union.mp b.2 with hbTs | hbTt
    · rw [hpath_s_eq haTs hbTs p.1 p.2, hpath_s_eq haTs hbTs q.1 q.2]
    · rw [hpath_st_eq haTs hbTt p.1 p.2, hpath_st_eq haTs hbTt q.1 q.2]
    · have hp_rev := hpath_st_eq hbTs haTt p.1.reverse p.2.reverse
      have hq_rev := hpath_st_eq hbTs haTt q.1.reverse q.2.reverse
      simpa using congrArg Walk.reverse (hp_rev.trans hq_rev.symm)
    · rw [hpath_t_eq haTt hbTt p.1 p.2, hpath_t_eq haTt hbTt q.1 q.2]
  have hT : Tm.IsTree := ⟨hconn, hacyc⟩
  refine ⟨hT, ?_⟩
  let s' : (S : Set V) := ⟨s, hsub_s hs.root_mem⟩
  let t' : (S : Set V) := ⟨t, hsub_t ht.root_mem⟩
  have hst := hpath_st_eq (a := s') (b := t') hs.root_mem ht.root_mem
    (treeUniquePath hT s' t') (treeUniquePath_isPath hT s' t')
  rw [walk_map_inducedActiveHom_weight_eq hend hT, hst, Walk.map_append, Walk.weight_append,
    Walk.map_cons, Walk.weight_cons]
  have hws : (((treeUniquePath hs.isTree ⟨s, hs.root_mem⟩ ⟨u, hu⟩).map ιs).map
      (inducedValHom G S A)).weight w = G.weightedDist w s u := by
    dsimp only [ιs]
    rw [walk_map_subInduceHom_weight,
      ← treeUniquePath_reverse hs.isTree ⟨u, hu⟩ ⟨s, hs.root_mem⟩, walk_map_reverse,
      Walk.weight_reverse hw.symm,
      ← walk_map_inducedActiveHom_weight_eq hs.endpoints_mem hs.isTree,
      hs.treeDist_eq_weightedDist u hu]
  have hwt : (((treeUniquePath ht.isTree ⟨v, hv⟩ ⟨t, ht.root_mem⟩).map ιt).map
      (inducedValHom G S A)).weight w = G.weightedDist w t v := by
    dsimp only [ιt]
    rw [walk_map_subInduceHom_weight,
      ← walk_map_inducedActiveHom_weight_eq ht.endpoints_mem ht.isTree,
      ht.treeDist_eq_weightedDist v hv]
  change (((treeUniquePath hs.isTree ⟨s, hs.root_mem⟩ ⟨u, hu⟩).map ιs).map
      (inducedValHom G S A)).weight w +
    (w u v + (((treeUniquePath ht.isTree ⟨v, hv⟩ ⟨t, ht.root_mem⟩).map ιt).map
      (inducedValHom G S A)).weight w) =
    G.weightedDist w s u + w u v + G.weightedDist w t v
  rw [hws, hwt, add_assoc]

/-- Frontier minimization theorem: for any proper vertex subset `S ≠ Finset.univ` containing `r` in
a finite connected positively weighted graph `(G, w)`, (1) there exists a tight frontier edge
`(u, v)` (`u ∈ S`, `v ∉ S`, `G.Adj u v`) whose outer endpoint `v` minimizes `G.weightedDist w r`
over `Sᶜ`, and (2) every frontier edge minimizing `G.weightedDist w r u' + w u' v'` over `S × Sᶜ`
is tight and lands at a minimizer of `G.weightedDist w r` over `Sᶜ`. -/
theorem frontier_min_eq_outside_min [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {r : V} {S : Finset V}
    (hr : r ∈ S) (hS : S ≠ Finset.univ) :
    (∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧
      G.weightedDist w r u + w u v = G.weightedDist w r v ∧
      ∀ v' ∉ S, G.weightedDist w r v ≤ G.weightedDist w r v') ∧
    (∀ u ∈ S, ∀ v ∉ S, G.Adj u v →
      G.weightedDist w r v ≤ G.weightedDist w r u + w u v ∧
      ((∀ u' ∈ S, ∀ v' ∉ S, G.Adj u' v' →
          G.weightedDist w r u + w u v ≤ G.weightedDist w r u' + w u' v') →
        G.weightedDist w r u + w u v = G.weightedDist w r v ∧
        ∀ v' ∉ S, G.weightedDist w r v ≤ G.weightedDist w r v')) := by
  classical
  have hwn := posEdgeWeight_nonneg hw
  have hcompl_ne : ({v : V | v ∉ S} : Set V).Nonempty := by
    by_contra hemp; apply hS; refine Finset.eq_univ_of_forall fun v ↦ ?_
    by_contra hv; exact hemp ⟨v, hv⟩
  obtain ⟨vStar, hvStar_not, hvStar_min⟩ :=
    Set.exists_min_image {v : V | v ∉ S} (G.weightedDist w r) (Set.toFinite _) hcompl_ne
  obtain ⟨p, hp, hpw⟩ := exists_shortestPath_finite hG hw r vStar
  obtain ⟨uStar, huStar, y, hy_not, hadj_uy, p₁, p₂, rfl⟩ :=
    walk_exists_frontier_decomp p hr hvStar_not
  have hyv : y = vStar := by
    by_contra hne
    have hp₂_pos : 0 < p₂.weight w := Walk.weight_pos_of_ne (posEdgeWeight_pos hw) hne p₂
    have hmin_y : G.weightedDist w r vStar ≤ G.weightedDist w r y := hvStar_min y hy_not
    have htri_y : G.weightedDist w r y ≤ p₁.weight w + w uStar y := by
      have h1 : G.weightedDist w r uStar ≤ p₁.weight w := G.weightedDist_le_weight hwn p₁
      have h2 := G.weightedDist_triangle hG hwn r uStar y
      have h3 := G.weightedDist_adj_le hwn hadj_uy
      linarith
    rw [Walk.weight_append, Walk.weight_cons] at hpw; linarith
  subst hyv
  have hp₂_nil : p₂.weight w = 0 := by
    have hp₂_path : p₂.IsPath := by
      rw [isPath_iff_nodup]
      have hnodup := isPath_iff_nodup.mp hp
      rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hnodup
      exact (List.sublist_append_right _ _).nodup hnodup
    rw [isPath_loop_eq_nil hp₂_path, Walk.weight_nil]
  have htight_star : G.weightedDist w r uStar + w uStar y = G.weightedDist w r y := by
    have h1 : G.weightedDist w r uStar ≤ p₁.weight w := G.weightedDist_le_weight hwn p₁
    have h2 := G.weightedDist_triangle hG hwn r uStar y
    have h3 := G.weightedDist_adj_le hwn hadj_uy
    rw [Walk.weight_append, Walk.weight_cons, hp₂_nil, add_zero] at hpw; linarith
  refine ⟨⟨uStar, huStar, y, hy_not, hadj_uy, htight_star, fun v' hv' ↦ hvStar_min v' hv'⟩, ?_⟩
  intro u hu v hv hadj
  have htri : G.weightedDist w r v ≤ G.weightedDist w r u + w u v := by
    have h1 := G.weightedDist_triangle hG hwn r u v
    have h2 := G.weightedDist_adj_le hwn hadj
    linarith
  refine ⟨htri, fun hmin_front ↦ ?_⟩
  have hle_star : G.weightedDist w r u + w u v ≤ G.weightedDist w r uStar + w uStar y :=
    hmin_front uStar huStar y hy_not hadj_uy
  have hy_le_v : G.weightedDist w r y ≤ G.weightedDist w r v := hvStar_min v hv
  exact ⟨by linarith, fun v' hv' ↦ le_trans (by linarith) (hvStar_min v' hv')⟩

/-- Bellman optimality principle on walks: every prefix `takeUntil` and suffix `dropUntil` of a
shortest path is itself a shortest path. -/
theorem shortestPath_takeUntil_dropUntil [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {a b u : V} {p : G.Walk a b}
    (hp : p.IsPath) (hpw : p.weight w = G.weightedDist w a b) (hu : u ∈ p.support) :
    ((p.takeUntil u hu).IsPath ∧ (p.takeUntil u hu).weight w = G.weightedDist w a u) ∧
    ((p.dropUntil u hu).IsPath ∧ (p.dropUntil u hu).weight w = G.weightedDist w u b) := by
  have hwn := posEdgeWeight_nonneg hw
  have hp₁_path : (p.takeUntil u hu).IsPath :=
    isPath_iff_nodup.mpr
      ((Walk.support_takeUntil_prefix_support p hu).sublist.nodup (isPath_iff_nodup.mp hp))
  have hp₂_path : (p.dropUntil u hu).IsPath :=
    isPath_iff_nodup.mpr
      ((Walk.support_dropUntil_suffix_support p hu).sublist.nodup (isPath_iff_nodup.mp hp))
  have hsum : (p.takeUntil u hu).weight w + (p.dropUntil u hu).weight w = p.weight w := by
    rw [← Walk.weight_append, Walk.take_spec]
  have h1 : G.weightedDist w a u ≤ (p.takeUntil u hu).weight w := G.weightedDist_le_weight hwn _
  have h2 : G.weightedDist w u b ≤ (p.dropUntil u hu).weight w := G.weightedDist_le_weight hwn _
  have htri := G.weightedDist_triangle hG hwn a u b
  exact ⟨⟨hp₁_path, by linarith⟩, ⟨hp₂_path, by linarith⟩⟩

/-- Under `HasUniqueShortestPaths G w s t`, every shortest path from `s` to a vertex `u ∈ S` of a
shortest-path tree `(S, A)` stays entirely inside `S` and traverses only active edges in `A`. -/
theorem unique_shortestPath_subpath_mem_tree [Finite V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t u : V}
    (huniq : HasUniqueShortestPaths G w s t)
    {S : Finset V} {A : Finset G.edgeSet} (hSPT : IsShortestPathTree G w s S A)
    (hu : u ∈ S) {p : G.Walk s u} (hp : p.IsPath)
    (hpw : p.weight w = G.weightedDist w s u) :
    (∀ x ∈ p.support, x ∈ S) ∧ ∀ e : G.edgeSet, e.1 ∈ p.edges → e ∈ A := by
  let qT := treeUniquePath hSPT.isTree ⟨s, hSPT.root_mem⟩ ⟨u, hu⟩
  let qG : G.Walk s u := qT.map (inducedValHom G S A)
  have hqG_path : qG.IsPath := by
    rw [isPath_iff_nodup]; dsimp only [qG]; rw [Walk.support_map]
    exact (isPath_iff_nodup.mp (treeUniquePath_isPath hSPT.isTree _ _)).map Subtype.val_injective
  have hqG_weight : qG.weight w = G.weightedDist w s u := by
    dsimp only [qG, qT]
    rw [← treeUniquePath_reverse hSPT.isTree ⟨u, hu⟩ ⟨s, hSPT.root_mem⟩, walk_map_reverse,
      Walk.weight_reverse hw.symm,
      ← walk_map_inducedActiveHom_weight_eq hSPT.endpoints_mem hSPT.isTree,
      hSPT.treeDist_eq_weightedDist u hu]
  obtain ⟨_, _, huniq_p⟩ := (hasUniqueShortestPaths_iff.mp huniq).1 u
  have hp_eq : p = qG := (huniq_p p ⟨hp, hpw⟩).trans (huniq_p qG ⟨hqG_path, hqG_weight⟩).symm
  rw [hp_eq]
  refine ⟨?_, ?_⟩
  · intro x hx; dsimp only [qG] at hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨z, _, rfl⟩ := hx; exact z.2
  · intro e he; dsimp only [qG] at he
    rw [Walk.edges_map, List.mem_map] at he
    obtain ⟨s₀, hs₀, hEq⟩ := he
    have hs₀_edge : s₀ ∈ ((activeEdgeGraph G A).induce (S : Set V)).edgeSet :=
      Walk.edges_subset_edgeSet qT hs₀
    rcases s₀ with ⟨a, b⟩
    change (activeEdgeGraph G A).Adj a.1 b.1 at hs₀_edge
    obtain ⟨e', he', he'_eq⟩ := (activeEdgeGraph_adj G A).mp hs₀_edge
    have he_eq : e = e' := Subtype.ext (hEq.symm.trans he'_eq.symm)
    rwa [he_eq]

/-- Under `HasUniqueShortestPaths G w s t`, for any shortest path `p : G.Walk s z` and any vertex
`u ∈ p.support` belonging to a shortest-path tree `(S, A)` rooted at `s`, the prefix
`p.takeUntil u hu_supp` stays inside `S` and uses only edges of `A`. -/
theorem unique_shortestPath_takeUntil_mem_tree [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t u z : V}
    (huniq : HasUniqueShortestPaths G w s t)
    {S : Finset V} {A : Finset G.edgeSet} (hSPT : IsShortestPathTree G w s S A)
    (hu : u ∈ S) {p : G.Walk s z} (hp : p.IsPath)
    (hpw : p.weight w = G.weightedDist w s z) (hu_supp : u ∈ p.support) :
    (∀ x ∈ (p.takeUntil u hu_supp).support, x ∈ S) ∧
      ∀ e : G.edgeSet, e.1 ∈ (p.takeUntil u hu_supp).edges → e ∈ A := by
  have hsub := (shortestPath_takeUntil_dropUntil hG hw hp hpw hu_supp).1
  exact unique_shortestPath_subpath_mem_tree hw huniq hSPT hu hsub.1 hsub.2

/-- Under `HasUniqueShortestPaths G w s t`, no inactive edge `e ∉ A` incident to a vertex `v ∈ S`
of a shortest-path tree `(S, A)` rooted at `s` can be tight (`G.weightedDist w s v <
G.weightedDist w s u + w u v`). -/
theorem weightedDist_lt_add_of_notMem_tree [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t u v : V}
    (huniq : HasUniqueShortestPaths G w s t)
    {S : Finset V} {A : Finset G.edgeSet} (hSPT : IsShortestPathTree G w s S A)
    (hv : v ∈ S) {e : G.edgeSet} (he : e.1 = s(u, v)) (heA : e ∉ A) :
    G.weightedDist w s v < G.weightedDist w s u + w u v := by
  classical
  have hwn := posEdgeWeight_nonneg hw
  have hadj : G.Adj u v := by rw [← G.mem_edgeSet, ← he]; exact e.2
  have htri : G.weightedDist w s v ≤ G.weightedDist w s u + w u v := by
    have h1 := G.weightedDist_triangle hG hwn s u v
    have h2 := G.weightedDist_adj_le hwn hadj
    linarith
  refine lt_of_le_of_ne htri fun hEq ↦ ?_
  obtain ⟨q, hq, hqw⟩ := exists_shortestPath_finite hG hw s u
  by_cases hv_supp : v ∈ q.support
  · have hv_le : G.weightedDist w s v ≤ G.weightedDist w s u := by
      have h1 : G.weightedDist w s v ≤ (q.takeUntil v hv_supp).weight w :=
        G.weightedDist_le_weight hwn _
      have h2 : 0 ≤ (q.dropUntil v hv_supp).weight w := Walk.weight_nonneg hwn _
      have hsum : (q.takeUntil v hv_supp).weight w + (q.dropUntil v hv_supp).weight w =
          q.weight w := by rw [← Walk.weight_append, Walk.take_spec]
      linarith
    have hw_pos : 0 < w u v := hw.pos hadj
    linarith
  · have hq'_path : (q.concat hadj).IsPath := hq.concat hv_supp hadj
    have hq'_weight : (q.concat hadj).weight w = G.weightedDist w s v := by
      rw [Walk.weight_concat, hqw, hEq.symm]
    have hmem := (unique_shortestPath_subpath_mem_tree hw huniq hSPT hv hq'_path hq'_weight).2
    have he_edges : e.1 ∈ (q.concat hadj).edges := by
      rw [Walk.concat_eq_append, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
        List.mem_append]
      exact Or.inr (List.mem_singleton.mpr he)
    exact heA (hmem e he_edges)

end ShortestPathTree

end Papers.arxiv_2005_09152
