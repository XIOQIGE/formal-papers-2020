module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adarsh Srinivasan, N S Narayanaswamy, "The
   Connected Domination Number of Grids", arXiv:2011.11328 (v1),
   https://arxiv.org/abs/2011.11328v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11328.LossAndCorners

/-!
# Basic Excess Lower Bounds for Grid Dominating Sets

Corner-neighborhood disjointness, boundary excess lower bound `4 ≤ excess n m S` for
dominating sets of `rectGridGraph n m` (`4 ≤ n`, `4 ≤ m`), and the `6 ≤ excess n m S + l` bound
for connected dominating sets with `l ≤ 1` when `5 ≤ n` and `5 ≤ m`.

## Main declarations

- `Papers.arxiv_2011_11328.four_le_excess_of_isDominatingSet`: every dominating set `S` of
  `rectGridGraph n m` with `4 ≤ n` and `4 ≤ m` satisfies `4 ≤ excess n m S`.
- `Papers.arxiv_2011_11328.excess_add_leafCount_ge_six_of_five_le`: for `5 ≤ n` and `5 ≤ m`,
  every connected dominating set `S` with `inducedLeafCount S ≤ 1` satisfies
  `6 ≤ excess n m S + inducedLeafCount S`.
- `Papers.arxiv_2011_11328.disjoint_boundary_gridCorners_of_le_five`: when `4 ≤ n`, `4 ≤ m`,
  and `excess n m S + inducedLeafCount S ≤ 5`, `S ∩ gridBoundary n m` is disjoint from
  `gridCorners n m`.

## Source correspondence

- `paper.tex:224-228` (excess part of ): `four_le_excess_of_isDominatingSet`.
- `paper.tex:281-294` ( supporting excess bound for `l ≤ 1`):
  `excess_add_leafCount_ge_six_of_five_le`, `disjoint_boundary_gridCorners_of_le_five`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2011_11328

open Combinatorics.Grid SimpleGraph

/-! ### 1. Corner-Ball Disjointness and `4 ≤ excess` -/

section CornerBalls

/-- Equivalence between neighbor-set `ncard` and graph `degree` on finite graphs. -/
lemma ncard_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : (G.neighborSet u).ncard = G.degree u := by
  have h := Set.ncard_coe_finset (G.neighborFinset u)
  rwa [SimpleGraph.coe_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree] at h

/-- Membership in `closedNeighborFinset` on `rectGridGraph n m` is Manhattan distance `≤ 1`. -/
lemma mem_closedNeighborFinset_iff_dist_le_one {n m : ℕ} (c v : Fin n × Fin m) :
    v ∈ (rectGridGraph n m).closedNeighborFinset c ↔ rectGridDist c v ≤ 1 := by
  rw [SimpleGraph.mem_closedNeighborFinset, rectGridGraph_adj,
    ← rectGridDist_eq_zero (u := v) (v := c), rectGridDist_comm v c]; omega

/-- Closed neighborhoods of corners lie in `gridBoundary n m` whenever `4 ≤ n` and `4 ≤ m`. -/
lemma closedNeighborFinset_corner_subset_gridBoundary {n m : ℕ}
    (hn : 4 ≤ n) (hm : 4 ≤ m) {c : Fin n × Fin m} (hc : c ∈ gridCorners n m) :
    (rectGridGraph n m).closedNeighborFinset c ⊆ gridBoundary n m := fun _ hv ↦ by
  rw [mem_closedNeighborFinset_iff_dist_le_one, rectGridDist_def] at hv
  rw [mem_gridBoundary_iff_coords (by omega) (by omega)]; rw [mem_gridCorners] at hc; omega

private lemma disjoint_closedNeighborFinset_of_dist_ge_three {n m : ℕ}
    {c₁ c₂ : Fin n × Fin m} (hdist : 3 ≤ rectGridDist c₁ c₂) :
    Disjoint ((rectGridGraph n m).closedNeighborFinset c₁)
      ((rectGridGraph n m).closedNeighborFinset c₂) :=
  Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    rw [mem_closedNeighborFinset_iff_dist_le_one] at hv₁ hv₂
    have htri := rectGridDist_triangle c₁ v c₂; rw [rectGridDist_comm v c₂] at htri; omega

private lemma corner_disjoint_closedNeighborFinset {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {a b : Fin n × Fin m} (ha : a ∈ gridCorners n m) (hb : b ∈ gridCorners n m) (hab : a ≠ b) :
    Disjoint ((rectGridGraph n m).closedNeighborFinset a)
      ((rectGridGraph n m).closedNeighborFinset b) := by
  refine disjoint_closedNeighborFinset_of_dist_ge_three ?_
  rw [mem_gridCorners] at ha hb; rw [rectGridDist_def]
  have hne : a.1.1 ≠ b.1.1 ∨ a.2.1 ≠ b.2.1 := by
    by_contra h; push Not at h; exact hab (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  omega

private lemma ne_of_mem_corner_balls {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)} {a b s t : Fin n × Fin m}
    (ha : a ∈ gridCorners n m) (hb : b ∈ gridCorners n m) (hab : a ≠ b)
    (hs : s ∈ S ∩ (rectGridGraph n m).closedNeighborFinset a)
    (ht : t ∈ S ∩ (rectGridGraph n m).closedNeighborFinset b) : s ≠ t := fun h ↦
  Finset.disjoint_left.mp (corner_disjoint_closedNeighborFinset hn hm ha hb hab)
    (Finset.mem_inter.mp hs).2 (h ▸ (Finset.mem_inter.mp ht).2)

/-- Every corner `c` has at least one witness in `S ∩ closedNeighborFinset c` for a dominating
set `S`. -/
lemma exists_mem_inter_closedNeighborFinset {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m))) (c : Fin n × Fin m) :
    (S ∩ (rectGridGraph n m).closedNeighborFinset c).Nonempty := by
  by_cases hc : c ∈ S
  · exact ⟨c, Finset.mem_inter.mpr ⟨hc, SimpleGraph.self_mem_closedNeighborFinset _ _⟩⟩
  · obtain ⟨s, hs, hadj⟩ := hS c hc
    exact ⟨s, Finset.mem_inter.mpr ⟨hs, (SimpleGraph.mem_closedNeighborFinset _ _ _).mpr
      (Or.inr hadj)⟩⟩

/-- Explicit four-element enumeration of `gridCorners n m` when `2 ≤ n` and `2 ≤ m`. -/
lemma gridCorners_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    gridCorners n m = {(⟨0, by omega⟩, ⟨0, by omega⟩),
      (⟨0, by omega⟩, ⟨m - 1, by omega⟩), (⟨n - 1, by omega⟩, ⟨0, by omega⟩),
      (⟨n - 1, by omega⟩, ⟨m - 1, by omega⟩)} := by
  ext v; rw [mem_gridCorners]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
  have := v.1.2; have := v.2.2; omega

/-- Sum over `gridCorners n m` expanded to the four corners for `2 ≤ n` and `2 ≤ m`. -/
lemma sum_gridCorners {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (f : Fin n × Fin m → ℕ) :
    ∑ c ∈ gridCorners n m, f c =
      f (⟨0, by omega⟩, ⟨0, by omega⟩) + f (⟨0, by omega⟩, ⟨m - 1, by omega⟩) +
      f (⟨n - 1, by omega⟩, ⟨0, by omega⟩) + f (⟨n - 1, by omega⟩, ⟨m - 1, by omega⟩) := by
  rw [gridCorners_eq hn hm,
    Finset.sum_insert (by simp [Prod.ext_iff, Fin.ext_iff]; omega),
    Finset.sum_insert (by simp [Prod.ext_iff, Fin.ext_iff]; omega),
    Finset.sum_insert (by simp [Prod.ext_iff, Fin.ext_iff]; omega), Finset.sum_singleton]; omega

/-- Partition of `excess n m S` into the four disjoint corner closed-neighborhood balls and the
remaining boundary `gridBoundary n m \ U`. -/
lemma boundary_excess_partition {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (S : Finset (Fin n × Fin m)) :
    let U := (gridCorners n m).biUnion (rectGridGraph n m).closedNeighborFinset
    excess n m S =
      (∑ c ∈ gridCorners n m, (S ∩ (rectGridGraph n m).closedNeighborFinset c).card) +
        (S ∩ (gridBoundary n m \ U)).card := by
  intro U
  have hsub : U ⊆ gridBoundary n m := Finset.biUnion_subset.mpr fun _ hc ↦
    closedNeighborFinset_corner_subset_gridBoundary hn hm hc
  have heq : S ∩ gridBoundary n m = (S ∩ U) ∪ (S ∩ (gridBoundary n m \ U)) := by
    rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hsub]
  have hdR : Disjoint U (gridBoundary n m \ U) :=
    Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 hx
  have hinter : S ∩ U = (gridCorners n m).biUnion fun c ↦
      S ∩ (rectGridGraph n m).closedNeighborFinset c := by
    ext v; simp only [U, Finset.mem_inter, Finset.mem_biUnion]
    exact ⟨fun ⟨h1, c, hc, h2⟩ ↦ ⟨c, hc, h1, h2⟩, fun ⟨c, hc, h1, h2⟩ ↦ ⟨h1, c, hc, h2⟩⟩
  rw [excess_def, heq,
    Finset.card_union_of_disjoint (hdR.mono Finset.inter_subset_right Finset.inter_subset_right),
    hinter, Finset.card_biUnion]
  exact fun _ ha _ hb hab ↦ (corner_disjoint_closedNeighborFinset hn hm ha hb hab).mono
    Finset.inter_subset_right Finset.inter_subset_right

/-- For `4 ≤ n` and `4 ≤ m`, any dominating set `S` of `rectGridGraph n m` has excess
`4 ≤ excess n m S`. -/
theorem four_le_excess_of_isDominatingSet {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m))) :
    4 ≤ excess n m S := by
  have hpart := boundary_excess_partition hn hm S; dsimp only at hpart
  have hsum : 4 ≤ ∑ c ∈ gridCorners n m,
      (S ∩ (rectGridGraph n m).closedNeighborFinset c).card := calc
    4 = ∑ _ ∈ gridCorners n m, 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, card_gridCorners (by omega) (by omega)]
    _ ≤ _ := Finset.sum_le_sum fun c _ ↦
        Finset.card_pos.mpr (exists_mem_inter_closedNeighborFinset hS c)
  omega

end CornerBalls

/-! ### 2. Boundary Degrees and `5 ≤ n, 5 ≤ m` Excess-Plus-Leaf Bound -/

section ExcessFiveLe

private lemma card_neighborFinset_sdiff_gridBoundary_le {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {v : Fin n × Fin m} (hv : v ∈ gridBoundary n m) :
    ((rectGridGraph n m).neighborFinset v \ gridBoundary n m).card ≤
      if v ∈ gridCorners n m then 0 else 1 := by
  split_ifs with hvC
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro w hw; by_contra hwB
    rw [SimpleGraph.mem_neighborFinset, rectGridGraph_adj, rectGridDist_def] at hw
    rw [mem_gridBoundary_iff_coords (by omega) (by omega)] at hwB
    rw [mem_gridCorners] at hvC; have := w.1.2; have := w.2.2; omega
  · rw [Finset.card_le_one]; intro w₁ hw₁ w₂ hw₂
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, rectGridGraph_adj, rectGridDist_def]
      at hw₁ hw₂
    rw [mem_gridBoundary_iff_coords (by omega) (by omega)] at hv hw₁ hw₂
    rw [mem_gridCorners] at hvC
    have := v.1.2; have := v.2.2
    have := w₁.1.2; have := w₁.2.2; have := w₂.1.2; have := w₂.2.2; ext <;> omega

/-- Induced degree at a boundary vertex `v ∈ S ∩ gridBoundary n m` exceeds its degree inside
`S ∩ gridBoundary n m` by at most `0` (at a corner) or `1` (at a non-corner boundary cell). -/
lemma ncard_neighborSet_induced_le_boundary_add {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)} {v : Fin n × Fin m}
    (hvS : v ∈ S) (hvB : v ∈ S ∩ gridBoundary n m) :
    ((inducedGraph S).neighborSet ⟨v, hvS⟩).ncard ≤
      ((inducedGraph (S ∩ gridBoundary n m)).neighborSet ⟨v, hvB⟩).ncard +
        (if v ∈ gridCorners n m then 0 else 1) := by
  classical
  let B := S ∩ gridBoundary n m
  have hsub : ((inducedGraph S).neighborFinset ⟨v, hvS⟩).map
        ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      ((inducedGraph B).neighborFinset ⟨v, hvB⟩).map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        ((rectGridGraph n m).neighborFinset v \ gridBoundary n m) := fun w hw ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    rw [SimpleGraph.mem_neighborFinset, inducedGraph_adj] at hu
    by_cases hwG : u.1 ∈ gridBoundary n m
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨u.1, Finset.mem_inter.mpr ⟨u.2, hwG⟩⟩,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (inducedGraph_adj.mpr hu), rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hu, hwG⟩)
  have hcard2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_map, Finset.card_map] at hcard2
  rw [ncard_eq_degree, ncard_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  exact hcard2.trans (Nat.add_le_add_left
    (card_neighborFinset_sdiff_gridBoundary_le hn hm (Finset.mem_inter.mp hvB).2) _)

/-- Lower bound on `inducedLeafCount S` from any subset `T ⊆ S` whose elements have degree `≤ 1`
in `inducedGraph S`. -/
lemma card_filter_ncard_le_one_le_inducedLeafCount {n m : ℕ}
    {S : Finset (Fin n × Fin m)} (hconn : (inducedGraph S).Connected) (hcard : 2 ≤ S.card)
    (T : Finset (Fin n × Fin m)) (hTS : T ⊆ S)
    (hdeg : ∀ v (hv : v ∈ T), ((inducedGraph S).neighborSet ⟨v, hTS hv⟩).ncard ≤ 1) :
    T.card ≤ inducedLeafCount S := by
  classical
  rw [inducedLeafCount_def, leafCount_eq_card_filter_degree,
    show T.card = (Finset.univ.filter fun u : S ↦ u.1 ∈ T).card from
      Finset.card_bij (fun v hv ↦ ⟨v, hTS hv⟩) (fun _ hv ↦ by simp [hv])
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun u hu ↦
        ⟨u.1, (Finset.mem_filter.mp hu).2, Subtype.ext rfl⟩]
  refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  have hpos := degree_pos_of_connected hconn hcard u
  have hnc := hdeg u.1 hu; change ((inducedGraph S).neighborSet u).ncard ≤ 1 at hnc
  rw [ncard_eq_degree] at hnc; omega

private lemma empty_boundary_neighbor_gives_leaf {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)} {v : Fin n × Fin m}
    (hvS : v ∈ S) (hvB : v ∈ S ∩ gridBoundary n m)
    (hnone : ∀ w ∈ S ∩ gridBoundary n m, ¬ (rectGridGraph n m).Adj v w) :
    ((inducedGraph S).neighborSet ⟨v, hvS⟩).ncard ≤ 1 := by
  have hbound := ncard_neighborSet_induced_le_boundary_add hn hm hvS hvB
  have hzero : ((inducedGraph (S ∩ gridBoundary n m)).neighborSet ⟨v, hvB⟩).ncard = 0 := by
    rw [Set.ncard_eq_zero]; ext w
    simp only [SimpleGraph.mem_neighborSet, inducedGraph_adj, Set.mem_empty_iff_false, iff_false]
    exact hnone w.1 w.2
  rw [hzero] at hbound; split_ifs at hbound <;> omega

/-- An isolated vertex in `S ∩ gridBoundary n m` forces at least one leaf in `inducedGraph S`. -/
lemma le_inducedLeafCount_of_no_boundary_nbr {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)} (hconn : (inducedGraph S).Connected) (hcard : 2 ≤ S.card)
    {v : Fin n × Fin m} (hvB : v ∈ S ∩ gridBoundary n m)
    (hnone : ∀ w ∈ S ∩ gridBoundary n m, ¬ (rectGridGraph n m).Adj v w) :
    1 ≤ inducedLeafCount S := by
  have hvS := (Finset.mem_inter.mp hvB).1
  simpa using card_filter_ncard_le_one_le_inducedLeafCount hconn hcard {v}
    (Finset.singleton_subset_iff.mpr hvS) fun w hw ↦
      (Finset.mem_singleton.mp hw) ▸ empty_boundary_neighbor_gives_leaf hn hm hvS hvB hnone

private lemma mem_R_of_adj_cornerBall {n m : ℕ} (hn : 5 ≤ n) (hm : 5 ≤ m)
    {c s w : Fin n × Fin m} (hc : c ∈ gridCorners n m)
    (hs : s ∈ (rectGridGraph n m).closedNeighborFinset c)
    (hwB : w ∈ gridBoundary n m) (hwC : w ∉ (rectGridGraph n m).closedNeighborFinset c)
    (hadj : (rectGridGraph n m).Adj s w) :
    w ∈ gridBoundary n m \
      (gridCorners n m).biUnion (rectGridGraph n m).closedNeighborFinset := by
  refine Finset.mem_sdiff.mpr ⟨hwB, fun hmem ↦ ?_⟩
  obtain ⟨c', hc', hw'⟩ := Finset.mem_biUnion.mp hmem
  have hne : c' ≠ c := fun h ↦ hwC (h ▸ hw')
  rw [mem_gridCorners] at hc hc'
  have hdist : 4 ≤ rectGridDist c c' := by
    rw [rectGridDist_def]
    have : c.1.1 ≠ c'.1.1 ∨ c.2.1 ≠ c'.2.1 := by
      by_contra h; push Not at h; exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2)).symm
    omega
  rw [mem_closedNeighborFinset_iff_dist_le_one] at hs hw'; rw [rectGridGraph_adj] at hadj
  have := rectGridDist_triangle c s w; have := rectGridDist_triangle c w c'
  rw [rectGridDist_comm w c'] at *; omega

/-- For `5 ≤ n` and `5 ≤ m`, any connected dominating set `S` with `inducedLeafCount S ≤ 1`
satisfies `6 ≤ excess n m S + inducedLeafCount S`. -/
theorem excess_add_leafCount_ge_six_of_five_le {n m : ℕ} (hn : 5 ≤ n) (hm : 5 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    (hleaf : inducedLeafCount S ≤ 1) :
    6 ≤ excess n m S + inducedLeafCount S := by
  by_contra hlt
  have hsum : excess n m S + inducedLeafCount S ≤ 5 := by omega
  have hconnS : (inducedGraph S).Connected := by rw [inducedGraph_def]; exact hS.1
  have h4ex := four_le_excess_of_isDominatingSet (by omega) (by omega) hS.2
  have hS_card : 4 ≤ S.card := by
    rw [excess_def] at h4ex; exact h4ex.trans (Finset.card_le_card Finset.inter_subset_left)
  let c₁ : Fin n × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c₂ : Fin n × Fin m := (⟨0, by omega⟩, ⟨m - 1, by omega⟩)
  let c₃ : Fin n × Fin m := (⟨n - 1, by omega⟩, ⟨0, by omega⟩)
  let c₄ : Fin n × Fin m := (⟨n - 1, by omega⟩, ⟨m - 1, by omega⟩)
  let U := (gridCorners n m).biUnion (rectGridGraph n m).closedNeighborFinset
  let R := gridBoundary n m \ U
  have hpart := boundary_excess_partition (by omega) (by omega) S; dsimp only at hpart
  rw [sum_gridCorners (by omega) (by omega)] at hpart
  let k₁ := (S ∩ (rectGridGraph n m).closedNeighborFinset c₁).card
  let k₂ := (S ∩ (rectGridGraph n m).closedNeighborFinset c₂).card
  let k₃ := (S ∩ (rectGridGraph n m).closedNeighborFinset c₃).card
  let k₄ := (S ∩ (rectGridGraph n m).closedNeighborFinset c₄).card
  change excess n m S = k₁ + k₂ + k₃ + k₄ + (S ∩ R).card at hpart
  have hc₁ : c₁ ∈ gridCorners n m := by rw [mem_gridCorners]; simp [c₁]
  have hc₂ : c₂ ∈ gridCorners n m := by rw [mem_gridCorners]; simp [c₂]; omega
  have hc₃ : c₃ ∈ gridCorners n m := by rw [mem_gridCorners]; simp [c₃]; omega
  obtain ⟨s₁, hs₁⟩ := exists_mem_inter_closedNeighborFinset hS.2 c₁
  obtain ⟨s₂, hs₂⟩ := exists_mem_inter_closedNeighborFinset hS.2 c₂
  obtain ⟨s₃, hs₃⟩ := exists_mem_inter_closedNeighborFinset hS.2 c₃
  obtain ⟨s₄, hs₄⟩ := exists_mem_inter_closedNeighborFinset hS.2 c₄
  have hk_pos : 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ 1 ≤ k₃ ∧ 1 ≤ k₄ :=
    ⟨Finset.card_pos.mpr ⟨s₁, hs₁⟩, Finset.card_pos.mpr ⟨s₂, hs₂⟩,
     Finset.card_pos.mpr ⟨s₃, hs₃⟩, Finset.card_pos.mpr ⟨s₄, hs₄⟩⟩
  have hne_adj_of_ball : ∀ {c s : Fin n × Fin m} (hc : c ∈ gridCorners n m)
      (hs_mem : s ∈ S ∩ (rectGridGraph n m).closedNeighborFinset c)
      (hcard1 : (S ∩ (rectGridGraph n m).closedNeighborFinset c).card = 1)
      (hR : ∀ w ∈ S ∩ R, ¬ (rectGridGraph n m).Adj s w),
      ((inducedGraph S).neighborSet ⟨s, (Finset.mem_inter.mp hs_mem).1⟩).ncard ≤ 1 := by
    intro c s hc hs_mem hcard1 hR
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    obtain rfl : s = x := Finset.mem_singleton.mp (hx ▸ hs_mem)
    have hm_mem := Finset.mem_inter.mp hs_mem
    refine empty_boundary_neighbor_gives_leaf (by omega) (by omega) hm_mem.1
      (Finset.mem_inter.mpr ⟨hm_mem.1, closedNeighborFinset_corner_subset_gridBoundary
        (by omega) (by omega) hc hm_mem.2⟩) fun w hw hadj ↦ ?_
    by_cases hwC : w ∈ (rectGridGraph n m).closedNeighborFinset c
    · have hw_i : w ∈ S ∩ (rectGridGraph n m).closedNeighborFinset c :=
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩
      rw [hx, Finset.mem_singleton] at hw_i; exact hadj.ne hw_i.symm
    · exact hR w (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
        mem_R_of_adj_cornerBall hn hm hc hm_mem.2 (Finset.mem_inter.mp hw).2 hwC hadj⟩) hadj
  by_cases hR0 : (S ∩ R).card = 0
  · have hR_empty : S ∩ R = ∅ := Finset.card_eq_zero.mp hR0
    have htwo : ∀ {ca cb sa sb : Fin n × Fin m}, ca ∈ gridCorners n m → cb ∈ gridCorners n m →
        ca ≠ cb → sa ∈ S ∩ (rectGridGraph n m).closedNeighborFinset ca →
        sb ∈ S ∩ (rectGridGraph n m).closedNeighborFinset cb →
        (S ∩ (rectGridGraph n m).closedNeighborFinset ca).card = 1 →
        (S ∩ (rectGridGraph n m).closedNeighborFinset cb).card = 1 → False := by
      intro ca cb sa sb hca hcb hne_c hsa hsb h1a h1b
      have hne := ne_of_mem_corner_balls (by omega) (by omega) hca hcb hne_c hsa hsb
      have hnoR : ∀ x w : Fin n × Fin m, w ∈ S ∩ R → ¬ (rectGridGraph n m).Adj x w :=
        fun _ _ hw _ ↦ absurd (hR_empty ▸ hw) (Finset.notMem_empty _)
      have h2le : ({sa, sb} : Finset (Fin n × Fin m)).card ≤ inducedLeafCount S := by
        refine card_filter_ncard_le_one_le_inducedLeafCount hconnS (by omega) {sa, sb}
          (Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp hsa).1,
            Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hsb).1⟩) fun v hv ↦ ?_
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hne_adj_of_ball hca hsa h1a (hnoR _)
        · obtain rfl := Finset.mem_singleton.mp hv'
          exact hne_adj_of_ball hcb hsb h1b (hnoR _)
      rw [Finset.card_pair hne] at h2le; omega
    rcases (by omega : (k₁ = 1 ∧ k₂ = 1) ∨ (k₁ = 1 ∧ k₃ = 1) ∨ (k₂ = 1 ∧ k₃ = 1)) with
        ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
    · exact htwo hc₁ hc₂ (by simp [c₁, c₂, Prod.ext_iff, Fin.ext_iff]; omega) hs₁ hs₂ h1a h1b
    · exact htwo hc₁ hc₃ (by simp [c₁, c₃, Prod.ext_iff, Fin.ext_iff]; omega) hs₁ hs₃ h1a h1b
    · exact htwo hc₂ hc₃ (by simp [c₂, c₃, Prod.ext_iff, Fin.ext_iff]; omega) hs₂ hs₃ h1a h1b
  · have hR1 : (S ∩ R).card = 1 := by omega
    have hleaf0 : inducedLeafCount S = 0 := by omega
    have hk123 : k₁ = 1 ∧ k₂ = 1 ∧ k₃ = 1 := by omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hR1
    have hrB : r ∈ gridBoundary n m :=
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hr ▸ Finset.mem_singleton_self r)).2).1
    rw [mem_gridBoundary_iff_coords (by omega) (by omega)] at hrB
    have hnot : ∀ {c s : Fin n × Fin m}, c ∈ gridCorners n m →
        s ∈ S ∩ (rectGridGraph n m).closedNeighborFinset c →
        (S ∩ (rectGridGraph n m).closedNeighborFinset c).card = 1 →
        ¬ (rectGridGraph n m).Adj s r → False := fun {c s} hc hs h1 hnr ↦ by
      have hnc := hne_adj_of_ball hc hs h1 fun w hw hadj ↦
        hnr ((Finset.mem_singleton.mp (hr ▸ hw)) ▸ hadj)
      have h1le := card_filter_ncard_le_one_le_inducedLeafCount hconnS (by omega) {s}
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hs).1) fun w hw ↦
          (Finset.mem_singleton.mp hw) ▸ hnc
      rw [Finset.card_singleton] at h1le; omega
    have hdist : ∀ {c s : Fin n × Fin m},
        s ∈ S ∩ (rectGridGraph n m).closedNeighborFinset c → rectGridDist c s ≤ 1 := fun hs ↦
      (mem_closedNeighborFinset_iff_dist_le_one _ _).mp (Finset.mem_inter.mp hs).2
    have hd₁ := hdist hs₁; have hd₂ := hdist hs₂; have hd₃ := hdist hs₃
    rw [rectGridDist_def] at hd₁ hd₂ hd₃; dsimp only [c₁, c₂, c₃] at hd₁ hd₂ hd₃
    rcases hrB with hr0 | hrn | hc0 | hcm
    · exact hnot hc₃ hs₃ hk123.2.2 fun h ↦ by rw [rectGridGraph_adj, rectGridDist_def] at h; omega
    · exact hnot hc₁ hs₁ hk123.1 fun h ↦ by rw [rectGridGraph_adj, rectGridDist_def] at h; omega
    · exact hnot hc₂ hs₂ hk123.2.1 fun h ↦ by rw [rectGridGraph_adj, rectGridDist_def] at h; omega
    · exact hnot hc₁ hs₁ hk123.1 fun h ↦ by rw [rectGridGraph_adj, rectGridDist_def] at h; omega

/-- When `4 ≤ n`, `4 ≤ m`, and `excess n m S + inducedLeafCount S ≤ 5`, the boundary vertices in
`S` are disjoint from `gridCorners n m`. -/
lemma disjoint_boundary_gridCorners_of_le_five {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    (hsum : excess n m S + inducedLeafCount S ≤ 5) :
    Disjoint (S ∩ gridBoundary n m) (gridCorners n m) := by
  classical
  have hconnS : (inducedGraph S).Connected := by rw [inducedGraph_def]; exact hS.1
  have h4ex := four_le_excess_of_isDominatingSet hn hm hS.2
  have hS_card : 4 ≤ S.card := by
    rw [excess_def] at h4ex; exact h4ex.trans (Finset.card_le_card Finset.inter_subset_left)
  let B := S ∩ gridBoundary n m
  have hB_le : B.card + inducedLeafCount S ≤ 5 := by rw [← excess_def]; exact hsum
  rw [Finset.disjoint_right]; intro c hcC hcB
  let other : Finset (Fin n × Fin m) := (gridCorners n m).erase c
  have hdisj_ball : ∀ {a b : Fin n × Fin m}, a ∈ gridCorners n m → b ∈ gridCorners n m →
      a ≠ b → Disjoint (S ∩ (rectGridGraph n m).closedNeighborFinset a)
        (S ∩ (rectGridGraph n m).closedNeighborFinset b) := fun ha hb hab ↦
    (corner_disjoint_closedNeighborFinset hn hm ha hb hab).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have h3le_diff : 3 ≤ (B \ (S ∩ (rectGridGraph n m).closedNeighborFinset c)).card := calc
    3 = ∑ _ ∈ other, 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hcC,
          card_gridCorners (by omega) (by omega)]
    _ ≤ ∑ c' ∈ other, (S ∩ (rectGridGraph n m).closedNeighborFinset c').card :=
        Finset.sum_le_sum fun c' _ ↦
          Finset.card_pos.mpr (exists_mem_inter_closedNeighborFinset hS.2 c')
    _ = (other.biUnion fun c' ↦ S ∩ (rectGridGraph n m).closedNeighborFinset c').card :=
        (Finset.card_biUnion fun a ha b hb hab ↦
          hdisj_ball (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2 hab).symm
    _ ≤ (B \ (S ∩ (rectGridGraph n m).closedNeighborFinset c)).card := Finset.card_le_card
        fun w hw ↦ by
          obtain ⟨c', hc', hw'⟩ := Finset.mem_biUnion.mp hw
          have hc'C := (Finset.mem_erase.mp hc').2
          exact Finset.mem_sdiff.mpr ⟨Finset.inter_subset_inter Finset.Subset.rfl
            (closedNeighborFinset_corner_subset_gridBoundary hn hm hc'C) hw',
            Finset.disjoint_right.mp (hdisj_ball hcC hc'C (Finset.mem_erase.mp hc').1.symm) hw'⟩
  have hB_split := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter
    Finset.Subset.rfl (closedNeighborFinset_corner_subset_gridBoundary hn hm hcC) :
      S ∩ (rectGridGraph n m).closedNeighborFinset c ⊆ B)
  change (B \ (S ∩ (rectGridGraph n m).closedNeighborFinset c)).card +
    (S ∩ (rectGridGraph n m).closedNeighborFinset c).card = B.card at hB_split
  have hcS : c ∈ S := (Finset.mem_inter.mp hcB).1
  have hdeg_le : (inducedGraph S).degree ⟨c, hcS⟩ ≤
      (S ∩ (rectGridGraph n m).closedNeighborFinset c).card - 1 := by
    have h := Finset.card_le_card (show ((inducedGraph S).neighborFinset ⟨c, hcS⟩).map
        ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        (S ∩ (rectGridGraph n m).closedNeighborFinset c).erase c from fun w hw ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
      rw [SimpleGraph.mem_neighborFinset, inducedGraph_adj] at hu
      exact Finset.mem_erase.mpr ⟨hu.ne.symm, Finset.mem_inter.mpr
        ⟨u.2, (SimpleGraph.mem_closedNeighborFinset _ _ _).mpr (Or.inr hu)⟩⟩)
    rwa [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem
      (Finset.mem_inter.mpr ⟨hcS, SimpleGraph.self_mem_closedNeighborFinset _ _⟩)] at h
  have hpos := degree_pos_of_connected hconnS (by omega) ⟨c, hcS⟩
  have h1le := card_filter_ncard_le_one_le_inducedLeafCount hconnS (by omega) {c}
    (Finset.singleton_subset_iff.mpr hcS) fun w hw ↦ by
      obtain rfl := Finset.mem_singleton.mp hw; rw [ncard_eq_degree]; omega
  rw [Finset.card_singleton] at h1le; omega

end ExcessFiveLe

end Papers.arxiv_2011_11328
