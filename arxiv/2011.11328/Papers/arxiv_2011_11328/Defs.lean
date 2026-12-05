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

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.Domination.StepDomination
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Connected Domination in Rectangular Grids

Canonical carriers and combinatorial invariants for finite $n \times m$ rectangular grid graphs
`Combinatorics.Grid.rectGridGraph n m` (`arXiv:2011.11328v1`, Section 1.1 and Section 2.2):
ambient embedding into the padded $(n+2) \times (m+2)$ grid, vertex and total loss functions
$\ell(v)$ and $\ell(S)$, grid boundary and corner sets, excess function $e(S)$, and subgraph
leaf, bend, degree-$3$, and degree-$4$ vertex counts.

## Main declarations

- `Papers.arxiv_2011_11328.gridAmbientEmbed`, `Papers.arxiv_2011_11328.ambientSet`:
  canonical graph embedding of $G_{n,m}$ into $G'_{n,m} = \mathrm{rectGridGraph}\,(n+2)\,(m+2)$.
- `Papers.arxiv_2011_11328.vertexLoss`, `Papers.arxiv_2011_11328.loss`: vertex loss
  $\ell(v) = |N_{G'}[v] \cap S| - 1$ and total loss $\ell(S) = \sum_{v \in N_{G'}[S]} \ell(v)$.
- `Papers.arxiv_2011_11328.gridBoundary`, `Papers.arxiv_2011_11328.gridCorners`,
  `Papers.arxiv_2011_11328.excess`, `Papers.arxiv_2011_11328.cornerCount`: boundary vertices
  (degree $\le 3$ in $G_{n,m}$), the four corners, excess $e(S)$, and corner count $c(S)$.
- `Papers.arxiv_2011_11328.leafCount`, `Papers.arxiv_2011_11328.IsBend`,
  `Papers.arxiv_2011_11328.bendCount`, `Papers.arxiv_2011_11328.degThreeCount`,
  `Papers.arxiv_2011_11328.degFourCount`, and `induced*` specializations on $G[S]$.

## Source correspondence

- `paper.tex:60-64`: grid graph $G_{n,m}$, ambient grid $G'$, loss $\ell(v)$, $\ell(S)$,
  boundary, and excess $e(S)$.
- `paper.tex:136-138`: leaves $l$, bends $d_2$, degree-$3$ joins $d_3$, and degree-$4$ joins $d_4$.

## Formalization Notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2011_11328

open Combinatorics.Grid SimpleGraph

/-! ### 1. Ambient Grid Embedding -/

section AmbientEmbedding

/-- Canonical graph embedding of the $n \times m$ grid graph `rectGridGraph n m` into the padded
$(n + 2) \times (m + 2)$ ambient grid graph `rectGridGraph (n + 2) (m + 2)` via
$(i, j) \mapsto (i + 1, j + 1)$. -/
def gridAmbientEmbed (n m : ℕ) : rectGridGraph n m ↪g rectGridGraph (n + 2) (m + 2) where
  toFun u := (⟨u.1.1 + 1, by omega⟩, ⟨u.2.1 + 1, by omega⟩)
  inj' u v h := by
    have h1 := congrArg (fun x : Fin (n + 2) × Fin (m + 2) ↦ x.1.1) h
    have h2 := congrArg (fun x : Fin (n + 2) × Fin (m + 2) ↦ x.2.1) h
    dsimp only at h1 h2
    ext <;> omega
  map_rel_iff' {u v} := by
    simp only [rectGridGraph_adj, rectGridDist_def]
    change (((u.1.1 + 1 : ℕ) : ℤ) - ((v.1.1 + 1 : ℕ) : ℤ)).natAbs +
        (((u.2.1 + 1 : ℕ) : ℤ) - ((v.2.1 + 1 : ℕ) : ℤ)).natAbs = 1 ↔
      ((u.1.1 : ℤ) - (v.1.1 : ℤ)).natAbs + ((u.2.1 : ℤ) - (v.2.1 : ℤ)).natAbs = 1
    omega

lemma gridAmbientEmbed_apply (n m : ℕ) (u : Fin n × Fin m) :
    gridAmbientEmbed n m u = (⟨u.1.1 + 1, by omega⟩, ⟨u.2.1 + 1, by omega⟩) := by
  unfold gridAmbientEmbed; rfl

@[simp, grind =] lemma fst_gridAmbientEmbed (n m : ℕ) (u : Fin n × Fin m) :
    ((gridAmbientEmbed n m u).1 : ℕ) = u.1.1 + 1 := by
  rw [gridAmbientEmbed_apply]

@[simp, grind =] lemma snd_gridAmbientEmbed (n m : ℕ) (u : Fin n × Fin m) :
    ((gridAmbientEmbed n m u).2 : ℕ) = u.2.1 + 1 := by
  rw [gridAmbientEmbed_apply]

lemma gridAmbientEmbed_inj {n m : ℕ} {u v : Fin n × Fin m} :
    gridAmbientEmbed n m u = gridAmbientEmbed n m v ↔ u = v :=
  (gridAmbientEmbed n m).injective.eq_iff

lemma gridAmbientEmbed_adj {n m : ℕ} {u v : Fin n × Fin m} :
    (rectGridGraph (n + 2) (m + 2)).Adj (gridAmbientEmbed n m u) (gridAmbientEmbed n m v) ↔
      (rectGridGraph n m).Adj u v :=
  (gridAmbientEmbed n m).map_rel_iff

/-- Characterization of the range of `gridAmbientEmbed n m` inside `Fin (n + 2) × Fin (m + 2)`. -/
theorem mem_range_gridAmbientEmbed_iff {n m : ℕ} (w : Fin (n + 2) × Fin (m + 2)) :
    w ∈ Set.range (gridAmbientEmbed n m) ↔
      0 < w.1.1 ∧ w.1.1 + 1 < n + 2 ∧ 0 < w.2.1 ∧ w.2.1 + 1 < m + 2 := by
  constructor
  · rintro ⟨u, rfl⟩
    simp only [fst_gridAmbientEmbed, snd_gridAmbientEmbed]
    have hu1 := u.1.2
    have hu2 := u.2.2
    omega
  · rintro ⟨h1l, h1r, h2l, h2r⟩
    refine ⟨(⟨w.1.1 - 1, by omega⟩, ⟨w.2.1 - 1, by omega⟩), ?_⟩
    ext <;> simp only [fst_gridAmbientEmbed, snd_gridAmbientEmbed] <;> omega

/-- Every embedded cell `gridAmbientEmbed n m u` lies strictly in the interior of
`rectGridGraph (n + 2) (m + 2)`. -/
theorem rectGridGraph_degree_gridAmbientEmbed (n m : ℕ) (u : Fin n × Fin m) :
    (rectGridGraph (n + 2) (m + 2)).degree (gridAmbientEmbed n m u) = 4 := by
  have hcard :
      ((rectGridGraph (n + 2) (m + 2)).neighborFinset (gridAmbientEmbed n m u)).card = 4 := by
    let up : Fin (n + 2) × Fin (m + 2) := (⟨u.1.1, by omega⟩, ⟨u.2.1 + 1, by omega⟩)
    let dn : Fin (n + 2) × Fin (m + 2) := (⟨u.1.1 + 2, by omega⟩, ⟨u.2.1 + 1, by omega⟩)
    let lf : Fin (n + 2) × Fin (m + 2) := (⟨u.1.1 + 1, by omega⟩, ⟨u.2.1, by omega⟩)
    let rt : Fin (n + 2) × Fin (m + 2) := (⟨u.1.1 + 1, by omega⟩, ⟨u.2.1 + 2, by omega⟩)
    have heq : (rectGridGraph (n + 2) (m + 2)).neighborFinset (gridAmbientEmbed n m u) =
        ({up, dn, lf, rt} : Finset (Fin (n + 2) × Fin (m + 2))) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, rectGridGraph_adj_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
        fst_gridAmbientEmbed, snd_gridAmbientEmbed, up, dn, lf, rt]
      omega
    rw [heq]
    have h1 : up ∉ ({dn, lf, rt} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
        up, dn, lf, rt]
      omega
    have h2 : dn ∉ ({lf, rt} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, dn, lf, rt]
      omega
    have h3 : lf ∉ ({rt} : Finset _) := by
      simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, lf, rt]
      omega
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact hcard

/-- Every embedded cell has closed neighborhood of cardinality `5` in
`rectGridGraph (n + 2) (m + 2)`. -/
theorem card_closedNeighborFinset_gridAmbientEmbed (n m : ℕ) (u : Fin n × Fin m) :
    ((rectGridGraph (n + 2) (m + 2)).closedNeighborFinset (gridAmbientEmbed n m u)).card = 5 := by
  classical
  rw [SimpleGraph.closedNeighborFinset_def, Finset.card_insert_of_notMem]
  · rw [SimpleGraph.card_neighborFinset_eq_degree, rectGridGraph_degree_gridAmbientEmbed]
  · simp

end AmbientEmbedding

/-! ### 2. Boundary, Corners, Excess, and Loss Function -/

section LossAndExcess

/-- The image of `S : Finset (Fin n × Fin m)` inside the padded ambient grid
`Fin (n + 2) × Fin (m + 2)`. -/
def ambientSet (n m : ℕ) (S : Finset (Fin n × Fin m)) :
    Finset (Fin (n + 2) × Fin (m + 2)) :=
  S.map (gridAmbientEmbed n m).toEmbedding

lemma ambientSet_def (n m : ℕ) (S : Finset (Fin n × Fin m)) :
    ambientSet n m S = S.map (gridAmbientEmbed n m).toEmbedding := by
  unfold ambientSet; rfl

@[simp, grind =] lemma mem_ambientSet {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {w : Fin (n + 2) × Fin (m + 2)} :
    w ∈ ambientSet n m S ↔ ∃ u ∈ S, gridAmbientEmbed n m u = w := by
  simp [ambientSet]

@[simp, grind =] lemma card_ambientSet {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    (ambientSet n m S).card = S.card := by
  simp [ambientSet]

/-- Exact vertex degree formula in `rectGridGraph n m` for all `n, m : ℕ`. -/
theorem rectGridGraph_degree_eq {n m : ℕ} (v : Fin n × Fin m) :
    (rectGridGraph n m).degree v =
      (if 0 < v.1.1 then 1 else 0) + (if v.1.1 + 1 < n then 1 else 0) +
      (if 0 < v.2.1 then 1 else 0) + (if v.2.1 + 1 < m then 1 else 0) := by
  have hcard : ((rectGridGraph n m).neighborFinset v).card =
      (if 0 < v.1.1 then 1 else 0) + (if v.1.1 + 1 < n then 1 else 0) +
      (if 0 < v.2.1 then 1 else 0) + (if v.2.1 + 1 < m then 1 else 0) := by
    let s1 : Finset (Fin n × Fin m) :=
      if h : 0 < v.1.1 then {(⟨v.1.1 - 1, by omega⟩, v.2)} else ∅
    let s2 : Finset (Fin n × Fin m) :=
      if h : v.1.1 + 1 < n then {(⟨v.1.1 + 1, h⟩, v.2)} else ∅
    let s3 : Finset (Fin n × Fin m) :=
      if h : 0 < v.2.1 then {(v.1, ⟨v.2.1 - 1, by omega⟩)} else ∅
    let s4 : Finset (Fin n × Fin m) :=
      if h : v.2.1 + 1 < m then {(v.1, ⟨v.2.1 + 1, h⟩)} else ∅
    have h1_mem (w : Fin n × Fin m) : w ∈ s1 ↔ w.2 = v.2 ∧ w.1.1 + 1 = v.1.1 := by
      dsimp only [s1]
      split_ifs with h
      · simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]; omega
      · simp only [Finset.notMem_empty, false_iff, not_and]; intro _; omega
    have h2_mem (w : Fin n × Fin m) : w ∈ s2 ↔ w.2 = v.2 ∧ v.1.1 + 1 = w.1.1 := by
      dsimp only [s2]
      split_ifs with h
      · simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]; omega
      · have hw1 := w.1.2
        simp only [Finset.notMem_empty, false_iff, not_and]; intro _; omega
    have h3_mem (w : Fin n × Fin m) : w ∈ s3 ↔ w.1 = v.1 ∧ w.2.1 + 1 = v.2.1 := by
      dsimp only [s3]
      split_ifs with h
      · simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]; omega
      · simp only [Finset.notMem_empty, false_iff, not_and]; intro _; omega
    have h4_mem (w : Fin n × Fin m) : w ∈ s4 ↔ w.1 = v.1 ∧ v.2.1 + 1 = w.2.1 := by
      dsimp only [s4]
      split_ifs with h
      · simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]; omega
      · have hw2 := w.2.2
        simp only [Finset.notMem_empty, false_iff, not_and]; intro _; omega
    have heq : (rectGridGraph n m).neighborFinset v = s1 ∪ s2 ∪ s3 ∪ s4 := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, rectGridGraph_adj_iff,
        Finset.mem_union, Finset.mem_union, Finset.mem_union,
        h1_mem, h2_mem, h3_mem, h4_mem, Fin.ext_iff, Fin.ext_iff]
      omega
    have hd12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]; intro w
      rw [h1_mem, h2_mem]; omega
    have hd123 : Disjoint (s1 ∪ s2) s3 := by
      rw [Finset.disjoint_left]; intro w
      rw [Finset.mem_union, h1_mem, h2_mem, h3_mem, Fin.ext_iff]; omega
    have hd1234 : Disjoint (s1 ∪ s2 ∪ s3) s4 := by
      rw [Finset.disjoint_left]; intro w
      rw [Finset.mem_union, Finset.mem_union, h1_mem, h2_mem, h3_mem, h4_mem, Fin.ext_iff]; omega
    rw [heq, Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12]
    have hc1 : s1.card = if 0 < v.1.1 then 1 else 0 := by dsimp [s1]; split_ifs <;> simp
    have hc2 : s2.card = if v.1.1 + 1 < n then 1 else 0 := by dsimp [s2]; split_ifs <;> simp
    have hc3 : s3.card = if 0 < v.2.1 then 1 else 0 := by dsimp [s3]; split_ifs <;> simp
    have hc4 : s4.card = if v.2.1 + 1 < m then 1 else 0 := by dsimp [s4]; split_ifs <;> simp
    rw [hc1, hc2, hc3, hc4]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact hcard

/-- The boundary of `rectGridGraph n m`: vertices of degree at most `3` in `rectGridGraph n m`. -/
def gridBoundary (n m : ℕ) : Finset (Fin n × Fin m) :=
  Finset.univ.filter fun v ↦ (rectGridGraph n m).degree v ≤ 3

lemma gridBoundary_def (n m : ℕ) :
    gridBoundary n m = Finset.univ.filter fun v ↦ (rectGridGraph n m).degree v ≤ 3 := by
  unfold gridBoundary; rfl

@[simp, grind =] lemma mem_gridBoundary {n m : ℕ} {v : Fin n × Fin m} :
    v ∈ gridBoundary n m ↔ (rectGridGraph n m).degree v ≤ 3 := by
  simp [gridBoundary]

/-- Coordinate characterization of `gridBoundary n m` for `2 ≤ n, 2 ≤ m`. -/
theorem mem_gridBoundary_iff_coords {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (v : Fin n × Fin m) :
    v ∈ gridBoundary n m ↔
      v.1.1 = 0 ∨ v.1.1 + 1 = n ∨ v.2.1 = 0 ∨ v.2.1 + 1 = m := by
  rw [mem_gridBoundary, rectGridGraph_degree_eq]
  have h1 : v.1.1 < n := v.1.2
  have h2 : v.2.1 < m := v.2.2
  split_ifs <;> omega

/-- The corner vertices of `rectGridGraph n m`. -/
def gridCorners (n m : ℕ) : Finset (Fin n × Fin m) :=
  Finset.univ.filter fun v ↦ (v.1.1 = 0 ∨ v.1.1 + 1 = n) ∧ (v.2.1 = 0 ∨ v.2.1 + 1 = m)

lemma gridCorners_def (n m : ℕ) :
    gridCorners n m =
      Finset.univ.filter fun v ↦ (v.1.1 = 0 ∨ v.1.1 + 1 = n) ∧ (v.2.1 = 0 ∨ v.2.1 + 1 = m) := by
  unfold gridCorners; rfl

@[simp, grind =] lemma mem_gridCorners {n m : ℕ} {v : Fin n × Fin m} :
    v ∈ gridCorners n m ↔ (v.1.1 = 0 ∨ v.1.1 + 1 = n) ∧ (v.2.1 = 0 ∨ v.2.1 + 1 = m) := by
  simp [gridCorners]

/-- Every corner lies in the boundary `gridBoundary n m`. -/
theorem gridCorners_subset_gridBoundary (n m : ℕ) : gridCorners n m ⊆ gridBoundary n m := by
  intro v hv
  rw [mem_gridCorners] at hv
  rw [mem_gridBoundary, rectGridGraph_degree_eq]
  have h1 : v.1.1 < n := v.1.2
  have h2 : v.2.1 < m := v.2.2
  rcases hv with ⟨hrow, hcol⟩
  split_ifs <;> omega

/-- When `2 ≤ n` and `2 ≤ m`, corners are precisely the vertices of degree at most `2`
(in fact degree `2`). -/
theorem mem_gridCorners_iff_degree_le_two {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (v : Fin n × Fin m) :
    v ∈ gridCorners n m ↔ (rectGridGraph n m).degree v ≤ 2 := by
  rw [mem_gridCorners, rectGridGraph_degree_eq]
  have h1 : v.1.1 < n := v.1.2
  have h2 : v.2.1 < m := v.2.2
  split_ifs <;> omega

/-- When `2 ≤ n` and `2 ≤ m`, there are exactly `4` corners in `gridCorners n m`. -/
theorem card_gridCorners {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (gridCorners n m).card = 4 := by
  let c00 : Fin n × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c0m : Fin n × Fin m := (⟨0, by omega⟩, ⟨m - 1, by omega⟩)
  let cn0 : Fin n × Fin m := (⟨n - 1, by omega⟩, ⟨0, by omega⟩)
  let cnm : Fin n × Fin m := (⟨n - 1, by omega⟩, ⟨m - 1, by omega⟩)
  have heq : gridCorners n m = {c00, c0m, cn0, cnm} := by
    ext v
    rw [mem_gridCorners]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
      c00, c0m, cn0, cnm]
    have hv1 := v.1.2
    have hv2 := v.2.2
    omega
  rw [heq]
  have h1 : c00 ∉ ({c0m, cn0, cnm} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
      c00, c0m, cn0, cnm]
    omega
  have h2 : c0m ∉ ({cn0, cnm} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
      c0m, cn0, cnm]
    omega
  have h3 : cn0 ∉ ({cnm} : Finset _) := by
    simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, cn0, cnm]
    omega
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- The **excess function** $e(S) = |S \cap \partial G_{n,m}|$. -/
def excess (n m : ℕ) (S : Finset (Fin n × Fin m)) : ℕ :=
  (S ∩ gridBoundary n m).card

lemma excess_def (n m : ℕ) (S : Finset (Fin n × Fin m)) :
    excess n m S = (S ∩ gridBoundary n m).card := by
  unfold excess; rfl

/-- Number of corner vertices contained in `S`. -/
def cornerCount (n m : ℕ) (S : Finset (Fin n × Fin m)) : ℕ :=
  (S ∩ gridCorners n m).card

lemma cornerCount_def (n m : ℕ) (S : Finset (Fin n × Fin m)) :
    cornerCount n m S = (S ∩ gridCorners n m).card := by
  unfold cornerCount; rfl

theorem cornerCount_le_excess (n m : ℕ) (S : Finset (Fin n × Fin m)) :
    cornerCount n m S ≤ excess n m S := by
  rw [cornerCount_def, excess_def]
  exact Finset.card_le_card
    (Finset.inter_subset_inter Finset.Subset.rfl (gridCorners_subset_gridBoundary n m))

theorem cornerCount_eq_zero_iff_disjoint (n m : ℕ) (S : Finset (Fin n × Fin m)) :
    cornerCount n m S = 0 ↔ Disjoint S (gridCorners n m) := by
  rw [cornerCount_def, Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]

/-- The **vertex loss** $\ell(v) = |N_{G'}[v] \cap S| - 1$ at $v \in G'$. -/
noncomputable def vertexLoss (n m : ℕ) (S : Finset (Fin n × Fin m))
    (v : Fin (n + 2) × Fin (m + 2)) : ℕ :=
  ((rectGridGraph (n + 2) (m + 2)).closedNeighborFinset v ∩ ambientSet n m S).card - 1

lemma vertexLoss_def (n m : ℕ) (S : Finset (Fin n × Fin m)) (v : Fin (n + 2) × Fin (m + 2)) :
    vertexLoss n m S v =
      ((rectGridGraph (n + 2) (m + 2)).closedNeighborFinset v ∩ ambientSet n m S).card - 1 := by
  unfold vertexLoss; rfl

/-- Total **loss function** $\ell(S) = \sum_{v \in N_{G'}[S]} \ell(v)$. -/
noncomputable def loss (n m : ℕ) (S : Finset (Fin n × Fin m)) : ℕ :=
  ∑ v ∈ (rectGridGraph (n + 2) (m + 2)).finsetClosedNeighborFinset (ambientSet n m S),
    vertexLoss n m S v

lemma loss_def (n m : ℕ) (S : Finset (Fin n × Fin m)) :
    loss n m S =
      ∑ v ∈ (rectGridGraph (n + 2) (m + 2)).finsetClosedNeighborFinset (ambientSet n m S),
        vertexLoss n m S v := by
  unfold loss; rfl

/-- For every vertex $v \in N_{G'}[S]$, $1 + \ell(v) = |N_{G'}[v] \cap S|$ without $\mathbb{N}$
subtraction truncation. -/
theorem one_add_vertexLoss_of_mem_finsetClosedNeighborFinset {n m : ℕ}
    {S : Finset (Fin n × Fin m)} {v : Fin (n + 2) × Fin (m + 2)}
    (hv : v ∈ (rectGridGraph (n + 2) (m + 2)).finsetClosedNeighborFinset (ambientSet n m S)) :
    1 + vertexLoss n m S v =
      ((rectGridGraph (n + 2) (m + 2)).closedNeighborFinset v ∩ ambientSet n m S).card := by
  rw [vertexLoss_def]
  have hne : (((rectGridGraph (n + 2) (m + 2)).closedNeighborFinset v ∩
      ambientSet n m S)).Nonempty := by
    rw [SimpleGraph.mem_finsetClosedNeighborFinset] at hv
    rcases hv with hmem | ⟨s, hs, hadj⟩
    · exact ⟨v, Finset.mem_inter.mpr
        ⟨SimpleGraph.self_mem_closedNeighborFinset _ _, hmem⟩⟩
    · exact ⟨s, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_closedNeighborFinset _ _ _).mpr (Or.inr hadj.symm), hs⟩⟩
  have hpos := Finset.card_pos.mpr hne
  omega

end LossAndExcess

/-! ### 3. Subgraph and Tree Degree / Bend Counts -/

section SubgraphStats

private theorem ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (u : V) :
    (H.neighborSet u).ncard = H.degree u := by
  have h := Set.ncard_coe_finset (H.neighborFinset u)
  rw [SimpleGraph.coe_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree] at h
  exact h

/-- Induced subgraph $G[S]$ on `S : Finset (Fin n × Fin m)`. -/
def inducedGraph {n m : ℕ} (S : Finset (Fin n × Fin m)) : SimpleGraph S :=
  (rectGridGraph n m).induce (S : Set (Fin n × Fin m))

lemma inducedGraph_def {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    inducedGraph S = (rectGridGraph n m).induce (S : Set (Fin n × Fin m)) := by
  unfold inducedGraph; rfl

@[simp, grind =] lemma inducedGraph_adj {n m : ℕ} {S : Finset (Fin n × Fin m)} {u v : S} :
    (inducedGraph S).Adj u v ↔ (rectGridGraph n m).Adj u.1 v.1 := by
  unfold inducedGraph; rfl

/-- Number of leaves (degree-$1$ vertices) in a graph `H` on `S`. -/
noncomputable def leafCount {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (H : SimpleGraph S) : ℕ := by
  classical exact (Finset.univ.filter fun u : S ↦ (H.neighborSet u).ncard = 1).card

lemma leafCount_eq_card_filter_degree {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (H : SimpleGraph S) [DecidableRel H.Adj] :
    leafCount H = (Finset.univ.filter fun u : S ↦ H.degree u = 1).card := by
  unfold leafCount
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ncard_neighborSet_eq_degree]

/-- Predicate stating that `u : S` is a **bend** in `H` (degree `2`, with one horizontal
neighbor and one vertical neighbor). -/
def IsBend {n m : ℕ} {S : Finset (Fin n × Fin m)} (H : SimpleGraph S) (u : S) : Prop :=
  (H.neighborSet u).ncard = 2 ∧
    (∃ w₁ : S, H.Adj u w₁ ∧ w₁.1.1 = u.1.1) ∧
    (∃ w₂ : S, H.Adj u w₂ ∧ w₂.1.2 = u.1.2)

lemma isBend_iff {n m : ℕ} {S : Finset (Fin n × Fin m)} (H : SimpleGraph S) (u : S) :
    IsBend H u ↔
      (H.neighborSet u).ncard = 2 ∧
        (∃ w₁ : S, H.Adj u w₁ ∧ w₁.1.1 = u.1.1) ∧
        (∃ w₂ : S, H.Adj u w₂ ∧ w₂.1.2 = u.1.2) := by
  unfold IsBend; rfl

lemma isBend_iff_degree_two {n m : ℕ} {S : Finset (Fin n × Fin m)} (H : SimpleGraph S)
    [DecidableRel H.Adj] (u : S) :
    IsBend H u ↔
      H.degree u = 2 ∧
        (∃ w₁ : S, H.Adj u w₁ ∧ w₁.1.1 = u.1.1) ∧
        (∃ w₂ : S, H.Adj u w₂ ∧ w₂.1.2 = u.1.2) := by
  rw [isBend_iff, ncard_neighborSet_eq_degree]

/-- Number of bends (`IsBend`) in a graph `H` on `S`. -/
noncomputable def bendCount {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (H : SimpleGraph S) : ℕ := by
  classical exact (Finset.univ.filter fun u : S ↦ IsBend H u).card

lemma bendCount_eq_card_filter {n m : ℕ} {S : Finset (Fin n × Fin m)} (H : SimpleGraph S)
    [DecidablePred fun u : S ↦ IsBend H u] :
    bendCount H = (Finset.univ.filter fun u : S ↦ IsBend H u).card := by
  unfold bendCount
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Number of degree-$3$ vertices in a graph `H` on `S`. -/
noncomputable def degThreeCount {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (H : SimpleGraph S) : ℕ := by
  classical exact (Finset.univ.filter fun u : S ↦ (H.neighborSet u).ncard = 3).card

lemma degThreeCount_eq_card_filter_degree {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (H : SimpleGraph S) [DecidableRel H.Adj] :
    degThreeCount H = (Finset.univ.filter fun u : S ↦ H.degree u = 3).card := by
  unfold degThreeCount
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ncard_neighborSet_eq_degree]

/-- Number of degree-$4$ vertices in a graph `H` on `S`. -/
noncomputable def degFourCount {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (H : SimpleGraph S) : ℕ := by
  classical exact (Finset.univ.filter fun u : S ↦ (H.neighborSet u).ncard = 4).card

lemma degFourCount_eq_card_filter_degree {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (H : SimpleGraph S) [DecidableRel H.Adj] :
    degFourCount H = (Finset.univ.filter fun u : S ↦ H.degree u = 4).card := by
  unfold degFourCount
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ncard_neighborSet_eq_degree]

/-- Number of leaves in the induced subgraph $G[S]$. -/
noncomputable def inducedLeafCount {n m : ℕ} (S : Finset (Fin n × Fin m)) : ℕ :=
  leafCount (inducedGraph S)

/-- Number of bends in the induced subgraph $G[S]$. -/
noncomputable def inducedBendCount {n m : ℕ} (S : Finset (Fin n × Fin m)) : ℕ :=
  bendCount (inducedGraph S)

/-- Number of degree-$3$ vertices in the induced subgraph $G[S]$. -/
noncomputable def inducedDegThreeCount {n m : ℕ} (S : Finset (Fin n × Fin m)) : ℕ :=
  degThreeCount (inducedGraph S)

/-- Number of degree-$4$ vertices in the induced subgraph $G[S]$. -/
noncomputable def inducedDegFourCount {n m : ℕ} (S : Finset (Fin n × Fin m)) : ℕ :=
  degFourCount (inducedGraph S)

lemma inducedLeafCount_def {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    inducedLeafCount S = leafCount (inducedGraph S) := by
  unfold inducedLeafCount; rfl

lemma inducedBendCount_def {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    inducedBendCount S = bendCount (inducedGraph S) := by
  unfold inducedBendCount; rfl

lemma inducedDegThreeCount_def {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    inducedDegThreeCount S = degThreeCount (inducedGraph S) := by
  unfold inducedDegThreeCount; rfl

lemma inducedDegFourCount_def {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    inducedDegFourCount S = degFourCount (inducedGraph S) := by
  unfold inducedDegFourCount; rfl

/-- Any subgraph `H ≤ inducedGraph S` has every vertex degree at most `4`. -/
theorem ncard_neighborSet_le_four_of_le {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} (hH : H ≤ inducedGraph S) (u : S) :
    (H.neighborSet u).ncard ≤ 4 := by
  classical
  have hle1 : (H.neighborSet u).ncard ≤ ((inducedGraph S).neighborSet u).ncard := by
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro v hv
    exact hH hv
  have hinj : Function.Injective (Subtype.val : S → Fin n × Fin m) := Subtype.val_injective
  have hle2 : ((inducedGraph S).neighborSet u).ncard ≤
      ((rectGridGraph n m).neighborSet u.1).ncard := by
    have hsub : Subtype.val '' ((inducedGraph S).neighborSet u) ⊆
        (rectGridGraph n m).neighborSet u.1 := by
      rintro w ⟨v, hv, rfl⟩
      exact hv
    calc ((inducedGraph S).neighborSet u).ncard
        = (Subtype.val '' ((inducedGraph S).neighborSet u)).ncard :=
            (Set.ncard_image_of_injective _ hinj).symm
      _ ≤ ((rectGridGraph n m).neighborSet u.1).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle3 : ((rectGridGraph n m).neighborSet u.1).ncard ≤ 4 := by
    rw [ncard_neighborSet_eq_degree, rectGridGraph_degree_eq]
    split_ifs <;> omega
  exact hle1.trans (hle2.trans hle3)

/-- Any subgraph `H ≤ inducedGraph S` satisfies `H.degree u ≤ 4`. -/
theorem degree_le_four_of_le {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} (hH : H ≤ inducedGraph S) [DecidableRel H.Adj] (u : S) :
    H.degree u ≤ 4 := by
  rw [← ncard_neighborSet_eq_degree]
  exact ncard_neighborSet_le_four_of_le hH u

/-- Any vertex in a connected graph on `S` with `2 ≤ S.card` has degree at least `1`. -/
theorem degree_pos_of_connected {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} (hconn : H.Connected) (hcard : 2 ≤ S.card)
    [DecidableRel H.Adj] (u : S) :
    0 < H.degree u := by
  have hne : ∃ v : S, v ≠ u := by
    by_contra hnone
    push Not at hnone
    have hsub : Subsingleton S := ⟨fun a b ↦ (hnone a).trans (hnone b).symm⟩
    have hle1 : Fintype.card S ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    rw [Fintype.card_coe] at hle1
    omega
  obtain ⟨v, hvu⟩ := hne
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact absurd rfl hvu
  | @cons _ x _ hadj _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩

/-- For any spanning subgraph `H ≤ inducedGraph S`, every leaf of `inducedGraph S` with degree
at least `1` in `H` is also a leaf of `H`, so `inducedLeafCount S ≤ leafCount H` whenever
`H` is connected and `2 ≤ S.card`. -/
theorem inducedLeafCount_le_leafCount_of_le {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} (hH : H ≤ inducedGraph S) (hconn : H.Connected) (hcard : 2 ≤ S.card) :
    inducedLeafCount S ≤ leafCount H := by
  classical
  rw [inducedLeafCount_def, leafCount_eq_card_filter_degree, leafCount_eq_card_filter_degree]
  refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  have hle : H.degree u ≤ (inducedGraph S).degree u := by
    rw [← ncard_neighborSet_eq_degree, ← ncard_neighborSet_eq_degree]
    exact Set.ncard_le_ncard (fun _ hv ↦ hH hv) (Set.toFinite _)
  have hpos := degree_pos_of_connected hconn hcard u
  omega

/-- Equivalent characterization of `IsBend H u` for `H ≤ inducedGraph S` using `w₁ ≠ w₂` and
non-collinearity. -/
theorem isBend_iff_orth {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} (hH : H ≤ inducedGraph S) (u : S) :
    IsBend H u ↔
      (H.neighborSet u).ncard = 2 ∧
        ∃ w₁ w₂ : S, H.Adj u w₁ ∧ H.Adj u w₂ ∧ w₁.1.1 ≠ w₂.1.1 ∧ w₁.1.2 ≠ w₂.1.2 := by
  rw [isBend_iff]
  constructor
  · rintro ⟨hdeg, ⟨w₁, hw₁, hr1⟩, ⟨w₂, hw₂, hc2⟩⟩
    have hadj1 : (rectGridGraph n m).Adj u.1 w₁.1 := hH hw₁
    have hadj2 : (rectGridGraph n m).Adj u.1 w₂.1 := hH hw₂
    rw [rectGridGraph_adj_iff] at hadj1 hadj2
    have hn1 : w₁.1.2 ≠ u.1.2 := by
      rcases hadj1 with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> simp only [Fin.ext_iff] at hr1 ⊢ <;> omega
    have hn2 : w₂.1.1 ≠ u.1.1 := by
      rcases hadj2 with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> simp only [Fin.ext_iff] at hc2 ⊢ <;> omega
    refine ⟨hdeg, w₁, w₂, hw₁, hw₂, ?_, ?_⟩
    · intro heq; exact hn2 (heq.symm.trans hr1)
    · intro heq; exact hn1 (heq.trans hc2)
  · rintro ⟨hdeg, w₁, w₂, hw₁, hw₂, hrne, hcne⟩
    have hadj1 : (rectGridGraph n m).Adj u.1 w₁.1 := hH hw₁
    have hadj2 : (rectGridGraph n m).Adj u.1 w₂.1 := hH hw₂
    rw [rectGridGraph_adj_iff] at hadj1 hadj2
    rcases hadj1 with ⟨h1r, _⟩ | ⟨h1c, _⟩ <;> rcases hadj2 with ⟨h2r, _⟩ | ⟨h2c, _⟩
    · exact absurd (h1r.symm.trans h2r) hrne
    · exact ⟨hdeg, ⟨w₁, hw₁, h1r.symm⟩, ⟨w₂, hw₂, h2c.symm⟩⟩
    · exact ⟨hdeg, ⟨w₂, hw₂, h2r.symm⟩, ⟨w₁, hw₁, h1c.symm⟩⟩
    · exact absurd (h1c.symm.trans h2c) hcne

end SubgraphStats

end Papers.arxiv_2011_11328
