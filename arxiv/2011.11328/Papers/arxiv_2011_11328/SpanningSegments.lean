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
public import Papers.arxiv_2011_11328.ExcessBasic
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Spanning Segments, Join Lower Bound, and Tree Bends Lemma

Structural decomposition of connected subgraphs `H ≤ inducedGraph S` of grid dominating sets into
maximal horizontal and vertical line segments, the spanning-segments lemma, the lower bound on
joins, and the repaired bends lower bound for spanning trees together with the
`4 × 4` counterexample to the unconditioned cyclic bends claim.

## Main declarations

- `Papers.arxiv_2011_11328.horizSegGraph`, `Papers.arxiv_2011_11328.vertSegGraph`,
  `Papers.arxiv_2011_11328.horizSegments`, `Papers.arxiv_2011_11328.vertSegments`:
  row-constant and column-constant subgraphs of `H ≤ inducedGraph S` and their nontrivial
  connected components (cardinality at least `2`).
- `Papers.arxiv_2011_11328.horizSegmentsSpanHeight`,
  `Papers.arxiv_2011_11328.vertSegmentsSpanWidth`,
  `Papers.arxiv_2011_11328.spanning_segments_of_connected`,
  `Papers.arxiv_2011_11328.spanning_segments_induced`: every connected subgraph
  `H ≤ inducedGraph S` (`2 ≤ S.card`) of a dominating set either has at least `⌈n / 3⌉`
  horizontal segments spanning the height or at least `⌈m / 3⌉` vertical segments spanning the
  width.
- `Papers.arxiv_2011_11328.joins_ge_min_div_three`,
  `Papers.arxiv_2011_11328.joins_induced_ge_min_div_three`: join lower bound
  `⌈min m n / 3⌉ ≤ d₂ + d₃ + d₄` for `4 ≤ n` and `4 ≤ m`.
- `Papers.arxiv_2011_11328.bends_ge_of_isTree`,
  `Papers.arxiv_2011_11328.intCast_bends_ge_of_isTree`,
  `Papers.arxiv_2011_11328.bends_ge_of_isTree_induced`,
  `Papers.arxiv_2011_11328.errata_bends_counterexample`: repaired lower bound
  `2 * ⌈min m n / 3⌉ + 2 ≤ d₂ + 2l` for spanning trees `T ≤ inducedGraph S` and cyclic `4 × 4`
  counterexample to the paper's unconditioned claim.

## Source correspondence

- `paper.tex:252-258`: `horizSegGraph`, `vertSegGraph`, `horizSegments`, `vertSegments`,
  `horizSegmentsSpanHeight`, `vertSegmentsSpanWidth`, `spanning_segments_of_connected`,
  `spanning_segments_induced`.
- `paper.tex:260-268`: `joins_ge_min_div_three`,
  `joins_induced_ge_min_div_three`.
- `paper.tex:311-393` (Bends Lemma): `bends_ge_of_isTree`, `intCast_bends_ge_of_isTree`,
  `bends_ge_of_isTree_induced`, `errata_bends_counterexample`.

## Formalization Notes

- `paper.tex:311-313`: asserts `d_2 ≥ 2(⌈min{m, n} / 3⌉ - l + 1)` for any connected dominating set
  `S` of `G_{n,m}`. The proof assumes the number of degree-`3` vertices is at most `l - 2` (using
  the reverse of the handshake bound `l - 2 ≤ d_3`), which fails when `G[S]` has cycles; the
  statement itself is false for cyclic `G[S]`, as shown by `errata_bends_counterexample` on the
  `4 × 4` grid (`l = 0`, `d_2 = 4 < 6`). Repaired for spanning trees `T ≤ G[S]` and tree-induced
  connected dominating sets in `bends_ge_of_isTree`, `intCast_bends_ge_of_isTree`, and
  `bends_ge_of_isTree_induced`.
-/

public section

namespace Papers.arxiv_2011_11328

open Combinatorics.Grid SimpleGraph

/-! ### 1. Horizontal and Vertical Line Segments -/

section SegmentGraphs

/-- The horizontal segment subgraph of `H`, keeping edges of `H` between vertices in the same
grid row. -/
def horizSegGraph {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (H : SimpleGraph S) : SimpleGraph S where
  Adj u v := H.Adj u v ∧ u.1.1 = v.1.1
  symm := ⟨fun _ _ ⟨h, hr⟩ ↦ ⟨h.symm, hr.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ H.loopless.irrefl _ h⟩

/-- Definitional unfolding of `horizSegGraph`. -/
lemma horizSegGraph_def {n m : ℕ} {S : Finset (Fin n × Fin m)} (H : SimpleGraph S) :
    horizSegGraph H =
      { Adj := fun u v ↦ H.Adj u v ∧ u.1.1 = v.1.1
        symm := ⟨fun _ _ ⟨h, hr⟩ ↦ ⟨h.symm, hr.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ H.loopless.irrefl _ h⟩ } := by
  unfold horizSegGraph; rfl

/-- Adjacency characterization for `horizSegGraph H`. -/
@[simp, grind =] lemma horizSegGraph_adj {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {u v : S} :
    (horizSegGraph H).Adj u v ↔ H.Adj u v ∧ u.1.1 = v.1.1 := Iff.rfl

/-- `horizSegGraph H` is a spanning subgraph of `H`. -/
lemma horizSegGraph_le {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (H : SimpleGraph S) : horizSegGraph H ≤ H := fun _ _ h ↦ h.1

/-- The vertical segment subgraph of `H`, keeping edges of `H` between vertices in the same
grid column. -/
def vertSegGraph {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (H : SimpleGraph S) : SimpleGraph S where
  Adj u v := H.Adj u v ∧ u.1.2 = v.1.2
  symm := ⟨fun _ _ ⟨h, hc⟩ ↦ ⟨h.symm, hc.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ H.loopless.irrefl _ h⟩

/-- Definitional unfolding of `vertSegGraph`. -/
lemma vertSegGraph_def {n m : ℕ} {S : Finset (Fin n × Fin m)} (H : SimpleGraph S) :
    vertSegGraph H =
      { Adj := fun u v ↦ H.Adj u v ∧ u.1.2 = v.1.2
        symm := ⟨fun _ _ ⟨h, hc⟩ ↦ ⟨h.symm, hc.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ H.loopless.irrefl _ h⟩ } := by
  unfold vertSegGraph; rfl

/-- Adjacency characterization for `vertSegGraph H`. -/
@[simp, grind =] lemma vertSegGraph_adj {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {u v : S} :
    (vertSegGraph H).Adj u v ↔ H.Adj u v ∧ u.1.2 = v.1.2 := Iff.rfl

/-- `vertSegGraph H` is a spanning subgraph of `H`. -/
lemma vertSegGraph_le {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (H : SimpleGraph S) : vertSegGraph H ≤ H := fun _ _ h ↦ h.1

private noncomputable def compFinsets {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : Finset (Finset α) := by
  classical
  exact (Finset.univ.image fun u : α ↦ Finset.univ.filter fun v : α ↦ G.Reachable u v).filter
    fun C ↦ 2 ≤ C.card

private lemma mem_compFinsets {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {C : Finset α} :
    C ∈ compFinsets G ↔ 2 ≤ C.card ∧ ∃ u : α, ∀ v : α, v ∈ C ↔ G.Reachable u v := by
  classical
  unfold compFinsets
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨u, hu⟩, h⟩ ↦ ⟨h, u, fun v ↦ by simp [← hu]⟩,
    fun ⟨h, u, hu⟩ ↦ ⟨⟨u, by ext v; simp [hu]⟩, h⟩⟩

private lemma mem_compFinsets_closed_reachable {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {C : Finset α} (hC : C ∈ compFinsets G) {u v : α}
    (hu : u ∈ C) (huv : G.Reachable u v) : v ∈ C := by
  obtain ⟨_, w, hw⟩ := mem_compFinsets.mp hC
  exact (hw v).mpr (((hw u).mp hu).trans huv)

private lemma disjoint_compFinsets {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {C₁ C₂ : Finset α} (h₁ : C₁ ∈ compFinsets G) (h₂ : C₂ ∈ compFinsets G)
    (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  obtain ⟨_, u₁, hu₁⟩ := mem_compFinsets.mp h₁
  obtain ⟨_, u₂, hu₂⟩ := mem_compFinsets.mp h₂
  have hx := ((hu₁ x).mp hx₁).trans ((hu₂ x).mp hx₂).symm
  ext v; rw [hu₁, hu₂]
  exact ⟨fun h ↦ hx.symm.trans h, fun h ↦ hx.trans h⟩

private lemma exists_adj_of_mem_compFinsets {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {C : Finset α} (hC : C ∈ compFinsets G) {u : α} (hu : u ∈ C) :
    ∃ v ∈ C, G.Adj u v := by
  obtain ⟨hcard, u₀, hu₀⟩ := mem_compFinsets.mp hC
  obtain ⟨x, hx, hxu⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) u
  obtain ⟨p⟩ := ((hu₀ u).mp hu).symm.trans ((hu₀ x).mp hx)
  cases p with
  | nil => exact absurd rfl hxu.symm
  | @cons _ v _ hadj _ =>
    exact ⟨v, mem_compFinsets_closed_reachable hC hu hadj.reachable, hadj⟩

private lemma mem_compFinsets_of_adj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {u v : α} (hadj : G.Adj u v) :
    ∃ C ∈ compFinsets G, u ∈ C ∧ v ∈ C := by
  classical
  let C : Finset α := Finset.univ.filter fun w : α ↦ G.Reachable u w
  have hu : u ∈ C := by simp [C]
  have hv : v ∈ C := by simp [C, hadj.reachable]
  exact ⟨C, mem_compFinsets.mpr ⟨Finset.one_lt_card.mpr ⟨u, hu, v, hv, hadj.ne⟩,
    u, fun w ↦ by simp [C]⟩, hu, hv⟩

/-- The horizontal line segments of `H`: connected components of `horizSegGraph H` of cardinality
at least `2`. -/
noncomputable def horizSegments {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (H : SimpleGraph S) : Finset (Finset S) :=
  compFinsets (horizSegGraph H)

/-- The vertical line segments of `H`: connected components of `vertSegGraph H` of cardinality
at least `2`. -/
noncomputable def vertSegments {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (H : SimpleGraph S) : Finset (Finset S) :=
  compFinsets (vertSegGraph H)

/-- Membership characterization for `horizSegments H`. -/
lemma mem_horizSegments {n m : ℕ} {S : Finset (Fin n × Fin m)} {H : SimpleGraph S}
    {C : Finset S} :
    C ∈ horizSegments H ↔
      2 ≤ C.card ∧ ∃ u : S, ∀ v : S, v ∈ C ↔ (horizSegGraph H).Reachable u v :=
  mem_compFinsets

/-- Membership characterization for `vertSegments H`. -/
lemma mem_vertSegments {n m : ℕ} {S : Finset (Fin n × Fin m)} {H : SimpleGraph S}
    {C : Finset S} :
    C ∈ vertSegments H ↔
      2 ≤ C.card ∧ ∃ u : S, ∀ v : S, v ∈ C ↔ (vertSegGraph H).Reachable u v :=
  mem_compFinsets

/-- Every horizontal segment has cardinality at least `2`. -/
lemma card_ge_two_of_mem_horizSegments {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C : Finset S} (hC : C ∈ horizSegments H) : 2 ≤ C.card :=
  (mem_horizSegments.mp hC).1

/-- Every vertical segment has cardinality at least `2`. -/
lemma card_ge_two_of_mem_vertSegments {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C : Finset S} (hC : C ∈ vertSegments H) : 2 ≤ C.card :=
  (mem_vertSegments.mp hC).1

/-- Every horizontal segment is nonempty. -/
lemma nonempty_of_mem_horizSegments {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C : Finset S} (hC : C ∈ horizSegments H) : C.Nonempty :=
  Finset.card_pos.mp (by have := card_ge_two_of_mem_horizSegments hC; omega)

/-- Every vertical segment is nonempty. -/
lemma nonempty_of_mem_vertSegments {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C : Finset S} (hC : C ∈ vertSegments H) : C.Nonempty :=
  Finset.card_pos.mp (by have := card_ge_two_of_mem_vertSegments hC; omega)

/-- Horizontal segments are closed under `horizSegGraph H`-adjacency. -/
lemma mem_horizSegments_closed_adj {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C : Finset S} (hC : C ∈ horizSegments H) {u v : S}
    (hu : u ∈ C) (hadj : (horizSegGraph H).Adj u v) : v ∈ C :=
  mem_compFinsets_closed_reachable hC hu hadj.reachable

/-- Vertical segments are closed under `vertSegGraph H`-adjacency. -/
lemma mem_vertSegments_closed_adj {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C : Finset S} (hC : C ∈ vertSegments H) {u v : S}
    (hu : u ∈ C) (hadj : (vertSegGraph H).Adj u v) : v ∈ C :=
  mem_compFinsets_closed_reachable hC hu hadj.reachable

/-- Distinct horizontal segments are pairwise disjoint. -/
lemma disjoint_of_mem_horizSegments {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C₁ C₂ : Finset S}
    (h₁ : C₁ ∈ horizSegments H) (h₂ : C₂ ∈ horizSegments H) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ :=
  disjoint_compFinsets h₁ h₂ hne

/-- Distinct vertical segments are pairwise disjoint. -/
lemma disjoint_of_mem_vertSegments {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C₁ C₂ : Finset S}
    (h₁ : C₁ ∈ vertSegments H) (h₂ : C₂ ∈ vertSegments H) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ :=
  disjoint_compFinsets h₁ h₂ hne

/-- Every vertex in a horizontal segment has a horizontal neighbor inside that segment. -/
lemma exists_horizSegGraph_adj_of_mem_horizSegments {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C : Finset S} (hC : C ∈ horizSegments H) {u : S} (hu : u ∈ C) :
    ∃ v ∈ C, (horizSegGraph H).Adj u v :=
  exists_adj_of_mem_compFinsets hC hu

/-- Every vertex in a vertical segment has a vertical neighbor inside that segment. -/
lemma exists_vertSegGraph_adj_of_mem_vertSegments {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C : Finset S} (hC : C ∈ vertSegments H) {u : S} (hu : u ∈ C) :
    ∃ v ∈ C, (vertSegGraph H).Adj u v :=
  exists_adj_of_mem_compFinsets hC hu

private lemma coord_eq_of_reachable {α β : Type*} {G : SimpleGraph α} (f : α → β)
    (hf : ∀ ⦃u v : α⦄, G.Adj u v → f u = f v) {u v : α} (h : G.Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf hadj).trans ih

/-- All vertices of a horizontal segment share a constant grid row. -/
theorem exists_row_of_mem_horizSegments {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C : Finset S} (hC : C ∈ horizSegments H) :
    ∃ r : Fin n, ∀ u ∈ C, u.1.1 = r := by
  obtain ⟨_, u₀, hu₀⟩ := mem_horizSegments.mp hC
  exact ⟨u₀.1.1, fun u hu ↦ (coord_eq_of_reachable (fun x : S ↦ x.1.1)
    (fun _ _ h ↦ (horizSegGraph_adj.mp h).2) ((hu₀ u).mp hu)).symm⟩

/-- All vertices of a vertical segment share a constant grid column. -/
theorem exists_col_of_mem_vertSegments {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C : Finset S} (hC : C ∈ vertSegments H) :
    ∃ c : Fin m, ∀ u ∈ C, u.1.2 = c := by
  obtain ⟨_, u₀, hu₀⟩ := mem_vertSegments.mp hC
  exact ⟨u₀.1.2, fun u hu ↦ (coord_eq_of_reachable (fun x : S ↦ x.1.2)
    (fun _ _ h ↦ (vertSegGraph_adj.mp h).2) ((hu₀ u).mp hu)).symm⟩

/-- Every vertex of a connected graph `H ≤ inducedGraph S` with `2 ≤ S.card` belongs to at least
one horizontal or vertical segment. -/
theorem mem_horizSegments_or_vertSegments_of_connected {n m : ℕ}
    {S : Finset (Fin n × Fin m)} {H : SimpleGraph S} (hHle : H ≤ inducedGraph S)
    (hconn : H.Connected) (hcard : 2 ≤ S.card) (u : S) :
    (∃ C ∈ horizSegments H, u ∈ C) ∨ (∃ C ∈ vertSegments H, u ∈ C) := by
  classical
  have hpos := degree_pos_of_connected hconn hcard u
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hpos
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hadj : H.Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
  rcases rectGridGraph_adj_iff.mp (inducedGraph_adj.mp (hHle hadj)) with ⟨hr, _⟩ | ⟨hc, _⟩
  · obtain ⟨C, hC, huC, _⟩ := mem_compFinsets_of_adj (horizSegGraph_adj.mpr ⟨hadj, hr⟩)
    exact Or.inl ⟨C, hC, huC⟩
  · obtain ⟨C, hC, huC, _⟩ := mem_compFinsets_of_adj (vertSegGraph_adj.mpr ⟨hadj, hc⟩)
    exact Or.inr ⟨C, hC, huC⟩

/-- Predicate asserting that the horizontal segments of `H` span the height of the `n × m` grid:
every row `i : Fin n` meets the closed neighborhood of some `C ∈ horizSegments H`. -/
def horizSegmentsSpanHeight (n m : ℕ) (S : Finset (Fin n × Fin m))
    (H : SimpleGraph S) : Prop :=
  ∀ i : Fin n, ∃ C ∈ horizSegments H, ∃ u ∈ C, ∃ v : Fin n × Fin m,
    v.1 = i ∧ (v = u.1 ∨ (rectGridGraph n m).Adj u.1 v)

/-- Definitional unfolding of `horizSegmentsSpanHeight`. -/
lemma horizSegmentsSpanHeight_def (n m : ℕ) (S : Finset (Fin n × Fin m))
    (H : SimpleGraph S) :
    horizSegmentsSpanHeight n m S H =
      (∀ i : Fin n, ∃ C ∈ horizSegments H, ∃ u ∈ C, ∃ v : Fin n × Fin m,
        v.1 = i ∧ (v = u.1 ∨ (rectGridGraph n m).Adj u.1 v)) := by
  unfold horizSegmentsSpanHeight; rfl

/-- Characterization of `horizSegmentsSpanHeight`. -/
@[grind =] lemma horizSegmentsSpanHeight_iff (n m : ℕ) (S : Finset (Fin n × Fin m))
    (H : SimpleGraph S) :
    horizSegmentsSpanHeight n m S H ↔
      ∀ i : Fin n, ∃ C ∈ horizSegments H, ∃ u ∈ C, ∃ v : Fin n × Fin m,
        v.1 = i ∧ (v = u.1 ∨ (rectGridGraph n m).Adj u.1 v) := by
  rw [horizSegmentsSpanHeight_def]

/-- Predicate asserting that the vertical segments of `H` span the width of the `n × m` grid:
every column `j : Fin m` meets the closed neighborhood of some `C ∈ vertSegments H`. -/
def vertSegmentsSpanWidth (n m : ℕ) (S : Finset (Fin n × Fin m))
    (H : SimpleGraph S) : Prop :=
  ∀ j : Fin m, ∃ C ∈ vertSegments H, ∃ u ∈ C, ∃ v : Fin n × Fin m,
    v.2 = j ∧ (v = u.1 ∨ (rectGridGraph n m).Adj u.1 v)

/-- Definitional unfolding of `vertSegmentsSpanWidth`. -/
lemma vertSegmentsSpanWidth_def (n m : ℕ) (S : Finset (Fin n × Fin m))
    (H : SimpleGraph S) :
    vertSegmentsSpanWidth n m S H =
      (∀ j : Fin m, ∃ C ∈ vertSegments H, ∃ u ∈ C, ∃ v : Fin n × Fin m,
        v.2 = j ∧ (v = u.1 ∨ (rectGridGraph n m).Adj u.1 v)) := by
  unfold vertSegmentsSpanWidth; rfl

/-- Characterization of `vertSegmentsSpanWidth`. -/
@[grind =] lemma vertSegmentsSpanWidth_iff (n m : ℕ) (S : Finset (Fin n × Fin m))
    (H : SimpleGraph S) :
    vertSegmentsSpanWidth n m S H ↔
      ∀ j : Fin m, ∃ C ∈ vertSegments H, ∃ u ∈ C, ∃ v : Fin n × Fin m,
        v.2 = j ∧ (v = u.1 ∨ (rectGridGraph n m).Adj u.1 v) := by
  rw [vertSegmentsSpanWidth_def]

private lemma card_filter_or3_le {α : Type*} [Fintype α]
    (P₁ P₂ P₃ : α → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃] :
    (Finset.univ.filter fun x ↦ P₁ x ∨ P₂ x ∨ P₃ x).card ≤
      (Finset.univ.filter P₁).card + (Finset.univ.filter P₂).card +
        (Finset.univ.filter P₃).card := by
  classical
  have hsub : (Finset.univ.filter fun x ↦ P₁ x ∨ P₂ x ∨ P₃ x) ⊆
      Finset.univ.filter P₁ ∪ Finset.univ.filter P₂ ∪ Finset.univ.filter P₃ := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    tauto
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))

private lemma card_filter_near_val_le_three {k : ℕ} (r : Fin k) (A : Finset (Fin k))
    (hA : ∀ i ∈ A, i.1 + 1 = r.1 ∨ i.1 = r.1 ∨ r.1 + 1 = i.1) : A.card ≤ 3 := by
  have hsub : A ⊆ Finset.univ.filter fun i : Fin k ↦ i.1 + 1 = r.1 ∨ i.1 = r.1 ∨ r.1 + 1 = i.1 :=
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hA i hi⟩
  have hle := card_filter_or3_le (fun i : Fin k ↦ i.1 + 1 = r.1)
    (fun i : Fin k ↦ i.1 = r.1) (fun i : Fin k ↦ r.1 + 1 = i.1)
  have h1 : (Finset.univ.filter fun i : Fin k ↦ i.1 + 1 = r.1).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; exact Fin.ext (by omega)
  have h2 : (Finset.univ.filter fun i : Fin k ↦ i.1 = r.1).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; exact Fin.ext (by omega)
  have h3 : (Finset.univ.filter fun i : Fin k ↦ r.1 + 1 = i.1).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; exact Fin.ext (by omega)
  exact (Finset.card_le_card hsub).trans (hle.trans (by omega))

/-- Each horizontal segment dominates vertices in at most `3` rows of `rectGridGraph n m`. -/
theorem card_dominatedRows_le_three {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C : Finset S} (hC : C ∈ horizSegments H) :
    (Finset.univ.filter fun i : Fin n ↦
      ∃ u ∈ C, ∃ v : Fin n × Fin m,
        v.1 = i ∧ (v = u.1 ∨ (rectGridGraph n m).Adj u.1 v)).card ≤ 3 := by
  classical
  obtain ⟨r, hr⟩ := exists_row_of_mem_horizSegments hC
  refine card_filter_near_val_le_three r _ fun i hi ↦ ?_
  obtain ⟨u, huC, v, hvi, hv⟩ := (Finset.mem_filter.mp hi).2
  have hur : u.1.1.1 = r.1 := congrArg Fin.val (hr u huC)
  have hvi' : v.1.1 = i.1 := congrArg Fin.val hvi
  rcases hv with rfl | hadj
  · exact Or.inr (Or.inl (by omega))
  · rw [rectGridGraph_adj, rectGridDist_def] at hadj; omega

/-- Each vertical segment dominates vertices in at most `3` columns of `rectGridGraph n m`. -/
theorem card_dominatedCols_le_three {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} {C : Finset S} (hC : C ∈ vertSegments H) :
    (Finset.univ.filter fun j : Fin m ↦
      ∃ u ∈ C, ∃ v : Fin n × Fin m,
        v.2 = j ∧ (v = u.1 ∨ (rectGridGraph n m).Adj u.1 v)).card ≤ 3 := by
  classical
  obtain ⟨c, hc⟩ := exists_col_of_mem_vertSegments hC
  refine card_filter_near_val_le_three c _ fun j hj ↦ ?_
  obtain ⟨u, huC, v, hvj, hv⟩ := (Finset.mem_filter.mp hj).2
  have huc : u.1.2.1 = c.1 := congrArg Fin.val (hc u huC)
  have hvj' : v.2.1 = j.1 := congrArg Fin.val hvj
  rcases hv with rfl | hadj
  · exact Or.inr (Or.inl (by omega))
  · rw [rectGridGraph_adj, rectGridDist_def] at hadj; omega

private lemma ceil_div_three_le_of_le_three_mul {k c : ℕ} (h : k ≤ 3 * c) :
    Nat.ceil ((k : ℚ) / 3) ≤ c := by
  refine Nat.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr ?_)
  exact_mod_cast (by omega : k ≤ c * 3)

private lemma three_mul_lt_of_lt_ceil_div_three {k c : ℕ}
    (h : c < Nat.ceil ((k : ℚ) / 3)) : 3 * c < k := by
  by_contra hle
  exact absurd (ceil_div_three_le_of_le_three_mul (not_lt.mp hle)) (not_le.mpr h)

private lemma ceil_min_div_three_le_left (m n : ℕ) :
    Nat.ceil ((min m n : ℚ) / 3) ≤ Nat.ceil ((m : ℚ) / 3) :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (min_le_left (m : ℚ) (n : ℚ)) (by positivity))

private lemma ceil_min_div_three_le_right (m n : ℕ) :
    Nat.ceil ((min m n : ℚ) / 3) ≤ Nat.ceil ((n : ℚ) / 3) :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (min_le_right (m : ℚ) (n : ℚ)) (by positivity))

private lemma exists_dominated_vertex {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m)))
    (v : Fin n × Fin m) :
    ∃ u : S, v = u.1 ∨ (rectGridGraph n m).Adj u.1 v := by
  by_cases hvS : v ∈ S
  · exact ⟨⟨v, hvS⟩, Or.inl rfl⟩
  · obtain ⟨s, hs, hadj⟩ := hS v hvS
    exact ⟨⟨s, hs⟩, Or.inr hadj.symm⟩

/-- **Spanning Segments Lemma**: for any connected subgraph `H ≤ inducedGraph S` on `2 ≤ S.card`
vertices of a dominating set `S` of `rectGridGraph n m`, either `H` has at least `⌈n / 3⌉`
horizontal line segments spanning the grid height or at least `⌈m / 3⌉` vertical line segments
spanning the grid width. -/
theorem spanning_segments_of_connected {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m)))
    {H : SimpleGraph S} (hHle : H ≤ inducedGraph S) (hconn : H.Connected)
    (hcard : 2 ≤ S.card) :
    (Nat.ceil ((n : ℚ) / 3) ≤ (horizSegments H).card ∧ horizSegmentsSpanHeight n m S H) ∨
      (Nat.ceil ((m : ℚ) / 3) ≤ (vertSegments H).card ∧ vertSegmentsSpanWidth n m S H) := by
  classical
  by_cases hH : Nat.ceil ((n : ℚ) / 3) ≤ (horizSegments H).card ∧ horizSegmentsSpanHeight n m S H
  · exact Or.inl hH
  · right
    let domRows : Finset S → Finset (Fin n) := fun C ↦
      Finset.univ.filter fun i : Fin n ↦
        ∃ u ∈ C, ∃ v : Fin n × Fin m, v.1 = i ∧ (v = u.1 ∨ (rectGridGraph n m).Adj u.1 v)
    have hi₀ : ∃ i₀ : Fin n, ∀ C ∈ horizSegments H, ∀ u ∈ C, ∀ v : Fin n × Fin m,
        v.1 = i₀ → ¬ (v = u.1 ∨ (rectGridGraph n m).Adj u.1 v) := by
      by_cases hspan : horizSegmentsSpanHeight n m S H
      · have hlt : (horizSegments H).card < Nat.ceil ((n : ℚ) / 3) :=
          lt_of_not_ge fun hle ↦ hH ⟨hle, hspan⟩
        have hlt_n : ((horizSegments H).biUnion domRows).card <
            (Finset.univ : Finset (Fin n)).card := calc
          ((horizSegments H).biUnion domRows).card
              ≤ ∑ C ∈ horizSegments H, (domRows C).card := Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ horizSegments H, 3 :=
              Finset.sum_le_sum fun C hC ↦ card_dominatedRows_le_three hC
          _ = 3 * (horizSegments H).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ < n := three_mul_lt_of_lt_ceil_div_three hlt
          _ = (Finset.univ : Finset (Fin n)).card := by simp
        obtain ⟨i₀, _, hi₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_n
        exact ⟨i₀, fun C hC u hu v hvi hv ↦ hi₀_not (Finset.mem_biUnion.mpr
          ⟨C, hC, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, u, hu, v, hvi, hv⟩⟩)⟩
      · rw [horizSegmentsSpanHeight_iff] at hspan; push Not at hspan
        obtain ⟨i₀, hi₀'⟩ := hspan
        exact ⟨i₀, fun C hC u hu v hvi hv ↦
          hv.elim (hi₀' C hC u hu v hvi).1 (hi₀' C hC u hu v hvi).2⟩
    obtain ⟨i₀, hi₀⟩ := hi₀
    have hvert_span : vertSegmentsSpanWidth n m S H := fun j ↦ by
      obtain ⟨u, huv⟩ := exists_dominated_vertex hS (i₀, j)
      rcases mem_horizSegments_or_vertSegments_of_connected hHle hconn hcard u with
          ⟨C, hC, huC⟩ | ⟨C, hC, huC⟩
      · exact absurd huv (hi₀ C hC u huC (i₀, j) rfl)
      · exact ⟨C, hC, u, huC, (i₀, j), rfl, huv⟩
    refine ⟨ceil_div_three_le_of_le_three_mul ?_, hvert_span⟩
    let domCols : Finset S → Finset (Fin m) := fun C ↦
      Finset.univ.filter fun j : Fin m ↦
        ∃ u ∈ C, ∃ v : Fin n × Fin m, v.2 = j ∧ (v = u.1 ∨ (rectGridGraph n m).Adj u.1 v)
    have huniv : (Finset.univ : Finset (Fin m)) ⊆ (vertSegments H).biUnion domCols := fun j _ ↦ by
      obtain ⟨C, hC, u, huC, v, hvj, huv⟩ := hvert_span j
      exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, u, huC, v, hvj, huv⟩⟩
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ ≤ ((vertSegments H).biUnion domCols).card := Finset.card_le_card huniv
      _ ≤ ∑ C ∈ vertSegments H, (domCols C).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ vertSegments H, 3 :=
          Finset.sum_le_sum fun C hC ↦ card_dominatedCols_le_three hC
      _ = 3 * (vertSegments H).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Specialization of `spanning_segments_of_connected` to `inducedGraph S`. -/
theorem spanning_segments_induced {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    (hcard : 2 ≤ S.card) :
    (Nat.ceil ((n : ℚ) / 3) ≤ (horizSegments (inducedGraph S)).card ∧
      horizSegmentsSpanHeight n m S (inducedGraph S)) ∨
    (Nat.ceil ((m : ℚ) / 3) ≤ (vertSegments (inducedGraph S)).card ∧
      vertSegmentsSpanWidth n m S (inducedGraph S)) :=
  spanning_segments_of_connected hS.2 le_rfl (by rw [inducedGraph_def]; exact hS.1) hcard

end SegmentGraphs

/-! ### 2. Lower Bound on Joins -/

section JoinsLowerBound

private lemma exists_walk_exit {V : Type*} {G : SimpleGraph V} (C : Finset V) {u v : V}
    (hu : u ∈ C) (hv : v ∉ C) (p : G.Walk u v) :
    ∃ a ∈ C, ∃ b ∉ C, G.Adj a b := by
  classical
  induction p with
  | nil => exact absurd hu hv
  | @cons x y _ hxy _ ih => exact if hy : y ∈ C then ih hy hv else ⟨x, hu, y, hy, hxy⟩

private lemma card_biUnion_inter_ge_of_disjoint {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (B : Finset α) (k : ℕ)
    (hdisj : ∀ C₁ ∈ F, ∀ C₂ ∈ F, C₁ ≠ C₂ → Disjoint C₁ C₂)
    (hk : ∀ C ∈ F, k ≤ (C ∩ B).card) :
    k * F.card ≤ B.card := calc
  k * F.card = ∑ _ ∈ F, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  _ ≤ ∑ C ∈ F, (C ∩ B).card := Finset.sum_le_sum hk
  _ = (F.biUnion fun C ↦ C ∩ B).card :=
      (Finset.card_biUnion fun C₁ h₁ C₂ h₂ hne ↦
        (hdisj C₁ h₁ C₂ h₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left).symm
  _ ≤ B.card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)

private lemma degree_ge_two_of_ne_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u a b : V} (hab : a ≠ b) (ha : G.Adj u a) (hb : G.Adj u b) :
    2 ≤ G.degree u := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset u := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha
    · obtain rfl := Finset.mem_singleton.mp hw'
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hb
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hab]
  exact Finset.card_le_card hsub

private lemma join_of_exit_and_seg_adj {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} (hHle : H ≤ inducedGraph S) [DecidableRel H.Adj]
    {u b c : S} (hub : H.Adj u b) (huc : H.Adj u c)
    (horth : (u.1.1 = c.1.1 ∧ u.1.1 ≠ b.1.1) ∨ (u.1.2 = c.1.2 ∧ u.1.2 ≠ b.1.2)) :
    IsBend H u ∨ H.degree u = 3 ∨ H.degree u = 4 := by
  have hbc : b ≠ c := by
    rintro rfl
    rcases horth with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
  have hdeg2 : 2 ≤ H.degree u := degree_ge_two_of_ne_adj hbc hub huc
  have hdeg4 : H.degree u ≤ 4 := degree_le_four_of_le hHle u
  rcases (by omega : H.degree u = 2 ∨ H.degree u = 3 ∨ H.degree u = 4) with h2 | h3 | h4
  · left; rw [isBend_iff_degree_two]
    rcases rectGridGraph_adj_iff.mp (inducedGraph_adj.mp (hHle hub)) with ⟨hbr, _⟩ | ⟨hbc', _⟩ <;>
      rcases horth with ⟨hcr, hbnr⟩ | ⟨hcc, hbnc⟩
    · exact absurd hbr hbnr
    · exact ⟨h2, ⟨b, hub, hbr.symm⟩, ⟨c, huc, hcc.symm⟩⟩
    · exact ⟨h2, ⟨c, huc, hcr.symm⟩, ⟨b, hub, hbc'.symm⟩⟩
    · exact absurd hbc' hbnc
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h4)

/-- When `4 ≤ n` and `4 ≤ m`, every horizontal segment `C ∈ horizSegments H` of a connected
subgraph `H ≤ inducedGraph S` of a dominating set `S` contains a join vertex (`IsBend`,
degree `3`, or degree `4`). -/
theorem exists_join_mem_horizSegment {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m)))
    {H : SimpleGraph S} (hHle : H ≤ inducedGraph S) (hconn : H.Connected)
    [DecidableRel H.Adj] {C : Finset S} (hC : C ∈ horizSegments H) :
    ∃ u ∈ C, IsBend H u ∨ H.degree u = 3 ∨ H.degree u = 4 := by
  obtain ⟨r, hr⟩ := exists_row_of_mem_horizSegments hC
  let i : Fin n := if r.1 < 2 then ⟨3, by omega⟩ else ⟨0, by omega⟩
  obtain ⟨w, hwv⟩ := exists_dominated_vertex hS (i, ⟨0, by omega⟩)
  have hwC : w ∉ C := fun hwmem ↦ by
    have hwr : w.1.1.1 = r.1 := congrArg Fin.val (hr w hwmem)
    have hi_far : r.1 + 2 ≤ i.1 ∨ i.1 + 2 ≤ r.1 := by
      dsimp only [i]; split_ifs <;> dsimp only <;> omega
    rcases hwv with hvw | hadj
    · have := congrArg (fun x : Fin n × Fin m ↦ x.1.1) hvw; dsimp at this; omega
    · rw [rectGridGraph_adj, rectGridDist_def] at hadj; dsimp at hadj; omega
  obtain ⟨u₀, hu₀⟩ := nonempty_of_mem_horizSegments hC
  obtain ⟨p⟩ := hconn u₀ w
  obtain ⟨u, huC, b, hbC, hub⟩ := exists_walk_exit C hu₀ hwC p
  have hub_row : u.1.1 ≠ b.1.1 := fun heq ↦
    hbC (mem_horizSegments_closed_adj hC huC (horizSegGraph_adj.mpr ⟨hub, heq⟩))
  obtain ⟨c, _, huc⟩ := exists_horizSegGraph_adj_of_mem_horizSegments hC huC
  obtain ⟨huc_adj, huc_row⟩ := horizSegGraph_adj.mp huc
  exact ⟨u, huC, join_of_exit_and_seg_adj hHle hub huc_adj (Or.inl ⟨huc_row, hub_row⟩)⟩

/-- When `4 ≤ n` and `4 ≤ m`, every vertical segment `C ∈ vertSegments H` of a connected
subgraph `H ≤ inducedGraph S` of a dominating set `S` contains a join vertex (`IsBend`,
degree `3`, or degree `4`). -/
theorem exists_join_mem_vertSegment {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m)))
    {H : SimpleGraph S} (hHle : H ≤ inducedGraph S) (hconn : H.Connected)
    [DecidableRel H.Adj] {C : Finset S} (hC : C ∈ vertSegments H) :
    ∃ u ∈ C, IsBend H u ∨ H.degree u = 3 ∨ H.degree u = 4 := by
  obtain ⟨c, hc⟩ := exists_col_of_mem_vertSegments hC
  let j : Fin m := if c.1 < 2 then ⟨3, by omega⟩ else ⟨0, by omega⟩
  obtain ⟨w, hwv⟩ := exists_dominated_vertex hS (⟨0, by omega⟩, j)
  have hwC : w ∉ C := fun hwmem ↦ by
    have hwc : w.1.2.1 = c.1 := congrArg Fin.val (hc w hwmem)
    have hj_far : c.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ c.1 := by
      dsimp only [j]; split_ifs <;> dsimp only <;> omega
    rcases hwv with hvw | hadj
    · have := congrArg (fun x : Fin n × Fin m ↦ x.2.1) hvw; dsimp at this; omega
    · rw [rectGridGraph_adj, rectGridDist_def] at hadj; dsimp at hadj; omega
  obtain ⟨u₀, hu₀⟩ := nonempty_of_mem_vertSegments hC
  obtain ⟨p⟩ := hconn u₀ w
  obtain ⟨u, huC, b, hbC, hub⟩ := exists_walk_exit C hu₀ hwC p
  have hub_col : u.1.2 ≠ b.1.2 := fun heq ↦
    hbC (mem_vertSegments_closed_adj hC huC (vertSegGraph_adj.mpr ⟨hub, heq⟩))
  obtain ⟨r, _, hur⟩ := exists_vertSegGraph_adj_of_mem_vertSegments hC huC
  obtain ⟨hur_adj, hur_col⟩ := vertSegGraph_adj.mp hur
  exact ⟨u, huC, join_of_exit_and_seg_adj hHle hub hur_adj (Or.inr ⟨hur_col, hub_col⟩)⟩

/-- **Join Lower Bound**: for any connected subgraph `H ≤ inducedGraph S` of a dominating set `S`
of `rectGridGraph n m` (`4 ≤ n`, `4 ≤ m`),
`⌈min m n / 3⌉ ≤ bendCount H + degThreeCount H + degFourCount H`. -/
theorem joins_ge_min_div_three {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m)))
    {H : SimpleGraph S} (hHle : H ≤ inducedGraph S) (hconn : H.Connected) :
    Nat.ceil ((min m n : ℚ) / 3) ≤ bendCount H + degThreeCount H + degFourCount H := by
  classical
  have h4ex := four_le_excess_of_isDominatingSet hn hm hS
  have hcard : 2 ≤ S.card := by
    rw [excess_def] at h4ex
    exact (by omega : 2 ≤ (S ∩ gridBoundary n m).card).trans
      (Finset.card_le_card Finset.inter_subset_left)
  let joins : Finset S :=
    Finset.univ.filter fun u : S ↦ IsBend H u ∨ H.degree u = 3 ∨ H.degree u = 4
  have hjoins_le : joins.card ≤ bendCount H + degThreeCount H + degFourCount H := by
    rw [bendCount_eq_card_filter, degThreeCount_eq_card_filter_degree,
      degFourCount_eq_card_filter_degree]
    exact card_filter_or3_le _ _ _
  rcases spanning_segments_of_connected hS hHle hconn hcard with ⟨hH, _⟩ | ⟨hV, _⟩
  · have hH_le : (horizSegments H).card ≤ joins.card := by
      simpa using card_biUnion_inter_ge_of_disjoint (horizSegments H) joins 1
        (fun _ h₁ _ h₂ hne ↦ disjoint_of_mem_horizSegments h₁ h₂ hne) fun C hC ↦ by
          obtain ⟨u, huC, huJ⟩ := exists_join_mem_horizSegment hn hm hS hHle hconn hC
          exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
            ⟨huC, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huJ⟩⟩⟩
    exact (ceil_min_div_three_le_right m n).trans (hH.trans (hH_le.trans hjoins_le))
  · have hV_le : (vertSegments H).card ≤ joins.card := by
      simpa using card_biUnion_inter_ge_of_disjoint (vertSegments H) joins 1
        (fun _ h₁ _ h₂ hne ↦ disjoint_of_mem_vertSegments h₁ h₂ hne) fun C hC ↦ by
          obtain ⟨u, huC, huJ⟩ := exists_join_mem_vertSegment hn hm hS hHle hconn hC
          exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
            ⟨huC, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huJ⟩⟩⟩
    exact (ceil_min_div_three_le_left m n).trans (hV.trans (hV_le.trans hjoins_le))

/-- Specialization of `joins_ge_min_div_three` to `inducedGraph S`. -/
theorem joins_induced_ge_min_div_three {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m))) :
    Nat.ceil ((min m n : ℚ) / 3) ≤
      inducedBendCount S + inducedDegThreeCount S + inducedDegFourCount S := by
  rw [inducedBendCount_def, inducedDegThreeCount_def, inducedDegFourCount_def]
  exact joins_ge_min_div_three hn hm hS.2 le_rfl (by rw [inducedGraph_def]; exact hS.1)

end JoinsLowerBound

/-! ### 3. Repaired Bends Lemma for Spanning Trees and Counterexample -/

section TreeBends

private lemma degree_eq_sameRow_add_sameCol {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) [DecidableRel T.Adj] (e : S) :
    T.degree e = ((T.neighborFinset e).filter fun w ↦ w.1.1 = e.1.1).card +
      ((T.neighborFinset e).filter fun w ↦ w.1.2 = e.1.2).card := by
  let Nh := (T.neighborFinset e).filter fun w ↦ w.1.1 = e.1.1
  let Nv := (T.neighborFinset e).filter fun w ↦ w.1.2 = e.1.2
  have hpart : T.neighborFinset e = Nh ∪ Nv := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Nh, Nv]
    refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases rectGridGraph_adj_iff.mp (inducedGraph_adj.mp (hTle hadj)) with
        ⟨hr, _⟩ | ⟨hc, _⟩
    · exact Or.inl ⟨hadj, hr.symm⟩
    · exact Or.inr ⟨hadj, hc.symm⟩
  have hdisj : Disjoint Nh Nv := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Nh, Nv] at hw1 hw2
    exact hw1.1.ne (Subtype.ext (Prod.ext hw1.2 hw2.2)).symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  conv_lhs => rw [hpart, Finset.card_union_of_disjoint hdisj]

private lemma card_filter_near_eq_le_two {α : Type*}
    (A : Finset α) (f : α → ℕ) (k : ℕ)
    (hinj : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b)
    (hnear : ∀ a ∈ A, f a + 1 = k ∨ k + 1 = f a) : A.card ≤ 2 := by
  classical
  let s₁ := A.filter fun a ↦ f a + 1 = k
  let s₂ := A.filter fun a ↦ k + 1 = f a
  have hsub : A ⊆ s₁ ∪ s₂ := fun a ha ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, s₁, s₂]
    exact (hnear a ha).elim (fun h ↦ Or.inl ⟨ha, h⟩) (fun h ↦ Or.inr ⟨ha, h⟩)
  have h₁ : s₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [Finset.mem_filter, s₁] at ha hb; exact hinj a ha.1 b hb.1 (by omega)
  have h₂ : s₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [Finset.mem_filter, s₂] at ha hb; exact hinj a ha.1 b hb.1 (by omega)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

private lemma endpoint_mem_leaf_bend_degThree_of_vert {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) [DecidableRel T.Adj]
    [DecidablePred fun u : S ↦ IsBend T u]
    {C : Finset S} (hC : C ∈ vertSegments T) {e : S} (heC : e ∈ C)
    (he_ext : (∀ u ∈ C, e.1.1.1 ≤ u.1.1.1) ∨ (∀ u ∈ C, u.1.1.1 ≤ e.1.1.1)) :
    e ∈ Finset.univ.filter fun u : S ↦ T.degree u = 1 ∨ IsBend T u ∨ T.degree u = 3 := by
  let Nh := (T.neighborFinset e).filter fun w ↦ w.1.1 = e.1.1
  let Nv := (T.neighborFinset e).filter fun w ↦ w.1.2 = e.1.2
  have hdeg_split : T.degree e = Nh.card + Nv.card := degree_eq_sameRow_add_sameCol hTle e
  have hNv_pos : 1 ≤ Nv.card := by
    obtain ⟨w, _, hw⟩ := exists_vertSegGraph_adj_of_mem_vertSegments hC heC
    obtain ⟨hadj, hcol⟩ := vertSegGraph_adj.mp hw
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hcol.symm⟩⟩
  have hNv_le : Nv.card ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Nv] at hw₁ hw₂
    have hw₁C := mem_vertSegments_closed_adj hC heC (vertSegGraph_adj.mpr ⟨hw₁.1, hw₁.2.symm⟩)
    have hw₂C := mem_vertSegments_closed_adj hC heC (vertSegGraph_adj.mpr ⟨hw₂.1, hw₂.2.symm⟩)
    have h₁ := inducedGraph_adj.mp (hTle hw₁.1); have h₂ := inducedGraph_adj.mp (hTle hw₂.1)
    rw [rectGridGraph_adj, rectGridDist_def] at h₁ h₂
    have hc₁ : w₁.1.2.1 = e.1.2.1 := congrArg Fin.val hw₁.2
    have hc₂ : w₂.1.2.1 = e.1.2.1 := congrArg Fin.val hw₂.2
    rcases he_ext with hmin | hmax
    · have := hmin w₁ hw₁C; have := hmin w₂ hw₂C
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (hw₁.2.trans hw₂.2.symm))
    · have := hmax w₁ hw₁C; have := hmax w₂ hw₂C
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (hw₁.2.trans hw₂.2.symm))
  have hNh_le : Nh.card ≤ 2 := card_filter_near_eq_le_two Nh (fun w ↦ w.1.2.1) e.1.2.1
    (fun a ha b hb h ↦ by
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Nh] at ha hb
      exact Subtype.ext (Prod.ext (ha.2.trans hb.2.symm) (Fin.ext h)))
    fun w hw ↦ by
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Nh] at hw
      have hG := inducedGraph_adj.mp (hTle hw.1)
      rw [rectGridGraph_adj, rectGridDist_def] at hG
      have hr : w.1.1.1 = e.1.1.1 := congrArg Fin.val hw.2; omega
  have hNv_eq : Nv.card = 1 := by omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases (by omega : Nh.card = 0 ∨ Nh.card = 1 ∨ Nh.card = 2) with h0 | h1 | h2
  · exact Or.inl (by omega)
  · right; left; rw [isBend_iff_degree_two]
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < Nh.card)
    obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (by omega : 0 < Nv.card)
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Nv, Nh] at hw₁ hw₂
    exact ⟨by omega, ⟨w₁, hw₁.1, hw₁.2⟩, ⟨w₂, hw₂.1, hw₂.2⟩⟩
  · exact Or.inr (Or.inr (by omega))

private lemma endpoint_mem_leaf_bend_degThree_of_horiz {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) [DecidableRel T.Adj]
    [DecidablePred fun u : S ↦ IsBend T u]
    {C : Finset S} (hC : C ∈ horizSegments T) {e : S} (heC : e ∈ C)
    (he_ext : (∀ u ∈ C, e.1.2.1 ≤ u.1.2.1) ∨ (∀ u ∈ C, u.1.2.1 ≤ e.1.2.1)) :
    e ∈ Finset.univ.filter fun u : S ↦ T.degree u = 1 ∨ IsBend T u ∨ T.degree u = 3 := by
  let Nh := (T.neighborFinset e).filter fun w ↦ w.1.1 = e.1.1
  let Nv := (T.neighborFinset e).filter fun w ↦ w.1.2 = e.1.2
  have hdeg_split : T.degree e = Nh.card + Nv.card := degree_eq_sameRow_add_sameCol hTle e
  have hNh_pos : 1 ≤ Nh.card := by
    obtain ⟨w, _, hw⟩ := exists_horizSegGraph_adj_of_mem_horizSegments hC heC
    obtain ⟨hadj, hrow⟩ := horizSegGraph_adj.mp hw
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hrow.symm⟩⟩
  have hNh_le : Nh.card ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Nh] at hw₁ hw₂
    have hw₁C := mem_horizSegments_closed_adj hC heC (horizSegGraph_adj.mpr ⟨hw₁.1, hw₁.2.symm⟩)
    have hw₂C := mem_horizSegments_closed_adj hC heC (horizSegGraph_adj.mpr ⟨hw₂.1, hw₂.2.symm⟩)
    have h₁ := inducedGraph_adj.mp (hTle hw₁.1); have h₂ := inducedGraph_adj.mp (hTle hw₂.1)
    rw [rectGridGraph_adj, rectGridDist_def] at h₁ h₂
    have hr₁ : w₁.1.1.1 = e.1.1.1 := congrArg Fin.val hw₁.2
    have hr₂ : w₂.1.1.1 = e.1.1.1 := congrArg Fin.val hw₂.2
    rcases he_ext with hmin | hmax
    · have := hmin w₁ hw₁C; have := hmin w₂ hw₂C
      exact Subtype.ext (Prod.ext (hw₁.2.trans hw₂.2.symm) (Fin.ext (by omega)))
    · have := hmax w₁ hw₁C; have := hmax w₂ hw₂C
      exact Subtype.ext (Prod.ext (hw₁.2.trans hw₂.2.symm) (Fin.ext (by omega)))
  have hNv_le : Nv.card ≤ 2 := card_filter_near_eq_le_two Nv (fun w ↦ w.1.1.1) e.1.1.1
    (fun a ha b hb h ↦ by
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Nv] at ha hb
      exact Subtype.ext (Prod.ext (Fin.ext h) (ha.2.trans hb.2.symm)))
    fun w hw ↦ by
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Nv] at hw
      have hG := inducedGraph_adj.mp (hTle hw.1)
      rw [rectGridGraph_adj, rectGridDist_def] at hG
      have hc : w.1.2.1 = e.1.2.1 := congrArg Fin.val hw.2; omega
  have hNh_eq : Nh.card = 1 := by omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases (by omega : Nv.card = 0 ∨ Nv.card = 1 ∨ Nv.card = 2) with h0 | h1 | h2
  · exact Or.inl (by omega)
  · right; left; rw [isBend_iff_degree_two]
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < Nh.card)
    obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (by omega : 0 < Nv.card)
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Nh, Nv] at hw₁ hw₂
    exact ⟨by omega, ⟨w₁, hw₁.1, hw₁.2⟩, ⟨w₂, hw₂.1, hw₂.2⟩⟩
  · exact Or.inr (Or.inr (by omega))

private lemma two_le_inter_of_extrema {n m : ℕ} {S : Finset (Fin n × Fin m)} {C : Finset S}
    (h2C : 2 ≤ C.card) (f : S → ℕ) (hinj : ∀ a ∈ C, ∀ b ∈ C, f a = f b → a = b)
    (B : Finset S)
    (hB : ∀ e ∈ C, ((∀ u ∈ C, f e ≤ f u) ∨ (∀ u ∈ C, f u ≤ f e)) → e ∈ B) :
    2 ≤ (C ∩ B).card := by
  have hneC : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨mn, hmnC, hmn⟩ := C.exists_min_image f hneC
  obtain ⟨mx, hmxC, hmx⟩ := C.exists_max_image f hneC
  have hne : mn ≠ mx := fun heq ↦ by
    have hcard1 : C.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ hinj a ha b hb (by
      have ha₁ := hmn a ha; have hb₁ := hmn b hb
      have ha₂ := hmx a ha; have hb₂ := hmx b hb
      rw [← heq] at ha₂ hb₂; omega)
    omega
  exact Finset.one_lt_card.mpr ⟨mn, Finset.mem_inter.mpr ⟨hmnC, hB mn hmnC (Or.inl hmn)⟩,
    mx, Finset.mem_inter.mpr ⟨hmxC, hB mx hmxC (Or.inr hmx)⟩, hne⟩

private lemma two_le_inter_endpoints_vert {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) [DecidableRel T.Adj]
    [DecidablePred fun u : S ↦ IsBend T u] {C : Finset S} (hC : C ∈ vertSegments T) :
    2 ≤ (C ∩ Finset.univ.filter
      (fun u : S ↦ T.degree u = 1 ∨ IsBend T u ∨ T.degree u = 3)).card := by
  obtain ⟨c, hc⟩ := exists_col_of_mem_vertSegments hC
  exact two_le_inter_of_extrema (card_ge_two_of_mem_vertSegments hC) (fun u : S ↦ u.1.1.1)
    (fun a ha b hb h ↦ Subtype.ext (Prod.ext (Fin.ext h) ((hc a ha).trans (hc b hb).symm))) _
    fun _ heC hex ↦ endpoint_mem_leaf_bend_degThree_of_vert hTle hC heC hex

private lemma two_le_inter_endpoints_horiz {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) [DecidableRel T.Adj]
    [DecidablePred fun u : S ↦ IsBend T u] {C : Finset S} (hC : C ∈ horizSegments T) :
    2 ≤ (C ∩ Finset.univ.filter
      (fun u : S ↦ T.degree u = 1 ∨ IsBend T u ∨ T.degree u = 3)).card := by
  obtain ⟨r, hr⟩ := exists_row_of_mem_horizSegments hC
  exact two_le_inter_of_extrema (card_ge_two_of_mem_horizSegments hC) (fun u : S ↦ u.1.2.1)
    (fun a ha b hb h ↦ Subtype.ext (Prod.ext ((hr a ha).trans (hr b hb).symm) (Fin.ext h))) _
    fun _ heC hex ↦ endpoint_mem_leaf_bend_degThree_of_horiz hTle hC heC hex

/-- **Repaired Bends Lemma for Spanning Trees**: for any dominating set `S` of
`rectGridGraph n m` (`4 ≤ n`, `4 ≤ m`) and any spanning tree `T ≤ inducedGraph S`,
`2 * ⌈min m n / 3⌉ + 2 ≤ bendCount T + 2 * leafCount T`. -/
theorem bends_ge_of_isTree {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m)))
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree) :
    2 * Nat.ceil ((min m n : ℚ) / 3) + 2 ≤ bendCount T + 2 * leafCount T := by
  classical
  have h4ex := four_le_excess_of_isDominatingSet hn hm hS
  have hcard : 2 ≤ S.card := by
    rw [excess_def] at h4ex
    exact (by omega : 2 ≤ (S ∩ gridBoundary n m).card).trans
      (Finset.card_le_card Finset.inter_subset_left)
  let B : Finset S := Finset.univ.filter fun u : S ↦ T.degree u = 1 ∨ IsBend T u ∨ T.degree u = 3
  have hB_le : B.card ≤ leafCount T + bendCount T + degThreeCount T := by
    rw [leafCount_eq_card_filter_degree, bendCount_eq_card_filter,
      degThreeCount_eq_card_filter_degree]
    exact card_filter_or3_le _ _ _
  have h2ceil : 2 * Nat.ceil ((min m n : ℚ) / 3) ≤
      leafCount T + bendCount T + degThreeCount T := by
    rcases spanning_segments_of_connected hS hTle hT.connected hcard with ⟨hH, _⟩ | ⟨hV, _⟩
    · have hH_le : 2 * (horizSegments T).card ≤ B.card :=
        card_biUnion_inter_ge_of_disjoint (horizSegments T) B 2
          (fun _ h₁ _ h₂ hne ↦ disjoint_of_mem_horizSegments h₁ h₂ hne)
          fun _ hC ↦ two_le_inter_endpoints_horiz hTle hC
      exact (Nat.mul_le_mul_left 2 ((ceil_min_div_three_le_right m n).trans hH)).trans
        (hH_le.trans hB_le)
    · have hV_le : 2 * (vertSegments T).card ≤ B.card :=
        card_biUnion_inter_ge_of_disjoint (vertSegments T) B 2
          (fun _ h₁ _ h₂ hne ↦ disjoint_of_mem_vertSegments h₁ h₂ hne)
          fun _ hC ↦ two_le_inter_endpoints_vert hTle hC
      exact (Nat.mul_le_mul_left 2 ((ceil_min_div_three_le_left m n).trans hV)).trans
        (hV_le.trans hB_le)
  have hhand := handshake_tree hcard hTle hT
  omega

/-- Integer-subtraction form of `bends_ge_of_isTree`:
`2 * (⌈min m n / 3⌉ - leafCount T + 1) ≤ bendCount T`. -/
theorem intCast_bends_ge_of_isTree {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m)))
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree) :
    2 * ((Nat.ceil ((min m n : ℚ) / 3) : ℤ) - (leafCount T : ℤ) + 1) ≤ (bendCount T : ℤ) := by
  have h : (2 * Nat.ceil ((min m n : ℚ) / 3) + 2 : ℤ) ≤
      ((bendCount T + 2 * leafCount T : ℕ) : ℤ) := by
    exact_mod_cast bends_ge_of_isTree hn hm hS hTle hT
  push_cast at h
  linarith

/-- Specialization of `bends_ge_of_isTree` when `inducedGraph S` is itself a tree. -/
theorem bends_ge_of_isTree_induced {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m)))
    (hT : (inducedGraph S).IsTree) :
    2 * Nat.ceil ((min m n : ℚ) / 3) + 2 ≤ inducedBendCount S + 2 * inducedLeafCount S := by
  rw [inducedBendCount_def, inducedLeafCount_def]
  exact bends_ge_of_isTree hn hm hS le_rfl hT

/-- Integer-subtraction form of `bends_ge_of_isTree_induced`. -/
theorem intCast_bends_ge_of_isTree_induced {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m)))
    (hT : (inducedGraph S).IsTree) :
    2 * ((Nat.ceil ((min m n : ℚ) / 3) : ℤ) - (inducedLeafCount S : ℤ) + 1) ≤
      (inducedBendCount S : ℤ) := by
  have h : (2 * Nat.ceil ((min m n : ℚ) / 3) + 2 : ℤ) ≤
      ((inducedBendCount S + 2 * inducedLeafCount S : ℕ) : ℤ) := by
    exact_mod_cast bends_ge_of_isTree_induced hn hm hS hT
  push_cast at h
  linarith

private lemma degree_ge_three_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c) : 3 ≤ G.degree u := by
  classical
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset u := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha
    · rcases Finset.mem_insert.mp hw' with rfl | hw''
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hb
      · obtain rfl := Finset.mem_singleton.mp hw''
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hc
  have hcard3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard3]
  exact Finset.card_le_card hsub

/-- Counterexample for the unconditioned bends lower bound on cyclic connected dominating sets:
on `rectGridGraph 4 4`, the corner-free `4 × 2` central block `S = {(i, 1), (i, 2) | i : Fin 4}`
is a connected dominating set with `inducedLeafCount S = 0` and `inducedBendCount S = 4 < 6`. -/
theorem errata_bends_counterexample :
    ∃ S : Finset (Fin 4 × Fin 4),
      (rectGridGraph 4 4).IsConnectedDominatingSet (S : Set (Fin 4 × Fin 4)) ∧
      cornerCount 4 4 S = 0 ∧
      (inducedBendCount S : ℤ) <
        2 * ((Nat.ceil ((min 4 4 : ℚ) / 3) : ℤ) - (inducedLeafCount S : ℤ) + 1) := by
  classical
  let S : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun u ↦ u.2.1 = 1 ∨ u.2.1 = 2
  have hS : ∀ {a : Fin 4 × Fin 4}, a ∈ S ↔ a.2.1 = 1 ∨ a.2.1 = 2 := by simp [S]
  have hadj : ∀ {a b : Fin 4 × Fin 4} (ha : a ∈ S) (hb : b ∈ S),
      ((a.1.1 : ℤ) - b.1.1).natAbs + ((a.2.1 : ℤ) - b.2.1).natAbs = 1 →
      (inducedGraph S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun _ _ h ↦ by
    rw [inducedGraph_adj, rectGridGraph_adj, rectGridDist_def]; exact h
  let v01 : S := ⟨(0, 1), hS.mpr (Or.inl rfl)⟩
  let v11 : S := ⟨(1, 1), hS.mpr (Or.inl rfl)⟩
  let v21 : S := ⟨(2, 1), hS.mpr (Or.inl rfl)⟩
  let v31 : S := ⟨(3, 1), hS.mpr (Or.inl rfl)⟩
  have e01 : (inducedGraph S).Adj v01 v11 := hadj _ _ (by decide)
  have e12 : (inducedGraph S).Adj v11 v21 := hadj _ _ (by decide)
  have e23 : (inducedGraph S).Adj v21 v31 := hadj _ _ (by decide)
  have hrow1 : ∀ i : Fin 4,
      (inducedGraph S).Reachable v01 ⟨(i, 1), hS.mpr (Or.inl rfl)⟩ := fun i ↦ by
    fin_cases i
    · exact SimpleGraph.Reachable.refl _
    · exact e01.reachable
    · exact e01.reachable.trans e12.reachable
    · exact (e01.reachable.trans e12.reachable).trans e23.reachable
  have hreach : ∀ u : S, (inducedGraph S).Reachable v01 u := by
    rintro ⟨⟨i, j⟩, hu⟩
    fin_cases j
    · have := hS.mp hu; simp at this
    · exact hrow1 i
    · exact (hrow1 i).trans (hadj (hS.mpr (Or.inl rfl)) hu (by simp)).reachable
    · have := hS.mp hu; simp at this
  have hconn : (inducedGraph S).Connected :=
    { preconnected := fun a b ↦ (hreach a).symm.trans (hreach b), nonempty := ⟨v01⟩ }
  have hdom : (rectGridGraph 4 4).IsDominatingSet (S : Set (Fin 4 × Fin 4)) := by
    rintro ⟨i, j⟩ hv
    fin_cases j
    · refine ⟨(i, 1), hS.mpr (Or.inl rfl), ?_⟩
      rw [rectGridGraph_adj, rectGridDist_def]; simp
    · exact absurd (hS.mpr (Or.inl rfl)) hv
    · exact absurd (hS.mpr (Or.inr rfl)) hv
    · refine ⟨(i, 2), hS.mpr (Or.inr rfl), ?_⟩
      rw [rectGridGraph_adj, rectGridDist_def]; simp
  have hcds : (rectGridGraph 4 4).IsConnectedDominatingSet (S : Set (Fin 4 × Fin 4)) :=
    ⟨by rw [← inducedGraph_def]; exact hconn, hdom⟩
  have hc0 : cornerCount 4 4 S = 0 := by
    rw [cornerCount_eq_zero_iff_disjoint, Finset.disjoint_left]
    intro v hvS hvC
    rw [mem_gridCorners] at hvC; have := hS.mp hvS; omega
  have hopp_mem : ∀ u : S, (u.1.1, if u.1.2.1 = 1 then (2 : Fin 4) else 1) ∈ S := fun u ↦
    hS.mpr (by split_ifs <;> simp)
  have hopp_adj : ∀ u : S,
      (inducedGraph S).Adj u ⟨(u.1.1, if u.1.2.1 = 1 then (2 : Fin 4) else 1), hopp_mem u⟩ :=
    fun u ↦ hadj u.2 (hopp_mem u) (by rcases hS.mp u.2 with hj | hj <;> simp [hj])
  have hdeg_ge : ∀ u : S,
      (if u.1.1.1 = 0 ∨ u.1.1.1 = 3 then 2 else 3) ≤ (inducedGraph S).degree u := fun u ↦ by
    let opp : S := ⟨(u.1.1, if u.1.2.1 = 1 then (2 : Fin 4) else 1), hopp_mem u⟩
    have h1 := hopp_adj u
    have hS_u : u.1.2.1 = 1 ∨ u.1.2.1 = 2 := hS.mp u.2
    have hlt := u.1.1.2
    split_ifs with hbd
    · rcases hbd with hr0 | hr3
      · let dn : S := ⟨(⟨u.1.1.1 + 1, by omega⟩, u.1.2), hS.mpr hS_u⟩
        have hdn : (inducedGraph S).Adj u dn := hadj u.2 dn.2 (by dsimp [dn]; omega)
        exact degree_ge_two_of_ne_adj (fun h ↦ by
          have := congrArg (fun x : S ↦ x.1.1.1) h; dsimp only [opp, dn] at this; omega) h1 hdn
      · let up : S := ⟨(⟨u.1.1.1 - 1, by omega⟩, u.1.2), hS.mpr hS_u⟩
        have hup : (inducedGraph S).Adj u up := hadj u.2 up.2 (by dsimp [up]; omega)
        exact degree_ge_two_of_ne_adj (fun h ↦ by
          have := congrArg (fun x : S ↦ x.1.1.1) h; dsimp only [opp, up] at this; omega) h1 hup
    · let up : S := ⟨(⟨u.1.1.1 - 1, by omega⟩, u.1.2), hS.mpr hS_u⟩
      let dn : S := ⟨(⟨u.1.1.1 + 1, by omega⟩, u.1.2), hS.mpr hS_u⟩
      have hup : (inducedGraph S).Adj u up := hadj u.2 up.2 (by dsimp [up]; omega)
      have hdn : (inducedGraph S).Adj u dn := hadj u.2 dn.2 (by dsimp [dn]; omega)
      exact degree_ge_three_of_adj
        (fun h ↦ by
          have := congrArg (fun x : S ↦ x.1.1.1) h; dsimp only [opp, up] at this; omega)
        (fun h ↦ by
          have := congrArg (fun x : S ↦ x.1.1.1) h; dsimp only [opp, dn] at this; omega)
        (fun h ↦ by
          have := congrArg (fun x : S ↦ x.1.1.1) h; dsimp only [up, dn] at this; omega)
        h1 hup hdn
  have hleaf0 : inducedLeafCount S = 0 := by
    rw [inducedLeafCount_def, leafCount_eq_card_filter_degree, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro u _ h1
    have := hdeg_ge u; split_ifs at this <;> omega
  have hbend_le : inducedBendCount S ≤ 4 := by
    rw [inducedBendCount_def, bendCount_eq_card_filter]
    let f : S → Bool × Bool := fun u ↦ (decide (u.1.1.1 = 0), decide (u.1.2.1 = 1))
    calc (Finset.univ.filter fun u : S ↦ IsBend (inducedGraph S) u).card
        ≤ (Finset.univ : Finset (Bool × Bool)).card :=
          Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) fun a ha b hb heq ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              isBend_iff_degree_two] at ha hb
            have hda := hdeg_ge a; have hdb := hdeg_ge b
            have ha_row : a.1.1.1 = 0 ∨ a.1.1.1 = 3 := by
              split_ifs at hda with h
              · exact h
              · omega
            have hb_row : b.1.1.1 = 0 ∨ b.1.1.1 = 3 := by
              split_ifs at hdb with h
              · exact h
              · omega
            have ha_col := hS.mp a.2; have hb_col := hS.mp b.2
            have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
            simp only [f, decide_eq_decide] at h1 h2
            exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      _ = 4 := by decide
  have hceil : Nat.ceil ((min 4 4 : ℚ) / 3) = 2 := by
    rw [min_self]
    exact le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.lt_ceil.mpr (by norm_num))
  refine ⟨S, hcds, hc0, ?_⟩
  rw [hceil, hleaf0]
  omega

end TreeBends

end Papers.arxiv_2011_11328
