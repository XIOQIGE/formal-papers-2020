module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Samitha Samaranayake,
   "Shareability Network Based Decomposition Approach for Solving Large-scale Single School
   Routing Problems", arXiv:2009.13468v2, https://arxiv.org/abs/2009.13468, DOI:
   https://doi.org/10.1016/j.trc.2022.103691. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.MinPlusClosure
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Data.List.Permutation

import Mathlib.Tactic.Linarith

/-!
# Road Networks, Guarded Shortest-Path Metrics, and Open-Route Path-TSP Costs

Section 3 road-network infrastructure for the Single School Routing Problem (SSRP):

1. **Weighted road networks**: bundled `RoadNetwork V` on a `Quiver V` carrying nonnegative arc
   distances and arc travel times (`arcDist`, `arcTime`).
2. **Extended and guarded shortest-path distances and travel times**: `RoadNetwork.roadDistTop` and
   `RoadNetwork.roadTimeTop` in `WithTop ℝ` built on `Quiver.shortestPathDist`, with conservativity
   and the triangle inequality via `Optimization.shortestPathDist_triangle`; and guarded real-valued
   `RoadNetwork.roadDist` and `RoadNetwork.roadTime` via `WithTop.untop` on strongly connected
   (`Quiver.IsStronglyConnected V`) finite road networks, satisfying nonnegativity, zero diagonal,
   and the triangle inequality.
3. **Open-route path-TSP cost and monotonicity**: `openRouteCost` for visiting a sequence of
   pickup stops before terminating at the school destination `dest`, `openRouteCost_sublist_le`
   for `List.Sublist` under nonnegativity and the triangle inequality, and `minOpenRouteCost`
   minimizing over all visit permutations of a finite stop/student set `P`, proving
   `minOpenRouteCost_mono` (`Q ⊆ P → minOpenRouteCost ... Q ≤ minOpenRouteCost ... P`).

## Main declarations

- `RoadNetwork`, `RoadNetwork.roadDistTop`, `RoadNetwork.roadTimeTop`.
- `RoadNetwork.roadDist`, `RoadNetwork.roadDist_self`, `RoadNetwork.roadDist_nonneg`,
  `RoadNetwork.roadDist_triangle`, `RoadNetwork.roadTime`, `RoadNetwork.roadTime_self`,
  `RoadNetwork.roadTime_nonneg`, `RoadNetwork.roadTime_triangle`.
- `openRouteCost`, `openRouteCost_nonneg`, `openRouteCost_add_left`, `openRouteCost_sublist_le`,
  `minOpenRouteCost`, `minOpenRouteCost_empty`, `minOpenRouteCost_singleton`,
  `minOpenRouteCost_nonneg`, `minOpenRouteCost_le_openRouteCost`, `exists_perm_minOpenRouteCost`,
  `minOpenRouteCost_mono`.

## Source correspondence

- `main.tex` (`arXiv:2009.13468v2`, Section 3, `\label{sec:problem}`,
  lines 334–415; Section 4.2, Claim 1 cost monotonicity, lines 617–630).
- `appendix.tex` (Appendix A, `\label{apend:tsp}`, lines 11–44).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2009_13468

/-! ### Weighted road networks -/

/-- A directed road network `G_r = (V_r, E_r)` equipped with nonnegative arc distances and arc
travel times. -/
@[ext]
structure RoadNetwork (V : Type*) [Quiver V] where
  /-- Physical length of directed road segment `e : u ⟶ v`. -/
  arcDist : ∀ {u v : V}, (u ⟶ v) → ℝ
  /-- Travel time of directed road segment `e : u ⟶ v`. -/
  arcTime : ∀ {u v : V}, (u ⟶ v) → ℝ
  /-- Every road segment has nonnegative distance. -/
  arcDist_nonneg : ∀ {u v : V} (e : u ⟶ v), 0 ≤ arcDist e
  /-- Every road segment has nonnegative travel time. -/
  arcTime_nonneg : ∀ {u v : V} (e : u ⟶ v), 0 ≤ arcTime e

namespace RoadNetwork

section TopMetric

variable {V : Type*} [Quiver V]

/-- Extended shortest-path distance `d_{uv}` in `WithTop ℝ` (taking `⊤` for unreachable pairs). -/
noncomputable def roadDistTop (G : RoadNetwork V) (u v : V) : WithTop ℝ :=
  Quiver.shortestPathDist G.arcDist u v

lemma roadDistTop_def (G : RoadNetwork V) :
    G.roadDistTop = Quiver.shortestPathDist G.arcDist := rfl

@[simp, grind =]
lemma roadDistTop_apply (G : RoadNetwork V) (u v : V) :
    G.roadDistTop u v = Quiver.shortestPathDist G.arcDist u v := rfl

/-- Extended shortest-path travel time `t_{uv}` in `WithTop ℝ` (taking `⊤` for unreachable
pairs). -/
noncomputable def roadTimeTop (G : RoadNetwork V) (u v : V) : WithTop ℝ :=
  Quiver.shortestPathDist G.arcTime u v

lemma roadTimeTop_def (G : RoadNetwork V) :
    G.roadTimeTop = Quiver.shortestPathDist G.arcTime := rfl

@[simp, grind =]
lemma roadTimeTop_apply (G : RoadNetwork V) (u v : V) :
    G.roadTimeTop u v = Quiver.shortestPathDist G.arcTime u v := rfl

/-- Nonnegative arc distances on a `RoadNetwork` form a conservative arc weight. -/
theorem isConservativeWeight_arcDist (G : RoadNetwork V) :
    Quiver.IsConservativeWeight G.arcDist :=
  Quiver.isConservativeWeight_of_nonneg fun _ _ e ↦ G.arcDist_nonneg e

/-- Nonnegative arc travel times on a `RoadNetwork` form a conservative arc weight. -/
theorem isConservativeWeight_arcTime (G : RoadNetwork V) :
    Quiver.IsConservativeWeight G.arcTime :=
  Quiver.isConservativeWeight_of_nonneg fun _ _ e ↦ G.arcTime_nonneg e

/-- Extended shortest-path distance from any vertex to itself is `0`. -/
theorem roadDistTop_self (G : RoadNetwork V) (u : V) : G.roadDistTop u u = 0 := by
  rw [roadDistTop_apply]
  exact G.isConservativeWeight_arcDist.shortestPathDist_self u

/-- Extended shortest-path travel time from any vertex to itself is `0`. -/
theorem roadTimeTop_self (G : RoadNetwork V) (u : V) : G.roadTimeTop u u = 0 := by
  rw [roadTimeTop_apply]
  exact G.isConservativeWeight_arcTime.shortestPathDist_self u

section FiniteRoadTop
variable [Finite V] [∀ u v : V, Finite (u ⟶ v)]

/-- Extended shortest-path distances on a finite road network are nonnegative. -/
theorem roadDistTop_nonneg (G : RoadNetwork V) (u v : V) : 0 ≤ G.roadDistTop u v := by
  rw [roadDistTop_apply]
  exact G.isConservativeWeight_arcDist.le_shortestPathDist_iff.mpr fun p ↦
    WithTop.coe_le_coe.mpr (p.addWeight_nonneg fun _ _ e ↦ G.arcDist_nonneg e)

/-- Extended shortest-path travel times on a finite road network are nonnegative. -/
theorem roadTimeTop_nonneg (G : RoadNetwork V) (u v : V) : 0 ≤ G.roadTimeTop u v := by
  rw [roadTimeTop_apply]
  exact G.isConservativeWeight_arcTime.le_shortestPathDist_iff.mpr fun p ↦
    WithTop.coe_le_coe.mpr (p.addWeight_nonneg fun _ _ e ↦ G.arcTime_nonneg e)

/-- All-pairs triangle inequality for extended shortest-path distances in `WithTop ℝ`. -/
theorem roadDistTop_triangle (G : RoadNetwork V) (i k j : V) :
    G.roadDistTop i j ≤ G.roadDistTop i k + G.roadDistTop k j := by
  simp only [roadDistTop_apply]
  exact Optimization.shortestPathDist_triangle G.isConservativeWeight_arcDist i k j

/-- All-pairs triangle inequality for extended shortest-path travel times in `WithTop ℝ`. -/
theorem roadTimeTop_triangle (G : RoadNetwork V) (i k j : V) :
    G.roadTimeTop i j ≤ G.roadTimeTop i k + G.roadTimeTop k j := by
  simp only [roadTimeTop_apply]
  exact Optimization.shortestPathDist_triangle G.isConservativeWeight_arcTime i k j

end FiniteRoadTop

end TopMetric

/-! ### Guarded real-valued shortest-path distances and travel times -/

section GuardedShortestPath

variable {V : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]

/-- On a strongly connected finite road network, every extended shortest-path distance is finite. -/
theorem roadDistTop_ne_top (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V) (u v : V) :
    G.roadDistTop u v ≠ ⊤ := by
  rw [roadDistTop_apply]
  exact G.isConservativeWeight_arcDist.shortestPathDist_ne_top_iff.mpr
    ((Quiver.isStronglyConnected_iff V).mp hconn u v)

/-- On a strongly connected finite road network, every extended shortest-path travel time is
finite. -/
theorem roadTimeTop_ne_top (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V) (u v : V) :
    G.roadTimeTop u v ≠ ⊤ := by
  rw [roadTimeTop_apply]
  exact G.isConservativeWeight_arcTime.shortestPathDist_ne_top_iff.mpr
    ((Quiver.isStronglyConnected_iff V).mp hconn u v)

/-- Guarded real-valued shortest-path distance `d_{uv}` on a strongly connected finite road
network. -/
noncomputable def roadDist (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V)
    (u v : V) : ℝ :=
  (G.roadDistTop u v).untop (G.roadDistTop_ne_top hconn u v)

lemma roadDist_def (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V) (u v : V) :
    G.roadDist hconn u v = (G.roadDistTop u v).untop (G.roadDistTop_ne_top hconn u v) := rfl

/-- Coercing `G.roadDist hconn u v` into `WithTop ℝ` recovers `G.roadDistTop u v`. -/
@[simp, grind =]
theorem coe_roadDist (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V) (u v : V) :
    (G.roadDist hconn u v : WithTop ℝ) = G.roadDistTop u v := by
  rw [roadDist_def]
  exact WithTop.coe_untop _ _

/-- Guarded real-valued shortest-path travel time `t_{uv}` on a strongly connected finite road
network. -/
noncomputable def roadTime (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V)
    (u v : V) : ℝ :=
  (G.roadTimeTop u v).untop (G.roadTimeTop_ne_top hconn u v)

lemma roadTime_def (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V) (u v : V) :
    G.roadTime hconn u v = (G.roadTimeTop u v).untop (G.roadTimeTop_ne_top hconn u v) := rfl

/-- Coercing `G.roadTime hconn u v` into `WithTop ℝ` recovers `G.roadTimeTop u v`. -/
@[simp, grind =]
theorem coe_roadTime (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V) (u v : V) :
    (G.roadTime hconn u v : WithTop ℝ) = G.roadTimeTop u v := by
  rw [roadTime_def]
  exact WithTop.coe_untop _ _

/-- Shortest-path distance from any vertex to itself is `0`. -/
@[simp]
theorem roadDist_self (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V) (u : V) :
    G.roadDist hconn u u = 0 := by
  rw [← WithTop.coe_inj, coe_roadDist, roadDistTop_self, WithTop.coe_zero]

/-- Shortest-path travel time from any vertex to itself is `0`. -/
@[simp]
theorem roadTime_self (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V) (u : V) :
    G.roadTime hconn u u = 0 := by
  rw [← WithTop.coe_inj, coe_roadTime, roadTimeTop_self, WithTop.coe_zero]

/-- Real-valued shortest-path distances are nonnegative. -/
theorem roadDist_nonneg (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V) (u v : V) :
    0 ≤ G.roadDist hconn u v := by
  rw [← WithTop.coe_le_coe, WithTop.coe_zero, coe_roadDist]
  exact G.roadDistTop_nonneg u v

/-- Real-valued shortest-path travel times are nonnegative. -/
theorem roadTime_nonneg (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V) (u v : V) :
    0 ≤ G.roadTime hconn u v := by
  rw [← WithTop.coe_le_coe, WithTop.coe_zero, coe_roadTime]
  exact G.roadTimeTop_nonneg u v

/-- Real-valued shortest-path distances satisfy the all-pairs triangle inequality. -/
theorem roadDist_triangle (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V) (i k j : V) :
    G.roadDist hconn i j ≤ G.roadDist hconn i k + G.roadDist hconn k j := by
  rw [← WithTop.coe_le_coe, WithTop.coe_add, coe_roadDist, coe_roadDist, coe_roadDist]
  exact G.roadDistTop_triangle i k j

/-- Real-valued shortest-path travel times satisfy the all-pairs triangle inequality. -/
theorem roadTime_triangle (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V) (i k j : V) :
    G.roadTime hconn i j ≤ G.roadTime hconn i k + G.roadTime hconn k j := by
  rw [← WithTop.coe_le_coe, WithTop.coe_add, coe_roadTime, coe_roadTime, coe_roadTime]
  exact G.roadTimeTop_triangle i k j

/-- Every directed walk `p : Path u v` upper-bounds `G.roadDist hconn u v` by its arc-distance
sum. -/
theorem roadDist_le_addWeight (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V)
    {u v : V} (p : Quiver.Path u v) :
    G.roadDist hconn u v ≤ p.addWeight G.arcDist := by
  rw [← WithTop.coe_le_coe, coe_roadDist, roadDistTop_apply]
  exact G.isConservativeWeight_arcDist.shortestPathDist_le_addWeight p

/-- Every directed walk `p : Path u v` upper-bounds `G.roadTime hconn u v` by its arc-time sum. -/
theorem roadTime_le_addWeight (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V)
    {u v : V} (p : Quiver.Path u v) :
    G.roadTime hconn u v ≤ p.addWeight G.arcTime := by
  rw [← WithTop.coe_le_coe, coe_roadTime, roadTimeTop_apply]
  exact G.isConservativeWeight_arcTime.shortestPathDist_le_addWeight p

/-- Any feasible node potential for `G.arcDist` lower-bounds `G.roadDist hconn u v`. -/
theorem sub_le_roadDist_of_isFeasiblePotential (G : RoadNetwork V)
    (hconn : Quiver.IsStronglyConnected V) {π : V → ℝ}
    (hπ : Quiver.IsFeasiblePotential G.arcDist π) (u v : V) :
    π v - π u ≤ G.roadDist hconn u v := by
  rw [← WithTop.coe_le_coe, coe_roadDist, roadDistTop_apply]
  exact G.isConservativeWeight_arcDist.le_shortestPathDist_iff.mpr fun p ↦
    WithTop.coe_le_coe.mpr (hπ.sub_le_addWeight p)

/-- Any feasible node potential for `G.arcTime` lower-bounds `G.roadTime hconn u v`. -/
theorem sub_le_roadTime_of_isFeasiblePotential (G : RoadNetwork V)
    (hconn : Quiver.IsStronglyConnected V) {π : V → ℝ}
    (hπ : Quiver.IsFeasiblePotential G.arcTime π) (u v : V) :
    π v - π u ≤ G.roadTime hconn u v := by
  rw [← WithTop.coe_le_coe, coe_roadTime, roadTimeTop_apply]
  exact G.isConservativeWeight_arcTime.le_shortestPathDist_iff.mpr fun p ↦
    WithTop.coe_le_coe.mpr (hπ.sub_le_addWeight p)

/-- Every shortest-path distance `G.roadDist hconn u v` is attained by a simple directed walk. -/
theorem exists_path_addWeight_eq_roadDist (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V)
    (u v : V) : ∃ p : Quiver.Path u v, p.addWeight G.arcDist = G.roadDist hconn u v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨p, -, -, hp⟩ :=
    G.isConservativeWeight_arcDist.exists_lt_card_addWeight_eq_shortestPathDist
      ((Quiver.isStronglyConnected_iff V).mp hconn u v)
  refine ⟨p, ?_⟩
  rw [← WithTop.coe_inj, coe_roadDist, roadDistTop_apply, hp]

/-- Every shortest-path travel time `G.roadTime hconn u v` is attained by a simple directed
walk. -/
theorem exists_path_addWeight_eq_roadTime (G : RoadNetwork V) (hconn : Quiver.IsStronglyConnected V)
    (u v : V) : ∃ p : Quiver.Path u v, p.addWeight G.arcTime = G.roadTime hconn u v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨p, -, -, hp⟩ :=
    G.isConservativeWeight_arcTime.exists_lt_card_addWeight_eq_shortestPathDist
      ((Quiver.isStronglyConnected_iff V).mp hconn u v)
  refine ⟨p, ?_⟩
  rw [← WithTop.coe_inj, coe_roadTime, roadTimeTop_apply, hp]

end GuardedShortestPath

end RoadNetwork

/-! ### Open-route path-TSP cost and subset monotonicity -/

section OpenRouteCost

/-- Total cost of an open route visiting the pickup sequence `l : List V` in order and finishing
at the school destination `dest : V` (`[] ↦ 0`, `[u] ↦ w u dest`,
`u :: v :: r ↦ w u v + openRouteCost w dest (v :: r)`). -/
def openRouteCost {V : Type*} (w : V → V → ℝ) (dest : V) : List V → ℝ
  | [] => 0
  | [u] => w u dest
  | u :: v :: r => w u v + openRouteCost w dest (v :: r)

@[simp, grind =]
lemma openRouteCost_nil {V : Type*} (w : V → V → ℝ) (dest : V) :
    openRouteCost w dest [] = 0 := rfl

@[simp, grind =]
lemma openRouteCost_singleton {V : Type*} (w : V → V → ℝ) (dest u : V) :
    openRouteCost w dest [u] = w u dest := rfl

@[simp, grind =]
lemma openRouteCost_cons_cons {V : Type*} (w : V → V → ℝ) (dest u v : V) (r : List V) :
    openRouteCost w dest (u :: v :: r) = w u v + openRouteCost w dest (v :: r) := rfl

/-- Nonnegativity of `openRouteCost` under nonnegative edge weights. -/
theorem openRouteCost_nonneg {V : Type*} {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j) (dest : V) :
    ∀ l : List V, 0 ≤ openRouteCost w dest l
  | [] => le_rfl
  | [u] => hw u dest
  | u :: v :: r => add_nonneg (hw u v) (openRouteCost_nonneg hw dest (v :: r))

/-- Adding a left-endpoint vertex weight `d i` to every arc weight `w i j` adds `(l.map d).sum`
to `openRouteCost`. -/
theorem openRouteCost_add_left {V : Type*} (w : V → V → ℝ) (d : V → ℝ) (dest : V) :
    ∀ l : List V,
      openRouteCost (fun i j ↦ w i j + d i) dest l = openRouteCost w dest l + (l.map d).sum
  | [] => by simp
  | [u] => by simp
  | u :: v :: r => by
    simp only [openRouteCost_cons_cons, openRouteCost_add_left w d dest (v :: r),
      List.map_cons, List.sum_cons]
    linarith

private lemma openRouteCost_cons_le {V : Type*} {w : V → V → ℝ} (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (dest a : V) : ∀ l : List V, openRouteCost w dest l ≤ openRouteCost w dest (a :: l)
  | [] => by simp [hw_nonneg a dest]
  | b :: r => by
    rw [openRouteCost_cons_cons]
    exact le_add_of_nonneg_left (hw_nonneg a b)

private lemma openRouteCost_cons_le_cons_cons {V : Type*} {w : V → V → ℝ}
    (hw_tri : ∀ i k j, w i j ≤ w i k + w k j) (dest a b : V) :
    ∀ l : List V, openRouteCost w dest (a :: l) ≤ openRouteCost w dest (a :: b :: l)
  | [] => by
    rw [openRouteCost_singleton, openRouteCost_cons_cons, openRouteCost_singleton]
    exact hw_tri a b dest
  | c :: r => by
    rw [openRouteCost_cons_cons, openRouteCost_cons_cons, openRouteCost_cons_cons]
    linarith [hw_tri a b c]

private lemma openRouteCost_sublist_le_pair {V : Type*} {w : V → V → ℝ}
    (hw_nonneg : ∀ i j, 0 ≤ w i j) (hw_tri : ∀ i k j, w i j ≤ w i k + w k j) (dest : V)
    {l₁ l₂ : List V} (hsub : List.Sublist l₁ l₂) :
    openRouteCost w dest l₁ ≤ openRouteCost w dest l₂ ∧
      ∀ a : V, openRouteCost w dest (a :: l₁) ≤ openRouteCost w dest (a :: l₂) := by
  induction hsub with
  | slnil => exact ⟨le_rfl, fun _ ↦ le_rfl⟩
  | @cons l₁ l₂ b _ ih =>
    refine ⟨ih.1.trans (openRouteCost_cons_le hw_nonneg dest b l₂), fun a ↦ ?_⟩
    exact (ih.2 a).trans (openRouteCost_cons_le_cons_cons hw_tri dest a b l₂)
  | @cons_cons l₁ l₂ b _ ih =>
    refine ⟨ih.2 b, fun a ↦ ?_⟩
    rw [openRouteCost_cons_cons, openRouteCost_cons_cons]
    exact add_le_add_right (ih.2 b) (w a b)

/-- Under nonnegative edge weights satisfying the triangle inequality, `openRouteCost` is
monotone with respect to `List.Sublist`. -/
theorem openRouteCost_sublist_le {V : Type*} {w : V → V → ℝ} (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hw_tri : ∀ i k j, w i j ≤ w i k + w k j) (dest : V) {l₁ l₂ : List V}
    (hsub : List.Sublist l₁ l₂) :
    openRouteCost w dest l₁ ≤ openRouteCost w dest l₂ :=
  (openRouteCost_sublist_le_pair hw_nonneg hw_tri dest hsub).1

/-- Minimum open-route path-TSP cost over all visit permutations of a finite subset `P : Finset β`,
mapped via `loc : β → V` to road-network vertices and terminating at `dest : V`. -/
noncomputable def minOpenRouteCost {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (P : Finset β) : ℝ := by
  classical
  exact P.toList.permutations.toFinset.inf'
    (show P.toList.permutations.toFinset.Nonempty from
      ⟨P.toList, List.mem_toFinset.mpr (List.mem_permutations.mpr List.Perm.rfl)⟩)
    fun l ↦ openRouteCost w dest (l.map loc)

lemma minOpenRouteCost_def {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (P : Finset β) :
    minOpenRouteCost w loc dest P =
      (by
        classical
        exact P.toList.permutations.toFinset.inf'
          (show P.toList.permutations.toFinset.Nonempty from
            ⟨P.toList, List.mem_toFinset.mpr (List.mem_permutations.mpr List.Perm.rfl)⟩)
          fun l ↦ openRouteCost w dest (l.map loc)) := rfl

/-- Any permutation `l` of `P.toList` upper-bounds `minOpenRouteCost w loc dest P` by its
`openRouteCost`. -/
theorem minOpenRouteCost_le_openRouteCost {V β : Type*} (w : V → V → ℝ) (loc : β → V)
    (dest : V) {P : Finset β} {l : List β} (hl : List.Perm l P.toList) :
    minOpenRouteCost w loc dest P ≤ openRouteCost w dest (l.map loc) := by
  classical
  rw [minOpenRouteCost_def]
  exact Finset.inf'_le (fun l' ↦ openRouteCost w dest (l'.map loc))
    (List.mem_toFinset.mpr (List.mem_permutations.mpr hl))

/-- Greatest-lower-bound characterization of `minOpenRouteCost` over permutations of `P.toList`. -/
theorem le_minOpenRouteCost_iff {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (P : Finset β) (r : ℝ) :
    r ≤ minOpenRouteCost w loc dest P ↔
      ∀ l : List β, List.Perm l P.toList → r ≤ openRouteCost w dest (l.map loc) := by
  classical
  refine ⟨fun hr l hl ↦ hr.trans (minOpenRouteCost_le_openRouteCost w loc dest hl), fun hall ↦ ?_⟩
  rw [minOpenRouteCost_def]
  refine Finset.le_inf' _ _ fun l hl ↦ ?_
  exact hall l (List.mem_permutations.mp (List.mem_toFinset.mp hl))

/-- Some permutation `l` of `P.toList` attains `minOpenRouteCost w loc dest P`. -/
theorem exists_perm_minOpenRouteCost {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (P : Finset β) :
    ∃ l : List β, List.Perm l P.toList ∧
      minOpenRouteCost w loc dest P = openRouteCost w dest (l.map loc) := by
  classical
  rw [minOpenRouteCost_def]
  obtain ⟨l, hl_mem, hl_eq⟩ := Finset.exists_mem_eq_inf'
    (show P.toList.permutations.toFinset.Nonempty from
      ⟨P.toList, List.mem_toFinset.mpr (List.mem_permutations.mpr List.Perm.rfl)⟩)
    (fun l' ↦ openRouteCost w dest (l'.map loc))
  exact ⟨l, List.mem_permutations.mp (List.mem_toFinset.mp hl_mem), hl_eq⟩

/-- A list `l` is a permutation of `P.toList` iff `l` is duplicate-free with the same elements as
`P`. -/
theorem perm_toList_iff {β : Type*} {P : Finset β} {l : List β} :
    List.Perm l P.toList ↔ l.Nodup ∧ ∀ b : β, b ∈ l ↔ b ∈ P := by
  refine ⟨fun hp ↦ ⟨hp.nodup_iff.mpr P.nodup_toList, fun b ↦ hp.mem_iff.trans Finset.mem_toList⟩,
    fun ⟨hnd, hmem⟩ ↦ ?_⟩
  exact (List.perm_ext_iff_of_nodup hnd P.nodup_toList).mpr fun b ↦
    (hmem b).trans Finset.mem_toList.symm

/-- Empty pickup set has `minOpenRouteCost` equal to `0`. -/
@[simp]
theorem minOpenRouteCost_empty {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V) :
    minOpenRouteCost w loc dest ∅ = 0 := by
  obtain ⟨l, hl_perm, hl_eq⟩ := exists_perm_minOpenRouteCost w loc dest (∅ : Finset β)
  rw [Finset.toList_empty, List.perm_nil] at hl_perm
  simp [hl_eq, hl_perm]

/-- Singleton pickup set `{b}` has `minOpenRouteCost` equal to `w (loc b) dest`. -/
@[simp]
theorem minOpenRouteCost_singleton {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (b : β) : minOpenRouteCost w loc dest {b} = w (loc b) dest := by
  obtain ⟨l, hl_perm, hl_eq⟩ := exists_perm_minOpenRouteCost w loc dest ({b} : Finset β)
  rw [Finset.toList_singleton, List.perm_singleton] at hl_perm
  simp [hl_eq, hl_perm]

/-- Nonnegativity of `minOpenRouteCost` under nonnegative edge weights. -/
theorem minOpenRouteCost_nonneg {V β : Type*} {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (loc : β → V) (dest : V) (P : Finset β) : 0 ≤ minOpenRouteCost w loc dest P := by
  obtain ⟨l, -, hl_eq⟩ := exists_perm_minOpenRouteCost w loc dest P
  rw [hl_eq]
  exact openRouteCost_nonneg hw dest (l.map loc)

/-- **Subset monotonicity of optimal open-route cost**: under nonnegative edge weights satisfying
the triangle inequality, removing students/stops (`Q ⊆ P`) cannot increase `minOpenRouteCost`. -/
theorem minOpenRouteCost_mono {V β : Type*} {w : V → V → ℝ} (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hw_tri : ∀ i k j, w i j ≤ w i k + w k j) (loc : β → V) (dest : V) {Q P : Finset β}
    (hQP : Q ⊆ P) :
    minOpenRouteCost w loc dest Q ≤ minOpenRouteCost w loc dest P := by
  classical
  obtain ⟨l, hl_perm, hl_eq⟩ := exists_perm_minOpenRouteCost w loc dest P
  let l' : List β := l.filter (fun b ↦ decide (b ∈ Q))
  have hl'_perm : List.Perm l' Q.toList := by
    refine perm_toList_iff.mpr ⟨(hl_perm.nodup_iff.mpr P.nodup_toList).filter _, fun b ↦ ?_⟩
    simp only [l', List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hb ↦ hb.2, fun hb ↦ ⟨hl_perm.mem_iff.mpr (Finset.mem_toList.mpr (hQP hb)), hb⟩⟩
  have hsub : List.Sublist (l'.map loc) (l.map loc) := List.filter_sublist.map loc
  calc
    minOpenRouteCost w loc dest Q ≤ openRouteCost w dest (l'.map loc) :=
      minOpenRouteCost_le_openRouteCost w loc dest hl'_perm
    _ ≤ openRouteCost w dest (l.map loc) :=
      openRouteCost_sublist_le hw_nonneg hw_tri dest hsub
    _ = minOpenRouteCost w loc dest P := hl_eq.symm

end OpenRouteCost

end Papers.arxiv_2009_13468
