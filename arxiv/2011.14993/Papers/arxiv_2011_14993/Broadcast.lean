module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivakorn Sanguanmoo, "Domination broadcast:
   A case study on a combination of cycle graph and sunlet graph", arXiv:2011.14993,
   https://arxiv.org/abs/2011.14993v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dominating Broadcasts, Efficient Broadcasts, and Metric Bounds on Simple Graphs

This module formalizes the foundational graph-metric bridges, dominating broadcast theory,
concrete graph benchmarks, and general structural corollaries from Sivakorn Sanguanmoo,
*Domination broadcast: A case study on a combination of cycle graph and sunlet graph*
(`arXiv:2011.14993v1`), under standard Lean axioms on canonical Mathlib `SimpleGraph` carriers.

## Main declarations

- `Papers.arxiv_2011_14993.natEccent`, `Papers.arxiv_2011_14993.natRadius`:
  `ℕ`-valued vertex eccentricity and graph radius bridges over `SimpleGraph.eccent` and
  `SimpleGraph.radius`, with exact `ℕ∞` cast and `Finset.sup` / `Finset.inf'` evaluations on
  connected finite graphs and isomorphism invariance.
- `Papers.arxiv_2011_14993.fig1Graph`:
  the 5-vertex paw graph benchmark (`{A, B, C}` triangle with tail `C—D—E`) with exact pairwise
  distances, vertex eccentricities, radius `2`, and diameter `3`.
- `Papers.arxiv_2011_14993.ReceivesSignal`, `Papers.arxiv_2011_14993.signalBall`,
  `Papers.arxiv_2011_14993.IsDominatingBroadcast`, `Papers.arxiv_2011_14993.broadcastCost`,
  `Papers.arxiv_2011_14993.broadcastNumber`, `Papers.arxiv_2011_14993.IsOptimalBroadcast`,
  `Papers.arxiv_2011_14993.IsEfficientBroadcast`:
  signal reception (guarded via `SimpleGraph.edist` so unreachable vertices at distance `⊤` never
  receive spurious signals), dominating broadcasts, total strength cost, the broadcast domination
  number `γ_b(G)`, optimal broadcasts, and efficient broadcasts.
- `Papers.arxiv_2011_14993.ceil_div_three_eq`,
  `Papers.arxiv_2011_14993.ceil_add_one_div_two_eq`,
  `Papers.arxiv_2011_14993.div_three_le_broadcastCost_of_card_ball_le`,
  `Papers.arxiv_2011_14993.div_three_le_broadcastNumber_of_card_ball_le`,
  `Papers.arxiv_2011_14993.ceil_div_three_le_broadcastCost_of_card_ball_le`,
  `Papers.arxiv_2011_14993.ceil_div_three_le_broadcastNumber_of_card_ball_le`:
  rational ceiling bridges `⌈n / 3⌉ = (n + 2) / 3` and `⌈(n + 1) / 2⌉ = (n + 2) / 2` together with
  the closed-ball covering lower bound `⌈|V| / 3⌉ ≤ γ_b(G)` whenever every positive-radius closed
  ball has cardinality at most `2 q + 1`.
- `Papers.arxiv_2011_14993.fig7Graph`, `Papers.arxiv_2011_14993.fig7Broadcast`,
  `Papers.arxiv_2011_14993.fig8Broadcast`:
  concrete 7-vertex graph benchmark with `γ_b(H) = 3`, exhibiting both a two-station optimal
  non-efficient broadcast with overlapping reception and a single-station optimal efficient
  broadcast.
- `Papers.arxiv_2011_14993.exists_isEfficientBroadcast_isOptimalBroadcast`:
  Erwin's theorem that every finite simple graph admits an optimal dominating broadcast that is
  simultaneously efficient, proved under standard Lean axioms via shortest-walk station merging.
- `Papers.arxiv_2011_14993.coe_broadcastNumber_le_radius`,
  `Papers.arxiv_2011_14993.broadcastNumber_le_natRadius`,
  `Papers.arxiv_2011_14993.broadcastNumber_le_max_one_natRadius`,
  `Papers.arxiv_2011_14993.broadcastNumber_of_unique`,
  `Papers.arxiv_2011_14993.not_broadcastNumber_le_natRadius_of_unique`,
  `Papers.arxiv_2011_14993.broadcastNumber_pathGraph_one`,
  `Papers.arxiv_2011_14993.natRadius_pathGraph_one`,
  `Papers.arxiv_2011_14993.not_broadcastNumber_le_natRadius_pathGraph_one`:
  the radius upper bound `γ_b(G) ≤ rad(G)` on nontrivial finite graphs, the unrestricted repair
  `γ_b(G) ≤ max 1 (rad(G))` on connected finite graphs, and the single-vertex boundary evaluation
  on `P_1` (`γ_b(P_1) = 1` vs. `rad(P_1) = 0`).
- `Papers.arxiv_2011_14993.broadcastNumber_anti`,
  `Papers.arxiv_2011_14993.broadcastNumber_sup_fromEdgeSet_singleton_le`:
  antitonicity of `γ_b(G)` under subgraph inclusion and single-edge addition `G + AB`.

## Source correspondence

- Section 2, Terms 1–4 & Figure 1 (lines 43–66): `SimpleGraph.dist`, `SimpleGraph.edist`,
  `natEccent`, `natRadius`, `SimpleGraph.diam`, `iso_eccent_eq`, `iso_natEccent_eq`,
  `iso_radius_eq`, `iso_natRadius_eq`, `iso_ediam_eq`, `iso_diam_eq`, and `fig1Graph` evaluations.
- Section 3.2, Definitions 5–9 & Figures 6–8 (lines 105–155): `ReceivesSignal`,
  `IsDominatingBroadcast`, `broadcastCost`, `broadcastNumber`, `IsOptimalBroadcast`,
  `IsEfficientBroadcast`, `fig7Graph`, `fig7Broadcast`, and `fig8Broadcast`.
- Section 4, Corollary 1 (line 142, citing Erwin 2001):
  `exists_isEfficientBroadcast_isOptimalBroadcast`.
- Section 4, Corollary 3 (lines 196–199): `coe_broadcastNumber_le_radius`,
  `broadcastNumber_le_natRadius`, `broadcastNumber_le_max_one_natRadius`, and single-vertex
  sharpness `broadcastNumber_of_unique`, `natRadius_of_subsingleton`,
  `not_broadcastNumber_le_natRadius_of_unique`, `broadcastNumber_pathGraph_one`,
  `natRadius_pathGraph_one`, and `not_broadcastNumber_le_natRadius_pathGraph_one`.
- Section 4, Corollary 5 (lines 227–231): `broadcastNumber_anti` and
  `broadcastNumber_sup_fromEdgeSet_singleton_le`.
- Section 5, Theorems 1–2 ceiling arithmetic & ball-covering lower bound (lines 235–342):
  `ceil_div_three_eq`, `ceil_add_one_div_two_eq`,
  `div_three_le_broadcastCost_of_card_ball_le`, `div_three_le_broadcastNumber_of_card_ball_le`,
  `ceil_div_three_le_broadcastCost_of_card_ball_le`, and
  `ceil_div_three_le_broadcastNumber_of_card_ball_le`.

## Formalization Notes

In Section 4, Corollary 3 (`γ_b(G) ≤ rad(G)`, line 196 of `arXiv:2011.14993v1`), on the connected
1-vertex path graph `P_1` (`SimpleGraph.pathGraph 1`) the eccentricity and radius equal `0`
(`natRadius_pathGraph_one`), whereas Definitions 5–6 require every active broadcast station to
carry positive integer strength `m ≥ 1` (consistent with `γ_b(P_1) = 1` in Corollary 4 and
Definition 10), giving `γ_b(P_1) = 1 > 0 = rad(P_1)` (`broadcastNumber_pathGraph_one`,
`not_broadcastNumber_le_natRadius_pathGraph_one`). The bound `γ_b(G) ≤ rad(G)` holds for every
connected finite graph with at least two vertices (`broadcastNumber_le_natRadius`), and
`γ_b(G) ≤ max 1 (rad(G))` holds for every connected finite graph without vertex-count restriction
(`broadcastNumber_le_max_one_natRadius`).
-/

@[expose] public section

namespace Papers.arxiv_2011_14993

/-! ### Graph metric bridges (`natEccent`, `natRadius`, `diam`) -/

section MetricBridges

variable {V W : Type*}

/-- Natural-number eccentricity `e(v)` of a vertex `v` in a simple graph `G`, obtained from
`SimpleGraph.eccent` via `ENat.toNat` (taking the default value `0` when `G.eccent v = ⊤`). -/
noncomputable def natEccent (G : SimpleGraph V) (v : V) : ℕ :=
  (G.eccent v).toNat

theorem natEccent_def (G : SimpleGraph V) (v : V) : natEccent G v = (G.eccent v).toNat :=
  rfl

/-- Natural-number radius `rad(G)` of a simple graph `G`, obtained from `SimpleGraph.radius` via
`ENat.toNat` (taking the default value `0` when `G.radius = ⊤`). -/
noncomputable def natRadius (G : SimpleGraph V) : ℕ :=
  G.radius.toNat

theorem natRadius_def (G : SimpleGraph V) : natRadius G = G.radius.toNat :=
  rfl

/-- In a connected finite graph, every vertex has finite extended eccentricity (`≠ ⊤`). -/
theorem eccent_ne_top_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    G.eccent v ≠ ⊤ := by
  obtain ⟨u, hu⟩ := G.exists_edist_eq_eccent_of_finite v
  rw [← hu, SimpleGraph.edist_ne_top_iff_reachable]
  exact hconn v u

@[simp]
theorem coe_natEccent_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    (natEccent G v : ℕ∞) = G.eccent v :=
  ENat.natCast_toNat (eccent_ne_top_of_connected hconn v)

theorem natEccent_eq_zero_of_not_connected {G : SimpleGraph V} (h : ¬G.Connected) (v : V) :
    natEccent G v = 0 := by
  rw [natEccent, G.eccent_eq_top_of_not_connected h, ENat.toNat_top]

@[simp]
theorem natEccent_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (v : V) :
    natEccent G v = 0 := by
  rw [natEccent, G.eccent_eq_zero_of_subsingleton v, ENat.toNat_zero]

theorem dist_le_natEccent [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (u v : V) :
    G.dist u v ≤ natEccent G u := by
  rw [← ENat.natCast_le_natCast, (hconn u v).coe_dist_eq_edist, coe_natEccent_of_connected hconn]
  exact SimpleGraph.edist_le_eccent

theorem exists_dist_eq_natEccent [Finite V] (G : SimpleGraph V) (u : V) :
    ∃ v : V, G.dist u v = natEccent G u := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  refine ⟨v, ?_⟩
  rw [SimpleGraph.dist, hv, natEccent]

theorem natEccent_eq_sup_dist [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) (u : V) :
    natEccent G u = Finset.univ.sup (G.dist u) := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := exists_dist_eq_natEccent G u
    rw [← hv]
    exact Finset.le_sup (f := G.dist u) (Finset.mem_univ v)
  · exact Finset.sup_le fun v _ ↦ dist_le_natEccent hconn u v

@[simp]
theorem coe_natRadius_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    (natRadius G : ℕ∞) = G.radius := by
  have : Nonempty V := hconn.nonempty
  exact ENat.natCast_toNat (G.radius_ne_top_iff.mpr hconn)

theorem natRadius_eq_zero_of_not_connected {G : SimpleGraph V} (h : ¬G.Connected) :
    natRadius G = 0 := by
  rw [natRadius, G.radius_eq_top_of_not_connected h, ENat.toNat_top]

@[simp]
theorem natRadius_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : natRadius G = 0 := by
  rw [natRadius, G.radius_eq_top_of_isEmpty, ENat.toNat_top]

/-- On a subsingleton vertex type, the natural-number graph radius is `0`. -/
@[simp]
theorem natRadius_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : natRadius G = 0 := by
  rcases isEmpty_or_nonempty V with h | h
  · exact natRadius_of_isEmpty G
  · have hrad : G.radius = 0 := G.radius_eq_zero_iff.mpr ⟨h, ‹Subsingleton V›⟩
    rw [natRadius, hrad, ENat.toNat_zero]

theorem natRadius_pos [Finite V] [Nontrivial V] {G : SimpleGraph V} (hconn : G.Connected) :
    0 < natRadius G := by
  rw [← ENat.natCast_lt_natCast, ENat.natCast_zero, coe_natRadius_of_connected hconn,
    pos_iff_ne_zero]
  exact G.radius_ne_zero_of_nontrivial

theorem natRadius_le_natEccent [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    natRadius G ≤ natEccent G v := by
  rw [← ENat.natCast_le_natCast, coe_natRadius_of_connected hconn, coe_natEccent_of_connected hconn]
  exact SimpleGraph.radius_le_eccent

theorem exists_natEccent_eq_natRadius {G : SimpleGraph V} (hconn : G.Connected) :
    ∃ v : V, natEccent G v = natRadius G := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hv⟩ := G.exists_eccent_eq_radius
  exact ⟨v, by rw [natEccent, hv, natRadius]⟩

theorem natRadius_eq_inf'_natEccent [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    natRadius G = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hconn.nonempty) (natEccent G) := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    exact fun v _ ↦ natRadius_le_natEccent hconn v
  · obtain ⟨v, hv⟩ := exists_natEccent_eq_natRadius hconn
    rw [← hv]
    exact Finset.inf'_le (natEccent G) (Finset.mem_univ v)

theorem natRadius_le_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    natRadius G ≤ G.diam := by
  have : Nonempty V := hconn.nonempty
  have htop : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  exact ENat.toNat_le_toNat SimpleGraph.radius_le_ediam htop

theorem natEccent_le_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    natEccent G v ≤ G.diam := by
  have : Nonempty V := hconn.nonempty
  have htop : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  exact ENat.toNat_le_toNat SimpleGraph.eccent_le_ediam htop

theorem diam_eq_sup_natEccent [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.diam = Finset.univ.sup (natEccent G) := by
  have : Nonempty V := hconn.nonempty
  have htop : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  apply le_antisymm
  · obtain ⟨v, hv⟩ := G.exists_eccent_eq_ediam_of_finite
    have hvd : G.diam = natEccent G v := by rw [SimpleGraph.diam, ← hv, natEccent]
    rw [hvd]
    exact Finset.le_sup (f := natEccent G) (Finset.mem_univ v)
  · exact Finset.sup_le fun v _ ↦ natEccent_le_diam hconn v

/-- Graph isomorphisms preserve extended vertex eccentricity. -/
@[simp]
theorem iso_eccent_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (v : V) :
    G'.eccent (e v) = G.eccent v := by
  simp only [SimpleGraph.eccent]
  exact (e.toEquiv.iSup_congr fun u ↦ e.edist_eq v u).symm

/-- Graph isomorphisms preserve natural-number vertex eccentricity. -/
@[simp]
theorem iso_natEccent_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (v : V) :
    natEccent G' (e v) = natEccent G v := by
  rw [natEccent, iso_eccent_eq, natEccent]

/-- Graph isomorphisms preserve extended radius. -/
theorem iso_radius_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G'.radius = G.radius := by
  simp only [SimpleGraph.radius]
  exact (e.toEquiv.iInf_congr fun v ↦ iso_eccent_eq e v).symm

/-- Graph isomorphisms preserve natural-number radius. -/
theorem iso_natRadius_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    natRadius G' = natRadius G := by
  rw [natRadius, iso_radius_eq e, natRadius]

/-- Graph isomorphisms preserve extended diameter. -/
theorem iso_ediam_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G'.ediam = G.ediam := by
  simp only [SimpleGraph.ediam]
  exact (e.toEquiv.iSup_congr fun v ↦ iso_eccent_eq e v).symm

/-- Graph isomorphisms preserve natural-number diameter. -/
theorem iso_diam_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G'.diam = G.diam := by
  rw [SimpleGraph.diam, iso_ediam_eq e, SimpleGraph.diam]

end MetricBridges

/-! ### Concrete 5-vertex paw graph metric benchmark -/

section Fig1Benchmark

private def fig1DistFn (u v : Fin 5) : ℕ :=
  if u = v then 0 else max 1 (max (u.val - 1) (v.val - 1) - min (u.val - 1) (v.val - 1))

/-- The 5-vertex paw graph on `Fin 5` (`0 = A, 1 = B, 2 = C, 3 = D, 4 = E`), consisting of the
triangle `{A, B, C}` joined to the two-edge tail `C—D—E`. -/
def fig1Graph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ max (u.val - 1) (v.val - 1) - min (u.val - 1) (v.val - 1) ≤ 1
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel fig1Graph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ max (u.val - 1) (v.val - 1) - min (u.val - 1) (v.val - 1) ≤ 1))

private theorem fig1DistFn_step_le :
    ∀ a b w : Fin 5, fig1Graph.Adj a b → fig1DistFn a w ≤ 1 + fig1DistFn b w := by
  decide

private theorem fig1DistFn_exists_step :
    ∀ u v : Fin 5, u ≠ v →
      ∃ u' : Fin 5, fig1Graph.Adj u u' ∧ fig1DistFn u' v + 1 = fig1DistFn u v := by
  decide

private theorem fig1DistFn_eq_zero_iff : ∀ u v : Fin 5, fig1DistFn u v = 0 ↔ u = v := by
  decide

private theorem fig1DistFn_le_walk_length {u v : Fin 5} (p : fig1Graph.Walk u v) :
    fig1DistFn u v ≤ p.length := by
  induction p with
  | nil =>
    rename_i w
    rw [(fig1DistFn_eq_zero_iff w w).mpr rfl]
    exact Nat.zero_le _
  | @cons a b c hadj _ ih =>
    have hstep := fig1DistFn_step_le a b c hadj
    rw [SimpleGraph.Walk.length_cons]
    omega

private theorem edist_fig1Graph_le_aux :
    ∀ (k : ℕ) (u v : Fin 5), fig1DistFn u v = k → fig1Graph.edist u v ≤ k
  | 0, u, v, hk => by
    rw [(fig1DistFn_eq_zero_iff u v).mp hk]
    simp
  | k + 1, u, v, hk => by
    have hne : u ≠ v := fun h ↦ by
      rw [(fig1DistFn_eq_zero_iff u v).mpr h] at hk
      omega
    obtain ⟨u', hadj, hstep⟩ := fig1DistFn_exists_step u v hne
    have hku' : fig1DistFn u' v = k := by omega
    calc
      fig1Graph.edist u v ≤ fig1Graph.edist u u' + fig1Graph.edist u' v :=
        SimpleGraph.edist_triangle
      _ ≤ 1 + k := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
        exact add_le_add le_rfl (edist_fig1Graph_le_aux k u' v hku')
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]

private theorem edist_fig1Graph_eq (u v : Fin 5) :
    fig1Graph.edist u v = fig1DistFn u v := by
  apply le_antisymm (edist_fig1Graph_le_aux (fig1DistFn u v) u v rfl)
  refine le_iInf fun p ↦ ?_
  exact Nat.cast_le.mpr (fig1DistFn_le_walk_length p)

private theorem dist_fig1Graph_eq (u v : Fin 5) :
    fig1Graph.dist u v = fig1DistFn u v := by
  rw [SimpleGraph.dist, edist_fig1Graph_eq, ENat.toNat_natCast]

/-- The 5-vertex paw benchmark graph is connected. -/
theorem connected_fig1Graph : fig1Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rw [← SimpleGraph.edist_ne_top_iff_reachable, edist_fig1Graph_eq]
  exact ENat.natCast_ne_top _

@[simp] theorem dist_fig1Graph_A_B : fig1Graph.dist 0 1 = 1 := by
  rw [dist_fig1Graph_eq]; decide

@[simp] theorem dist_fig1Graph_A_D : fig1Graph.dist 0 3 = 2 := by
  rw [dist_fig1Graph_eq]; decide

@[simp] theorem dist_fig1Graph_B_E : fig1Graph.dist 1 4 = 3 := by
  rw [dist_fig1Graph_eq]; decide

private theorem natEccent_fig1Graph_eq (v : Fin 5) :
    natEccent fig1Graph v = if v = 2 ∨ v = 3 then 2 else 3 := by
  rw [natEccent_eq_sup_dist connected_fig1Graph, funext (dist_fig1Graph_eq v)]
  revert v
  decide

@[simp] theorem natEccent_fig1Graph_A : natEccent fig1Graph 0 = 3 :=
  natEccent_fig1Graph_eq 0

@[simp] theorem natEccent_fig1Graph_B : natEccent fig1Graph 1 = 3 :=
  natEccent_fig1Graph_eq 1

@[simp] theorem natEccent_fig1Graph_C : natEccent fig1Graph 2 = 2 :=
  natEccent_fig1Graph_eq 2

@[simp] theorem natEccent_fig1Graph_D : natEccent fig1Graph 3 = 2 :=
  natEccent_fig1Graph_eq 3

@[simp] theorem natEccent_fig1Graph_E : natEccent fig1Graph 4 = 3 :=
  natEccent_fig1Graph_eq 4

@[simp] theorem natRadius_fig1Graph : natRadius fig1Graph = 2 := by
  rw [natRadius_eq_inf'_natEccent connected_fig1Graph, funext natEccent_fig1Graph_eq]
  decide

@[simp] theorem diam_fig1Graph : fig1Graph.diam = 3 := by
  rw [diam_eq_sup_natEccent connected_fig1Graph, funext natEccent_fig1Graph_eq]
  decide

end Fig1Benchmark

/-! ### Dominating broadcasts, broadcast cost, broadcast number, and efficient broadcasts -/

section BroadcastAPI

variable {V W : Type*}

/-- Vertex `u` receives a broadcast signal from station `v` under `f : V → ℕ` in `G` if `v` has
positive broadcast strength (`0 < f v`) and the extended graph distance `G.edist u v` is at most
`f v`. Using `G.edist` prevents unreachable vertices (`G.edist u v = ⊤`) from spuriously satisfying
a truncated `ℕ`-distance inequality. -/
def ReceivesSignal (G : SimpleGraph V) (f : V → ℕ) (v u : V) : Prop :=
  0 < f v ∧ G.edist u v ≤ f v

theorem receivesSignal_def (G : SimpleGraph V) (f : V → ℕ) (v u : V) :
    ReceivesSignal G f v u = (0 < f v ∧ G.edist u v ≤ f v) :=
  rfl

@[simp, grind =]
theorem receivesSignal_iff {G : SimpleGraph V} {f : V → ℕ} {v u : V} :
    ReceivesSignal G f v u ↔ 0 < f v ∧ G.edist u v ≤ f v :=
  Iff.rfl

theorem ReceivesSignal.pos {G : SimpleGraph V} {f : V → ℕ} {v u : V}
    (h : ReceivesSignal G f v u) : 0 < f v :=
  h.1

theorem ReceivesSignal.edist_le {G : SimpleGraph V} {f : V → ℕ} {v u : V}
    (h : ReceivesSignal G f v u) : G.edist u v ≤ f v :=
  h.2

theorem ReceivesSignal.reachable {G : SimpleGraph V} {f : V → ℕ} {v u : V}
    (h : ReceivesSignal G f v u) : G.Reachable u v := by
  apply SimpleGraph.reachable_of_edist_ne_top
  intro htop
  have hle := h.2
  rw [htop] at hle
  exact ENat.natCast_ne_top (f v) (top_le_iff.mp hle)

theorem ReceivesSignal.dist_le {G : SimpleGraph V} {f : V → ℕ} {v u : V}
    (h : ReceivesSignal G f v u) : G.dist u v ≤ f v := by
  rw [← ENat.natCast_le_natCast, h.reachable.coe_dist_eq_edist]
  exact h.2

theorem receivesSignal_iff_reachable_and_dist_le {G : SimpleGraph V} {f : V → ℕ} {v u : V} :
    ReceivesSignal G f v u ↔ 0 < f v ∧ G.Reachable u v ∧ G.dist u v ≤ f v := by
  refine ⟨fun h ↦ ⟨h.pos, h.reachable, h.dist_le⟩, fun ⟨hpos, hr, hd⟩ ↦ ⟨hpos, ?_⟩⟩
  rw [← hr.coe_dist_eq_edist, ENat.natCast_le_natCast]
  exact hd

/-- On a connected graph, signal reception is equivalent to `0 < f v ∧ G.dist u v ≤ f v`. -/
theorem receivesSignal_iff_dist_le {G : SimpleGraph V} (hconn : G.Connected) {f : V → ℕ}
    {v u : V} : ReceivesSignal G f v u ↔ 0 < f v ∧ G.dist u v ≤ f v := by
  rw [receivesSignal_iff_reachable_and_dist_le]
  simp [hconn u v]

theorem receivesSignal_self_iff {G : SimpleGraph V} {f : V → ℕ} {v : V} :
    ReceivesSignal G f v v ↔ 0 < f v := by
  simp [ReceivesSignal]

theorem ReceivesSignal.mono_graph {G G' : SimpleGraph V} (h : G ≤ G') {f : V → ℕ} {v u : V}
    (hr : ReceivesSignal G f v u) : ReceivesSignal G' f v u :=
  ⟨hr.1, (SimpleGraph.edist_anti h).trans hr.2⟩

theorem ReceivesSignal.mono_strength {G : SimpleGraph V} {f f' : V → ℕ} {v u : V}
    (hle : f v ≤ f' v) (hr : ReceivesSignal G f v u) : ReceivesSignal G f' v u :=
  ⟨lt_of_lt_of_le hr.1 hle, hr.2.trans (Nat.cast_le.mpr hle)⟩

theorem iso_receivesSignal_comp_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {f : W → ℕ} {v u : V} :
    ReceivesSignal G (f ∘ e) v u ↔ ReceivesSignal G' f (e v) (e u) := by
  simp [ReceivesSignal, e.edist_eq]

/-- The set of vertices in `G` receiving a signal from `v` under `f`. -/
def signalBall (G : SimpleGraph V) (f : V → ℕ) (v : V) : Set V :=
  {u : V | ReceivesSignal G f v u}

@[simp, grind =]
theorem mem_signalBall_iff {G : SimpleGraph V} {f : V → ℕ} {v u : V} :
    u ∈ signalBall G f v ↔ ReceivesSignal G f v u :=
  Iff.rfl

@[simp]
theorem signalBall_of_eq_zero {G : SimpleGraph V} {f : V → ℕ} {v : V} (hv : f v = 0) :
    signalBall G f v = ∅ := by
  ext u
  simp [ReceivesSignal, hv]

theorem self_mem_signalBall {G : SimpleGraph V} {f : V → ℕ} {v : V} (hv : 0 < f v) :
    v ∈ signalBall G f v := by
  simpa using hv

/-- A function `f : V → ℕ` is a dominating broadcast on `G` if every vertex in `V` receives a
signal from at least one broadcast vertex. -/
def IsDominatingBroadcast (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ u : V, ∃ v : V, ReceivesSignal G f v u

theorem isDominatingBroadcast_def (G : SimpleGraph V) (f : V → ℕ) :
    IsDominatingBroadcast G f = ∀ u : V, ∃ v : V, ReceivesSignal G f v u :=
  rfl

@[simp, grind =]
theorem isDominatingBroadcast_iff {G : SimpleGraph V} {f : V → ℕ} :
    IsDominatingBroadcast G f ↔ ∀ u : V, ∃ v : V, ReceivesSignal G f v u :=
  Iff.rfl

theorem isDominatingBroadcast_iff_iUnion_signalBall {G : SimpleGraph V} {f : V → ℕ} :
    IsDominatingBroadcast G f ↔ (⋃ v : V, signalBall G f v) = Set.univ := by
  simp [IsDominatingBroadcast, Set.eq_univ_iff_forall]

/-- Assigning strength `1` to every vertex yields a dominating broadcast on any simple graph. -/
theorem isDominatingBroadcast_const_one (G : SimpleGraph V) :
    IsDominatingBroadcast G (fun _ ↦ 1) :=
  fun u ↦ ⟨u, by simp [ReceivesSignal]⟩

theorem IsDominatingBroadcast.mono_graph {G G' : SimpleGraph V} (h : G ≤ G') {f : V → ℕ}
    (hf : IsDominatingBroadcast G f) : IsDominatingBroadcast G' f :=
  fun u ↦ let ⟨v, hv⟩ := hf u; ⟨v, hv.mono_graph h⟩

theorem IsDominatingBroadcast.mono {G : SimpleGraph V} {f f' : V → ℕ} (hle : ∀ v, f v ≤ f' v)
    (hf : IsDominatingBroadcast G f) : IsDominatingBroadcast G f' :=
  fun u ↦ let ⟨v, hv⟩ := hf u; ⟨v, hv.mono_strength (hle v)⟩

theorem iso_isDominatingBroadcast_comp_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {f : W → ℕ} :
    IsDominatingBroadcast G (f ∘ e) ↔ IsDominatingBroadcast G' f := by
  simp only [IsDominatingBroadcast, iso_receivesSignal_comp_iff]
  exact ⟨fun h u ↦ let ⟨v, hv⟩ := h (e.symm u); ⟨e v, by simpa using hv⟩,
    fun h u ↦ let ⟨w, hw⟩ := h (e u); ⟨e.symm w, by simpa using hw⟩⟩

/-- A single-station function `Pi.single v₀ m` is a dominating broadcast on `G` if and only if
`0 < m` and the extended eccentricity of `v₀` is at most `m`. -/
theorem isDominatingBroadcast_single_iff [DecidableEq V] (G : SimpleGraph V) (v₀ : V) (m : ℕ) :
    IsDominatingBroadcast G (Pi.single v₀ m) ↔ 0 < m ∧ G.eccent v₀ ≤ m := by
  constructor
  · intro hf
    obtain ⟨v₁, hv₁⟩ := hf v₀
    have hv₁eq : v₁ = v₀ := by
      by_contra hne
      have := hv₁.1
      simp [hne] at this
    subst v₁
    have hm : 0 < m := by simpa using hv₁.1
    refine ⟨hm, (G.eccent_le_iff v₀ m).mpr fun u ↦ ?_⟩
    obtain ⟨v, hv⟩ := hf u
    have hveq : v = v₀ := by
      by_contra hne
      have := hv.1
      simp [hne] at this
    subst v
    simpa [SimpleGraph.edist_comm] using hv.2
  · rintro ⟨hm, hecc⟩ u
    refine ⟨v₀, ?_⟩
    rw [ReceivesSignal, Pi.single_eq_same, SimpleGraph.edist_comm]
    exact ⟨hm, (G.eccent_le_iff v₀ m).mp hecc u⟩

/-- The total cost `∑ v, f v` of a broadcast function `f : V → ℕ` on a finite vertex type. -/
def broadcastCost [Fintype V] (f : V → ℕ) : ℕ :=
  ∑ v : V, f v

theorem broadcastCost_def [Fintype V] (f : V → ℕ) : broadcastCost f = ∑ v : V, f v :=
  rfl

@[simp]
theorem broadcastCost_zero [Fintype V] : broadcastCost (0 : V → ℕ) = 0 := by
  simp [broadcastCost]

@[simp]
theorem broadcastCost_const [Fintype V] (c : ℕ) :
    broadcastCost (fun _ : V ↦ c) = Fintype.card V * c := by
  simp [broadcastCost]

@[simp]
theorem broadcastCost_add [Fintype V] (f g : V → ℕ) :
    broadcastCost (f + g) = broadcastCost f + broadcastCost g :=
  Finset.sum_add_distrib

theorem broadcastCost_fun_add [Fintype V] (f g : V → ℕ) :
    broadcastCost (fun v ↦ f v + g v) = broadcastCost f + broadcastCost g :=
  Finset.sum_add_distrib

@[simp]
theorem broadcastCost_single [Fintype V] [DecidableEq V] (v : V) (m : ℕ) :
    broadcastCost (Pi.single v m) = m := by
  simp [broadcastCost]

theorem le_broadcastCost [Fintype V] (f : V → ℕ) (v : V) : f v ≤ broadcastCost f :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

@[simp]
theorem broadcastCost_eq_zero_iff [Fintype V] {f : V → ℕ} :
    broadcastCost f = 0 ↔ ∀ v : V, f v = 0 := by
  simp [broadcastCost]

@[simp]
theorem equiv_broadcastCost_comp [Fintype V] [Fintype W] (e : V ≃ W) (f : W → ℕ) :
    broadcastCost (f ∘ e) = broadcastCost f :=
  Fintype.sum_equiv e (f ∘ e) f fun _ ↦ rfl

@[simp]
theorem iso_broadcastCost_comp [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (f : W → ℕ) : broadcastCost (f ∘ e) = broadcastCost f :=
  equiv_broadcastCost_comp e.toEquiv f

/-- The broadcast domination number `γ_b(G)` of a finite simple graph `G`: the minimum total cost
among all dominating broadcasts on `G`. -/
noncomputable def broadcastNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {c : ℕ | ∃ f : V → ℕ, IsDominatingBroadcast G f ∧ broadcastCost f = c}

theorem broadcastNumber_def [Fintype V] (G : SimpleGraph V) :
    broadcastNumber G =
      sInf {c : ℕ | ∃ f : V → ℕ, IsDominatingBroadcast G f ∧ broadcastCost f = c} :=
  rfl

/-- A broadcast `f : V → ℕ` is a `γ_b`-dominating (optimal) broadcast on `G` if it is a dominating
broadcast whose cost equals `broadcastNumber G`. -/
def IsOptimalBroadcast [Fintype V] (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsDominatingBroadcast G f ∧ broadcastCost f = broadcastNumber G

theorem isOptimalBroadcast_def [Fintype V] (G : SimpleGraph V) (f : V → ℕ) :
    IsOptimalBroadcast G f = (IsDominatingBroadcast G f ∧ broadcastCost f = broadcastNumber G) :=
  rfl

@[simp, grind =]
theorem isOptimalBroadcast_iff [Fintype V] {G : SimpleGraph V} {f : V → ℕ} :
    IsOptimalBroadcast G f ↔ IsDominatingBroadcast G f ∧ broadcastCost f = broadcastNumber G :=
  Iff.rfl

theorem IsOptimalBroadcast.isDominatingBroadcast [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsOptimalBroadcast G f) : IsDominatingBroadcast G f :=
  hf.1

theorem IsOptimalBroadcast.broadcastCost_eq [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsOptimalBroadcast G f) : broadcastCost f = broadcastNumber G :=
  hf.2

theorem dominatingBroadcastCosts_nonempty [Fintype V] (G : SimpleGraph V) :
    {c : ℕ | ∃ f : V → ℕ, IsDominatingBroadcast G f ∧ broadcastCost f = c}.Nonempty :=
  ⟨broadcastCost (fun _ : V ↦ 1), fun _ ↦ 1, isDominatingBroadcast_const_one G, rfl⟩

/-- Every finite simple graph admits an optimal dominating broadcast achieving `γ_b(G)`. -/
theorem exists_isOptimalBroadcast [Fintype V] (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsOptimalBroadcast G f :=
  Nat.sInf_mem (dominatingBroadcastCosts_nonempty G)

theorem broadcastNumber_le_of_isDominatingBroadcast [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDominatingBroadcast G f) : broadcastNumber G ≤ broadcastCost f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

theorem le_broadcastNumber_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ broadcastNumber G ↔ ∀ f : V → ℕ, IsDominatingBroadcast G f → k ≤ broadcastCost f := by
  constructor
  · intro hk f hf
    exact hk.trans (broadcastNumber_le_of_isDominatingBroadcast hf)
  · intro hk
    obtain ⟨f, hdom, hcost⟩ := exists_isOptimalBroadcast G
    rw [← hcost]
    exact hk f hdom

theorem isOptimalBroadcast_iff_forall_le [Fintype V] {G : SimpleGraph V} {f : V → ℕ} :
    IsOptimalBroadcast G f ↔
      IsDominatingBroadcast G f ∧ ∀ g : V → ℕ, IsDominatingBroadcast G g →
        broadcastCost f ≤ broadcastCost g := by
  refine ⟨fun ⟨hdom, hcost⟩ ↦ ⟨hdom, fun g hg ↦ ?_⟩, fun ⟨hdom, hmin⟩ ↦ ⟨hdom, ?_⟩⟩
  · rw [hcost]
    exact broadcastNumber_le_of_isDominatingBroadcast hg
  · apply le_antisymm
    · obtain ⟨g, hgdom, hgcost⟩ := exists_isOptimalBroadcast G
      rw [← hgcost]
      exact hmin g hgdom
    · exact broadcastNumber_le_of_isDominatingBroadcast hdom

theorem broadcastNumber_eq_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    broadcastNumber G = k ↔
      (∃ f : V → ℕ, IsDominatingBroadcast G f ∧ broadcastCost f = k) ∧
        ∀ f : V → ℕ, IsDominatingBroadcast G f → k ≤ broadcastCost f := by
  constructor
  · rintro rfl
    exact ⟨exists_isOptimalBroadcast G, fun _ hf ↦ broadcastNumber_le_of_isDominatingBroadcast hf⟩
  · rintro ⟨⟨f, hf, rfl⟩, hmin⟩
    exact le_antisymm (broadcastNumber_le_of_isDominatingBroadcast hf)
      (le_broadcastNumber_iff.mpr hmin)

@[simp]
theorem broadcastNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    broadcastNumber G = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hdom : IsDominatingBroadcast G (0 : V → ℕ) := fun u ↦ isEmptyElim u
  simpa using broadcastNumber_le_of_isDominatingBroadcast hdom

@[simp]
theorem broadcastNumber_eq_zero_iff [Fintype V] {G : SimpleGraph V} :
    broadcastNumber G = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ⟨fun u ↦ ?_⟩, fun _ ↦ broadcastNumber_of_isEmpty G⟩
  obtain ⟨f, hdom, hcost⟩ := exists_isOptimalBroadcast G
  rw [h, broadcastCost_eq_zero_iff] at hcost
  obtain ⟨v, hv, -⟩ := hdom u
  exact (Nat.ne_of_gt hv) (hcost v)

theorem one_le_broadcastNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ broadcastNumber G := by
  rw [Nat.one_le_iff_ne_zero]
  exact mt broadcastNumber_eq_zero_iff.mp (not_isEmpty_of_nonempty V)

@[simp]
theorem broadcastNumber_pos_iff [Fintype V] {G : SimpleGraph V} :
    0 < broadcastNumber G ↔ Nonempty V := by
  rw [pos_iff_ne_zero, ne_eq, broadcastNumber_eq_zero_iff, not_isEmpty_iff]

theorem broadcastNumber_le_card [Fintype V] (G : SimpleGraph V) :
    broadcastNumber G ≤ Fintype.card V := by
  simpa using broadcastNumber_le_of_isDominatingBroadcast (isDominatingBroadcast_const_one G)

/-- On a single-vertex graph, the broadcast domination number is `1`. -/
@[simp]
theorem broadcastNumber_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    broadcastNumber G = 1 := by
  apply le_antisymm
  · simpa using broadcastNumber_le_card G
  · exact one_le_broadcastNumber_of_nonempty G

/-- Graph isomorphisms preserve the broadcast domination number `γ_b`. -/
theorem iso_broadcastNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : broadcastNumber G = broadcastNumber G' := by
  apply le_antisymm
  · obtain ⟨f, hdom, hcost⟩ := exists_isOptimalBroadcast G'
    rw [← hcost, ← iso_broadcastCost_comp e f]
    exact broadcastNumber_le_of_isDominatingBroadcast
      ((iso_isDominatingBroadcast_comp_iff e).mpr hdom)
  · obtain ⟨f, hdom, hcost⟩ := exists_isOptimalBroadcast G
    rw [← hcost, ← iso_broadcastCost_comp e.symm f]
    exact broadcastNumber_le_of_isDominatingBroadcast
      ((iso_isDominatingBroadcast_comp_iff e.symm).mpr hdom)

theorem iso_isOptimalBroadcast_comp_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') {f : W → ℕ} :
    IsOptimalBroadcast G (f ∘ e) ↔ IsOptimalBroadcast G' f := by
  rw [isOptimalBroadcast_iff, isOptimalBroadcast_iff, iso_isDominatingBroadcast_comp_iff,
    iso_broadcastCost_comp, iso_broadcastNumber_eq e]

/-- A broadcast `f : V → ℕ` on `G` is efficient if every vertex in `V` receives a signal from a
unique broadcast vertex. -/
def IsEfficientBroadcast (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ u : V, ∃! v : V, ReceivesSignal G f v u

theorem isEfficientBroadcast_def (G : SimpleGraph V) (f : V → ℕ) :
    IsEfficientBroadcast G f = ∀ u : V, ∃! v : V, ReceivesSignal G f v u :=
  rfl

@[simp, grind =]
theorem isEfficientBroadcast_iff {G : SimpleGraph V} {f : V → ℕ} :
    IsEfficientBroadcast G f ↔ ∀ u : V, ∃! v : V, ReceivesSignal G f v u :=
  Iff.rfl

theorem IsEfficientBroadcast.isDominatingBroadcast {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsEfficientBroadcast G f) : IsDominatingBroadcast G f :=
  fun u ↦ (hf u).exists

theorem IsEfficientBroadcast.eq_of_receivesSignal {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsEfficientBroadcast G f) {v₁ v₂ u : V}
    (h₁ : ReceivesSignal G f v₁ u) (h₂ : ReceivesSignal G f v₂ u) : v₁ = v₂ :=
  (hf u).unique h₁ h₂

/-- A broadcast is efficient if and only if it is dominating and its signal balls are pairwise
disjoint. -/
theorem isEfficientBroadcast_iff_isDominatingBroadcast_and_pairwiseDisjoint
    {G : SimpleGraph V} {f : V → ℕ} :
    IsEfficientBroadcast G f ↔
      IsDominatingBroadcast G f ∧ (Set.univ : Set V).PairwiseDisjoint (signalBall G f) := by
  constructor
  · intro hf
    refine ⟨hf.isDominatingBroadcast, fun v₁ _ v₂ _ hne ↦ Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_⟩
    exact hne (hf.eq_of_receivesSignal hu₁ hu₂)
  · rintro ⟨hdom, hdisj⟩ u
    obtain ⟨v, hv⟩ := hdom u
    refine ⟨v, hv, fun v' hv' ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdisj trivial trivial hne) hv' hv

/-- Every dominating single-station broadcast `Pi.single v₀ m` is automatically efficient. -/
theorem IsDominatingBroadcast.isEfficientBroadcast_single [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} {m : ℕ} (hf : IsDominatingBroadcast G (Pi.single v₀ m)) :
    IsEfficientBroadcast G (Pi.single v₀ m) := by
  intro u
  obtain ⟨v, hv⟩ := hf u
  refine ⟨v, hv, fun w hw ↦ ?_⟩
  have hv₀ : v = v₀ := by
    by_contra hne
    have := hv.1
    simp [hne] at this
  have hw₀ : w = v₀ := by
    by_contra hne
    have := hw.1
    simp [hne] at this
  exact hw₀.trans hv₀.symm

theorem iso_isEfficientBroadcast_comp_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {f : W → ℕ} :
    IsEfficientBroadcast G (f ∘ e) ↔ IsEfficientBroadcast G' f := by
  rw [isEfficientBroadcast_iff_isDominatingBroadcast_and_pairwiseDisjoint,
    isEfficientBroadcast_iff_isDominatingBroadcast_and_pairwiseDisjoint,
    iso_isDominatingBroadcast_comp_iff]
  refine and_congr_right' ⟨fun h w₁ _ w₂ _ hne ↦ ?_, fun h v₁ _ v₂ _ hne ↦ ?_⟩
  · refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    have hvne : e.symm w₁ ≠ e.symm w₂ := fun heq ↦ hne (by simpa using congrArg e heq)
    have hu₁' : e.symm u ∈ signalBall G (f ∘ e) (e.symm w₁) := by
      simpa [signalBall, iso_receivesSignal_comp_iff] using hu₁
    have hu₂' : e.symm u ∈ signalBall G (f ∘ e) (e.symm w₂) := by
      simpa [signalBall, iso_receivesSignal_comp_iff] using hu₂
    exact Set.disjoint_left.mp (h trivial trivial hvne) hu₁' hu₂'
  · refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    have hwne : e v₁ ≠ e v₂ := e.injective.ne hne
    have hu₁' : e u ∈ signalBall G' f (e v₁) := by
      simpa [signalBall, iso_receivesSignal_comp_iff] using hu₁
    have hu₂' : e u ∈ signalBall G' f (e v₂) := by
      simpa [signalBall, iso_receivesSignal_comp_iff] using hu₂
    exact Set.disjoint_left.mp (h trivial trivial hwne) hu₁' hu₂'

end BroadcastAPI

/-! ### Ceiling bridges, closed-ball covering lower bound, and concrete 7-vertex benchmark -/

section BallLowerBoundAndFig7

/-- Rational ceiling bridge `⌈n / 3⌉ = (n + 2) / 3` for natural numbers. -/
theorem ceil_div_three_eq (n : ℕ) : ⌈(n : ℚ) / 3⌉₊ = (n + 2) / 3 := by
  apply eq_of_forall_ge_iff
  intro m
  rw [Nat.ceil_le, div_le_iff₀ zero_lt_three]
  rw [← (by push_cast; rfl : ((m * 3 : ℕ) : ℚ) = (m : ℚ) * 3), Nat.cast_le]
  omega

/-- Rational ceiling bridge `⌈(n + 1) / 2⌉ = (n + 2) / 2` for natural numbers. -/
theorem ceil_add_one_div_two_eq (n : ℕ) : ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊ = (n + 2) / 2 := by
  apply eq_of_forall_ge_iff
  intro m
  rw [Nat.ceil_le, div_le_iff₀ zero_lt_two]
  rw [← (by push_cast; rfl : ((m * 2 : ℕ) : ℚ) = (m : ℚ) * 2), Nat.cast_le]
  omega

/-- General ball-covering lower bound: in any finite graph where every closed ball of positive
radius `q` contains at most `2 * q + 1` vertices, every dominating broadcast `f` has cost at least
`(|V| + 2) / 3` (`⌈|V| / 3⌉`). -/
theorem div_three_le_broadcastCost_of_card_ball_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hball : ∀ (v : V) (q : ℕ), 0 < q →
      (Finset.univ.filter (fun u : V ↦ G.edist u v ≤ q)).card ≤ 2 * q + 1)
    {f : V → ℕ} (hf : IsDominatingBroadcast G f) :
    (Fintype.card V + 2) / 3 ≤ broadcastCost f := by
  classical
  let S : Finset V := Finset.univ.filter (fun v : V ↦ 0 < f v)
  let B : V → Finset V := fun v ↦ Finset.univ.filter (fun u : V ↦ G.edist u v ≤ f v)
  have hcov : (Finset.univ : Finset V) ⊆ S.biUnion B := by
    intro u _
    obtain ⟨v, hvpos, hvedist⟩ := hf u
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvpos⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvedist⟩⟩
  have hsum_eq : ∑ v ∈ S, f v = broadcastCost f := by
    rw [broadcastCost]
    refine Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hv
    exact hv
  have hcard_S : S.card ≤ broadcastCost f := by
    calc
      S.card = ∑ _v ∈ S, 1 := by simp
      _ ≤ ∑ v ∈ S, f v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = broadcastCost f := hsum_eq
  have hcard_univ : Fintype.card V ≤ 2 * broadcastCost f + S.card := by
    calc
      Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
      _ ≤ (S.biUnion B).card := Finset.card_le_card hcov
      _ ≤ ∑ v ∈ S, (B v).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ S, (2 * f v + 1) :=
        Finset.sum_le_sum fun v hv ↦ hball v (f v) (Finset.mem_filter.mp hv).2
      _ = 2 * (∑ v ∈ S, f v) + S.card := by
        simp_rw [two_mul]
        simp [Finset.sum_add_distrib]
      _ = 2 * broadcastCost f + S.card := by rw [hsum_eq]
  omega

/-- General ball-covering lower bound on `broadcastNumber`: if every closed ball of positive radius
`q` contains at most `2 * q + 1` vertices, then `(|V| + 2) / 3 ≤ γ_b(G)`. -/
theorem div_three_le_broadcastNumber_of_card_ball_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hball : ∀ (v : V) (q : ℕ), 0 < q →
      (Finset.univ.filter (fun u : V ↦ G.edist u v ≤ q)).card ≤ 2 * q + 1) :
    (Fintype.card V + 2) / 3 ≤ broadcastNumber G :=
  le_broadcastNumber_iff.mpr fun _ hf ↦ div_three_le_broadcastCost_of_card_ball_le hball hf

/-- Rational-ceiling ball-covering lower bound on broadcast cost: if every closed ball of positive
radius `q` contains at most `2 * q + 1` vertices, then every dominating broadcast `f` satisfies
`⌈(|V| : ℚ) / 3⌉₊ ≤ broadcastCost f`. -/
theorem ceil_div_three_le_broadcastCost_of_card_ball_le {V : Type*} [Fintype V]
    {G : SimpleGraph V}
    (hball : ∀ (v : V) (q : ℕ), 0 < q →
      (Finset.univ.filter (fun u : V ↦ G.edist u v ≤ q)).card ≤ 2 * q + 1)
    {f : V → ℕ} (hf : IsDominatingBroadcast G f) :
    ⌈(Fintype.card V : ℚ) / 3⌉₊ ≤ broadcastCost f := by
  rw [ceil_div_three_eq]
  exact div_three_le_broadcastCost_of_card_ball_le hball hf

/-- Rational-ceiling ball-covering lower bound on `broadcastNumber`: if every closed ball of
positive radius `q` contains at most `2 * q + 1` vertices, then `⌈(|V| : ℚ) / 3⌉₊ ≤ γ_b(G)`. -/
theorem ceil_div_three_le_broadcastNumber_of_card_ball_le {V : Type*} [Fintype V]
    {G : SimpleGraph V}
    (hball : ∀ (v : V) (q : ℕ), 0 < q →
      (Finset.univ.filter (fun u : V ↦ G.edist u v ≤ q)).card ≤ 2 * q + 1) :
    ⌈(Fintype.card V : ℚ) / 3⌉₊ ≤ broadcastNumber G := by
  rw [ceil_div_three_eq]
  exact div_three_le_broadcastNumber_of_card_ball_le hball

private def fig7DistFn (u v : Fin 7) : ℕ :=
  max u.val v.val - min u.val v.val

/-- Concrete 7-vertex graph `H` on `Fin 7` with edges between consecutive vertices, used to exhibit
both a two-station optimal non-efficient broadcast (with overlapping reception at an intermediate
vertex) and a single-station optimal efficient broadcast of cost `γ_b(H) = 3`. -/
def fig7Graph : SimpleGraph (Fin 7) where
  Adj u v := max u.val v.val - min u.val v.val = 1
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel fig7Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (max u.val v.val - min u.val v.val = 1))

private theorem fig7DistFn_step_le :
    ∀ a b w : Fin 7, fig7Graph.Adj a b → fig7DistFn a w ≤ 1 + fig7DistFn b w := by
  decide

private theorem fig7DistFn_exists_step :
    ∀ u v : Fin 7, u ≠ v →
      ∃ u' : Fin 7, fig7Graph.Adj u u' ∧ fig7DistFn u' v + 1 = fig7DistFn u v := by
  decide

private theorem fig7DistFn_eq_zero_iff : ∀ u v : Fin 7, fig7DistFn u v = 0 ↔ u = v := by
  decide

private theorem edist_fig7Graph_le_aux :
    ∀ (k : ℕ) (u v : Fin 7), fig7DistFn u v = k → fig7Graph.edist u v ≤ k
  | 0, u, v, hk => by
    rw [(fig7DistFn_eq_zero_iff u v).mp hk]
    simp
  | k + 1, u, v, hk => by
    have hne : u ≠ v := fun h ↦ by
      rw [(fig7DistFn_eq_zero_iff u v).mpr h] at hk
      omega
    obtain ⟨u', hadj, hstep⟩ := fig7DistFn_exists_step u v hne
    have hku' : fig7DistFn u' v = k := by omega
    calc
      fig7Graph.edist u v ≤ fig7Graph.edist u u' + fig7Graph.edist u' v :=
        SimpleGraph.edist_triangle
      _ ≤ 1 + k := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
        exact add_le_add le_rfl (edist_fig7Graph_le_aux k u' v hku')
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]

private theorem fig7DistFn_le_walk_length {u v : Fin 7} (p : fig7Graph.Walk u v) :
    fig7DistFn u v ≤ p.length := by
  induction p with
  | nil =>
    rename_i w
    rw [(fig7DistFn_eq_zero_iff w w).mpr rfl]
    exact Nat.zero_le _
  | @cons a b c hadj _ ih =>
    have hstep := fig7DistFn_step_le a b c hadj
    rw [SimpleGraph.Walk.length_cons]
    omega

private theorem edist_fig7Graph_eq (u v : Fin 7) :
    fig7Graph.edist u v = fig7DistFn u v := by
  apply le_antisymm (edist_fig7Graph_le_aux (fig7DistFn u v) u v rfl)
  refine le_iInf fun p ↦ ?_
  exact Nat.cast_le.mpr (fig7DistFn_le_walk_length p)

private theorem card_ball_fig7Graph_le (v : Fin 7) (q : ℕ) :
    (Finset.univ.filter (fun u : Fin 7 ↦ fig7Graph.edist u v ≤ q)).card ≤ 2 * q + 1 := by
  simp_rw [edist_fig7Graph_eq, Nat.cast_le]
  let φ : Fin 7 → ℕ := fun u ↦ u.val + q - v.val
  have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin 7 ↦ fig7DistFn u v ≤ q),
      φ u ∈ Finset.range (2 * q + 1) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_range]
    dsimp [φ, fig7DistFn] at hu ⊢
    omega
  have hinj : Set.InjOn φ ↑(Finset.univ.filter (fun u : Fin 7 ↦ fig7DistFn u v ≤ q)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
    dsimp [φ, fig7DistFn] at hu₁ hu₂ heq
    ext
    omega
  simpa using Finset.card_le_card_of_injOn φ hmaps hinj

/-- Two-station broadcast on `fig7Graph` (station `2` with strength `2` and station `5` with
strength `1`), which has optimal cost `3` but is not efficient because vertex `4` between the two
stations receives signals from both. -/
def fig7Broadcast : Fin 7 → ℕ :=
  fun u ↦ if u = 2 then 2 else if u = 5 then 1 else 0

/-- Single-station broadcast on `fig7Graph` (center vertex `3` with strength `3`), which is both
optimal (cost `3`) and efficient. -/
def fig8Broadcast : Fin 7 → ℕ :=
  Pi.single 3 3

theorem isDominatingBroadcast_fig7Broadcast : IsDominatingBroadcast fig7Graph fig7Broadcast := by
  intro u
  simp_rw [ReceivesSignal, edist_fig7Graph_eq, Nat.cast_le]
  revert u
  decide

theorem isDominatingBroadcast_fig8Broadcast : IsDominatingBroadcast fig7Graph fig8Broadcast := by
  intro u
  refine ⟨3, ?_⟩
  simp only [fig8Broadcast, ReceivesSignal, Pi.single_eq_same, Nat.ofNat_pos, edist_fig7Graph_eq,
    Nat.cast_le, fig7DistFn, true_and]
  have := u.isLt
  omega

@[simp]
theorem broadcastNumber_fig7Graph : broadcastNumber fig7Graph = 3 := by
  apply le_antisymm
  · have hcost : broadcastCost fig8Broadcast = 3 := by simp [fig8Broadcast]
    rw [← hcost]
    exact broadcastNumber_le_of_isDominatingBroadcast isDominatingBroadcast_fig8Broadcast
  · simpa using div_three_le_broadcastNumber_of_card_ball_le
      (G := fig7Graph) fun v q _ ↦ card_ball_fig7Graph_le v q

theorem isOptimalBroadcast_fig7Broadcast : IsOptimalBroadcast fig7Graph fig7Broadcast := by
  refine ⟨isDominatingBroadcast_fig7Broadcast, ?_⟩
  rw [broadcastNumber_fig7Graph]
  decide

theorem not_isEfficientBroadcast_fig7Broadcast : ¬IsEfficientBroadcast fig7Graph fig7Broadcast := by
  intro heff
  have h2 : ReceivesSignal fig7Graph fig7Broadcast 2 4 := by
    rw [ReceivesSignal, edist_fig7Graph_eq, Nat.cast_le]
    decide
  have h5 : ReceivesSignal fig7Graph fig7Broadcast 5 4 := by
    rw [ReceivesSignal, edist_fig7Graph_eq, Nat.cast_le]
    decide
  have heq : (2 : Fin 7) = 5 := heff.eq_of_receivesSignal h2 h5
  revert heq
  decide

theorem isOptimalBroadcast_fig8Broadcast : IsOptimalBroadcast fig7Graph fig8Broadcast := by
  refine ⟨isDominatingBroadcast_fig8Broadcast, ?_⟩
  simp [fig8Broadcast, broadcastNumber_fig7Graph]

theorem isEfficientBroadcast_fig8Broadcast : IsEfficientBroadcast fig7Graph fig8Broadcast :=
  isDominatingBroadcast_fig8Broadcast.isEfficientBroadcast_single

end BallLowerBoundAndFig7

/-! ### General structural corollaries (Erwin's theorem, radius bound, edge addition) -/

section Corollaries

variable {V : Type*}

/-- Merging step for Erwin's theorem: if two distinct stations `v₁ ≠ v₂` both send signals to a
common vertex `u`, replacing `v₁` and `v₂` by a single station along a shortest walk between `v₁`
and `v₂` preserves domination and total broadcast cost while strictly decreasing the number of
active broadcast vertices. -/
private theorem exists_merge_of_not_isEfficientBroadcast [Fintype V] {G : SimpleGraph V}
    {f : V → ℕ} (hdom : IsDominatingBroadcast G f) (hneff : ¬IsEfficientBroadcast G f) :
    ∃ f' : V → ℕ,
      IsDominatingBroadcast G f' ∧
        broadcastCost f' = broadcastCost f ∧
        (Finset.univ.filter (fun x : V ↦ 0 < f' x)).card <
          (Finset.univ.filter (fun x : V ↦ 0 < f x)).card := by
  classical
  have hoverlap : ∃ u v₁ v₂ : V, v₁ ≠ v₂ ∧ ReceivesSignal G f v₁ u ∧ ReceivesSignal G f v₂ u := by
    by_contra! huniq
    apply hneff
    intro u
    obtain ⟨v, hv⟩ := hdom u
    exact ⟨v, hv, fun v' hv' ↦ by_contra fun hne ↦ huniq u v' v hne hv' hv⟩
  obtain ⟨u, v₁, v₂, hne, hv₁, hv₂⟩ := hoverlap
  have hed : G.edist v₁ v₂ ≤ ((f v₁ + f v₂ : ℕ) : ℕ∞) := by
    calc
      G.edist v₁ v₂ ≤ G.edist v₁ u + G.edist u v₂ := SimpleGraph.edist_triangle
      _ = G.edist u v₁ + G.edist u v₂ := by rw [SimpleGraph.edist_comm (G := G) (u := v₁)]
      _ ≤ (f v₁ : ℕ∞) + (f v₂ : ℕ∞) := add_le_add hv₁.2 hv₂.2
      _ = ((f v₁ + f v₂ : ℕ) : ℕ∞) := by push_cast; rfl
  have hnetop : G.edist v₁ v₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (f v₁ + f v₂)) hed
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hnetop
  have hplen : p.length ≤ f v₁ + f v₂ := by
    rw [← Nat.cast_le (α := ℕ∞), hp]
    exact hed
  let w : V := p.getVert (f v₂)
  have hvw₁ : G.edist v₁ w ≤ f v₂ := by
    calc
      G.edist v₁ w ≤ ((p.take (f v₂)).length : ℕ∞) := SimpleGraph.edist_le (p.take (f v₂))
      _ = ((f v₂ ⊓ p.length : ℕ) : ℕ∞) := by rw [SimpleGraph.Walk.take_length]
      _ ≤ (f v₂ : ℕ∞) := Nat.cast_le.mpr inf_le_left
  have hvw₂ : G.edist w v₂ ≤ f v₁ := by
    calc
      G.edist w v₂ ≤ ((p.drop (f v₂)).length : ℕ∞) := SimpleGraph.edist_le (p.drop (f v₂))
      _ = ((p.length - f v₂ : ℕ) : ℕ∞) := by rw [SimpleGraph.Walk.drop_length]
      _ ≤ (f v₁ : ℕ∞) := Nat.cast_le.mpr (by omega)
  let f₁ : V → ℕ := fun x ↦ if x = v₁ ∨ x = v₂ then 0 else f x
  let f' : V → ℕ := fun x ↦ f₁ x + if x = w then f v₁ + f v₂ else 0
  have hpt : ∀ x : V,
      f x = f₁ x + (if x = v₁ then f v₁ else 0) + (if x = v₂ then f v₂ else 0) := by
    intro x
    dsimp [f₁]
    by_cases hx₁ : x = v₁
    · subst hx₁
      simp [hne]
    · by_cases hx₂ : x = v₂
      · subst hx₂
        simp [Ne.symm hne]
      · simp [hx₁, hx₂]
  have hcost : broadcastCost f' = broadcastCost f := by
    have hfsum : ∑ x : V, f x = (∑ x : V, f₁ x) + f v₁ + f v₂ := by
      conv_lhs => enter [2, x]; rw [hpt x]
      simp [Finset.sum_add_distrib]
    have hf'sum : ∑ x : V, f' x = (∑ x : V, f₁ x) + (f v₁ + f v₂) := by
      dsimp [f']
      simp [Finset.sum_add_distrib]
    rw [broadcastCost, broadcastCost, hf'sum, hfsum, add_assoc]
  have hdom' : IsDominatingBroadcast G f' := by
    intro z
    obtain ⟨v, hvpos, hvz⟩ := hdom z
    by_cases hv₁eq : v = v₁
    · subst hv₁eq
      refine ⟨w, ?_, ?_⟩
      · dsimp [f']
        have := hv₁.1
        simp only [↓reduceIte]
        omega
      · calc
          G.edist z w ≤ G.edist z v + G.edist v w := SimpleGraph.edist_triangle
          _ ≤ (f v : ℕ∞) + (f v₂ : ℕ∞) := add_le_add hvz hvw₁
          _ = ((f v + f v₂ : ℕ) : ℕ∞) := by push_cast; rfl
          _ ≤ (f' w : ℕ∞) := Nat.cast_le.mpr (by dsimp [f']; simp)
    · by_cases hv₂eq : v = v₂
      · subst hv₂eq
        refine ⟨w, ?_, ?_⟩
        · dsimp [f']
          have := hv₁.1
          simp only [↓reduceIte]
          omega
        · calc
            G.edist z w ≤ G.edist z v + G.edist v w := SimpleGraph.edist_triangle
            _ = G.edist z v + G.edist w v := by rw [SimpleGraph.edist_comm (G := G) (u := v)]
            _ ≤ (f v : ℕ∞) + (f v₁ : ℕ∞) := add_le_add hvz hvw₂
            _ = ((f v₁ + f v : ℕ) : ℕ∞) := by push_cast; rw [add_comm]
            _ ≤ (f' w : ℕ∞) := Nat.cast_le.mpr (by dsimp [f']; simp)
      · refine ⟨v, ?_, ?_⟩
        · have hle : f v ≤ f' v := by dsimp [f', f₁]; simp [hv₁eq, hv₂eq]
          exact lt_of_lt_of_le hvpos hle
        · have hle : f v ≤ f' v := by dsimp [f', f₁]; simp [hv₁eq, hv₂eq]
          exact hvz.trans (Nat.cast_le.mpr hle)
  let A : Finset V := Finset.univ.filter (fun x : V ↦ 0 < f x)
  let A' : Finset V := Finset.univ.filter (fun x : V ↦ 0 < f' x)
  have hsub : A' ⊆ insert w ((A.erase v₁).erase v₂) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_cases hxw : x = w
    · exact Finset.mem_insert.mpr (Or.inl hxw)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      have hxpos : 0 < f₁ x := by
        simpa [f', hxw] using hx.2
      have hxnot : ¬(x = v₁ ∨ x = v₂) := by
        intro hor
        dsimp [f₁] at hxpos
        simp [hor] at hxpos
      push Not at hxnot
      have hfx : 0 < f x := by
        simpa [f₁, hxnot.1, hxnot.2] using hxpos
      exact Finset.mem_erase.mpr ⟨hxnot.2,
        Finset.mem_erase.mpr ⟨hxnot.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩⟩⟩
  have hv₁A : v₁ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, hv₁.1⟩
  have hv₂A : v₂ ∈ A.erase v₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, hv₂.1⟩⟩
  have hc₁ : (A.erase v₁).card + 1 = A.card := Finset.card_erase_add_one hv₁A
  have hc₂ : ((A.erase v₁).erase v₂).card + 1 = (A.erase v₁).card := Finset.card_erase_add_one hv₂A
  have hc_ins : (insert w ((A.erase v₁).erase v₂)).card ≤ ((A.erase v₁).erase v₂).card + 1 :=
    Finset.card_insert_le w _
  have hc_lt : A'.card < A.card := by
    have := Finset.card_le_card hsub
    omega
  exact ⟨f', hdom', hcost, hc_lt⟩

/-- Erwin's theorem: every finite simple graph `G` admits an optimal (`γ_b`-dominating) broadcast
that is simultaneously efficient. -/
theorem exists_isEfficientBroadcast_isOptimalBroadcast [Fintype V] (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsOptimalBroadcast G f ∧ IsEfficientBroadcast G f := by
  classical
  let S : Set ℕ :=
    {k : ℕ | ∃ f : V → ℕ, IsOptimalBroadcast G f ∧
      (Finset.univ.filter (fun x : V ↦ 0 < f x)).card = k}
  have hS : S.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := exists_isOptimalBroadcast G
    exact ⟨_, f₀, hf₀, rfl⟩
  obtain ⟨f, hopt, hk⟩ := Nat.sInf_mem hS
  refine ⟨f, hopt, ?_⟩
  by_contra hneff
  obtain ⟨f', hdom', hcost', hlt⟩ := exists_merge_of_not_isEfficientBroadcast hopt.1 hneff
  have hopt' : IsOptimalBroadcast G f' := ⟨hdom', hcost'.trans hopt.2⟩
  have hmem : (Finset.univ.filter (fun x : V ↦ 0 < f' x)).card ∈ S := ⟨f', hopt', rfl⟩
  have hmin : sInf S ≤ (Finset.univ.filter (fun x : V ↦ 0 < f' x)).card := Nat.sInf_le hmem
  omega

/-- Extended-natural radius bound: for every finite simple graph on a nontrivial vertex type,
`(γ_b(G) : ℕ∞) ≤ rad(G)`. -/
theorem coe_broadcastNumber_le_radius [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    (broadcastNumber G : ℕ∞) ≤ G.radius := by
  classical
  by_cases htop : G.radius = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨v₀, hv₀⟩ := G.exists_eccent_eq_radius
    have hpos : 0 < G.radius.toNat := by
      rw [← ENat.natCast_lt_natCast, ENat.natCast_zero, ENat.natCast_toNat htop, pos_iff_ne_zero]
      exact G.radius_ne_zero_of_nontrivial
    have hdom : IsDominatingBroadcast G (Pi.single v₀ G.radius.toNat) := by
      rw [isDominatingBroadcast_single_iff]
      refine ⟨hpos, ?_⟩
      rw [hv₀, ENat.natCast_toNat htop]
    have hle : broadcastNumber G ≤ G.radius.toNat := by
      simpa using broadcastNumber_le_of_isDominatingBroadcast hdom
    rw [← ENat.natCast_toNat htop]
    exact Nat.cast_le.mpr hle

/-- Radius upper bound on connected finite nontrivial graphs: `γ_b(G) ≤ rad(G)`. -/
theorem broadcastNumber_le_natRadius [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : broadcastNumber G ≤ natRadius G := by
  rw [← ENat.natCast_le_natCast, coe_natRadius_of_connected hconn]
  exact coe_broadcastNumber_le_radius G

/-- Unrestricted radius upper bound on connected finite graphs: `γ_b(G) ≤ max 1 (rad(G))`,
holding uniformly including the single-vertex case `|V| = 1`. -/
theorem broadcastNumber_le_max_one_natRadius [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : broadcastNumber G ≤ max 1 (natRadius G) := by
  rcases subsingleton_or_nontrivial V with hsub | _
  · exact (broadcastNumber_le_card G).trans
      ((Fintype.card_le_one_iff_subsingleton.mpr hsub).trans (le_max_left 1 _))
  · exact (broadcastNumber_le_natRadius hconn).trans (le_max_right 1 _)

/-- Sharpness of nontriviality in `broadcastNumber_le_natRadius`: on a single-vertex graph `K_1`,
`γ_b(K_1) = 1` whereas `rad(K_1) = 0`. -/
theorem not_broadcastNumber_le_natRadius_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    ¬broadcastNumber G ≤ natRadius G := by
  simp

/-- On the 1-vertex path graph `P_1`, the broadcast domination number is `1`. -/
theorem broadcastNumber_pathGraph_one : broadcastNumber (SimpleGraph.pathGraph 1) = 1 :=
  broadcastNumber_of_unique (SimpleGraph.pathGraph 1)

/-- On the 1-vertex path graph `P_1`, the natural-number graph radius is `0`. -/
theorem natRadius_pathGraph_one : natRadius (SimpleGraph.pathGraph 1) = 0 :=
  natRadius_of_subsingleton (SimpleGraph.pathGraph 1)

/-- Concrete single-vertex counterexample on the connected finite path graph `P_1`:
`γ_b(P_1) = 1` whereas `rad(P_1) = 0`, so `γ_b(P_1) ≤ rad(P_1)` does not hold. -/
theorem not_broadcastNumber_le_natRadius_pathGraph_one :
    ¬broadcastNumber (SimpleGraph.pathGraph 1) ≤ natRadius (SimpleGraph.pathGraph 1) :=
  not_broadcastNumber_le_natRadius_of_unique (SimpleGraph.pathGraph 1)

/-- Adding edges to a finite simple graph can only decrease or preserve `γ_b(G)`. -/
@[gcongr]
theorem broadcastNumber_anti [Fintype V] {G G' : SimpleGraph V} (h : G ≤ G') :
    broadcastNumber G' ≤ broadcastNumber G := by
  obtain ⟨f, hdom, hcost⟩ := exists_isOptimalBroadcast G
  rw [← hcost]
  exact broadcastNumber_le_of_isDominatingBroadcast (hdom.mono_graph h)

/-- Adding an external edge `AB` between two vertices `a` and `b` satisfies `γ_b(G + AB) ≤ γ_b(G)`.
-/
theorem broadcastNumber_sup_fromEdgeSet_singleton_le [Fintype V] (G : SimpleGraph V) (a b : V) :
    broadcastNumber (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) ≤ broadcastNumber G :=
  broadcastNumber_anti le_sup_left

end Corollaries

end Papers.arxiv_2011_14993
