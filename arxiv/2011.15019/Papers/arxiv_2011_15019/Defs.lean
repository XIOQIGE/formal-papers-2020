module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús García Díaz, "A 3-2/b(G)-approximation
   algorithm for the graph burning problem", arXiv:2011.15019v1,
   https://arxiv.org/abs/2011.15019v1. Original paper copyright (c) 2020 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KCenter.Gonzalez
public import CslibFrontier.Algorithms.ShortestPaths.FloydWarshall
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
import Mathlib.Tactic.Linarith

/-!
# Graph Burning Foundations, Observations, and All-Pairs Shortest Paths

This module formalizes the foundational definitions, observations, and shortest-path distance
machinery for `arXiv:2011.15019v1` (*A $3-2/b(G)$-approximation algorithm for the graph burning
problem*, compiled `main.tex`):

- **Definitions 1–4 (`def:1`–`def:4`)**: graph distance (`SimpleGraph.edist` / `SimpleGraph.dist`),
  open neighborhood (`SimpleGraph.neighborSet` / `SimpleGraph.neighborFinset`), closed neighborhood
  (`SimpleGraph.closedBallFinset v 1`), and closed `k`-th neighborhood
  (`SimpleGraph.closedBallFinset v k`), recalled from `Mathlib` and
  `PaperLib.Combinatorics.SimpleGraph.GraphBurning`.
- **Graph burning problem and Equation (1) (`eq:1`)**: static burning sequences
  (`SimpleGraph.IsBurningSeq`), dynamic round-by-round burning (`burnRoundSet`), and
  the burning number `b(G)` (`SimpleGraph.burningNumber`), together with Figure 1 (`fig:1`) on
  `pathGraph 9`.
- **Observation 1 (`obs:1`) and Figure 2 (`fig:0`)**: burning sequences with repeated vertices
  cannot improve upon the optimal length `b(G)` achieved by non-repeated sequences, illustrated by
  both equality on `pathGraph 5` and strict inequality on `emptyGraph (Fin 2)`.
- **Definitions 5–7 (`def:5`–`def:7`, `eq:2`–`eq:3`)**: covering radius of a vertex in a burning
  sequence (`coveringRadius`), distance from a vertex to a set of centers
  (`Cslib.Algorithms.Lean.KCenter.centerDist` / `SimpleGraph.edistToSet`), optimal covering bound
  `d(v, S^*) ≤ b(G) - 1`, and farthest-first traversals
  (`Cslib.Algorithms.Lean.KCenter.IsFarthestFirst`).
- **Observation 2 (`obs:2`) and Floyd–Warshall APSP**: extended metric axioms for
  `SimpleGraph.edist` on general (possibly disconnected) simple graphs, and exact computation of
  `SimpleGraph.edist` via `Cslib.Algorithms.ShortestPaths.fwStep`.
-/

public section

open Cslib.Algorithms.Lean.KCenter
open Cslib.Algorithms.ShortestPaths

namespace Papers.arxiv_2011_15019

/-! ### Definitions 1–4 and Equation (1): Neighborhoods and Graph Burning -/

section BasicDefs

variable {V : Type*}

/-- Definition 1 (`def:1`): extended shortest-path distance `d(u, v) ∈ ℕ∞` between vertices `u` and
`v` in a simple graph `G` (taking `⊤` when `u` and `v` lie in different connected components, as in
Table 1 of `main.tex`). -/
noncomputable abbrev graphDist (G : SimpleGraph V) (u v : V) : ℕ∞ :=
  G.edist u v

/-- Definition 2 (`def:2`): open neighborhood `N(v)` of a vertex `v` in `G`. -/
abbrev openNeighborhood (G : SimpleGraph V) (v : V) : Set V :=
  G.neighborSet v

/-- Definition 2 (`def:2`) property: a vertex does not belong to its own open neighborhood. -/
theorem notMem_openNeighborhood_self (G : SimpleGraph V) (v : V) :
    v ∉ openNeighborhood G v :=
  G.notMem_neighborSet_self

/-- Definition 3 (`def:3`): closed neighborhood `N[v] = N(v) ∪ {v}` of a vertex `v` in a finite
simple graph `G`. -/
noncomputable abbrev closedNeighborhood [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  G.closedBallFinset v 1

/-- Definition 3 (`def:3`) characterization: `N[v] = N(v) ∪ {v}`. -/
theorem closedNeighborhood_eq_insert_neighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    closedNeighborhood G v = insert v (G.neighborFinset v) :=
  G.closedBallFinset_one_eq_insert_neighborFinset v

/-- Definition 4 (`def:4`): closed `k`-th neighborhood `N_k[v]` of a vertex `v` in a finite simple
graph `G`. -/
noncomputable abbrev closedKthNeighborhood [Fintype V] (G : SimpleGraph V) (v : V) (k : ℕ) :
    Finset V :=
  G.closedBallFinset v k

/-- Definition 4 (`def:4`) base cases: `N_0[v] = {v}` and `N_1[v] = N[v]`. -/
theorem closedKthNeighborhood_zero_and_one [Fintype V] (G : SimpleGraph V) (v : V) :
    closedKthNeighborhood G v 0 = {v} ∧
      closedKthNeighborhood G v 1 = closedNeighborhood G v :=
  ⟨G.closedBallFinset_zero v, rfl⟩

/-- Equation (1) (`eq:1`): a sequence `s : Fin k → V` is a burning sequence for a finite simple
graph `G` if and only if the union of the closed `(k - 1 - i)`-th neighborhoods around `s i`
(matching 1-based `k - i` for `i = 1, …, k`) equals `V`. -/
theorem isBurningSeq_iff_eq_one [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {s : Fin k → V} :
    G.IsBurningSeq k s ↔
      Finset.univ.biUnion (fun i : Fin k ↦ closedKthNeighborhood G (s i) (k - 1 - i.val)) =
        Finset.univ := by
  rw [SimpleGraph.isBurningSeq_def, SimpleGraph.burnedFinset_def]

/-- One round of fire propagation from a burned vertex set `B : Finset V` in `G`: every vertex in
`B` remains burned, and every neighbor of a vertex in `B` becomes burned. -/
noncomputable def burnStep [Fintype V] (G : SimpleGraph V) (B : Finset V) : Finset V := by
  classical exact Finset.univ.filter fun y ↦ y ∈ B ∨ ∃ u ∈ B, G.Adj u y

/-- Membership characterization for one round of fire propagation. -/
theorem mem_burnStep [Fintype V] {G : SimpleGraph V} {B : Finset V} {y : V} :
    y ∈ burnStep G B ↔ y ∈ B ∨ ∃ u ∈ B, G.Adj u y := by
  classical simp [burnStep]

/-- One step of fire propagation expands a radius-`r` closed ball to radius `r + 1`. -/
theorem burnStep_closedBallFinset [Fintype V] (G : SimpleGraph V) (x : V) (r : ℕ) :
    burnStep G (G.closedBallFinset x r) = G.closedBallFinset x (r + 1) := by
  ext y
  rw [mem_burnStep, SimpleGraph.mem_closedBallFinset, SimpleGraph.mem_closedBallFinset]
  constructor
  · rintro (hy | ⟨u, hu, hadj⟩)
    · exact hy.trans (by exact_mod_cast Nat.le_succ r)
    · calc
        G.edist x y ≤ G.edist x u + G.edist u y := G.edist_triangle
        _ ≤ (r : ℕ∞) + 1 :=
          add_le_add (SimpleGraph.mem_closedBallFinset.mp hu)
            (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
        _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  · intro hy
    have hne_top : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hy
    obtain ⟨d, hd⟩ : ∃ d : ℕ, G.edist x y = d :=
      ⟨(G.edist x y).toNat, (ENat.natCast_toNat hne_top).symm⟩
    have hdr : d ≤ r + 1 := by rw [hd] at hy; exact_mod_cast hy
    rcases le_or_gt d r with hle | hgt
    · exact .inl (hd.trans_le (Nat.cast_le.mpr hle))
    · have hdeq : d = r + 1 := by omega
      obtain ⟨w, hw⟩ := G.exists_walk_of_edist_eq_coe (hd.trans (congrArg Nat.cast hdeq))
      cases hrw : w.reverse with
      | nil =>
        have hlen := congrArg SimpleGraph.Walk.length hrw
        rw [SimpleGraph.Walk.length_reverse, hw, SimpleGraph.Walk.length_nil] at hlen
        omega
      | @cons _ u _ hadj w' =>
        right
        refine ⟨u, SimpleGraph.mem_closedBallFinset.mpr ?_, hadj.symm⟩
        have hlen := congrArg SimpleGraph.Walk.length hrw
        rw [SimpleGraph.Walk.length_reverse, hw, SimpleGraph.Walk.length_cons] at hlen
        have hw'len : w'.length = r := by omega
        calc
          G.edist x u = G.edist u x := G.edist_comm
          _ ≤ w'.length := G.edist_le w'
          _ = r := by rw [hw'len]

/-- Dynamic round-by-round burned vertex set (Introduction, steps 1–2): at round `0` no vertices
are burned, and at round `t + 1` vertex `s t` is ignited while neighbors of previously burned
vertices (excluding `s t`) also become burned. -/
noncomputable def burnRoundSet [Fintype V] (G : SimpleGraph V) {k : ℕ} (s : Fin k → V) :
    ℕ → Finset V
  | 0 => ∅
  | t + 1 => by
      classical
      exact (if h : t < k then {s ⟨t, h⟩} else ∅) ∪ burnStep G (burnRoundSet G s t)

/-- At round `0`, no vertices are burned. -/
@[simp] theorem burnRoundSet_zero [Fintype V] (G : SimpleGraph V) {k : ℕ} (s : Fin k → V) :
    burnRoundSet G s 0 = ∅ := by
  rfl

/-- Membership characterization for one round transition of `burnRoundSet`. -/
theorem mem_burnRoundSet_succ [Fintype V] {G : SimpleGraph V} {k : ℕ} {s : Fin k → V} {t : ℕ}
    {y : V} :
    y ∈ burnRoundSet G s (t + 1) ↔
      (∃ h : t < k, y = s ⟨t, h⟩) ∨ y ∈ burnStep G (burnRoundSet G s t) := by
  classical
  change y ∈ (if h : t < k then ({s ⟨t, h⟩} : Finset V) else ∅) ∪ burnStep G (burnRoundSet G s t)
    ↔ _
  by_cases ht : t < k <;> simp [ht]

/-- For every `t ≤ k`, the dynamically burned set `burnRoundSet G s t` coincides with the static
burned set `G.burnedFinset t` of the length-`t` prefix of `s`. -/
theorem burnRoundSet_eq_burnedFinset [Fintype V] (G : SimpleGraph V) {k : ℕ} (s : Fin k → V)
    {t : ℕ} (ht : t ≤ k) :
    burnRoundSet G s t =
      G.burnedFinset t (fun j : Fin t ↦ s ⟨j.val, lt_of_lt_of_le j.isLt ht⟩) := by
  induction t with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ k := Nat.le_of_succ_le ht
    have hmk : m < k := ht
    ext y
    rw [mem_burnRoundSet_succ, ih hm, mem_burnStep, SimpleGraph.mem_burnedFinset]
    simp only [SimpleGraph.mem_burnedFinset, hmk, exists_true_left]
    constructor
    · rintro (rfl | (⟨j, hj⟩ | ⟨u, ⟨j, hj⟩, hadj⟩))
      · exact ⟨Fin.last m, by simp⟩
      · refine ⟨j.castSucc, hj.trans (Nat.cast_le.mpr ?_)⟩
        simp only [Fin.val_castSucc]; omega
      · refine ⟨j.castSucc, ?_⟩
        have hstep : y ∈ burnStep G (G.closedBallFinset (s ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
            (m - 1 - j.val)) :=
          mem_burnStep.mpr (.inr ⟨u, SimpleGraph.mem_closedBallFinset.mpr hj, hadj⟩)
        rw [burnStep_closedBallFinset, SimpleGraph.mem_closedBallFinset] at hstep
        simpa only [Fin.val_castSucc, Nat.add_sub_cancel,
          show m - 1 - j.val + 1 = m - j.val by omega] using hstep
    · rintro ⟨j, hj⟩
      by_cases hjm : j.val = m
      · left
        have hj_eq : j = Fin.last m := Fin.ext hjm
        subst hj_eq
        simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero,
          nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at hj
        exact hj.symm
      · right
        have hjlt : j.val < m := by omega
        have hrad : m + 1 - 1 - j.val = m - 1 - j.val + 1 := by omega
        rw [hrad] at hj
        have hmem : y ∈ burnStep G (G.closedBallFinset (s ⟨j.val, lt_of_lt_of_le hjlt hm⟩)
            (m - 1 - j.val)) := by
          rw [burnStep_closedBallFinset, SimpleGraph.mem_closedBallFinset]
          exact hj
        rcases mem_burnStep.mp hmem with hmem | ⟨u, hu, hadj⟩
        · exact .inl ⟨⟨j.val, hjlt⟩, SimpleGraph.mem_closedBallFinset.mp hmem⟩
        · exact .inr ⟨u, ⟨⟨j.val, hjlt⟩, SimpleGraph.mem_closedBallFinset.mp hu⟩, hadj⟩

/-- Equivalence between the step-by-step burning process (Introduction, steps 1–2) and the
closed-neighborhood covering formulation (Equation (1)): after `k` rounds, the dynamically burned
set `burnRoundSet G s k` equals `G.burnedFinset k s`. -/
theorem dynamic_burning_eq_static [Fintype V] (G : SimpleGraph V) {k : ℕ} (s : Fin k → V) :
    burnRoundSet G s k = G.burnedFinset k s := by
  simpa using burnRoundSet_eq_burnedFinset G s le_rfl

/-- The burning number `b(G)` is strictly positive on every nonempty finite simple graph `G`. -/
private lemma burningNumber_pos [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    0 < G.burningNumber :=
  G.burningNumber_pos

end BasicDefs

/-! ### Figure 1 and Observation 1 (`obs:1`) -/

section Observation1

/-- Figure 1 (`fig:1`): the 9-vertex path graph `P_9` has burning number `3`, achieved by the
optimal burning sequence `s^* = (C, G, I)` (0-based indices `2, 6, 8`). -/
theorem figure_1_pathGraph_nine :
    (SimpleGraph.pathGraph 9).burningNumber = 3 ∧
      (SimpleGraph.pathGraph 9).IsBurningSeq 3 ![2, 6, 8] := by
  have hb : (SimpleGraph.pathGraph 9).burningNumber = 3 := by
    rw [SimpleGraph.burningNumber_pathGraph]
    have hsqrt : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Nat.cast_ofNat, hsqrt]
    norm_num
  refine ⟨hb, SimpleGraph.isBurningSeq_iff.mpr fun y ↦ ?_⟩
  fin_cases y
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩

private lemma isBurningSeq_update_of_earlier_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {s : Fin k → V} (hs : G.IsBurningSeq k s) (t₀ : Fin k)
    (hdup : ∃ j : Fin k, j.val < t₀.val ∧ s j = s t₀) (u : V) :
    G.IsBurningSeq k (Function.update s t₀ u) := by
  classical
  obtain ⟨j₀, hj₀lt, hj₀eq⟩ := hdup
  rw [SimpleGraph.isBurningSeq_iff] at hs ⊢
  intro y
  obtain ⟨i, hi⟩ := hs y
  by_cases hit : i = t₀
  · subst hit
    have hj₀ne : j₀ ≠ i := Fin.ne_of_lt hj₀lt
    refine ⟨j₀, ?_⟩
    rw [Function.update_of_ne hj₀ne, hj₀eq]
    exact hi.trans (Nat.cast_le.mpr (by omega))
  · exact ⟨i, by rwa [Function.update_of_ne hit]⟩

/-- Every finite simple graph `G` admits an optimal burning sequence of length `b(G)` with pairwise
distinct (non-repeated) vertices. -/
theorem exists_injective_isBurningSeq_burningNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ s : Fin G.burningNumber → V, Function.Injective s ∧ G.IsBurningSeq G.burningNumber s := by
  classical
  set k := G.burningNumber
  have hrepair : ∀ m ≤ k, ∃ s : Fin k → V,
      (∀ i j : Fin k, i.val < m → j.val < m → s i = s j → i = j) ∧ G.IsBurningSeq k s := by
    intro m hm
    induction m with
    | zero =>
      obtain ⟨s, hs⟩ := G.exists_isBurningSeq_burningNumber
      exact ⟨s, fun i _ hi ↦ (Nat.not_lt_zero _ hi).elim, hs⟩
    | succ m ih =>
      obtain ⟨s, hinj, hs⟩ := ih (Nat.le_of_succ_le hm)
      let t₀ : Fin k := ⟨m, hm⟩
      let prevIdx : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ j.val < m
      by_cases hdup : ∃ j : Fin k, j.val < m ∧ s j = s t₀
      · have hcard_lt : (prevIdx.image s).card < Fintype.card V := by
          have hle1 : (prevIdx.image s).card ≤ prevIdx.card := Finset.card_image_le
          have hle2 : prevIdx.card ≤ m := by
            have hsub : prevIdx.image Fin.val ⊆ Finset.range m := by
              intro a ha
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            calc
              prevIdx.card = (prevIdx.image Fin.val).card :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
              _ ≤ (Finset.range m).card := Finset.card_le_card hsub
              _ = m := Finset.card_range m
          have hkle : k ≤ Fintype.card V := G.burningNumber_le_card
          omega
        have hex : ∃ u : V, u ∉ prevIdx.image s := by
          by_contra hall
          push Not at hall
          have huniv : prevIdx.image s = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
          rw [huniv, Finset.card_univ] at hcard_lt
          exact lt_irrefl _ hcard_lt
        obtain ⟨u, hu⟩ := hex
        let s' : Fin k → V := Function.update s t₀ u
        refine ⟨s', fun i j hi hj heq ↦ ?_, isBurningSeq_update_of_earlier_eq hs t₀ hdup u⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with him | him <;>
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjm | hjm
        · have hine : i ≠ t₀ := fun h ↦ by subst h; dsimp [t₀] at him; omega
          have hjne : j ≠ t₀ := fun h ↦ by subst h; dsimp [t₀] at hjm; omega
          simp only [s', Function.update_of_ne hine, Function.update_of_ne hjne] at heq
          exact hinj i j him hjm heq
        · have hine : i ≠ t₀ := fun h ↦ by subst h; dsimp [t₀] at him; omega
          have hjeq : j = t₀ := Fin.ext hjm
          subst hjeq
          simp only [s', Function.update_of_ne hine, Function.update_self] at heq
          exact (hu (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, him⟩,
            heq⟩)).elim
        · have hjne : j ≠ t₀ := fun h ↦ by subst h; dsimp [t₀] at hjm; omega
          have hieq : i = t₀ := Fin.ext him
          subst hieq
          simp only [s', Function.update_self, Function.update_of_ne hjne] at heq
          exact (hu (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm⟩,
            heq.symm⟩)).elim
        · exact Fin.ext (him.trans hjm.symm)
      · refine ⟨s, fun i j hi hj heq ↦ ?_, hs⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with him | him <;>
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjm | hjm
        · exact hinj i j him hjm heq
        · have hjeq : j = t₀ := Fin.ext hjm
          subst hjeq
          exact (hdup ⟨i, him, heq⟩).elim
        · have hieq : i = t₀ := Fin.ext him
          subst hieq
          exact (hdup ⟨j, hjm, heq.symm⟩).elim
        · exact Fin.ext (him.trans hjm.symm)
  obtain ⟨s, hinj, hs⟩ := hrepair k le_rfl
  exact ⟨s, fun i j heq ↦ hinj i j i.isLt j.isLt heq, hs⟩

/-- Observation 1 (`obs:1`), part 1: the burning number `b(G)` (minimum length over all burning
sequences, allowing repeated vertices) equals the minimum length over burning sequences with
pairwise distinct (non-repeated) vertices. -/
theorem observation_1_burningNumber_eq_sInf_injective {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.burningNumber =
      sInf {k : ℕ | ∃ s : Fin k → V, Function.Injective s ∧ G.IsBurningSeq k s} := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hxinj, hx⟩ := exists_injective_isBurningSeq_burningNumber G
    refine le_csInf ⟨G.burningNumber, x, hxinj, hx⟩ ?_
    rintro k ⟨s, -, hs⟩
    exact G.burningNumber_le_of_isBurningSeq hs
  · obtain ⟨x, hxinj, hx⟩ := exists_injective_isBurningSeq_burningNumber G
    exact Nat.sInf_le ⟨x, hxinj, hx⟩

/-- Observation 1 (`obs:1`), part 2: every burning sequence `sr` (in particular, any burning
sequence with repeated vertices) has length at least `b(G)`, the length of an optimal non-repeated
burning sequence. -/
theorem observation_1_le_of_repeated {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {sr : Fin k → V} (hsr : G.IsBurningSeq k sr) :
    G.burningNumber ≤ k :=
  G.burningNumber_le_of_isBurningSeq hsr

/-- Figure 2 (`fig:0`) and Observation 1 (`obs:1`), part 3: on the 5-vertex path graph `P_5`
(vertices `A, B, C, D, E` indexed `0, 1, 2, 3, 4`), `b(P_5) = 3`, the non-repeated sequence
`(B, D, E)` is an optimal burning sequence, and the repeated-vertex sequence `(B, D, D)` is also
an optimal burning sequence of length `3`. -/
theorem observation_1_equal_length_witness :
    (SimpleGraph.pathGraph 5).burningNumber = 3 ∧
      Function.Injective (![1, 3, 4] : Fin 3 → Fin 5) ∧
      (SimpleGraph.pathGraph 5).IsBurningSeq 3 ![1, 3, 4] ∧
      ¬ Function.Injective (![1, 3, 3] : Fin 3 → Fin 5) ∧
      (SimpleGraph.pathGraph 5).IsBurningSeq 3 ![1, 3, 3] := by
  have hb : (SimpleGraph.pathGraph 5).burningNumber = 3 := by
    rw [SimpleGraph.burningNumber_pathGraph]
    refine le_antisymm ?_ ?_
    · rw [Nat.ceil_le, Real.sqrt_le_iff]
      norm_num
    · have hlt : 2 < ⌈Real.sqrt (5 : ℝ)⌉₊ := by
        rw [Nat.lt_ceil]
        norm_num
        nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      exact Nat.succ_le_of_lt hlt
  have hinj : Function.Injective (![1, 3, 4] : Fin 3 → Fin 5) := by decide
  have hnotinj : ¬ Function.Injective (![1, 3, 3] : Fin 3 → Fin 5) := by
    intro h
    have h12 : (1 : Fin 3) = 2 := h rfl
    exact absurd h12 (by decide)
  have h1 : (SimpleGraph.pathGraph 5).IsBurningSeq 3 ![1, 3, 4] := by
    rw [SimpleGraph.isBurningSeq_iff]
    intro y
    fin_cases y
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  have h2 : (SimpleGraph.pathGraph 5).IsBurningSeq 3 ![1, 3, 3] := by
    rw [SimpleGraph.isBurningSeq_iff]
    intro y
    fin_cases y
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  exact ⟨hb, hinj, h1, hnotinj, h2⟩

/-- Observation 1 (`obs:1`), part 4: a burning sequence with repeated vertices can strictly exceed
`b(G)`: on `emptyGraph (Fin 2)`, `b = 2`, whereas every burning sequence with a repeated vertex has
length strictly greater than `2`. -/
theorem observation_1_strict_ineq_witness :
    (SimpleGraph.emptyGraph (Fin 2)).burningNumber = 2 ∧
      ∀ {k : ℕ} (s : Fin k → Fin 2),
        ¬ Function.Injective s → (SimpleGraph.emptyGraph (Fin 2)).IsBurningSeq k s → 2 < k := by
  have hb : (SimpleGraph.emptyGraph (Fin 2)).burningNumber = 2 := by
    rw [SimpleGraph.burningNumber_emptyGraph, Fintype.card_fin]
  refine ⟨hb, fun {k} s hnotinj hs ↦ ?_⟩
  have hk_ge : 2 ≤ k := hb ▸ (SimpleGraph.emptyGraph (Fin 2)).burningNumber_le_of_isBurningSeq hs
  by_contra hlt
  have hk2 : k = 2 := by omega
  subst hk2
  have hsurj : Function.Surjective s := by
    intro y
    obtain ⟨i, hi⟩ := SimpleGraph.isBurningSeq_iff.mp hs y
    rw [SimpleGraph.emptyGraph_eq_bot] at hi
    by_cases hxy : s i = y
    · exact ⟨i, hxy⟩
    · rw [SimpleGraph.edist_bot_of_ne hxy] at hi
      exact absurd hi (not_le_of_gt (ENat.natCast_lt_top _))
  exact hnotinj (Finite.injective_iff_surjective.mpr hsurj)

end Observation1

/-! ### Observation 2 (`obs:2`) and Floyd–Warshall Shortest Distances -/

section Observation2AndAPSP

variable {V : Type*}

/-- Observation 2 (`obs:2`): the extended shortest-path distance `G.edist` on any simple graph `G`
satisfies zero self-distance, symmetry, and the triangle inequality. -/
theorem observation_2_edist_metric (G : SimpleGraph V) :
    (∀ v : V, G.edist v v = 0) ∧
      (∀ u v : V, G.edist u v = G.edist v u) ∧
      (∀ u v w : V, G.edist u v ≤ G.edist u w + G.edist w v) :=
  ⟨fun _ ↦ G.edist_self, fun _ _ ↦ G.edist_comm, fun _ _ _ ↦ G.edist_triangle⟩

/-- Unit-weight adjacency matrix of a simple graph `G` over the min-plus tropical semiring
`MinTropical ℕ∞`: adjacent pairs have weight `1` (`trop 1`) and non-adjacent pairs have weight `∞`
(tropical `0`). -/
def adjWeightMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V (MinTropical ℕ∞) :=
  fun u v ↦ if G.Adj u v then MinTropical.trop (1 : ℕ∞) else (0 : MinTropical ℕ∞)

/-- Entry evaluation of `adjWeightMatrix`. -/
theorem adjWeightMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    adjWeightMatrix G u v =
      if G.Adj u v then MinTropical.trop (1 : ℕ∞) else (0 : MinTropical ℕ∞) := by
  rfl

/-- Every simple-graph unit-weight adjacency matrix has no negative cycles. -/
theorem noNegCycle_adjWeightMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    NoNegCycle (adjWeightMatrix G) :=
  fun _ _ _ ↦ MinTropical.untrop_le_iff.mp bot_le

private lemma exists_list_of_walk {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ {u v : V} (w : G.Walk u v),
      ∃ l : List V, l.getLastD u = v ∧
        walkWeight (adjWeightMatrix G) u l = MinTropical.trop (w.length : ℕ∞)
  | u, _, .nil => ⟨[], rfl, rfl⟩
  | u, v, .cons hadj w' => by
    obtain ⟨l', hlast', hwt'⟩ := exists_list_of_walk w'
    refine ⟨_ :: l', by rw [List.getLastD_cons, hlast'], ?_⟩
    rw [walkWeight_cons, adjWeightMatrix_apply, hwt', SimpleGraph.Walk.length_cons]
    simp only [hadj, ↓reduceIte]
    apply MinTropical.untrop_injective
    simp only [MinTropical.untrop_mul, MinTropical.untrop_trop, Nat.cast_add, Nat.cast_one,
      add_comm]

private lemma walkWeight_eq_zero_or_exists_walk (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (u : V) (l : List V),
      walkWeight (adjWeightMatrix G) u l = 0 ∨
        ∃ w : G.Walk u (l.getLastD u),
          walkWeight (adjWeightMatrix G) u l = MinTropical.trop (w.length : ℕ∞)
  | u, [] => Or.inr ⟨.nil, rfl⟩
  | u, v :: l' => by
    rw [walkWeight_cons, adjWeightMatrix_apply]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      rcases walkWeight_eq_zero_or_exists_walk G v l' with h0 | ⟨w', hw'⟩
      · exact Or.inl (by rw [h0, mul_zero])
      · refine Or.inr ⟨.cons hadj (w'.copy rfl List.getLastD_cons.symm), ?_⟩
        rw [hw']
        apply MinTropical.untrop_injective
        simp only [MinTropical.untrop_mul, MinTropical.untrop_trop, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_copy, Nat.cast_add, Nat.cast_one, add_comm]
    · simp only [hadj, ↓reduceIte, zero_mul]
      exact Or.inl trivial

/-- The tropical matrix `fun u v ↦ MinTropical.trop (G.edist u v)` is the shortest-distance matrix
of `adjWeightMatrix G` in the sense of `Cslib.Algorithms.ShortestPaths.IsShortestDistances`. -/
theorem isShortestDistances_edist (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsShortestDistances (adjWeightMatrix G) (fun u v ↦ MinTropical.trop (G.edist u v)) := by
  intro u v
  refine ⟨?_, ?_⟩
  · rintro _ ⟨l, rfl, rfl⟩
    rcases walkWeight_eq_zero_or_exists_walk G u l with h0 | ⟨w, hw⟩
    · rw [h0]
      exact MinTropical.untrop_le_iff.mp le_top
    · rw [hw]
      exact MinTropical.untrop_le_iff.mp (by simpa using G.edist_le w)
  · intro b hb
    rw [← MinTropical.untrop_le_iff, MinTropical.untrop_trop, G.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨l, hlast, hwt⟩ := exists_list_of_walk w
    have hble : b ≤ MinTropical.trop (w.length : ℕ∞) := hwt ▸ hb ⟨l, hlast, rfl⟩
    simpa only [MinTropical.untrop_trop] using MinTropical.untrop_le_iff.mpr hble

/-- All-pairs shortest-path distance matrix computed by Floyd–Warshall
(`Cslib.Algorithms.ShortestPaths.fwStep`) over the pivot list `ks`. -/
def fwDistMatrix (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (ks : List V) :
    Matrix V V (MinTropical ℕ∞) :=
  ks.foldl fwStep (withOneDiag (adjWeightMatrix G))

/-- Computable extended shortest-path distance `fwDist G ks u v : ℕ∞` obtained from Floyd–Warshall
over the pivot list `ks` (Line 1 of Algorithms 1 and 2). -/
def fwDist (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (ks : List V) (u v : V) :
    ℕ∞ :=
  MinTropical.untrop (fwDistMatrix G ks u v)

/-- Correctness of Line 1 of Algorithms 1 and 2: when `ks` contains every vertex of `V`,
Floyd–Warshall computes `G.edist` exactly on all vertex pairs (including `⊤` between disconnected
components). -/
theorem fwDist_eq_edist (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {ks : List V} (hks : ∀ v : V, v ∈ ks) (u v : V) :
    fwDist G ks u v = G.edist u v := by
  have hfw := isShortestDistances_foldl_fwStep (noNegCycle_adjWeightMatrix G) hks
  have heq := hfw.unique (isShortestDistances_edist G)
  have hentry : fwDistMatrix G ks u v = MinTropical.trop (G.edist u v) :=
    congrFun (congrFun heq u) v
  simp only [fwDist, hentry, MinTropical.untrop_trop]

end Observation2AndAPSP

/-! ### Definitions 5–7 (`def:5`–`def:7`, `eq:2`–`eq:3`) -/

section Definitions5To7

variable {V : Type*}

/-- Minimum 0-based position of a vertex `v` in a sequence `s : Fin k → V` (matching 1-based
`min Pos(v) - 1` when `v ∈ Set.range s`). -/
noncomputable def minPos {k : ℕ} (s : Fin k → V) (v : V) : ℕ :=
  sInf {i : ℕ | ∃ h : i < k, s ⟨i, h⟩ = v}

/-- Definition 5 (`def:5`): covering radius `k - min Pos(v)` (written `k - 1 - minPos s v` with
0-based indices) of a vertex `v` occurring in a sequence `s : Fin k → V`. -/
noncomputable def coveringRadius {k : ℕ} (s : Fin k → V) (v : V) : ℕ :=
  k - 1 - minPos s v

/-- If `s i = v`, then `minPos s v ≤ i.val`. -/
theorem minPos_le_of_apply_eq {k : ℕ} {s : Fin k → V} {v : V} {i : Fin k} (hi : s i = v) :
    minPos s v ≤ i.val :=
  Nat.sInf_le ⟨i.isLt, hi⟩

/-- If `v` occurs in `s : Fin k → V`, then `minPos s v` is achieved by an index of `s`. -/
theorem exists_minPos_spec {k : ℕ} {s : Fin k → V} {v : V} (hv : ∃ i : Fin k, s i = v) :
    ∃ h : minPos s v < k, s ⟨minPos s v, h⟩ = v := by
  obtain ⟨i, hi⟩ := hv
  exact Nat.sInf_mem (s := {j : ℕ | ∃ h : j < k, s ⟨j, h⟩ = v}) ⟨i.val, i.isLt, hi⟩

/-- Every occurrence `s i = v` has covering radius `k - 1 - i.val` at most `coveringRadius s v`. -/
theorem sub_le_coveringRadius_of_apply_eq {k : ℕ} {s : Fin k → V} {v : V} {i : Fin k}
    (hi : s i = v) :
    k - 1 - i.val ≤ coveringRadius s v :=
  Nat.sub_le_sub_left (minPos_le_of_apply_eq hi) (k - 1)

/-- Definition 5 (`def:5`) covering equivalence: the set of vertices burned by `s : Fin k → V` is
the union of the closed neighborhoods `N_{coveringRadius s v}[v]` over the distinct vertices `v`
appearing in `s`. -/
theorem burnedFinset_eq_biUnion_coveringRadius [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (s : Fin k → V) :
    G.burnedFinset k s =
      (Finset.univ.image s).biUnion fun v ↦
        closedKthNeighborhood G v (coveringRadius s v) := by
  ext y
  simp only [SimpleGraph.mem_burnedFinset, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_univ, true_and, SimpleGraph.mem_closedBallFinset]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨s i, ⟨i, rfl⟩, hi.trans (Nat.cast_le.mpr (sub_le_coveringRadius_of_apply_eq rfl))⟩
  · rintro ⟨v, ⟨i, rfl⟩, hv⟩
    obtain ⟨hmin, hspec⟩ := exists_minPos_spec (s := s) ⟨i, rfl⟩
    refine ⟨⟨minPos s (s i), hmin⟩, ?_⟩
    simpa only [hspec, coveringRadius] using hv

/-- Equation (3) (`eq:3`): distance `d(v, S) = min_{u ∈ S} d(v, u)` from a vertex `v` to a finite
set of vertices `S`, directly using `Cslib.Algorithms.Lean.KCenter.centerDist G.edist`. -/
noncomputable abbrev distToSet (G : SimpleGraph V) (S : Finset V) (v : V) : WithTop ℕ∞ :=
  centerDist G.edist S v

/-- Inserting a vertex `x` into `S` takes the minimum of `d(v, x)` and `d(v, S)`. -/
theorem distToSet_insert [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (x v : V) :
    distToSet G (insert x S) v = min (G.edist v x : WithTop ℕ∞) (distToSet G S v) :=
  Finset.inf_insert

/-- Congruence of `distToSet G S v` with `centerDist d S v` whenever `d = G.edist`. -/
theorem distToSet_congr_edist (G : SimpleGraph V) {d : V → V → ℕ∞}
    (hd : ∀ u v : V, G.edist u v = d u v) (S : Finset V) (v : V) :
    distToSet G S v = centerDist d S v := by
  simp only [distToSet, centerDist, hd]

/-- On any nonempty set `S : Finset V`, `distToSet G S v` coincides with
`(G.edistToSet v (S : Set V) : WithTop ℕ∞)`. -/
theorem distToSet_eq_coe_edistToSet (G : SimpleGraph V) {S : Finset V} (hS : S.Nonempty) (v : V) :
    distToSet G S v = (G.edistToSet v (S : Set V) : WithTop ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, hmin⟩ := S.exists_min_image (fun u ↦ G.edist v u) hS
    have hle : distToSet G S v ≤ (G.edist v u : WithTop ℕ∞) := centerDist_le_of_mem hu
    have hge : G.edist v u ≤ G.edistToSet v (S : Set V) := by
      rw [SimpleGraph.le_edistToSet_iff]
      intro w hw
      exact hmin w hw
    exact hle.trans (WithTop.coe_le_coe.mpr hge)
  · rw [distToSet, centerDist, Finset.le_inf_iff]
    intro u hu
    exact WithTop.coe_le_coe.mpr (G.edistToSet_le_of_mem (x := v) (y := u) (S := (S : Set V)) hu)

/-- Definition 6 (`def:6`, Equation (2) `eq:2`): for any optimal burning sequence `s^*` of length
`b(G)` (with center set `S^* = image s^*`), every vertex `v ∈ V` lies at distance at most
`b(G) - 1` from `S^*`. -/
theorem definition_6_distToSet_le_burningNumber_sub_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : Fin G.burningNumber → V}
    (hs : G.IsBurningSeq G.burningNumber s) (v : V) :
    distToSet G (Finset.univ.image s) v ≤ (((G.burningNumber - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
  rw [distToSet, centerDist_le_coe_iff]
  obtain ⟨i, hi⟩ := SimpleGraph.isBurningSeq_iff.mp hs v
  refine ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i), ?_⟩
  rw [G.edist_comm]
  exact hi.trans (Nat.cast_le.mpr (Nat.sub_le _ _))

/-- Definition 7 (`def:7`): a farthest-first traversal of all vertices of `V` with respect to
`G.edist`, stated directly via `Cslib.Algorithms.Lean.KCenter.IsFarthestFirst`. -/
def IsFarthestFirstTraversal [DecidableEq V] (G : SimpleGraph V) (L : List V) : Prop :=
  ∃ P : List V, (∀ v : V, v ∈ P) ∧ IsFarthestFirst G.edist P L

/-- Any two vertex lists covering `V` yield the exact same `IsFarthestFirst` predicate. -/
theorem isFarthestFirst_iff_of_forall_mem [DecidableEq V] (G : SimpleGraph V)
    {P Q : List V} (hP : ∀ v : V, v ∈ P) (hQ : ∀ v : V, v ∈ Q) {L : List V} :
    IsFarthestFirst G.edist P L ↔ IsFarthestFirst G.edist Q L := by
  constructor <;> intro h
  · induction h with
    | nil => exact .nil
    | snoc _ _ hmax ih => exact ih.snoc (hQ _) fun y _ ↦ hmax y (hP y)
  · induction h with
    | nil => exact .nil
    | snoc _ _ hmax ih => exact ih.snoc (hP _) fun y _ ↦ hmax y (hQ y)

/-- Explicit characterization of `IsFarthestFirstTraversal` for any fixed complete vertex list
`P : List V`. -/
theorem isFarthestFirstTraversal_iff [DecidableEq V] (G : SimpleGraph V)
    {P : List V} (hP : ∀ v : V, v ∈ P) {L : List V} :
    IsFarthestFirstTraversal G L ↔ IsFarthestFirst G.edist P L := by
  constructor
  · rintro ⟨Q, hQ, hL⟩
    exact (isFarthestFirst_iff_of_forall_mem G hQ hP).mp hL
  · intro hL
    exact ⟨P, hP, hL⟩

/-- An empty list is a farthest-first traversal on any finite vertex type. -/
theorem isFarthestFirstTraversal_nil [Finite V] [DecidableEq V] (G : SimpleGraph V) :
    IsFarthestFirstTraversal G [] := by
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨(Finset.univ : Finset V).toList, fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v), .nil⟩

/-- Appending any vertex `x` maximizing `distToSet G L.toFinset` extends a farthest-first
traversal. -/
theorem IsFarthestFirstTraversal.snoc [DecidableEq V] {G : SimpleGraph V}
    {L : List V} (hL : IsFarthestFirstTraversal G L) (x : V)
    (hmax : ∀ y : V, distToSet G L.toFinset y ≤ distToSet G L.toFinset x) :
    IsFarthestFirstTraversal G (L ++ [x]) := by
  obtain ⟨P, hP, h⟩ := hL
  exact ⟨P, hP, h.snoc (hP x) fun y _ ↦ hmax y⟩

/-- Every prefix of a farthest-first traversal is again a farthest-first traversal. -/
theorem IsFarthestFirstTraversal.take [DecidableEq V] {G : SimpleGraph V}
    {L : List V} (hL : IsFarthestFirstTraversal G L) (n : ℕ) :
    IsFarthestFirstTraversal G (L.take n) := by
  obtain ⟨P, hP, h⟩ := hL
  refine ⟨P, hP, ?_⟩
  induction h generalizing n with
  | nil => simpa using IsFarthestFirst.nil
  | @snoc M x hM hx hmax ih =>
    by_cases hn : n ≤ M.length
    · rw [List.take_append_of_le_length hn]
      exact ih n
    · have hge : (M ++ [x]).length ≤ n := by simp; omega
      rw [List.take_of_length_le hge]
      exact hM.snoc hx hmax

/-- Single-vertex list `[v₁]` is a farthest-first traversal for any initial vertex `v₁ ∈ V`. -/
theorem isFarthestFirstTraversal_singleton [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (v₁ : V) :
    IsFarthestFirstTraversal G [v₁] :=
  (isFarthestFirstTraversal_nil G).snoc v₁ fun _ ↦ le_rfl

/-- Definition 7 (`def:7`): a farthest-first sequence of exact length `b(G)`. -/
@[expose] def IsDef7Seq [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L : List V) : Prop :=
  IsFarthestFirstTraversal G L ∧ L.length = G.burningNumber

/-- Characterization of `IsDef7Seq`. -/
theorem isDef7Seq_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L : List V} :
    IsDef7Seq G L ↔ IsFarthestFirstTraversal G L ∧ L.length = G.burningNumber :=
  Iff.rfl

end Definitions5To7

end Papers.arxiv_2011_15019
