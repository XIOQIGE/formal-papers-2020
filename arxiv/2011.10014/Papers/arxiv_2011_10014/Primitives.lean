module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salwa Faour, Fabian Kuhn, "Approximate
   Bipartite Vertex Cover in the CONGEST Model", arXiv:2011.10014,
   https://arxiv.org/abs/2011.10014. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10014.Model

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Core Deterministic CONGEST Primitives: BFS Tree, Bipartition, Broadcast, and Pipelined Sums

Provides reusable deterministic `O(log n)`-bit `CONGEST` subroutines used across Sections 1, 3,
and 4 of `arXiv:2011.10014`:

## Main definitions

* `Papers.arxiv_2011_10014.BFSTreeOutput`: per-node output of leader election and BFS tree
  construction (elected leader ID, tree depth, parent port, and parity bipartition bit).
* `Papers.arxiv_2011_10014.bfsTreeProtocol`: `D`-round `CONGEST` protocol computing the
  minimum-ID leader, shortest-path BFS tree, and bipartition of any connected bipartite graph
  of diameter at most `D`.
* `Papers.arxiv_2011_10014.treeBroadcastProtocol`: `H`-round `CONGEST` broadcast from the root
  down any rooted spanning tree of height at most `H`.
* `Papers.arxiv_2011_10014.pipelinedSumProtocol`: `(H + k)`-round `CONGEST` pipelined
  aggregation of `k` bounded sums up a rooted spanning tree of height at most `H`.

## Main results

* `bfsTreeProtocol_spec`: correctness of leader election, BFS distances, parent pointers, and
  bipartition after `D` rounds.
* `treeBroadcastProtocol_spec`: every tree vertex learns the root value after `H` rounds.
* `pipelinedSumProtocol_spec`: after `H + k` rounds, the root holds the exact sum of every
  coordinate `i : Fin k` over the tree.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Graph Diameter Bound and Bipartition Parity -/

/-- Any connected finite simple graph has diameter at most `Fintype.card V`. -/
theorem diam_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.diam ≤ Fintype.card V := by
  classical
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_finite
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
  have hdiam_eq : G.diam = p.length := by
    have hreach : G.Reachable u v := hconn u v
    rw [SimpleGraph.diam, ← huv, ← hreach.coe_dist_eq_edist, ENat.toNat_natCast, hp_len]
  rw [hdiam_eq]
  have hlen : p.support.length ≤ Fintype.card V := by
    simpa [List.toFinset_card_of_nodup hp_path.support_nodup] using
      Finset.card_le_univ p.support.toFinset
  have hsupp : p.support.length = p.length + 1 := p.length_support
  omega

/-- Along any walk in a bipartite graph, the 2-coloring alternates at every step. -/
private theorem bip_walk_parity {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (hbip : G.IsBipartiteWith s t) {u v : V} (p : G.Walk u v) :
    (v ∈ s ↔ (if p.length % 2 = 0 then u ∈ s else u ∈ t)) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hne : (a ∈ s ∧ b ∈ t) ∨ (a ∈ t ∧ b ∈ s) := hbip.mem_of_adj hab
    have hdisj : Disjoint s t := hbip.disjoint
    have hlen : (Walk.cons hab p).length = p.length + 1 := rfl
    rw [ih, hlen]
    rcases hne with ⟨has, hbt⟩ | ⟨hat, hbs⟩
    · have hbnots : b ∉ s := Set.disjoint_right.1 hdisj hbt
      have hanott : a ∉ t := Set.disjoint_left.1 hdisj has
      by_cases hp : p.length % 2 = 0
      · have hp1 : (p.length + 1) % 2 ≠ 0 := by omega
        simp [hp, hp1, hbnots, hanott]
      · have hp1 : (p.length + 1) % 2 = 0 := by omega
        simp [hp, hp1, hbt, has]
    · have hbnott : b ∉ t := Set.disjoint_left.1 hdisj hbs
      have hanots : a ∉ s := Set.disjoint_right.1 hdisj hat
      by_cases hp : p.length % 2 = 0
      · have hp1 : (p.length + 1) % 2 ≠ 0 := by omega
        simp [hp, hp1, hbs, hat]
      · have hp1 : (p.length + 1) % 2 = 0 := by omega
        simp [hp, hp1, hbnott, hanots]

/-- In a connected bipartite graph, distance parity from any root `r` gives a valid bipartition. -/
theorem dist_parity_ne_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (hbip : G.IsBipartite) (r : V) {u v : V} (hadj : G.Adj u v) :
    G.dist r u % 2 ≠ G.dist r v % 2 := by
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  obtain ⟨pu, hpu⟩ := hconn.exists_walk_length_eq_dist r u
  obtain ⟨pv, hpv⟩ := hconn.exists_walk_length_eq_dist r v
  have h1 := bip_walk_parity hst pu
  have h2 := bip_walk_parity hst pv
  rw [hpu] at h1
  rw [hpv] at h2
  intro heq
  rw [heq] at h1
  have hiff : u ∈ s ↔ v ∈ s := h1.trans h2.symm
  rcases hst.mem_of_adj hadj with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
  · exact Set.disjoint_left.1 hst.disjoint (hiff.1 hus) hvt
  · exact Set.disjoint_left.1 hst.disjoint (hiff.2 hvs) hut

/-! ### Leader Election, BFS Tree, and Bipartition Protocol -/

/-- Local output of `bfsTreeProtocol` at each vertex `u`. -/
structure BFSTreeOutput where
  /-- Unique identifier of the elected minimum-ID leader. -/
  leaderID : ℕ
  /-- Hop distance from the elected leader. -/
  depth : ℕ
  /-- Local port toward the BFS parent (`none` at the leader). -/
  parentPort : Option ℕ
  /-- Bipartition side (`depth % 2 == 1`). -/
  side : Bool
  deriving DecidableEq

/-- Internal state of `bfsTreeProtocol`. -/
structure BFSState where
  /-- Current minimum seen vertex ID. -/
  bestID : ℕ
  /-- Current shortest distance to the vertex holding `bestID`. -/
  depth : ℕ
  /-- Local port along which `(bestID, depth)` was first achieved (`none` for self). -/
  parentPort : Option ℕ
  deriving DecidableEq

/-- Structured message broadcast in each round of `bfsTreeProtocol`. -/
structure BFSMsg where
  /-- Sender's current `bestID`. -/
  bestID : ℕ
  /-- Sender's current `depth`. -/
  depth : ℕ
  deriving DecidableEq

/-- Lexicographic strict improvement test for `(id₁, d₁) < (id₂, d₂)`. -/
@[expose] def bfsBetter (id₁ d₁ id₂ d₂ : ℕ) : Bool :=
  decide (id₁ < id₂ ∨ (id₁ = id₂ ∧ d₁ < d₂))

/-- Choose the best incoming BFS candidate among ports `0 .. d-1` strictly improving `s`. -/
@[expose] def bfsUpdate (s : BFSState) (d : ℕ) (incoming : Fin d → BFSMsg) : BFSState :=
  (List.finRange d).foldl
    (fun acc p ↦
      let m := incoming p
      if bfsBetter m.bestID (m.depth + 1) acc.bestID acc.depth then
        { bestID := m.bestID, depth := m.depth + 1, parentPort := some p.val }
      else acc)
    s

/-- Fold characterization of `bfsUpdate`. -/
theorem bfsUpdate_eq_foldl (s : BFSState) (d : ℕ) (incoming : Fin d → BFSMsg) :
    bfsUpdate s d incoming =
      (List.finRange d).foldl
        (fun acc p ↦
          let m := incoming p
          if bfsBetter m.bestID (m.depth + 1) acc.bestID acc.depth then
            { bestID := m.bestID, depth := m.depth + 1, parentPort := some p.val }
          else acc)
        s := rfl

/-- Unencoded synchronous `PortProtocol` for minimum-ID leader election and BFS construction. -/
@[expose] def bfsTreeRawProtocol : PortProtocol ℕ BFSState BFSMsg BFSTreeOutput where
  init _ uid := { bestID := uid, depth := 0, parentPort := none }
  send _ _ s _ := { bestID := s.bestID, depth := s.depth }
  recv _ d s incoming := bfsUpdate s d incoming
  output s :=
    { leaderID := s.bestID
      depth := s.depth
      parentPort := s.parentPort
      side := decide (s.depth % 2 = 1) }

private theorem bfsTreeRawProtocol_state_succ {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (r : ℕ) (u : V) :
    bfsTreeRawProtocol.state N uid (r + 1) u =
      bfsUpdate (bfsTreeRawProtocol.state N uid r u) (G.degree u) fun i ↦
        let w := (N.port u).symm i
        let sw := bfsTreeRawProtocol.state N uid r w.1
        { bestID := sw.bestID, depth := sw.depth } := rfl

/-- Encode `BFSMsg` with `bestID < U` and `depth ≤ D` into `Fin (2 ^ B)` when
`U * (D + 1) ≤ 2 ^ B`. -/
@[expose] def encodeBFSMsg (U D B : ℕ) (hfit : U * (D + 1) ≤ 2 ^ B) (m : BFSMsg) :
    Fin (2 ^ B) :=
  if hU : 0 < U then
    let a : Fin U := if h : m.bestID < U then ⟨m.bestID, h⟩ else ⟨0, hU⟩
    let b : Fin (D + 1) := if h : m.depth < D + 1 then ⟨m.depth, h⟩ else ⟨0, Nat.succ_pos D⟩
    Fin.castLE hfit (pairFin a b)
  else ⟨0, Nat.two_pow_pos B⟩

/-- Decode `Fin (2 ^ B)` back into `BFSMsg`. -/
@[expose] def decodeBFSMsg (U D B : ℕ) (x : Fin (2 ^ B)) : BFSMsg :=
  if h : x.val < U * (D + 1) then
    let p := unpairFin (Nat.succ_pos D) ⟨x.val, h⟩
    { bestID := p.1.val, depth := p.2.val }
  else { bestID := 0, depth := 0 }

/-- Bandwidth-bounded `B`-bit `CONGEST` protocol for leader election, BFS tree, and bipartition. -/
@[expose] def bfsTreeProtocol (U D B : ℕ) (hfit : U * (D + 1) ≤ 2 ^ B) :
    CongestProtocol B ℕ BFSState BFSTreeOutput :=
  encodeMsg (encodeBFSMsg U D B hfit) (decodeBFSMsg U D B) bfsTreeRawProtocol

private theorem bfsBetter_iff {a₁ d₁ a₂ d₂ : ℕ} :
    bfsBetter a₁ d₁ a₂ d₂ = true ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ d₁ < d₂) := by
  simp [bfsBetter]

private theorem bfsUpdate_spec_le (s : BFSState) (d : ℕ) (inc : Fin d → BFSMsg) :
    let s' := bfsUpdate s d inc
    (s'.bestID < s.bestID ∨ (s'.bestID = s.bestID ∧ s'.depth ≤ s.depth)) ∧
    (∀ p : Fin d, s'.bestID < (inc p).bestID ∨
      (s'.bestID = (inc p).bestID ∧ s'.depth ≤ (inc p).depth + 1)) ∧
    (s' = s ∨ ∃ p : Fin d,
      s' = { bestID := (inc p).bestID, depth := (inc p).depth + 1, parentPort := some p.val }) := by
  dsimp only [bfsUpdate]
  let stepFn : BFSState → Fin d → BFSState := fun acc p ↦
    if bfsBetter (inc p).bestID ((inc p).depth + 1) acc.bestID acc.depth then
      { bestID := (inc p).bestID, depth := (inc p).depth + 1, parentPort := some p.val }
    else acc
  suffices h : ∀ (l : List (Fin d)) (acc : BFSState),
      let res := l.foldl stepFn acc
      (res.bestID < acc.bestID ∨ (res.bestID = acc.bestID ∧ res.depth ≤ acc.depth)) ∧
      (∀ p ∈ l, res.bestID < (inc p).bestID ∨
        (res.bestID = (inc p).bestID ∧ res.depth ≤ (inc p).depth + 1)) ∧
      (res = acc ∨ ∃ p ∈ l,
        res = { bestID := (inc p).bestID, depth := (inc p).depth + 1, parentPort := some p.val }) by
    obtain ⟨h1, h2, h3⟩ := h (List.finRange d) s
    refine ⟨h1, fun p ↦ h2 p (List.mem_finRange p), ?_⟩
    rcases h3 with heq | ⟨p, -, heq⟩
    · exact Or.inl heq
    · exact Or.inr ⟨p, heq⟩
  intro l
  induction l with
  | nil =>
    intro acc
    exact ⟨Or.inr ⟨rfl, le_rfl⟩, (fun _ h ↦ nomatch h), Or.inl rfl⟩
  | cons q qs ih =>
    intro acc
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (stepFn acc q)
    have hstep_le : (stepFn acc q).bestID < acc.bestID ∨
        ((stepFn acc q).bestID = acc.bestID ∧ (stepFn acc q).depth ≤ acc.depth) := by
      dsimp only [stepFn]
      cases hlt : bfsBetter (inc q).bestID ((inc q).depth + 1) acc.bestID acc.depth
      · exact Or.inr ⟨rfl, le_rfl⟩
      · simp only [↓reduceIte]
        rw [bfsBetter_iff] at hlt
        rcases hlt with h | ⟨he, hd⟩
        · exact Or.inl h
        · exact Or.inr ⟨he, hd.le⟩
    have hstep_q : (stepFn acc q).bestID < (inc q).bestID ∨
        ((stepFn acc q).bestID = (inc q).bestID ∧ (stepFn acc q).depth ≤ (inc q).depth + 1) := by
      dsimp only [stepFn]
      cases hlt : bfsBetter (inc q).bestID ((inc q).depth + 1) acc.bestID acc.depth
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [bfsBetter, decide_eq_false_iff_not] at hlt
        push Not at hlt
        rcases lt_or_eq_of_le hlt.1 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hlt.2 h.symm⟩
      · exact Or.inr ⟨rfl, le_rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h1 | ⟨h1e, h1d⟩ <;> rcases hstep_le with h2 | ⟨h2e, h2d⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inl (h2e ▸ h1)
      · exact Or.inl (h1e ▸ h2)
      · exact Or.inr ⟨h1e.trans h2e, h1d.trans h2d⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hps
      · rcases h1 with h1 | ⟨h1e, h1d⟩ <;> rcases hstep_q with hq | ⟨hqe, hqd⟩
        · exact Or.inl (h1.trans hq)
        · exact Or.inl (hqe ▸ h1)
        · exact Or.inl (h1e ▸ hq)
        · exact Or.inr ⟨h1e.trans hqe, h1d.trans hqd⟩
      · exact h2 p hps
    · rcases h3 with heq | ⟨p, hp, heq⟩
      · cases hlt : bfsBetter (inc q).bestID ((inc q).depth + 1) acc.bestID acc.depth
        · have hs : stepFn acc q = acc := by
            dsimp only [stepFn]; simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          exact Or.inl (heq.trans hs)
        · have hs : stepFn acc q = {
              bestID := (inc q).bestID
              depth := (inc q).depth + 1
              parentPort := some q.val } := by
            dsimp only [stepFn]; simp only [hlt, ↓reduceIte]
          exact Or.inr ⟨q, List.mem_cons_self .., heq.trans hs⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, heq⟩

/-- Exact round-by-round invariant of `bfsTreeRawProtocol`: after `r` rounds, every vertex `u`
holds the minimum `uid w` over the closed `r`-ball around `u`, its exact distance to that vertex
(bounded by `r`), and a valid parent port whenever `depth > 0`. -/
theorem bfsTreeRawProtocol_state_spec {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {uid : V → ℕ} (huid : Function.Injective uid)
    (r : ℕ) (u : V) :
    let s := bfsTreeRawProtocol.state N uid r u
    (∃ w : V, G.edist w u ≤ r ∧ uid w = s.bestID ∧ G.dist w u = s.depth) ∧
    (∀ w : V, G.edist w u ≤ r → s.bestID ≤ uid w) ∧
    (s.depth ≤ r) ∧
    (s.depth = 0 → s.parentPort = none) ∧
    (0 < s.depth → ∃ p : Fin (G.degree u), s.parentPort = some p.val ∧
      let nb := ((N.port u).symm p).1
      (bfsTreeRawProtocol.state N uid r nb).bestID ≤ s.bestID ∧
      ((bfsTreeRawProtocol.state N uid r nb).bestID = s.bestID →
        (bfsTreeRawProtocol.state N uid r nb).depth < s.depth)) := by
  induction r generalizing u with
  | zero =>
    simp only [PortProtocol.state_zero, bfsTreeRawProtocol]
    refine ⟨⟨u, by simp, rfl, SimpleGraph.dist_self⟩, ?_, le_rfl, fun _ ↦ trivial, fun h ↦ by omega⟩
    intro w hw
    have h0 : G.edist w u = 0 := le_antisymm hw bot_le
    rw [SimpleGraph.edist_eq_zero_iff.1 h0]
  | succ r ih =>
    set prev := bfsTreeRawProtocol.state N uid r u with hprev_def
    set inc : Fin (G.degree u) → BFSMsg := fun i ↦
      let w := (N.port u).symm i
      let sw := bfsTreeRawProtocol.state N uid r w.1
      { bestID := sw.bestID, depth := sw.depth }
    set cur := bfsUpdate prev (G.degree u) inc with hcur_def
    have hcur_eq : bfsTreeRawProtocol.state N uid (r + 1) u = cur :=
      bfsTreeRawProtocol_state_succ N uid r u
    have hspec := bfsUpdate_spec_le prev (G.degree u) inc
    rw [← hcur_def] at hspec
    obtain ⟨hcur_prev, hcur_inc, hcur_cases⟩ := hspec
    obtain ⟨⟨w₀, hw₀_ed, hw₀_id, hw₀_d⟩, hprev_min, hprev_dr, hprev_p0, hprev_ppos⟩ := ih u
    rw [← hprev_def] at hw₀_id hw₀_d hprev_min hprev_dr hprev_p0 hprev_ppos
    have hmin_all : ∀ w : V, G.edist w u ≤ ↑(r + 1) → cur.bestID ≤ uid w := by
      intro w hw
      by_cases hwu : w = u
      · subst hwu
        have h1 : prev.bestID ≤ uid w := hprev_min w (by simp)
        rcases hcur_prev with h | ⟨he, -⟩ <;> omega
      · have hreach : G.Reachable w u := by
          rw [← SimpleGraph.edist_ne_top_iff_reachable]
          intro htop
          rw [htop] at hw
          exact absurd hw (by simp)
        obtain ⟨q, hq_len⟩ := hreach.exists_walk_length_eq_dist
        have hq_le : q.length ≤ r + 1 := by
          have : (G.dist w u : ℕ∞) ≤ ↑(r + 1) := by
            rwa [← hreach.coe_dist_eq_edist] at hw
          exact_mod_cast hq_len ▸ this
        have hrev_not_nil : ¬ q.reverse.Nil := fun hnil ↦ hwu hnil.eq.symm
        cases hrq : q.reverse with
        | nil => exact absurd (hrq ▸ Walk.Nil.nil) hrev_not_nil
        | @cons _ nb _ hadj tail =>
          have htail_len : tail.length ≤ r := by
            have h1 : q.reverse.length = q.length := Walk.length_reverse q
            rw [hrq, Walk.length_cons] at h1
            omega
          have hwed : G.edist w nb ≤ r := by
            have hle := SimpleGraph.edist_le tail.reverse
            rw [Walk.length_reverse] at hle
            exact hle.trans (by exact_mod_cast htail_len)
          let p : Fin (G.degree u) := N.port u ⟨nb, hadj⟩
          have hp_nb : ((N.port u).symm p).1 = nb := by simp [p]
          have hnb_min : (bfsTreeRawProtocol.state N uid r nb).bestID ≤ uid w :=
            (ih nb).2.1 w hwed
          have hcur_p := hcur_inc p
          have hinc_p : (inc p).bestID = (bfsTreeRawProtocol.state N uid r nb).bestID := by
            simp only [inc, hp_nb]
          rw [hinc_p] at hcur_p
          rcases hcur_p with h | ⟨he, -⟩ <;> omega
    have hw_ex : ∃ w : V, G.edist w u ≤ ↑(r + 1) ∧ uid w = cur.bestID ∧ G.dist w u = cur.depth := by
      rcases hcur_cases with heq | ⟨p, heq⟩
      · refine ⟨w₀, hw₀_ed.trans (by norm_cast; omega), by rw [heq, hw₀_id], ?_⟩
        rw [heq, hw₀_d]
      · set nb := ((N.port u).symm p).1
        have hnb_adj : G.Adj u nb := ((N.port u).symm p).2
        obtain ⟨⟨w₁, hw₁_ed, hw₁_id, hw₁_d⟩, -, -, -, -⟩ := ih nb
        have hwu_ed : G.edist w₁ u ≤ ↑(r + 1) := by
          calc G.edist w₁ u ≤ G.edist w₁ nb + G.edist nb u := SimpleGraph.edist_triangle
            _ ≤ ↑r + 1 :=
              add_le_add hw₁_ed (by rw [SimpleGraph.edist_eq_one_iff_adj.2 hnb_adj.symm])
            _ = ↑(r + 1) := by norm_cast
        have hcur_id : cur.bestID = uid w₁ := by
          have := congrArg BFSState.bestID heq
          exact this.trans hw₁_id.symm
        have hcur_dep : cur.depth = G.dist w₁ nb + 1 := by
          have := congrArg BFSState.depth heq
          exact this.trans (congrArg (· + 1) hw₁_d.symm)
        have hdist_le : G.dist w₁ u ≤ cur.depth := by
          rw [hcur_dep]
          have hreach : G.Reachable w₁ nb := by
            rw [← SimpleGraph.edist_ne_top_iff_reachable]
            intro htop; rw [htop] at hw₁_ed; exact absurd hw₁_ed (by simp)
          calc G.dist w₁ u ≤ G.dist w₁ nb + G.dist nb u := hreach.dist_triangle_left u
            _ = G.dist w₁ nb + 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.2 hnb_adj.symm]
        have hdist_ge : cur.depth ≤ G.dist w₁ u := by
          by_cases hwu : w₁ = u
          · have hself : prev.bestID ≤ uid w₁ := hprev_min w₁ (by rw [hwu]; simp)
            have hpeq : cur.bestID = prev.bestID := by
              rcases hcur_prev with h | ⟨he, -⟩ <;> omega
            have hw0_eq : w₀ = w₁ := huid (hw₀_id.trans (hpeq.symm.trans hcur_id))
            have hprev_d0 : prev.depth = 0 := by
              rw [← hw₀_d, hw0_eq, hwu, SimpleGraph.dist_self]
            rcases hcur_prev with h | ⟨-, hle⟩ <;> omega
          · have hreach : G.Reachable w₁ u := by
              rw [← SimpleGraph.edist_ne_top_iff_reachable]
              intro htop; rw [htop] at hwu_ed; exact absurd hwu_ed (by simp)
            obtain ⟨q, hq_len⟩ := hreach.exists_walk_length_eq_dist
            have hrev_not_nil : ¬ q.reverse.Nil := fun hnil ↦ hwu hnil.eq.symm
            cases hrq : q.reverse with
            | nil => exact absurd (hrq ▸ Walk.Nil.nil) hrev_not_nil
            | @cons _ nb' _ hadj' tail' =>
              have htail_len : tail'.length + 1 = G.dist w₁ u := by
                have h1 : q.reverse.length = q.length := Walk.length_reverse q
                rw [hrq, Walk.length_cons, hq_len] at h1
                exact h1
              have hdist_le_r1 : G.dist w₁ u ≤ r + 1 := by
                have : (G.dist w₁ u : ℕ∞) ≤ ↑(r + 1) := by
                  rwa [← hreach.coe_dist_eq_edist] at hwu_ed
                exact_mod_cast this
              have hwed' : G.edist w₁ nb' ≤ r := by
                have hle := SimpleGraph.edist_le tail'.reverse
                rw [Walk.length_reverse] at hle
                exact hle.trans (by exact_mod_cast (by omega : tail'.length ≤ r))
              let p' : Fin (G.degree u) := N.port u ⟨nb', hadj'⟩
              have hp'_nb : ((N.port u).symm p').1 = nb' := by simp [p']
              have hnb'_min := (ih nb').2.1 w₁ hwed'
              have hcur_p' := hcur_inc p'
              have hinc_p'id : (inc p').bestID = (bfsTreeRawProtocol.state N uid r nb').bestID := by
                simp only [inc, hp'_nb]
              have hinc_p'd : (inc p').depth = (bfsTreeRawProtocol.state N uid r nb').depth := by
                simp only [inc, hp'_nb]
              rw [hinc_p'id, hinc_p'd] at hcur_p'
              have heq_id : (bfsTreeRawProtocol.state N uid r nb').bestID = uid w₁ := by
                rcases hcur_p' with h | ⟨he, -⟩ <;> omega
              obtain ⟨⟨w₂, hw₂_ed, hw₂_id, hw₂_d⟩, -, -, -, -⟩ := ih nb'
              have hw₂_eq : w₂ = w₁ := huid (hw₂_id.trans heq_id)
              have hnb'_d_le : (bfsTreeRawProtocol.state N uid r nb').depth ≤ tail'.length := by
                rw [← hw₂_d, hw₂_eq]
                have := SimpleGraph.dist_le tail'.reverse
                rwa [Walk.length_reverse] at this
              rcases hcur_p' with h | ⟨-, hle⟩ <;> omega
        exact ⟨w₁, hwu_ed, hcur_id.symm, le_antisymm hdist_le hdist_ge⟩
    have hdep_le : cur.depth ≤ r + 1 := by
      rcases hcur_cases with heq | ⟨p, heq⟩
      · have := congrArg BFSState.depth heq; omega
      · have := congrArg BFSState.depth heq
        have hd := (ih ((N.port u).symm p).1).2.2.1
        dsimp only [inc] at this
        omega
    have hmono : ∀ v : V,
        let s_r := bfsTreeRawProtocol.state N uid r v
        let s_r1 := bfsTreeRawProtocol.state N uid (r + 1) v
        s_r1.bestID < s_r.bestID ∨ (s_r1.bestID = s_r.bestID ∧ s_r1.depth ≤ s_r.depth) := by
      intro v
      rw [bfsTreeRawProtocol_state_succ]
      exact (bfsUpdate_spec_le (bfsTreeRawProtocol.state N uid r v) (G.degree v) _).1
    rw [hcur_eq]
    refine ⟨hw_ex, hmin_all, hdep_le, ?_, ?_⟩
    · intro h0
      rcases hcur_cases with heq | ⟨p, heq⟩
      · have hd := congrArg BFSState.depth heq
        have hp := congrArg BFSState.parentPort heq
        rw [hp]
        exact hprev_p0 (hd ▸ h0)
      · have hd := congrArg BFSState.depth heq
        dsimp only at hd
        omega
    · intro hpos
      rcases hcur_cases with heq | ⟨p, heq⟩
      · have hd := congrArg BFSState.depth heq
        have hid := congrArg BFSState.bestID heq
        have hp_eq := congrArg BFSState.parentPort heq
        obtain ⟨p, hp, hnb_id, hnb_dep⟩ := hprev_ppos (hd ▸ hpos)
        refine ⟨p, hp_eq.trans hp, ?_, ?_⟩
        · have hm := hmono ((N.port u).symm p).1
          rcases hm with h | ⟨he, -⟩ <;> omega
        · intro heq'
          have hm := hmono ((N.port u).symm p).1
          rcases hm with h | ⟨he, hle⟩
          · omega
          · have hlt := hnb_dep (he.symm.trans (heq'.trans hid))
            omega
      · have hcur_id : cur.bestID =
            (bfsTreeRawProtocol.state N uid r ((N.port u).symm p).1).bestID := by
          simpa only [inc] using congrArg BFSState.bestID heq
        have hcur_d : cur.depth =
            (bfsTreeRawProtocol.state N uid r ((N.port u).symm p).1).depth + 1 := by
          simpa only [inc] using congrArg BFSState.depth heq
        refine ⟨p, congrArg BFSState.parentPort heq, ?_, ?_⟩
        · have hm := hmono ((N.port u).symm p).1
          rcases hm with h | ⟨he, -⟩ <;> omega
        · intro heq'
          have hm := hmono ((N.port u).symm p).1
          rcases hm with h | ⟨-, hle⟩ <;> omega

/-- Every message sent by `bfsTreeRawProtocol` in rounds `≤ D` fits in `encodeBFSMsg` when all
IDs are `< U`. -/
theorem bfsTreeProtocol_run_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {U D B : ℕ} (hfit : U * (D + 1) ≤ 2 ^ B)
    {uid : V → ℕ} (huid : Function.Injective uid) (hU : ∀ u, uid u < U)
    {r : ℕ} (hr : r ≤ D) (u : V) :
    (bfsTreeProtocol U D B hfit).run N uid r u = bfsTreeRawProtocol.run N uid r u := by
  suffices h : ∀ k ≤ D, ∀ v,
      (bfsTreeProtocol U D B hfit).state N uid k v = bfsTreeRawProtocol.state N uid k v by
    rw [PortProtocol.run, PortProtocol.run, h r hr u]
    rfl
  intro k hk
  induction k with
  | zero => intro v; rfl
  | succ k ih =>
    intro v
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    change bfsUpdate ((bfsTreeProtocol U D B hfit).state N uid k v) (G.degree v)
      (fun i ↦ decodeBFSMsg U D B (encodeBFSMsg U D B hfit
        (bfsTreeRawProtocol.send k (G.degree ((N.port v).symm i).1)
          ((bfsTreeProtocol U D B hfit).state N uid k ((N.port v).symm i).1)
          (N.port ((N.port v).symm i).1 ⟨v, ((N.port v).symm i).2.symm⟩)))) = _
    rw [ih (by omega) v]
    congr 1
    funext i
    rw [ih (by omega) ((N.port v).symm i).1]
    set nb := ((N.port v).symm i).1
    set m : BFSMsg := bfsTreeRawProtocol.send k (G.degree nb)
      (bfsTreeRawProtocol.state N uid k nb) (N.port nb ⟨v, ((N.port v).symm i).2.symm⟩)
    obtain ⟨⟨w, -, hw_id, -⟩, -, hdep, -, -⟩ := bfsTreeRawProtocol_state_spec N huid k nb
    have hm_id : m.bestID < U := by
      change (bfsTreeRawProtocol.state N uid k nb).bestID < U
      rw [← hw_id]
      exact hU w
    have hUpos : 0 < U := Nat.lt_of_le_of_lt (Nat.zero_le _) hm_id
    have hm_d : m.depth < D + 1 := by
      change (bfsTreeRawProtocol.state N uid k nb).depth < D + 1
      omega
    have hval_lt : (pairFin (⟨m.bestID, hm_id⟩ : Fin U) (⟨m.depth, hm_d⟩ : Fin (D + 1))).val <
        U * (D + 1) := (pairFin _ _).isLt
    simp only [encodeBFSMsg, decodeBFSMsg, hUpos, hm_id, hm_d, ↓reduceDIte, Fin.val_castLE, hval_lt]
    have hunp := unpairFin_pairFin (Nat.succ_pos D) (⟨m.bestID, hm_id⟩ : Fin U)
      (⟨m.depth, hm_d⟩ : Fin (D + 1))
    have heq : (⟨(pairFin (⟨m.bestID, hm_id⟩ : Fin U) (⟨m.depth, hm_d⟩ : Fin (D + 1))).val,
        hval_lt⟩ : Fin (U * (D + 1))) =
        pairFin (⟨m.bestID, hm_id⟩ : Fin U) (⟨m.depth, hm_d⟩ : Fin (D + 1)) := rfl
    rw [heq, hunp]

/-- After `D` rounds on a connected graph of diameter at most `D`, `bfsTreeProtocol` elects the
unique minimum-ID vertex `ℓ`, computes exact distances `G.dist ℓ u ≤ D`, valid parent pointers,
and (when `G` is bipartite) a valid 2-coloring `side`. -/
theorem bfsTreeProtocol_spec {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (hconn : G.Connected) {U D B : ℕ} (hfit : U * (D + 1) ≤ 2 ^ B)
    (hdiam : G.diam ≤ D) {uid : V → ℕ} (huid : Function.Injective uid) (hU : ∀ u, uid u < U) :
    ∃ ℓ : V,
      (∀ u : V, uid ℓ ≤ uid u) ∧
      (∀ u : V,
        let out := (bfsTreeProtocol U D B hfit).run N uid D u
        out.leaderID = uid ℓ ∧
        out.depth = G.dist ℓ u ∧
        out.depth ≤ D ∧
        (u = ℓ → out.parentPort = none) ∧
        (u ≠ ℓ → ∃ p : Fin (G.degree u), out.parentPort = some p.val ∧
          G.dist ℓ ((N.port u).symm p).1 + 1 = G.dist ℓ u)) ∧
      (G.IsBipartite → ∀ u v : V, G.Adj u v →
        ((bfsTreeProtocol U D B hfit).run N uid D u).side ≠
          ((bfsTreeProtocol U D B hfit).run N uid D v).side) := by
  classical
  let _ := Fintype.ofFinite V
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨ℓ, -, hℓ_min⟩ := Finset.exists_min_image Finset.univ uid Finset.univ_nonempty
  have hℓ_all : ∀ u : V, uid ℓ ≤ uid u := fun u ↦ hℓ_min u (Finset.mem_univ u)
  have hed_le : ∀ u v : V, G.edist u v ≤ D := by
    intro u v
    have hne : G.ediam ≠ ⊤ := (SimpleGraph.connected_iff_ediam_ne_top).1 hconn
    have hr : G.Reachable u v := hconn u v
    rw [← hr.coe_dist_eq_edist]
    exact_mod_cast (SimpleGraph.dist_le_diam hne).trans hdiam
  refine ⟨ℓ, hℓ_all, ?_, ?_⟩
  · intro u
    rw [bfsTreeProtocol_run_eq N hfit huid hU le_rfl u]
    obtain ⟨⟨w, -, hw_id, hw_d⟩, hmin, hdep_le, hp0, hppos⟩ :=
      bfsTreeRawProtocol_state_spec N huid D u
    have hid_eq : (bfsTreeRawProtocol.state N uid D u).bestID = uid ℓ :=
      le_antisymm (hmin ℓ (hed_le ℓ u)) (hw_id ▸ hℓ_all w)
    have hw_eq : w = ℓ := huid (hw_id.trans hid_eq)
    have hd_eq : (bfsTreeRawProtocol.state N uid D u).depth = G.dist ℓ u := by
      rw [← hw_d, hw_eq]
    refine ⟨hid_eq, hd_eq, hdep_le, ?_, ?_⟩
    · intro hu
      exact hp0 (by rw [hd_eq, hu, SimpleGraph.dist_self])
    · intro hne
      have hpos : 0 < (bfsTreeRawProtocol.state N uid D u).depth := by
        rw [hd_eq]
        exact hconn.pos_dist_of_ne (Ne.symm hne)
      obtain ⟨p, hp, hnb_id, hnb_dep⟩ := hppos hpos
      refine ⟨p, hp, ?_⟩
      set nb := ((N.port u).symm p).1
      obtain ⟨⟨w', -, hw'_id, hw'_d⟩, hmin', -, -, -⟩ :=
        bfsTreeRawProtocol_state_spec N huid D nb
      have hnb_id_eq : (bfsTreeRawProtocol.state N uid D nb).bestID = uid ℓ :=
        le_antisymm (hmin' ℓ (hed_le ℓ nb)) (hw'_id ▸ hℓ_all w')
      have hw'_eq : w' = ℓ := huid (hw'_id.trans hnb_id_eq)
      have hlt : G.dist ℓ nb < G.dist ℓ u := by
        have := hnb_dep (hnb_id_eq.trans hid_eq.symm)
        rw [← hw'_d, hw'_eq, hd_eq] at this
        exact this
      have htri : G.dist ℓ u ≤ G.dist ℓ nb + 1 := by
        calc G.dist ℓ u ≤ G.dist ℓ nb + G.dist nb u := hconn.dist_triangle
          _ = G.dist ℓ nb + 1 := by
            rw [SimpleGraph.dist_eq_one_iff_adj.2 ((N.port u).symm p).2.symm]
      omega
  · intro hbip u v hadj
    rw [bfsTreeProtocol_run_eq N hfit huid hU le_rfl u,
      bfsTreeProtocol_run_eq N hfit huid hU le_rfl v]
    obtain ⟨⟨wu, -, hwu_id, hwu_d⟩, hminu, -, -, -⟩ := bfsTreeRawProtocol_state_spec N huid D u
    obtain ⟨⟨wv, -, hwv_id, hwv_d⟩, hminv, -, -, -⟩ := bfsTreeRawProtocol_state_spec N huid D v
    have hwu_eq : wu = ℓ :=
      huid (hwu_id.trans (le_antisymm (hminu ℓ (hed_le ℓ u)) (hwu_id ▸ hℓ_all wu)))
    have hwv_eq : wv = ℓ :=
      huid (hwv_id.trans (le_antisymm (hminv ℓ (hed_le ℓ v)) (hwv_id ▸ hℓ_all wv)))
    change decide ((bfsTreeRawProtocol.state N uid D u).depth % 2 = 1) ≠
      decide ((bfsTreeRawProtocol.state N uid D v).depth % 2 = 1)
    rw [← hwu_d, ← hwv_d, hwu_eq, hwv_eq]
    have hpar := dist_parity_ne_of_adj hconn hbip ℓ hadj
    intro heq
    have hiff : G.dist ℓ u % 2 = 1 ↔ G.dist ℓ v % 2 = 1 := by
      simpa using congrArg (· = true) heq
    have hu2 : G.dist ℓ u % 2 < 2 := Nat.mod_lt _ two_pos
    have hv2 : G.dist ℓ v % 2 < 2 := Nat.mod_lt _ two_pos
    omega

/-! ### Tree Broadcast Protocol -/

/-- Local input to `treeBroadcastProtocol` over a rooted spanning tree. -/
structure TreeBroadcastInput (α : Type*) where
  /-- Local port toward the tree parent (`none` at the root). -/
  parentPort : Option ℕ
  /-- Value held initially (`some v` at the root, `none` elsewhere). -/
  initVal : Option α

/-- Broadcast a value of type `α` from the root down any rooted tree of height at most `H`. -/
@[expose] def treeBroadcastRawProtocol (α : Type*) :
    PortProtocol (TreeBroadcastInput α) (Option ℕ × Option α) (Option α) (Option α) where
  init _ x := (x.parentPort, x.initVal)
  send _ _ s _ := s.2
  recv _ d s incoming :=
    match s.2 with
    | some v => (s.1, some v)
    | none =>
      match s.1 with
      | none => s
      | some p => if hp : p < d then (s.1, incoming ⟨p, hp⟩) else s
  output s := s.2

private theorem treeBroadcastRawProtocol_state_succ {V α : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) (x : V → TreeBroadcastInput α) (r : ℕ) (u : V) :
    (treeBroadcastRawProtocol α).state N x (r + 1) u =
      let s := (treeBroadcastRawProtocol α).state N x r u
      match s.2 with
      | some v => (s.1, some v)
      | none =>
        match s.1 with
        | none => s
        | some p =>
          if hp : p < G.degree u then
            (s.1, ((treeBroadcastRawProtocol α).state N x r ((N.port u).symm ⟨p, hp⟩).1).2)
          else s := rfl

/-- After `H` rounds, every vertex at depth `≤ H` in a rooted tree holds the root's value. -/
theorem treeBroadcastRawProtocol_spec {V α : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {root : V} {depth : V → ℕ} {parentPort : V → Option ℕ}
    (hparent : ∀ u : V, u ≠ root → ∃ p : Fin (G.degree u),
      parentPort u = some p.val ∧ depth ((N.port u).symm p).1 + 1 = depth u)
    (hdepth_root : depth root = 0) (v₀ : α)
    (x : V → TreeBroadcastInput α)
    (hx_parent : ∀ u, (x u).parentPort = parentPort u)
    (hx_root : (x root).initVal = some v₀)
    (hx_other : ∀ u, u ≠ root → (x u).initVal = none)
    {H : ℕ} (u : V) (hu : depth u ≤ H) :
    (treeBroadcastRawProtocol α).run N x H u = some v₀ := by
  have hfst : ∀ r v, ((treeBroadcastRawProtocol α).state N x r v).1 = parentPort v := by
    intro r
    induction r with
    | zero => intro v; exact hx_parent v
    | succ r ih =>
      intro v
      rw [treeBroadcastRawProtocol_state_succ]
      dsimp only
      cases ((treeBroadcastRawProtocol α).state N x r v).2 with
      | some _ => exact ih v
      | none =>
        cases h1 : ((treeBroadcastRawProtocol α).state N x r v).1 with
        | none => exact ih v
        | some p =>
          by_cases hp : p < G.degree v
          · simp only [hp, ↓reduceDIte]; exact h1.symm.trans (ih v)
          · simp only [hp, ↓reduceDIte]; exact ih v
  have honly : ∀ t w val', ((treeBroadcastRawProtocol α).state N x t w).2 = some val' →
      val' = v₀ := by
    intro t
    induction t with
    | zero =>
      intro w val' hval'
      by_cases hwr : w = root
      · subst hwr
        change (x w).initVal = some val' at hval'
        rw [hx_root] at hval'
        exact (Option.some.inj hval').symm
      · change (x w).initVal = some val' at hval'
        rw [hx_other w hwr] at hval'
        exact nomatch hval'
    | succ t iht =>
      intro w val' hval'
      rw [treeBroadcastRawProtocol_state_succ] at hval'
      dsimp only at hval'
      cases hs2 : ((treeBroadcastRawProtocol α).state N x t w).2 with
      | some wv =>
        rw [hs2] at hval'
        exact iht w val' (hs2.trans hval')
      | none =>
        rw [hs2] at hval'
        cases hs1 : ((treeBroadcastRawProtocol α).state N x t w).1 with
        | none => rw [hs1] at hval'; dsimp only at hval'; rw [hs2] at hval'; exact nomatch hval'
        | some q =>
          rw [hs1] at hval'
          by_cases hq : q < G.degree w
          · simp only [hq, ↓reduceDIte] at hval'
            exact iht ((N.port w).symm ⟨q, hq⟩).1 val' hval'
          · simp only [hq, ↓reduceDIte] at hval'
            rw [hs2] at hval'
            exact nomatch hval'
  suffices h : ∀ r v, depth v ≤ r → ((treeBroadcastRawProtocol α).state N x r v).2 = some v₀ from
    h H u hu
  intro r
  induction r with
  | zero =>
    intro v hv
    by_cases hvr : v = root
    · subst hvr; exact hx_root
    · obtain ⟨p, -, hp⟩ := hparent v hvr
      omega
  | succ r ih =>
    intro v hv
    rw [treeBroadcastRawProtocol_state_succ]
    dsimp only
    by_cases hvr : depth v ≤ r
    · rw [ih v hvr]
    · have hv_ne : v ≠ root := fun h ↦ by rw [h, hdepth_root] at hvr; omega
      obtain ⟨p, hp, hdp⟩ := hparent v hv_ne
      cases hs2 : ((treeBroadcastRawProtocol α).state N x r v).2 with
      | some val =>
        exact congrArg some (honly r v val hs2)
      | none =>
        have hs1 : ((treeBroadcastRawProtocol α).state N x r v).1 = some p.val :=
          (hfst r v).trans hp
        rw [hs1]
        simp only [p.isLt, ↓reduceDIte]
        exact ih ((N.port v).symm p).1 (by omega)

/-- Bandwidth-bounded `B`-bit `CONGEST` tree broadcast protocol for values in `Fin M`
when `M + 1 ≤ 2 ^ B`. -/
@[expose] def treeBroadcastProtocol (M B : ℕ) (hfit : M + 1 ≤ 2 ^ B) :
    CongestProtocol B (TreeBroadcastInput (Fin M)) (Option ℕ × Option (Fin M)) (Option (Fin M)) :=
  encodeMsg
    (fun m ↦ Fin.castLE hfit (optionFin m))
    (fun x ↦ if hx : x.val < M + 1 then unoptionFin ⟨x.val, hx⟩ else none)
    (treeBroadcastRawProtocol (Fin M))

/-- `treeBroadcastProtocol` agrees identically with `treeBroadcastRawProtocol`. -/
theorem treeBroadcastProtocol_run {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {M B : ℕ} (hfit : M + 1 ≤ 2 ^ B)
    (x : V → TreeBroadcastInput (Fin M)) (r : ℕ) (u : V) :
    (treeBroadcastProtocol M B hfit).run N x r u =
      (treeBroadcastRawProtocol (Fin M)).run N x r u := by
  refine encodeMsg_run N _ _ (fun m ↦ ?_) _ x r u
  have hlt : (optionFin m).val < M + 1 := (optionFin m).isLt
  simp only [Fin.val_castLE, hlt, ↓reduceDIte]
  exact unoptionFin_optionFin m

/-! ### Pipelined `k`-Sum Convergecast Protocol -/

/-- Local input for pipelined `k`-sum aggregation over a rooted spanning tree of height `≤ H`. -/
structure PipelinedSumInput (k : ℕ) where
  /-- Depth of this vertex in the tree (`0` at the root, `≤ H`). -/
  depth : ℕ
  /-- Local port toward the tree parent (`none` at the root). -/
  parentPort : Option ℕ
  /-- Vector of `k` local nonnegative summands at this vertex. -/
  vals : Fin k → ℕ

/-- Internal state of `pipelinedSumRawProtocol`. -/
structure PipelinedSumState (k : ℕ) where
  /-- Tree depth of this vertex. -/
  depth : ℕ
  /-- Parent port (`none` at root). -/
  parentPort : Option ℕ
  /-- Accumulated subtree sums for each coordinate `i : Fin k`. -/
  acc : Fin k → ℕ

/-- Unencoded `(H + k)`-round pipelined `k`-sum convergecast protocol over a tree of height
`≤ H`. -/
@[expose] def pipelinedSumRawProtocol (H k : ℕ) :
    PortProtocol (PipelinedSumInput k) (PipelinedSumState k) (Option ℕ) (Fin k → ℕ) where
  init _ x := { depth := x.depth, parentPort := x.parentPort, acc := x.vals }
  send r _ s p :=
    if H - s.depth ≤ r then
      if h2 : r - (H - s.depth) < k then
        if s.parentPort = some p.val then some (s.acc ⟨r - (H - s.depth), h2⟩) else none
      else none
    else none
  recv r d s incoming :=
    if H - s.depth ≤ r + 1 then
      if h2 : r + 1 - (H - s.depth) < k then
        let idx : Fin k := ⟨r + 1 - (H - s.depth), h2⟩
        let added : ℕ := ∑ p : Fin d, (incoming p).getD 0
        { s with acc := Function.update s.acc idx (s.acc idx + added) }
      else s
    else s
  output s := s.acc

private theorem pipelinedSumRawProtocol_state_succ {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) (H k : ℕ) (x : V → PipelinedSumInput k)
    (r : ℕ) (u : V) :
    (pipelinedSumRawProtocol H k).state N x (r + 1) u =
      let s := (pipelinedSumRawProtocol H k).state N x r u
      if H - s.depth ≤ r + 1 then
        if h2 : r + 1 - (H - s.depth) < k then
          let idx : Fin k := ⟨r + 1 - (H - s.depth), h2⟩
          let added : ℕ := ∑ p : Fin (G.degree u),
            let w := (N.port u).symm p
            ((pipelinedSumRawProtocol H k).send r (G.degree w.1)
              ((pipelinedSumRawProtocol H k).state N x r w.1)
              (N.port w.1 ⟨u, w.2.symm⟩)).getD 0
          { s with acc := Function.update s.acc idx (s.acc idx + added) }
        else s
      else s := rfl

/-- Exact correctness and message-bound invariant of `pipelinedSumRawProtocol`: after `H + k`
rounds the root holds `∑ v : V, (x v).vals i` for every `i : Fin k`, and every intermediate
accumulator value is bounded by `∑ v : V, (x v).vals i`. -/
theorem pipelinedSumRawProtocol_spec {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    {H k : ℕ} {root : V} {depth : V → ℕ} {parentPort : V → Option ℕ}
    (hdepth_root : depth root = 0) (hparent_root : parentPort root = none)
    (hdepth_le : ∀ u : V, depth u ≤ H)
    (hparent : ∀ u : V, u ≠ root → ∃ p : Fin (G.degree u),
      parentPort u = some p.val ∧ depth ((N.port u).symm p).1 + 1 = depth u)
    (x : V → PipelinedSumInput k)
    (hx_depth : ∀ u, (x u).depth = depth u)
    (hx_parent : ∀ u, (x u).parentPort = parentPort u) :
    (∀ i : Fin k, (pipelinedSumRawProtocol H k).run N x (H + k) root i = ∑ v : V, (x v).vals i) ∧
    (∀ r u (i : Fin k),
      ((pipelinedSumRawProtocol H k).state N x r u).acc i ≤ ∑ v : V, (x v).vals i) := by
  classical
  have hinv : ∀ r u,
      ((pipelinedSumRawProtocol H k).state N x r u).depth = depth u ∧
      ((pipelinedSumRawProtocol H k).state N x r u).parentPort = parentPort u := by
    intro r
    induction r with
    | zero => intro u; exact ⟨hx_depth u, hx_parent u⟩
    | succ r ih =>
      intro u
      rw [pipelinedSumRawProtocol_state_succ]
      dsimp only
      split_ifs <;> exact ih u
  let par : V → V := fun u ↦
    match parentPort u with
    | none => u
    | some p => if hp : p < G.degree u then ((N.port u).symm ⟨p, hp⟩).1 else u
  have hpar_spec : ∀ u : V, u ≠ root →
      G.Adj u (par u) ∧ depth (par u) + 1 = depth u ∧
      ∀ h_adj : G.Adj u (par u), parentPort u = some (N.port u ⟨par u, h_adj⟩).val := by
    intro u hne
    obtain ⟨p, hp, hdp⟩ := hparent u hne
    have hpar_eq : par u = ((N.port u).symm p).1 := by simp [par, hp, p.isLt]
    refine ⟨hpar_eq ▸ ((N.port u).symm p).2, hpar_eq ▸ hdp, fun hadj ↦ ?_⟩
    have : N.port u ⟨par u, hadj⟩ = p := by
      apply (N.port u).symm.injective
      ext
      simp [hpar_eq]
    rw [this, hp]
  let children : V → Finset V := fun u ↦ Finset.univ.filter fun v ↦ v ≠ root ∧ par v = u
  let inSub : V → V → Prop := fun u v ↦ depth u ≤ depth v ∧ par^[depth v - depth u] v = u
  have hpar_dep : ∀ m w, m ≤ depth w → depth (par^[m] w) = depth w - m := by
    intro m
    induction m with
    | zero => intro w _; simp
    | succ m ihm =>
      intro w hm
      have hne : w ≠ root := fun h ↦ by rw [h, hdepth_root] at hm; omega
      obtain ⟨-, hdp, -⟩ := hpar_spec w hne
      rw [Function.iterate_succ_apply, ihm (par w) (by omega)]
      omega
  have hinSub_root : ∀ v : V, inSub root v := by
    intro v
    refine ⟨by omega, ?_⟩
    suffices h : ∀ d w, depth w = d → par^[d] w = root by
      simpa [hdepth_root] using h (depth v) v rfl
    intro d
    induction d with
    | zero =>
      intro w hw
      by_contra hne
      obtain ⟨-, hdp, -⟩ := hpar_spec w hne
      omega
    | succ d ih =>
      intro w hw
      have hne : w ≠ root := fun h ↦ by rw [h, hdepth_root] at hw; omega
      obtain ⟨-, hdp, -⟩ := hpar_spec w hne
      rw [Function.iterate_succ_apply]
      exact ih (par w) (by omega)
  have hinSub_decomp : ∀ u : V,
      (Finset.univ.filter (inSub u)) =
        insert u ((children u).biUnion fun c ↦ Finset.univ.filter (inSub c)) := by
    intro u
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_biUnion,
      children]
    constructor
    · rintro ⟨hle, hit⟩
      by_cases hdv : depth v = depth u
      · rw [hdv, Nat.sub_self, Function.iterate_zero_apply] at hit
        exact Or.inl hit
      · have hgt : depth u < depth v := lt_of_le_of_ne hle (Ne.symm hdv)
        have hstep : depth v - depth u = (depth v - (depth u + 1)) + 1 := by omega
        set c := par^[depth v - (depth u + 1)] v
        have hc_dep : depth c = depth u + 1 := by
          dsimp only [c]
          rw [hpar_dep _ v (by omega)]
          omega
        have hc_ne : c ≠ root := fun h ↦ by rw [h, hdepth_root] at hc_dep; omega
        have hc_par : par c = u := by
          rw [hstep, Function.iterate_succ_apply'] at hit
          exact hit
        exact Or.inr ⟨c, ⟨hc_ne, hc_par⟩, by omega, by rw [hc_dep]⟩
    · rintro (rfl | ⟨c, ⟨hc_ne, hc_par⟩, hc_le, hc_it⟩)
      · exact ⟨le_rfl, by simp⟩
      · obtain ⟨-, hc_dep, -⟩ := hpar_spec c hc_ne
        rw [hc_par] at hc_dep
        refine ⟨by omega, ?_⟩
        have hstep : depth v - depth u = (depth v - depth c) + 1 := by omega
        rw [hstep, Function.iterate_succ_apply', hc_it, hc_par]
  have hsub_sum : ∀ (i : Fin k) (u : V),
      (∑ v ∈ Finset.univ.filter (inSub u), (x v).vals i) =
        (x u).vals i + ∑ c ∈ children u, ∑ v ∈ Finset.univ.filter (inSub c), (x v).vals i := by
    intro i u
    rw [hinSub_decomp u, Finset.sum_insert]
    · congr 1
      rw [Finset.sum_biUnion]
      intro c₁ hc₁ c₂ hc₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      dsimp only [children] at hc₁ hc₂
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        at hc₁ hc₂ hv₁ hv₂
      obtain ⟨-, hdp₁, -⟩ := hpar_spec c₁ hc₁.1
      obtain ⟨-, hdp₂, -⟩ := hpar_spec c₂ hc₂.1
      rw [hc₁.2] at hdp₁
      rw [hc₂.2] at hdp₂
      have hdeq : depth c₁ = depth c₂ := by omega
      dsimp only [inSub] at hv₁ hv₂
      rw [hdeq] at hv₁
      exact hne (hv₁.2.symm.trans hv₂.2)
    · intro hmem
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, children] at hmem
      obtain ⟨c, ⟨hc_ne, hc_par⟩, hc_le, -⟩ := hmem
      obtain ⟨-, hdp, -⟩ := hpar_spec c hc_ne
      rw [hc_par] at hdp
      omega
  have hacc_lt : ∀ (i : Fin k) r u, r < H - depth u + i.val →
      ((pipelinedSumRawProtocol H k).state N x r u).acc i = (x u).vals i := by
    intro i r
    induction r with
    | zero => intro u _; rfl
    | succ r ih =>
      intro u hr
      rw [pipelinedSumRawProtocol_state_succ]
      dsimp only
      rw [(hinv r u).1]
      split_ifs with h1 h2
      · dsimp only
        have hne : (⟨r + 1 - (H - depth u), h2⟩ : Fin k) ≠ i := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [Function.update_of_ne hne.symm]
        exact ih u (by omega)
      · exact ih u (by omega)
      · exact ih u (by omega)
  have hacc_ge : ∀ (i : Fin k) d, d ≤ H → ∀ u, depth u = H - d → ∀ r, d + i.val ≤ r →
      ((pipelinedSumRawProtocol H k).state N x r u).acc i =
        ∑ v ∈ Finset.univ.filter (inSub u), (x v).vals i := by
    intro i d
    induction d with
    | zero =>
      intro _ u hu r hr
      have hno_child : children u = ∅ := by
        ext c
        simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hc_ne hpar
        obtain ⟨-, hdp, -⟩ := hpar_spec c hc_ne
        rw [hpar] at hdp
        have hcle := hdepth_le c
        omega
      have hstay : ∀ t, ((pipelinedSumRawProtocol H k).state N x t u).acc i = (x u).vals i := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          rw [pipelinedSumRawProtocol_state_succ]
          dsimp only
          rw [(hinv t u).1]
          split_ifs with h1 h2
          · dsimp only
            by_cases hi : (⟨t + 1 - (H - depth u), h2⟩ : Fin k) = i
            · rw [hi, Function.update_self, iht]
              have hzero : ∀ p : Fin (G.degree u),
                  (pipelinedSumRawProtocol H k).send t (G.degree ((N.port u).symm p).1)
                    ((pipelinedSumRawProtocol H k).state N x t ((N.port u).symm p).1)
                    (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩) = none := by
                intro p
                set w := ((N.port u).symm p).1
                change (if H - ((pipelinedSumRawProtocol H k).state N x t w).depth ≤ t then
                  if h2' : t - (H - ((pipelinedSumRawProtocol H k).state N x t w).depth) < k then
                    if ((pipelinedSumRawProtocol H k).state N x t w).parentPort =
                        some (N.port w ⟨u, ((N.port u).symm p).2.symm⟩).val then _ else none
                  else none else none) = none
                rw [(hinv t w).1, (hinv t w).2]
                split_ifs with ha hb hc
                · exfalso
                  have hw_ne : w ≠ root := fun hw ↦ by
                    have hpr : parentPort w = none := hw ▸ hparent_root
                    rw [hpr] at hc
                    exact nomatch hc
                  obtain ⟨hadjw, -, hpw⟩ := hpar_spec w hw_ne
                  have hpeq : N.port w ⟨u, ((N.port u).symm p).2.symm⟩ =
                      N.port w ⟨par w, hadjw⟩ := by
                    ext
                    rw [hpw hadjw] at hc
                    exact (Option.some.inj hc).symm
                  have hu_par : u = par w := congrArg Subtype.val ((N.port w).injective hpeq)
                  have hw_child : w ∈ children u :=
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, hw_ne, hu_par.symm⟩
                  rw [hno_child] at hw_child
                  exact Finset.notMem_empty w hw_child
                · rfl
                · rfl
                · rfl
              simp [hzero]
            · rw [Function.update_of_ne (Ne.symm hi), iht]
          · exact iht
          · exact iht
      rw [hstay r, hsub_sum i u, hno_child, Finset.sum_empty, add_zero]
    | succ d ihd =>
      intro hd u hu r hr
      have hbase : ((pipelinedSumRawProtocol H k).state N x (d + 1 + i.val) u).acc i =
          ∑ v ∈ Finset.univ.filter (inSub u), (x v).vals i := by
        rw [show d + 1 + i.val = (d + i.val) + 1 by omega, pipelinedSumRawProtocol_state_succ]
        dsimp only
        rw [(hinv (d + i.val) u).1]
        have h1 : H - depth u ≤ d + i.val + 1 := by omega
        have h2 : d + i.val + 1 - (H - depth u) < k := by omega
        simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        have hidx : (⟨d + i.val + 1 - (H - depth u), h2⟩ : Fin k) = i := by
          ext; dsimp; omega
        rw [hidx, Function.update_self, hacc_lt i (d + i.val) u (by omega), hsub_sum i u]
        congr 1
        have hmsg_eq : ∀ p : Fin (G.degree u),
            ((pipelinedSumRawProtocol H k).send (d + i.val) (G.degree ((N.port u).symm p).1)
              ((pipelinedSumRawProtocol H k).state N x (d + i.val) ((N.port u).symm p).1)
              (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)).getD 0 =
            if ((N.port u).symm p).1 ∈ children u then
              ∑ v ∈ Finset.univ.filter (inSub ((N.port u).symm p).1), (x v).vals i
            else 0 := by
          intro p
          set w := ((N.port u).symm p).1
          set sw := (pipelinedSumRawProtocol H k).state N x (d + i.val) w
          change (if H - sw.depth ≤ d + i.val then
            if h2' : d + i.val - (H - sw.depth) < k then
              if sw.parentPort =
                  some (N.port w ⟨u, ((N.port u).symm p).2.symm⟩).val then
                some (sw.acc ⟨d + i.val - (H - sw.depth), h2'⟩)
              else none
            else none else none).getD 0 =
              if w ∈ children u then ∑ v ∈ Finset.univ.filter (inSub w), (x v).vals i else 0
          have hsw_d : sw.depth = depth w := (hinv (d + i.val) w).1
          have hsw_p : sw.parentPort = parentPort w := (hinv (d + i.val) w).2
          rw [hsw_d, hsw_p]
          by_cases hwc : w ∈ children u
          · simp only [hwc, ↓reduceIte]
            have hw_ne : w ≠ root := (Finset.mem_filter.1 hwc).2.1
            have hw_par : par w = u := (Finset.mem_filter.1 hwc).2.2
            obtain ⟨hadjw, hdp, hpw⟩ := hpar_spec w hw_ne
            rw [hw_par] at hdp
            have hdw : depth w = H - d := by omega
            have ha : H - depth w ≤ d + i.val := by omega
            have hb : d + i.val - (H - depth w) < k := by omega
            have hpeq : (N.port w ⟨u, ((N.port u).symm p).2.symm⟩).val =
                (N.port w ⟨par w, hadjw⟩).val := by
              congr 1; apply congrArg (N.port w); ext; exact hw_par.symm
            rw [hpw hadjw, hpeq]
            simp only [ha, hb, ↓reduceIte, ↓reduceDIte, Option.getD_some]
            have hidx' : (⟨d + i.val - (H - depth w), hb⟩ : Fin k) = i := by
              ext; dsimp; omega
            rw [hidx']
            exact ihd (by omega) w hdw (d + i.val) le_rfl
          · simp only [hwc, ↓reduceIte]
            split_ifs with ha hb hc
            · exfalso
              have hw_ne : w ≠ root := fun hw ↦ by
                have hpr : parentPort w = none := hw ▸ hparent_root
                rw [hpr] at hc
                exact nomatch hc
              obtain ⟨hadjw, -, hpw⟩ := hpar_spec w hw_ne
              have hpeq : N.port w ⟨u, ((N.port u).symm p).2.symm⟩ =
                  N.port w ⟨par w, hadjw⟩ := by
                ext; rw [hpw hadjw] at hc; exact (Option.some.inj hc).symm
              have hu_par : u = par w := congrArg Subtype.val ((N.port w).injective hpeq)
              exact hwc (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw_ne, hu_par.symm⟩)
            · rfl
            · rfl
            · rfl
        simp_rw [hmsg_eq, ← Finset.sum_filter]
        symm
        refine Finset.sum_bij
          (fun c hc ↦ N.port u ⟨c, by
            have hc' := (Finset.mem_filter.1 hc).2
            have hadj := (hpar_spec c hc'.1).1
            rw [hc'.2] at hadj
            exact hadj.symm⟩)
          ?_ ?_ ?_ ?_
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa using hc
        · intro c₁ hc₁ c₂ hc₂ heq
          exact congrArg Subtype.val ((N.port u).injective heq)
        · intro p hp
          have hp' : ((N.port u).symm p).1 ∈ children u := (Finset.mem_filter.1 hp).2
          refine ⟨((N.port u).symm p).1, hp', ?_⟩
          apply (N.port u).symm.injective
          ext
          simp
        · intro c hc
          simp
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
      clear hr
      induction m with
      | zero => simpa using hbase
      | succ m ihm =>
        rw [← Nat.add_assoc, pipelinedSumRawProtocol_state_succ]
        dsimp only
        rw [(hinv _ u).1]
        split_ifs with h1 h2
        · dsimp only
          have hne : (⟨d + 1 + i.val + m + 1 - (H - depth u), h2⟩ : Fin k) ≠ i := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_of_ne hne.symm]
          exact ihm
        · exact ihm
        · exact ihm
  refine ⟨fun i ↦ ?_, fun r u i ↦ ?_⟩
  · have hroot := hacc_ge i H le_rfl root (by simp [hdepth_root]) (H + k) (by omega)
    have hfilt : Finset.univ.filter (inSub root) = Finset.univ := by
      ext v; simp [hinSub_root v]
    simpa [PortProtocol.run, pipelinedSumRawProtocol, hfilt] using hroot
  · by_cases hr : r < H - depth u + i.val
    · rw [hacc_lt i r u hr]
      exact Finset.single_le_sum (f := fun v ↦ (x v).vals i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
    · have hle : H - depth u + i.val ≤ r := by omega
      have hdu : depth u = H - (H - depth u) := by have := hdepth_le u; omega
      rw [hacc_ge i (H - depth u) (Nat.sub_le H _) u hdu r hle]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Bandwidth-bounded `B`-bit `CONGEST` pipelined `k`-sum protocol when all sums are `≤ M`
and `M + 2 ≤ 2 ^ B`. -/
@[expose] def pipelinedSumProtocol (H k M B : ℕ) (hfit : M + 2 ≤ 2 ^ B) :
    CongestProtocol B (PipelinedSumInput k) (PipelinedSumState k) (Fin k → ℕ) :=
  encodeMsg
    (fun m ↦
      match m with
      | none => ⟨0, Nat.two_pow_pos B⟩
      | some v =>
        if hv : v ≤ M then ⟨v + 1, by omega⟩ else ⟨0, Nat.two_pow_pos B⟩)
    (fun x ↦ if x.val = 0 then none else some (x.val - 1))
    (pipelinedSumRawProtocol H k)

/-- `pipelinedSumProtocol` agrees identically with `pipelinedSumRawProtocol` whenever every
coordinate sum over the tree is at most `M`. -/
theorem pipelinedSumProtocol_spec {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    {H k M B : ℕ} (hfit : M + 2 ≤ 2 ^ B)
    {root : V} {depth : V → ℕ} {parentPort : V → Option ℕ}
    (hdepth_root : depth root = 0) (hparent_root : parentPort root = none)
    (hdepth_le : ∀ u : V, depth u ≤ H)
    (hparent : ∀ u : V, u ≠ root → ∃ p : Fin (G.degree u),
      parentPort u = some p.val ∧ depth ((N.port u).symm p).1 + 1 = depth u)
    (x : V → PipelinedSumInput k)
    (hx_depth : ∀ u, (x u).depth = depth u)
    (hx_parent : ∀ u, (x u).parentPort = parentPort u)
    (hbound : ∀ i : Fin k, ∑ v : V, (x v).vals i ≤ M) (i : Fin k) :
    (pipelinedSumProtocol H k M B hfit).run N x (H + k) root i = ∑ v : V, (x v).vals i := by
  have hspec := pipelinedSumRawProtocol_spec N hdepth_root hparent_root hdepth_le hparent x
    hx_depth hx_parent
  have hst : ∀ r u, (pipelinedSumProtocol H k M B hfit).state N x r u =
      (pipelinedSumRawProtocol H k).state N x r u := by
    intro r
    induction r with
    | zero => intro u; rfl
    | succ r ih =>
      intro u
      rw [PortProtocol.state_succ, PortProtocol.state_succ]
      change (pipelinedSumRawProtocol H k).recv r (G.degree u)
        ((pipelinedSumProtocol H k M B hfit).state N x r u)
        (fun p ↦
          let m := (pipelinedSumRawProtocol H k).send r (G.degree ((N.port u).symm p).1)
            ((pipelinedSumProtocol H k M B hfit).state N x r ((N.port u).symm p).1)
            (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)
          let enc := match m with
            | none => (⟨0, Nat.two_pow_pos B⟩ : Fin (2 ^ B))
            | some v => if hv : v ≤ M then ⟨v + 1, by omega⟩ else ⟨0, Nat.two_pow_pos B⟩
          if enc.val = 0 then none else some (enc.val - 1)) = _
      rw [ih u]
      congr 1
      funext p
      rw [ih ((N.port u).symm p).1]
      set w := ((N.port u).symm p).1
      set m := (pipelinedSumRawProtocol H k).send r (G.degree w)
        ((pipelinedSumRawProtocol H k).state N x r w)
        (N.port w ⟨u, ((N.port u).symm p).2.symm⟩)
      have hm_le : ∀ v, m = some v → v ≤ M := by
        intro v hv
        dsimp only [m, pipelinedSumRawProtocol] at hv
        split_ifs at hv with h1 h2 h3
        · have hv_eq := Option.some.inj hv
          rw [← hv_eq]
          exact (hspec.2 r w _).trans (hbound _)
      cases hm : m with
      | none => simp
      | some v =>
        have hvM : v ≤ M := hm_le v hm
        simp [hvM]
  rw [PortProtocol.run, hst (H + k) root]
  exact hspec.1 i

end Papers.arxiv_2011_10014
