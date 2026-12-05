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

public import Papers.arxiv_2011_10014.KonigBfs
public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.Primitives

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2011_10014.MatchingHelpers

/-!
# Diameter-Linear Approximate Minimum Vertex Cover from Short-Augmenting-Path-Free Matchings

Formalizes Lemma 3.1 (`lemma:diameter1`) of Salwa Faour and Fabian Kuhn,
*Approximate Bipartite Vertex Cover in the CONGEST Model* (`arXiv:2011.10014`), together with
the `portCarry` context-carrying combinator for `CongestProtocol`.

## Main definitions

* `Papers.arxiv_2011_10014.portCarry`: carries read-only per-node context alongside any
  `PortProtocol` with zero bandwidth overhead.
* `Papers.arxiv_2011_10014.layeredKonigRaw`, `layeredKonigProtocol`: `2k'`-round 1-bit CONGEST
  layered alternating BFS on a subgraph `G'` given a bipartition and matching `M`.
* `Papers.arxiv_2011_10014.diameterApproxProtocol`: deterministic `O(D + k)`-round `O(log n)`-bit
  CONGEST protocol implementing Lemma 3.1.

## Main results

* `Papers.arxiv_2011_10014.lemma_diameter1`: Lemma 3.1 (`lemma:diameter1`) — given a bipartite
  graph `G` of diameter `D`, a subgraph `G'`, and a matching `M` of `G'` with no augmenting path
  of length at most `2k - 1` (`k ≥ 1`), computes a `(1 + 1/k)`-approximate minimum vertex cover
  of `G'` in `3 * (D + k)` deterministic CONGEST rounds with `O(log n)`-bit messages.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Generic Context-Carrying Combinator for `PortProtocol` -/

/-- Run `P` while carrying an immutable per-node context `C` across rounds with zero message
overhead. -/
@[expose] def portCarry {C I S M O : Type*} (P : PortProtocol I S M O) :
    PortProtocol (C × I) (C × S) M (C × O) where
  init d ci := (ci.1, P.init d ci.2)
  send r d cs p := P.send r d cs.2 p
  recv r d cs inc := (cs.1, P.recv r d cs.2 inc)
  output cs := (cs.1, P.output cs.2)

/-- Round-by-round state characterization of `portCarry`. -/
theorem portCarry_state {V C I S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (P : PortProtocol I S M O) (x : V → C × I) (r : ℕ) (u : V) :
    (portCarry P).state N x r u = ((x u).1, P.state N (fun v ↦ (x v).2) r u) := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    change (((portCarry P).state N x r u).1,
      P.recv r (G.degree u) ((portCarry P).state N x r u).2
        (fun i ↦ P.send r (G.degree ((N.port u).symm i).1)
          ((portCarry P).state N x r ((N.port u).symm i).1).2
          (N.port ((N.port u).symm i).1 ⟨u, ((N.port u).symm i).2.symm⟩))) = _
    rw [ih u]
    dsimp only
    congr 2
    funext i
    rw [ih ((N.port u).symm i).1]

/-- Output characterization of `portCarry`. -/
theorem portCarry_run {V C I S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (P : PortProtocol I S M O) (x : V → C × I) (r : ℕ) (u : V) :
    (portCarry P).run N x r u = ((x u).1, P.run N (fun v ↦ (x v).2) r u) := by
  rw [PortProtocol.run, portCarry_state]
  rfl

/-! ### Layered Alternating BFS on a Subgraph `G'` -/

/-- Local input to layered alternating BFS on a subgraph `G'` of `G`. -/
structure LayeredKonigInput where
  /-- Whether this vertex belongs to `V'`. -/
  inV' : Bool
  /-- Whether the edge on local port `p` belongs to `E'`. -/
  edgeInE' : ℕ → Bool
  /-- Bipartition side (`false` for `A`, `true` for `B`). -/
  side : Bool
  /-- Local port of the matching edge in `M`, or `none` if unmatched. -/
  matchedPort : Option ℕ

/-- Local state of layered alternating BFS on `G'`. -/
structure LayeredKonigState where
  /-- Read-only local subgraph, bipartition, and matching input. -/
  inp : LayeredKonigInput
  /-- First round `r` at which this vertex was reached from `A'_0`, or `none` if unreached. -/
  layer : Option ℕ

/-- 1-bit layered alternating BFS on `G'` starting from unmatched `A'`-vertices (`layer = some 0`).
In even rounds `r`, `A'`-vertices at layer `r` send `true` along unmatched `E'`-edges; in odd
rounds `r`, `B'`-vertices at layer `r` send `true` along their matching edge. -/
@[expose] def layeredKonigRaw :
    PortProtocol LayeredKonigInput LayeredKonigState Bool (Option ℕ) where
  init _ x :=
    { inp := x
      layer := if x.inV' && !x.side && x.matchedPort.isNone then some 0 else none }
  send r _ s p :=
    if s.inp.inV' && s.inp.edgeInE' p.val && (s.layer == some r) then
      if r % 2 = 0 then !s.inp.side && (s.inp.matchedPort != some p.val)
      else s.inp.side && (s.inp.matchedPort == some p.val)
    else false
  recv r deg s incoming :=
    if s.inp.inV' && s.layer.isNone && (s.inp.side == decide (r % 2 = 0)) &&
        (List.finRange deg).any (fun p ↦ s.inp.edgeInE' p.val && incoming p) then
      { s with layer := some (r + 1) }
    else s
  output s := s.layer

/-- 1-bit `CongestProtocol` version of `layeredKonigRaw`. -/
@[expose] def layeredKonigProtocol :
    CongestProtocol 1 LayeredKonigInput LayeredKonigState (Option ℕ) :=
  encodeMsg
    (fun b ↦ if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)
    (fun x ↦ x.val == 1)
    layeredKonigRaw

private theorem layeredKonigProtocol_run {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LayeredKonigInput) (r : ℕ) (u : V) :
    layeredKonigProtocol.run N x r u = layeredKonigRaw.run N x r u :=
  encodeMsg_run N _ _ (fun b ↦ by cases b <;> decide) layeredKonigRaw x r u

private theorem layeredKonigRaw_inp {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LayeredKonigInput) (r : ℕ) (u : V) :
    (layeredKonigRaw.state N x r u).inp = x u := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [PortProtocol.state_succ]
    change (if _ then { (layeredKonigRaw.state N x r u) with layer := some (r + 1) } else
      layeredKonigRaw.state N x r u).inp = x u
    split_ifs <;> exact ih

private theorem layeredKonigRaw_layer_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LayeredKonigInput) (r : ℕ) (u : V) :
    ∀ t, (layeredKonigRaw.state N x r u).layer = some t → t ≤ r := by
  induction r with
  | zero =>
    intro t ht
    change (if (x u).inV' && !(x u).side && (x u).matchedPort.isNone then some 0 else none) =
      some t at ht
    split_ifs at ht
    have := Option.some.inj ht; omega
  | succ r ih =>
    intro t ht
    rw [PortProtocol.state_succ] at ht
    change (if _ then { (layeredKonigRaw.state N x r u) with layer := some (r + 1) } else
      layeredKonigRaw.state N x r u).layer = some t at ht
    split_ifs at ht
    · have := Option.some.inj ht; omega
    · exact (ih t ht).trans (Nat.le_succ r)

private theorem layeredKonigRaw_layer_persist {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LayeredKonigInput) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    (u : V) {t : ℕ} (ht : (layeredKonigRaw.state N x r₁ u).layer = some t) :
    (layeredKonigRaw.state N x r₂ u).layer = some t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact ht
  | succ k ih =>
    rw [← Nat.add_assoc, PortProtocol.state_succ]
    change (if _ then _ else (layeredKonigRaw.state N x (r₁ + k) u)).layer = some t
    have hnone : ((layeredKonigRaw.state N x (r₁ + k) u).layer).isNone = false := by
      rw [ih]; rfl
    simp only [hnone, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ih

private theorem layeredKonigRaw_layer_eq_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LayeredKonigInput) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    (u : V) {t : ℕ} (ht : t ≤ r₁) :
    (layeredKonigRaw.state N x r₂ u).layer = some t ↔
      (layeredKonigRaw.state N x r₁ u).layer = some t := by
  constructor
  · intro h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction k with
    | zero => exact h2
    | succ k ih =>
      rw [← Nat.add_assoc, PortProtocol.state_succ] at h2
      change (if _ then { (layeredKonigRaw.state N x (r₁ + k) u) with layer := some (r₁ + k + 1) }
        else layeredKonigRaw.state N x (r₁ + k) u).layer = some t at h2
      split_ifs at h2
      · exfalso; have := Option.some.inj h2; omega
      · exact ih h2
  · exact layeredKonigRaw_layer_persist N x hle u

/-- Validity predicate linking a `LayeredKonigInput` vector to a subgraph `G'`, a bipartition
`side`, and a matching `M` of `G'.spanningCoe`. -/
private def ValidLayeredInput {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (G' : G.Subgraph) (side : V → Bool) (M : G'.spanningCoe.Subgraph)
    (x : V → LayeredKonigInput) : Prop :=
  M.IsMatching ∧
  (∀ u v, G'.Adj u v → side u ≠ side v) ∧
  (∀ u, (x u).inV' = true ↔ u ∈ G'.verts) ∧
  (∀ u (p : Fin (G.degree u)), (x u).edgeInE' p.val = true ↔ G'.Adj u ((N.port u).symm p).1) ∧
  (∀ u, (x u).side = side u) ∧
  (∀ u, (x u).matchedPort = none ↔ u ∉ M.verts) ∧
  (∀ u q, (x u).matchedPort = some q →
    ∃ hq : q < G.degree u, M.Adj u ((N.port u).symm ⟨q, hq⟩).1)

private theorem validLayeredInput_adj_iff_port {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {N : PortNumbering G} {G' : G.Subgraph} {side : V → Bool} {M : G'.spanningCoe.Subgraph}
    {x : V → LayeredKonigInput} (hv : ValidLayeredInput N G' side M x)
    {u : V} (p : Fin (G.degree u)) :
    (x u).matchedPort = some p.val ↔ M.Adj u ((N.port u).symm p).1 := by
  obtain ⟨hM, -, -, -, -, hnone, hsome⟩ := hv
  constructor
  · intro hp
    obtain ⟨hq, hadj⟩ := hsome u p.val hp
    have hpeq : (⟨p.val, hq⟩ : Fin (G.degree u)) = p := Fin.ext rfl
    rwa [hpeq] at hadj
  · intro hadj
    have hu_mem : u ∈ M.verts := M.edge_vert hadj
    cases hmp : (x u).matchedPort with
    | none => exact absurd ((hnone u).1 hmp) (not_not.2 hu_mem)
    | some q =>
      obtain ⟨hq, hadjq⟩ := hsome u q hmp
      obtain ⟨w, hw_adj, hw_uniq⟩ := hM hu_mem
      have h1 : ((N.port u).symm p).1 = w := hw_uniq _ hadj
      have h2 : ((N.port u).symm ⟨q, hq⟩).1 = w := hw_uniq _ hadjq
      have hsub : (N.port u).symm ⟨q, hq⟩ = (N.port u).symm p := Subtype.ext (h2.trans h1.symm)
      have hfin : (⟨q, hq⟩ : Fin (G.degree u)) = p := (N.port u).symm.injective hsub
      exact congrArg some (congrArg Fin.val hfin)

private theorem walk_getVert_concat_le {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) {i : ℕ} (hi : i ≤ p.length) :
    (p.concat h).getVert i = p.getVert i := by
  induction p generalizing i with
  | nil =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0; rfl
  | @cons a b c hab tail ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih h (Nat.le_of_succ_le_succ hi)

private theorem layeredKonigRaw_sound {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {G' : G.Subgraph} {side : V → Bool} {M : G'.spanningCoe.Subgraph}
    {x : V → LayeredKonigInput} (hv : ValidLayeredInput N G' side M x) :
    ∀ r u, (layeredKonigRaw.state N x r u).layer = some r →
      u ∈ G'.verts ∧ (side u = true ↔ r % 2 = 1) ∧
      ∃ (u0 : V) (q : G'.spanningCoe.Walk u0 u),
        q.length = r ∧ u0 ∈ G'.verts ∧ side u0 = false ∧ u0 ∉ M.verts ∧
        (∀ i ≤ q.length, side (q.getVert i) = true ↔ i % 2 = 1) ∧
        (∀ i < q.length, M.Adj (q.getVert i) (q.getVert (i + 1)) ↔ i % 2 = 1) := by
  obtain ⟨hM, hbip, hinV, hedg, hside, hnone, hsome⟩ := hv
  have hval : ValidLayeredInput N G' side M x := ⟨hM, hbip, hinV, hedg, hside, hnone, hsome⟩
  intro r
  induction r with
  | zero =>
    intro u hu
    change (if (x u).inV' && !(x u).side && (x u).matchedPort.isNone then some 0 else none) =
      some 0 at hu
    split_ifs at hu with hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨huV, huS⟩, huN⟩ := hc
    have huV' : u ∈ G'.verts := (hinV u).1 huV
    have huS' : side u = false := by rwa [← hside u]
    have huM : u ∉ M.verts := (hnone u).1 (Option.isNone_iff_eq_none.1 huN)
    refine ⟨huV', by simp [huS'], u, Walk.nil, rfl, huV', huS', huM, ?_, ?_⟩
    · intro i hi; simp only [Walk.length_nil, Nat.le_zero] at hi
      subst hi; simp [huS']
    · intro i hi; simp only [Walk.length_nil] at hi; exact absurd hi (Nat.not_lt_zero _)
  | succ r ih =>
    intro u hu
    rw [PortProtocol.state_succ] at hu
    change (if _ then { (layeredKonigRaw.state N x r u) with layer := some (r + 1) } else
      layeredKonigRaw.state N x r u).layer = some (r + 1) at hu
    split_ifs at hu with hc
    · simp only [Bool.and_eq_true, layeredKonigRaw_inp, List.any_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨huV, _⟩, hact⟩, ⟨p, -, hp_e, hp_send⟩⟩ := hc
      set w := ((N.port u).symm p).1
      have huV' : u ∈ G'.verts := (hinV u).1 huV
      have hadj_uw : G'.Adj u w := (hedg u p).1 hp_e
      have hadj_wu : G'.spanningCoe.Adj w u := hadj_uw.symm
      set pw : Fin (G.degree w) := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
      have hpw_symm : ((N.port w).symm pw).1 = u := by simp [pw]
      change (if (layeredKonigRaw.state N x r w).inp.inV' &&
          (layeredKonigRaw.state N x r w).inp.edgeInE' pw.val &&
          ((layeredKonigRaw.state N x r w).layer == some r) then
        if r % 2 = 0 then
          !(layeredKonigRaw.state N x r w).inp.side &&
            ((layeredKonigRaw.state N x r w).inp.matchedPort != some pw.val)
        else
          (layeredKonigRaw.state N x r w).inp.side &&
            ((layeredKonigRaw.state N x r w).inp.matchedPort == some pw.val)
        else false) = true at hp_send
      split_ifs at hp_send with hcond hev
      · simp only [Bool.and_eq_true, layeredKonigRaw_inp, beq_iff_eq] at hcond
        have hw_lay : (layeredKonigRaw.state N x r w).layer = some r := hcond.2
        obtain ⟨_, hw_side, u0, q, hqlen, hu0V, hu0S, hu0M, hqs, hqa⟩ := ih w hw_lay
        simp only [hev, decide_true, hside] at hact
        simp only [Bool.and_eq_true, layeredKonigRaw_inp, Bool.not_eq_true', bne_iff_ne] at hp_send
        have hnotM : ¬ M.Adj w u := by
          intro hmu
          have hmp := (validLayeredInput_adj_iff_port hval pw).2 (by rwa [hpw_symm])
          exact hp_send.2 hmp
        refine ⟨huV', by simp [hact, show (r + 1) % 2 = 1 by omega],
          u0, q.concat hadj_wu, by rw [Walk.length_concat, hqlen], hu0V, hu0S, hu0M, ?_, ?_⟩
        · intro i hi
          rw [Walk.length_concat] at hi
          by_cases hlt : i ≤ q.length
          · rw [walk_getVert_concat_le q hadj_wu hlt]; exact hqs i hlt
          · have hi_eq : i = (q.concat hadj_wu).length := by rw [Walk.length_concat]; omega
            rw [hi_eq, Walk.getVert_length]
            simp only [hact, true_iff]; rw [Walk.length_concat, hqlen]; omega
        · intro i hi
          rw [Walk.length_concat] at hi
          by_cases hlt : i < q.length
          · rw [walk_getVert_concat_le q hadj_wu (by omega),
              walk_getVert_concat_le q hadj_wu (by omega)]
            exact hqa i hlt
          · have hi_eq : i = q.length := by omega
            subst hi_eq
            rw [walk_getVert_concat_le q hadj_wu le_rfl, Walk.getVert_length,
              show q.length + 1 = (q.concat hadj_wu).length from
                (Walk.length_concat q hadj_wu).symm,
              Walk.getVert_length]
            have : q.length % 2 ≠ 1 := by omega
            simp [hnotM, this]
      · simp only [Bool.and_eq_true, layeredKonigRaw_inp, beq_iff_eq] at hcond
        have hw_lay : (layeredKonigRaw.state N x r w).layer = some r := hcond.2
        obtain ⟨_, hw_side, u0, q, hqlen, hu0V, hu0S, hu0M, hqs, hqa⟩ := ih w hw_lay
        simp only [hev, decide_false, hside] at hact
        simp only [Bool.and_eq_true, layeredKonigRaw_inp, beq_iff_eq] at hp_send
        have hMadj : M.Adj w u := by
          have := (validLayeredInput_adj_iff_port hval pw).1 hp_send.2
          rwa [hpw_symm] at this
        refine ⟨huV', by simp [hact, show (r + 1) % 2 ≠ 1 by omega],
          u0, q.concat hadj_wu, by rw [Walk.length_concat, hqlen], hu0V, hu0S, hu0M, ?_, ?_⟩
        · intro i hi
          rw [Walk.length_concat] at hi
          by_cases hlt : i ≤ q.length
          · rw [walk_getVert_concat_le q hadj_wu hlt]; exact hqs i hlt
          · have hi_eq : i = (q.concat hadj_wu).length := by rw [Walk.length_concat]; omega
            rw [hi_eq, Walk.getVert_length]
            simp only [hact, Bool.false_eq_true, false_iff]; rw [Walk.length_concat, hqlen]; omega
        · intro i hi
          rw [Walk.length_concat] at hi
          by_cases hlt : i < q.length
          · rw [walk_getVert_concat_le q hadj_wu (by omega),
              walk_getVert_concat_le q hadj_wu (by omega)]
            exact hqa i hlt
          · have hi_eq : i = q.length := by omega
            subst hi_eq
            rw [walk_getVert_concat_le q hadj_wu le_rfl, Walk.getVert_length,
              show q.length + 1 = (q.concat hadj_wu).length from
                (Walk.length_concat q hadj_wu).symm,
              Walk.getVert_length]
            have : q.length % 2 = 1 := by omega
            simp [hMadj, this]
    · exfalso
      have := layeredKonigRaw_layer_le N x r u (r + 1) hu
      omega

/-- Exact layer transitions for `layeredKonigRaw` along unmatched and matched edges of `G'`. -/
private theorem layeredKonigRaw_edges {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {G' : G.Subgraph} {side : V → Bool} {M : G'.spanningCoe.Subgraph}
    {x : V → LayeredKonigInput} (hv : ValidLayeredInput N G' side M x) (R : ℕ) :
    (∀ u v t, G'.Adj u v → side u = false → side v = true → ¬ M.Adj u v →
      t < R → t % 2 = 0 → (layeredKonigRaw.run N x R u) = some t →
      ∃ t' ≤ t + 1, (layeredKonigRaw.run N x R v) = some t') ∧
    (∀ u v t, M.Adj u v → side u = false → side v = true →
      t < R → t % 2 = 1 → (layeredKonigRaw.run N x R v) = some t →
      ∃ t' ≤ t + 1, (layeredKonigRaw.run N x R u) = some t') ∧
    (∀ u t, 1 ≤ t → t ≤ R → side u = false → (layeredKonigRaw.run N x R u) = some t →
      ∃ v, M.Adj u v ∧ side v = true ∧ (layeredKonigRaw.run N x R v) = some (t - 1)) := by
  obtain ⟨hM, hbip, hinV, hedg, hside, hnone, hsome⟩ := hv
  have hval : ValidLayeredInput N G' side M x := ⟨hM, hbip, hinV, hedg, hside, hnone, hsome⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u v t huv hsu hsv hnotM htR hev hu_lay
    have hu_at : (layeredKonigRaw.state N x t u).layer = some t :=
      (layeredKonigRaw_layer_eq_iff N x (by omega : t ≤ R) u le_rfl).1 hu_lay
    cases hv_at : (layeredKonigRaw.state N x t v).layer with
    | some t' =>
      have ht'_le : t' ≤ t := layeredKonigRaw_layer_le N x t v t' hv_at
      exact ⟨t', by omega, layeredKonigRaw_layer_persist N x (by omega : t ≤ R) v hv_at⟩
    | none =>
      refine ⟨t + 1, le_rfl, layeredKonigRaw_layer_persist N x (by omega : t + 1 ≤ R) v ?_⟩
      rw [PortProtocol.state_succ]
      change (if _ then { (layeredKonigRaw.state N x t v) with layer := some (t + 1) } else _).layer
        = some (t + 1)
      have hv_in : v ∈ G'.verts := G'.edge_vert huv.symm
      have hu_in : u ∈ G'.verts := G'.edge_vert huv
      have hadjG : G.Adj v u := G'.adj_sub huv.symm
      let pv : Fin (G.degree v) := N.port v ⟨u, hadjG⟩
      have hpv_nb : ((N.port v).symm pv).1 = u := by simp [pv]
      let pu : Fin (G.degree u) := N.port u ⟨v, hadjG.symm⟩
      have hpu_nb : ((N.port u).symm pu).1 = v := by simp [pu]
      have hsend_true :
          layeredKonigRaw.send t (G.degree u) (layeredKonigRaw.state N x t u) pu = true := by
        change (if (layeredKonigRaw.state N x t u).inp.inV' &&
            (layeredKonigRaw.state N x t u).inp.edgeInE' pu.val &&
            ((layeredKonigRaw.state N x t u).layer == some t) then
          if t % 2 = 0 then !(layeredKonigRaw.state N x t u).inp.side &&
            ((layeredKonigRaw.state N x t u).inp.matchedPort != some pu.val)
          else _ else false) = true
        rw [layeredKonigRaw_inp, hu_at]
        have h1 : (x u).inV' = true := (hinV u).2 hu_in
        have h2 : (x u).edgeInE' pu.val = true := (hedg u pu).2 (by rwa [hpu_nb])
        have h3 : (x u).side = false := (hside u).trans hsu
        have h4 : (x u).matchedPort ≠ some pu.val := fun heq ↦
          hnotM (by have := (validLayeredInput_adj_iff_port hval pu).1 heq; rwa [hpu_nb] at this)
        simp [h1, h2, h3, hev, h4]
      have hany : (List.finRange (G.degree v)).any (fun p ↦
          (layeredKonigRaw.state N x t v).inp.edgeInE' p.val &&
            layeredKonigRaw.send t (G.degree ((N.port v).symm p).1)
              (layeredKonigRaw.state N x t ((N.port v).symm p).1)
              (N.port ((N.port v).symm p).1 ⟨v, ((N.port v).symm p).2.symm⟩)) = true := by
        rw [List.any_eq_true]
        refine ⟨pv, List.mem_finRange pv, ?_⟩
        rw [layeredKonigRaw_inp]
        have hve : (x v).edgeInE' pv.val = true := (hedg v pv).2 (by rw [hpv_nb]; exact huv.symm)
        simp only [hve, Bool.true_and]
        have hnb_eq : (N.port v).symm pv = ⟨u, hadjG⟩ := Equiv.symm_apply_apply _ _
        change layeredKonigRaw.send t (G.degree ((N.port v).symm pv).1)
          (layeredKonigRaw.state N x t ((N.port v).symm pv).1)
          (N.port ((N.port v).symm pv).1 ⟨v, ((N.port v).symm pv).2.symm⟩) = true
        have : ∀ (w : G.neighborSet v) (hw : w = ⟨u, hadjG⟩),
            layeredKonigRaw.send t (G.degree w.1) (layeredKonigRaw.state N x t w.1)
              (N.port w.1 ⟨v, w.2.symm⟩) = true := by
          rintro _ rfl; exact hsend_true
        exact this _ hnb_eq
      have hcond : ((layeredKonigRaw.state N x t v).inp.inV' &&
          (layeredKonigRaw.state N x t v).layer.isNone &&
          ((layeredKonigRaw.state N x t v).inp.side == decide (t % 2 = 0)) &&
          (List.finRange (G.degree v)).any (fun p ↦
            (layeredKonigRaw.state N x t v).inp.edgeInE' p.val &&
              layeredKonigRaw.send t (G.degree ((N.port v).symm p).1)
                (layeredKonigRaw.state N x t ((N.port v).symm p).1)
                (N.port ((N.port v).symm p).1 ⟨v, ((N.port v).symm p).2.symm⟩))) = true := by
        rw [layeredKonigRaw_inp, hv_at]
        simp only [(hinV v).2 hv_in, hev, hside v, hsv, Option.isNone_none, decide_true,
          beq_self_eq_true, Bool.true_and]
        simpa only [layeredKonigRaw_inp] using hany
      change (if ((layeredKonigRaw.state N x t v).inp.inV' &&
          (layeredKonigRaw.state N x t v).layer.isNone &&
          ((layeredKonigRaw.state N x t v).inp.side == decide (t % 2 = 0)) &&
          (List.finRange (G.degree v)).any (fun p ↦
            (layeredKonigRaw.state N x t v).inp.edgeInE' p.val &&
              layeredKonigRaw.send t (G.degree ((N.port v).symm p).1)
                (layeredKonigRaw.state N x t ((N.port v).symm p).1)
                (N.port ((N.port v).symm p).1 ⟨v, ((N.port v).symm p).2.symm⟩))) = true then
        { (layeredKonigRaw.state N x t v) with layer := some (t + 1) } else _).layer = some (t + 1)
      simp only [hcond, ↓reduceIte]
  · intro u v t hMuv hsu hsv htR hodd hv_lay
    have huv : G'.Adj u v := M.adj_sub hMuv
    have hv_at : (layeredKonigRaw.state N x t v).layer = some t :=
      (layeredKonigRaw_layer_eq_iff N x (by omega : t ≤ R) v le_rfl).1 hv_lay
    cases hu_at : (layeredKonigRaw.state N x t u).layer with
    | some t' =>
      have ht'_le : t' ≤ t := layeredKonigRaw_layer_le N x t u t' hu_at
      exact ⟨t', by omega, layeredKonigRaw_layer_persist N x (by omega : t ≤ R) u hu_at⟩
    | none =>
      refine ⟨t + 1, le_rfl, layeredKonigRaw_layer_persist N x (by omega : t + 1 ≤ R) u ?_⟩
      rw [PortProtocol.state_succ]
      change (if _ then { (layeredKonigRaw.state N x t u) with layer := some (t + 1) } else _).layer
        = some (t + 1)
      have hv_in : v ∈ G'.verts := G'.edge_vert huv.symm
      have hu_in : u ∈ G'.verts := G'.edge_vert huv
      have hadjG : G.Adj u v := G'.adj_sub huv
      let pu : Fin (G.degree u) := N.port u ⟨v, hadjG⟩
      have hpu_nb : ((N.port u).symm pu).1 = v := by simp [pu]
      let pv : Fin (G.degree v) := N.port v ⟨u, hadjG.symm⟩
      have hpv_nb : ((N.port v).symm pv).1 = u := by simp [pv]
      have hsend_true :
          layeredKonigRaw.send t (G.degree v) (layeredKonigRaw.state N x t v) pv = true := by
        change (if (layeredKonigRaw.state N x t v).inp.inV' &&
            (layeredKonigRaw.state N x t v).inp.edgeInE' pv.val &&
            ((layeredKonigRaw.state N x t v).layer == some t) then
          if t % 2 = 0 then _ else (layeredKonigRaw.state N x t v).inp.side &&
            ((layeredKonigRaw.state N x t v).inp.matchedPort == some pv.val)
          else false) = true
        rw [layeredKonigRaw_inp, hv_at]
        have h1 : (x v).inV' = true := (hinV v).2 hv_in
        have h2 : (x v).edgeInE' pv.val = true := (hedg v pv).2 (by rw [hpv_nb]; exact huv.symm)
        have h3 : (x v).side = true := (hside v).trans hsv
        have h4 : (x v).matchedPort = some pv.val :=
          (validLayeredInput_adj_iff_port hval pv).2 (by rw [hpv_nb]; exact hMuv.symm)
        simp [h1, h2, h3, show t % 2 ≠ 0 by omega, h4]
      have hany : (List.finRange (G.degree u)).any (fun p ↦
          (layeredKonigRaw.state N x t u).inp.edgeInE' p.val &&
            layeredKonigRaw.send t (G.degree ((N.port u).symm p).1)
              (layeredKonigRaw.state N x t ((N.port u).symm p).1)
              (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)) = true := by
        rw [List.any_eq_true]
        refine ⟨pu, List.mem_finRange pu, ?_⟩
        rw [layeredKonigRaw_inp]
        have hue : (x u).edgeInE' pu.val = true := (hedg u pu).2 (by rwa [hpu_nb])
        simp only [hue, Bool.true_and]
        have hnb_eq : (N.port u).symm pu = ⟨v, hadjG⟩ := Equiv.symm_apply_apply _ _
        have : ∀ (w : G.neighborSet u) (hw : w = ⟨v, hadjG⟩),
            layeredKonigRaw.send t (G.degree w.1) (layeredKonigRaw.state N x t w.1)
              (N.port w.1 ⟨u, w.2.symm⟩) = true := by
          rintro _ rfl; exact hsend_true
        exact this _ hnb_eq
      have hcond : ((layeredKonigRaw.state N x t u).inp.inV' &&
          (layeredKonigRaw.state N x t u).layer.isNone &&
          ((layeredKonigRaw.state N x t u).inp.side == decide (t % 2 = 0)) &&
          (List.finRange (G.degree u)).any (fun p ↦
            (layeredKonigRaw.state N x t u).inp.edgeInE' p.val &&
              layeredKonigRaw.send t (G.degree ((N.port u).symm p).1)
                (layeredKonigRaw.state N x t ((N.port u).symm p).1)
                (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩))) = true := by
        rw [layeredKonigRaw_inp, hu_at]
        simp only [(hinV u).2 hu_in, show t % 2 ≠ 0 by omega, hside u, hsu, Option.isNone_none,
          decide_false, beq_self_eq_true, Bool.true_and]
        simpa only [layeredKonigRaw_inp] using hany
      change (if ((layeredKonigRaw.state N x t u).inp.inV' &&
          (layeredKonigRaw.state N x t u).layer.isNone &&
          ((layeredKonigRaw.state N x t u).inp.side == decide (t % 2 = 0)) &&
          (List.finRange (G.degree u)).any (fun p ↦
            (layeredKonigRaw.state N x t u).inp.edgeInE' p.val &&
              layeredKonigRaw.send t (G.degree ((N.port u).symm p).1)
                (layeredKonigRaw.state N x t ((N.port u).symm p).1)
                (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩))) = true then
        { (layeredKonigRaw.state N x t u) with layer := some (t + 1) } else _).layer = some (t + 1)
      simp only [hcond, ↓reduceIte]
  · intro u t ht1 htR hsu hu_lay
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht1
    rw [Nat.add_comm] at htR hu_lay ⊢
    have hu_at : (layeredKonigRaw.state N x (t' + 1) u).layer = some (t' + 1) :=
      (layeredKonigRaw_layer_eq_iff N x htR u le_rfl).1 hu_lay
    have hsound := layeredKonigRaw_sound N hval (t' + 1) u hu_at
    have hpar : (t' + 1) % 2 ≠ 1 := fun h ↦ by
      have := hsound.2.1.2 h; rw [hsu] at this; exact nomatch this
    have ht'_odd : t' % 2 = 1 := by omega
    rw [PortProtocol.state_succ] at hu_at
    change (if _ then { (layeredKonigRaw.state N x t' u) with layer := some (t' + 1) } else
      layeredKonigRaw.state N x t' u).layer = some (t' + 1) at hu_at
    split_ifs at hu_at with hc
    · simp only [Bool.and_eq_true, layeredKonigRaw_inp, List.any_eq_true] at hc
      obtain ⟨-, ⟨p, -, hp_e, hp_send⟩⟩ := hc
      set v := ((N.port u).symm p).1
      set pv : Fin (G.degree v) := N.port v ⟨u, ((N.port u).symm p).2.symm⟩
      have hpv_nb : ((N.port v).symm pv).1 = u := by simp [pv]
      change (if (layeredKonigRaw.state N x t' v).inp.inV' &&
          (layeredKonigRaw.state N x t' v).inp.edgeInE' pv.val &&
          ((layeredKonigRaw.state N x t' v).layer == some t') then
        if t' % 2 = 0 then _ else (layeredKonigRaw.state N x t' v).inp.side &&
          ((layeredKonigRaw.state N x t' v).inp.matchedPort == some pv.val)
        else false) = true at hp_send
      split_ifs at hp_send with hcond hev
      · omega
      · simp only [Bool.and_eq_true, layeredKonigRaw_inp, beq_iff_eq] at hcond hp_send
        have hMvu : M.Adj v u := by
          have := (validLayeredInput_adj_iff_port hval pv).1 hp_send.2
          rwa [hpv_nb] at this
        have hsv : side v = true := (hside v).symm.trans hp_send.1
        refine ⟨v, hMvu.symm, hsv, ?_⟩
        change (layeredKonigRaw.state N x R v).layer = some (t' + 1 - 1)
        rw [Nat.add_sub_cancel]
        exact layeredKonigRaw_layer_persist N x (by omega : t' ≤ R) v hcond.2
    · exfalso
      have := layeredKonigRaw_layer_le N x t' u (t' + 1) hu_at
      omega

/-! ### Combinatorial Analysis of the `k'`-Layer Vertex Covers -/

/-- The `s`-th candidate vertex cover (`1 ≤ s ≤ k'`) from Lemma 3.1 (`lemma:diameter1`). -/
@[expose] def layerVertexCoverPred (inV' side : Bool) (layer : Option ℕ) (s : ℕ) : Bool :=
  if !inV' then false
  else if !side then
    match layer with
    | none => true
    | some r => decide (2 * s ≤ r)
  else
    match layer with
    | none => false
    | some r => decide (r ≤ 2 * s - 1)

/-- For any `1 ≤ s ≤ k'`, `C'_s` is a valid vertex cover of `G'.spanningCoe`. -/
private theorem layerVertexCover_isVertexCover {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {G' : G.Subgraph} {side : V → Bool}
    {M : G'.spanningCoe.Subgraph} {x : V → LayeredKonigInput}
    (hv : ValidLayeredInput N G' side M x) {k' s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k') :
    let lay := layeredKonigRaw.run N x (2 * k')
    let C : Finset V := Finset.univ.filter fun u ↦
      layerVertexCoverPred (x u).inV' (side u) (lay u) s = true
    G'.spanningCoe.IsVertexCover (C : Set V) := by
  intro lay C a b hab
  have hab' : G'.Adj a b := hab
  have hne := hv.2.1 a b hab'
  suffices hdir : ∀ u v, G'.Adj u v → side u = false → side v = true →
      u ∈ (C : Set V) ∨ v ∈ (C : Set V) by
    cases ha : side a <;> cases hb : side b
    · exact absurd (ha.trans hb.symm) hne
    · exact hdir a b hab' ha hb
    · exact (hdir b a hab'.symm hb ha).symm
    · exact absurd (ha.trans hb.symm) hne
  intro u v huv hsu hsv
  have huV : (x u).inV' = true := (hv.2.2.1 u).2 (G'.edge_vert huv)
  have hvV : (x v).inV' = true := (hv.2.2.1 v).2 (G'.edge_vert huv.symm)
  by_cases huC : u ∈ C
  · exact Or.inl (Finset.mem_coe.2 huC)
  · right
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ v, ?_⟩
    have hnotu : layerVertexCoverPred (x u).inV' (side u) (lay u) s = false := by
      cases h : layerVertexCoverPred (x u).inV' (side u) (lay u) s
      · rfl
      · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩) huC
    simp only [layerVertexCoverPred, huV, hsu, Bool.not_true, Bool.not_false, ↓reduceIte] at hnotu
    cases hlu : lay u with
    | none => rw [hlu] at hnotu; exact nomatch hnotu
    | some t =>
      rw [hlu] at hnotu
      have ht_lt : t < 2 * s := by
        dsimp only at hnotu
        exact not_le.1 (decide_eq_false_iff_not.1 hnotu)
      have ht_le_R : t ≤ 2 * k' := layeredKonigRaw_layer_le N x (2 * k') u t hlu
      have hlu_at : (layeredKonigRaw.state N x t u).layer = some t :=
        (layeredKonigRaw_layer_eq_iff N x ht_le_R u le_rfl).1 hlu
      have ht_even : t % 2 = 0 := by
        have hpar := (layeredKonigRaw_sound N hv t u hlu_at).2.1
        have hne1 : t % 2 ≠ 1 := fun h ↦ by have := hpar.2 h; rw [hsu] at this; exact nomatch this
        omega
      obtain ⟨hE1, _, hE3⟩ := layeredKonigRaw_edges N hv (2 * k')
      simp only [layerVertexCoverPred, hvV, hsv, Bool.not_true]
      by_cases hMuv : M.Adj u v
      · have ht_pos : 1 ≤ t := by
          by_contra h0
          have ht0 : t = 0 := by omega
          subst ht0
          obtain ⟨_, _, u0, q, hqlen, -, -, hu0M, -, -⟩ := layeredKonigRaw_sound N hv 0 u hlu_at
          have hqeq : u0 = u := by cases q with | nil => rfl | cons _ _ => simp at hqlen
          exact hu0M (hqeq ▸ M.edge_vert hMuv)
        obtain ⟨v', hMuv', -, hlv'⟩ := hE3 u t ht_pos ht_le_R hsu hlu
        obtain ⟨w, -, hw_uniq⟩ := hv.1 (M.edge_vert hMuv)
        have hveq : v = v' := (hw_uniq v hMuv).trans (hw_uniq v' hMuv').symm
        change (match lay v with | none => false | some r => decide (r ≤ 2 * s - 1)) = true
        rw [hveq]; dsimp only [lay]; rw [hlv']
        simp only [decide_eq_true_eq]
        omega
      · obtain ⟨t', ht'_le, hlv⟩ := hE1 u v t huv hsu hsv hMuv (by omega) ht_even hlu
        change (match lay v with | none => false | some r => decide (r ≤ 2 * s - 1)) = true
        dsimp only [lay]; rw [hlv]
        simp only [decide_eq_true_eq]
        omega

/-- Cardinality and `(1 + 1/k)`-approximation bound for the best layer `s* ∈ {1, ..., k'}` when
`M` has no augmenting path of length at most `2 * k - 1` (`k' = min k (n + 1)`). -/
private theorem layerVertexCover_card_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {G' : G.Subgraph} {side : V → Bool}
    {M : G'.spanningCoe.Subgraph} {x : V → LayeredKonigInput}
    (hv : ValidLayeredInput N G' side M x) {k k' : ℕ}
    (hk : 1 ≤ k) (hk'_eq : k' = min k (Fintype.card V + 1))
    (hnoaug : HasNoShortAugmentingPath M (2 * k - 1)) :
    let lay := layeredKonigRaw.run N x (2 * k')
    let Bsize : Fin k' → ℕ := fun i ↦
      (Finset.univ.filter fun v : V ↦
        (x v).inV' = true ∧ side v = true ∧ lay v = some (2 * i.val + 1)).card
    ∀ iStar : Fin k', (∀ i : Fin k', Bsize iStar ≤ Bsize i) →
      let C : Finset V := Finset.univ.filter fun u ↦
        layerVertexCoverPred (x u).inV' (side u) (lay u) (iStar.val + 1) = true
      (C.card : ℝ) ≤ (1 + 1 / (k : ℝ)) * (optMVC G'.spanningCoe : ℝ) := by
  classical
  intro lay Bsize iStar hiStar_min C
  have hk'_pos : 1 ≤ k' := by omega
  have hk'_le_k : k' ≤ k := by omega
  -- Every vertex reached at an odd layer `2j + 1 ≤ 2k' - 1` is matched in `M`.
  have hB_matched : ∀ v : V, ∀ j : Fin k',
      (x v).inV' = true → side v = true → lay v = some (2 * j.val + 1) → v ∈ M.verts := by
    intro v j _ hsv hlv
    by_contra hvM
    have hleR : 2 * j.val + 1 ≤ 2 * k' := by omega
    have hlv_at : (layeredKonigRaw.state N x (2 * j.val + 1) v).layer = some (2 * j.val + 1) :=
      (layeredKonigRaw_layer_eq_iff N x hleR v le_rfl).1 hlv
    obtain ⟨_, _, u0, q0, hq0len, -, hu0S, hu0M, hqs0, hqa0⟩ :=
      layeredKonigRaw_sound N hv (2 * j.val + 1) v hlv_at
    obtain ⟨q, hq_path, hq_le, -, hqa⟩ := exists_simple_alt_walk q0 hqs0 hqa0
    have haug := isAugmentingPath_of_simple_alt_walk q hq_path hu0S hsv hu0M hvM hqa
    have hgt := hnoaug u0 v q haug
    omega
  -- Matching bijection: for every `j : Fin k'`, `M` matches `B'_j` bijectively onto `A'_j`.
  have hB_to_A : ∀ v : V, ∀ j : Fin k',
      (x v).inV' = true → side v = true → lay v = some (2 * j.val + 1) →
      ∃ u : V, M.Adj u v ∧ (x u).inV' = true ∧ side u = false ∧ lay u = some (2 * (j.val + 1)) := by
    intro v j hvV hsv hlv
    have hvM := hB_matched v j hvV hsv hlv
    obtain ⟨u, hMvu, hu_uniq⟩ := hv.1 hvM
    have huv : G'.Adj u v := M.adj_sub hMvu.symm
    have huV : (x u).inV' = true := (hv.2.2.1 u).2 (G'.edge_vert huv)
    have hsu : side u = false := by
      have hne := hv.2.1 u v huv
      cases h : side u
      · rfl
      · exact absurd (h.trans hsv.symm) hne
    obtain ⟨-, hE2, hE3⟩ := layeredKonigRaw_edges N hv (2 * k')
    obtain ⟨t', ht'_le, hlu⟩ :=
      hE2 u v (2 * j.val + 1) hMvu.symm hsu hsv (by omega) (by omega) hlv
    have ht'_eq : t' = 2 * (j.val + 1) := by
      have ht'_pos : 1 ≤ t' := by
        by_contra h0
        have ht0 : t' = 0 := by omega
        subst ht0
        have hlu0 := (layeredKonigRaw_layer_eq_iff N x (Nat.zero_le _) u le_rfl).1 hlu
        obtain ⟨_, _, u0, q, hqlen, -, -, hu0M, -, -⟩ := layeredKonigRaw_sound N hv 0 u hlu0
        have hqeq : u0 = u := by cases q with | nil => rfl | cons _ _ => simp at hqlen
        exact hu0M (hqeq ▸ M.edge_vert hMvu.symm)
      obtain ⟨v', hMuv', -, hlv'⟩ := hE3 u t' ht'_pos (by omega) hsu hlu
      obtain ⟨w, -, hw_uniq⟩ := hv.1 (M.edge_vert hMvu.symm)
      have hveq : v = v' := (hw_uniq v hMvu.symm).trans (hw_uniq v' hMuv').symm
      dsimp only [lay] at hlv
      rw [← hveq, hlv] at hlv'
      have := Option.some.inj hlv'
      omega
    exact ⟨u, hMvu.symm, huV, hsu, ht'_eq ▸ hlu⟩
  -- Define `M_A` (matched `A'`-nodes) and `M_B` (matched `B'`-nodes) and compare to `M.edgeFinset`.
  set MA : Finset V := Finset.univ.filter fun u ↦ u ∈ M.verts ∧ side u = false
  set MB : Finset V := Finset.univ.filter fun v ↦ v ∈ M.verts ∧ side v = true
  have hMA_card : MA.card = M.edgeFinset.card := by
    refine Finset.card_bij (fun u hu ↦ s(u, Classical.choose (hv.1 (Finset.mem_filter.1 hu).2.1)))
      ?_ ?_ ?_
    · intro u hu
      have huM := (Finset.mem_filter.1 hu).2.1
      rw [SimpleGraph.Subgraph.mem_edgeFinset]
      exact (Classical.choose_spec (hv.1 huM)).1
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := (Finset.mem_filter.1 hu₁).2
      have h2 := (Finset.mem_filter.1 hu₂).2
      rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨h12, h21⟩
      · rfl
      · exfalso
        have hadj := M.adj_sub (Classical.choose_spec (hv.1 h1.1)).1
        have hne := hv.2.1 _ _ hadj
        rw [h21] at hne
        exact hne (h1.2.trans h2.2.symm)
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.Subgraph.mem_edgeFinset] at he
        have hadj : M.Adj a b := he
        have hne := hv.2.1 a b (M.adj_sub hadj)
        cases ha : side a <;> cases hb : side b
        · exact absurd (ha.trans hb.symm) hne
        · refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, M.edge_vert hadj, ha⟩, ?_⟩
          have hspec := Classical.choose_spec (hv.1 (M.edge_vert hadj))
          have hbeq : Classical.choose (hv.1 (M.edge_vert hadj)) = b := (hspec.2 b hadj).symm
          exact congrArg (fun w ↦ s(a, w)) hbeq
        · refine ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, M.edge_vert hadj.symm, hb⟩, ?_⟩
          have hspec := Classical.choose_spec (hv.1 (M.edge_vert hadj.symm))
          have haeq : Classical.choose (hv.1 (M.edge_vert hadj.symm)) = a :=
            (hspec.2 a hadj.symm).symm
          exact (congrArg (fun w ↦ s(b, w)) haeq).trans Sym2.eq_swap
        · exact absurd (ha.trans hb.symm) hne
  have hMB_card : MB.card = M.edgeFinset.card := by
    refine Finset.card_bij (fun v hv' ↦ s(v, Classical.choose (hv.1 (Finset.mem_filter.1 hv').2.1)))
      ?_ ?_ ?_
    · intro v hv'
      rw [SimpleGraph.Subgraph.mem_edgeFinset]
      exact (Classical.choose_spec (hv.1 (Finset.mem_filter.1 hv').2.1)).1
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := (Finset.mem_filter.1 hv₁).2
      have h2 := (Finset.mem_filter.1 hv₂).2
      rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨h12, h21⟩
      · rfl
      · exfalso
        have hadj := M.adj_sub (Classical.choose_spec (hv.1 h1.1)).1
        have hne := hv.2.1 _ _ hadj
        rw [h21] at hne
        exact hne (h1.2.trans h2.2.symm)
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.Subgraph.mem_edgeFinset] at he
        have hadj : M.Adj a b := he
        have hne := hv.2.1 a b (M.adj_sub hadj)
        cases ha : side a <;> cases hb : side b
        · exact absurd (ha.trans hb.symm) hne
        · refine ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, M.edge_vert hadj.symm, hb⟩, ?_⟩
          have hspec := Classical.choose_spec (hv.1 (M.edge_vert hadj.symm))
          have haeq : Classical.choose (hv.1 (M.edge_vert hadj.symm)) = a :=
            (hspec.2 a hadj.symm).symm
          exact (congrArg (fun w ↦ s(b, w)) haeq).trans Sym2.eq_swap
        · refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, M.edge_vert hadj, ha⟩, ?_⟩
          have hspec := Classical.choose_spec (hv.1 (M.edge_vert hadj))
          have hbeq : Classical.choose (hv.1 (M.edge_vert hadj)) = b := (hspec.2 b hadj).symm
          exact congrArg (fun w ↦ s(a, w)) hbeq
        · exact absurd (ha.trans hb.symm) hne
  -- Partition `C` into `C_A` (subset of `MA` minus `A'_1..A'_{iStar}`) and `C_B`.
  let ASet : Fin k' → Finset V := fun j ↦
    Finset.univ.filter fun u ↦ (x u).inV' = true ∧ side u = false ∧ lay u = some (2 * (j.val + 1))
  let BSet : Fin k' → Finset V := fun j ↦
    Finset.univ.filter fun v ↦ (x v).inV' = true ∧ side v = true ∧ lay v = some (2 * j.val + 1)
  have hAB_eq : ∀ j : Fin k', (ASet j).card = (BSet j).card := by
    intro j
    symm
    refine Finset.card_bij
      (fun v hv' ↦ Classical.choose (hB_to_A v j (Finset.mem_filter.1 hv').2.1
        (Finset.mem_filter.1 hv').2.2.1 (Finset.mem_filter.1 hv').2.2.2))
      ?_ ?_ ?_
    · intro v hv'
      have hsp := Classical.choose_spec (hB_to_A v j (Finset.mem_filter.1 hv').2.1
        (Finset.mem_filter.1 hv').2.2.1 (Finset.mem_filter.1 hv').2.2.2)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have hsp1 := Classical.choose_spec (hB_to_A v₁ j (Finset.mem_filter.1 hv₁).2.1
        (Finset.mem_filter.1 hv₁).2.2.1 (Finset.mem_filter.1 hv₁).2.2.2)
      have hsp2 := Classical.choose_spec (hB_to_A v₂ j (Finset.mem_filter.1 hv₂).2.1
        (Finset.mem_filter.1 hv₂).2.2.1 (Finset.mem_filter.1 hv₂).2.2.2)
      rw [← heq] at hsp2
      obtain ⟨w, -, hw_uniq⟩ := hv.1 (M.edge_vert hsp1.1)
      exact (hw_uniq v₁ hsp1.1).trans (hw_uniq v₂ hsp2.1).symm
    · intro u hu
      have hu' := (Finset.mem_filter.1 hu).2
      obtain ⟨-, -, hE3⟩ := layeredKonigRaw_edges N hv (2 * k')
      obtain ⟨v, hMuv, hsv, hlv⟩ := hE3 u (2 * (j.val + 1)) (by omega) (by omega) hu'.2.1 hu'.2.2
      have hvV : (x v).inV' = true := (hv.2.2.1 v).2 (G'.edge_vert (M.adj_sub hMuv).symm)
      have hlv' : lay v = some (2 * j.val + 1) := by
        simpa only [show 2 * (j.val + 1) - 1 = 2 * j.val + 1 by omega] using hlv
      have hv_mem : v ∈ BSet j := Finset.mem_filter.2 ⟨Finset.mem_univ _, hvV, hsv, hlv'⟩
      refine ⟨v, hv_mem, ?_⟩
      have hsp := Classical.choose_spec (hB_to_A v j hvV hsv hlv')
      obtain ⟨w, -, hw_uniq⟩ := hv.1 (M.edge_vert hMuv.symm)
      exact (hw_uniq _ hsp.1.symm).trans (hw_uniq u hMuv.symm).symm
  -- Split `C` by `side`: `C_A` and `C_B`.
  set CA := C.filter fun u ↦ side u = false
  set CB := C.filter fun u ↦ side u = true
  have hC_split : C.card = CA.card + CB.card := by
    have hdisj : Disjoint CA CB := Finset.disjoint_filter.2 fun u _ h1 h2 ↦ by
      rw [h1] at h2; exact nomatch h2
    have hunion : CA ∪ CB = C := by
      ext u; simp only [CA, CB, Finset.mem_union, Finset.mem_filter]
      cases side u <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- `CA` and `⋃_{j < iStar} ASet j` are disjoint subsets of `MA`.
  set A_before : Finset V :=
    (Finset.univ.filter fun j : Fin k' ↦ j.val < iStar.val).biUnion ASet
  have hCA_sub : CA ⊆ MA := by
    intro u hu
    obtain ⟨huC, hsu⟩ := Finset.mem_filter.1 hu
    have hpred := (Finset.mem_filter.1 huC).2
    simp only [layerVertexCoverPred, hsu, Bool.not_false] at hpred
    have huV : (x u).inV' = true := by
      cases h : (x u).inV' <;> simp [h] at hpred ⊢
    simp only [huV, Bool.not_true, ↓reduceIte] at hpred
    have hu_not0 : lay u ≠ some 0 := by
      intro h0; rw [h0] at hpred; simp at hpred
    have huM : u ∈ M.verts := by
      by_contra hnotM
      have hmp : (x u).matchedPort = none := (hv.2.2.2.2.2.1 u).2 hnotM
      have h0 : (layeredKonigRaw.state N x 0 u).layer = some 0 := by
        change (if (x u).inV' && !(x u).side && (x u).matchedPort.isNone then some 0 else none) =
          some 0
        simp [huV, hv.2.2.2.2.1 u, hsu, hmp]
      exact hu_not0 (layeredKonigRaw_layer_persist N x (Nat.zero_le _) u h0)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, huM, hsu⟩
  have hAbef_sub : A_before ⊆ MA := by
    intro u hu
    rw [Finset.mem_biUnion] at hu
    obtain ⟨j, -, huj⟩ := hu
    have hu' := (Finset.mem_filter.1 huj).2
    obtain ⟨-, -, hE3⟩ := layeredKonigRaw_edges N hv (2 * k')
    obtain ⟨v, hMuv, -, -⟩ := hE3 u (2 * (j.val + 1)) (by omega) (by omega) hu'.2.1 hu'.2.2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, M.edge_vert hMuv, hu'.2.1⟩
  have hdisj_CA : Disjoint CA A_before := by
    rw [Finset.disjoint_left]
    intro u huCA huB
    rw [Finset.mem_biUnion] at huB
    obtain ⟨j, hj, huj⟩ := huB
    have hj_lt : j.val < iStar.val := (Finset.mem_filter.1 hj).2
    have hlu : lay u = some (2 * (j.val + 1)) := (Finset.mem_filter.1 huj).2.2.2
    obtain ⟨huC, hsu⟩ := Finset.mem_filter.1 huCA
    have hpred := (Finset.mem_filter.1 huC).2
    have huV := (Finset.mem_filter.1 huj).2.1
    simp only [layerVertexCoverPred, huV, hsu, hlu, Bool.not_true, Bool.not_false,
      ↓reduceIte] at hpred
    have hge : 2 * (iStar.val + 1) ≤ 2 * (j.val + 1) := of_decide_eq_true hpred
    omega
  have hCA_le : CA.card + A_before.card ≤ M.edgeFinset.card := by
    rw [← hMA_card, ← Finset.card_union_of_disjoint hdisj_CA]
    exact Finset.card_le_card (Finset.union_subset hCA_sub hAbef_sub)
  have hAbef_card : A_before.card =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k' ↦ j.val < iStar.val), (BSet j).card := by
    dsimp only [A_before]
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun j _ ↦ hAB_eq j
    · intro j₁ _ j₂ _ hne
      change Disjoint (ASet j₁) (ASet j₂)
      rw [Finset.disjoint_left]
      intro u h1 h2
      have e1 := (Finset.mem_filter.1 h1).2.2.2
      have e2 := (Finset.mem_filter.1 h2).2.2.2
      rw [e1] at e2
      have := Option.some.inj e2
      exact hne (Fin.ext (by omega))
  -- `CB = ⋃_{j ≤ iStar} BSet j`.
  have hCB_sub : CB ⊆ (Finset.univ.filter fun j : Fin k' ↦ j.val ≤ iStar.val).biUnion BSet := by
    intro v hvCB
    obtain ⟨hvC, hsv⟩ := Finset.mem_filter.1 hvCB
    have hpred := (Finset.mem_filter.1 hvC).2
    simp only [layerVertexCoverPred, hsv, Bool.not_true] at hpred
    have hvV : (x v).inV' = true := by
      cases h : (x v).inV' <;> simp [h] at hpred ⊢
    simp only [hvV, Bool.not_true] at hpred
    cases hlv : lay v with
    | none => rw [hlv] at hpred; exact nomatch hpred
    | some t =>
      rw [hlv] at hpred
      dsimp only at hpred
      have ht_le_s : t ≤ 2 * (iStar.val + 1) - 1 := of_decide_eq_true hpred
      have ht_le_R : t ≤ 2 * k' := layeredKonigRaw_layer_le N x (2 * k') v t hlv
      have hlv_at := (layeredKonigRaw_layer_eq_iff N x ht_le_R v le_rfl).1 hlv
      have ht_odd : t % 2 = 1 := (layeredKonigRaw_sound N hv t v hlv_at).2.1.1 hsv
      have hj_lt : t / 2 < k' := by omega
      rw [Finset.mem_biUnion]
      refine ⟨⟨t / 2, hj_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hvV, hsv, ?_⟩
      rwa [show 2 * (t / 2) + 1 = t by omega]
  have hBdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin k')) BSet := by
    intro j₁ _ j₂ _ hne
    change Disjoint (BSet j₁) (BSet j₂)
    rw [Finset.disjoint_left]
    intro v h1 h2
    have e1 := (Finset.mem_filter.1 h1).2.2.2
    have e2 := (Finset.mem_filter.1 h2).2.2.2
    rw [e1] at e2
    have := Option.some.inj e2
    exact hne (Fin.ext (by omega))
  have hCB_le : CB.card ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin k' ↦ j.val ≤ iStar.val), (BSet j).card := by
    calc CB.card ≤ ((Finset.univ.filter fun j : Fin k' ↦ j.val ≤ iStar.val).biUnion BSet).card :=
          Finset.card_le_card hCB_sub
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin k' ↦ j.val ≤ iStar.val), (BSet j).card :=
          Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hBdisj (Set.mem_univ _) (Set.mem_univ _) hne
  have hsum_split :
      (∑ j ∈ Finset.univ.filter (fun j : Fin k' ↦ j.val ≤ iStar.val), (BSet j).card) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin k' ↦ j.val < iStar.val), (BSet j).card) +
        (BSet iStar).card := by
    have hfilt : (Finset.univ.filter fun j : Fin k' ↦ j.val ≤ iStar.val) =
        insert iStar (Finset.univ.filter fun j : Fin k' ↦ j.val < iStar.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotmem : iStar ∉ Finset.univ.filter (fun j : Fin k' ↦ j.val < iStar.val) := by simp
    rw [hfilt, Finset.sum_insert hnotmem, Nat.add_comm]
  have hC_le_nat : C.card ≤ M.edgeFinset.card + (BSet iStar).card := by omega
  -- Total of `BSet j` over all `j : Fin k'` is at most `|MB| = |M|`.
  have hBsum_le : ∑ j : Fin k', (BSet j).card ≤ M.edgeFinset.card := by
    rw [← hMB_card, ← Finset.card_biUnion
      (fun j₁ _ j₂ _ hne ↦ hBdisj (Set.mem_univ _) (Set.mem_univ _) hne)]
    refine Finset.card_le_card fun v hv' ↦ ?_
    rw [Finset.mem_biUnion] at hv'
    obtain ⟨j, -, hvj⟩ := hv'
    have h' := (Finset.mem_filter.1 hvj).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hB_matched v j h'.1 h'.2.1 h'.2.2, h'.2.1⟩
  have hBi_mul : k' * (BSet iStar).card ≤ M.edgeFinset.card := by
    calc k' * (BSet iStar).card
        = ∑ _j : Fin k', (BSet iStar).card := by simp
      _ ≤ ∑ j : Fin k', (BSet j).card := Finset.sum_le_sum fun j _ ↦ hiStar_min j
      _ ≤ M.edgeFinset.card := hBsum_le
  have hM_le_opt : M.edgeFinset.card ≤ optMVC G'.spanningCoe := card_matching_le_optMVC hv.1
  have hM_le_n : M.edgeFinset.card ≤ Fintype.card V := by
    rw [← hMA_card]; exact Finset.card_le_univ MA
  -- Case split on `k ≤ n + 1` vs `n + 1 < k`.
  by_cases hkn : k ≤ Fintype.card V + 1
  · have hk'_eq_k : k' = k := by omega
    have hBi_k : k * (BSet iStar).card ≤ optMVC G'.spanningCoe := by
      rw [← hk'_eq_k]; exact hBi_mul.trans hM_le_opt
    have hk_pos_R : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
    have hBi_R : ((BSet iStar).card : ℝ) ≤ (optMVC G'.spanningCoe : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos_R, mul_comm]
      exact_mod_cast hBi_k
    have hC_R : (C.card : ℝ) ≤ (M.edgeFinset.card : ℝ) + ((BSet iStar).card : ℝ) := by
      exact_mod_cast hC_le_nat
    have hM_R : (M.edgeFinset.card : ℝ) ≤ (optMVC G'.spanningCoe : ℝ) := by
      exact_mod_cast hM_le_opt
    calc (C.card : ℝ) ≤ (M.edgeFinset.card : ℝ) + ((BSet iStar).card : ℝ) := hC_R
      _ ≤ (optMVC G'.spanningCoe : ℝ) + (optMVC G'.spanningCoe : ℝ) / (k : ℝ) :=
          add_le_add hM_R hBi_R
      _ = (1 + 1 / (k : ℝ)) * (optMVC G'.spanningCoe : ℝ) := by ring
  · have hk'_eq_n : k' = Fintype.card V + 1 := by omega
    have hBi_zero : (BSet iStar).card = 0 := by
      rw [hk'_eq_n] at hBi_mul
      by_contra hne
      have h1 : 1 ≤ (BSet iStar).card := Nat.pos_of_ne_zero hne
      have : Fintype.card V + 1 ≤ (Fintype.card V + 1) * (BSet iStar).card :=
        Nat.le_mul_of_pos_right _ h1
      omega
    have hC_opt : C.card ≤ optMVC G'.spanningCoe := by omega
    have hC_R : (C.card : ℝ) ≤ (optMVC G'.spanningCoe : ℝ) := by exact_mod_cast hC_opt
    have hfac : (1 : ℝ) ≤ 1 + 1 / (k : ℝ) := le_add_of_nonneg_right (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) (optMVC G'.spanningCoe)]

/-! ### Full `O(D + k)`-Round Deterministic CONGEST Protocol (Lemma 3.1) -/

/-- Pick the argmin index `i* : Fin k'` minimizing `f : Fin k' → ℕ` (for `k' ≥ 1`). -/
@[expose] def argminFin {k' : ℕ} (hk' : 0 < k') (f : Fin k' → ℕ) : Fin k' :=
  (List.finRange k').foldl (fun best i ↦ if f i < f best then i else best) ⟨0, hk'⟩

/-- `argminFin hk' f` attains the minimum value of `f` over `Fin k'`. -/
theorem argminFin_spec {k' : ℕ} (hk' : 0 < k') (f : Fin k' → ℕ) :
    ∀ i : Fin k', f (argminFin hk' f) ≤ f i := by
  have hfold : ∀ (l : List (Fin k')) (acc : Fin k'),
      f (l.foldl (fun best i ↦ if f i < f best then i else best) acc) ≤ f acc ∧
      ∀ i ∈ l, f (l.foldl (fun best i ↦ if f i < f best then i else best) acc) ≤ f i := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ nomatch h⟩
    | cons a as ih =>
      intro acc
      rw [List.foldl_cons]
      split_ifs with hlt
      · obtain ⟨h1, h2⟩ := ih a
        exact ⟨h1.trans (le_of_lt hlt), fun i hi ↦ by
          rcases List.mem_cons.1 hi with rfl | has
          · exact h1
          · exact h2 i has⟩
      · obtain ⟨h1, h2⟩ := ih acc
        exact ⟨h1, fun i hi ↦ by
          rcases List.mem_cons.1 hi with rfl | has
          · exact h1.trans (not_lt.1 hlt)
          · exact h2 i has⟩
  intro i
  exact (hfold (List.finRange k') ⟨0, hk'⟩).2 i (List.mem_finRange i)

private theorem diameterApprox_bfs_fit (n c_id : ℕ) :
    (n + 2) ^ c_id * (min n n + 1) ≤ 2 ^ ((c_id + 4) * Nat.clog 2 (n + 2)) := by
  have h1 : (n + 2) ^ c_id * (min n n + 1) ≤ (n + 2) ^ (c_id + 4) := by
    rw [min_self, pow_add]
    refine Nat.mul_le_mul_left _ ?_
    have hpoly : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
    nlinarith
  exact h1.trans (pow_le_two_pow_mul_clog n (c_id + 4))

private theorem diameterApprox_bfs_fit' (n c_id D : ℕ) :
    (n + 2) ^ c_id * (min D n + 1) ≤ 2 ^ ((c_id + 4) * Nat.clog 2 (n + 2)) := by
  have hle : min D n + 1 ≤ n + 1 := by omega
  have h1 : (n + 2) ^ c_id * (min D n + 1) ≤ (n + 2) ^ (c_id + 4) := by
    rw [pow_add]
    refine Nat.mul_le_mul_left _ ?_
    have hpoly : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
    nlinarith
  exact h1.trans (pow_le_two_pow_mul_clog n (c_id + 4))

private theorem diameterApprox_sum_fit (n c_id : ℕ) :
    n + 2 ≤ 2 ^ ((c_id + 4) * Nat.clog 2 (n + 2)) := by
  have h1 : n + 2 ≤ (n + 2) ^ (c_id + 4) := by
    have : 1 ≤ c_id + 4 := by omega
    calc n + 2 = (n + 2) ^ 1 := (pow_one _).symm
      _ ≤ (n + 2) ^ (c_id + 4) := Nat.pow_le_pow_right (by omega) this
  exact h1.trans (pow_le_two_pow_mul_clog n (c_id + 4))

private theorem diameterApprox_bcast_fit (n c_id k : ℕ) :
    min k (n + 1) + 2 ≤ 2 ^ ((c_id + 4) * Nat.clog 2 (n + 2)) := by
  have h1 : min k (n + 1) + 2 ≤ (n + 2) ^ (c_id + 4) := by
    have hpoly : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
    have h4 : min k (n + 1) + 2 ≤ (n + 2) ^ 4 := by
      have : min k (n + 1) ≤ n + 1 := min_le_right _ _
      nlinarith
    have hle : (n + 2) ^ 4 ≤ (n + 2) ^ (c_id + 4) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact h4.trans hle
  exact h1.trans (pow_le_two_pow_mul_clog n (c_id + 4))

/-- Bandwidth `(c_id + 4) * Nat.clog 2 (n + 2)` for `diameterApproxProtocol`. -/
abbrev diameterApproxBandwidth (n c_id : ℕ) : ℕ :=
  (c_id + 4) * Nat.clog 2 (n + 2)

/-- Explicit formula for `diameterApproxBandwidth`. -/
theorem diameterApproxBandwidth_eq (n c_id : ℕ) :
    diameterApproxBandwidth n c_id = (c_id + 4) * Nat.clog 2 (n + 2) :=
  rfl

/-- Uniform deterministic `O(D + k)`-round `O(log n)`-bit `CONGEST` protocol for Lemma 3.1
(`lemma:diameter1`). -/
def diameterApproxProtocol (n c_id D k : ℕ) (hk : 1 ≤ k) :=
  let D' := min D n
  let k' := min k (n + 1)
  let hk' : 0 < k' := by omega
  let B := diameterApproxBandwidth n c_id
  have hB1 : 1 ≤ B := by
    have hc : 1 ≤ Nat.clog 2 (n + 2) := Nat.one_le_iff_ne_zero.2 fun h ↦ by
      have := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
      rw [h] at this; omega
    simp only [B, diameterApproxBandwidth]
    nlinarith
  let st1 : CongestProtocol B LocalMatchingInput _ (LocalMatchingInput × BFSTreeOutput) :=
    portComapInput (fun x : LocalMatchingInput ↦ (x, x.uid))
      (portCarry (bfsTreeProtocol ((n + 2) ^ c_id) D' B (diameterApprox_bfs_fit' n c_id D)))
  let st2 : CongestProtocol B (LocalMatchingInput × BFSTreeOutput) _
      ((LocalMatchingInput × BFSTreeOutput) × Option ℕ) :=
    portComapInput
      (fun p : LocalMatchingInput × BFSTreeOutput ↦
        (p, { inV' := p.1.inV', edgeInE' := p.1.edgeInE', side := p.2.side,
              matchedPort := p.1.matchedPort }))
      (portCarry (widenCongest hB1 layeredKonigProtocol))
  let st3 : CongestProtocol B ((LocalMatchingInput × BFSTreeOutput) × Option ℕ) _
      (((LocalMatchingInput × BFSTreeOutput) × Option ℕ) × (Fin k' → ℕ)) :=
    portComapInput
      (fun q : (LocalMatchingInput × BFSTreeOutput) × Option ℕ ↦
        (q, { depth := q.1.2.depth, parentPort := q.1.2.parentPort,
              vals := fun i : Fin k' ↦
                if q.1.1.inV' && q.1.2.side && (q.2 == some (2 * i.val + 1)) then 1 else 0 }))
      (portCarry (pipelinedSumProtocol D' k' n B (diameterApprox_sum_fit n c_id)))
  let st4 : CongestProtocol B
      (((LocalMatchingInput × BFSTreeOutput) × Option ℕ) × (Fin k' → ℕ)) _ Bool :=
    portMapOutput
      (fun r : (((LocalMatchingInput × BFSTreeOutput) × Option ℕ) × Option (Fin (k' + 1))) ↦
        let s := (r.2.map Fin.val).getD 1
        layerVertexCoverPred r.1.1.1.inV' r.1.1.2.side r.1.2 s)
      (portComapInput
        (fun w : ((LocalMatchingInput × BFSTreeOutput) × Option ℕ) × (Fin k' → ℕ) ↦
          let initVal : Option (Fin (k' + 1)) :=
            if w.1.1.2.depth = 0 then
              some ⟨(argminFin hk' w.2).val + 1, by omega⟩
            else none
          (w.1, { parentPort := w.1.1.2.parentPort, initVal := initVal }))
        (portCarry (treeBroadcastProtocol (k' + 1) B (diameterApprox_bcast_fit n c_id k))))
  portSeq (portSeq (portSeq st1 D' st2) (D' + 2 * k') st3) (D' + 2 * k' + (D' + k')) st4

/-- **Lemma 3.1 (`lemma:diameter1`)**: Let `G = (V, E)` be a connected bipartite graph of diameter
at most `D`, let `G'` be a subgraph of `G`, and let `k ≥ 1`. Given a matching `M` of `G'` with no
augmenting path of length at most `2k - 1`, there is a deterministic `CONGEST` algorithm using at
most `(c_id + 4) * Nat.clog 2 (n + 2)`-bit messages that computes a `(1 + 1/k)`-approximate
minimum vertex cover of `G'` in at most `3 * (D + k)` rounds. -/
theorem lemma_diameter1 (n c_id D k : ℕ) (hk : 1 ≤ k) :
    ∃ (B : ℕ) (S : Type) (P : CongestProtocol B LocalMatchingInput S Bool) (T : ℕ),
      B ≤ (c_id + 4) * Nat.clog 2 (n + 2) ∧
      T ≤ 3 * (D + k) ∧
      ∀ {V : Type*} [Fintype V] (_hcard : Fintype.card V = n)
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hconn : G.Connected) (_hdiam : G.diam ≤ D) (_hbip : G.IsBipartite)
        (N : PortNumbering G) (uid : V → ℕ) (_huid : ValidIDs c_id uid)
        (G' : G.Subgraph) (M : G'.spanningCoe.Subgraph)
        (_hM : M.IsMatching) (_hnoaug : HasNoShortAugmentingPath M (2 * k - 1)),
        let M_G : G.Subgraph := M.map (SimpleGraph.Hom.ofLE G'.spanningCoe_le)
        let x := mkLocalMatchingInput N uid G' M_G
        let C : Finset V := Finset.univ.filter fun u ↦ P.run N x T u = true
        IsApproxMVC G'.spanningCoe (1 + 1 / (k : ℝ)) C ∧ (∀ u ∈ C, u ∈ G'.verts) := by
  let D' := min D n
  let k' := min k (n + 1)
  have hk' : 0 < k' := by omega
  refine ⟨diameterApproxBandwidth n c_id, _, diameterApproxProtocol n c_id D k hk,
    D' + 2 * k' + (D' + k') + D', le_rfl, by omega, ?_⟩
  intro V _ hcard G _ hconn hdiam hbip N uid huid G' M hM hnoaug
  classical
  set M_G : G.Subgraph := M.map (SimpleGraph.Hom.ofLE G'.spanningCoe_le)
  set x := mkLocalMatchingInput N uid G' M_G
  set B := diameterApproxBandwidth n c_id
  have hB1 : 1 ≤ B := by
    have hc : 1 ≤ Nat.clog 2 (n + 2) := Nat.one_le_iff_ne_zero.2 fun h ↦ by
      have := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
      rw [h] at this; omega
    simp only [B, diameterApproxBandwidth]; nlinarith
  have hdiam' : G.diam ≤ D' := le_min hdiam (hcard ▸ diam_le_card hconn)
  have hU : ∀ u : V, uid u < (n + 2) ^ c_id := fun u ↦ by
    simpa only [← hcard] using huid.2 u
  -- Stage 1: BFS tree & bipartition.
  obtain ⟨ℓ, -, hℓ_spec, hℓ_bip⟩ := bfsTreeProtocol_spec N hconn
    (diameterApprox_bfs_fit' n c_id D) hdiam' huid.1 hU
  set bfsOut := (bfsTreeProtocol ((n + 2) ^ c_id) D' B (diameterApprox_bfs_fit' n c_id D)).run
    N uid D'
  set side : V → Bool := fun u ↦ (bfsOut u).side
  have hside_bip : ∀ u v : V, G'.Adj u v → side u ≠ side v :=
    fun u v huv ↦ hℓ_bip hbip u v (G'.adj_sub huv)
  -- Stage 2: Layered alternating BFS on `G'`.
  set lkIn : V → LayeredKonigInput := fun u ↦
    { inV' := (x u).inV', edgeInE' := (x u).edgeInE', side := side u,
      matchedPort := (x u).matchedPort }
  have hM_G_adj : ∀ u v : V, M_G.Adj u v ↔ M.Adj u v := by
    intro u v
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
    · intro hab; exact ⟨u, v, hab, rfl, rfl⟩
  have hvalid : ValidLayeredInput N G' side M lkIn := by
    refine ⟨hM, hside_bip, ?_, ?_, fun _ ↦ rfl, ?_, ?_⟩
    · intro u; exact mkLocalSubgraphInput_inV'_eq_true N uid G' u
    · intro u p; exact mkLocalSubgraphInput_edgeInE'_eq_true N uid G' u p
    · intro u
      dsimp only [lkIn, x]
      rw [mkLocalMatchingInput_matchedPort]
      split_ifs with hex
      · constructor
        · intro h; exact nomatch h
        · intro hnotM
          obtain ⟨p, hp⟩ := hex
          exact absurd (M.edge_vert ((hM_G_adj u _).1 hp)) hnotM
      · constructor
        · intro _ huM
          obtain ⟨w, hMuw, -⟩ := hM huM
          have hadjG : G.Adj u w := G'.adj_sub (M.adj_sub hMuw)
          let p : Fin (G.degree u) := N.port u ⟨w, hadjG⟩
          have hp_nb : ((N.port u).symm p).1 = w := by simp [p]
          exact hex ⟨p, (hM_G_adj u _).2 (hp_nb.symm ▸ hMuw)⟩
        · intro _; rfl
    · intro u q hq
      dsimp only [lkIn, x] at hq
      rw [mkLocalMatchingInput_matchedPort] at hq
      split_ifs at hq with hex
      have hspec := Classical.choose_spec hex
      have hqeq : q = (Classical.choose hex).val := (Option.some.inj hq).symm
      subst hqeq
      exact ⟨(Classical.choose hex).isLt, (hM_G_adj u _).1 hspec⟩
  set lay : V → Option ℕ := layeredKonigRaw.run N lkIn (2 * k')
  -- Stage 3: Pipelined sum of `|B'_i|` over the BFS tree.
  set sumIn : V → PipelinedSumInput k' := fun u ↦
    { depth := (bfsOut u).depth
      parentPort := (bfsOut u).parentPort
      vals := fun i : Fin k' ↦
        if (x u).inV' && side u && (lay u == some (2 * i.val + 1)) then 1 else 0 }
  have hsum_bound : ∀ i : Fin k', ∑ v : V, (sumIn v).vals i ≤ n := fun i ↦ by
    rw [← hcard]
    calc ∑ v : V, (sumIn v).vals i ≤ ∑ _v : V, 1 :=
          Finset.sum_le_sum fun v _ ↦ by dsimp only [sumIn]; split_ifs <;> omega
      _ = Fintype.card V := by simp
  have hdepth_root : (bfsOut ℓ).depth = 0 := by
    rw [(hℓ_spec ℓ).2.1, SimpleGraph.dist_self]
  have hpar_root : (bfsOut ℓ).parentPort = none := (hℓ_spec ℓ).2.2.2.1 rfl
  have hdepth_le : ∀ u : V, (bfsOut u).depth ≤ D' := fun u ↦ (hℓ_spec u).2.2.1
  have hpar_spec : ∀ u : V, u ≠ ℓ → ∃ p : Fin (G.degree u),
      (bfsOut u).parentPort = some p.val ∧ (bfsOut ((N.port u).symm p).1).depth + 1 =
        (bfsOut u).depth := by
    intro u hu
    obtain ⟨p, hp, hd⟩ := (hℓ_spec u).2.2.2.2 hu
    refine ⟨p, hp, ?_⟩
    rw [(hℓ_spec ((N.port u).symm p).1).2.1, (hℓ_spec u).2.1]
    exact hd
  set sumOut := (pipelinedSumProtocol D' k' n B (diameterApprox_sum_fit n c_id)).run
    N sumIn (D' + k')
  have hsum_root : ∀ i : Fin k', sumOut ℓ i =
      (Finset.univ.filter fun v : V ↦
        (x v).inV' = true ∧ side v = true ∧ lay v = some (2 * i.val + 1)).card := by
    intro i
    dsimp only [sumOut]
    rw [pipelinedSumProtocol_spec N (diameterApprox_sum_fit n c_id)
      (depth := fun u ↦ (bfsOut u).depth) (parentPort := fun u ↦ (bfsOut u).parentPort)
      hdepth_root hpar_root hdepth_le hpar_spec sumIn (fun _ ↦ rfl) (fun _ ↦ rfl) hsum_bound i]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [sumIn]
    by_cases h1 : (x v).inV' = true ∧ side v = true ∧ lay v = some (2 * i.val + 1)
    · simp [h1.1, h1.2.1, h1.2.2]
    · have hcond : ((x v).inV' && side v && (lay v == some (2 * i.val + 1))) = false := by
        cases hcond' : ((x v).inV' && side v && (lay v == some (2 * i.val + 1)))
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond'
          exact h1 ⟨hcond'.1.1, hcond'.1.2, hcond'.2⟩
      simp [h1, hcond]
  -- Stage 4: Broadcast `iStar + 1` from `ℓ`.
  set iStar : Fin k' := argminFin hk' (sumOut ℓ)
  set bcIn : V → TreeBroadcastInput (Fin (k' + 1)) := fun u ↦
    { parentPort := (bfsOut u).parentPort
      initVal := if (bfsOut u).depth = 0 then
        some ⟨(argminFin hk' (sumOut u)).val + 1, by omega⟩ else none }
  have hbc_root : (bcIn ℓ).initVal = some ⟨iStar.val + 1, by omega⟩ := by
    simp [bcIn, hdepth_root, iStar]
  have hbc_other : ∀ u : V, u ≠ ℓ → (bcIn u).initVal = none := by
    intro u hu
    have hpos : 0 < (bfsOut u).depth := by
      rw [(hℓ_spec u).2.1]; exact hconn.pos_dist_of_ne (Ne.symm hu)
    simp [bcIn, show (bfsOut u).depth ≠ 0 by omega]
  have hbc_all : ∀ u : V,
      (treeBroadcastProtocol (k' + 1) B (diameterApprox_bcast_fit n c_id k)).run N bcIn D' u =
        some ⟨iStar.val + 1, by omega⟩ := fun u ↦ by
    rw [treeBroadcastProtocol_run N (diameterApprox_bcast_fit n c_id k)]
    exact treeBroadcastRawProtocol_spec N (depth := fun u ↦ (bfsOut u).depth)
      (parentPort := fun u ↦ (bfsOut u).parentPort)
      hpar_spec hdepth_root ⟨iStar.val + 1, by omega⟩
      bcIn (fun _ ↦ rfl) hbc_root hbc_other u (hdepth_le u)
  -- Unfold the 4-stage `portSeq` run at every vertex `u`.
  have hrun_eq : ∀ u : V,
      (diameterApproxProtocol n c_id D k hk).run N x (D' + 2 * k' + (D' + k') + D') u =
        layerVertexCoverPred (x u).inV' (side u) (lay u) (iStar.val + 1) := by
    intro u
    unfold diameterApproxProtocol
    dsimp only
    rw [portSeq_run, portMapOutput_run, portComapInput_run, portCarry_run]
    have hst1 : ∀ v,
        (portComapInput (fun y : LocalMatchingInput ↦ (y, y.uid))
          (portCarry (bfsTreeProtocol ((n + 2) ^ c_id) D' B
            (diameterApprox_bfs_fit' n c_id D)))).run N x D' v = (x v, bfsOut v) := fun v ↦ by
      rw [portComapInput_run, portCarry_run]
      rfl
    have hst2 : ∀ v,
        (portSeq
          (portComapInput (fun y : LocalMatchingInput ↦ (y, y.uid))
            (portCarry (bfsTreeProtocol ((n + 2) ^ c_id) D' B (diameterApprox_bfs_fit' n c_id D))))
          D'
          (portComapInput
            (fun p : LocalMatchingInput × BFSTreeOutput ↦
              (p, { inV' := p.1.inV', edgeInE' := p.1.edgeInE', side := p.2.side,
                    matchedPort := p.1.matchedPort }))
            (portCarry (widenCongest hB1 layeredKonigProtocol)))).run N x (D' + 2 * k') v =
          ((x v, bfsOut v), lay v) := fun v ↦ by
      rw [portSeq_run, show (portComapInput (fun y : LocalMatchingInput ↦ (y, y.uid))
        (portCarry (bfsTreeProtocol ((n + 2) ^ c_id) D' B
          (diameterApprox_bfs_fit' n c_id D)))).run N x D' = fun w ↦ (x w, bfsOut w) from
        funext hst1, portComapInput_run, portCarry_run, widenCongest_run, layeredKonigProtocol_run]
      rfl
    have hst3 : ∀ v,
        (portSeq
          (portSeq
            (portComapInput (fun y : LocalMatchingInput ↦ (y, y.uid))
              (portCarry (bfsTreeProtocol ((n + 2) ^ c_id) D' B
                (diameterApprox_bfs_fit' n c_id D))))
            D'
            (portComapInput
              (fun p : LocalMatchingInput × BFSTreeOutput ↦
                (p, { inV' := p.1.inV', edgeInE' := p.1.edgeInE', side := p.2.side,
                      matchedPort := p.1.matchedPort }))
              (portCarry (widenCongest hB1 layeredKonigProtocol))))
          (D' + 2 * k')
          (portComapInput
            (fun q : (LocalMatchingInput × BFSTreeOutput) × Option ℕ ↦
              (q, { depth := q.1.2.depth, parentPort := q.1.2.parentPort,
                    vals := fun i : Fin k' ↦
                      if q.1.1.inV' && q.1.2.side && (q.2 == some (2 * i.val + 1)) then 1
                      else 0 }))
            (portCarry (pipelinedSumProtocol D' k' n B
              (diameterApprox_sum_fit n c_id))))).run N x (D' + 2 * k' + (D' + k')) v =
          (((x v, bfsOut v), lay v), sumOut v) := fun v ↦ by
      rw [portSeq_run, show _ = fun w ↦ ((x w, bfsOut w), lay w) from funext hst2,
        portComapInput_run, portCarry_run]
      rfl
    have hst3_fn : _ = fun w ↦ (((x w, bfsOut w), lay w), sumOut w) := funext hst3
    rw [hst3_fn]
    have hbc_u := hbc_all u
    change layerVertexCoverPred (x u).inV' (side u) (lay u)
      ((((treeBroadcastProtocol (k' + 1) B (diameterApprox_bcast_fit n c_id k)).run N bcIn D' u).map
        Fin.val).getD 1) = _
    rw [hbc_u]
    rfl
  -- Assemble validity, approximation bound, and `C ⊆ G'.verts`.
  have hC_eq : (Finset.univ.filter fun u : V ↦
      (diameterApproxProtocol n c_id D k hk).run N x (D' + 2 * k' + (D' + k') + D') u = true) =
      (Finset.univ.filter fun u : V ↦
        layerVertexCoverPred (x u).inV' (side u) (lay u) (iStar.val + 1) = true) := by
    ext u; simp [hrun_eq u]
  dsimp only
  rw [hC_eq]
  have hvc := layerVertexCover_isVertexCover N hvalid (by omega : 1 ≤ iStar.val + 1)
    (by omega : iStar.val + 1 ≤ k')
  have hmin : ∀ i : Fin k',
      (Finset.univ.filter fun v : V ↦
        (lkIn v).inV' = true ∧ side v = true ∧ lay v = some (2 * iStar.val + 1)).card ≤
      (Finset.univ.filter fun v : V ↦
        (lkIn v).inV' = true ∧ side v = true ∧ lay v = some (2 * i.val + 1)).card := by
    intro i
    have h1 : sumOut ℓ iStar ≤ sumOut ℓ i := argminFin_spec hk' (sumOut ℓ) i
    rw [hsum_root iStar, hsum_root i] at h1
    exact h1
  have hcard_bd := layerVertexCover_card_bound N hvalid hk
    (by omega : k' = min k (Fintype.card V + 1)) hnoaug iStar hmin
  refine ⟨⟨hvc, hcard_bd⟩, fun u hu ↦ ?_⟩
  have hpred := (Finset.mem_filter.1 hu).2
  have huV : (x u).inV' = true := by
    cases h : (x u).inV' <;> simp [layerVertexCoverPred, h] at hpred ⊢
  exact (hvalid.2.2.1 u).1 huV

end Papers.arxiv_2011_10014
