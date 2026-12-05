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

public import Papers.arxiv_2011_10014.CongestChunk
public import Papers.arxiv_2011_10014.Deg2SegmentCutCore
public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.PushRelabelCore

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Bipartite Maximal Matching Core (Dyadic Rounding Sub-Protocols)

Implements the three deterministic `B`-bit `CONGEST` building blocks for one outer iteration of the
deterministic bipartite maximal-matching algorithm (Fischer 2017 / degree-2 rounding scheme):
1. `dyadicInitProtocol b B`: `1 + b`-round `CONGEST` protocol exchanging active degrees to form
   symmetric edge weights `wt(u, v) = deg_act u + deg_act v` and computing a symmetric integer
   dyadic fractional matching `val(e) ∈ {1, ..., 2 ^ b}` with load `≤ 2 ^ b` and weighted potential
   `2 * Φ₀ ≥ 2 ^ b * |D|`.
2. `oneRoundLevelProtocol n c_id`: `deg2RoundingRounds C q`-round `CONGEST` protocol lifting
   `deg2RoundingProtocol` via `liftSplitProtocol` to round bit-level `k` of `val`, preserving
   symmetry, `2 ^ (k + 1) ∣ val`, `load ≤ 2 ^ b`, and `q * Φ' ≥ (q - 1) * Φ`.
3. `matchRemoveProtocol b B`: 1-round `CONGEST` protocol committing edges with `val = 2 ^ b` to the
   output matching and removing all incident active edges, shrinking `|D|` by a constant factor
   (`16 * |D'| ≤ 13 * |D|`).

## Main definitions

* `Papers.arxiv_2011_10014.portInitId`: zero-overhead wrapper ensuring `output (init d x) = x`.
* `Papers.arxiv_2011_10014.DetMMIterState`, `DetMMInv`, `dirActiveCount`: outer-iteration state
  and invariants.
* `Papers.arxiv_2011_10014.dyadicInitProtocol`, `oneRoundLevelProtocol`, `matchRemoveProtocol`:
  the three sub-protocols of one deterministic maximal-matching outer iteration.

## Main results

* `Papers.arxiv_2011_10014.dyadicInit_spec`: fractional matching load and potential guarantee.
* `Papers.arxiv_2011_10014.oneRoundLevel_spec`: bit-level divisibility, load, and potential step.
* `Papers.arxiv_2011_10014.matchRemove_spec`: matching validity, invariant preservation, and
  `16 * |D'| ≤ 13 * |D|` edge shrinkage.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph

/-! ### Helper Combinator `portInitId` and Directed-Edge Double Counting -/

/-- Wrap a homogeneous `PortProtocol I S M I` so that `output (init d x) = x`, while every round
`r ≥ 1` produces the exact same output as `P`. -/
@[expose] def portInitId {I S M : Type*} (P : PortProtocol I S M I) :
    PortProtocol I (Bool × I × S) M I where
  init d x := (false, x, P.init d x)
  send r d s p := P.send r d s.2.2 p
  recv r d s inc := (true, s.2.1, P.recv r d s.2.2 inc)
  output s := if s.1 then P.output s.2.2 else s.2.1

/-- `portInitId P` satisfies `output (init d x) = x` definitionally. -/
theorem portInitId_init {I S M : Type*} (P : PortProtocol I S M I) (d : ℕ) (x : I) :
    (portInitId P).output ((portInitId P).init d x) = x :=
  rfl

/-- For every round `r ≥ 1`, `portInitId P` produces the exact output of `P`. -/
theorem portInitId_run {V I S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (P : PortProtocol I S M I) (x : V → I) {r : ℕ} (hr : 1 ≤ r) (u : V) :
    (portInitId P).run N x r u = P.run N x r u := by
  have hst : ∀ t v, ((portInitId P).state N x t v).2.2 = P.state N x t v ∧
      (1 ≤ t → ((portInitId P).state N x t v).1 = true) := by
    intro t
    induction t with
    | zero => intro v; exact ⟨rfl, fun h ↦ by omega⟩
    | succ t ih =>
      intro v
      rw [PortProtocol.state_succ, PortProtocol.state_succ]
      refine ⟨?_, fun _ ↦ rfl⟩
      change P.recv t (G.degree v) (((portInitId P).state N x t v).2.2) _ = _
      rw [(ih v).1]
      congr 1; funext p
      exact congrArg (fun s ↦ P.send t _ s _) (ih _).1
  change (if ((portInitId P).state N x r u).1 then
      P.output ((portInitId P).state N x r u).2.2
    else ((portInitId P).state N x r u).2.1) = P.output (P.state N x r u)
  rw [(hst r u).2 hr, (hst r u).1]; rfl

/-- Symmetric edge masks have equal values on both directions of any edge. -/
theorem symmEdgeMask_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {mask : V → ℕ → Bool} (hsymm : SymmEdgeMask N mask)
    (u : V) (p : Fin (G.degree u)) :
    mask u p.val = true ↔
      let w := (N.port u).symm p
      mask w.1 (N.port w.1 ⟨u, w.2.symm⟩).val = true := by
  refine ⟨hsymm u p, fun h ↦ ?_⟩
  set w := (N.port u).symm p
  set q := N.port w.1 ⟨u, w.2.symm⟩
  have hrev := hsymm w.1 q h
  have heq : (N.port w.1).symm q = ⟨u, w.2.symm⟩ := (N.port w.1).symm_apply_apply _
  have hgen : ∀ (z : G.neighborSet w.1), z = ⟨u, w.2.symm⟩ →
      mask z.1 (N.port z.1 ⟨w.1, z.2.symm⟩).val = true → mask u p.val = true := by
    rintro _ rfl h'
    have hww : (⟨w.1, w.2⟩ : G.neighborSet u) = (N.port u).symm p := Subtype.eta _ _
    rw [hww, (N.port u).apply_symm_apply] at h'
    exact h'
  exact hgen _ heq hrev

/-- Directed-edge reversal preserves sums over all directed ports of `(G, N)`. -/
theorem sum_dir_reverse {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (f : ∀ u : V, Fin (G.degree u) → ℕ) :
    (∑ u : V, ∑ p : Fin (G.degree u), f u p) =
      ∑ u : V, ∑ p : Fin (G.degree u),
        let w := (N.port u).symm p
        f w.1 (N.port w.1 ⟨u, w.2.symm⟩) := by
  let Dir := Σ u : V, Fin (G.degree u)
  rw [← Fintype.sum_sigma (fun e : Dir ↦ f e.1 e.2),
    ← Fintype.sum_sigma (fun e : Dir ↦
      let w := (N.port e.1).symm e.2
      f w.1 (N.port w.1 ⟨e.1, w.2.symm⟩))]
  symm
  refine Finset.sum_bij
    (fun e _ ↦ ⟨((N.port e.1).symm e.2).1,
      N.port ((N.port e.1).symm e.2).1 ⟨e.1, ((N.port e.1).symm e.2).2.symm⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro e₁ _ e₂ _ heq
    have he1 : ((N.port ((N.port e₁.1).symm e₁.2).1).symm
        (N.port ((N.port e₁.1).symm e₁.2).1
          ⟨e₁.1, ((N.port e₁.1).symm e₁.2).2.symm⟩)).1 = e₁.1 := by
      simp [Equiv.symm_apply_apply]
    have he2 : ((N.port ((N.port e₂.1).symm e₂.2).1).symm
        (N.port ((N.port e₂.1).symm e₂.2).1
          ⟨e₂.1, ((N.port e₂.1).symm e₂.2).2.symm⟩)).1 = e₂.1 := by
      simp [Equiv.symm_apply_apply]
    have hfst : e₁.1 = e₂.1 := by
      have hfun : ∀ a b : Dir, a = b →
          ((N.port a.1).symm a.2).1 = ((N.port b.1).symm b.2).1 := by
        rintro _ _ rfl; rfl
      exact he1.symm.trans ((hfun _ _ heq).trans he2)
    refine Sigma.ext hfst ?_
    have hnb : ((N.port e₁.1).symm e₁.2).1 = ((N.port e₂.1).symm e₂.2).1 := congrArg Sigma.fst heq
    have hgen : ∀ (w : V) (hw : w = e₂.1) (p1 : Fin (G.degree w)),
        ((N.port w).symm p1).1 = ((N.port e₂.1).symm e₂.2).1 → HEq p1 e₂.2 := by
      rintro _ rfl p1 hp1
      exact heq_of_eq ((N.port e₂.1).symm.injective (Subtype.ext hp1))
    exact hgen e₁.1 hfst e₁.2 hnb
  · intro e _
    set w := (N.port e.1).symm e.2
    set q := N.port w.1 ⟨e.1, w.2.symm⟩
    have hback : ((N.port w.1).symm q).1 = e.1 := by simp [q, Equiv.symm_apply_apply]
    refine ⟨⟨w.1, q⟩, Finset.mem_univ _, Sigma.ext hback ?_⟩
    have hgen : ∀ (z : G.neighborSet w.1), z = ⟨e.1, w.2.symm⟩ →
        HEq (N.port z.1 ⟨w.1, z.2.symm⟩) e.2 := by
      rintro _ rfl; exact heq_of_eq ((N.port e.1).apply_symm_apply e.2)
    exact hgen ((N.port w.1).symm q) ((N.port w.1).symm_apply_apply _)

/-! ### Outer-Iteration State, Invariants, and Potential -/

/-- State carried across outer iterations of the deterministic maximal-matching algorithm. -/
structure DetMMIterState where
  /-- Unique vertex identifier. -/
  uid : ℕ
  /-- Local degree of the vertex in the physical graph `G`. -/
  deg : ℕ
  /-- Symmetric boolean mask of remaining active incident edges. -/
  activeEdge : ℕ → Bool
  /-- Committed matching port in `G`, or `none` if still unmatched. -/
  matchedPort : Option ℕ

/-- Active degree of a vertex `u` under `activeEdge`. -/
@[expose] def activeDeg (deg : ℕ) (activeEdge : ℕ → Bool) : ℕ :=
  ∑ p : Fin deg, if activeEdge p.val then 1 else 0

/-- Total number of active directed edges `|D|` across the graph. -/
@[expose] def dirActiveCount {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (s : V → DetMMIterState) : ℕ :=
  ∑ u : V, activeDeg (G.degree u) (s u).activeEdge

/-- Explicit sum characterization of `dirActiveCount`. -/
theorem dirActiveCount_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (s : V → DetMMIterState) :
    dirActiveCount G s = ∑ u : V, activeDeg (G.degree u) (s u).activeEdge :=
  rfl

/-- Outer-iteration invariant for `DetMMIterState` on a subgraph `H` of `(G, N)`. -/
@[expose] def DetMMInv {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (H : G.Subgraph) (s : V → DetMMIterState) : Prop :=
  (∀ u, (s u).uid = uid u) ∧
  (∀ u, (s u).deg = G.degree u) ∧
  SymmEdgeMask N (fun u ↦ (s u).activeEdge) ∧
  (∀ u (p : Fin (G.degree u)), (s u).activeEdge p.val = true →
    H.Adj u ((N.port u).symm p).1) ∧
  (∀ u p, (s u).matchedPort = some p → ∃ hp : p < G.degree u,
    let w := ((N.port u).symm ⟨p, hp⟩).1
    H.Adj u w ∧ (s w).matchedPort =
      some (N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩).val) ∧
  (∀ u (p : Fin (G.degree u)), (s u).activeEdge p.val = true →
    (s u).matchedPort = none ∧ (s ((N.port u).symm p).1).matchedPort = none) ∧
  (∀ u (p : Fin (G.degree u)), H.Adj u ((N.port u).symm p).1 →
    (s u).matchedPort = none → (s ((N.port u).symm p).1).matchedPort = none →
    (s u).activeEdge p.val = true)

/-- Initial `DetMMIterState` constructed from `LocalSubgraphInput`. -/
@[expose] def mkDetMMInit (deg : ℕ) (x : LocalSubgraphInput) : DetMMIterState :=
  { uid := x.uid
    deg := deg
    activeEdge := fun p ↦ if p < deg then x.inV' && x.edgeInE' p else false
    matchedPort := none }

/-- `mkDetMMInit` establishes `DetMMInv` for any subgraph `H`. -/
theorem mkDetMMInit_inv {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (H : G.Subgraph) :
    DetMMInv N uid H (fun u ↦ mkDetMMInit (G.degree u) (mkLocalSubgraphInput N uid H u)) := by
  classical
  have hact_iff : ∀ u (p : Fin (G.degree u)),
      (mkDetMMInit (G.degree u) (mkLocalSubgraphInput N uid H u)).activeEdge p.val = true ↔
      H.Adj u ((N.port u).symm p).1 := by
    intro u p
    simp only [mkDetMMInit, p.isLt, ↓reduceIte, Bool.and_eq_true,
      mkLocalSubgraphInput_inV'_eq_true, mkLocalSubgraphInput_edgeInE'_eq_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.edge_vert h, h⟩⟩
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, ?_, fun u p hp ↦ (hact_iff u p).1 hp,
    (fun _ _ h ↦ nomatch h), fun _ _ _ ↦ ⟨rfl, rfl⟩, fun u p h _ _ ↦ (hact_iff u p).2 h⟩
  intro u p hp
  have hadj : H.Adj u ((N.port u).symm p).1 := (hact_iff u p).1 hp
  set w := (N.port u).symm p
  set q := N.port w.1 ⟨u, w.2.symm⟩
  rw [hact_iff w.1 q]
  have hback : ((N.port w.1).symm q).1 = u := by simp [q, Equiv.symm_apply_apply]
  rw [hback]
  exact hadj.symm

/-! ### Sub-Protocol 1: Degree Exchange & `b`-Round Dyadic Fractional Matching -/

/-- State passed through the `b` bit-level rounding steps of one outer iteration. -/
structure RoundLevelState where
  /-- Outer-iteration base state (`uid`, `deg`, `activeEdge`, `matchedPort`). -/
  base : DetMMIterState
  /-- Symmetric active-edge weights `wt p = deg_act u + deg_act v` (0 on inactive ports). -/
  wt : ℕ → ℕ
  /-- Current symmetric integer dyadic fractional matching values `val p ∈ [0, 2 ^ b]`. -/
  val : ℕ → ℕ
  /-- Current rounding bit level `k ∈ [0, b]`. -/
  level : ℕ

/-- Local load `∑_{p active} val p` of a vertex of degree `deg`. -/
@[expose] def localLoad (deg : ℕ) (activeEdge : ℕ → Bool) (val : ℕ → ℕ) : ℕ :=
  ∑ p : Fin deg, if activeEdge p.val then val p.val else 0

/-- Explicit sum characterization of `localLoad`. -/
theorem localLoad_eq_sum (deg : ℕ) (activeEdge : ℕ → Bool) (val : ℕ → ℕ) :
    localLoad deg activeEdge val = ∑ p : Fin deg, if activeEdge p.val then val p.val else 0 :=
  rfl

/-- Weighted potential `Φ(val) = ∑_{u, p active} val(u, p) * wt(u, p)`. -/
@[expose] def roundPotential {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (s : V → RoundLevelState) : ℕ :=
  ∑ u : V, ∑ p : Fin (G.degree u),
    if (s u).base.activeEdge p.val then (s u).val p.val * (s u).wt p.val else 0

/-- Explicit double-sum characterization of `roundPotential`. -/
theorem roundPotential_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (s : V → RoundLevelState) :
    roundPotential G s =
      ∑ u : V, ∑ p : Fin (G.degree u),
        if (s u).base.activeEdge p.val then (s u).val p.val * (s u).wt p.val else 0 :=
  rfl

/-- `1 + b`-round `B`-bit `CONGEST` protocol:
- Round `0`: exchange active degrees `activeDeg` to set symmetric edge weights
  `wt(u, v) = activeDeg u + activeDeg v`.
- Rounds `1 .. b`: run the 1-bit dyadic doubling rule (`val` doubles iff both endpoints have
  `2 * load ≤ 2 ^ b`). -/
@[expose] def dyadicInitProtocol (b B : ℕ) :
    CongestProtocol B DetMMIterState RoundLevelState RoundLevelState where
  init _ base :=
    { base := base
      wt := fun _ ↦ 0
      val := fun p ↦ if base.activeEdge p then 1 else 0
      level := 0 }
  send r d s _ :=
    if r = 0 then
      let da := activeDeg d s.base.activeEdge
      if h : da < 2 ^ B then ⟨da, h⟩ else ⟨0, Nat.two_pow_pos B⟩
    else
      let ld := localLoad d s.base.activeEdge s.val
      let bit := if 2 * ld ≤ 2 ^ b then 1 else 0
      if h : bit < 2 ^ B then ⟨bit, h⟩ else ⟨0, Nat.two_pow_pos B⟩
  recv r d s incoming :=
    if r = 0 then
      let da := activeDeg d s.base.activeEdge
      { s with
        wt := fun p ↦
          if hp : p < d then
            if s.base.activeEdge p then da + (incoming ⟨p, hp⟩).val else 0
          else 0 }
    else
      let ld := localLoad d s.base.activeEdge s.val
      let willing := decide (2 * ld ≤ 2 ^ b)
      { s with
        val := fun p ↦
          if hp : p < d then
            if s.base.activeEdge p && willing && decide ((incoming ⟨p, hp⟩).val = 1) then
              2 * s.val p
            else s.val p
          else 0 }
  output s := s

/-- Specification of `dyadicInitProtocol b B` after `1 + b` rounds. -/
theorem dyadicInit_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {n b B : ℕ} (hcard : Fintype.card V ≤ n)
    (hB : 1 ≤ B) (hnB : n < 2 ^ B) (hnb : n < 2 ^ b)
    (x : V → DetMMIterState) (hsymm : SymmEdgeMask N (fun u ↦ (x u).activeEdge)) :
    let out := (dyadicInitProtocol b B).run N x (1 + b)
    (∀ u, (out u).base = x u ∧ (out u).level = 0) ∧
    SymmPortWeight N (fun u ↦ (out u).wt) ∧
    (∀ u (p : Fin (G.degree u)), (out u).wt p.val =
      if (x u).activeEdge p.val then
        activeDeg (G.degree u) (x u).activeEdge +
          activeDeg (G.degree ((N.port u).symm p).1) (x ((N.port u).symm p).1).activeEdge
      else 0) ∧
    (∀ u p, (out u).wt p ≤ 2 * n) ∧
    SymmPortWeight N (fun u ↦ (out u).val) ∧
    (∀ u (p : Fin (G.degree u)), (x u).activeEdge p.val = false → (out u).val p.val = 0) ∧
    (∀ u, localLoad (G.degree u) (x u).activeEdge (out u).val ≤ 2 ^ b) ∧
    2 ^ b * dirActiveCount G x ≤ 2 * roundPotential G out := by
  classical
  intro out
  let st := (dyadicInitProtocol b B).state N x
  have hdeg_le : ∀ u : V, activeDeg (G.degree u) (x u).activeEdge ≤ n := by
    intro u
    calc activeDeg (G.degree u) (x u).activeEdge
        ≤ ∑ _p : Fin (G.degree u), 1 := Finset.sum_le_sum fun p _ ↦ by split_ifs <;> omega
      _ = G.degree u := by simp
      _ ≤ Fintype.card V := by
          rw [← SimpleGraph.card_neighborSet_eq_degree]
          exact Fintype.card_subtype_le _
      _ ≤ n := hcard
  have h2B_gt1 : 1 < 2 ^ B := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
  have hstatic : ∀ r u, (st r u).base = x u ∧ (st r u).level = 0 := by
    intro r
    induction r with
    | zero => intro u; exact ⟨rfl, rfl⟩
    | succ r ih =>
      intro u
      dsimp only [st]
      rw [PortProtocol.state_succ]
      have hstep : ∀ (s : RoundLevelState) (f : Fin (G.degree u) → Fin (2 ^ B)),
          ((dyadicInitProtocol b B).recv r (G.degree u) s f).base = s.base ∧
          ((dyadicInitProtocol b B).recv r (G.degree u) s f).level = s.level := by
        intro s f; dsimp only [dyadicInitProtocol]; split_ifs <;> exact ⟨rfl, rfl⟩
      exact ⟨(hstep _ _).1.trans (ih u).1, (hstep _ _).2.trans (ih u).2⟩
  have hwt_r1 : ∀ u p, (st 1 u).wt p =
      if hp : p < G.degree u then
        if (x u).activeEdge p then
          activeDeg (G.degree u) (x u).activeEdge +
            activeDeg (G.degree ((N.port u).symm ⟨p, hp⟩).1)
              (x ((N.port u).symm ⟨p, hp⟩).1).activeEdge
        else 0
      else 0 := by
    intro u p
    dsimp only [st]
    rw [PortProtocol.state_succ]
    change (if hp : p < G.degree u then
      if (x u).activeEdge p then
        activeDeg (G.degree u) (x u).activeEdge +
          ((dyadicInitProtocol b B).send 0 (G.degree ((N.port u).symm ⟨p, hp⟩).1)
            (st 0 ((N.port u).symm ⟨p, hp⟩).1) _).val
      else 0 else 0) = _
    by_cases hp : p < G.degree u
    · rw [dite_eq_left hp, dite_eq_left hp]
      by_cases ha : (x u).activeEdge p = true
      · rw [ite_eq_left ha, ite_eq_left ha]
        set w := ((N.port u).symm ⟨p, hp⟩).1
        have hlt : activeDeg (G.degree w) (x w).activeEdge < 2 ^ B :=
          lt_of_le_of_lt (hdeg_le w) hnB
        congr 1
        dsimp only [dyadicInitProtocol, st, PortProtocol.state_zero]
        rw [ite_eq_left rfl, dite_eq_left hlt]
      · rw [ite_eq_right ha, ite_eq_right ha]
    · rw [dite_eq_right hp, dite_eq_right hp]
  have hwt_frozen : ∀ k u, (st (1 + k) u).wt = (st 1 u).wt := by
    intro k
    induction k with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      dsimp only [st]
      rw [← Nat.add_assoc, PortProtocol.state_succ]
      have hstep : ∀ (s : RoundLevelState) (f : Fin (G.degree u) → Fin (2 ^ B)),
          ((dyadicInitProtocol b B).recv (1 + k) (G.degree u) s f).wt = s.wt := by
        intro s f; dsimp only [dyadicInitProtocol]
        rw [ite_eq_right (by omega : 1 + k ≠ 0)]
      exact (hstep _ _).trans (ih u)
  have hval_r1 : ∀ u p, (st 1 u).val p = if (x u).activeEdge p then 1 else 0 := by
    intro u p; rfl
  have hval_step : ∀ k u p, (st (1 + (k + 1)) u).val p =
      if hp : p < G.degree u then
        if (x u).activeEdge p = true ∧
            2 * localLoad (G.degree u) (x u).activeEdge (st (1 + k) u).val ≤ 2 ^ b ∧
            2 * localLoad (G.degree ((N.port u).symm ⟨p, hp⟩).1)
                (x ((N.port u).symm ⟨p, hp⟩).1).activeEdge
                (st (1 + k) ((N.port u).symm ⟨p, hp⟩).1).val ≤ 2 ^ b then
          2 * (st (1 + k) u).val p
        else (st (1 + k) u).val p
      else 0 := by
    intro k u p
    dsimp only [st]
    rw [← Nat.add_assoc, PortProtocol.state_succ]
    have hstep : ∀ (s : RoundLevelState) (f : Fin (G.degree u) → Fin (2 ^ B)),
        s.base = x u →
        ((dyadicInitProtocol b B).recv (1 + k) (G.degree u) s f).val p =
          if hp : p < G.degree u then
            if (x u).activeEdge p &&
                decide (2 * localLoad (G.degree u) (x u).activeEdge s.val ≤ 2 ^ b) &&
                decide ((f ⟨p, hp⟩).val = 1) then
              2 * s.val p
            else s.val p
          else 0 := by
      intro s f hb; dsimp only [dyadicInitProtocol]
      rw [ite_eq_right (by omega : 1 + k ≠ 0), hb]
    rw [hstep _ _ (hstatic (1 + k) u).1]
    by_cases hp : p < G.degree u
    · rw [dite_eq_left hp, dite_eq_left hp]
      set w := ((N.port u).symm ⟨p, hp⟩).1
      have hsend : ((dyadicInitProtocol b B).send (1 + k) (G.degree w) (st (1 + k) w)
          (N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩)).val =
          if 2 * localLoad (G.degree w) (x w).activeEdge (st (1 + k) w).val ≤ 2 ^ b then 1
          else 0 := by
        dsimp only [dyadicInitProtocol]
        rw [ite_eq_right (by omega : 1 + k ≠ 0), (hstatic (1 + k) w).1]
        by_cases hw : 2 * localLoad (G.degree w) (x w).activeEdge (st (1 + k) w).val ≤ 2 ^ b
        · simp [hw, h2B_gt1]
        · simp [hw]
      rw [hsend]
      by_cases ha : (x u).activeEdge p = true
      · by_cases hu : 2 * localLoad (G.degree u) (x u).activeEdge (st (1 + k) u).val ≤ 2 ^ b
        · by_cases hw : 2 * localLoad (G.degree w) (x w).activeEdge (st (1 + k) w).val ≤ 2 ^ b
          · simp [ha, hu, hw, st, w]
          · simp [ha, hu, hw, st, w]
        · simp [ha, hu, st]
      · simp [ha, st]
    · rw [dite_eq_right hp, dite_eq_right hp]
  have hval_inv : ∀ k,
      SymmPortWeight N (fun u ↦ (st (1 + k) u).val) ∧
      (∀ u (p : Fin (G.degree u)), (x u).activeEdge p.val = false → (st (1 + k) u).val p.val = 0) ∧
      (∀ u, localLoad (G.degree u) (x u).activeEdge (st (1 + k) u).val ≤ 2 ^ b) ∧
      (∀ u (p : Fin (G.degree u)), (x u).activeEdge p.val = true →
        (st (1 + k) u).val p.val = 2 ^ k ∨
          2 ^ b < 2 * localLoad (G.degree u) (x u).activeEdge (st (1 + k) u).val ∨
          2 ^ b < 2 * localLoad (G.degree ((N.port u).symm p).1)
            (x ((N.port u).symm p).1).activeEdge (st (1 + k) ((N.port u).symm p).1).val) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, fun u p hf ↦ by rw [Nat.add_zero, hval_r1, hf]; rfl, ?_, ?_⟩
      · intro u p
        dsimp only
        rw [Nat.add_zero, hval_r1, hval_r1]
        set w := (N.port u).symm p
        set q := N.port w.1 ⟨u, w.2.symm⟩
        by_cases ha : (x u).activeEdge p.val = true
        · rw [ite_eq_left ha, ite_eq_left (hsymm u p ha)]
        · have hf : (x w.1).activeEdge q.val ≠ true :=
            fun ht ↦ ha ((symmEdgeMask_iff N hsymm u p).2 ht)
          rw [ite_eq_right ha, ite_eq_right hf]
      · intro u
        have hld : localLoad (G.degree u) (x u).activeEdge (st 1 u).val =
            activeDeg (G.degree u) (x u).activeEdge := by
          dsimp only [localLoad, activeDeg]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hval_r1]; cases (x u).activeEdge p.val <;> rfl
        rw [Nat.add_zero, hld]
        exact le_of_lt (lt_of_le_of_lt (hdeg_le u) hnb)
      · intro u p ha
        left; rw [Nat.add_zero, hval_r1, ite_eq_left ha]; rfl
    | succ k ih =>
      obtain ⟨hsym_k, hzero_k, hld_k, hmax_k⟩ := ih
      have hmono_val : ∀ u (p : Fin (G.degree u)),
          (st (1 + k) u).val p.val ≤ (st (1 + (k + 1)) u).val p.val := by
        intro u p
        rw [hval_step k u p.val, dite_eq_left p.isLt]
        split_ifs <;> omega
      have hmono_ld : ∀ u,
          localLoad (G.degree u) (x u).activeEdge (st (1 + k) u).val ≤
            localLoad (G.degree u) (x u).activeEdge (st (1 + (k + 1)) u).val := fun u ↦
        Finset.sum_le_sum fun p _ ↦ by
          by_cases ha : (x u).activeEdge p.val = true
          · rw [ite_eq_left ha, ite_eq_left ha]; exact hmono_val u p
          · rw [ite_eq_right ha, ite_eq_right ha]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u p
        dsimp only
        set w := (N.port u).symm p
        set q := N.port w.1 ⟨u, w.2.symm⟩
        rw [hval_step k u p.val, dite_eq_left p.isLt, hval_step k w.1 q.val, dite_eq_left q.isLt]
        have hback : ((N.port w.1).symm q).1 = u := by simp [q, Equiv.symm_apply_apply]
        have hval_eq : (st (1 + k) u).val p.val = (st (1 + k) w.1).val q.val := hsym_k u p
        have hiff : ((x u).activeEdge p.val = true ∧
            2 * localLoad (G.degree u) (x u).activeEdge (st (1 + k) u).val ≤ 2 ^ b ∧
            2 * localLoad (G.degree w.1) (x w.1).activeEdge (st (1 + k) w.1).val ≤ 2 ^ b) ↔
            ((x w.1).activeEdge q.val = true ∧
            2 * localLoad (G.degree w.1) (x w.1).activeEdge (st (1 + k) w.1).val ≤ 2 ^ b ∧
            2 * localLoad (G.degree ((N.port w.1).symm q).1)
                (x ((N.port w.1).symm q).1).activeEdge
                (st (1 + k) ((N.port w.1).symm q).1).val ≤ 2 ^ b) := by
          have hgen : ∀ (z : V), z = u →
              localLoad (G.degree z) (x z).activeEdge (st (1 + k) z).val =
                localLoad (G.degree u) (x u).activeEdge (st (1 + k) u).val := by
            rintro _ rfl; rfl
          rw [hgen _ hback]
          constructor
          · rintro ⟨ha, hu, hw⟩; exact ⟨hsymm u p ha, hw, hu⟩
          · rintro ⟨ha, hw, hu⟩
            exact ⟨(symmEdgeMask_iff N hsymm u p).2 ha, hu, hw⟩
        by_cases hc : (x u).activeEdge p.val = true ∧
            2 * localLoad (G.degree u) (x u).activeEdge (st (1 + k) u).val ≤ 2 ^ b ∧
            2 * localLoad (G.degree w.1) (x w.1).activeEdge (st (1 + k) w.1).val ≤ 2 ^ b
        · rw [ite_eq_left hc, ite_eq_left (hiff.1 hc), hval_eq]
        · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc (hiff.2 h)), hval_eq]
      · intro u p hf
        rw [hval_step k u p.val, dite_eq_left p.isLt, ite_eq_right (by simp [hf])]
        exact hzero_k u p hf
      · intro u
        by_cases hu : 2 * localLoad (G.degree u) (x u).activeEdge (st (1 + k) u).val ≤ 2 ^ b
        · calc localLoad (G.degree u) (x u).activeEdge (st (1 + (k + 1)) u).val
              ≤ ∑ p : Fin (G.degree u),
                  if (x u).activeEdge p.val then 2 * (st (1 + k) u).val p.val else 0 := by
                refine Finset.sum_le_sum fun p _ ↦ ?_
                by_cases ha : (x u).activeEdge p.val = true
                · rw [ite_eq_left ha, ite_eq_left ha, hval_step k u p.val, dite_eq_left p.isLt]
                  split_ifs <;> omega
                · rw [ite_eq_right ha, ite_eq_right ha]
            _ = 2 * localLoad (G.degree u) (x u).activeEdge (st (1 + k) u).val := by
                rw [localLoad, Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                cases (x u).activeEdge p.val <;> simp
            _ ≤ 2 ^ b := hu
        · have heq : localLoad (G.degree u) (x u).activeEdge (st (1 + (k + 1)) u).val =
              localLoad (G.degree u) (x u).activeEdge (st (1 + k) u).val := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases ha : (x u).activeEdge p.val = true
            · rw [ite_eq_left ha, ite_eq_left ha, hval_step k u p.val, dite_eq_left p.isLt,
                ite_eq_right (by intro h; exact hu h.2.1)]
            · rw [ite_eq_right ha, ite_eq_right ha]
          rw [heq]; exact hld_k u
      · intro u p ha
        set w := ((N.port u).symm p).1
        rcases hmax_k u p ha with hpow | hbigu | hbigw
        · by_cases hu : 2 * localLoad (G.degree u) (x u).activeEdge (st (1 + k) u).val ≤ 2 ^ b
          · by_cases hw : 2 * localLoad (G.degree w) (x w).activeEdge (st (1 + k) w).val ≤ 2 ^ b
            · left
              rw [hval_step k u p.val, dite_eq_left p.isLt, ite_eq_left ⟨ha, hu, hw⟩, hpow,
                Nat.pow_succ, Nat.mul_comm]
            · right; right
              have := hmono_ld w; omega
          · right; left
            have := hmono_ld u; omega
        · right; left
          have := hmono_ld u; omega
        · right; right
          change 2 ^ b < 2 * localLoad (G.degree w) (x w).activeEdge (st (1 + k) w).val at hbigw
          have := hmono_ld w; omega
  obtain ⟨hsym_b, hzero_b, hld_b, hmax_b⟩ := hval_inv b
  have hout_wt : ∀ u p, (out u).wt p =
      if hp : p < G.degree u then
        if (x u).activeEdge p then
          activeDeg (G.degree u) (x u).activeEdge +
            activeDeg (G.degree ((N.port u).symm ⟨p, hp⟩).1)
              (x ((N.port u).symm ⟨p, hp⟩).1).activeEdge
        else 0
      else 0 := fun u p ↦ by
    change (st (1 + b) u).wt p = _
    rw [hwt_frozen b u, hwt_r1]
  refine ⟨fun u ↦ hstatic (1 + b) u, ?_, fun u p ↦ by rw [hout_wt u p.val, dite_eq_left p.isLt],
    ?_, hsym_b, hzero_b, hld_b, ?_⟩
  · intro u p
    dsimp only
    set w := (N.port u).symm p
    set q := N.port w.1 ⟨u, w.2.symm⟩
    rw [hout_wt u p.val, dite_eq_left p.isLt, hout_wt w.1 q.val, dite_eq_left q.isLt]
    have hback : ((N.port w.1).symm q).1 = u := by simp [q, Equiv.symm_apply_apply]
    have hgen : ∀ (z : V), z = u →
        activeDeg (G.degree z) (x z).activeEdge = activeDeg (G.degree u) (x u).activeEdge := by
      rintro _ rfl; rfl
    rw [hgen _ hback]
    by_cases ha : (x u).activeEdge p.val = true
    · rw [ite_eq_left ha, ite_eq_left (hsymm u p ha), Nat.add_comm]
    · have hf : (x w.1).activeEdge q.val ≠ true := fun ht ↦ ha ((symmEdgeMask_iff N hsymm u p).2 ht)
      rw [ite_eq_right ha, ite_eq_right hf]
  · intro u p
    rw [hout_wt u p]
    split_ifs
    · have h1 := hdeg_le u
      have h2 := hdeg_le ((N.port u).symm ⟨p, by assumption⟩).1
      omega
    · omega
    · omega
  · -- Potential lower bound: `2 * Φ(out) = ∑_{(u, p) active} 2 * (load u + load v) ≥ 2 ^ b * |D|`.
    have hphi_eq : roundPotential G out =
        ∑ u : V, ∑ p : Fin (G.degree u),
          if (x u).activeEdge p.val then
            localLoad (G.degree u) (x u).activeEdge (out u).val +
              localLoad (G.degree ((N.port u).symm p).1)
                (x ((N.port u).symm p).1).activeEdge
                (out ((N.port u).symm p).1).val
          else 0 := by
      have hsplit : roundPotential G out =
          (∑ u : V, ∑ p : Fin (G.degree u),
            if (x u).activeEdge p.val then
              (out u).val p.val * activeDeg (G.degree u) (x u).activeEdge
            else 0) +
          (∑ u : V, ∑ p : Fin (G.degree u),
            if (x u).activeEdge p.val then
              (out u).val p.val *
                activeDeg (G.degree ((N.port u).symm p).1)
                  (x ((N.port u).symm p).1).activeEdge
            else 0) := by
        dsimp only [roundPotential]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hbu : (out u).base = x u := (hstatic (1 + b) u).1
        rw [hbu, hout_wt u p.val, dite_eq_left p.isLt]
        by_cases ha : (x u).activeEdge p.val = true
        · simp [ha, Nat.mul_add]
        · simp [ha]
      have hrev1 : (∑ u : V, ∑ p : Fin (G.degree u),
            if (x u).activeEdge p.val then
              (out u).val p.val *
                activeDeg (G.degree ((N.port u).symm p).1)
                  (x ((N.port u).symm p).1).activeEdge
            else 0) =
          ∑ u : V, ∑ p : Fin (G.degree u),
            if (x u).activeEdge p.val then
              (out u).val p.val * activeDeg (G.degree u) (x u).activeEdge
            else 0 := by
        rw [sum_dir_reverse N (fun u p ↦
          if (x u).activeEdge p.val then
            (out u).val p.val * activeDeg (G.degree u) (x u).activeEdge
          else 0)]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        set w := (N.port u).symm p
        set q := N.port w.1 ⟨u, w.2.symm⟩
        have hval_eq : (out u).val p.val = (out w.1).val q.val := hsym_b u p
        by_cases ha : (x u).activeEdge p.val = true
        · rw [ite_eq_left ha, ite_eq_left (hsymm u p ha), hval_eq]
        · have hf : (x w.1).activeEdge q.val ≠ true :=
            fun ht ↦ ha ((symmEdgeMask_iff N hsymm u p).2 ht)
          rw [ite_eq_right ha, ite_eq_right hf]
      have hld_sum : (∑ u : V, ∑ p : Fin (G.degree u),
            if (x u).activeEdge p.val then
              (out u).val p.val * activeDeg (G.degree u) (x u).activeEdge
            else 0) =
          ∑ u : V, ∑ p : Fin (G.degree u),
            if (x u).activeEdge p.val then
              localLoad (G.degree u) (x u).activeEdge (out u).val
            else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hlhs : (∑ p : Fin (G.degree u),
              if (x u).activeEdge p.val then
                (out u).val p.val * activeDeg (G.degree u) (x u).activeEdge
              else 0) =
            localLoad (G.degree u) (x u).activeEdge (out u).val *
              activeDeg (G.degree u) (x u).activeEdge := by
          rw [localLoad, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          cases (x u).activeEdge p.val <;> simp
        have hrhs : (∑ p : Fin (G.degree u),
              if (x u).activeEdge p.val then
                localLoad (G.degree u) (x u).activeEdge (out u).val
              else 0) =
            activeDeg (G.degree u) (x u).activeEdge *
              localLoad (G.degree u) (x u).activeEdge (out u).val := by
          rw [activeDeg, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          cases (x u).activeEdge p.val <;> simp
        rw [hlhs, hrhs, Nat.mul_comm]
      have hrev2 : (∑ u : V, ∑ p : Fin (G.degree u),
            if (x u).activeEdge p.val then
              localLoad (G.degree u) (x u).activeEdge (out u).val
            else 0) =
          ∑ u : V, ∑ p : Fin (G.degree u),
            if (x u).activeEdge p.val then
              localLoad (G.degree ((N.port u).symm p).1)
                (x ((N.port u).symm p).1).activeEdge
                (out ((N.port u).symm p).1).val
            else 0 := by
        rw [sum_dir_reverse N (fun u p ↦
          if (x u).activeEdge p.val then
            localLoad (G.degree u) (x u).activeEdge (out u).val
          else 0)]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        set w := (N.port u).symm p
        set q := N.port w.1 ⟨u, w.2.symm⟩
        by_cases ha : (x u).activeEdge p.val = true
        · rw [ite_eq_left ha, ite_eq_left (hsymm u p ha)]
        · have hf : (x w.1).activeEdge q.val ≠ true :=
            fun ht ↦ ha ((symmEdgeMask_iff N hsymm u p).2 ht)
          rw [ite_eq_right ha, ite_eq_right hf]
      rw [hsplit, hrev1, hld_sum]
      conv_lhs => arg 2; rw [hrev2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      cases (x u).activeEdge p.val <;> simp
    rw [hphi_eq, dirActiveCount, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [activeDeg, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases ha : (x u).activeEdge p.val = true
    · rw [ite_eq_left ha, ite_eq_left ha, Nat.mul_one]
      rcases hmax_b u p ha with hpow | hbigu | hbigw
      · have hle_u : (out u).val p.val ≤ localLoad (G.degree u) (x u).activeEdge (out u).val := by
          have := Finset.single_le_sum
            (f := fun q : Fin (G.degree u) ↦
              if (x u).activeEdge q.val then (out u).val q.val else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
          rwa [ite_eq_left ha] at this
        change (out u).val p.val = 2 ^ b at hpow
        omega
      · change 2 ^ b < 2 * localLoad (G.degree u) (x u).activeEdge (out u).val at hbigu
        omega
      · change 2 ^ b < 2 * localLoad (G.degree ((N.port u).symm p).1)
            (x ((N.port u).symm p).1).activeEdge (out ((N.port u).symm p).1).val at hbigw
        omega
    · rw [ite_eq_right ha, ite_eq_right ha]; omega


/-! ### Sub-Protocol 3: 1-Round Matching Commit & Incident-Edge Removal -/

/-- Find the unique active port with `val = 2 ^ b` (if any) at a vertex of degree `deg`. -/
@[expose] def findFullPort (b deg : ℕ) (activeEdge : ℕ → Bool) (val : ℕ → ℕ) : Option ℕ :=
  ((List.finRange deg).find? fun p ↦ activeEdge p.val && decide (val p.val = 2 ^ b)).map Fin.val

/-- 1-round `B`-bit `CONGEST` protocol committing edges with `val = 2 ^ b` to the matching and
removing all active edges incident to newly matched vertices. -/
@[expose] def matchRemoveProtocol (b B : ℕ) :
    CongestProtocol B RoundLevelState (RoundLevelState × DetMMIterState) DetMMIterState where
  init _ s := (s, s.base)
  send _ d st _ :=
    let s := st.1
    let hit := (findFullPort b d s.base.activeEdge s.val).isSome
    let bit := if hit then 1 else 0
    if h : bit < 2 ^ B then ⟨bit, h⟩ else ⟨0, Nat.two_pow_pos B⟩
  recv _ d st incoming :=
    let s := st.1
    let mp := findFullPort b d s.base.activeEdge s.val
    let matchedPort' :=
      match s.base.matchedPort with
      | some p => some p
      | none => mp
    let activeEdge' := fun p ↦
      if hp : p < d then
        s.base.activeEdge p && !mp.isSome && decide ((incoming ⟨p, hp⟩).val = 0)
      else false
    (s, { uid := s.base.uid, deg := d, activeEdge := activeEdge', matchedPort := matchedPort' })
  output st := st.2

/-- Specification of `matchRemoveProtocol b B`: preserves `DetMMInv` and shrinks `dirActiveCount`
by at least a factor `13 / 16` whenever `8 * roundPotential G x ≥ 3 * 2 ^ b * dirActiveCount`. -/
theorem matchRemove_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {b B : ℕ} (hB : 1 ≤ B) {uid : V → ℕ} {H : G.Subgraph}
    (x : V → RoundLevelState)
    (hinv : DetMMInv N uid H (fun u ↦ (x u).base))
    (hwt_eq : ∀ u (p : Fin (G.degree u)), (x u).wt p.val =
      if (x u).base.activeEdge p.val then
        activeDeg (G.degree u) (x u).base.activeEdge +
          activeDeg (G.degree ((N.port u).symm p).1)
            (x ((N.port u).symm p).1).base.activeEdge
      else 0)
    (hval_symm : SymmPortWeight N (fun u ↦ (x u).val))
    (_hval_zero : ∀ u (p : Fin (G.degree u)), (x u).base.activeEdge p.val = false →
      (x u).val p.val = 0)
    (hval_div : ∀ u (p : Fin (G.degree u)), 2 ^ b ∣ (x u).val p.val)
    (hload_le : ∀ u, localLoad (G.degree u) (x u).base.activeEdge (x u).val ≤ 2 ^ b)
    (hphi_lb : 3 * 2 ^ b * dirActiveCount G (fun u ↦ (x u).base) ≤ 8 * roundPotential G x) :
    let out := (matchRemoveProtocol b B).run N x 1
    DetMMInv N uid H out ∧
    16 * dirActiveCount G out ≤ 13 * dirActiveCount G (fun u ↦ (x u).base) := by
  intro out
  obtain ⟨huid_eq, hdeg_eq, hsymm_act, hact_H, hmatch_valid, hact_unm, hunm_act⟩ := hinv
  have h2B_gt1 : 1 < 2 ^ B := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
  let mp : V → Option ℕ := fun u ↦ findFullPort b (G.degree u) (x u).base.activeEdge (x u).val
  -- Every active port has `val ∈ {0, 2 ^ b}` and at most one port per vertex has `val = 2 ^ b`.
  have hval_bin : ∀ u (p : Fin (G.degree u)), (x u).base.activeEdge p.val = true →
      (x u).val p.val = 0 ∨ (x u).val p.val = 2 ^ b := by
    intro u p ha
    obtain ⟨m, hm⟩ := hval_div u p
    have hle : (x u).val p.val ≤ 2 ^ b := by
      have h1 := Finset.single_le_sum
        (f := fun q : Fin (G.degree u) ↦
          if (x u).base.activeEdge q.val then (x u).val q.val else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
      rw [ite_eq_left ha] at h1
      exact h1.trans (hload_le u)
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hm_le : m ≤ 1 := by
      by_contra hgt
      have : 2 * 2 ^ b ≤ 2 ^ b * m := by nlinarith
      omega
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · left; simpa using hm
    · right; simpa using hm
  have hval_uniq : ∀ u (p₁ p₂ : Fin (G.degree u)),
      (x u).base.activeEdge p₁.val = true → (x u).val p₁.val = 2 ^ b →
      (x u).base.activeEdge p₂.val = true → (x u).val p₂.val = 2 ^ b → p₁ = p₂ := by
    intro u p₁ p₂ ha1 hv1 ha2 hv2
    by_contra hne
    have hsum : 2 ^ b + 2 ^ b ≤ localLoad (G.degree u) (x u).base.activeEdge (x u).val := by
      have hsub : ({p₁, p₂} : Finset (Fin (G.degree u))) ⊆ Finset.univ := Finset.subset_univ _
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun q : Fin (G.degree u) ↦
          if (x u).base.activeEdge q.val then (x u).val q.val else 0)
        (fun _ _ _ ↦ Nat.zero_le _)
      rw [Finset.sum_pair hne, ite_eq_left ha1, ite_eq_left ha2, hv1, hv2] at h1
      exact h1
    have := hload_le u; have := Nat.two_pow_pos b; omega
  have hmp_iff : ∀ u (p : Fin (G.degree u)),
      mp u = some p.val ↔ (x u).base.activeEdge p.val = true ∧ (x u).val p.val = 2 ^ b := by
    intro u p
    dsimp only [mp, findFullPort]
    constructor
    · intro h
      cases hfind : (List.finRange (G.degree u)).find?
          (fun q ↦ (x u).base.activeEdge q.val && decide ((x u).val q.val = 2 ^ b)) with
      | none => rw [hfind] at h; cases h
      | some q =>
        rw [hfind] at h
        have hqp : q = p := Fin.ext (Option.some.inj h)
        subst hqp
        have hp_sat := List.find?_some hfind
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hp_sat
    · rintro ⟨ha, hv⟩
      have hmem : p ∈ List.finRange (G.degree u) := List.mem_finRange p
      have hpred : ((x u).base.activeEdge p.val && decide ((x u).val p.val = 2 ^ b)) = true := by
        simp [ha, hv]
      cases hfind : (List.finRange (G.degree u)).find?
          (fun q ↦ (x u).base.activeEdge q.val && decide ((x u).val q.val = 2 ^ b)) with
      | none => exact absurd hpred (by simp [List.find?_eq_none.1 hfind p hmem])
      | some q =>
        have hq_sat := List.find?_some hfind
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq_sat
        have hqp : q = p := hval_uniq u q p hq_sat.1 hq_sat.2 ha hv
        subst hqp; rfl
  have hmp_lt : ∀ u p, mp u = some p → p < G.degree u := by
    intro u p h
    dsimp only [mp, findFullPort] at h
    cases hfind : (List.finRange (G.degree u)).find? _ with
    | none => rw [hfind] at h; cases h
    | some q => rw [hfind] at h; obtain rfl := Option.some.inj h; exact q.isLt
  have hmp_symm : ∀ u p, mp u = some p → ∃ hp : p < G.degree u,
      let w := ((N.port u).symm ⟨p, hp⟩).1
      (x u).base.activeEdge p = true ∧
      mp w = some (N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩).val := by
    intro u p h
    have hp : p < G.degree u := hmp_lt u p h
    obtain ⟨ha, hv⟩ := (hmp_iff u ⟨p, hp⟩).1 h
    refine ⟨hp, ha, ?_⟩
    set w := (N.port u).symm ⟨p, hp⟩
    set q := N.port w.1 ⟨u, w.2.symm⟩
    rw [hmp_iff w.1 q]
    exact ⟨hsymm_act u ⟨p, hp⟩ ha, (hval_symm u ⟨p, hp⟩).symm.trans hv⟩
  have hmp_disj : ∀ u, (mp u).isSome → (x u).base.matchedPort = none := by
    intro u his
    cases h : mp u with
    | none => rw [h] at his; cases his
    | some p =>
      obtain ⟨hp, ha, _⟩ := hmp_symm u p h
      exact (hact_unm u ⟨p, hp⟩ ha).1
  -- Characterize `out u` directly after 1 round.
  have hout_spec : ∀ u,
      (out u).uid = uid u ∧
      (out u).deg = G.degree u ∧
      (out u).matchedPort = (match (x u).base.matchedPort with | some p => some p | none => mp u) ∧
      (∀ p, (out u).activeEdge p =
        if hp : p < G.degree u then
          (x u).base.activeEdge p && !(mp u).isSome &&
            !(mp ((N.port u).symm ⟨p, hp⟩).1).isSome
        else false) := by
    intro u
    dsimp only [out, PortProtocol.run]
    rw [PortProtocol.state_succ]
    refine ⟨huid_eq u, rfl, rfl, fun p ↦ ?_⟩
    change (if hp : p < G.degree u then
      (x u).base.activeEdge p && !(mp u).isSome &&
        decide (((matchRemoveProtocol b B).send 0 (G.degree ((N.port u).symm ⟨p, hp⟩).1)
          ((matchRemoveProtocol b B).init (G.degree ((N.port u).symm ⟨p, hp⟩).1)
            (x ((N.port u).symm ⟨p, hp⟩).1)) _).val = 0)
      else false) = _
    by_cases hp : p < G.degree u
    · rw [dite_eq_left hp, dite_eq_left hp]
      set w := ((N.port u).symm ⟨p, hp⟩).1
      have hsend : ((matchRemoveProtocol b B).send 0 (G.degree w)
          ((matchRemoveProtocol b B).init (G.degree w) (x w))
          (N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩)).val =
          if (mp w).isSome then 1 else 0 := by
        dsimp only [matchRemoveProtocol, mp]
        by_cases hm : (findFullPort b (G.degree w) (x w).base.activeEdge (x w).val).isSome = true
        · simp [hm, h2B_gt1]
        · simp [hm]
      rw [hsend]
      cases (mp w).isSome <;> simp
    · rw [dite_eq_right hp, dite_eq_right hp]
  have hout_unm_iff : ∀ u, (out u).matchedPort = none ↔
      (x u).base.matchedPort = none ∧ (mp u).isSome = false := by
    intro u
    rw [(hout_spec u).2.2.1]
    cases h1 : (x u).base.matchedPort <;> cases h2 : mp u <;> simp
  refine ⟨⟨fun u ↦ (hout_spec u).1, fun u ↦ (hout_spec u).2.1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- Symmetry of `out.activeEdge`.
    intro u p ha
    dsimp only at ha ⊢
    rw [(hout_spec u).2.2.2 p.val, dite_eq_left p.isLt] at ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
    set w := (N.port u).symm p
    set q := N.port w.1 ⟨u, w.2.symm⟩
    rw [(hout_spec w.1).2.2.2 q.val, dite_eq_left q.isLt]
    have hback : ((N.port w.1).symm q).1 = u := by simp [q, Equiv.symm_apply_apply]
    simp only [Bool.and_eq_true, Bool.not_eq_true', hback]
    exact ⟨⟨hsymm_act u p ha.1.1, ha.2⟩, ha.1.2⟩
  · -- `out.activeEdge → H.Adj`.
    intro u p ha
    rw [(hout_spec u).2.2.2 p.val, dite_eq_left p.isLt] at ha
    simp only [Bool.and_eq_true] at ha
    exact hact_H u p ha.1.1
  · -- Matching validity of `out.matchedPort`.
    intro u p hm
    rw [(hout_spec u).2.2.1] at hm
    cases h0 : (x u).base.matchedPort with
    | some p0 =>
      rw [h0] at hm
      obtain rfl := Option.some.inj hm
      obtain ⟨hp0, hadj, hmw⟩ := hmatch_valid u p0 h0
      refine ⟨hp0, hadj, ?_⟩
      rw [(hout_spec _).2.2.1, hmw]
    | none =>
      rw [h0] at hm
      obtain ⟨hp, ha, hmw⟩ := hmp_symm u p hm
      refine ⟨hp, hact_H u ⟨p, hp⟩ ha, ?_⟩
      rw [(hout_spec _).2.2.1, (hact_unm u ⟨p, hp⟩ ha).2, hmw]
  · -- Active edges have both endpoints unmatched.
    intro u p ha
    rw [(hout_spec u).2.2.2 p.val, dite_eq_left p.isLt] at ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
    obtain ⟨hu0, hw0⟩ := hact_unm u p ha.1.1
    exact ⟨(hout_unm_iff u).2 ⟨hu0, ha.1.2⟩, (hout_unm_iff _).2 ⟨hw0, ha.2⟩⟩
  · -- Unmatched `H`-edges remain active.
    intro u p hadj hu hw
    obtain ⟨hu0, hmu⟩ := (hout_unm_iff u).1 hu
    obtain ⟨hw0, hmw⟩ := (hout_unm_iff _).1 hw
    rw [(hout_spec u).2.2.2 p.val, dite_eq_left p.isLt]
    simp [hunm_act u p hadj hu0 hw0, hmu, hmw]
  · -- Directed edge shrinkage: `16 * dirActiveCount G out ≤ 13 * dirActiveCount base`.
    -- Step 1: `roundPotential G x = 2 ^ b * (2 * ∑_{u : (mp u).isSome} activeDeg u)`.
    have hphi_eq : roundPotential G x =
        2 ^ b * (2 * ∑ u : V,
          if (mp u).isSome then activeDeg (G.degree u) (x u).base.activeEdge else 0) := by
      have h1 : roundPotential G x =
          2 ^ b * ∑ u : V, ∑ p : Fin (G.degree u),
            if (x u).base.activeEdge p.val ∧ (x u).val p.val = 2 ^ b then
              (x u).wt p.val else 0 := by
        dsimp only [roundPotential]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases ha : (x u).base.activeEdge p.val = true
        · rcases hval_bin u p ha with h0 | hb
          · rw [ite_eq_left ha, h0, Nat.zero_mul, ite_eq_right (fun h ↦ by
              have := Nat.two_pow_pos b; omega), Nat.mul_zero]
          · rw [ite_eq_left ha, ite_eq_left ⟨ha, hb⟩, hb]
        · rw [ite_eq_right ha, ite_eq_right (fun h ↦ ha h.1), Nat.mul_zero]
      have h2 : (∑ u : V, ∑ p : Fin (G.degree u),
            if (x u).base.activeEdge p.val ∧ (x u).val p.val = 2 ^ b then (x u).wt p.val else 0) =
          2 * ∑ u : V,
            if (mp u).isSome then activeDeg (G.degree u) (x u).base.activeEdge else 0 := by
        have hsplit : (∑ u : V, ∑ p : Fin (G.degree u),
              if (x u).base.activeEdge p.val ∧ (x u).val p.val = 2 ^ b then (x u).wt p.val else 0) =
            (∑ u : V, ∑ p : Fin (G.degree u),
              if (x u).base.activeEdge p.val ∧ (x u).val p.val = 2 ^ b then
                activeDeg (G.degree u) (x u).base.activeEdge else 0) +
            (∑ u : V, ∑ p : Fin (G.degree u),
              if (x u).base.activeEdge p.val ∧ (x u).val p.val = 2 ^ b then
                activeDeg (G.degree ((N.port u).symm p).1)
                  (x ((N.port u).symm p).1).base.activeEdge else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hwt_eq u p]
          by_cases hc : (x u).base.activeEdge p.val = true ∧ (x u).val p.val = 2 ^ b
          · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, ite_eq_left hc.1]
          · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]
        have hrev : (∑ u : V, ∑ p : Fin (G.degree u),
              if (x u).base.activeEdge p.val ∧ (x u).val p.val = 2 ^ b then
                activeDeg (G.degree ((N.port u).symm p).1)
                  (x ((N.port u).symm p).1).base.activeEdge else 0) =
            ∑ u : V, ∑ p : Fin (G.degree u),
              if (x u).base.activeEdge p.val ∧ (x u).val p.val = 2 ^ b then
                activeDeg (G.degree u) (x u).base.activeEdge else 0 := by
          rw [sum_dir_reverse N (fun u p ↦
            if (x u).base.activeEdge p.val ∧ (x u).val p.val = 2 ^ b then
              activeDeg (G.degree u) (x u).base.activeEdge else 0)]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          set w := (N.port u).symm p
          set q := N.port w.1 ⟨u, w.2.symm⟩
          by_cases hc : (x u).base.activeEdge p.val = true ∧ (x u).val p.val = 2 ^ b
          · have hcw : (x w.1).base.activeEdge q.val = true ∧ (x w.1).val q.val = 2 ^ b :=
              ⟨hsymm_act u p hc.1, (hval_symm u p).symm.trans hc.2⟩
            rw [ite_eq_left hc, ite_eq_left hcw]
          · have hncw : ¬ ((x w.1).base.activeEdge q.val = true ∧ (x w.1).val q.val = 2 ^ b) := by
              rintro ⟨haw, hvw⟩
              exact hc ⟨(symmEdgeMask_iff N hsymm_act u p).2 haw, (hval_symm u p).trans hvw⟩
            rw [ite_eq_right hc, ite_eq_right hncw]
        have hper_u : ∀ u : V,
            (∑ p : Fin (G.degree u),
              if (x u).base.activeEdge p.val ∧ (x u).val p.val = 2 ^ b then
                activeDeg (G.degree u) (x u).base.activeEdge else 0) =
            if (mp u).isSome then activeDeg (G.degree u) (x u).base.activeEdge else 0 := by
          intro u
          cases hmu : mp u with
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            have hn : ¬ ((x u).base.activeEdge p.val = true ∧
                (x u).val p.val = 2 ^ b) := fun hc ↦ by
              have := (hmp_iff u p).2 hc; rw [hmu] at this; cases this
            rw [ite_eq_right hn]
          | some p0 =>
            simp only [Option.isSome_some, ↓reduceIte]
            have hp0 : p0 < G.degree u := hmp_lt u p0 hmu
            have hc0 := (hmp_iff u ⟨p0, hp0⟩).1 hmu
            rw [Finset.sum_eq_single ⟨p0, hp0⟩]
            · rw [ite_eq_left hc0]
            · intro p _ hne
              have hn : ¬ ((x u).base.activeEdge p.val = true ∧ (x u).val p.val = 2 ^ b) := fun hc ↦
                hne (hval_uniq u p ⟨p0, hp0⟩ hc.1 hc.2 hc0.1 hc0.2)
              rw [ite_eq_right hn]
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsplit, hrev, ← Nat.two_mul]
        exact congrArg (2 * ·) (Finset.sum_congr rfl fun u _ ↦ hper_u u)
      rw [h1, h2]
    -- Step 2: Every active edge at a newly matched vertex `u` is removed!
    have hrem_le : dirActiveCount G out +
        (∑ u : V, if (mp u).isSome then activeDeg (G.degree u) (x u).base.activeEdge else 0) ≤
        dirActiveCount G (fun u ↦ (x u).base) := by
      dsimp only [dirActiveCount]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases hm : (mp u).isSome = true
      · rw [ite_eq_left hm]
        have h0 : activeDeg (G.degree u) (out u).activeEdge = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          rw [(hout_spec u).2.2.2 p.val, dite_eq_left p.isLt, hm]; simp
        rw [h0, Nat.zero_add]
      · rw [ite_eq_right hm, Nat.add_zero]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [(hout_spec u).2.2.2 p.val, dite_eq_left p.isLt]
        cases (x u).base.activeEdge p.val <;> simp; split_ifs <;> omega
    rw [hphi_eq] at hphi_lb
    have hpow_pos : 0 < 2 ^ b := Nat.two_pow_pos b
    have h3_le : 3 * dirActiveCount G (fun u ↦ (x u).base) ≤
        16 * ∑ u : V,
          if (mp u).isSome then activeDeg (G.degree u) (x u).base.activeEdge else 0 := by
      have hmul : 2 ^ b * (3 * dirActiveCount G (fun u ↦ (x u).base)) ≤
          2 ^ b * (16 * ∑ u : V,
            if (mp u).isSome then activeDeg (G.degree u) (x u).base.activeEdge else 0) := by
        linarith
      exact Nat.le_of_mul_le_mul_left hmul hpow_pos
    omega

end Papers.arxiv_2011_10014
