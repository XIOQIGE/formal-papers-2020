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

public import Papers.arxiv_2011_10014.Deg2RulingCore
public import Papers.arxiv_2011_10014.MatchingHelpers

import Mathlib.Tactic.Linarith

/-!
# Deterministic Ruling Sets on Degree-2 Graphs in CONGEST

Constructs a deterministic `B`-bit `CONGEST` protocol `deg2RulingProtocol B C m` on any finite
simple graph `S` of maximum degree at most `2` with unique vertex identifiers below `C ≤ 2 ^ B`
(`3 ≤ B`). In `deg2RulingRounds C m ≤ 16 * 2 ^ m * (34 + Nat.logStar C)` rounds it outputs a
subset `A : W → Bool` satisfying:

* **Separation**: any two distinct vertices in `A` have every walk between them of length
  `≥ 2 ^ m`;
* **Covering**: every vertex `v` has a walk of length `≤ 2 ^ (m + 1) - 2` to some vertex
  `a` with `A a = true`.

## Main definitions

* `Papers.arxiv_2011_10014.deg2RulingRounds`: exact round count of `deg2RulingProtocol`.
* `Papers.arxiv_2011_10014.deg2RulingProtocol`: deterministic `B`-bit `CONGEST` ruling-set
  protocol on degree-`≤ 2` graphs.

## Main results

* `Papers.arxiv_2011_10014.deg2RulingRounds_le`: explicit bound
  `deg2RulingRounds C m ≤ 16 * 2 ^ m * (34 + Nat.logStar C)`.
* `Papers.arxiv_2011_10014.deg2Ruling_spec`: separation and covering correctness of
  `deg2RulingProtocol`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph

/-! ### Single-Level Relay + Coloring + Greedy MIS Protocol -/

/-- Local state for one ruling-set doubling level. -/
structure RulingLevelState (B : ℕ) where
  /-- Node's unique identifier. -/
  uid : ℕ
  /-- Whether this node belongs to the input active set `A_j`. -/
  inA : Bool
  /-- Simulated `deltaPlusOneColoring 2 C` state on the virtual graph `G_j`. -/
  colState : ColoringState 2
  /-- Whether this node has joined the output MIS `A_{j+1}`. -/
  inMIS : Bool
  /-- Whether the level has completed (ensuring `output (init d x) = x`). -/
  done : Bool
  /-- Message received on port `0` in the previous relay sub-round. -/
  prev0 : Fin (2 ^ (8 * B))
  /-- Message received on port `1` in the previous relay sub-round. -/
  prev1 : Fin (2 ^ (8 * B))
  /-- First nonzero message received on port `0` during the current `R`-round relay block. -/
  inb0 : Fin (2 ^ (8 * B))
  /-- First nonzero message received on port `1` during the current `R`-round relay block. -/
  inb1 : Fin (2 ^ (8 * B))

/-- Safely cast a small natural tag into `Fin (2 ^ (8 * B))`. -/
@[expose] def smallMsg (B v : ℕ) : Fin (2 ^ (8 * B)) :=
  if hv : v < 2 ^ (8 * B) then ⟨v, hv⟩ else ⟨0, Nat.two_pow_pos _⟩

/-- Number of raw `(8 * B)`-bit rounds for one ruling level with relay radius `R`. -/
@[expose] def rulingLevelRounds (C R : ℕ) : ℕ :=
  R * (deltaPlusOneRounds 2 C + 3)

/-- Single doubling-level protocol on `(S, N)` in `(8 * B)`-bit `CONGEST`: runs
`deltaPlusOneColoring 2 C` and `3` greedy MIS steps over virtual edges of length `≤ R`. -/
@[expose] def rulingLevelProto (B C R : ℕ) :
    CongestProtocol (8 * B) (ℕ × Bool) (RulingLevelState B) (ℕ × Bool) where
  init _ x :=
    { uid := x.1
      inA := x.2
      colState := { uid := x.1, nbrUIDs := [], slotColor := fun _ ↦ x.1, mergedColor := 0 }
      inMIS := false
      done := false
      prev0 := ⟨0, Nat.two_pow_pos _⟩
      prev1 := ⟨0, Nat.two_pow_pos _⟩
      inb0 := ⟨0, Nat.two_pow_pos _⟩
      inb1 := ⟨0, Nat.two_pow_pos _⟩ }
  send r deg s p :=
    let sIdx := r % R
    let t := r / R
    if sIdx = 0 then
      if s.inA then
        if t < deltaPlusOneRounds 2 C then encodeOptColoringState B (some s.colState)
        else if t < deltaPlusOneRounds 2 C + 3 then smallMsg B (if s.inMIS then 2 else 1)
        else ⟨0, Nat.two_pow_pos _⟩
      else ⟨0, Nat.two_pow_pos _⟩
    else
      if !s.inA && deg = 2 then
        if p.val = 0 then s.prev1 else s.prev0
      else ⟨0, Nat.two_pow_pos _⟩
  recv r deg s incoming :=
    let sIdx := r % R
    let t := r / R
    let inc0 : Fin (2 ^ (8 * B)) :=
      if h : 0 < deg then incoming ⟨0, h⟩ else ⟨0, Nat.two_pow_pos _⟩
    let inc1 : Fin (2 ^ (8 * B)) :=
      if h : 1 < deg then incoming ⟨1, h⟩ else ⟨0, Nat.two_pow_pos _⟩
    let inb0' := if s.inb0.val = 0 then inc0 else s.inb0
    let inb1' := if s.inb1.val = 0 then inc1 else s.inb1
    if sIdx + 1 < R then
      { s with prev0 := inc0, prev1 := inc1, inb0 := inb0', inb1 := inb1' }
    else
      let zeroM : Fin (2 ^ (8 * B)) := ⟨0, Nat.two_pow_pos _⟩
      if t < deltaPlusOneRounds 2 C then
        let newCol :=
          if s.inA then
            let msgs := dedupNbrMsgs s.uid
              (decodeOptColoringState B inb0') (decodeOptColoringState B inb1')
            deltaPlusOneStep 2 C t s.colState msgs
          else s.colState
        { s with
          colState := newCol
          prev0 := zeroM, prev1 := zeroM, inb0 := zeroM, inb1 := zeroM }
      else if t < deltaPlusOneRounds 2 C + 3 then
        let c := t - deltaPlusOneRounds 2 C
        let join := s.inA && (Fin.clamp s.colState.mergedColor 2).val == c &&
          inb0'.val != 2 && inb1'.val != 2
        { s with
          inMIS := s.inMIS || join
          done := s.done || (t + 1 == deltaPlusOneRounds 2 C + 3)
          prev0 := zeroM, prev1 := zeroM, inb0 := zeroM, inb1 := zeroM }
      else
        { s with prev0 := zeroM, prev1 := zeroM, inb0 := zeroM, inb1 := zeroM }
  output s := (s.uid, if s.done then s.inMIS else s.inA)

private theorem rulingLevel_init_output (B C R d : ℕ) (x : ℕ × Bool) :
    (rulingLevelProto B C R).output ((rulingLevelProto B C R).init d x) = x := by
  cases x; rfl

private theorem rulingLevel_send_zero (B C R : ℕ) {r : ℕ} (h0 : r % R = 0)
    (deg : ℕ) (s : RulingLevelState B) (p : Fin deg) :
    (rulingLevelProto B C R).send r deg s p =
      if s.inA then
        if r / R < deltaPlusOneRounds 2 C then encodeOptColoringState B (some s.colState)
        else if r / R < deltaPlusOneRounds 2 C + 3 then smallMsg B (if s.inMIS then 2 else 1)
        else ⟨0, Nat.two_pow_pos _⟩
      else ⟨0, Nat.two_pow_pos _⟩ := by
  change (if r % R = 0 then _ else _) = _
  rw [ite_eq_left h0]

private theorem rulingLevel_send_pos (B C R : ℕ) {r : ℕ} (hpos : r % R ≠ 0)
    (deg : ℕ) (s : RulingLevelState B) (p : Fin deg) :
    (rulingLevelProto B C R).send r deg s p =
      if !s.inA && deg = 2 then
        if p.val = 0 then s.prev1 else s.prev0
      else ⟨0, Nat.two_pow_pos _⟩ := by
  change (if r % R = 0 then _ else _) = _
  rw [ite_eq_right hpos]

private theorem rulingLevel_recv_lt (B C R : ℕ) {r : ℕ} (hlt : r % R + 1 < R)
    (deg : ℕ) (s : RulingLevelState B) (incoming : Fin deg → Fin (2 ^ (8 * B))) :
    (rulingLevelProto B C R).recv r deg s incoming =
      let inc0 : Fin (2 ^ (8 * B)) :=
        if h : 0 < deg then incoming ⟨0, h⟩ else ⟨0, Nat.two_pow_pos _⟩
      let inc1 : Fin (2 ^ (8 * B)) :=
        if h : 1 < deg then incoming ⟨1, h⟩ else ⟨0, Nat.two_pow_pos _⟩
      { s with
        prev0 := inc0
        prev1 := inc1
        inb0 := if s.inb0.val = 0 then inc0 else s.inb0
        inb1 := if s.inb1.val = 0 then inc1 else s.inb1 } := by
  change (if r % R + 1 < R then _ else _) = _
  rw [ite_eq_left hlt]

private theorem rulingLevel_recv_last (B C R : ℕ) {r : ℕ} (hnot : ¬ r % R + 1 < R)
    (deg : ℕ) (s : RulingLevelState B) (incoming : Fin deg → Fin (2 ^ (8 * B))) :
    (rulingLevelProto B C R).recv r deg s incoming =
      let inc0 : Fin (2 ^ (8 * B)) :=
        if h : 0 < deg then incoming ⟨0, h⟩ else ⟨0, Nat.two_pow_pos _⟩
      let inc1 : Fin (2 ^ (8 * B)) :=
        if h : 1 < deg then incoming ⟨1, h⟩ else ⟨0, Nat.two_pow_pos _⟩
      let inb0' := if s.inb0.val = 0 then inc0 else s.inb0
      let inb1' := if s.inb1.val = 0 then inc1 else s.inb1
      let zeroM : Fin (2 ^ (8 * B)) := ⟨0, Nat.two_pow_pos _⟩
      if r / R < deltaPlusOneRounds 2 C then
        let newCol :=
          if s.inA then
            let msgs := dedupNbrMsgs s.uid
              (decodeOptColoringState B inb0') (decodeOptColoringState B inb1')
            deltaPlusOneStep 2 C (r / R) s.colState msgs
          else s.colState
        { s with colState := newCol, prev0 := zeroM, prev1 := zeroM, inb0 := zeroM, inb1 := zeroM }
      else if r / R < deltaPlusOneRounds 2 C + 3 then
        let c := r / R - deltaPlusOneRounds 2 C
        let join := s.inA && (Fin.clamp s.colState.mergedColor 2).val == c &&
          inb0'.val != 2 && inb1'.val != 2
        { s with
          inMIS := s.inMIS || join
          done := s.done || (r / R + 1 == deltaPlusOneRounds 2 C + 3)
          prev0 := zeroM, prev1 := zeroM, inb0 := zeroM, inb1 := zeroM }
      else
        { s with prev0 := zeroM, prev1 := zeroM, inb0 := zeroM, inb1 := zeroM } := by
  change (if r % R + 1 < R then _ else _) = _
  rw [ite_eq_right hnot]

/-- Helper for advancing `walkFirst` by one exact step when all active launches are nonzero. -/
private theorem inbox_step_walkFirst {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (A : W → Bool) {B : ℕ}
    (launch : W → Fin (2 ^ (8 * B))) (hnz : ∀ w, A w = true → (launch w).val ≠ 0)
    (u : W) (v : W) (h : S.Adj u v) (s : ℕ) :
    let prevInb : Fin (2 ^ (8 * B)) :=
      match s with
      | 0 => ⟨0, Nat.two_pow_pos _⟩
      | s' + 1 =>
        match walkFirst N A s' u v h with
        | none => ⟨0, Nat.two_pow_pos _⟩
        | some w => launch w
    let inc : Fin (2 ^ (8 * B)) :=
      match walkExact N A s u v h with
      | none => ⟨0, Nat.two_pow_pos _⟩
      | some w => launch w
    (if prevInb.val = 0 then inc else prevInb) =
      match walkFirst N A s u v h with
      | none => ⟨0, Nat.two_pow_pos _⟩
      | some w => launch w := by
  intro prevInb inc
  cases s with
  | zero =>
    dsimp only [prevInb, inc]
    rw [ite_eq_left rfl, walkFirst_zero, walkExact_zero]
  | succ s' =>
    dsimp only [prevInb, inc]
    change (if (match walkFirst N A s' u v h with
      | none => (⟨0, Nat.two_pow_pos _⟩ : Fin (2 ^ (8 * B)))
      | some w => launch w).val = 0 then _ else _) = _
    cases hwf : walkFirst N A s' u v h with
    | some w =>
      have hwa : A w = true := by
        obtain ⟨_, _, hwx'⟩ := (walkFirst_eq_some_iff N A).1 hwf
        exact (walkExact_to_walk N A hwx').1
      rw [ite_eq_right (hnz w hwa)]
      have hwf' : walkFirst N A (s' + 1) u v h = some w := by
        obtain ⟨t', ht', hwx'⟩ := (walkFirst_eq_some_iff N A).1 hwf
        exact (walkFirst_eq_some_iff N A).2 ⟨t', by omega, hwx'⟩
      rw [hwf']
    | none =>
      rw [ite_eq_left rfl]
      cases hwx : walkExact N A (s' + 1) u v h with
      | none =>
        have hwf' : walkFirst N A (s' + 1) u v h = none := by
          cases h2 : walkFirst N A (s' + 1) u v h with
          | none => rfl
          | some w =>
            obtain ⟨t', ht', ht'wx⟩ := (walkFirst_eq_some_iff N A).1 h2
            by_cases hle : t' ≤ s'
            · have := (walkFirst_eq_some_iff N A).2 ⟨t', hle, ht'wx⟩
              rw [hwf] at this; cases this
            · have heq : t' = s' + 1 := by omega
              subst heq; rw [hwx] at ht'wx; cases ht'wx
        rw [hwf']
      | some w =>
        have hwf' : walkFirst N A (s' + 1) u v h = some w :=
          (walkFirst_eq_some_iff N A).2 ⟨s' + 1, le_rfl, hwx⟩
        rw [hwf']

/-- Exact straight-through relay delivery lemma for one `R`-round block `[t * R, (t + 1) * R)`. -/
private theorem rulingLevel_relay_block {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S)
    (B C R : ℕ) (_hR : 1 ≤ R) (x : W → ℕ × Bool) (t : ℕ)
    (hclean : ∀ u,
      let st := (rulingLevelProto B C R).state N x (t * R) u
      st.inA = (x u).2 ∧ st.prev0.val = 0 ∧ st.prev1.val = 0 ∧
      st.inb0.val = 0 ∧ st.inb1.val = 0) :
    let A := fun u ↦ (x u).2
    let launch : W → Fin (2 ^ (8 * B)) := fun u ↦
      let st := (rulingLevelProto B C R).state N x (t * R) u
      if A u then
        if t < deltaPlusOneRounds 2 C then encodeOptColoringState B (some st.colState)
        else if t < deltaPlusOneRounds 2 C + 3 then smallMsg B (if st.inMIS then 2 else 1)
        else ⟨0, Nat.two_pow_pos _⟩
      else ⟨0, Nat.two_pow_pos _⟩
    ∀ s < R,
      (∀ u, ((rulingLevelProto B C R).state N x (t * R + s) u).inA = A u) ∧
      (∀ (prev cur : W) (h : S.Adj prev cur),
        (rulingLevelProto B C R).send (t * R + s) (S.degree cur)
          ((rulingLevelProto B C R).state N x (t * R + s) cur) (N.port cur ⟨prev, h.symm⟩) =
          match walkExact N A s prev cur h with
          | none => ⟨0, Nat.two_pow_pos _⟩
          | some w => launch w) ∧
      (∀ (u : W) (h0 : 0 < S.degree u),
        let nbr := (N.port u).symm ⟨0, h0⟩
        (∀ w, A w = true → (launch w).val ≠ 0) →
        ((rulingLevelProto B C R).state N x (t * R + s) u).inb0 =
          match s with
          | 0 => ⟨0, Nat.two_pow_pos _⟩
          | s' + 1 =>
            match walkFirst N A s' u nbr.1 nbr.2 with
            | none => ⟨0, Nat.two_pow_pos _⟩
            | some w => launch w) ∧
      (∀ (u : W) (h1 : 1 < S.degree u),
        let nbr := (N.port u).symm ⟨1, h1⟩
        (∀ w, A w = true → (launch w).val ≠ 0) →
        ((rulingLevelProto B C R).state N x (t * R + s) u).inb1 =
          match s with
          | 0 => ⟨0, Nat.two_pow_pos _⟩
          | s' + 1 =>
            match walkFirst N A s' u nbr.1 nbr.2 with
            | none => ⟨0, Nat.two_pow_pos _⟩
            | some w => launch w) := by
  intro A launch s hs
  have hmod : ∀ j < R, (t * R + j) % R = j := fun j hj ↦ by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  induction s with
  | zero =>
    simp only [Nat.add_zero]
    refine ⟨fun u ↦ (hclean u).1, ?_, fun u _ _ ↦ Fin.ext (hclean u).2.2.2.1,
      fun u _ _ ↦ Fin.ext (hclean u).2.2.2.2⟩
    intro prev cur h
    have hm0 : (t * R) % R = 0 := Nat.mul_mod_left t R
    have hd0 : (t * R) / R = t := Nat.mul_div_cancel t (by omega)
    rw [rulingLevel_send_zero B C R hm0, hd0, (hclean cur).1, walkExact_zero]
    by_cases ha : A cur = true
    · simp [A, ha, launch]
    · simp [A, ha]
  | succ s ih =>
    obtain ⟨ih_inA, ih_send, ih_inb0, ih_inb1⟩ := ih (by omega)
    have hlt_R : (t * R + s) % R + 1 < R := by rw [hmod s (by omega)]; exact hs
    have hstep_inA : ∀ u, ((rulingLevelProto B C R).state N x (t * R + (s + 1)) u).inA = A u := by
      intro u
      rw [← Nat.add_assoc, PortProtocol.state_succ, rulingLevel_recv_lt B C R hlt_R]
      exact ih_inA u
    have hstep_prev : ∀ u,
        ((rulingLevelProto B C R).state N x (t * R + (s + 1)) u).prev0 =
          (if h0 : 0 < S.degree u then
            let nbr := (N.port u).symm ⟨0, h0⟩
            (rulingLevelProto B C R).send (t * R + s) (S.degree nbr.1)
              ((rulingLevelProto B C R).state N x (t * R + s) nbr.1)
              (N.port nbr.1 ⟨u, nbr.2.symm⟩)
          else ⟨0, Nat.two_pow_pos _⟩) ∧
        ((rulingLevelProto B C R).state N x (t * R + (s + 1)) u).prev1 =
          (if h1 : 1 < S.degree u then
            let nbr := (N.port u).symm ⟨1, h1⟩
            (rulingLevelProto B C R).send (t * R + s) (S.degree nbr.1)
              ((rulingLevelProto B C R).state N x (t * R + s) nbr.1)
              (N.port nbr.1 ⟨u, nbr.2.symm⟩)
          else ⟨0, Nat.two_pow_pos _⟩) := by
      intro u
      rw [← Nat.add_assoc, PortProtocol.state_succ, rulingLevel_recv_lt B C R hlt_R]
      exact ⟨rfl, rfl⟩
    refine ⟨hstep_inA, ?_, ?_, ?_⟩
    · intro prev cur h
      have hpos : (t * R + (s + 1)) % R ≠ 0 := by rw [hmod (s + 1) hs]; omega
      rw [rulingLevel_send_pos B C R hpos, hstep_inA cur]
      by_cases ha : A cur = true
      · simp [ha, walkExact_succ]
      · simp only [ha, Bool.not_false, Bool.true_and, walkExact_succ]
        by_cases h2 : S.degree cur = 2
        · simp only [h2, decide_true, ↓reduceIte]
          have hq : (N.port cur ⟨prev, h.symm⟩).val < 2 := h2 ▸ (N.port cur ⟨prev, h.symm⟩).isLt
          have h0 : 0 < S.degree cur := by omega
          have h1 : 1 < S.degree cur := by omega
          rw [otherNeighbor_eq, dite_eq_left h2]
          dsimp only
          by_cases hq0 : (N.port cur ⟨prev, h.symm⟩).val = 0
          · rw [ite_eq_left hq0, (hstep_prev cur).2, dite_eq_left h1,
              ih_send cur _ ((N.port cur).symm ⟨1, h1⟩).2]
            have hidx : (⟨1 - (N.port cur ⟨prev, h.symm⟩).val, by omega⟩ :
                Fin (S.degree cur)) = ⟨1, h1⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx]; simp
          · rw [ite_eq_right hq0, (hstep_prev cur).1, dite_eq_left h0,
              ih_send cur _ ((N.port cur).symm ⟨0, h0⟩).2]
            have hidx : (⟨1 - (N.port cur ⟨prev, h.symm⟩).val, by omega⟩ :
                Fin (S.degree cur)) = ⟨0, h0⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx]; simp
        · simp only [h2, decide_false]
          rw [otherNeighbor_eq, dite_eq_right h2]
          rfl
    · intro u h0 nbr hnz
      rw [← Nat.add_assoc, PortProtocol.state_succ, rulingLevel_recv_lt B C R hlt_R]
      dsimp only
      rw [dite_eq_left h0, ih_send, ih_inb0 u h0 hnz]
      exact inbox_step_walkFirst N A launch hnz u
        ((N.port u).symm ⟨0, h0⟩).1 ((N.port u).symm ⟨0, h0⟩).2 s
    · intro u h1 nbr hnz
      rw [← Nat.add_assoc, PortProtocol.state_succ, rulingLevel_recv_lt B C R hlt_R]
      dsimp only
      rw [dite_eq_left h1, ih_send, ih_inb1 u h1 hnz]
      exact inbox_step_walkFirst N A launch hnz u
        ((N.port u).symm ⟨1, h1⟩).1 ((N.port u).symm ⟨1, h1⟩).2 s

/-- End-of-block inbox characterization at the final round `t * R + (R - 1)` of block `t`. -/
private theorem rulingLevel_block_inb {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S)
    (B C R : ℕ) (hR : 1 ≤ R) (x : W → ℕ × Bool) (t : ℕ)
    (hclean : ∀ u,
      let st := (rulingLevelProto B C R).state N x (t * R) u
      st.inA = (x u).2 ∧ st.prev0.val = 0 ∧ st.prev1.val = 0 ∧
      st.inb0.val = 0 ∧ st.inb1.val = 0)
    (hnz : ∀ w, (x w).2 = true →
      (let st := (rulingLevelProto B C R).state N x (t * R) w
       if (x w).2 then
         if t < deltaPlusOneRounds 2 C then encodeOptColoringState B (some st.colState)
         else if t < deltaPlusOneRounds 2 C + 3 then smallMsg B (if st.inMIS then 2 else 1)
         else ⟨0, Nat.two_pow_pos _⟩
       else ⟨0, Nat.two_pow_pos _⟩).val ≠ 0)
    (u : W) :
    let A := fun w ↦ (x w).2
    let launch : W → Fin (2 ^ (8 * B)) := fun w ↦
      let st := (rulingLevelProto B C R).state N x (t * R) w
      if A w then
        if t < deltaPlusOneRounds 2 C then encodeOptColoringState B (some st.colState)
        else if t < deltaPlusOneRounds 2 C + 3 then smallMsg B (if st.inMIS then 2 else 1)
        else ⟨0, Nat.two_pow_pos _⟩
      else ⟨0, Nat.two_pow_pos _⟩
    let stLast := (rulingLevelProto B C R).state N x (t * R + (R - 1)) u
    let inc (p : Fin (S.degree u)) :=
      let nbr := (N.port u).symm p
      (rulingLevelProto B C R).send (t * R + (R - 1)) (S.degree nbr.1)
        ((rulingLevelProto B C R).state N x (t * R + (R - 1)) nbr.1)
        (N.port nbr.1 ⟨u, nbr.2.symm⟩)
    let inc0 : Fin (2 ^ (8 * B)) :=
      if h : 0 < S.degree u then inc ⟨0, h⟩ else ⟨0, Nat.two_pow_pos _⟩
    let inc1 : Fin (2 ^ (8 * B)) :=
      if h : 1 < S.degree u then inc ⟨1, h⟩ else ⟨0, Nat.two_pow_pos _⟩
    (if stLast.inb0.val = 0 then inc0 else stLast.inb0) =
      (if h0 : 0 < S.degree u then
        let nbr := (N.port u).symm ⟨0, h0⟩
        match walkFirst N A (R - 1) u nbr.1 nbr.2 with
        | none => ⟨0, Nat.two_pow_pos _⟩
        | some w => launch w
      else ⟨0, Nat.two_pow_pos _⟩) ∧
    (if stLast.inb1.val = 0 then inc1 else stLast.inb1) =
      (if h1 : 1 < S.degree u then
        let nbr := (N.port u).symm ⟨1, h1⟩
        match walkFirst N A (R - 1) u nbr.1 nbr.2 with
        | none => ⟨0, Nat.two_pow_pos _⟩
        | some w => launch w
      else ⟨0, Nat.two_pow_pos _⟩) := by
  intro A launch stLast inc inc0 inc1
  obtain ⟨_, hsend, hinb0, hinb1⟩ :=
    rulingLevel_relay_block N B C R hR x t hclean (R - 1) (by omega)
  have hzero_inb : ∀ (k : ℕ), k < R →
      (¬ 0 < S.degree u → ((rulingLevelProto B C R).state N x (t * R + k) u).inb0.val = 0) ∧
      (¬ 1 < S.degree u → ((rulingLevelProto B C R).state N x (t * R + k) u).inb1.val = 0) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ ↦ (hclean u).2.2.2.1, fun _ ↦ (hclean u).2.2.2.2⟩
    | succ k ihk =>
      obtain ⟨ih0, ih1⟩ := ihk (by omega)
      have hlt_k : (t * R + k) % R + 1 < R := by
        rw [Nat.add_comm (t * R) k, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        exact hk
      constructor
      · intro hnot
        rw [← Nat.add_assoc, PortProtocol.state_succ, rulingLevel_recv_lt B C R hlt_k]
        dsimp only
        rw [ih0 hnot, ite_eq_left rfl, dite_eq_right hnot]
      · intro hnot
        rw [← Nat.add_assoc, PortProtocol.state_succ, rulingLevel_recv_lt B C R hlt_k]
        dsimp only
        rw [ih1 hnot, ite_eq_left rfl, dite_eq_right hnot]
  constructor
  · by_cases h0 : 0 < S.degree u
    · rw [dite_eq_left h0]
      have hinc0 : inc0 =
          match walkExact N A (R - 1) u ((N.port u).symm ⟨0, h0⟩).1 ((N.port u).symm ⟨0, h0⟩).2 with
          | none => ⟨0, Nat.two_pow_pos _⟩
          | some w => launch w := by
        dsimp only [inc0, inc]; rw [dite_eq_left h0]; exact hsend _ _ _
      rw [hinc0, hinb0 u h0 hnz]
      exact inbox_step_walkFirst N A launch hnz u
        ((N.port u).symm ⟨0, h0⟩).1 ((N.port u).symm ⟨0, h0⟩).2 (R - 1)
    · rw [dite_eq_right h0, ite_eq_left ((hzero_inb (R - 1) (by omega)).1 h0)]
      dsimp only [inc0]; rw [dite_eq_right h0]
  · by_cases h1 : 1 < S.degree u
    · rw [dite_eq_left h1]
      have hinc1 : inc1 =
          match walkExact N A (R - 1) u ((N.port u).symm ⟨1, h1⟩).1 ((N.port u).symm ⟨1, h1⟩).2 with
          | none => ⟨0, Nat.two_pow_pos _⟩
          | some w => launch w := by
        dsimp only [inc1, inc]; rw [dite_eq_left h1]; exact hsend _ _ _
      rw [hinc1, hinb1 u h1 hnz]
      exact inbox_step_walkFirst N A launch hnz u
        ((N.port u).symm ⟨1, h1⟩).1 ((N.port u).symm ⟨1, h1⟩).2 (R - 1)
    · rw [dite_eq_right h1, ite_eq_left ((hzero_inb (R - 1) (by omega)).2 h1)]
      dsimp only [inc1]; rw [dite_eq_right h1]

/-- Core correctness of one doubling level: `rulingLevelProto B C R` produces an MIS of
`rulingGraph N hdeg A R` contained in `A`, preserving node UIDs. -/
private theorem rulingLevelProto_spec {W : Type*} [Finite W]
    {S : SimpleGraph W} [S.LocallyFinite] (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2)
    {B C R : ℕ} (hB : 3 ≤ B) (hCB : C ≤ 2 ^ B) (hR : 1 ≤ R)
    {uid : W → ℕ} (huid_inj : Function.Injective uid) (huid_lt : ∀ w, uid w < C)
    (A : W → Bool) :
    let x : W → ℕ × Bool := fun u ↦ (uid u, A u)
    let out := (rulingLevelProto B C R).run N x (rulingLevelRounds C R)
    (∀ u, (out u).1 = uid u) ∧
    (∀ u, (out u).2 = true → A u = true) ∧
    (∀ u v, (rulingGraph N hdeg A R).Adj u v → (out u).2 = true → (out v).2 = false) ∧
    (∀ u, A u = true → (out u).2 = false →
      ∃ v, (rulingGraph N hdeg A R).Adj u v ∧ (out v).2 = true) := by
  classical
  have _ := Fintype.ofFinite W
  intro x out
  set H := rulingGraph N hdeg A R
  have hHΔ : H.maxDegree ≤ 2 := rulingGraph_maxDegree_le_two N hdeg A R
  set Tcol := deltaPlusOneRounds 2 C
  have hstep_fields : ∀ t s, s < R → ∀ u,
      ((rulingLevelProto B C R).state N x (t * R + s) u).uid =
        ((rulingLevelProto B C R).state N x (t * R) u).uid ∧
      ((rulingLevelProto B C R).state N x (t * R + s) u).inA =
        ((rulingLevelProto B C R).state N x (t * R) u).inA ∧
      ((rulingLevelProto B C R).state N x (t * R + s) u).colState =
        ((rulingLevelProto B C R).state N x (t * R) u).colState ∧
      ((rulingLevelProto B C R).state N x (t * R + s) u).inMIS =
        ((rulingLevelProto B C R).state N x (t * R) u).inMIS ∧
      ((rulingLevelProto B C R).state N x (t * R + s) u).done =
        ((rulingLevelProto B C R).state N x (t * R) u).done := by
    intro t s hs
    induction s with
    | zero => intro u; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ s ihs =>
      intro u
      have hlt_s : (t * R + s) % R + 1 < R := by
        rw [Nat.add_comm (t * R) s, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        exact hs
      rw [← Nat.add_assoc, PortProtocol.state_succ, rulingLevel_recv_lt B C R hlt_s]
      exact ihs (by omega) u
  have hclean_all : ∀ t u,
      let st := (rulingLevelProto B C R).state N x (t * R) u
      st.uid = uid u ∧ st.inA = A u ∧ st.prev0.val = 0 ∧ st.prev1.val = 0 ∧
      st.inb0.val = 0 ∧ st.inb1.val = 0 := by
    intro t
    induction t with
    | zero => intro u; simp [rulingLevelProto, x]
    | succ t ih =>
      intro u
      have hstep : (t + 1) * R = (t * R + (R - 1)) + 1 := by
        rw [Nat.add_mul, one_mul]; omega
      have hnot : ¬ (t * R + (R - 1)) % R + 1 < R := by
        rw [Nat.add_comm (t * R) (R - 1), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hstep, PortProtocol.state_succ, rulingLevel_recv_last B C R hnot]
      have hf := hstep_fields t (R - 1) (by omega) u
      have hprev := ih u
      dsimp only
      split_ifs <;> exact ⟨hf.1.trans hprev.1, hf.2.1.trans hprev.2.1, rfl, rfl, rfl, rfl⟩
  have hcol_phase : ∀ t ≤ Tcol, ∀ u,
      (A u = true → ((rulingLevelProto B C R).state N x (t * R) u).colState =
        (deltaPlusOneColoring 2 C).state H uid t u) ∧
      ((rulingLevelProto B C R).state N x (t * R) u).inMIS = false ∧
      ((rulingLevelProto B C R).state N x (t * R) u).done = false := by
    intro t ht
    induction t with
    | zero =>
      intro u
      simp only [Nat.zero_mul]
      exact ⟨fun _ ↦ rfl, rfl, rfl⟩
    | succ t ih =>
      have ht_lt : t < Tcol := by omega
      have ih' := ih (by omega)
      have hnz : ∀ w, (x w).2 = true →
          (let st := (rulingLevelProto B C R).state N x (t * R) w
           if (x w).2 then
             if t < Tcol then encodeOptColoringState B (some st.colState)
             else if t < Tcol + 3 then smallMsg B (if st.inMIS then 2 else 1)
             else ⟨0, Nat.two_pow_pos _⟩
           else ⟨0, Nat.two_pow_pos _⟩).val ≠ 0 := by
        intro w hw
        dsimp only
        rw [ite_eq_left hw, ite_eq_left ht_lt, (ih' w).1 hw]
        exact (encodeOptColoringState_spec hB
          (deltaPlusOneColoring_bounded H hHΔ hB hCB huid_inj huid_lt t w).1).1
      intro u
      have hstep : (t + 1) * R = (t * R + (R - 1)) + 1 := by
        rw [Nat.add_mul, one_mul]; omega
      have hdiv : (t * R + (R - 1)) / R = t := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hnot : ¬ (t * R + (R - 1)) % R + 1 < R := by
        rw [Nat.add_comm (t * R) (R - 1), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
      obtain ⟨hinb0, hinb1⟩ := rulingLevel_block_inb N B C R hR x t
        (fun w ↦ (hclean_all t w).2) hnz u
      have hfields := hstep_fields t (R - 1) (by omega) u
      rw [hstep, PortProtocol.state_succ, rulingLevel_recv_last B C R hnot]
      dsimp only
      rw [hdiv, ite_eq_left ht_lt]
      refine ⟨fun hau ↦ ?_, hfields.2.2.2.1.trans (ih' u).2.1,
        hfields.2.2.2.2.trans (ih' u).2.2⟩
      rw [hfields.2.1, (hclean_all t u).2.1, ite_eq_left hau, hfields.1, (hclean_all t u).1,
        hfields.2.2.1, (ih' u).1 hau, hinb0, hinb1]
      have hdec : ∀ (o : Option W),
          decodeOptColoringState B
            (match o with
             | none => ⟨0, Nat.two_pow_pos _⟩
             | some w =>
               let st := (rulingLevelProto B C R).state N x (t * R) w
               if A w then
                 if t < Tcol then encodeOptColoringState B (some st.colState)
                 else if t < Tcol + 3 then smallMsg B (if st.inMIS then 2 else 1)
                 else ⟨0, Nat.two_pow_pos _⟩
               else ⟨0, Nat.two_pow_pos _⟩) =
          (o.filter fun w ↦ A w).map ((deltaPlusOneColoring 2 C).state H uid t) := by
        intro o
        cases o with
        | none => exact decodeOptColoringState_zero B
        | some w =>
          by_cases haw : A w = true
          · simp only [haw, ↓reduceIte, ht_lt, Option.filter, Option.map]
            rw [(ih' w).1 haw]
            exact (encodeOptColoringState_spec hB
              (deltaPlusOneColoring_bounded H hHΔ hB hCB huid_inj huid_lt t w).1).2
          · simp only [haw, Option.filter, Option.map]
            exact decodeOptColoringState_zero B
      have hwf_A : ∀ (p : Fin (S.degree u)),
          ((walkFirst N A (R - 1) u ((N.port u).symm p).1 ((N.port u).symm p).2).filter
            fun w ↦ A w) =
            walkFirst N A (R - 1) u ((N.port u).symm p).1 ((N.port u).symm p).2 := by
        intro p
        cases hwf : walkFirst N A (R - 1) u ((N.port u).symm p).1 ((N.port u).symm p).2 with
        | none => rfl
        | some w =>
          obtain ⟨_, _, hwx⟩ := (walkFirst_eq_some_iff N A).1 hwf
          simp [Option.filter, (walkExact_to_walk N A hwx).1]
      have h0_eq : decodeOptColoringState B
          (if h0 : 0 < S.degree u then
            match walkFirst N A (R - 1) u ((N.port u).symm ⟨0, h0⟩).1
                ((N.port u).symm ⟨0, h0⟩).2 with
            | none => ⟨0, Nat.two_pow_pos _⟩
            | some w =>
              let st := (rulingLevelProto B C R).state N x (t * R) w
              if A w then
                if t < Tcol then encodeOptColoringState B (some st.colState)
                else if t < Tcol + 3 then smallMsg B (if st.inMIS then 2 else 1)
                else ⟨0, Nat.two_pow_pos _⟩
              else ⟨0, Nat.two_pow_pos _⟩
          else ⟨0, Nat.two_pow_pos _⟩) =
          (if h0 : 0 < S.degree u then
            walkFirst N A (R - 1) u ((N.port u).symm ⟨0, h0⟩).1 ((N.port u).symm ⟨0, h0⟩).2
          else none).map ((deltaPlusOneColoring 2 C).state H uid t) := by
        by_cases h0 : 0 < S.degree u
        · rw [dite_eq_left h0, dite_eq_left h0, hdec, hwf_A ⟨0, h0⟩]
        · rw [dite_eq_right h0, dite_eq_right h0, decodeOptColoringState_zero]; rfl
      have h1_eq : decodeOptColoringState B
          (if h1 : 1 < S.degree u then
            match walkFirst N A (R - 1) u ((N.port u).symm ⟨1, h1⟩).1
                ((N.port u).symm ⟨1, h1⟩).2 with
            | none => ⟨0, Nat.two_pow_pos _⟩
            | some w =>
              let st := (rulingLevelProto B C R).state N x (t * R) w
              if A w then
                if t < Tcol then encodeOptColoringState B (some st.colState)
                else if t < Tcol + 3 then smallMsg B (if st.inMIS then 2 else 1)
                else ⟨0, Nat.two_pow_pos _⟩
              else ⟨0, Nat.two_pow_pos _⟩
          else ⟨0, Nat.two_pow_pos _⟩) =
          (if h1 : 1 < S.degree u then
            walkFirst N A (R - 1) u ((N.port u).symm ⟨1, h1⟩).1 ((N.port u).symm ⟨1, h1⟩).2
          else none).map ((deltaPlusOneColoring 2 C).state H uid t) := by
        by_cases h1 : 1 < S.degree u
        · rw [dite_eq_left h1, dite_eq_left h1, hdec, hwf_A ⟨1, h1⟩]
        · rw [dite_eq_right h1, dite_eq_right h1, decodeOptColoringState_zero]; rfl
      rw [h0_eq, h1_eq, dedupNbrMsgs_eq_neighborFinset N hdeg A R huid_inj _
        (fun w ↦ (deltaPlusOneColoring_bounded H hHΔ hB hCB huid_inj huid_lt t w).2.1) hau]
      rfl
  set col : W → Fin 3 := (deltaPlusOneColoring 2 C).run H uid Tcol
  have hcol_prop : ∀ u v, H.Adj u v → col u ≠ col v :=
    (SimpleGraph.isProperColoring_iff H).1
      (deltaPlusOneColoring_isProperColoring H hHΔ huid_inj huid_lt le_rfl)
  have h2_lt : 2 < 2 ^ (8 * B) :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 3) (Nat.pow_le_pow_right two_pos (by omega))
  have hsmall : ∀ b : Bool, (smallMsg B (if b then 2 else 1)).val = if b then 2 else 1 := by
    intro b; cases b <;> simp [smallMsg, h2_lt, Nat.lt_of_succ_lt h2_lt]
  have hmis_phase : ∀ c ≤ 3,
      (∀ u, A u = true →
        ((rulingLevelProto B C R).state N x ((Tcol + c) * R) u).colState =
          (deltaPlusOneColoring 2 C).state H uid Tcol u) ∧
      (∀ u, ((rulingLevelProto B C R).state N x ((Tcol + c) * R) u).inMIS = true →
        A u = true ∧ (col u).val < c) ∧
      (∀ u v, H.Adj u v →
        ((rulingLevelProto B C R).state N x ((Tcol + c) * R) u).inMIS = true →
        ((rulingLevelProto B C R).state N x ((Tcol + c) * R) v).inMIS = false) ∧
      (∀ u, A u = true → (col u).val < c →
        ((rulingLevelProto B C R).state N x ((Tcol + c) * R) u).inMIS = false →
        ∃ v, H.Adj u v ∧
          ((rulingLevelProto B C R).state N x ((Tcol + c) * R) v).inMIS = true) ∧
      (c = 3 → ∀ u, ((rulingLevelProto B C R).state N x ((Tcol + c) * R) u).done = true) := by
    intro c hc
    induction c with
    | zero =>
      simp only [Nat.add_zero]
      refine ⟨fun u hu ↦ (hcol_phase Tcol le_rfl u).1 hu, ?_, ?_, ?_, ?_⟩
      · intro u h; rw [(hcol_phase Tcol le_rfl u).2.1] at h; cases h
      · intro u _ _ h; rw [(hcol_phase Tcol le_rfl u).2.1] at h; cases h
      · intro _ _ h; omega
      · intro h; omega
    | succ c ih =>
      obtain ⟨ih_col, ih_sub, ih_ind, ih_max, _⟩ := ih (by omega)
      set t := Tcol + c
      have hnt : ¬ t < Tcol := by omega
      have hlt3 : t < Tcol + 3 := by omega
      have hnz : ∀ w, (x w).2 = true →
          (let st := (rulingLevelProto B C R).state N x (t * R) w
           if (x w).2 then
             if t < Tcol then encodeOptColoringState B (some st.colState)
             else if t < Tcol + 3 then smallMsg B (if st.inMIS then 2 else 1)
             else ⟨0, Nat.two_pow_pos _⟩
           else ⟨0, Nat.two_pow_pos _⟩).val ≠ 0 := by
        intro w hw
        dsimp only
        rw [ite_eq_left hw, ite_eq_right hnt, ite_eq_left hlt3, hsmall]
        split_ifs <;> omega
      have hnext : ∀ u,
          ((rulingLevelProto B C R).state N x ((t + 1) * R) u).colState =
            ((rulingLevelProto B C R).state N x (t * R) u).colState ∧
          ((rulingLevelProto B C R).state N x ((t + 1) * R) u).inMIS =
            (((rulingLevelProto B C R).state N x (t * R) u).inMIS ||
              (A u && ((col u).val == c) &&
               !(decide (∃ v, H.Adj u v ∧
                 ((rulingLevelProto B C R).state N x (t * R) v).inMIS = true)))) ∧
          (c = 2 → ((rulingLevelProto B C R).state N x ((t + 1) * R) u).done = true) := by
        intro u
        have hstep : (t + 1) * R = (t * R + (R - 1)) + 1 := by
          rw [Nat.add_mul, one_mul]; omega
        have hdiv : (t * R + (R - 1)) / R = t := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hnot : ¬ (t * R + (R - 1)) % R + 1 < R := by
          rw [Nat.add_comm (t * R) (R - 1), Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
          omega
        obtain ⟨hinb0, hinb1⟩ := rulingLevel_block_inb N B C R hR x t
          (fun w ↦ (hclean_all t w).2) hnz u
        have hf := hstep_fields t (R - 1) (by omega) u
        rw [hstep, PortProtocol.state_succ, rulingLevel_recv_last B C R hnot]
        dsimp only
        rw [hdiv, ite_eq_right hnt, ite_eq_left hlt3]
        refine ⟨hf.2.2.1, ?_, fun hc2 ↦ ?_⟩
        swap
        · have ht3 : t + 1 = Tcol + 3 := by omega
          simp [ht3, Tcol]
        rw [hf.2.2.2.1, hf.2.1, (hclean_all t u).2.1, hf.2.2.1, hinb0, hinb1]
        by_cases hau : A u = true
        · rw [ih_col u hau]
          have hsub_c : t - Tcol = c := by omega
          rw [hsub_c]
          have hcol_eq : (Fin.clamp ((deltaPlusOneColoring 2 C).state H uid Tcol u).mergedColor 2) =
              col u := rfl
          rw [hcol_eq]
          by_cases hcu : (col u).val = c
          · have hno_self : ((rulingLevelProto B C R).state N x (t * R) u).inMIS = false := by
              by_contra htr
              have hlt := (ih_sub u (Bool.eq_true_of_not_eq_false htr)).2
              omega
            let launch_t : W → Fin (2 ^ (8 * B)) := fun w ↦
              let st := (rulingLevelProto B C R).state N x (t * R) w
              if A w then
                if t < Tcol then encodeOptColoringState B (some st.colState)
                else if t < Tcol + 3 then smallMsg B (if st.inMIS then 2 else 1)
                else ⟨0, Nat.two_pow_pos _⟩
              else ⟨0, Nat.two_pow_pos _⟩
            set m0 : Fin (2 ^ (8 * B)) :=
              if h0 : 0 < S.degree u then
                match walkFirst N A (R - 1) u ((N.port u).symm ⟨0, h0⟩).1
                    ((N.port u).symm ⟨0, h0⟩).2 with
                | none => ⟨0, Nat.two_pow_pos _⟩
                | some w => launch_t w
              else ⟨0, Nat.two_pow_pos _⟩
            set m1 : Fin (2 ^ (8 * B)) :=
              if h1 : 1 < S.degree u then
                match walkFirst N A (R - 1) u ((N.port u).symm ⟨1, h1⟩).1
                    ((N.port u).symm ⟨1, h1⟩).2 with
                | none => ⟨0, Nat.two_pow_pos _⟩
                | some w => launch_t w
              else ⟨0, Nat.two_pow_pos _⟩
            have hnbr2 : (m0.val = 2 ∨ m1.val = 2) ↔
                ∃ v, H.Adj u v ∧
                  ((rulingLevelProto B C R).state N x (t * R) v).inMIS = true := by
              constructor
              · intro hor
                rcases hor with h0 | h1
                · dsimp only [m0] at h0
                  split_ifs at h0 with hpos
                  cases hwf : walkFirst N A (R - 1) u ((N.port u).symm ⟨0, hpos⟩).1
                      ((N.port u).symm ⟨0, hpos⟩).2 with
                  | none => rw [hwf] at h0; simp at h0
                  | some w =>
                    rw [hwf] at h0
                    have haw : A w = true := by
                      obtain ⟨_, _, hwx⟩ := (walkFirst_eq_some_iff N A).1 hwf
                      exact (walkExact_to_walk N A hwx).1
                    simp only [launch_t, haw, ↓reduceIte, hnt, hlt3, hsmall] at h0
                    have hwm : ((rulingLevelProto B C R).state N x (t * R) w).inMIS = true := by
                      by_contra hf'; simp [Bool.eq_false_iff.2 hf'] at h0
                    have hne : u ≠ w := by rintro rfl; rw [hno_self] at hwm; cases hwm
                    exact ⟨w, ⟨hne, hau, haw, ⟨0, hpos⟩, hwf⟩, hwm⟩
                · dsimp only [m1] at h1
                  split_ifs at h1 with hpos
                  cases hwf : walkFirst N A (R - 1) u ((N.port u).symm ⟨1, hpos⟩).1
                      ((N.port u).symm ⟨1, hpos⟩).2 with
                  | none => rw [hwf] at h1; simp at h1
                  | some w =>
                    rw [hwf] at h1
                    have haw : A w = true := by
                      obtain ⟨_, _, hwx⟩ := (walkFirst_eq_some_iff N A).1 hwf
                      exact (walkExact_to_walk N A hwx).1
                    simp only [launch_t, haw, ↓reduceIte, hnt, hlt3, hsmall] at h1
                    have hwm : ((rulingLevelProto B C R).state N x (t * R) w).inMIS = true := by
                      by_contra hf'; simp [Bool.eq_false_iff.2 hf'] at h1
                    have hne : u ≠ w := by rintro rfl; rw [hno_self] at hwm; cases hwm
                    exact ⟨w, ⟨hne, hau, haw, ⟨1, hpos⟩, hwf⟩, hwm⟩
              · rintro ⟨v, ⟨_, _, hav, p, hwf⟩, hvm⟩
                have hp01 : p.val = 0 ∨ p.val = 1 := by
                  have := p.isLt; have := hdeg u; omega
                rcases hp01 with hp0 | hp1
                · left
                  have hpos : 0 < S.degree u := by have := p.isLt; omega
                  have hp_eq : p = ⟨0, hpos⟩ := Fin.ext hp0
                  dsimp only [m0]
                  rw [dite_eq_left hpos, ← hp_eq, hwf]
                  simp only [launch_t, hav, ↓reduceIte, hnt, hlt3, hvm]
                  exact hsmall true
                · right
                  have hpos : 1 < S.degree u := by have := p.isLt; omega
                  have hp_eq : p = ⟨1, hpos⟩ := Fin.ext hp1
                  dsimp only [m1]
                  rw [dite_eq_left hpos, ← hp_eq, hwf]
                  simp only [launch_t, hav, ↓reduceIte, hnt, hlt3, hvm]
                  exact hsmall true
            change (((rulingLevelProto B C R).state N x (t * R) u).inMIS ||
                (A u && ((col u).val == c) && (m0.val != 2) && (m1.val != 2))) = _
            by_cases hex : ∃ v, H.Adj u v ∧
                ((rulingLevelProto B C R).state N x (t * R) v).inMIS = true
            · have hor := hnbr2.2 hex
              have hdecT : decide (∃ v, H.Adj u v ∧
                  ((rulingLevelProto B C R).state N x (t * R) v).inMIS = true) = true :=
                decide_eq_true hex
              simp only [hau, hcu, beq_self_eq_true, Bool.true_and, hdecT,
                Bool.not_true, Bool.and_false, Bool.or_false]
              rcases hor with h0 | h1
              · simp [h0]
              · simp [h1]
            · have hnor := not_or.1 (mt hnbr2.1 hex)
              have hdecF : decide (∃ v, H.Adj u v ∧
                  ((rulingLevelProto B C R).state N x (t * R) v).inMIS = true) = false :=
                decide_eq_false hex
              have hm0 : (m0.val != 2) = true := bne_iff_ne.2 hnor.1
              have hm1 : (m1.val != 2) = true := bne_iff_ne.2 hnor.2
              simp [hau, hcu, hdecF, hm0, hm1]
          · have hbeq : ((col u).val == c) = false := beq_false_of_ne hcu
            simp [hau, hbeq]
        · simp [hau]
      have ht1 : Tcol + (c + 1) = t + 1 := by omega
      rw [ht1]
      refine ⟨fun u hu ↦ (hnext u).1.trans (ih_col u hu), ?_, ?_, ?_,
        fun hc3 u ↦ (hnext u).2.2 (by omega)⟩
      · intro u hm
        rw [(hnext u).2.1, Bool.or_eq_true] at hm
        rcases hm with hprev | hnew
        · obtain ⟨ha, hlt⟩ := ih_sub u hprev; exact ⟨ha, by omega⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at hnew
          exact ⟨hnew.1.1, by omega⟩
      · intro u v huv hu_in
        rw [(hnext u).2.1, Bool.or_eq_true] at hu_in
        rw [(hnext v).2.1, Bool.or_eq_false_iff]
        rcases hu_in with hu_prev | hu_new
        · refine ⟨ih_ind u v huv hu_prev, ?_⟩
          simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
          right; exact ⟨u, huv.symm, hu_prev⟩
        · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
            decide_eq_false_iff_not] at hu_new
          have hv_prev : ((rulingLevelProto B C R).state N x (t * R) v).inMIS = false := by
            by_contra htr
            exact hu_new.2 ⟨v, huv, Bool.eq_true_of_not_eq_false htr⟩
          refine ⟨hv_prev, ?_⟩
          have hne_col : (col v).val ≠ c := by
            intro heq; exact hcol_prop u v huv (Fin.ext (hu_new.1.2.trans heq.symm))
          simp [hne_col]
      · intro u hau hlt hfalse
        rw [(hnext u).2.1, Bool.or_eq_false_iff] at hfalse
        by_cases hlt' : (col u).val < c
        · obtain ⟨v, huv, hvm⟩ := ih_max u hau hlt' hfalse.1
          exact ⟨v, huv, by rw [(hnext v).2.1, hvm]; rfl⟩
        · have hcu : (col u).val = c := by omega
          have h2 := hfalse.2
          simp only [hau, hcu, beq_self_eq_true, Bool.true_and, Bool.not_eq_false',
            decide_eq_true_eq] at h2
          obtain ⟨v, huv, hvm⟩ := h2
          exact ⟨v, huv, by rw [(hnext v).2.1, hvm]; rfl⟩
  obtain ⟨_, hsub, hind, hmax, hdone⟩ := hmis_phase 3 le_rfl
  have hrun_eq : ∀ u, out u =
      (uid u, ((rulingLevelProto B C R).state N x ((Tcol + 3) * R) u).inMIS) := by
    intro u
    have hRmul : rulingLevelRounds C R = (Tcol + 3) * R := by
      unfold rulingLevelRounds; rw [Nat.mul_comm]
    dsimp only [out, PortProtocol.run]
    rw [hRmul]
    change (((rulingLevelProto B C R).state N x ((Tcol + 3) * R) u).uid,
      if ((rulingLevelProto B C R).state N x ((Tcol + 3) * R) u).done then _ else _) = _
    rw [(hclean_all (Tcol + 3) u).1, hdone rfl u, ite_eq_left rfl]
  refine ⟨fun u ↦ by rw [hrun_eq], fun u hm ↦ ?_, fun u v huv hm ↦ ?_, fun u hau hf ↦ ?_⟩
  · rw [hrun_eq] at hm; exact (hsub u hm).1
  · rw [hrun_eq] at hm ⊢; exact hind u v huv hm
  · rw [hrun_eq] at hf
    obtain ⟨v, huv, hv⟩ := hmax u hau (col u).isLt hf
    exact ⟨v, huv, by rw [hrun_eq]; exact hv⟩

/-! ### Multi-Level Doubling Ruling-Set Protocol -/

/-- Exact raw `(8 * B)`-bit round count across `m` doubling levels. -/
@[expose] def deg2RulingRawRounds (C : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => deg2RulingRawRounds C m + rulingLevelRounds C (2 ^ (m + 1) - 1)

/-- Exact `B`-bit round count of `deg2RulingProtocol B C m`. -/
@[expose] def deg2RulingRounds (C m : ℕ) : ℕ :=
  8 * deg2RulingRawRounds C m

private theorem deg2RulingRawRounds_le (C : ℕ) :
    ∀ m, deg2RulingRawRounds C m ≤ 2 * 2 ^ m * (34 + Nat.logStar C)
  | 0 => by simp [deg2RulingRawRounds]
  | m + 1 => by
    have ih := deg2RulingRawRounds_le C m
    have hstep : rulingLevelRounds C (2 ^ (m + 1) - 1) ≤
        2 ^ (m + 1) * (34 + Nat.logStar C) := by
      unfold rulingLevelRounds deltaPlusOneRounds
      have h1 : 2 ^ (m + 1) - 1 ≤ 2 ^ (m + 1) := Nat.sub_le _ _
      have h2 : 1 + Nat.logStar C + 5 * 2 * (2 + 1) + 3 = 34 + Nat.logStar C := by omega
      rw [h2]
      exact Nat.mul_le_mul_right _ h1
    dsimp only [deg2RulingRawRounds]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    nlinarith

/-- Explicit round bound `deg2RulingRounds C m ≤ 16 * 2 ^ m * (34 + Nat.logStar C)`. -/
theorem deg2RulingRounds_le (C m : ℕ) :
    deg2RulingRounds C m ≤ 16 * 2 ^ m * (34 + Nat.logStar C) := by
  unfold deg2RulingRounds
  have h := deg2RulingRawRounds_le C m
  nlinarith

/-- Raw `(8 * B)`-bit protocol chaining `m` doubling levels via `portAppend`. -/
@[expose] def deg2RulingRawProto (B C : ℕ) :
    ℕ → CongestProtocol (8 * B) (ℕ × Bool) (RulingLevelState B) (ℕ × Bool)
  | 0 => rulingLevelProto B C 1
  | m + 1 =>
    portAppend (deg2RulingRawProto B C m) (deg2RulingRawRounds C m)
      (rulingLevelProto B C (2 ^ (m + 1) - 1))

private theorem deg2RulingRawProto_init_eq (B C : ℕ) :
    ∀ m d x, (deg2RulingRawProto B C m).init d x = (rulingLevelProto B C 1).init d x
  | 0, _, _ => rfl
  | m + 1, d, x => by
    dsimp only [deg2RulingRawProto, portAppend]
    split_ifs
    · rfl
    · exact deg2RulingRawProto_init_eq B C m d x

private theorem deg2RulingRawProto_output_eq (B C : ℕ) :
    ∀ m, (deg2RulingRawProto B C m).output = (rulingLevelProto B C 1).output
  | 0 => rfl
  | _ + 1 => rfl

private theorem deg2RulingRawProto_init_output (B C : ℕ) (m d : ℕ) (x : ℕ × Bool) :
    (deg2RulingRawProto B C m).output ((deg2RulingRawProto B C m).init d x) = x := by
  rw [deg2RulingRawProto_output_eq, deg2RulingRawProto_init_eq]
  exact rulingLevel_init_output B C 1 d x

/-- Wrap input `uid ↦ (uid, true)` and project output `(uid, inA) ↦ inA`. -/
@[expose] def deg2RulingWrapProto (B C m : ℕ) :
    CongestProtocol (8 * B) ℕ (RulingLevelState B) Bool where
  init d u := (deg2RulingRawProto B C m).init d (u, true)
  send := (deg2RulingRawProto B C m).send
  recv := (deg2RulingRawProto B C m).recv
  output s := ((deg2RulingRawProto B C m).output s).2

/-- Deterministic `B`-bit `CONGEST` protocol computing a `(2 ^ m, 2 ^ (m + 1) - 2)`-ruling set on
any degree-`≤ 2` graph with unique IDs below `C ≤ 2 ^ B` (`3 ≤ B`). -/
@[expose] def deg2RulingProtocol (B C m : ℕ) :
    CongestProtocol B ℕ (ChunkState (RulingLevelState B)) Bool :=
  chunkCongest (k := 8) (B := B) (deg2RulingWrapProto B C m)

private theorem deg2RulingRawProto_spec {W : Type*} [Finite W]
    {S : SimpleGraph W} [S.LocallyFinite] (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2)
    {B C : ℕ} (hB : 3 ≤ B) (hCB : C ≤ 2 ^ B)
    {uid : W → ℕ} (huid_inj : Function.Injective uid) (huid_lt : ∀ w, uid w < C) :
    ∀ m,
      let out := (deg2RulingRawProto B C m).run N (fun u ↦ (uid u, true)) (deg2RulingRawRounds C m)
      (∀ u, (out u).1 = uid u) ∧
      (∀ u v, u ≠ v → (out u).2 = true → (out v).2 = true →
        ∀ p : S.Walk u v, 2 ^ m ≤ p.length) ∧
      (∀ v, ∃ a, (out a).2 = true ∧ ∃ p : S.Walk v a, p.length ≤ 2 ^ (m + 1) - 2)
  | 0 => by
    have hrun : ∀ u, (deg2RulingRawProto B C 0).run N (fun w ↦ (uid w, true))
        (deg2RulingRawRounds C 0) u = (uid u, true) :=
      fun u ↦ rulingLevel_init_output B C 1 _ _
    refine ⟨fun u ↦ by rw [hrun], ?_, ?_⟩
    · intro u v hne _ _ p
      cases p with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    · intro v
      exact ⟨v, by rw [hrun], .nil, by simp⟩
  | m + 1 => by
    classical
    have _ := Fintype.ofFinite W
    obtain ⟨ih_uid, ih_sep, ih_cov⟩ :=
      deg2RulingRawProto_spec N hdeg hB hCB huid_inj huid_lt m
    set outM := (deg2RulingRawProto B C m).run N (fun u ↦ (uid u, true)) (deg2RulingRawRounds C m)
    set Am : W → Bool := fun u ↦ (outM u).2
    set Rm := 2 ^ (m + 1) - 1
    have hRm : 1 ≤ Rm := by
      have : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    have houtM_eq : outM = fun u ↦ (uid u, Am u) := funext fun u ↦ Prod.ext (ih_uid u) rfl
    have hrun_succ :
        (deg2RulingRawProto B C (m + 1)).run N (fun u ↦ (uid u, true))
          (deg2RulingRawRounds C (m + 1)) =
        (rulingLevelProto B C Rm).run N (fun u ↦ (uid u, Am u)) (rulingLevelRounds C Rm) := by
      dsimp only [deg2RulingRawProto, deg2RulingRawRounds]
      rw [portAppend_run N _ _ (deg2RulingRawProto_init_output B C m)]
      exact congrArg (fun f ↦ (rulingLevelProto B C Rm).run N f (rulingLevelRounds C Rm)) houtM_eq
    obtain ⟨huid', hsub', hind', hmax'⟩ :=
      rulingLevelProto_spec N hdeg hB hCB hRm huid_inj huid_lt Am
    rw [hrun_succ]
    refine ⟨huid', ?_, ?_⟩
    · intro u v hne hu hv p
      by_contra hlt
      push Not at hlt
      set q : S.Walk u v := p.bypass
      have hq_path : q.IsPath := p.bypass_isPath
      have hq_len : q.length < 2 ^ (m + 1) :=
        lt_of_le_of_lt (SimpleGraph.Walk.length_bypass_le_length p) hlt
      have hq_pos : 1 ≤ q.length := by
        cases hq : q with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      by_cases hint : ∃ i, 0 < i ∧ i < q.length ∧ Am (q.getVert i) = true
      · obtain ⟨i, hi1, hi2, hAi⟩ := hint
        set z := q.getVert i
        have hz_mem : z ∈ q.support := SimpleGraph.Walk.getVert_mem_support q i
        have hzu : u ≠ z := by
          intro heq
          have h1 : 0 < q.support.length := by rw [SimpleGraph.Walk.length_support]; omega
          have h2 : i < q.support.length := by rw [SimpleGraph.Walk.length_support]; omega
          have hs0 : q.support[0]'h1 = q.getVert 0 := by
            have := SimpleGraph.Walk.getVert_eq_support_getElem? q (Nat.zero_le _)
            rw [List.getElem?_eq_getElem h1] at this; exact (Option.some.inj this).symm
          have hsi : q.support[i]'h2 = q.getVert i := by
            have := SimpleGraph.Walk.getVert_eq_support_getElem? q (by omega : i ≤ q.length)
            rw [List.getElem?_eq_getElem h2] at this; exact (Option.some.inj this).symm
          have hidx := (List.Nodup.getElem_inj_iff hq_path.support_nodup).1
            (hs0.trans ((SimpleGraph.Walk.getVert_zero q).trans (heq.trans hsi.symm)))
          omega
        have hzv : z ≠ v := by
          intro heq
          have h1 : i < q.support.length := by rw [SimpleGraph.Walk.length_support]; omega
          have h2 : q.length < q.support.length := by rw [SimpleGraph.Walk.length_support]; omega
          have hsi : q.support[i]'h1 = q.getVert i := by
            have := SimpleGraph.Walk.getVert_eq_support_getElem? q (by omega : i ≤ q.length)
            rw [List.getElem?_eq_getElem h1] at this; exact (Option.some.inj this).symm
          have hsl : q.support[q.length]'h2 = q.getVert q.length := by
            have := SimpleGraph.Walk.getVert_eq_support_getElem? q le_rfl
            rw [List.getElem?_eq_getElem h2] at this; exact (Option.some.inj this).symm
          have hidx := (List.Nodup.getElem_inj_iff hq_path.support_nodup).1
            (hsi.trans (heq.trans ((SimpleGraph.Walk.getVert_length q).symm.trans hsl.symm)))
          omega
        have hsplit := q.take_spec hz_mem
        have hlen_sum :
            (q.takeUntil z hz_mem).length + (q.dropUntil z hz_mem).length = q.length := by
          rw [← SimpleGraph.Walk.length_append, hsplit]
        have hl1 := ih_sep u z hzu (hsub' u hu) hAi (q.takeUntil z hz_mem)
        have hl2 := ih_sep z v hzv hAi (hsub' v hv) (q.dropUntil z hz_mem)
        rw [Nat.pow_succ] at hq_len
        omega
      · push Not at hint
        have hio : InternalOutside Am q := fun i h1 h2 ↦ Bool.eq_false_iff.2 (hint i h1 h2)
        obtain ⟨h1, hwx⟩ := walkExact_of_walk N hdeg Am q (t := q.length - 1)
          (by omega) (noBacktrack_of_isPath hq_path) hio (hsub' v hv)
        have hwf : walkFirst N Am (Rm - 1) u (q.getVert 1) h1 = some v := by
          rw [walkFirst_eq_some_iff]
          exact ⟨q.length - 1, by omega, hwx⟩
        have hadj : (rulingGraph N hdeg Am Rm).Adj u v := by
          refine ⟨hne, hsub' u hu, hsub' v hv, N.port u ⟨q.getVert 1, h1⟩, ?_⟩
          have heq : (N.port u).symm (N.port u ⟨q.getVert 1, h1⟩) = ⟨q.getVert 1, h1⟩ :=
            (N.port u).symm_apply_apply _
          have hgen : ∀ (z : S.neighborSet u), z = ⟨q.getVert 1, h1⟩ →
              walkFirst N Am (Rm - 1) u z.1 z.2 = some v := by rintro _ rfl; exact hwf
          exact hgen _ heq
        have hf := hind' u v hadj hu
        rw [hv] at hf; cases hf
    · intro v
      obtain ⟨a, ha_in, p1, hp1⟩ := ih_cov v
      by_cases ha' : ((rulingLevelProto B C Rm).run N (fun u ↦ (uid u, Am u))
          (rulingLevelRounds C Rm) a).2 = true
      · refine ⟨a, ha', p1, le_trans hp1 ?_⟩
        have : 2 ^ (m + 1) ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right two_pos (by omega)
        omega
      · obtain ⟨b, ⟨_, _, _, pt, hwf⟩, hb'⟩ := hmax' a ha_in (Bool.eq_false_iff.2 ha')
        obtain ⟨t, ht, hwx⟩ := (walkFirst_eq_some_iff N Am).1 hwf
        obtain ⟨_, p2, hp2, _, _, _⟩ := walkExact_to_walk N Am hwx
        refine ⟨b, hb', p1.append p2, ?_⟩
        rw [SimpleGraph.Walk.length_append, hp2]
        have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        omega

/-- Full correctness specification of `deg2RulingProtocol B C m` on any degree-`≤ 2` graph `(S, N)`
with unique IDs below `C ≤ 2 ^ B` (`3 ≤ B`):
1. Every pair of distinct vertices in the output ruling set `A` has every walk between them of
   length at least `2 ^ m`.
2. Every vertex `v` has a walk of length at most `2 ^ (m + 1) - 2` to some vertex in `A`. -/
theorem deg2Ruling_spec {W : Type*} [Finite W]
    {S : SimpleGraph W} [S.LocallyFinite] (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2)
    {B C : ℕ} (hB : 3 ≤ B) (hCB : C ≤ 2 ^ B)
    {uid : W → ℕ} (huid_inj : Function.Injective uid) (huid_lt : ∀ w, uid w < C)
    (m : ℕ) :
    let A := (deg2RulingProtocol B C m).run N uid (deg2RulingRounds C m)
    (∀ u v, u ≠ v → A u = true → A v = true → ∀ p : S.Walk u v, 2 ^ m ≤ p.length) ∧
    (∀ v, ∃ a, A a = true ∧ ∃ p : S.Walk v a, p.length ≤ 2 ^ (m + 1) - 2) := by
  have hrun : ∀ u, (deg2RulingProtocol B C m).run N uid (deg2RulingRounds C m) u =
      ((deg2RulingRawProto B C m).run N (fun w ↦ (uid w, true)) (deg2RulingRawRounds C m) u).2 := by
    intro u
    unfold deg2RulingProtocol deg2RulingRounds
    rw [Nat.mul_comm 8 _, chunkCongest_run N (by omega : 0 < 8)]
    have hst : ∀ r w, (deg2RulingWrapProto B C m).state N uid r w =
        (deg2RulingRawProto B C m).state N (fun z ↦ (uid z, true)) r w := by
      intro r
      induction r with
      | zero => intro w; rfl
      | succ r ih =>
        intro w
        rw [PortProtocol.state_succ, PortProtocol.state_succ]
        change (deg2RulingRawProto B C m).recv r (S.degree w) _ _ = _
        rw [ih w]
        congr 1; funext p
        change (deg2RulingRawProto B C m).send r _ _ _ = (deg2RulingRawProto B C m).send r _ _ _
        exact congrArg (fun s ↦ (deg2RulingRawProto B C m).send r _ s _) (ih _)
    exact congrArg (fun s ↦ ((deg2RulingRawProto B C m).output s).2) (hst _ u)
  obtain ⟨_, hsep, hcov⟩ := deg2RulingRawProto_spec N hdeg hB hCB huid_inj huid_lt m
  exact ⟨fun u v hne hu hv p ↦ hsep u v hne (hrun u ▸ hu) (hrun v ▸ hv) p,
    fun v ↦ by
      obtain ⟨a, ha, p, hp⟩ := hcov v
      exact ⟨a, by rw [hrun]; exact ha, p, hp⟩⟩

end Papers.arxiv_2011_10014
