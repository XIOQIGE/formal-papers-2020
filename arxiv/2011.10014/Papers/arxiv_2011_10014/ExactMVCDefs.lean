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

public import Papers.arxiv_2011_10014.BfsAugment
public import Papers.arxiv_2011_10014.BfsAugmentDefs
public import Papers.arxiv_2011_10014.KonigBfs
public import Papers.arxiv_2011_10014.MatchingHelpers
public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.Primitives

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Bipartite MVC Protocol Definitions and Round-Count Bounds

Defines the uniform message alphabet, state types, protocol lifting combinator, seven-stage epoch
composition, and cumulative round-count bounds used to prove Theorem 1.1 (`thm:exact`) of
Salwa Faour and Fabian Kuhn, *Approximate Bipartite Vertex Cover in the CONGEST Model*
(`arXiv:2011.10014`).

## Main definitions

* `Papers.arxiv_2011_10014.ExactMsg`, `ExactIO`, `ExactSubState`, `ExactState`: uniform message,
  I/O, and state types for the multi-epoch exact bipartite MVC protocol.
* `Papers.arxiv_2011_10014.portLift`: lifts sub-protocols into homogeneous `ExactIO → ExactIO`
  stages.
* `Papers.arxiv_2011_10014.exactEpochRaw`, `exactScheduleRaw`, `exactScheduleRounds`: single-
  and multi-epoch doubling schedule.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Uniform Message Type, Encoding, and Protocol Lifting -/

/-- Unified message alphabet for all stages of `exactMVCProtocol`. -/
inductive ExactMsg where
  /-- Idle / no-op message. -/
  | empty : ExactMsg
  /-- 1-bit Boolean flag. -/
  | flag (b : Bool) : ExactMsg
  /-- Single `O(log n)`-bit node ID. -/
  | id (val : ℕ) : ExactMsg
  /-- BFS `(bestID, depth)` pair. -/
  | bfs (bestID depth : ℕ) : ExactMsg

/-- Message validity predicate certifying that an `ExactMsg` fits in `(U, D)` bounds. -/
@[expose] def ValidExactMsg (U D : ℕ) : ExactMsg → Prop
  | .empty => True
  | .flag _ => True
  | .id v => v < U
  | .bfs b d => b < U ∧ d ≤ D

/-- Encode `ExactMsg` into `Fin (2 ^ B)` when `3 + U * (D + 2) ≤ 2 ^ B`. -/
@[expose] def encodeExactMsg (U D B : ℕ) (hfit : 3 + U * (D + 2) ≤ 2 ^ B) (m : ExactMsg) :
    Fin (2 ^ B) :=
  match m with
  | .empty => ⟨0, by omega⟩
  | .flag false => ⟨1, by omega⟩
  | .flag true => ⟨2, by omega⟩
  | .id v =>
    if hv : v < U then ⟨3 + v, by nlinarith⟩ else ⟨0, by omega⟩
  | .bfs b d =>
    if h : b < U ∧ d ≤ D then
      ⟨3 + U + b * (D + 1) + d, by
        have h1 : b * (D + 1) + d < U * (D + 1) := by
          have hb : b + 1 ≤ U := h.1
          calc b * (D + 1) + d < b * (D + 1) + (D + 1) := by omega
            _ = (b + 1) * (D + 1) := by ring
            _ ≤ U * (D + 1) := Nat.mul_le_mul_right (D + 1) hb
        have h2 : U + U * (D + 1) = U * (D + 2) := by ring
        omega⟩
    else ⟨0, by omega⟩

/-- Decode `Fin (2 ^ B)` back into `ExactMsg`. -/
@[expose] def decodeExactMsg (U D B : ℕ) (x : Fin (2 ^ B)) : ExactMsg :=
  if x.val = 0 then .empty
  else if x.val = 1 then .flag false
  else if x.val = 2 then .flag true
  else if x.val < 3 + U then .id (x.val - 3)
  else
    let off := x.val - (3 + U)
    .bfs (off / (D + 1)) (off % (D + 1))

/-- `decodeExactMsg` is a left inverse to `encodeExactMsg` on valid messages. -/
theorem decodeExactMsg_encodeExactMsg (U D B : ℕ) (hfit : 3 + U * (D + 2) ≤ 2 ^ B)
    {m : ExactMsg} (hm : ValidExactMsg U D m) :
    decodeExactMsg U D B (encodeExactMsg U D B hfit m) = m := by
  cases m with
  | empty => simp [encodeExactMsg, decodeExactMsg]
  | flag b => cases b <;> simp [encodeExactMsg, decodeExactMsg]
  | id v =>
    have hv : v < U := hm
    simp only [encodeExactMsg, hv, ↓reduceDIte, decodeExactMsg]
    have h2 : 3 + v ≠ 1 := by omega
    have h3 : 3 + v ≠ 2 := by omega
    have h4 : 3 + v < 3 + U := by omega
    simp [h2, h3, h4]
  | bfs b d =>
    rcases hm with ⟨hb, hd⟩
    simp only [encodeExactMsg, hb, hd, and_self, ↓reduceDIte, decodeExactMsg]
    have h1 : 3 + U + b * (D + 1) + d ≠ 0 := by omega
    have h2 : 3 + U + b * (D + 1) + d ≠ 1 := by omega
    have h3 : 3 + U + b * (D + 1) + d ≠ 2 := by omega
    have h4 : ¬ 3 + U + b * (D + 1) + d < 3 + U := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    have hoff : 3 + U + b * (D + 1) + d - (3 + U) = d + (D + 1) * b := by
      have : b * (D + 1) = (D + 1) * b := Nat.mul_comm _ _
      omega
    rw [hoff, Nat.add_mul_div_left _ _ (Nat.succ_pos D),
      Nat.add_mul_mod_self_left, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.zero_add]

private theorem pow_pred_clog_two_lt {k : ℕ} (hk : 1 < k) :
    2 ^ (Nat.clog 2 k - 1) < k := by
  have hc : 1 ≤ Nat.clog 2 k := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have := Nat.le_pow_clog (by decide : 1 < 2) k
    rw [h] at this; omega
  by_contra hle
  push Not at hle
  have h1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 hle
  omega

/-- Every message sent by `exactMVCProtocol n c_id` fits in
`(c_id + 4) * Nat.clog 2 (n + 2)` bits. -/
theorem exactMsg_fit (n c_id : ℕ) :
    3 + (n + 2) ^ c_id * (2 * 2 ^ Nat.clog 2 (n + 1) + 2) ≤
      2 ^ ((c_id + 4) * Nat.clog 2 (n + 2)) := by
  have hpow : 2 ^ Nat.clog 2 (n + 1) ≤ 2 * (n + 1) := by
    by_cases h0 : n = 0
    · subst h0; decide
    · have hc : 1 ≤ Nat.clog 2 (n + 1) := Nat.one_le_iff_ne_zero.2 fun h ↦ by
        have := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
        rw [h] at this; omega
      have hprev : 2 ^ (Nat.clog 2 (n + 1) - 1) < n + 1 := pow_pred_clog_two_lt (by omega)
      have h2 : 2 ^ Nat.clog 2 (n + 1) = 2 * 2 ^ (Nat.clog 2 (n + 1) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hc, pow_succ, Nat.mul_comm]
      omega
  have hUpos : 1 ≤ (n + 2) ^ c_id := Nat.one_le_pow _ _ (by omega)
  have hstep1 : 3 + (n + 2) ^ c_id * (2 * 2 ^ Nat.clog 2 (n + 1) + 2) ≤
      (n + 2) ^ c_id * (4 * n + 9) := by nlinarith
  have hstep2 : 4 * n + 9 ≤ (n + 2) ^ 4 := by
    have hpoly : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
    nlinarith
  have hstep3 : (n + 2) ^ c_id * (4 * n + 9) ≤ (n + 2) ^ (c_id + 4) := by
    rw [pow_add]; exact Nat.mul_le_mul_left _ hstep2
  exact (hstep1.trans hstep3).trans (pow_le_two_pow_mul_clog n (c_id + 4))

/-- Per-vertex I/O bundle threaded across stages and epochs of `exactMVCProtocol`. -/
structure ExactIO where
  /-- Unique `O(log n)`-bit vertex ID. -/
  uid : ℕ
  /-- Latched vertex-cover decision once certified on the vertex's connected component. -/
  latched : Option Bool
  /-- Leader ID found by the current epoch's truncated BFS. -/
  bfsBest : ℕ
  /-- Distance to the leader found by the current epoch's truncated BFS. -/
  bfsDepth : ℕ
  /-- Component-wide certificate that truncated BFS covered the entire component. -/
  bfsOk : Bool
  /-- Matching port computed by the current epoch's augmenting-path schedule. -/
  matchedPort : Option ℕ
  /-- Reachability flag from König alternating BFS. -/
  konigReached : Bool
  /-- Component-wide certificate that König's vertex cover condition holds. -/
  konigOk : Bool

/-- Initial `ExactIO` record populated from a vertex ID. -/
@[expose] def exactInitIO (id : ℕ) : ExactIO :=
  { uid := id, latched := none, bfsBest := 0, bfsDepth := 0, bfsOk := false,
    matchedPort := none, konigReached := false, konigOk := false }

/-- The `uid` field of `exactInitIO`. -/
theorem exactInitIO_uid (id : ℕ) : (exactInitIO id).uid = id := rfl

/-- Tagged sub-protocol state union for `exactMVCProtocol`. -/
inductive ExactSubState where
  /-- State of `bfsTreeRawProtocol`. -/
  | bfs (s : BFSState)
  /-- State of the 1-round BFS `bestID` agreement check. -/
  | idCheck (bestID : ℕ) (ok : Bool)
  /-- State of 1-bit `orFloodProtocol`. -/
  | flood (b : Bool)
  /-- State of `augScheduleProto`. -/
  | aug (s : AugState)
  /-- State of König alternating BFS. -/
  | konigBfs (side : Bool) (matchedPort : Option ℕ) (reached : Bool)
  /-- State of the 1-round König local check. -/
  | konigCheck (side : Bool) (matchedPort : Option ℕ) (reached : Bool) (ok : Bool)

/-- Full per-vertex state of `exactMVCProtocol`. -/
structure ExactState where
  /-- Input bundle captured at stage entry (preserves `uid` and `latched`). -/
  io : ExactIO
  /-- Active sub-protocol state. -/
  sub : ExactSubState

/-- Lift any sub-protocol `P` into a homogeneous `PortProtocol ExactIO ExactState ExactMsg ExactIO`
that carries `ExactIO` verbatim across rounds and applies `putO` at stage output. -/
@[expose] def portLift {I S M O : Type*}
    (getI : ExactIO → I)
    (injS : S → ExactSubState) (projS : ExactSubState → S)
    (injM : M → ExactMsg) (projM : ExactMsg → M)
    (putO : ExactIO → O → ExactIO)
    (P : PortProtocol I S M O) :
    PortProtocol ExactIO ExactState ExactMsg ExactIO where
  init d io := { io := io, sub := injS (P.init d (getI io)) }
  send r d st p := injM (P.send r d (projS st.sub) p)
  recv r d st inc :=
    { io := st.io, sub := injS (P.recv r d (projS st.sub) (projM ∘ inc)) }
  output st := putO st.io (P.output (projS st.sub))

/-- State simulation lemma for `portLift`. -/
theorem portLift_state {V I S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (getI : ExactIO → I)
    (injS : S → ExactSubState) (projS : ExactSubState → S) (hS : ∀ s, projS (injS s) = s)
    (injM : M → ExactMsg) (projM : ExactMsg → M) (hM : ∀ m, projM (injM m) = m)
    (putO : ExactIO → O → ExactIO) (P : PortProtocol I S M O)
    (x : V → ExactIO) (r : ℕ) (u : V) :
    (portLift getI injS projS injM projM putO P).state N x r u =
      ⟨x u, injS (P.state N (getI ∘ x) r u)⟩ := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    change ExactState.mk
      ((portLift getI injS projS injM projM putO P).state N x r u).io
      (injS (P.recv r (G.degree u)
        (projS ((portLift getI injS projS injM projM putO P).state N x r u).sub)
        (fun p ↦ projM (injM (P.send r (G.degree ((N.port u).symm p).1)
          (projS ((portLift getI injS projS injM projM putO P).state N x r
            ((N.port u).symm p).1).sub)
          (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)))))) = _
    rw [ih u]; dsimp only; rw [hS]; congr 3; funext p; rw [ih ((N.port u).symm p).1, hS, hM]

/-- Output simulation lemma for `portLift`. -/
theorem portLift_run {V I S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (getI : ExactIO → I)
    (injS : S → ExactSubState) (projS : ExactSubState → S) (hS : ∀ s, projS (injS s) = s)
    (injM : M → ExactMsg) (projM : ExactMsg → M) (hM : ∀ m, projM (injM m) = m)
    (putO : ExactIO → O → ExactIO) (P : PortProtocol I S M O)
    (x : V → ExactIO) (r : ℕ) (u : V) :
    (portLift getI injS projS injM projM putO P).run N x r u =
      putO (x u) (P.run N (getI ∘ x) r u) := by
  rw [PortProtocol.run, portLift_state N getI injS projS hS injM projM hM putO P x r u]
  dsimp only [portLift]; rw [hS]; rfl

/-! ### Epoch Stages and Multi-Epoch Schedule -/

/-- Embed `AugMsg` into `ExactMsg`. -/
@[expose] def augToExactMsg : AugMsg → ExactMsg
  | .empty => .empty
  | .flag => .flag true
  | .root r => .id r

/-- Project `ExactMsg` back to `AugMsg`. -/
@[expose] def exactToAugMsg : ExactMsg → AugMsg
  | .empty => .empty
  | .flag _ => .flag
  | .id r => .root r
  | .bfs _ _ => .empty

/-- `exactToAugMsg` is a left inverse to `augToExactMsg`. -/
theorem exactToAugMsg_augToExactMsg (m : AugMsg) :
    exactToAugMsg (augToExactMsg m) = m := by
  cases m <;> rfl

/-- Stage 1 of an epoch: lifted `bfsTreeRawProtocol`. -/
@[expose] def exactStage1 : PortProtocol ExactIO ExactState ExactMsg ExactIO :=
  portLift (·.uid) ExactSubState.bfs
    (fun | .bfs s => s | _ => bfsTreeRawProtocol.init 0 0)
    (fun m ↦ .bfs m.bestID m.depth)
    (fun | .bfs b d => { bestID := b, depth := d } | _ => { bestID := 0, depth := 0 })
    (fun io o ↦ { io with bfsBest := o.leaderID, bfsDepth := o.depth })
    bfsTreeRawProtocol

/-- Stage 2 of an epoch: lifted 1-round `bestID` agreement check. -/
@[expose] def exactStage2 : PortProtocol ExactIO ExactState ExactMsg ExactIO :=
  portLift (·.bfsBest) (fun s ↦ .idCheck s.1 s.2)
    (fun | .idCheck b ok => (b, ok) | _ => (0, true))
    ExactMsg.id (fun | .id v => v | _ => 0)
    (fun io ok ↦ { io with bfsOk := ok })
    idCheckRaw

/-- Stage 3 of an epoch: lifted `orFloodProtocol` certifying component-wide BFS agreement. -/
@[expose] def exactStage3 : PortProtocol ExactIO ExactState ExactMsg ExactIO :=
  portLift (fun io ↦ !io.bfsOk) ExactSubState.flood
    (fun | .flood b => b | _ => false)
    ExactMsg.flag (fun | .flag b => b | _ => false)
    (fun io fl ↦ { io with bfsOk := !fl })
    orFloodProtocol

/-- Stage 4 of an epoch: lifted multi-phase bipartite maximum matching schedule. -/
@[expose] def exactStage4 (e : ℕ) : PortProtocol ExactIO ExactState ExactMsg ExactIO :=
  portLift
    (fun io ↦ LocalBipartiteMatchingInput.mk io.uid (decide (io.bfsDepth % 2 = 1)) none)
    ExactSubState.aug
    (fun | .aug s => s | _ => augInit (LocalBipartiteMatchingInput.mk 0 false none))
    augToExactMsg exactToAugMsg
    (fun io o ↦ { io with matchedPort := o.matchedPort })
    (augScheduleProto (2 ^ e) e)

/-- Stage 5 of an epoch: lifted König alternating BFS. -/
@[expose] def exactStage5 : PortProtocol ExactIO ExactState ExactMsg ExactIO :=
  portLift
    (fun io ↦ (decide (io.bfsDepth % 2 = 1), io.matchedPort))
    (fun s ↦ .konigBfs s.1 s.2.1 s.2.2)
    (fun | .konigBfs s mp rc => (s, mp, rc) | _ => (false, none, false))
    ExactMsg.flag (fun | .flag b => b | _ => false)
    (fun io rc ↦ { io with konigReached := rc })
    konigBfsRaw

/-- Stage 6 of an epoch: lifted 1-round local König optimality check. -/
@[expose] def exactStage6 : PortProtocol ExactIO ExactState ExactMsg ExactIO :=
  portLift
    (fun io ↦ (decide (io.bfsDepth % 2 = 1), io.matchedPort, io.konigReached))
    (fun s ↦ .konigCheck s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun | .konigCheck s mp rc ok => (s, mp, rc, ok) | _ => (false, none, false, true))
    ExactMsg.flag (fun | .flag b => b | _ => false)
    (fun io ok ↦ { io with konigOk := ok })
    konigCheckRaw

/-- Stage 7 of an epoch: lifted `orFloodProtocol` certifying König optimality and latching the
certified vertex-cover decision without overwriting any previously latched decision. -/
@[expose] def exactStage7 : PortProtocol ExactIO ExactState ExactMsg ExactIO :=
  portLift
    (fun io ↦ !io.konigOk) ExactSubState.flood
    (fun | .flood b => b | _ => false)
    ExactMsg.flag (fun | .flag b => b | _ => false)
    (fun io fl ↦
      let ok := io.bfsOk && !fl
      let side := decide (io.bfsDepth % 2 = 1)
      let dec := if !side then !io.konigReached else io.konigReached
      { io with
        konigOk := !fl
        latched := io.latched.orElse fun _ ↦ if ok then some dec else none })
    orFloodProtocol

/-- Round length of epoch `e` (`m = 2 ^ e`). -/
@[expose] def exactEpochLen (e : ℕ) : ℕ :=
  2 * 2 ^ e + (1 + (4 * 2 ^ e + (augScheduleRounds (2 ^ e) e +
    (2 * 2 ^ e + 1 + (1 + 4 * 2 ^ e)))))

/-- Formula for `exactEpochLen`. -/
theorem exactEpochLen_eq (e : ℕ) :
    exactEpochLen e =
      2 * 2 ^ e + (1 + (4 * 2 ^ e + (augScheduleRounds (2 ^ e) e +
        (2 * 2 ^ e + 1 + (1 + 4 * 2 ^ e))))) := rfl

/-- Single-epoch protocol for budget `m = 2 ^ e`. -/
@[expose] def exactEpochRaw (e : ℕ) : PortProtocol ExactIO ExactState ExactMsg ExactIO :=
  let m := 2 ^ e
  portAppend exactStage1 (2 * m)
    (portAppend exactStage2 1
      (portAppend exactStage3 (4 * m)
        (portAppend (exactStage4 e) (augScheduleRounds m e)
          (portAppend exactStage5 (2 * m + 1)
            (portAppend exactStage6 1 exactStage7)))))

/-- Stage decomposition of `exactEpochRaw`. -/
theorem exactEpochRaw_eq (e : ℕ) :
    exactEpochRaw e =
      portAppend exactStage1 (2 * 2 ^ e)
        (portAppend exactStage2 1
          (portAppend exactStage3 (4 * 2 ^ e)
            (portAppend (exactStage4 e) (augScheduleRounds (2 ^ e) e)
              (portAppend exactStage5 (2 * 2 ^ e + 1)
                (portAppend exactStage6 1 exactStage7))))) := rfl

/-- Cumulative round count through epochs `0, ..., E`. -/
@[expose] def exactScheduleRounds : ℕ → ℕ
  | 0 => exactEpochLen 0
  | E + 1 => exactScheduleRounds E + exactEpochLen (E + 1)

/-- Successor-epoch equation for `exactScheduleRounds`. -/
theorem exactScheduleRounds_succ (E : ℕ) :
    exactScheduleRounds (E + 1) = exactScheduleRounds E + exactEpochLen (E + 1) := rfl

/-- Multi-epoch protocol executing epochs `0, ..., E` in sequence. -/
@[expose] def exactScheduleRaw : ℕ → PortProtocol ExactIO ExactState ExactMsg ExactIO
  | 0 => exactEpochRaw 0
  | E + 1 => portAppend (exactScheduleRaw E) (exactScheduleRounds E) (exactEpochRaw (E + 1))

/-- Successor-epoch equation for `exactScheduleRaw`. -/
theorem exactScheduleRaw_succ (E : ℕ) :
    exactScheduleRaw (E + 1) =
      portAppend (exactScheduleRaw E) (exactScheduleRounds E) (exactEpochRaw (E + 1)) := rfl

/-- Positivity of `augScheduleRounds m e` whenever `0 < m`. -/
theorem augScheduleRounds_pos (m e : ℕ) (hm : 0 < m) :
    0 < augScheduleRounds m e := by
  induction e with
  | zero => rw [augScheduleRounds_zero]; omega
  | succ e _ => rw [augScheduleRounds_succ]; omega

/-- Positivity of `exactEpochLen e`. -/
theorem exactEpochLen_pos (e : ℕ) : 0 < exactEpochLen e := by
  have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 two_pos
  simp only [exactEpochLen]; omega

/-- Positivity of `exactScheduleRounds E`. -/
theorem exactScheduleRounds_pos (E : ℕ) : 0 < exactScheduleRounds E := by
  induction E with
  | zero => exact exactEpochLen_pos 0
  | succ E _ => rw [exactScheduleRounds]; have := exactEpochLen_pos (E + 1); omega

private theorem exactEpochLen_le (e : ℕ) :
    exactEpochLen e ≤ (12 * e + 18) * 2 ^ e := by
  have haug := augScheduleRounds_le e
  have hpow : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 two_pos
  simp only [exactEpochLen]; nlinarith

private theorem exactScheduleRounds_le (E : ℕ) :
    exactScheduleRounds E ≤ (12 * E + 18) * 2 ^ (E + 1) := by
  induction E with
  | zero =>
    have := exactEpochLen_le 0
    simp only [exactScheduleRounds] at *; omega
  | succ E ih =>
    rw [exactScheduleRounds]
    have hnext := exactEpochLen_le (E + 1)
    have hpow : 2 ^ (E + 1 + 1) = 2 * 2 ^ (E + 1) := by rw [pow_succ]; ring
    have hle1 : (12 * E + 18) * 2 ^ (E + 1) ≤ (12 * (E + 1) + 18) * 2 ^ (E + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    calc exactScheduleRounds E + exactEpochLen (E + 1)
        ≤ (12 * E + 18) * 2 ^ (E + 1) + (12 * (E + 1) + 18) * 2 ^ (E + 1) := add_le_add ih hnext
      _ ≤ (12 * (E + 1) + 18) * 2 ^ (E + 1) + (12 * (E + 1) + 18) * 2 ^ (E + 1) :=
          add_le_add hle1 le_rfl
      _ = (12 * (E + 1) + 18) * 2 ^ (E + 1 + 1) := by rw [hpow]; ring

/-- Monotonicity of `exactScheduleRounds`. -/
theorem exactScheduleRounds_mono {E₁ E₂ : ℕ} (h : E₁ ≤ E₂) :
    exactScheduleRounds E₁ ≤ exactScheduleRounds E₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [← Nat.add_assoc, exactScheduleRounds]; omega

/-- Upper bound `exactScheduleRounds (Nat.clog 2 (opt + 1)) ≤ 288 * (opt * log₂(opt + 2) + 1)`. -/
theorem exactScheduleRounds_opt_bound (opt : ℕ) :
    exactScheduleRounds (Nat.clog 2 (opt + 1)) ≤ 288 * (opt * Nat.clog 2 (opt + 2) + 1) := by
  set E := Nat.clog 2 (opt + 1)
  have h1 := exactScheduleRounds_le E
  by_cases h0 : opt = 0
  · subst h0
    have hE : E = 0 := by decide
    have h1' : exactScheduleRounds 0 ≤ 36 := by rw [hE] at h1; exact h1
    change exactScheduleRounds E ≤ 288 * (0 * Nat.clog 2 2 + 1)
    rw [hE]; omega
  · have hE_pos : 1 ≤ E := Nat.one_le_iff_ne_zero.2 fun h ↦ by
      have := Nat.le_pow_clog (by decide : 1 < 2) (opt + 1)
      rw [show Nat.clog 2 (opt + 1) = E from rfl, h] at this; omega
    have hprev : 2 ^ (E - 1) < opt + 1 := pow_pred_clog_two_lt (by omega)
    have h2E : 2 ^ (E + 1) ≤ 4 * opt := by
      have hsplit : 2 ^ (E + 1) = 4 * 2 ^ (E - 1) := by
        have hsub : E + 1 = (E - 1) + 2 := by omega
        rw [hsub, pow_add]; ring
      omega
    have hE_le : E ≤ Nat.clog 2 (opt + 2) := Nat.clog_mono_right 2 (by omega)
    have hclog_pos : 1 ≤ Nat.clog 2 (opt + 2) := by omega
    calc exactScheduleRounds E ≤ (12 * E + 18) * 2 ^ (E + 1) := h1
      _ ≤ (12 * Nat.clog 2 (opt + 2) + 18) * (4 * opt) := Nat.mul_le_mul (by omega) h2E
      _ ≤ 288 * (opt * Nat.clog 2 (opt + 2) + 1) := by nlinarith

end Papers.arxiv_2011_10014
