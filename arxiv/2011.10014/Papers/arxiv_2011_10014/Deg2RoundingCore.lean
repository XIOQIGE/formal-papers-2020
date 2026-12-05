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

public import Papers.arxiv_2011_10014.Deg2SegmentCut

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Primitives for Deterministic Degree-2 Weighted Matching Rounding

Provides:
1. General sequential protocol composition (`portSeqCarry`, `portMapIn`, `portMapOut`) for chaining
   deterministic port-numbered `CONGEST` protocols with heterogeneous state/output types.
2. Lossless 4-word `CONGEST` message codec (`MatchMsg`, `encodeMatchMsg`, `decodeMatchMsg`) and
   the Stage-3 bounded-diameter bipartite degree-`≤ 2` matching protocol
   `deg2BoundedMatchingProtocol B D` (`4 * (3 * D + 1)` `B`-bit rounds).
3. Graph-theoretic lemmas on bipartite degree-`≤ 2` masked subgraphs: connected-component minimum
   UID root (`compRoot`), BFS distance (`compDist`), opposite-parity adjacency, and straight-walk
   branch separation.

## Main definitions

* `Papers.arxiv_2011_10014.portSeqCarry`: sequential composition carrying original input.
* `Papers.arxiv_2011_10014.deg2BoundedMatchingProtocol`: `B`-bit `CONGEST` protocol computing
  a factor-2 weighted matching on any bounded-diameter bipartite subgraph of a degree-`≤ 2` graph.

## Main results

* `Papers.arxiv_2011_10014.portSeqCarry_run`: running `portSeqCarry t₁ P₁ P₂` for `t₁ + t₂`
  rounds equals running `P₂` for `t₂` rounds on the original input paired with `P₁`'s output.
* `Papers.arxiv_2011_10014.compDist_adj_cases`: in any bipartite masked subgraph, adjacent
  vertices have component BFS distances differing by exactly `1`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph

/-! ### Reusable Sequential Protocol Combinators -/

/-- Local state for sequentially composing `P₁` (`t₁` rounds) followed by `P₂` while carrying the
original local input into `P₂`. -/
structure CarrySeqState (I S₁ S₂ : Type*) where
  /-- Local vertex degree cached from initialization. -/
  deg : ℕ
  /-- Original local input cached from initialization. -/
  inp : I
  /-- Running state of the first protocol `P₁`. -/
  s₁ : S₁
  /-- Running state of the second protocol `P₂` once `r ≥ t₁`. -/
  s₂ : Option S₂

/-- Extract or lazily initialize the second-phase state of `portSeqCarry`. -/
@[expose] def CarrySeqState.getS₂ {I S₁ S₂ M O₁ O₂ : Type*}
    (P₁ : PortProtocol I S₁ M O₁) (P₂ : PortProtocol (I × O₁) S₂ M O₂)
    (s : CarrySeqState I S₁ S₂) : S₂ :=
  s.s₂.getD (P₂.init s.deg (s.inp, P₁.output s.s₁))

/-- Sequential composition of `P₁` (run for `t₁` rounds) followed by `P₂` (fed both the original
local input and the `t₁`-round output of `P₁`), preserving message type `M`. -/
@[expose] def portSeqCarry {I S₁ S₂ M O₁ O₂ : Type*}
    (t₁ : ℕ) (P₁ : PortProtocol I S₁ M O₁) (P₂ : PortProtocol (I × O₁) S₂ M O₂) :
    PortProtocol I (CarrySeqState I S₁ S₂) M O₂ where
  init deg x := { deg := deg, inp := x, s₁ := P₁.init deg x, s₂ := none }
  send r deg s p :=
    if r < t₁ then P₁.send r deg s.s₁ p
    else P₂.send (r - t₁) deg (s.getS₂ P₁ P₂) p
  recv r deg s incoming :=
    if r < t₁ then { s with s₁ := P₁.recv r deg s.s₁ incoming }
    else { s with s₂ := some (P₂.recv (r - t₁) deg (s.getS₂ P₁ P₂) incoming) }
  output s := P₂.output (s.getS₂ P₁ P₂)

/-- Pre-compose a `PortProtocol` with a pure local input transformation `f`. -/
@[expose] def portMapIn {I₁ I₂ S M O : Type*} (f : I₁ → I₂) (P : PortProtocol I₂ S M O) :
    PortProtocol I₁ S M O where
  init deg x := P.init deg (f x)
  send := P.send
  recv := P.recv
  output := P.output

/-- Post-compose a `PortProtocol` with a pure local output transformation `g`. -/
@[expose] def portMapOut {I S M O₁ O₂ : Type*} (g : O₁ → O₂) (P : PortProtocol I S M O₁) :
    PortProtocol I S M O₂ where
  init := P.init
  send := P.send
  recv := P.recv
  output s := g (P.output s)

theorem portMapIn_state {W I₁ I₂ S M O : Type*} {G : SimpleGraph W} [G.LocallyFinite]
    (N : PortNumbering G) (f : I₁ → I₂) (P : PortProtocol I₂ S M O) (x : W → I₁) (r : ℕ) (u : W) :
    (portMapIn f P).state N x r u = P.state N (fun w ↦ f (x w)) r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    change P.recv r (G.degree u) ((portMapIn f P).state N x r u) _ = _
    rw [ih u]
    congr 1; funext i; exact congrArg (fun st ↦ P.send r _ st _) (ih _)

theorem portMapIn_run {W I₁ I₂ S M O : Type*} {G : SimpleGraph W} [G.LocallyFinite]
    (N : PortNumbering G) (f : I₁ → I₂) (P : PortProtocol I₂ S M O) (x : W → I₁) (r : ℕ) (u : W) :
    (portMapIn f P).run N x r u = P.run N (fun w ↦ f (x w)) r u :=
  congrArg P.output (portMapIn_state N f P x r u)

theorem portMapOut_state {W I S M O₁ O₂ : Type*} {G : SimpleGraph W} [G.LocallyFinite]
    (N : PortNumbering G) (g : O₁ → O₂) (P : PortProtocol I S M O₁) (x : W → I) (r : ℕ) (u : W) :
    (portMapOut g P).state N x r u = P.state N x r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    change P.recv r (G.degree u) ((portMapOut g P).state N x r u) _ = _
    rw [ih u]
    congr 1; funext i; exact congrArg (fun st ↦ P.send r _ st _) (ih _)

theorem portMapOut_run {W I S M O₁ O₂ : Type*} {G : SimpleGraph W} [G.LocallyFinite]
    (N : PortNumbering G) (g : O₁ → O₂) (P : PortProtocol I S M O₁) (x : W → I) (r : ℕ) (u : W) :
    (portMapOut g P).run N x r u = g (P.run N x r u) :=
  congrArg (fun st ↦ g (P.output st)) (portMapOut_state N g P x r u)

theorem portSeqCarry_state_le {W I S₁ S₂ M O₁ O₂ : Type*} {G : SimpleGraph W} [G.LocallyFinite]
    (N : PortNumbering G) (t₁ : ℕ) (P₁ : PortProtocol I S₁ M O₁)
    (P₂ : PortProtocol (I × O₁) S₂ M O₂) (x : W → I) :
    ∀ r ≤ t₁, ∀ u : W,
      (portSeqCarry t₁ P₁ P₂).state N x r u =
        { deg := G.degree u, inp := x u, s₁ := P₁.state N x r u, s₂ := none } := by
  intro r
  induction r with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro hr u
    have hlt : r < t₁ := by omega
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    have hrecv : ∀ (st : CarrySeqState I S₁ S₂) (f : Fin (G.degree u) → M),
        (portSeqCarry t₁ P₁ P₂).recv r (G.degree u) st f =
          { st with s₁ := P₁.recv r (G.degree u) st.s₁ f } := by
      intro st f; dsimp only [portSeqCarry]; rw [ite_eq_left hlt]
    have hsend : ∀ (deg : ℕ) (st : CarrySeqState I S₁ S₂) (p : Fin deg),
        (portSeqCarry t₁ P₁ P₂).send r deg st p = P₁.send r deg st.s₁ p := by
      intro deg st p; dsimp only [portSeqCarry]; rw [ite_eq_left hlt]
    rw [hrecv, ih (by omega) u]
    congr 1; congr 1; funext i
    dsimp only
    rw [hsend, ih (by omega) _]

theorem portSeqCarry_getS₂ {W I S₁ S₂ M O₁ O₂ : Type*} {G : SimpleGraph W} [G.LocallyFinite]
    (N : PortNumbering G) (t₁ : ℕ) (P₁ : PortProtocol I S₁ M O₁)
    (P₂ : PortProtocol (I × O₁) S₂ M O₂) (x : W → I) (t : ℕ) (u : W) :
    ((portSeqCarry t₁ P₁ P₂).state N x (t₁ + t) u).getS₂ P₁ P₂ =
      P₂.state N (fun w ↦ (x w, P₁.run N x t₁ w)) t u := by
  induction t generalizing u with
  | zero =>
    rw [Nat.add_zero, portSeqCarry_state_le N t₁ P₁ P₂ x t₁ le_rfl u]
    rfl
  | succ t ih =>
    rw [← Nat.add_assoc, PortProtocol.state_succ, PortProtocol.state_succ]
    have hge : ¬ t₁ + t < t₁ := by omega
    have hstep : ∀ (f : Fin (G.degree u) → M),
        ((portSeqCarry t₁ P₁ P₂).recv (t₁ + t) (G.degree u)
          ((portSeqCarry t₁ P₁ P₂).state N x (t₁ + t) u) f).getS₂ P₁ P₂ =
        P₂.recv t (G.degree u) (((portSeqCarry t₁ P₁ P₂).state N x (t₁ + t) u).getS₂ P₁ P₂) f := by
      intro f
      dsimp only [portSeqCarry, CarrySeqState.getS₂]
      rw [ite_eq_right hge, Nat.add_sub_cancel_left]
      rfl
    have hsend : ∀ (deg : ℕ) (st : CarrySeqState I S₁ S₂) (p : Fin deg),
        (portSeqCarry t₁ P₁ P₂).send (t₁ + t) deg st p =
          P₂.send t deg (st.getS₂ P₁ P₂) p := by
      intro deg st p
      dsimp only [portSeqCarry]; rw [ite_eq_right hge, Nat.add_sub_cancel_left]
    rw [hstep, ih u]
    congr 1
    funext i
    dsimp only
    rw [hsend, ih _]

/-- Running `portSeqCarry t₁ P₁ P₂` for `t₁ + t₂` rounds produces the exact output of running `P₂`
for `t₂` rounds on `(x w, P₁.run N x t₁ w)`. -/
theorem portSeqCarry_run {W I S₁ S₂ M O₁ O₂ : Type*} {G : SimpleGraph W} [G.LocallyFinite]
    (N : PortNumbering G) (t₁ t₂ : ℕ) (P₁ : PortProtocol I S₁ M O₁)
    (P₂ : PortProtocol (I × O₁) S₂ M O₂) (x : W → I) (u : W) :
    (portSeqCarry t₁ P₁ P₂).run N x (t₁ + t₂) u =
      P₂.run N (fun w ↦ (x w, P₁.run N x t₁ w)) t₂ u :=
  congrArg P₂.output (portSeqCarry_getS₂ N t₁ P₁ P₂ x t₂ u)

/-! ### 4-Word Codec for Bounded-Diameter Degree-2 Matching -/

/-- Structured message payload for `deg2BoundedMatchingRaw`. -/
inductive MatchMsg where
  /-- Silent / inactive edge message. -/
  | empty
  /-- Sub-phase A: `(rootUid, dist, branchBit)`. -/
  | bfsMsg (rootUid dist : ℕ) (branch : Bool)
  /-- Sub-phase B: `(dist, branch, isPortOne)`. -/
  | colMsg (dist : ℕ) (branch isPortOne : Bool)
  /-- Sub-phase C: `(isParent, accFalse, accTrue)`. -/
  | treeMsg (isParent : Bool) (accFalse accTrue : ℕ)
  /-- Sub-phase D: `bestCol` broadcast down the BFS tree. -/
  | bcastMsg (bestCol : Bool)
  deriving DecidableEq

/-- Pack a `MatchMsg` into 4 base-`(2 ^ B)` digits (`Fin (2 ^ (4 * B))`). -/
@[expose] def encodeMatchMsg (B : ℕ) (m : MatchMsg) : Fin (2 ^ (4 * B)) :=
  let D := 2 ^ B
  let (d0, d1, d2, d3) := match m with
    | .empty => (0, 0, 0, 0)
    | .bfsMsg r d b => (1, r, d, if b then 1 else 0)
    | .colMsg d b p => (2, d, if b then 1 else 0, if p then 1 else 0)
    | .treeMsg isp af at_ => (3, if isp then 1 else 0, af, at_)
    | .bcastMsg bc => (4, if bc then 1 else 0, 0, 0)
  let v := d0 % D + (d1 % D) * D + (d2 % D) * D ^ 2 + (d3 % D) * D ^ 3
  if hv : v < 2 ^ (4 * B) then ⟨v, hv⟩ else ⟨0, Nat.two_pow_pos _⟩

/-- Unpack a 4-word message `Fin (2 ^ (4 * B))` into a `MatchMsg`. -/
@[expose] def decodeMatchMsg (B : ℕ) (w : Fin (2 ^ (4 * B))) : MatchMsg :=
  let D := 2 ^ B
  let v := w.val
  let d0 := v % D
  let d1 := (v / D) % D
  let d2 := (v / D ^ 2) % D
  let d3 := (v / D ^ 3) % D
  match d0 with
  | 1 => .bfsMsg d1 d2 (decide (d3 ≠ 0))
  | 2 => .colMsg d1 (decide (d2 ≠ 0)) (decide (d3 ≠ 0))
  | 3 => .treeMsg (decide (d1 ≠ 0)) d2 d3
  | 4 => .bcastMsg (decide (d1 ≠ 0))
  | _ => .empty

private theorem four_digit_decode (D d0 d1 d2 d3 : ℕ)
    (h0 : d0 < D) (h1 : d1 < D) (h2 : d2 < D) (h3 : d3 < D) :
    let v := d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3
    v < D ^ 4 ∧ v % D = d0 ∧ (v / D) % D = d1 ∧ (v / D ^ 2) % D = d2 ∧
      (v / D ^ 3) % D = d3 := by
  obtain ⟨h5, e0, e1, e2, e3, _⟩ :=
    five_digit_decode D d0 d1 d2 d3 0 h0 h1 h2 h3 (by omega)
  have hD : 0 < D := by omega
  have hstep : ∀ {k a b : ℕ}, a < D ^ k → b < D → a + b * D ^ k < D ^ (k + 1) := by
    intro k a b ha hb
    have hmul : (b + 1) * D ^ k ≤ D * D ^ k := Nat.mul_le_mul_right _ hb
    have hpow : D ^ (k + 1) = D * D ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    linarith
  have p1 : d0 < D ^ 1 := by simpa using h0
  have p2 : d0 + d1 * D < D ^ 2 := by simpa using hstep p1 h1
  have p3 : d0 + d1 * D + d2 * D ^ 2 < D ^ 3 := hstep p2 h2
  have p4 : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 < D ^ 4 := hstep p3 h3
  have hz : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + 0 * D ^ 4 =
      d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 := by ring
  rw [hz] at e0 e1 e2 e3
  exact ⟨p4, e0, e1, e2, e3⟩

theorem decodeMatchMsg_empty (B : ℕ) :
    decodeMatchMsg B (encodeMatchMsg B .empty) = .empty := by
  simp [encodeMatchMsg, decodeMatchMsg]

theorem decodeMatchMsg_bfs {B r d : ℕ} {b : Bool} (hB : 3 ≤ B) (hr : r < 2 ^ B) (hd : d < 2 ^ B) :
    decodeMatchMsg B (encodeMatchMsg B (.bfsMsg r d b)) = .bfsMsg r d b := by
  have h8 : 8 ≤ 2 ^ B := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right two_pos hB)
  let bn : ℕ := if b then 1 else 0
  have hbn : bn < 2 ^ B := by cases b <;> simp only [bn, ↓reduceIte, Bool.false_eq_true] <;> omega
  obtain ⟨hv, e0, e1, e2, e3⟩ := four_digit_decode (2 ^ B) 1 r d bn (by omega) hr hd hbn
  have hpow : (2 ^ B) ^ 4 = 2 ^ (4 * B) := by rw [← pow_mul, Nat.mul_comm]
  have hv' : 1 + r * 2 ^ B + d * (2 ^ B) ^ 2 + bn * (2 ^ B) ^ 3 < 2 ^ (4 * B) := hpow ▸ hv
  have henc : encodeMatchMsg B (.bfsMsg r d b) =
      ⟨1 + r * 2 ^ B + d * (2 ^ B) ^ 2 + bn * (2 ^ B) ^ 3, hv'⟩ := by
    dsimp only [encodeMatchMsg]
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ B), Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hd,
      Nat.mod_eq_of_lt hbn]
    exact dite_eq_left hv'
  rw [henc]; dsimp only [decodeMatchMsg]; rw [e0, e1, e2, e3]
  cases b <;> simp [bn]

theorem decodeMatchMsg_col {B d : ℕ} {b p : Bool} (hB : 3 ≤ B) (hd : d < 2 ^ B) :
    decodeMatchMsg B (encodeMatchMsg B (.colMsg d b p)) = .colMsg d b p := by
  have h8 : 8 ≤ 2 ^ B := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right two_pos hB)
  let bn : ℕ := if b then 1 else 0
  let pn : ℕ := if p then 1 else 0
  have hbn : bn < 2 ^ B := by cases b <;> simp only [bn, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hpn : pn < 2 ^ B := by cases p <;> simp only [pn, ↓reduceIte, Bool.false_eq_true] <;> omega
  obtain ⟨hv, e0, e1, e2, e3⟩ := four_digit_decode (2 ^ B) 2 d bn pn (by omega) hd hbn hpn
  have hpow : (2 ^ B) ^ 4 = 2 ^ (4 * B) := by rw [← pow_mul, Nat.mul_comm]
  have hv' : 2 + d * 2 ^ B + bn * (2 ^ B) ^ 2 + pn * (2 ^ B) ^ 3 < 2 ^ (4 * B) := hpow ▸ hv
  have henc : encodeMatchMsg B (.colMsg d b p) =
      ⟨2 + d * 2 ^ B + bn * (2 ^ B) ^ 2 + pn * (2 ^ B) ^ 3, hv'⟩ := by
    dsimp only [encodeMatchMsg]
    rw [Nat.mod_eq_of_lt (by omega : 2 < 2 ^ B), Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hbn,
      Nat.mod_eq_of_lt hpn]
    exact dite_eq_left hv'
  rw [henc]; dsimp only [decodeMatchMsg]; rw [e0, e1, e2, e3]
  cases b <;> cases p <;> simp [bn, pn]

theorem decodeMatchMsg_tree {B af at_ : ℕ} {isp : Bool}
    (hB : 3 ≤ B) (haf : af < 2 ^ B) (hat : at_ < 2 ^ B) :
    decodeMatchMsg B (encodeMatchMsg B (.treeMsg isp af at_)) = .treeMsg isp af at_ := by
  have h8 : 8 ≤ 2 ^ B := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right two_pos hB)
  let pn : ℕ := if isp then 1 else 0
  have hpn : pn < 2 ^ B := by
    cases isp <;> simp only [pn, ↓reduceIte, Bool.false_eq_true] <;> omega
  obtain ⟨hv, e0, e1, e2, e3⟩ := four_digit_decode (2 ^ B) 3 pn af at_ (by omega) hpn haf hat
  have hpow : (2 ^ B) ^ 4 = 2 ^ (4 * B) := by rw [← pow_mul, Nat.mul_comm]
  have hv' : 3 + pn * 2 ^ B + af * (2 ^ B) ^ 2 + at_ * (2 ^ B) ^ 3 < 2 ^ (4 * B) := hpow ▸ hv
  have henc : encodeMatchMsg B (.treeMsg isp af at_) =
      ⟨3 + pn * 2 ^ B + af * (2 ^ B) ^ 2 + at_ * (2 ^ B) ^ 3, hv'⟩ := by
    dsimp only [encodeMatchMsg]
    rw [Nat.mod_eq_of_lt (by omega : 3 < 2 ^ B), Nat.mod_eq_of_lt hpn, Nat.mod_eq_of_lt haf,
      Nat.mod_eq_of_lt hat]
    exact dite_eq_left hv'
  rw [henc]; dsimp only [decodeMatchMsg]; rw [e0, e1, e2, e3]
  cases isp <;> simp [pn]

theorem decodeMatchMsg_bcast {B : ℕ} {bc : Bool} (hB : 3 ≤ B) :
    decodeMatchMsg B (encodeMatchMsg B (.bcastMsg bc)) = .bcastMsg bc := by
  have h8 : 8 ≤ 2 ^ B := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right two_pos hB)
  let bn : ℕ := if bc then 1 else 0
  have hbn : bn < 2 ^ B := by
    cases bc <;> simp only [bn, ↓reduceIte, Bool.false_eq_true] <;> omega
  obtain ⟨hv, e0, e1, _, _⟩ :=
    four_digit_decode (2 ^ B) 4 bn 0 0 (by omega) hbn (by omega) (by omega)
  have hpow : (2 ^ B) ^ 4 = 2 ^ (4 * B) := by rw [← pow_mul, Nat.mul_comm]
  have hv' : 4 + bn * 2 ^ B + 0 * (2 ^ B) ^ 2 + 0 * (2 ^ B) ^ 3 < 2 ^ (4 * B) := hpow ▸ hv
  have henc : encodeMatchMsg B (.bcastMsg bc) =
      ⟨4 + bn * 2 ^ B + 0 * (2 ^ B) ^ 2 + 0 * (2 ^ B) ^ 3, hv'⟩ := by
    dsimp only [encodeMatchMsg]
    rw [Nat.mod_eq_of_lt (by omega : 4 < 2 ^ B), Nat.mod_eq_of_lt hbn, Nat.zero_mod]
    exact dite_eq_left hv'
  rw [henc]; dsimp only [decodeMatchMsg]; rw [e0, e1]
  cases bc <;> simp [bn]

/-! ### Stage-3 Bounded-Diameter Bipartite Degree-2 Matching Protocol -/

/-- Local input to `deg2BoundedMatchingProtocol`: unique ID, port weights, and active edge mask. -/
structure Deg2MatchInput where
  /-- Unique vertex identifier (`< 2 ^ B`). -/
  uid : ℕ
  /-- Symmetric weight function indexed by local port number. -/
  wt : ℕ → ℕ
  /-- Symmetric retained edge mask defining the bounded-diameter bipartite subgraph `S'`. -/
  keep : ℕ → Bool

/-- Local state for `deg2BoundedMatchingRaw`. -/
structure Deg2MatchState where
  /-- Vertex unique identifier. -/
  uid : ℕ
  /-- Port weight function. -/
  wt : ℕ → ℕ
  /-- Retained edge mask. -/
  keep : ℕ → Bool
  /-- Current minimum root UID seen in the connected component. -/
  rootUid : ℕ
  /-- Current BFS distance from `rootUid`. -/
  dist : ℕ
  /-- First-step port-1 bit propagated from the component root. -/
  branch : Bool
  /-- BFS parent port (`none` at the root). -/
  parentPort : Option (Fin 2)
  /-- Proper 2-edge-coloring computed in round `D`. -/
  edgeCol : Fin 2 → Bool
  /-- Sum of weights of color-`false` edges assigned to this endpoint (`dist_nbr < dist`). -/
  ownFalse : ℕ
  /-- Sum of weights of color-`true` edges assigned to this endpoint (`dist_nbr < dist`). -/
  ownTrue : ℕ
  /-- Accumulated subtree weight for color `false`. -/
  accFalse : ℕ
  /-- Accumulated subtree weight for color `true`. -/
  accTrue : ℕ
  /-- Winning color broadcast from the component root (`false` vs `true`). -/
  bestCol : Bool

/-- Strict lexicographic comparison on `(rootUid, dist)` pairs. -/
@[expose] def lexLt (r1 d1 r2 d2 : ℕ) : Bool :=
  decide (r1 < r2 ∨ (r1 = r2 ∧ d1 < d2))

/-- Symmetric 2-edge-coloring rule for an edge between `(d_u, b_u, p_u)` and `(d_v, b_v, p_v)`
when `d_u ≠ d_v`. -/
@[expose] def computeEdgeCol (d_u : ℕ) (b_u p_u : Bool) (d_v : ℕ) (b_v p_v : Bool) : Bool :=
  if d_u < d_v then
    let eb := if d_u = 0 then p_u else b_u
    xor (decide (d_u % 2 = 1)) eb
  else
    let eb := if d_v = 0 then p_v else b_v
    xor (decide (d_v % 2 = 1)) eb

/-- Explicit branch characterization of `computeEdgeCol`. -/
theorem computeEdgeCol_eq (d_u : ℕ) (b_u p_u : Bool) (d_v : ℕ) (b_v p_v : Bool) :
    computeEdgeCol d_u b_u p_u d_v b_v p_v =
      if d_u < d_v then
        xor (decide (d_u % 2 = 1)) (if d_u = 0 then p_u else b_u)
      else
        xor (decide (d_v % 2 = 1)) (if d_v = 0 then p_v else b_v) :=
  rfl

theorem computeEdgeCol_symm {d_u d_v : ℕ} (hne : d_u ≠ d_v) (b_u p_u b_v p_v : Bool) :
    computeEdgeCol d_u b_u p_u d_v b_v p_v = computeEdgeCol d_v b_v p_v d_u b_u p_u := by
  unfold computeEdgeCol
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_left hlt, ite_eq_right (by omega : ¬ d_v < d_u)]
  · rw [ite_eq_right (by omega : ¬ d_u < d_v), ite_eq_left hgt]

/-- Single-port BFS relaxation helper for `deg2BoundedMatchingRaw`. -/
@[expose] def bfsRelax (idx : Fin 2) (inc : Option (ℕ × ℕ × Bool))
    (cur : ℕ × ℕ × Bool × Option (Fin 2)) : ℕ × ℕ × Bool × Option (Fin 2) :=
  match inc with
  | none => cur
  | some (r, d, b) =>
    if lexLt r (d + 1) cur.1 cur.2.1 then (r, d + 1, b, some idx) else cur

/-- Two-port BFS update helper (port `0` checked before port `1` for deterministic ties). -/
@[expose] def matchBfsUpdate (s : Deg2MatchState) (inc0 inc1 : Option (ℕ × ℕ × Bool)) :
    Deg2MatchState :=
  let c0 := (s.rootUid, s.dist, s.branch, s.parentPort)
  let c1 := bfsRelax ⟨0, by omega⟩ inc0 c0
  let c2 := bfsRelax ⟨1, by omega⟩ inc1 c1
  { s with rootUid := c2.1, dist := c2.2.1, branch := c2.2.2.1, parentPort := c2.2.2.2 }

/-- Round-`D` 2-edge-coloring and `hi`-endpoint weight assignment update helper. -/
@[expose] def colUpdate (s : Deg2MatchState) (inc : Fin 2 → Option (ℕ × Bool × Bool)) :
    Deg2MatchState :=
  let ec (i : Fin 2) : Bool :=
    match inc i with
    | none => false
    | some (dn, bn, pn) => computeEdgeCol s.dist s.branch (i.val == 1) dn bn pn
  let wf (target : Bool) (i : Fin 2) : ℕ :=
    match inc i with
    | none => 0
    | some (dn, bn, pn) =>
      if dn < s.dist ∧ computeEdgeCol s.dist s.branch (i.val == 1) dn bn pn = target then
        s.wt i.val
      else 0
  let of_ := wf false ⟨0, by omega⟩ + wf false ⟨1, by omega⟩
  let ot_ := wf true ⟨0, by omega⟩ + wf true ⟨1, by omega⟩
  { s with
    edgeCol := ec
    ownFalse := of_
    ownTrue := ot_
    accFalse := of_
    accTrue := ot_
    bestCol := decide (of_ ≤ ot_) }

/-- Explicit field-update characterization of `colUpdate`. -/
theorem colUpdate_eq (s : Deg2MatchState) (inc : Fin 2 → Option (ℕ × Bool × Bool)) :
    let ec (i : Fin 2) : Bool :=
      match inc i with
      | none => false
      | some (dn, bn, pn) => computeEdgeCol s.dist s.branch (i.val == 1) dn bn pn
    let wf (target : Bool) (i : Fin 2) : ℕ :=
      match inc i with
      | none => 0
      | some (dn, bn, pn) =>
        if dn < s.dist ∧ computeEdgeCol s.dist s.branch (i.val == 1) dn bn pn = target then
          s.wt i.val
        else 0
    let of_ := wf false ⟨0, by omega⟩ + wf false ⟨1, by omega⟩
    let ot_ := wf true ⟨0, by omega⟩ + wf true ⟨1, by omega⟩
    colUpdate s inc =
      { s with edgeCol := ec, ownFalse := of_, ownTrue := ot_, accFalse := of_,
               accTrue := ot_, bestCol := decide (of_ ≤ ot_) } :=
  rfl

/-- Send function of `deg2BoundedMatchingRaw`. -/
@[expose] def deg2MatchRawSend (B D : ℕ) (r _deg : ℕ) (s : Deg2MatchState) (p : Fin _deg) :
    Fin (2 ^ (4 * B)) :=
  if s.keep p.val then
    if r < D then
      encodeMatchMsg B (.bfsMsg s.rootUid s.dist (if s.dist = 0 then p.val == 1 else s.branch))
    else if r = D then
      encodeMatchMsg B (.colMsg s.dist s.branch (p.val == 1))
    else if r < 2 * D + 1 then
      let isp := match s.parentPort with | some i => i.val == p.val | none => false
      encodeMatchMsg B (.treeMsg isp s.accFalse s.accTrue)
    else if r < 3 * D + 1 then
      encodeMatchMsg B (.bcastMsg s.bestCol)
    else encodeMatchMsg B .empty
  else encodeMatchMsg B .empty

/-- Explicit phase-by-phase send formula for `deg2MatchRawSend`. -/
theorem deg2MatchRawSend_eq (B D r deg : ℕ) (s : Deg2MatchState) (p : Fin deg) :
    deg2MatchRawSend B D r deg s p =
      if s.keep p.val then
        if r < D then
          encodeMatchMsg B
            (.bfsMsg s.rootUid s.dist (if s.dist = 0 then p.val == 1 else s.branch))
        else if r = D then
          encodeMatchMsg B (.colMsg s.dist s.branch (p.val == 1))
        else if r < 2 * D + 1 then
          let isp := match s.parentPort with | some i => i.val == p.val | none => false
          encodeMatchMsg B (.treeMsg isp s.accFalse s.accTrue)
        else if r < 3 * D + 1 then
          encodeMatchMsg B (.bcastMsg s.bestCol)
        else encodeMatchMsg B .empty
      else encodeMatchMsg B .empty :=
  rfl

/-- Raw `(4 * B)`-bit bounded-diameter bipartite degree-`≤ 2` matching protocol (`3 * D + 1`
raw rounds). -/
@[expose] def deg2BoundedMatchingRaw (B D : ℕ) :
    CongestProtocol (4 * B) Deg2MatchInput Deg2MatchState (ℕ → Bool) where
  init _ x :=
    { uid := x.uid
      wt := x.wt
      keep := x.keep
      rootUid := x.uid
      dist := 0
      branch := false
      parentPort := none
      edgeCol := fun _ ↦ false
      ownFalse := 0
      ownTrue := 0
      accFalse := 0
      accTrue := 0
      bestCol := false }
  send := deg2MatchRawSend B D
  recv r deg s incoming :=
    if r < D then
      let getBfs (i : Fin 2) : Option (ℕ × ℕ × Bool) :=
        if h : i.val < deg then
          if s.keep i.val then
            match decodeMatchMsg B (incoming ⟨i.val, h⟩) with
            | .bfsMsg ru d b => some (ru, d, b)
            | _ => none
          else none
        else none
      matchBfsUpdate s (getBfs ⟨0, by omega⟩) (getBfs ⟨1, by omega⟩)
    else if r = D then
      let getCol (i : Fin 2) : Option (ℕ × Bool × Bool) :=
        if h : i.val < deg then
          if s.keep i.val then
            match decodeMatchMsg B (incoming ⟨i.val, h⟩) with
            | .colMsg d b p => some (d, b, p)
            | _ => none
          else none
        else none
      colUpdate s getCol
    else if r < 2 * D + 1 then
      let getTree (i : Fin 2) : ℕ × ℕ :=
        if h : i.val < deg then
          if s.keep i.val then
            match decodeMatchMsg B (incoming ⟨i.val, h⟩) with
            | .treeMsg true af at_ => (af, at_)
            | _ => (0, 0)
          else (0, 0)
        else (0, 0)
      let t0 := getTree ⟨0, by omega⟩
      let t1 := getTree ⟨1, by omega⟩
      let af' := s.ownFalse + t0.1 + t1.1
      let at' := s.ownTrue + t0.2 + t1.2
      { s with
        accFalse := af'
        accTrue := at'
        bestCol := if s.dist = 0 then decide (af' ≤ at') else s.bestCol }
    else if r < 3 * D + 1 then
      match s.parentPort with
      | none => s
      | some i =>
        if h : i.val < deg then
          if s.keep i.val then
            match decodeMatchMsg B (incoming ⟨i.val, h⟩) with
            | .bcastMsg bc => { s with bestCol := bc }
            | _ => s
          else s
        else s
    else s
  output s p := if hp : p < 2 then s.keep p && (s.edgeCol ⟨p, hp⟩ == s.bestCol) else false

/-- Number of `B`-bit `CONGEST` rounds for `deg2BoundedMatchingProtocol B D`. -/
@[expose] def deg2BoundedMatchingRounds (D : ℕ) : ℕ := 4 * (3 * D + 1)

/-- Explicit arithmetic formula for `deg2BoundedMatchingRounds`. -/
theorem deg2BoundedMatchingRounds_eq (D : ℕ) : deg2BoundedMatchingRounds D = 4 * (3 * D + 1) :=
  rfl

/-- `B`-bit `CONGEST` protocol computing a factor-2 weighted matching on any bounded-diameter
bipartite subgraph `maskGraph N hsymm` of a degree-`≤ 2` graph. -/
@[expose] def deg2BoundedMatchingProtocol (B D : ℕ) :
    CongestProtocol B Deg2MatchInput (ChunkState Deg2MatchState) (ℕ → Bool) :=
  chunkCongest (deg2BoundedMatchingRaw B D)

/-- `deg2BoundedMatchingProtocol` is the 4-chunk serialization of `deg2BoundedMatchingRaw`. -/
theorem deg2BoundedMatchingProtocol_eq (B D : ℕ) :
    deg2BoundedMatchingProtocol B D = chunkCongest (deg2BoundedMatchingRaw B D) :=
  rfl

/-- Round-`D` receive transition of `deg2BoundedMatchingRaw` applies `colUpdate`. -/
theorem deg2BoundedMatchingRaw_recv_col (B D deg : ℕ) (s : Deg2MatchState)
    (incoming : Fin deg → Fin (2 ^ (4 * B))) :
    (deg2BoundedMatchingRaw B D).recv D deg s incoming =
      colUpdate s fun i ↦
        if h : i.val < deg then
          if s.keep i.val then
            match decodeMatchMsg B (incoming ⟨i.val, h⟩) with
            | .colMsg d b p => some (d, b, p) | _ => none
          else none
        else none := by
  dsimp only [deg2BoundedMatchingRaw]
  rw [ite_eq_right (Nat.lt_irrefl D), ite_eq_left rfl]

/-- Tree-accumulation receive transition of `deg2BoundedMatchingRaw` for `D < r < 2 * D + 1`. -/
theorem deg2BoundedMatchingRaw_recv_tree {B D r deg : ℕ} (hlo : D < r) (hhi : r < 2 * D + 1)
    (s : Deg2MatchState) (incoming : Fin deg → Fin (2 ^ (4 * B))) :
    let gt (i : Fin 2) : ℕ × ℕ :=
      if h : i.val < deg then
        if s.keep i.val then
          match decodeMatchMsg B (incoming ⟨i.val, h⟩) with
          | .treeMsg true af at_ => (af, at_) | _ => (0, 0)
        else (0, 0)
      else (0, 0)
    let af' := s.ownFalse + (gt ⟨0, by omega⟩).1 + (gt ⟨1, by omega⟩).1
    let at' := s.ownTrue + (gt ⟨0, by omega⟩).2 + (gt ⟨1, by omega⟩).2
    (deg2BoundedMatchingRaw B D).recv r deg s incoming =
      { s with accFalse := af', accTrue := at',
               bestCol := if s.dist = 0 then decide (af' ≤ at') else s.bestCol } := by
  dsimp only [deg2BoundedMatchingRaw]
  rw [ite_eq_right (by omega : ¬ r < D), ite_eq_right (by omega : r ≠ D), ite_eq_left hhi]

/-- Broadcast receive transition of `deg2BoundedMatchingRaw` for `2 * D + 1 ≤ r < 3 * D + 1`. -/
theorem deg2BoundedMatchingRaw_recv_bcast {B D r deg : ℕ} (hlo : 2 * D + 1 ≤ r)
    (hhi : r < 3 * D + 1) (s : Deg2MatchState) (incoming : Fin deg → Fin (2 ^ (4 * B))) :
    (deg2BoundedMatchingRaw B D).recv r deg s incoming =
      match s.parentPort with
      | none => s
      | some i =>
        if h : i.val < deg then
          if s.keep i.val then
            match decodeMatchMsg B (incoming ⟨i.val, h⟩) with
            | .bcastMsg bc => { s with bestCol := bc }
            | _ => s
          else s
        else s := by
  dsimp only [deg2BoundedMatchingRaw]
  rw [ite_eq_right (by omega : ¬ r < D), ite_eq_right (by omega : r ≠ D),
    ite_eq_right (by omega : ¬ r < 2 * D + 1), ite_eq_left hhi]

/-! ### Graph Lemmas for Bipartite Degree-2 Components -/

/-- Any walk in a bipartite graph changes 2-coloring parity according to walk length modulo 2. -/
theorem bipartite_walk_parity {W : Type*} {G : SimpleGraph W}
    {c : W → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) {u v : W} (p : G.Walk u v) :
    c v = xor (c u) (decide (p.length % 2 = 1)) := by
  induction p with
  | nil => simp
  | @cons a b d h rest ih =>
    have hcb : c b = !(c a) := by
      have hne := hc a b h
      cases h1 : c a <;> cases h2 : c b <;> simp_all
    rw [ih, hcb, SimpleGraph.Walk.length_cons]
    rcases Nat.even_or_odd rest.length with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h1 : rest.length % 2 = 0 := by omega
      have h2 : (rest.length + 1) % 2 = 1 := by omega
      rw [h1, h2]; cases c a <;> rfl
    · have h1 : rest.length % 2 = 1 := by omega
      have h2 : (rest.length + 1) % 2 = 0 := by omega
      rw [h1, h2]; cases c a <;> rfl

/-- The minimum-UID vertex in the connected component of `u` in `G`. -/
noncomputable def compRoot {W : Type*} [Fintype W] (G : SimpleGraph W) (uid : W → ℕ) (u : W) : W :=
  let _ := Classical.decEq W
  let _ := Classical.decPred (G.Reachable u)
  Classical.choose (Finset.exists_min_image (Finset.univ.filter (G.Reachable u)) uid
    ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩⟩)

theorem compRoot_reachable {W : Type*} [Fintype W] (G : SimpleGraph W) (uid : W → ℕ) (u : W) :
    G.Reachable u (compRoot G uid u) := by
  unfold compRoot
  let _ := Classical.decEq W
  let _ := Classical.decPred (G.Reachable u)
  exact (Finset.mem_filter.1 (Classical.choose_spec (Finset.exists_min_image
    (Finset.univ.filter (G.Reachable u)) uid
    ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩⟩)).1).2

theorem compRoot_le {W : Type*} [Fintype W] (G : SimpleGraph W) (uid : W → ℕ) {u w : W}
    (hr : G.Reachable u w) : uid (compRoot G uid u) ≤ uid w := by
  unfold compRoot
  let _ := Classical.decEq W
  let _ := Classical.decPred (G.Reachable u)
  exact (Classical.choose_spec (Finset.exists_min_image
    (Finset.univ.filter (G.Reachable u)) uid
    ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩⟩)).2
    w (Finset.mem_filter.2 ⟨Finset.mem_univ w, hr⟩)

theorem compRoot_eq_of_reachable {W : Type*} [Fintype W] (G : SimpleGraph W) {uid : W → ℕ}
    (huid : Function.Injective uid) {u v : W} (hr : G.Reachable u v) :
    compRoot G uid u = compRoot G uid v := by
  apply huid
  exact le_antisymm
    (compRoot_le G uid (hr.trans (compRoot_reachable G uid v)))
    (compRoot_le G uid (hr.symm.trans (compRoot_reachable G uid u)))

theorem compRoot_idem {W : Type*} [Fintype W] (G : SimpleGraph W) {uid : W → ℕ}
    (huid : Function.Injective uid) (u : W) :
    compRoot G uid (compRoot G uid u) = compRoot G uid u :=
  (compRoot_eq_of_reachable G huid (compRoot_reachable G uid u)).symm

/-- Shortest-path distance in `G` from `compRoot G uid u` to `u`. -/
noncomputable def compDist {W : Type*} [Fintype W] (G : SimpleGraph W) (uid : W → ℕ) (u : W) : ℕ :=
  let _ := Classical.decPred fun n ↦ ∃ p : G.Walk (compRoot G uid u) u, p.length = n
  Nat.find (show ∃ n, ∃ p : G.Walk (compRoot G uid u) u, p.length = n by
    obtain ⟨p⟩ := (compRoot_reachable G uid u).symm
    exact ⟨p.length, p, rfl⟩)

theorem compDist_exists_walk {W : Type*} [Fintype W] (G : SimpleGraph W) (uid : W → ℕ) (u : W) :
    ∃ p : G.Walk (compRoot G uid u) u, p.length = compDist G uid u := by
  unfold compDist
  let _ := Classical.decPred fun n ↦ ∃ p : G.Walk (compRoot G uid u) u, p.length = n
  exact Nat.find_spec (show ∃ n, ∃ p : G.Walk (compRoot G uid u) u, p.length = n by
    obtain ⟨p⟩ := (compRoot_reachable G uid u).symm
    exact ⟨p.length, p, rfl⟩)

theorem compDist_le_length {W : Type*} [Fintype W] (G : SimpleGraph W) (uid : W → ℕ) {u : W}
    (p : G.Walk (compRoot G uid u) u) : compDist G uid u ≤ p.length := by
  unfold compDist
  let _ := Classical.decPred fun n ↦ ∃ p : G.Walk (compRoot G uid u) u, p.length = n
  exact Nat.find_min' _ ⟨p, rfl⟩

theorem compDist_eq_zero_iff {W : Type*} [Fintype W] (G : SimpleGraph W) (uid : W → ℕ) (u : W) :
    compDist G uid u = 0 ↔ u = compRoot G uid u := by
  constructor
  · intro h0
    obtain ⟨p, hp⟩ := compDist_exists_walk G uid u
    rw [h0] at hp
    have hgen : ∀ {a b : W} (q : G.Walk a b), q.length = 0 → b = a := by
      intro a b q hq
      cases q with
      | nil => rfl
      | cons _ _ => simp at hq
    exact hgen p hp
  · intro heq
    have hgen : ∀ {r : W}, u = r → ∃ p : G.Walk r u, p.length = 0 := by
      rintro _ rfl; exact ⟨.nil, rfl⟩
    obtain ⟨p, hp⟩ := hgen heq
    have hle := compDist_le_length G uid p
    omega

theorem compDist_lt_of_diam {W : Type*} [Fintype W] (G : SimpleGraph W) (uid : W → ℕ) {D : ℕ}
    (hdiam : ∀ u v, G.Reachable u v → ∃ p : G.Walk u v, p.length < D) (u : W) :
    compDist G uid u < D := by
  obtain ⟨p, hp⟩ := hdiam (compRoot G uid u) u (compRoot_reachable G uid u).symm
  exact lt_of_le_of_lt (compDist_le_length G uid p) hp

/-- In a bipartite graph, any two adjacent vertices have component BFS distances differing by `1`.
-/
theorem compDist_adj_cases {W : Type*} [Fintype W] (G : SimpleGraph W) {uid : W → ℕ}
    (huid : Function.Injective uid)
    (hbip : ∃ c : W → Bool, ∀ x y, G.Adj x y → c x ≠ c y)
    {u v : W} (huv : G.Adj u v) :
    compDist G uid u + 1 = compDist G uid v ∨ compDist G uid v + 1 = compDist G uid u := by
  have hreq : compRoot G uid u = compRoot G uid v :=
    compRoot_eq_of_reachable G huid huv.reachable
  obtain ⟨pu, hpu⟩ := compDist_exists_walk G uid u
  obtain ⟨pv, hpv⟩ := compDist_exists_walk G uid v
  have h1 : compDist G uid v ≤ compDist G uid u + 1 := by
    let p : G.Walk (compRoot G uid v) v := (hreq ▸ pu).append (.cons huv .nil)
    have hlen : p.length = compDist G uid u + 1 := by
      have hgen : ∀ (r : W) (hr : r = compRoot G uid v) (q : G.Walk r u),
          ((hr ▸ q).append (.cons huv .nil)).length = q.length + 1 := by
        rintro _ rfl q; simp
      exact (hgen _ hreq pu).trans (congrArg (· + 1) hpu)
    exact hlen ▸ compDist_le_length G uid p
  have h2 : compDist G uid u ≤ compDist G uid v + 1 := by
    let p : G.Walk (compRoot G uid u) u := (hreq.symm ▸ pv).append (.cons huv.symm .nil)
    have hlen : p.length = compDist G uid v + 1 := by
      have hgen : ∀ (r : W) (hr : r = compRoot G uid u) (q : G.Walk r v),
          ((hr ▸ q).append (.cons huv.symm .nil)).length = q.length + 1 := by
        rintro _ rfl q; simp
      exact (hgen _ hreq.symm pv).trans (congrArg (· + 1) hpv)
    exact hlen ▸ compDist_le_length G uid p
  obtain ⟨c, hc⟩ := hbip
  have hne : compDist G uid u ≠ compDist G uid v := by
    intro heq
    have hcu := bipartite_walk_parity hc pu
    have hcv := bipartite_walk_parity hc pv
    rw [hpu] at hcu
    rw [hpv, ← hreq, ← heq] at hcv
    exact hc u v huv (hcu.trans hcv.symm)
  omega

/-- Every shortest walk from `compRoot G uid u` to `u` is a simple path (hence `NoBacktrack`). -/
theorem compDist_walk_isPath {W : Type*} [Fintype W] (G : SimpleGraph W) (uid : W → ℕ) {u : W}
    (p : G.Walk (compRoot G uid u) u) (hp : p.length = compDist G uid u) : p.IsPath := by
  classical
  rw [SimpleGraph.Walk.isPath_def]
  by_contra hnd
  rw [List.nodup_iff_injective_getElem] at hnd
  simp only [Function.Injective] at hnd
  push Not at hnd
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnd
  have hi_le : i.val ≤ p.length := by
    have := i.isLt; have := SimpleGraph.Walk.length_support p; omega
  have hj_le : j.val ≤ p.length := by
    have := j.isLt; have := SimpleGraph.Walk.length_support p; omega
  have hv_i : p.support[i.val]'i.isLt = p.getVert i.val := by
    have := SimpleGraph.Walk.getVert_eq_support_getElem? p hi_le
    rw [List.getElem?_eq_getElem i.isLt] at this; exact (Option.some.inj this).symm
  have hv_j : p.support[j.val]'j.isLt = p.getVert j.val := by
    have := SimpleGraph.Walk.getVert_eq_support_getElem? p hj_le
    rw [List.getElem?_eq_getElem j.isLt] at this; exact (Option.some.inj this).symm
  have hveq : p.getVert i.val = p.getVert j.val := hv_i.symm.trans (hij_eq.trans hv_j)
  have hlt_case : ∀ a b, a < b → b ≤ p.length → p.getVert a = p.getVert b → False := by
    intro a b hab hb heq
    obtain ⟨q1, _, hq1_len, _, _, _⟩ := walk_split_at p a (by omega)
    obtain ⟨_, q2, _, hq2_len, _, _⟩ := walk_split_at p b hb
    let q : G.Walk (compRoot G uid u) u := (heq ▸ q1).append q2
    have hq_len : q.length = a + (p.length - b) := by
      have hgen : ∀ (z : W) (hz : p.getVert a = z) (r1 : G.Walk (compRoot G uid u) (p.getVert a))
          (r2 : G.Walk z u), ((hz ▸ r1).append r2).length = r1.length + r2.length := by
        rintro _ rfl r1 r2; simp
      rw [hgen _ heq q1 q2, hq1_len, hq2_len]
    have hle := compDist_le_length G uid q
    omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
  · exact hlt_case i.val j.val hlt hj_le hveq
  · exact hlt_case j.val i.val hgt hi_le hveq.symm

/-- Lifting a walk from `maskGraph N hsymm` to the ambient graph `S` preserves length and
vertices. -/
theorem maskGraph_walk_to_ambient {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) {keep : W → ℕ → Bool} (hsymm : SymmEdgeMask N keep) :
    ∀ {u v : W} (p : (maskGraph N hsymm).Walk u v),
      ∃ q : S.Walk u v, q.length = p.length ∧ ∀ i ≤ p.length, q.getVert i = p.getVert i
  | _, _, .nil => ⟨.nil, rfl, fun _ _ ↦ rfl⟩
  | _, _, .cons h rest => by
    obtain ⟨q, hq, hv⟩ := maskGraph_walk_to_ambient N hsymm rest
    refine ⟨.cons h.1 q, congrArg (· + 1) hq, fun i hi ↦ ?_⟩
    cases i with
    | zero => rfl
    | succ j =>
      simp only [SimpleGraph.Walk.getVert_cons_succ]
      exact hv j (by simp only [SimpleGraph.Walk.length_cons] at hi; omega)

/-- In a degree-`≤ 2` graph, two equal-length shortest walks from the same root `r*` that share
their first step must end at the same vertex. -/
theorem deg2_shortest_walks_same_first_eq {W : Type*} [Fintype W]
    {S : SimpleGraph W} [S.LocallyFinite] (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2)
    {keep : W → ℕ → Bool} (hsymm : SymmEdgeMask N keep) {uid : W → ℕ}
    {v₁ v₂ : W} {r : W} (hr₁ : compRoot (maskGraph N hsymm) uid v₁ = r)
    (hr₂ : compRoot (maskGraph N hsymm) uid v₂ = r)
    (p₁ : (maskGraph N hsymm).Walk r v₁) (p₂ : (maskGraph N hsymm).Walk r v₂)
    (hp₁ : p₁.length = compDist (maskGraph N hsymm) uid v₁)
    (hp₂ : p₂.length = compDist (maskGraph N hsymm) uid v₂)
    (hlen : p₁.length = p₂.length) (hpos : 1 ≤ p₁.length)
    (hfirst : p₁.getVert 1 = p₂.getVert 1) : v₁ = v₂ := by
  have hpath₁ : p₁.IsPath := by
    subst hr₁; exact compDist_walk_isPath (maskGraph N hsymm) uid p₁ hp₁
  have hpath₂ : p₂.IsPath := by
    have hgen : ∀ (r' : W) (hr : r' = compRoot (maskGraph N hsymm) uid v₂)
        (q : (maskGraph N hsymm).Walk r' v₂),
        q.length = compDist (maskGraph N hsymm) uid v₂ → q.IsPath := by
      rintro _ rfl q hq; exact compDist_walk_isPath (maskGraph N hsymm) uid q hq
    exact hgen r hr₂.symm p₂ hp₂
  obtain ⟨q₁, hq₁_len, hq₁_v⟩ := maskGraph_walk_to_ambient N hsymm p₁
  obtain ⟨q₂, hq₂_len, hq₂_v⟩ := maskGraph_walk_to_ambient N hsymm p₂
  have hnb₁ : NoBacktrack q₁ := fun t ht ↦ by
    rw [hq₁_v t (by omega), hq₁_v (t + 2) (by omega)]
    exact noBacktrack_of_isPath hpath₁ t (by omega)
  have hnb₂ : NoBacktrack q₂ := fun t ht ↦ by
    rw [hq₂_v t (by omega), hq₂_v (t + 2) (by omega)]
    exact noBacktrack_of_isPath hpath₂ t (by omega)
  have hstep1 : q₁.getVert 1 = q₂.getVert 1 := by
    rw [hq₁_v 1 (by omega), hq₂_v 1 (by omega), hfirst]
  have hgv_eq : ∀ t ≤ q₁.length, q₁.getVert t = q₂.getVert t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      match t with
      | 0 => simp
      | 1 => exact hstep1
      | k + 2 =>
        have hk0 : q₁.getVert k = q₂.getVert k := ih k (by omega) (by omega)
        have hk1 : q₁.getVert (k + 1) = q₂.getVert (k + 1) := ih (k + 1) (by omega) (by omega)
        have hadj0 : S.Adj (q₁.getVert (k + 1)) (q₁.getVert k) :=
          (q₁.adj_getVert_succ (i := k) (by omega)).symm
        have hadj1 : S.Adj (q₁.getVert (k + 1)) (q₁.getVert (k + 2)) :=
          q₁.adj_getVert_succ (i := k + 1) (by omega)
        have hadj2 : S.Adj (q₁.getVert (k + 1)) (q₂.getVert (k + 2)) :=
          hk1 ▸ q₂.adj_getVert_succ (i := k + 1) (by omega)
        have hne1 : q₁.getVert (k + 2) ≠ q₁.getVert k := (hnb₁ k (by omega)).symm
        have hne2 : q₂.getVert (k + 2) ≠ q₁.getVert k := by
          rw [hk0]; exact (hnb₂ k (by omega)).symm
        by_contra hne12
        set w := q₁.getVert (k + 1)
        let p0 := N.port w ⟨q₁.getVert k, hadj0⟩
        let p1 := N.port w ⟨q₁.getVert (k + 2), hadj1⟩
        let p2 := N.port w ⟨q₂.getVert (k + 2), hadj2⟩
        have h01 : p0.val ≠ p1.val := fun hv ↦
          hne1 (congrArg Subtype.val ((N.port w).injective (Fin.ext hv))).symm
        have h02 : p0.val ≠ p2.val := fun hv ↦
          hne2 (congrArg Subtype.val ((N.port w).injective (Fin.ext hv))).symm
        have h12 : p1.val ≠ p2.val := fun hv ↦
          hne12 (congrArg Subtype.val ((N.port w).injective (Fin.ext hv)))
        have := p0.isLt; have := p1.isLt; have := p2.isLt; have := hdeg w; omega
  have hsame := hgv_eq q₁.length le_rfl
  rw [hq₁_len] at hsame
  rw [hq₁_v p₁.length le_rfl, hq₂_v p₁.length (by omega), SimpleGraph.Walk.getVert_length,
    hlen, SimpleGraph.Walk.getVert_length] at hsame
  exact hsame

/-! ### Stage-3 Static, Freeze, and Sub-Phase A (BFS) Invariants -/

theorem deg2Match_static {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (B D : ℕ) (x : W → Deg2MatchInput) (r : ℕ) (u : W) :
    ((deg2BoundedMatchingRaw B D).state N x r u).uid = (x u).uid ∧
    ((deg2BoundedMatchingRaw B D).state N x r u).wt = (x u).wt ∧
    ((deg2BoundedMatchingRaw B D).state N x r u).keep = (x u).keep := by
  induction r with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
    rw [PortProtocol.state_succ]
    have hrec : ∀ (s : Deg2MatchState) (f : Fin (S.degree u) → Fin (2 ^ (4 * B))),
        (s.uid = (x u).uid ∧ s.wt = (x u).wt ∧ s.keep = (x u).keep) →
        ((deg2BoundedMatchingRaw B D).recv r (S.degree u) s f).uid = (x u).uid ∧
        ((deg2BoundedMatchingRaw B D).recv r (S.degree u) s f).wt = (x u).wt ∧
        ((deg2BoundedMatchingRaw B D).recv r (S.degree u) s f).keep = (x u).keep := by
      intro s f hs
      dsimp only [deg2BoundedMatchingRaw]
      by_cases h1 : r < D
      · rw [ite_eq_left h1]; exact hs
      · rw [ite_eq_right h1]
        by_cases h2 : r = D
        · rw [ite_eq_left h2]; exact hs
        · rw [ite_eq_right h2]
          by_cases h3 : r < 2 * D + 1
          · rw [ite_eq_left h3]; exact hs
          · rw [ite_eq_right h3]
            by_cases h4 : r < 3 * D + 1
            · rw [ite_eq_left h4]
              cases s.parentPort with
              | none => exact hs
              | some i =>
                dsimp only
                by_cases hd : i.val < S.degree u
                · rw [dite_eq_left hd]
                  by_cases hk : s.keep i.val = true
                  · rw [ite_eq_left hk]
                    cases decodeMatchMsg B (f ⟨i.val, hd⟩) <;> exact hs
                  · rw [ite_eq_right hk]; exact hs
                · rw [dite_eq_right hd]; exact hs
            · rw [ite_eq_right h4]; exact hs
    exact hrec _ _ ih

theorem deg2Match_bfs_frozen_after {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (B D : ℕ) (x : W → Deg2MatchInput) (k : ℕ) (u : W) :
    ((deg2BoundedMatchingRaw B D).state N x (D + k) u).rootUid =
      ((deg2BoundedMatchingRaw B D).state N x D u).rootUid ∧
    ((deg2BoundedMatchingRaw B D).state N x (D + k) u).dist =
      ((deg2BoundedMatchingRaw B D).state N x D u).dist ∧
    ((deg2BoundedMatchingRaw B D).state N x (D + k) u).branch =
      ((deg2BoundedMatchingRaw B D).state N x D u).branch ∧
    ((deg2BoundedMatchingRaw B D).state N x (D + k) u).parentPort =
      ((deg2BoundedMatchingRaw B D).state N x D u).parentPort := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rw [← Nat.add_assoc, PortProtocol.state_succ]
    have hrec : ∀ (s s0 : Deg2MatchState) (f : Fin (S.degree u) → Fin (2 ^ (4 * B))),
        (s.rootUid = s0.rootUid ∧ s.dist = s0.dist ∧
         s.branch = s0.branch ∧ s.parentPort = s0.parentPort) →
        ((deg2BoundedMatchingRaw B D).recv (D + k) (S.degree u) s f).rootUid = s0.rootUid ∧
        ((deg2BoundedMatchingRaw B D).recv (D + k) (S.degree u) s f).dist = s0.dist ∧
        ((deg2BoundedMatchingRaw B D).recv (D + k) (S.degree u) s f).branch = s0.branch ∧
        ((deg2BoundedMatchingRaw B D).recv (D + k) (S.degree u) s f).parentPort =
          s0.parentPort := by
      intro s s0 f hs
      dsimp only [deg2BoundedMatchingRaw]
      rw [ite_eq_right (by omega : ¬ D + k < D)]
      by_cases h2 : D + k = D
      · rw [ite_eq_left h2]; exact hs
      · rw [ite_eq_right h2]
        by_cases h3 : D + k < 2 * D + 1
        · rw [ite_eq_left h3]; exact hs
        · rw [ite_eq_right h3]
          by_cases h4 : D + k < 3 * D + 1
          · rw [ite_eq_left h4]
            cases hpp : s.parentPort with
            | none => exact hs
            | some i =>
              rw [hpp] at hs
              dsimp only
              by_cases hd : i.val < S.degree u
              · rw [dite_eq_left hd]
                by_cases hk : s.keep i.val = true
                · rw [ite_eq_left hk]
                  cases decodeMatchMsg B (f ⟨i.val, hd⟩) <;> simpa [hpp] using hs
                · rw [ite_eq_right hk]; simpa [hpp] using hs
              · rw [dite_eq_right hd]; simpa [hpp] using hs
          · rw [ite_eq_right h4]; exact hs
    exact hrec _ _ _ ih

theorem deg2Match_col_frozen_after {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (B D : ℕ) (x : W → Deg2MatchInput) (k : ℕ) (u : W) :
    ((deg2BoundedMatchingRaw B D).state N x (D + 1 + k) u).edgeCol =
      ((deg2BoundedMatchingRaw B D).state N x (D + 1) u).edgeCol ∧
    ((deg2BoundedMatchingRaw B D).state N x (D + 1 + k) u).ownFalse =
      ((deg2BoundedMatchingRaw B D).state N x (D + 1) u).ownFalse ∧
    ((deg2BoundedMatchingRaw B D).state N x (D + 1 + k) u).ownTrue =
      ((deg2BoundedMatchingRaw B D).state N x (D + 1) u).ownTrue := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rw [← Nat.add_assoc, PortProtocol.state_succ]
    have hrec : ∀ (s s0 : Deg2MatchState) (f : Fin (S.degree u) → Fin (2 ^ (4 * B))),
        (s.edgeCol = s0.edgeCol ∧ s.ownFalse = s0.ownFalse ∧ s.ownTrue = s0.ownTrue) →
        ((deg2BoundedMatchingRaw B D).recv (D + 1 + k) (S.degree u) s f).edgeCol = s0.edgeCol ∧
        ((deg2BoundedMatchingRaw B D).recv (D + 1 + k) (S.degree u) s f).ownFalse = s0.ownFalse ∧
        ((deg2BoundedMatchingRaw B D).recv (D + 1 + k) (S.degree u) s f).ownTrue = s0.ownTrue := by
      intro s s0 f hs
      dsimp only [deg2BoundedMatchingRaw]
      rw [ite_eq_right (by omega : ¬ D + 1 + k < D), ite_eq_right (by omega : D + 1 + k ≠ D)]
      by_cases h3 : D + 1 + k < 2 * D + 1
      · rw [ite_eq_left h3]; exact hs
      · rw [ite_eq_right h3]
        by_cases h4 : D + 1 + k < 3 * D + 1
        · rw [ite_eq_left h4]
          cases s.parentPort with
          | none => exact hs
          | some i =>
            dsimp only
            by_cases hd : i.val < S.degree u
            · rw [dite_eq_left hd]
              by_cases hk : s.keep i.val = true
              · rw [ite_eq_left hk]
                cases decodeMatchMsg B (f ⟨i.val, hd⟩) <;> exact hs
              · rw [ite_eq_right hk]; exact hs
            · rw [dite_eq_right hd]; exact hs
        · rw [ite_eq_right h4]; exact hs
    exact hrec _ _ _ ih

/-- Sub-phase A correctness: after `D` rounds of `deg2BoundedMatchingRaw`, every vertex knows its
component minimum UID, its exact BFS distance from `compRoot`, its `parentPort`, and its
root-branch bit. -/
theorem deg2Match_bfs_phase {W : Type*} [Fintype W]
    {S : SimpleGraph W} [S.LocallyFinite] (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2)
    {B D : ℕ} (hB : 3 ≤ B) (hDB : D < 2 ^ B)
    {uid : W → ℕ} (huid_inj : Function.Injective uid) (huid_lt : ∀ w, uid w < 2 ^ B)
    (wt : W → ℕ → ℕ) {keep : W → ℕ → Bool} (hsymm : SymmEdgeMask N keep)
    (hdiam : ∀ u v, (maskGraph N hsymm).Reachable u v →
      ∃ p : (maskGraph N hsymm).Walk u v, p.length < D) :
    let x : W → Deg2MatchInput := fun u ↦ { uid := uid u, wt := wt u, keep := keep u }
    let st := (deg2BoundedMatchingRaw B D).state N x
    let S' := maskGraph N hsymm
    ∀ u : W,
      (st D u).rootUid = uid (compRoot S' uid u) ∧
      (st D u).dist = compDist S' uid u ∧
      (compDist S' uid u = 0 → (st D u).parentPort = none) ∧
      (0 < compDist S' uid u →
        ∃ (i : Fin 2) (hi : i.val < S.degree u),
          (st D u).parentPort = some i ∧ keep u i.val = true ∧
          let nb := (N.port u).symm ⟨i.val, hi⟩
          let q_p := N.port nb.1 ⟨u, nb.2.symm⟩
          compDist S' uid nb.1 + 1 = compDist S' uid u ∧
          (st D u).branch =
            (if compDist S' uid nb.1 = 0 then q_p.val == 1 else (st D nb.1).branch)) := by
  intro x st S'
  have hkeep_eq : ∀ r u, (st r u).keep = keep u := fun r u ↦ (deg2Match_static N B D x r u).2.2
  have hbfs_step : ∀ r < D, ∀ u,
      st (r + 1) u = matchBfsUpdate (st r u)
        (if h0 : 0 < S.degree u then
          if keep u 0 then
            let w := (N.port u).symm ⟨0, h0⟩
            let q := N.port w.1 ⟨u, w.2.symm⟩
            match decodeMatchMsg B (deg2MatchRawSend B D r (S.degree w.1) (st r w.1) q) with
            | .bfsMsg ru d b => some (ru, d, b) | _ => none
          else none
        else none)
        (if h1 : 1 < S.degree u then
          if keep u 1 then
            let w := (N.port u).symm ⟨1, h1⟩
            let q := N.port w.1 ⟨u, w.2.symm⟩
            match decodeMatchMsg B (deg2MatchRawSend B D r (S.degree w.1) (st r w.1) q) with
            | .bfsMsg ru d b => some (ru, d, b) | _ => none
          else none
        else none) := by
    intro r hr u
    dsimp only [st]
    rw [PortProtocol.state_succ]
    have hrec : ∀ (s : Deg2MatchState) (f : Fin (S.degree u) → Fin (2 ^ (4 * B))),
        s.keep = keep u →
        (deg2BoundedMatchingRaw B D).recv r (S.degree u) s f =
          matchBfsUpdate s
            (if h0 : 0 < S.degree u then
              if keep u 0 then
                match decodeMatchMsg B (f ⟨0, h0⟩) with
                | .bfsMsg ru d b => some (ru, d, b) | _ => none
              else none
            else none)
            (if h1 : 1 < S.degree u then
              if keep u 1 then
                match decodeMatchMsg B (f ⟨1, h1⟩) with
                | .bfsMsg ru d b => some (ru, d, b) | _ => none
              else none
            else none) := by
      intro s f hk; dsimp only [deg2BoundedMatchingRaw]; rw [ite_eq_left hr, hk]; rfl
    exact hrec _ _ (hkeep_eq r u)
  have hinv : ∀ t ≤ D,
      (∀ u, ∃ w, uid w = (st t u).rootUid ∧ (st t u).dist ≤ t ∧
        ∃ p : S'.Walk w u, p.length = (st t u).dist) ∧
      (∀ u, compDist S' uid u ≤ t →
        (st t u).rootUid = uid (compRoot S' uid u) ∧
        (st t u).dist = compDist S' uid u ∧
        (compDist S' uid u = 0 → (st t u).parentPort = none) ∧
        (0 < compDist S' uid u →
          ∃ (i : Fin 2) (hi : i.val < S.degree u),
            (st t u).parentPort = some i ∧ keep u i.val = true ∧
            let nb := (N.port u).symm ⟨i.val, hi⟩
            let q_p := N.port nb.1 ⟨u, nb.2.symm⟩
            compDist S' uid nb.1 + 1 = compDist S' uid u ∧
            (st t u).branch =
              (if compDist S' uid nb.1 = 0 then q_p.val == 1 else (st t nb.1).branch))) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun u ↦ ⟨u, rfl, le_rfl, .nil, rfl⟩, fun u h0 ↦ ?_⟩
      have hd0 : compDist S' uid u = 0 := by omega
      have hru : u = compRoot S' uid u := (compDist_eq_zero_iff S' uid u).1 hd0
      exact ⟨congrArg uid hru, hd0.symm, fun _ ↦ rfl, fun hpos ↦ by omega⟩
    | succ t ih =>
      intro htD
      obtain ⟨ih_wit, ih_opt⟩ := ih (by omega)
      have hinc_decode : ∀ u (i : Fin 2) (hi : i.val < S.degree u),
          keep u i.val = true →
          let w := (N.port u).symm ⟨i.val, hi⟩
          let q := N.port w.1 ⟨u, w.2.symm⟩
          (match decodeMatchMsg B (deg2MatchRawSend B D t (S.degree w.1) (st t w.1) q) with
            | .bfsMsg ru d b => some (ru, d, b) | _ => none) =
            some ((st t w.1).rootUid, (st t w.1).dist,
              if (st t w.1).dist = 0 then q.val == 1 else (st t w.1).branch) := by
        intro u i hi hku w q
        have hkw : keep w.1 q.val = true := hsymm u ⟨i.val, hi⟩ hku
        obtain ⟨z, hz_uid, hz_d, _⟩ := ih_wit w.1
        dsimp only [deg2MatchRawSend]
        rw [hkeep_eq t w.1, ite_eq_left hkw, ite_eq_left (by omega : t < D),
          decodeMatchMsg_bfs hB (hz_uid ▸ huid_lt z) (by omega : (st t w.1).dist < 2 ^ B)]
      have hnb_ge : ∀ u (i : Fin 2) (hi : i.val < S.degree u),
          keep u i.val = true →
          let w := (N.port u).symm ⟨i.val, hi⟩
          uid (compRoot S' uid u) ≤ (st t w.1).rootUid ∧
          ((st t w.1).rootUid = uid (compRoot S' uid u) →
            compDist S' uid u ≤ (st t w.1).dist + 1) := by
        intro u i hi hku w
        have hadj : S'.Adj u w.1 :=
          ⟨w.2, by dsimp only [w]; rw [(N.port u).apply_symm_apply]; exact hku⟩
        obtain ⟨z, hz_uid, _, pz, hpz⟩ := ih_wit w.1
        refine ⟨?_, ?_⟩
        · rw [← hz_uid]
          exact compRoot_le S' uid (hadj.reachable.trans pz.reverse.reachable)
        · intro hru
          have hzr : z = compRoot S' uid u := huid_inj (hz_uid.trans hru)
          let p : S'.Walk (compRoot S' uid u) u := (hzr ▸ pz).append (.cons hadj.symm .nil)
          have hlen : p.length = (st t w.1).dist + 1 := by
            have hgen : ∀ (a : W) (ha : a = compRoot S' uid u) (q : S'.Walk a w.1),
                ((ha ▸ q).append (.cons hadj.symm .nil)).length = q.length + 1 := by
              rintro _ rfl q; simp
            exact (hgen z hzr pz).trans (congrArg (· + 1) hpz)
          exact hlen ▸ compDist_le_length S' uid p
      have hfreeze : ∀ u, compDist S' uid u ≤ t → st (t + 1) u = st t u := by
        intro u hdu
        obtain ⟨hru, hdu_eq, _, _⟩ := ih_opt u hdu
        rw [hbfs_step t (by omega) u]
        have hno : ∀ (idx : Fin 2),
            bfsRelax idx
              (if hi : idx.val < S.degree u then
                if keep u idx.val then
                  let w := (N.port u).symm ⟨idx.val, hi⟩
                  let q := N.port w.1 ⟨u, w.2.symm⟩
                  match decodeMatchMsg B (deg2MatchRawSend B D t (S.degree w.1) (st t w.1) q) with
                  | .bfsMsg ru d b => some (ru, d, b) | _ => none
                else none
              else none)
              ((st t u).rootUid, (st t u).dist, (st t u).branch, (st t u).parentPort) =
              ((st t u).rootUid, (st t u).dist, (st t u).branch, (st t u).parentPort) := by
          intro idx
          by_cases hi : idx.val < S.degree u
          · rw [dite_eq_left hi]
            by_cases hk : keep u idx.val = true
            · rw [ite_eq_left hk, hinc_decode u idx hi hk]
              dsimp only [bfsRelax]
              obtain ⟨hge1, hge2⟩ := hnb_ge u idx hi hk
              have hlf : lexLt (st t ((N.port u).symm ⟨idx.val, hi⟩).1).rootUid
                  ((st t ((N.port u).symm ⟨idx.val, hi⟩).1).dist + 1)
                  (st t u).rootUid (st t u).dist = false := by
                dsimp only [lexLt]; rw [decide_eq_false_iff_not, hru, hdu_eq]
                rintro (hlt | ⟨heq, hlt⟩)
                · omega
                · have := hge2 heq; omega
              rw [ite_eq_right (by rw [hlf]; decide)]
            · rw [ite_eq_right hk]; rfl
          · rw [dite_eq_right hi]; rfl
        dsimp only [matchBfsUpdate]
        rw [hno ⟨0, by omega⟩, hno ⟨1, by omega⟩]
      have hrel_wit : ∀ u (idx : Fin 2) (c : ℕ × ℕ × Bool × Option (Fin 2)),
          (∃ w, uid w = c.1 ∧ c.2.1 ≤ t + 1 ∧ ∃ p : S'.Walk w u, p.length = c.2.1) →
          let inc := if hi : idx.val < S.degree u then
            if keep u idx.val then
              let w := (N.port u).symm ⟨idx.val, hi⟩
              let q := N.port w.1 ⟨u, w.2.symm⟩
              match decodeMatchMsg B (deg2MatchRawSend B D t (S.degree w.1) (st t w.1) q) with
              | .bfsMsg ru d b => some (ru, d, b) | _ => none
            else none
          else none
          let c' := bfsRelax idx inc c
          ∃ w, uid w = c'.1 ∧ c'.2.1 ≤ t + 1 ∧ ∃ p : S'.Walk w u, p.length = c'.2.1 := by
        intro u idx c hc inc c'
        dsimp only [c', inc]
        by_cases hi : idx.val < S.degree u
        · rw [dite_eq_left hi]
          by_cases hk : keep u idx.val = true
          · rw [ite_eq_left hk, hinc_decode u idx hi hk]
            dsimp only [bfsRelax]
            by_cases hlt : lexLt (st t ((N.port u).symm ⟨idx.val, hi⟩).1).rootUid
                ((st t ((N.port u).symm ⟨idx.val, hi⟩).1).dist + 1) c.1 c.2.1 = true
            · rw [ite_eq_left hlt]; dsimp only
              have hadj : S'.Adj ((N.port u).symm ⟨idx.val, hi⟩).1 u :=
                ⟨((N.port u).symm ⟨idx.val, hi⟩).2.symm, hsymm u ⟨idx.val, hi⟩ hk⟩
              obtain ⟨z, hz_uid, hz_d, pz, hpz⟩ := ih_wit ((N.port u).symm ⟨idx.val, hi⟩).1
              exact ⟨z, hz_uid, by omega, pz.append (.cons hadj .nil), by simp [hpz]⟩
            · rw [ite_eq_right hlt]; exact hc
          · rw [ite_eq_right hk]; exact hc
        · rw [dite_eq_right hi]; exact hc
      refine ⟨fun u ↦ ?_, fun u hdu ↦ ?_⟩
      · rw [hbfs_step t (by omega) u]
        obtain ⟨z, hz_uid, hz_d, pz, hpz⟩ := ih_wit u
        have h0 : ∃ w, uid w = (st t u).rootUid ∧ (st t u).dist ≤ t + 1 ∧
            ∃ p : S'.Walk w u, p.length = (st t u).dist := ⟨z, hz_uid, by omega, pz, hpz⟩
        exact hrel_wit u ⟨1, by omega⟩ _ (hrel_wit u ⟨0, by omega⟩ _ h0)
      · by_cases hle : compDist S' uid u ≤ t
        · rw [hfreeze u hle]
          obtain ⟨h1, h2, h3, h4⟩ := ih_opt u hle
          refine ⟨h1, h2, h3, fun hpos ↦ ?_⟩
          obtain ⟨i, hi, hp, hk, hdn, hb⟩ := h4 hpos
          refine ⟨i, hi, hp, hk, hdn, ?_⟩
          rw [hfreeze ((N.port u).symm ⟨i.val, hi⟩).1 (by omega)]
          exact hb
        · have hdeq : compDist S' uid u = t + 1 := by omega
          have hst_gt : uid (compRoot S' uid u) < (st t u).rootUid := by
            obtain ⟨z, hz_uid, hz_d, pz, hpz⟩ := ih_wit u
            have hge : uid (compRoot S' uid u) ≤ uid z :=
              compRoot_le S' uid pz.reverse.reachable
            by_contra hnot
            have heq : uid z = uid (compRoot S' uid u) := by omega
            have hzr : z = compRoot S' uid u := huid_inj heq
            have hlen_z : (hzr ▸ pz).length = (st t u).dist := by
              have hgen : ∀ (a : W) (ha : a = compRoot S' uid u) (q : S'.Walk a u),
                  (ha ▸ q).length = q.length := by rintro _ rfl _; rfl
              exact (hgen z hzr pz).trans hpz
            have hle_d : compDist S' uid u ≤ (st t u).dist :=
              hlen_z ▸ compDist_le_length S' uid (hzr ▸ pz)
            omega
          obtain ⟨p_min, hp_min⟩ := compDist_exists_walk S' uid u
          set v_wit := p_min.getVert t
          obtain ⟨p_pre, _, hpre_len, _, _, _⟩ := walk_split_at p_min t (by omega)
          have hadj_vu : S'.Adj v_wit u := by
            have := p_min.adj_getVert_succ (i := t) (by omega)
            rwa [show t + 1 = p_min.length by omega, SimpleGraph.Walk.getVert_length] at this
          have hreq_v : compRoot S' uid v_wit = compRoot S' uid u :=
            compRoot_eq_of_reachable S' huid_inj hadj_vu.reachable
          have hdv : compDist S' uid v_wit = t := by
            have hle_v : compDist S' uid v_wit ≤ t := by
              have hgen : ∀ (r : W), r = compRoot S' uid u →
                  ∃ q : S'.Walk r v_wit, q.length = t := by
                rintro _ rfl; exact ⟨p_pre, hpre_len⟩
              obtain ⟨q, hq⟩ := hgen (compRoot S' uid v_wit) hreq_v
              exact hq ▸ compDist_le_length S' uid q
            have hge_v : compDist S' uid u ≤ compDist S' uid v_wit + 1 := by
              obtain ⟨pv, hpv⟩ := compDist_exists_walk S' uid v_wit
              let q : S'.Walk (compRoot S' uid u) u := (hreq_v ▸ pv).append (.cons hadj_vu .nil)
              have hq_len : q.length = compDist S' uid v_wit + 1 := by
                have hgen : ∀ (r : W) (hr : r = compRoot S' uid u) (w' : S'.Walk r v_wit),
                    ((hr ▸ w').append (.cons hadj_vu .nil)).length = w'.length + 1 := by
                  rintro _ rfl w'; simp
                exact (hgen _ hreq_v pv).trans (congrArg (· + 1) hpv)
              exact hq_len ▸ compDist_le_length S' uid q
            omega
          let p_wit : Fin (S.degree u) := N.port u ⟨v_wit, hadj_vu.1.symm⟩
          have hpw_lt : p_wit.val < 2 := lt_of_lt_of_le p_wit.isLt (hdeg u)
          have hpw_keep : keep u p_wit.val = true := hadj_vu.symm.2
          let slot (idx : Fin 2) : Option (ℕ × ℕ × Bool) :=
            if hi : idx.val < S.degree u then
              if keep u idx.val then
                let w := (N.port u).symm ⟨idx.val, hi⟩
                let q := N.port w.1 ⟨u, w.2.symm⟩
                match decodeMatchMsg B (deg2MatchRawSend B D t (S.degree w.1) (st t w.1) q) with
                | .bfsMsg ru d b => some (ru, d, b) | _ => none
              else none
            else none
          have hslot_good : ∀ idx : Fin 2, ∀ ru d b, slot idx = some (ru, d, b) →
              uid (compRoot S' uid u) ≤ ru ∧
              (ru = uid (compRoot S' uid u) → t ≤ d) ∧
              (ru = uid (compRoot S' uid u) ∧ d = t →
                ∃ hi : idx.val < S.degree u, keep u idx.val = true ∧
                  let nb := (N.port u).symm ⟨idx.val, hi⟩
                  let q_p := N.port nb.1 ⟨u, nb.2.symm⟩
                  compDist S' uid nb.1 = t ∧
                  b = (if compDist S' uid nb.1 = 0 then q_p.val == 1
                       else (st (t + 1) nb.1).branch)) := by
            intro idx ru d b hsl
            dsimp only [slot] at hsl
            split_ifs at hsl with hi hk
            rw [hinc_decode u idx hi hk] at hsl
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsl)
            set nb := (N.port u).symm ⟨idx.val, hi⟩
            obtain ⟨hge1, hge2⟩ := hnb_ge u idx hi hk
            refine ⟨hge1, fun hru ↦ ?_, ?_⟩
            · have hle_u : compDist S' uid u ≤ (st t nb.1).dist + 1 := hge2 hru
              omega
            rintro ⟨hru, hdt⟩
            have hadj_nb : S'.Adj u nb.1 :=
              ⟨nb.2, by dsimp only [nb]; rw [(N.port u).apply_symm_apply]; exact hk⟩
            have hreq_nb : compRoot S' uid nb.1 = compRoot S' uid u :=
              compRoot_eq_of_reachable S' huid_inj hadj_nb.reachable.symm
            obtain ⟨z, hz_uid, _, pz, hpz⟩ := ih_wit nb.1
            have hzr : z = compRoot S' uid nb.1 :=
              huid_inj (hz_uid.trans (hru.trans (congrArg uid hreq_nb.symm)))
            have hd_nb_le : compDist S' uid nb.1 ≤ t := by
              have hlen_z : (hzr ▸ pz).length = t := by
                have hgen : ∀ (a : W) (ha : a = compRoot S' uid nb.1) (q : S'.Walk a nb.1),
                    (ha ▸ q).length = q.length := by rintro _ rfl _; rfl
                exact (hgen z hzr pz).trans (hpz.trans hdt)
              exact hlen_z ▸ compDist_le_length S' uid (hzr ▸ pz)
            have hd_nb_ge : t ≤ compDist S' uid nb.1 := by
              obtain ⟨pnb, hpnb⟩ := compDist_exists_walk S' uid nb.1
              let q : S'.Walk (compRoot S' uid u) u :=
                (hreq_nb ▸ pnb).append (.cons hadj_nb.symm .nil)
              have hq_len : q.length = compDist S' uid nb.1 + 1 := by
                have hgen : ∀ (r : W) (hr : r = compRoot S' uid u) (w' : S'.Walk r nb.1),
                    ((hr ▸ w').append (.cons hadj_nb.symm .nil)).length = w'.length + 1 := by
                  rintro _ rfl w'; simp
                exact (hgen _ hreq_nb pnb).trans (congrArg (· + 1) hpnb)
              have := compDist_le_length S' uid q; omega
            have hd_nb_eq : compDist S' uid nb.1 = t := by omega
            refine ⟨hi, hk, hd_nb_eq, ?_⟩
            rw [hdt, hd_nb_eq, hfreeze nb.1 (by omega)]
          have hex_opt_slot :
              ∃ idx : Fin 2, ∃ b, slot idx = some (uid (compRoot S' uid u), t, b) := by
            refine ⟨⟨p_wit.val, hpw_lt⟩,
              if (st t v_wit).dist = 0 then (N.port v_wit ⟨u, hadj_vu.1⟩).val == 1
              else (st t v_wit).branch, ?_⟩
            dsimp only [slot]
            rw [dite_eq_left p_wit.isLt, ite_eq_left hpw_keep,
              hinc_decode u ⟨p_wit.val, hpw_lt⟩ p_wit.isLt hpw_keep]
            have hgen : ∀ (z : S.neighborSet u), z = ⟨v_wit, hadj_vu.1.symm⟩ →
                some ((st t z.1).rootUid, (st t z.1).dist,
                  if (st t z.1).dist = 0 then (N.port z.1 ⟨u, z.2.symm⟩).val == 1
                  else (st t z.1).branch) =
                some (uid (compRoot S' uid u), t,
                  if (st t v_wit).dist = 0 then (N.port v_wit ⟨u, hadj_vu.1⟩).val == 1
                  else (st t v_wit).branch) := by
              rintro _ rfl
              obtain ⟨h1, h2, _, _⟩ := ih_opt v_wit (by omega)
              rw [h1, hreq_v, h2, hdv]
            have hsub : (N.port u).symm ⟨p_wit.val, p_wit.isLt⟩ = ⟨v_wit, hadj_vu.1.symm⟩ := by
              have heta : (⟨p_wit.val, p_wit.isLt⟩ : Fin (S.degree u)) = p_wit := Fin.ext rfl
              rw [heta]; exact (N.port u).symm_apply_apply _
            exact hgen _ hsub
          have hst_upd : st (t + 1) u =
              matchBfsUpdate (st t u) (slot ⟨0, by omega⟩) (slot ⟨1, by omega⟩) :=
            hbfs_step t (by omega) u
          rw [hst_upd]
          have hlex_best : ∀ ru d, uid (compRoot S' uid u) ≤ ru →
              (ru = uid (compRoot S' uid u) → t ≤ d) →
              lexLt ru (d + 1) (uid (compRoot S' uid u)) (t + 1) = false := by
            intro ru d h1 h2; dsimp only [lexLt]; rw [decide_eq_false_iff_not]
            rintro (hlt | ⟨rfl, hlt⟩)
            · omega
            · have := h2 rfl; omega
          have hlex_imp : lexLt (uid (compRoot S' uid u)) (t + 1) (st t u).rootUid (st t u).dist =
              true := by
            dsimp only [lexLt]; rw [decide_eq_true_eq]; exact Or.inl hst_gt
          cases hs0 : slot ⟨0, by omega⟩ with
          | none =>
            obtain ⟨idx, b, hidx⟩ := hex_opt_slot
            have hidx1 : idx = ⟨1, by omega⟩ := by
              apply Fin.ext
              have hlt2 := idx.isLt
              by_contra hne
              dsimp only at hne
              have : idx = ⟨0, by omega⟩ := Fin.ext (show idx.val = 0 by omega)
              rw [this, hs0] at hidx; cases hidx
            subst hidx1
            obtain ⟨hi, hk, hdnb, hbr⟩ := (hslot_good ⟨1, by omega⟩ _ _ _ hidx).2.2 ⟨rfl, rfl⟩
            dsimp only [matchBfsUpdate, bfsRelax]
            rw [hidx]; dsimp only [bfsRelax]; rw [ite_eq_left hlex_imp]
            exact ⟨rfl, hdeq.symm, fun h0 ↦ by omega, fun _ ↦
              ⟨⟨1, by omega⟩, hi, rfl, hk, by omega, hbr⟩⟩
          | some x0 =>
            rcases x0 with ⟨r0, d0, b0⟩
            obtain ⟨hr0_ge, hd0_ge, h0_opt⟩ := hslot_good ⟨0, by omega⟩ r0 d0 b0 hs0
            by_cases h0_eq : r0 = uid (compRoot S' uid u) ∧ d0 = t
            · obtain ⟨rfl, rfl⟩ := h0_eq
              obtain ⟨hi, hk, hdnb, hbr⟩ := h0_opt ⟨rfl, rfl⟩
              dsimp only [matchBfsUpdate, bfsRelax]
              rw [ite_eq_left hlex_imp]
              cases hs1 : slot ⟨1, by omega⟩ with
              | none =>
                exact ⟨rfl, hdeq.symm, fun h0 ↦ by omega, fun _ ↦
                  ⟨⟨0, by omega⟩, hi, rfl, hk, by omega, hbr⟩⟩
              | some x1 =>
                rcases x1 with ⟨r1, d1, b1⟩
                obtain ⟨hr1_ge, hd1_ge, _⟩ := hslot_good ⟨1, by omega⟩ r1 d1 b1 hs1
                dsimp only [bfsRelax]
                rw [ite_eq_right (by rw [hlex_best r1 d1 hr1_ge hd1_ge]; decide)]
                exact ⟨rfl, hdeq.symm, fun h0 ↦ by omega, fun _ ↦
                  ⟨⟨0, by omega⟩, hi, rfl, hk, by omega, hbr⟩⟩
            · obtain ⟨idx, b, hidx⟩ := hex_opt_slot
              have hidx1 : idx = ⟨1, by omega⟩ := by
                apply Fin.ext
                have hlt2 := idx.isLt
                by_contra hne
                dsimp only at hne
                have : idx = ⟨0, by omega⟩ := Fin.ext (show idx.val = 0 by omega)
                rw [this, hs0] at hidx
                obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Option.some.inj hidx)
                exact h0_eq ⟨rfl, rfl⟩
              subst hidx1
              obtain ⟨hi, hk, hdnb, hbr⟩ := (hslot_good ⟨1, by omega⟩ _ _ _ hidx).2.2 ⟨rfl, rfl⟩
              have hlex01 : lexLt (uid (compRoot S' uid u)) (t + 1) r0 (d0 + 1) = true := by
                dsimp only [lexLt]; rw [decide_eq_true_eq]
                by_cases hreq0 : r0 = uid (compRoot S' uid u)
                · have := hd0_ge hreq0; exact Or.inr ⟨hreq0.symm, by omega⟩
                · exact Or.inl (by omega)
              dsimp only [matchBfsUpdate, bfsRelax]
              rw [hidx]
              by_cases hl0 : lexLt r0 (d0 + 1) (st t u).rootUid (st t u).dist = true
              · rw [ite_eq_left hl0]; dsimp only [bfsRelax]; rw [ite_eq_left hlex01]
                exact ⟨rfl, hdeq.symm, fun h0 ↦ by omega, fun _ ↦
                  ⟨⟨1, by omega⟩, hi, rfl, hk, by omega, hbr⟩⟩
              · rw [ite_eq_right hl0]; dsimp only [bfsRelax]; rw [ite_eq_left hlex_imp]
                exact ⟨rfl, hdeq.symm, fun h0 ↦ by omega, fun _ ↦
                  ⟨⟨1, by omega⟩, hi, rfl, hk, by omega, hbr⟩⟩
  intro u
  have hd_lt : compDist S' uid u < D := compDist_lt_of_diam S' uid hdiam u
  exact (hinv D le_rfl).2 u (le_of_lt hd_lt)

end Papers.arxiv_2011_10014
