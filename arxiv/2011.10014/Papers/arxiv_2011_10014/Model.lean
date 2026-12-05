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

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.SampleEach
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import PaperLib.Combinatorics.SimpleGraph.KonigEgervary

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# CONGEST Communication Model, Matching/Vertex-Cover Preliminaries, and Clustering Definitions

Formalizes Section 2 ("Model and Definitions") of Salwa Faour and Fabian Kuhn,
*Approximate Bipartite Vertex Cover in the CONGEST Model* (`arXiv:2011.10014`).

## Main definitions

* `Papers.arxiv_2011_10014.CongestProtocol`: deterministic synchronous `B`-bit `CONGEST`
  protocol built directly on `Cslib.Distributed.LocalGraph.PortProtocol` with message alphabet
  `Fin (2 ^ B)`.
* `Papers.arxiv_2011_10014.RandPortProtocol`, `RandCongestProtocol`: randomized synchronous
  port-numbered / `B`-bit `CONGEST` protocol with independent per-node local randomness via
  `Cslib.ProbComp.sampleEach`.
* `Papers.arxiv_2011_10014.ValidIDs`: unique `O(log n)`-bit node identifiers.
* `Papers.arxiv_2011_10014.optMVC`, `IsApproxMVC`, `IsMaximalMatching`, `IsApproxMatching`,
  `HasNoShortAugmentingPath`: minimum vertex cover, approximation, matching, and short
  augmenting path predicates on Mathlib's `SimpleGraph`.
* `Papers.arxiv_2011_10014.IsLambdaDense`, `IsHopSeparated`, `RoutingTree`,
  `RoutableClustering`: low-diameter graph clustering definitions from Section 2.

## Main results

* Combinator laws (`portSeq_run`, `encodeMsg_run`, `widenCongest_run`, `eval_seq_run`,
  `eval_ofDet_run`) preserving message bandwidth `B`.
* `exists_matching_card_eq_optMVC_of_isBipartite`: König's theorem interface connecting `optMVC`
  and maximum matchings via `PaperLib.Combinatorics.SimpleGraph.KonigEgervary`.
* `diam_le_two_mul_optMVC`: for any finite connected graph `G`, `G.diam ≤ 2 * optMVC G`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Deterministic CONGEST Protocols and Combinators -/

/-- A deterministic synchronous `CONGEST` protocol with `B`-bit messages per edge per round,
defined directly as a `Cslib.Distributed.LocalGraph.PortProtocol` with message alphabet
`Fin (2 ^ B)`. -/
abbrev CongestProtocol (B : ℕ) (I S O : Type*) :=
  PortProtocol I S (Fin (2 ^ B)) O

/-- Unique `O(log n)`-bit node identifiers bounded by `(n + 2) ^ c_id`. -/
@[expose] def ValidIDs {V : Type*} [Fintype V] (c_id : ℕ) (uid : V → ℕ) : Prop :=
  Function.Injective uid ∧ ∀ u : V, uid u < (Fintype.card V + 2) ^ c_id

/-- Lift a `PortProtocol` with structured message type `M` to a `B`-bit `CongestProtocol` via
a round-trip encoding `(enc, dec)`. -/
@[expose] def encodeMsg {B : ℕ} {I S M O : Type*}
    (enc : M → Fin (2 ^ B)) (dec : Fin (2 ^ B) → M)
    (P : PortProtocol I S M O) : CongestProtocol B I S O where
  init := P.init
  send r d s p := enc (P.send r d s p)
  recv r d s incoming := P.recv r d s (dec ∘ incoming)
  output := P.output

/-- Round-trip message encoding preserves round-by-round states identically. -/
theorem encodeMsg_state {V I S M O : Type*} {B : ℕ} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (enc : M → Fin (2 ^ B)) (dec : Fin (2 ^ B) → M)
    (hinv : Function.LeftInverse dec enc) (P : PortProtocol I S M O)
    (x : V → I) (r : ℕ) (u : V) :
    (encodeMsg enc dec P).state N x r u = P.state N x r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    change P.recv r (G.degree u) ((encodeMsg enc dec P).state N x r u)
      (fun i ↦ dec (enc (P.send r (G.degree ((N.port u).symm i).1)
        ((encodeMsg enc dec P).state N x r ((N.port u).symm i).1)
        (N.port ((N.port u).symm i).1 ⟨u, ((N.port u).symm i).2.symm⟩)))) = _
    rw [ih u]
    congr 1
    funext i
    rw [ih ((N.port u).symm i).1, hinv]

/-- Round-trip message encoding preserves outputs identically. -/
theorem encodeMsg_run {V I S M O : Type*} {B : ℕ} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (enc : M → Fin (2 ^ B)) (dec : Fin (2 ^ B) → M)
    (hinv : Function.LeftInverse dec enc) (P : PortProtocol I S M O)
    (x : V → I) (r : ℕ) (u : V) :
    (encodeMsg enc dec P).run N x r u = P.run N x r u := by
  rw [PortProtocol.run, PortProtocol.run, encodeMsg_state N enc dec hinv]
  rfl

/-- Widen the message bandwidth of a `CongestProtocol` from `B₁` bits to `B₂` bits (`B₁ ≤ B₂`). -/
@[expose] def widenCongest {B₁ B₂ : ℕ} {I S O : Type*} (h : B₁ ≤ B₂)
    (P : CongestProtocol B₁ I S O) : CongestProtocol B₂ I S O :=
  encodeMsg
    (fun m ↦ Fin.castLE (Nat.pow_le_pow_right two_pos h) m)
    (fun m ↦ if hm : m.val < 2 ^ B₁ then ⟨m.val, hm⟩ else ⟨0, Nat.two_pow_pos B₁⟩)
    P

/-- Widening the bandwidth preserves round-by-round states. -/
theorem widenCongest_state {V I S O : Type*} {B₁ B₂ : ℕ} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (h : B₁ ≤ B₂) (P : CongestProtocol B₁ I S O)
    (x : V → I) (r : ℕ) (u : V) :
    (widenCongest h P).state N x r u = P.state N x r u :=
  encodeMsg_state N _ _ (fun m ↦ by simp [m.isLt]) P x r u

/-- Widening the bandwidth preserves outputs. -/
theorem widenCongest_run {V I S O : Type*} {B₁ B₂ : ℕ} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (h : B₁ ≤ B₂) (P : CongestProtocol B₁ I S O)
    (x : V → I) (r : ℕ) (u : V) :
    (widenCongest h P).run N x r u = P.run N x r u :=
  encodeMsg_run N _ _ (fun m ↦ by simp [m.isLt]) P x r u

/-- Post-process the output of a `PortProtocol`. -/
@[expose] def portMapOutput {I S M O O' : Type*} (g : O → O')
    (P : PortProtocol I S M O) : PortProtocol I S M O' where
  init := P.init
  send := P.send
  recv := P.recv
  output := g ∘ P.output

/-- `portMapOutput` preserves states. -/
theorem portMapOutput_state {V I S M O O' : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (g : O → O') (P : PortProtocol I S M O)
    (x : V → I) (r : ℕ) (u : V) :
    (portMapOutput g P).state N x r u = P.state N x r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    change P.recv r (G.degree u) ((portMapOutput g P).state N x r u)
      (fun i ↦ P.send r (G.degree ((N.port u).symm i).1)
        ((portMapOutput g P).state N x r ((N.port u).symm i).1)
        (N.port ((N.port u).symm i).1 ⟨u, ((N.port u).symm i).2.symm⟩)) = _
    rw [ih u]
    congr 1
    funext i
    rw [ih ((N.port u).symm i).1]

/-- `portMapOutput` maps the output by `g`. -/
theorem portMapOutput_run {V I S M O O' : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (g : O → O') (P : PortProtocol I S M O)
    (x : V → I) (r : ℕ) (u : V) :
    (portMapOutput g P).run N x r u = g (P.run N x r u) := by
  rw [PortProtocol.run, portMapOutput_state]
  rfl

/-- Pre-process the input of a `PortProtocol`. -/
@[expose] def portComapInput {I I' S M O : Type*} (f : I' → I)
    (P : PortProtocol I S M O) : PortProtocol I' S M O where
  init d x := P.init d (f x)
  send := P.send
  recv := P.recv
  output := P.output

/-- `portComapInput` runs `P` on `f ∘ x`. -/
theorem portComapInput_state {V I I' S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (f : I' → I) (P : PortProtocol I S M O)
    (x : V → I') (r : ℕ) (u : V) :
    (portComapInput f P).state N x r u = P.state N (f ∘ x) r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    change P.recv r (G.degree u) ((portComapInput f P).state N x r u)
      (fun i ↦ P.send r (G.degree ((N.port u).symm i).1)
        ((portComapInput f P).state N x r ((N.port u).symm i).1)
        (N.port ((N.port u).symm i).1 ⟨u, ((N.port u).symm i).2.symm⟩)) = _
    rw [ih u]
    congr 1
    funext i
    rw [ih ((N.port u).symm i).1]

/-- `portComapInput` preserves outputs on `f ∘ x`. -/
theorem portComapInput_run {V I I' S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (f : I' → I) (P : PortProtocol I S M O)
    (x : V → I') (r : ℕ) (u : V) :
    (portComapInput f P).run N x r u = P.run N (f ∘ x) r u := by
  rw [PortProtocol.run, portComapInput_state]
  rfl

/-- Zero-round local computation protocol on a port-numbered network. -/
@[expose] def portLocal {I M O : Type*} (f : ℕ → I → O) (m₀ : M) :
    PortProtocol I O M O where
  init := f
  send _ _ _ _ := m₀
  recv _ _ s _ := s
  output s := s

/-- `portLocal` outputs `f (G.degree u) (x u)` after any number of rounds. -/
theorem portLocal_run {V I M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (f : ℕ → I → O) (m₀ : M) (x : V → I) (r : ℕ) (u : V) :
    (portLocal f m₀).run N x r u = f (G.degree u) (x u) := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

/-- Sequential composition of two `PortProtocol`s sharing the same message alphabet `M`: run `A`
for `t` rounds, then run `B` on the round-`t` outputs of `A` with zero bandwidth overhead. -/
@[expose] def portSeq {I S₁ S₂ M O₁ O₂ : Type*}
    (A : PortProtocol I S₁ M O₁) (t : ℕ) (B : PortProtocol O₁ S₂ M O₂) :
    PortProtocol I (S₁ × S₂) M O₂ where
  init d x :=
    let s₁ := A.init d x
    (s₁, B.init d (A.output s₁))
  send k d p port :=
    if k < t then A.send k d p.1 port else B.send (k - t) d p.2 port
  recv k d p incoming :=
    if k < t then
      let s₁' := A.recv k d p.1 incoming
      (s₁', B.init d (A.output s₁'))
    else
      (p.1, B.recv (k - t) d p.2 incoming)
  output p := B.output p.2

private theorem portSeq_state_le {V I S₁ S₂ M O₁ O₂ : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    (A : PortProtocol I S₁ M O₁) {t : ℕ} (B : PortProtocol O₁ S₂ M O₂)
    (x : V → I) {s : ℕ} (hs : s ≤ t) (u : V) :
    (portSeq A t B).state N x s u =
      (A.state N x s u, B.init (G.degree u) (A.output (A.state N x s u))) := by
  induction s generalizing u with
  | zero => rfl
  | succ s ih =>
    have hlt : s < t := by omega
    rw [PortProtocol.state_succ]
    change (if s < t then
        let s₁' := A.recv s (G.degree u) ((portSeq A t B).state N x s u).1
          (fun i ↦ let w := (N.port u).symm i
            (portSeq A t B).send s (G.degree w.1) ((portSeq A t B).state N x s w.1)
              (N.port w.1 ⟨u, w.2.symm⟩))
        (s₁', B.init (G.degree u) (A.output s₁'))
      else _) = _
    simp only [hlt, ↓reduceIte, ih (by omega) u]
    have hinc :
        (fun i : Fin (G.degree u) ↦
          let w := (N.port u).symm i
          (portSeq A t B).send s (G.degree w.1) ((portSeq A t B).state N x s w.1)
            (N.port w.1 ⟨u, w.2.symm⟩)) =
        (fun i : Fin (G.degree u) ↦
          let w := (N.port u).symm i
          A.send s (G.degree w.1) (A.state N x s w.1) (N.port w.1 ⟨u, w.2.symm⟩)) := by
      funext i
      dsimp only
      rw [ih (by omega) ((N.port u).symm i).1]
      simp only [portSeq, hlt, ↓reduceIte]
    rw [hinc]
    rfl

/-- Running `portSeq A t B` for `t + r` rounds produces the exact output of running `B` for `r`
rounds on `A.run N x t`. -/
theorem portSeq_run {V I S₁ S₂ M O₁ O₂ : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    (A : PortProtocol I S₁ M O₁) (t : ℕ) (B : PortProtocol O₁ S₂ M O₂)
    (x : V → I) (r : ℕ) (u : V) :
    (portSeq A t B).run N x (t + r) u = B.run N (A.run N x t) r u := by
  suffices h : ∀ v, (portSeq A t B).state N x (t + r) v =
      (A.state N x t v, B.state N (A.run N x t) r v) from
    congrArg (B.output ∘ Prod.snd) (h u)
  induction r with
  | zero =>
    intro v
    rw [Nat.add_zero, portSeq_state_le N A B x le_rfl v]
    rfl
  | succ r ih =>
    intro v
    have hlt : ¬ t + r < t := by omega
    rw [← Nat.add_assoc, PortProtocol.state_succ]
    change (if t + r < t then _ else
      (((portSeq A t B).state N x (t + r) v).1,
        B.recv (t + r - t) (G.degree v) ((portSeq A t B).state N x (t + r) v).2
          (fun i ↦ let w := (N.port v).symm i
            (portSeq A t B).send (t + r) (G.degree w.1) ((portSeq A t B).state N x (t + r) w.1)
              (N.port w.1 ⟨v, w.2.symm⟩)))) = _
    simp only [hlt, ↓reduceIte, ih v, Nat.add_sub_cancel_left]
    have hinc :
        (fun i : Fin (G.degree v) ↦
          let w := (N.port v).symm i
          (portSeq A t B).send (t + r) (G.degree w.1) ((portSeq A t B).state N x (t + r) w.1)
            (N.port w.1 ⟨v, w.2.symm⟩)) =
        (fun i : Fin (G.degree v) ↦
          let w := (N.port v).symm i
          B.send r (G.degree w.1) (B.state N (A.run N x t) r w.1)
            (N.port w.1 ⟨v, w.2.symm⟩)) := by
      funext i
      dsimp only
      rw [ih ((N.port v).symm i).1]
      simp only [portSeq, hlt, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hinc]
    rfl

/-- Freeze a `PortProtocol`'s output at round `t`: for all `r ≥ t`, the output equals the
round-`t` output of `P`. -/
@[expose] def portFreeze {I S M O : Type*} (P : PortProtocol I S M O) (t : ℕ) :
    PortProtocol I S M O where
  init := P.init
  send := P.send
  recv k d s incoming := if k < t then P.recv k d s incoming else s
  output := P.output

private theorem portFreeze_state_le {V I S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (P : PortProtocol I S M O) {t s : ℕ} (hs : s ≤ t)
    (x : V → I) (u : V) :
    (portFreeze P t).state N x s u = P.state N x s u := by
  induction s generalizing u with
  | zero => rfl
  | succ s ih =>
    have hlt : s < t := by omega
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    change (if s < t then P.recv s (G.degree u) ((portFreeze P t).state N x s u)
      (fun i ↦ let w := (N.port u).symm i
        P.send s (G.degree w.1) ((portFreeze P t).state N x s w.1)
          (N.port w.1 ⟨u, w.2.symm⟩)) else _) = _
    simp only [hlt, ↓reduceIte, ih (by omega) u]
    congr 1
    funext i
    rw [ih (by omega) ((N.port u).symm i).1]

/-- After round `t`, `portFreeze P t` maintains the round-`t` state forever. -/
theorem portFreeze_state_ge {V I S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (P : PortProtocol I S M O) {t r : ℕ} (hr : t ≤ r)
    (x : V → I) (u : V) :
    (portFreeze P t).state N x r u = P.state N x t u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => exact portFreeze_state_le N P le_rfl x u
  | succ k ih =>
    rw [← Nat.add_assoc, PortProtocol.state_succ]
    change (if t + k < t then _ else (portFreeze P t).state N x (t + k) u) = _
    have hlt : ¬ t + k < t := by omega
    simp only [hlt, ↓reduceIte]
    exact ih

/-- After round `t`, `portFreeze P t` outputs `P.run N x t`. -/
theorem portFreeze_run_ge {V I S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (P : PortProtocol I S M O) {t r : ℕ} (hr : t ≤ r)
    (x : V → I) (u : V) :
    (portFreeze P t).run N x r u = P.run N x t u := by
  rw [PortProtocol.run, portFreeze_state_ge N P hr]
  rfl

/-! ### Randomized CONGEST Protocols -/

/-- A randomized synchronous port-numbered distributed protocol.

In round `r`, each vertex `u` independently samples local randomness `ρ u` from
`sample r (G.degree u) (st u)` via `Cslib.ProbComp.sampleEach`, sends `send r d (st u) (ρ u) p`
out each port `p`, and updates its state via `recv r d (st u) (ρ u) incoming`. -/
structure RandPortProtocol (I S M R O : Type) where
  /-- Initial state of a degree-`d` node from its local input. -/
  init : ℕ → I → S
  /-- Local per-node randomized draw in round `r` from own degree and state. -/
  sample : ℕ → ℕ → S → ProbComp R
  /-- Message sent in round `r` out port `p` by a degree-`d` node. -/
  send : ℕ → (d : ℕ) → S → R → Fin d → M
  /-- Next state after round `r` from own state, local sample, and incoming messages. -/
  recv : ℕ → (d : ℕ) → S → R → (Fin d → M) → S
  /-- Output computed from a local state. -/
  output : S → O

/-- A randomized synchronous `CONGEST` protocol with `B`-bit messages per edge per round. -/
abbrev RandCongestProtocol (B : ℕ) (I S R O : Type) :=
  RandPortProtocol I S (Fin (2 ^ B)) R O

namespace RandPortProtocol

section Exec

variable {V I S M R O : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

/-- One deterministic state transition given sampled local randomness `ρ : V → R`. -/
@[expose] def detStep (P : RandPortProtocol I S M R O) (N : PortNumbering G)
    (r : ℕ) (st : V → S) (ρ : V → R) (u : V) : S :=
  P.recv r (G.degree u) (st u) (ρ u) fun i ↦
    let w := (N.port u).symm i
    P.send r (G.degree w.1) (st w.1) (ρ w.1) (N.port w.1 ⟨u, w.2.symm⟩)

omit [Fintype V] in
/-- Explicit transition equation for `RandPortProtocol.detStep`. -/
theorem detStep_eq (P : RandPortProtocol I S M R O) (N : PortNumbering G)
    (r : ℕ) (st : V → S) (ρ : V → R) (u : V) :
    P.detStep N r st ρ u =
      P.recv r (G.degree u) (st u) (ρ u) fun i ↦
        let w := (N.port u).symm i
        P.send r (G.degree w.1) (st w.1) (ρ w.1) (N.port w.1 ⟨u, w.2.symm⟩) := rfl

/-- One randomized synchronous communication round on `N`. -/
noncomputable def step (P : RandPortProtocol I S M R O) (N : PortNumbering G)
    (r : ℕ) (st : V → S) : ProbComp (V → S) := do
  let ρ ← ProbComp.sampleEach fun u : V ↦ P.sample r (G.degree u) (st u)
  return P.detStep N r st ρ

/-- Global state distribution after `r` synchronous rounds starting from inputs `x`. -/
noncomputable def states (P : RandPortProtocol I S M R O) (N : PortNumbering G)
    (x : V → I) : ℕ → ProbComp (V → S)
  | 0 => pure fun u ↦ P.init (G.degree u) (x u)
  | r + 1 => P.states N x r >>= P.step N r

/-- Global output distribution after `r` synchronous rounds starting from inputs `x`. -/
noncomputable def run (P : RandPortProtocol I S M R O) (N : PortNumbering G)
    (x : V → I) (r : ℕ) : ProbComp (V → O) :=
  (fun st u ↦ P.output (st u)) <$> P.states N x r

/-- Round-0 unfolding of `RandPortProtocol.states`. -/
theorem states_zero (P : RandPortProtocol I S M R O) (N : PortNumbering G) (x : V → I) :
    P.states N x 0 = pure (fun u ↦ P.init (G.degree u) (x u)) := by
  rfl

/-- Successor-round unfolding of `RandPortProtocol.states`. -/
theorem states_succ (P : RandPortProtocol I S M R O) (N : PortNumbering G) (x : V → I) (r : ℕ) :
    P.states N x (r + 1) = P.states N x r >>= P.step N r := by
  rfl

/-- Explicit unfolding of `RandPortProtocol.step`. -/
theorem step_eq (P : RandPortProtocol I S M R O) (N : PortNumbering G) (r : ℕ) (st : V → S) :
    P.step N r st =
      (ProbComp.sampleEach fun u : V ↦ P.sample r (G.degree u) (st u)) >>=
        fun ρ ↦ pure (P.detStep N r st ρ) := by
  rfl

/-- Explicit unfolding of `RandPortProtocol.run`. -/
theorem run_eq (P : RandPortProtocol I S M R O) (N : PortNumbering G) (x : V → I) (r : ℕ) :
    P.run N x r = (fun st u ↦ P.output (st u)) <$> P.states N x r := by
  rfl

end Exec

private theorem pmf_pure_map {α β : Type*} (a : α) (f : α → β) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext b
  simp [PMF.pure_apply]

/-- Embed a deterministic `PortProtocol` as a `RandPortProtocol` with trivial randomness. -/
@[expose] def ofDet {I S M O : Type} (P : PortProtocol I S M O) :
    RandPortProtocol I S M PUnit O where
  init := P.init
  sample _ _ _ := pure PUnit.unit
  send r d s _ p := P.send r d s p
  recv r d s _ inc := P.recv r d s inc
  output := P.output

/-- Running `ofDet P` produces the deterministic state distribution `PMF.pure (P.state N x r)`. -/
theorem eval_ofDet_states {V I S M O : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (P : PortProtocol I S M O) (x : V → I) (r : ℕ) :
    ProbComp.eval ((ofDet P).states N x r) = PMF.pure (P.state N x r) := by
  induction r with
  | zero =>
    rw [states_zero, ProbComp.eval_pure]
    rfl
  | succ r ih =>
    rw [states_succ, ProbComp.eval_bind, ih, PMF.pure_bind]
    simp only [step, ofDet, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_sampleEach]
    have hpi :
        (Cslib.Probability.PMF.pi fun _ : V ↦ PMF.pure PUnit.unit) =
          PMF.pure (fun _ : V ↦ PUnit.unit) := by
      ext f
      have hf : f = fun _ : V ↦ PUnit.unit := funext fun _ ↦ rfl
      subst hf
      simp only [Cslib.Probability.PMF.pi_apply, PMF.pure_apply_self, Finset.prod_const_one]
    rw [hpi, PMF.pure_bind]
    rfl

/-- Running `ofDet P` produces the deterministic output distribution `PMF.pure (P.run N x r)`. -/
theorem eval_ofDet_run {V I S M O : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (P : PortProtocol I S M O) (x : V → I) (r : ℕ) :
    ProbComp.eval ((ofDet P).run N x r) = PMF.pure (P.run N x r) := by
  rw [run, ProbComp.eval_map, eval_ofDet_states, pmf_pure_map]
  rfl

/-- Encode structured messages `M` into `Fin (2 ^ B)` for a `RandPortProtocol`. -/
@[expose] def encodeMsg {B : ℕ} {I S M R O : Type}
    (enc : M → Fin (2 ^ B)) (dec : Fin (2 ^ B) → M)
    (P : RandPortProtocol I S M R O) : RandCongestProtocol B I S R O where
  init := P.init
  sample := P.sample
  send r d s ρ p := enc (P.send r d s ρ p)
  recv r d s ρ incoming := P.recv r d s ρ (dec ∘ incoming)
  output := P.output

/-- Round-trip message encoding preserves randomized state distributions. -/
theorem encodeMsg_states {V I S M R O : Type} [Fintype V] {B : ℕ}
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    (enc : M → Fin (2 ^ B)) (dec : Fin (2 ^ B) → M)
    (hinv : Function.LeftInverse dec enc) (P : RandPortProtocol I S M R O)
    (x : V → I) (r : ℕ) :
    (P.encodeMsg enc dec).states N x r = P.states N x r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [states_succ, states_succ, ih]
    congr 1
    funext st
    simp only [step, encodeMsg]
    congr 1
    funext ρ
    congr 1
    funext u
    dsimp only [detStep, encodeMsg]
    congr 1
    funext i
    exact hinv _

/-- Round-trip message encoding preserves randomized output distributions. -/
theorem encodeMsg_run {V I S M R O : Type} [Fintype V] {B : ℕ}
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    (enc : M → Fin (2 ^ B)) (dec : Fin (2 ^ B) → M)
    (hinv : Function.LeftInverse dec enc) (P : RandPortProtocol I S M R O)
    (x : V → I) (r : ℕ) :
    (P.encodeMsg enc dec).run N x r = P.run N x r := by
  rw [run, run, encodeMsg_states N enc dec hinv]
  rfl

/-- Widen the message bandwidth of a `RandCongestProtocol` from `B₁` to `B₂` bits. -/
@[expose] def widen {B₁ B₂ : ℕ} {I S R O : Type} (h : B₁ ≤ B₂)
    (P : RandCongestProtocol B₁ I S R O) : RandCongestProtocol B₂ I S R O :=
  P.encodeMsg
    (fun m ↦ Fin.castLE (Nat.pow_le_pow_right two_pos h) m)
    (fun m ↦ if hm : m.val < 2 ^ B₁ then ⟨m.val, hm⟩ else ⟨0, Nat.two_pow_pos B₁⟩)

/-- Widening preserves randomized output distributions. -/
theorem widen_run {V I S R O : Type} [Fintype V] {B₁ B₂ : ℕ}
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    (h : B₁ ≤ B₂) (P : RandCongestProtocol B₁ I S R O) (x : V → I) (r : ℕ) :
    (P.widen h).run N x r = P.run N x r :=
  encodeMsg_run N _ _ (fun m ↦ by simp [m.isLt]) P x r

/-- Post-process the output of a `RandPortProtocol`. -/
@[expose] def mapOutput {I S M R O O' : Type} (g : O → O')
    (P : RandPortProtocol I S M R O) : RandPortProtocol I S M R O' where
  init := P.init
  sample := P.sample
  send := P.send
  recv := P.recv
  output := g ∘ P.output

/-- `mapOutput` maps the output distribution by pointwise post-composition with `g`. -/
theorem eval_mapOutput_run {V I S M R O O' : Type} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G) (g : O → O')
    (P : RandPortProtocol I S M R O) (x : V → I) (r : ℕ) :
    ProbComp.eval ((P.mapOutput g).run N x r) =
      (ProbComp.eval (P.run N x r)).map (fun f u ↦ g (f u)) := by
  have hst : (P.mapOutput g).states N x r = P.states N x r := by
    induction r with
    | zero => rfl
    | succ r ih => rw [states_succ, states_succ, ih]; rfl
  rw [run, run, hst, ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp]
  rfl

/-- Pre-process the input of a `RandPortProtocol`. -/
@[expose] def comapInput {I I' S M R O : Type} (f : I' → I)
    (P : RandPortProtocol I S M R O) : RandPortProtocol I' S M R O where
  init d x := P.init d (f x)
  sample := P.sample
  send := P.send
  recv := P.recv
  output := P.output

/-- `comapInput` runs `P` on `f ∘ x`. -/
theorem comapInput_run {V I I' S M R O : Type} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G) (f : I' → I)
    (P : RandPortProtocol I S M R O) (x : V → I') (r : ℕ) :
    (P.comapInput f).run N x r = P.run N (f ∘ x) r := by
  have hst : (P.comapInput f).states N x r = P.states N (f ∘ x) r := by
    induction r with
    | zero => rfl
    | succ r ih => rw [states_succ, states_succ, ih]; rfl
  rw [run, run, hst]
  rfl

/-- Sequential composition of two `RandPortProtocol`s sharing the same inhabited message
alphabet `M`. -/
@[expose] def seq {I S₁ S₂ M R₁ R₂ O₁ O₂ : Type} [Inhabited M]
    (A : RandPortProtocol I S₁ M R₁ O₁) (t : ℕ) (B : RandPortProtocol O₁ S₂ M R₂ O₂) :
    RandPortProtocol I (S₁ × S₂) M (R₁ ⊕ R₂) O₂ where
  init d x :=
    let s₁ := A.init d x
    (s₁, B.init d (A.output s₁))
  sample k d p :=
    if k < t then Sum.inl <$> A.sample k d p.1 else Sum.inr <$> B.sample (k - t) d p.2
  send k d p ρ port :=
    if k < t then
      match ρ with
      | Sum.inl r₁ => A.send k d p.1 r₁ port
      | Sum.inr _ => default
    else
      match ρ with
      | Sum.inr r₂ => B.send (k - t) d p.2 r₂ port
      | Sum.inl _ => default
  recv k d p ρ incoming :=
    if k < t then
      match ρ with
      | Sum.inl r₁ =>
        let s₁' := A.recv k d p.1 r₁ incoming
        (s₁', B.init d (A.output s₁'))
      | Sum.inr _ => p
    else
      match ρ with
      | Sum.inr r₂ => (p.1, B.recv (k - t) d p.2 r₂ incoming)
      | Sum.inl _ => p
  output p := B.output p.2

private theorem eval_sampleEach_map {V R₁ R₂ : Type} [Fintype V] [Finite R₁] [Finite R₂]
    (f : R₁ → R₂) (p : V → ProbComp R₁) :
    ProbComp.eval (ProbComp.sampleEach fun u ↦ f <$> p u) =
      (ProbComp.eval (ProbComp.sampleEach p)).map (fun ρ u ↦ f (ρ u)) := by
  rw [ProbComp.eval_sampleEach, ProbComp.eval_sampleEach]
  have hfun : (fun u ↦ ProbComp.eval (f <$> p u)) = (fun u ↦ (ProbComp.eval (p u)).map f) := by
    funext u
    exact ProbComp.eval_map f (p u)
  rw [hfun]
  exact Cslib.Probability.PMF.pi_map (fun u ↦ ProbComp.eval (p u)) (fun _ ↦ f)

private theorem eval_seq_states_le {V I S₁ S₂ M R₁ R₂ O₁ O₂ : Type} [Fintype V]
    [Finite R₁] [Finite R₂] [Inhabited M] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (A : RandPortProtocol I S₁ M R₁ O₁) {t : ℕ}
    (B : RandPortProtocol O₁ S₂ M R₂ O₂) (x : V → I) {s : ℕ} (hs : s ≤ t) :
    ProbComp.eval ((A.seq t B).states N x s) =
      (ProbComp.eval (A.states N x s)).map
        (fun st₁ u ↦ (st₁ u, B.init (G.degree u) (A.output (st₁ u)))) := by
  induction s with
  | zero =>
    rw [states_zero, states_zero, ProbComp.eval_pure, ProbComp.eval_pure, pmf_pure_map]
    rfl
  | succ s ih =>
    have hlt : s < t := by omega
    rw [states_succ, states_succ, ProbComp.eval_bind, ProbComp.eval_bind, ih (by omega),
      PMF.bind_map, PMF.map_bind]
    congr 1
    funext st₁
    dsimp only [Function.comp_apply]
    simp only [step, seq, hlt, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    have hmap := eval_sampleEach_map (R₂ := R₁ ⊕ R₂) Sum.inl
      (fun u : V ↦ A.sample s (G.degree u) (st₁ u))
    rw [hmap, PMF.bind_map, PMF.map_bind]
    congr 1
    funext ρ₁
    dsimp only [Function.comp_apply]
    rw [pmf_pure_map]
    congr 1
    funext u
    simp only [detStep, hlt, ↓reduceIte]

/-- Running `A.seq t B` for `t + r` rounds produces the exact bind of running `A` for `t` rounds
and then running `B` for `r` rounds on `A`'s output. -/
theorem eval_seq_run {V I S₁ S₂ M R₁ R₂ O₁ O₂ : Type} [Fintype V]
    [Finite R₁] [Finite R₂] [Inhabited M] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (A : RandPortProtocol I S₁ M R₁ O₁) (t : ℕ)
    (B : RandPortProtocol O₁ S₂ M R₂ O₂) (x : V → I) (r : ℕ) :
    ProbComp.eval ((A.seq t B).run N x (t + r)) =
      (ProbComp.eval (A.run N x t)).bind (fun y ↦ ProbComp.eval (B.run N y r)) := by
  suffices h :
      ProbComp.eval ((A.seq t B).states N x (t + r)) =
        (ProbComp.eval (A.states N x t)).bind fun st₁ ↦
          (ProbComp.eval (B.states N (fun u ↦ A.output (st₁ u)) r)).map
            fun st₂ u ↦ (st₁ u, st₂ u) by
    simp only [run, ProbComp.eval_map, h, PMF.map_bind, PMF.bind_map]
    congr 1
    funext st₁
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp]
    rfl
  induction r with
  | zero =>
    rw [Nat.add_zero, eval_seq_states_le N A B x le_rfl]
    simp only [states_zero, ProbComp.eval_pure, pmf_pure_map]
    rfl
  | succ r ih =>
    have hlt : ¬ t + r < t := by omega
    rw [← Nat.add_assoc, states_succ, ProbComp.eval_bind, ih, PMF.bind_bind]
    congr 1
    funext st₁
    rw [states_succ, ProbComp.eval_bind, PMF.bind_map, PMF.map_bind]
    congr 1
    funext st₂
    dsimp only [Function.comp_apply]
    simp only [step, seq, hlt, ↓reduceIte, Nat.add_sub_cancel_left,
      ProbComp.eval_bind, ProbComp.eval_pure]
    have hmap := eval_sampleEach_map (R₂ := R₁ ⊕ R₂) Sum.inr
      (fun u : V ↦ B.sample r (G.degree u) (st₂ u))
    rw [hmap, PMF.bind_map, PMF.map_bind]
    congr 1
    funext ρ₂
    dsimp only [Function.comp_apply]
    rw [pmf_pure_map]
    congr 1
    funext u
    simp only [detStep, hlt, ↓reduceIte, Nat.add_sub_cancel_left]

end RandPortProtocol

/-! ### Bit-Budget Encoding Helpers -/

/-- `(n + 2) ^ c ≤ 2 ^ (c * ⌈log₂ (n + 2)⌉)`. -/
theorem pow_le_two_pow_mul_clog (n c : ℕ) :
    (n + 2) ^ c ≤ 2 ^ (c * Nat.clog 2 (n + 2)) := by
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two (n + 2)) c

/-- Bijective pairing of `Fin A × Fin B` into `Fin (A * B)`. -/
@[expose] def pairFin {A B : ℕ} (a : Fin A) (b : Fin B) : Fin (A * B) :=
  ⟨a.val * B + b.val, by
    calc a.val * B + b.val
        < a.val * B + B := Nat.add_lt_add_left b.isLt _
      _ = (a.val + 1) * B := by ring
      _ ≤ A * B := Nat.mul_le_mul_right B a.isLt⟩

/-- Inverse of `pairFin` for `B > 0`. -/
@[expose] def unpairFin {A B : ℕ} (hB : 0 < B) (x : Fin (A * B)) : Fin A × Fin B :=
  (⟨x.val / B, Nat.div_lt_of_lt_mul (mul_comm A B ▸ x.isLt)⟩, ⟨x.val % B, Nat.mod_lt _ hB⟩)

/-- `unpairFin` is a left inverse of `pairFin`. -/
theorem unpairFin_pairFin {A B : ℕ} (hB : 0 < B) (a : Fin A) (b : Fin B) :
    unpairFin hB (pairFin a b) = (a, b) := by
  ext
  · simp only [unpairFin, pairFin]
    rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt b.isLt, add_zero]
  · simp [unpairFin, pairFin, Nat.mod_eq_of_lt b.isLt]

/-- Encode `Option (Fin A)` into `Fin (A + 1)`. -/
@[expose] def optionFin {A : ℕ} : Option (Fin A) → Fin (A + 1)
  | none => ⟨0, Nat.succ_pos A⟩
  | some a => ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩

/-- Decode `Fin (A + 1)` into `Option (Fin A)`. -/
@[expose] def unoptionFin {A : ℕ} (x : Fin (A + 1)) : Option (Fin A) :=
  if h : x.val = 0 then none else some ⟨x.val - 1, by omega⟩

/-- `unoptionFin` is a left inverse of `optionFin`. -/
theorem unoptionFin_optionFin {A : ℕ} (x : Option (Fin A)) :
    unoptionFin (optionFin x) = x := by
  cases x with
  | none => simp [optionFin, unoptionFin]
  | some a => simp [optionFin, unoptionFin]

/-! ### Minimum Vertex Cover, Matching, and König Duality Interface -/

/-- Minimum vertex cover cardinality `OPT(G)` of a finite simple graph `G` as a natural number. -/
@[expose] noncomputable def optMVC {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.vertexCoverNum.toNat

/-- Every finite vertex cover of `G` has cardinality at least `optMVC G`. -/
theorem optMVC_le_card_of_isVertexCover {V : Type*} {G : SimpleGraph V}
    {C : Finset V} (hC : G.IsVertexCover (C : Set V)) :
    optMVC G ≤ C.card := by
  have h1 : G.vertexCoverNum ≤ (C : Set V).encard := hC.vertexCoverNum_le
  rw [Set.encard_coe_eq_coe_finsetCard] at h1
  rw [optMVC]
  exact ENat.toNat_le_of_le_natCast h1

/-- Every finite graph admits a minimum vertex cover of cardinality `optMVC G`. -/
theorem exists_isVertexCover_card_eq_optMVC {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧ C.card = optMVC G := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨S, hScard, hS⟩ := G.vertexCoverNum_exists
  refine ⟨S.toFinset, ?_, ?_⟩
  · simpa only [Set.coe_toFinset] using hS
  · have henc : (S.toFinset.card : ℕ∞) = G.vertexCoverNum := by
      rw [← hScard, ← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    rw [optMVC, ← henc, ENat.toNat_natCast]

/-- Monotonicity of `optMVC` under subgraph inclusion `H ≤ G`. -/
theorem optMVC_mono {V : Type*} [Finite V] {H G : SimpleGraph V} (h : H ≤ G) :
    optMVC H ≤ optMVC G := by
  have hle : H.vertexCoverNum ≤ G.vertexCoverNum := SimpleGraph.vertexCoverNum_mono h
  exact ENat.toNat_le_toNat hle G.vertexCoverNum_ne_top_of_finite

/-- `optMVC` of an induced subgraph is at most `optMVC G`. -/
theorem optMVC_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (s : Set V) :
    optMVC (G.induce s) ≤ optMVC G := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨C, hC, hCcard⟩ := exists_isVertexCover_card_eq_optMVC G
  let Cs : Finset s := Finset.univ.filter fun v : s ↦ v.1 ∈ C
  have hCs : (G.induce s).IsVertexCover (Cs : Set s) := by
    intro u v huv
    rcases hC huv with hu | hv
    · exact Or.inl (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩))
    · exact Or.inr (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩))
  have hcard : Cs.card ≤ C.card := by
    have hinj : Set.InjOn Subtype.val (Cs : Set s) := fun _ _ _ _ h ↦ Subtype.ext h
    have hsub : Cs.image Subtype.val ⊆ C := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨v, hv, rfl⟩
      exact (Finset.mem_filter.1 hv).2
    calc Cs.card = (Cs.image Subtype.val).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ C.card := Finset.card_le_card hsub
  exact (optMVC_le_card_of_isVertexCover hCs).trans (hcard.trans hCcard.le)

/-- `optMVC G = 0` iff `G = ⊥`. -/
theorem optMVC_eq_zero_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    optMVC G = 0 ↔ G = ⊥ := by
  rw [optMVC, ENat.toNat_eq_zero, or_iff_left G.vertexCoverNum_ne_top_of_finite,
    SimpleGraph.vertexCoverNum_eq_zero]

/-- Weak duality: every matching `M` of a finite graph `G` has at most `optMVC G` edges. -/
theorem card_matching_le_optMVC {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) [Fintype M.edgeSet] :
    M.edgeFinset.card ≤ optMVC G := by
  obtain ⟨C, hC, hCcard⟩ := exists_isVertexCover_card_eq_optMVC G
  rw [← hCcard]
  exact hM.card_edgeFinset_le_of_isVertexCover hC

/-- Kőnig–Egerváry theorem: every finite bipartite graph has a matching of size `optMVC G`,
directly via `PaperLib.Combinatorics.SimpleGraph.KonigEgervary`. -/
theorem exists_matching_card_eq_optMVC_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      let _ := SimpleGraph.instFintypeEdgeSet M
      M.edgeFinset.card = optMVC G := by
  classical
  obtain ⟨M, S, hM, hS, hcard⟩ := hbip.exists_isMatching_isVertexCover_card_eq
  refine ⟨M, hM, ?_⟩
  let _ := SimpleGraph.instFintypeEdgeSet M
  have hnc : M.edgeSet.ncard = M.edgeFinset.card :=
    SimpleGraph.Subgraph.ncard_edgeSet_eq_card_edgeFinset M
  have h1 : M.edgeFinset.card ≤ optMVC G := card_matching_le_optMVC hM
  have h2 : optMVC G ≤ S.card := optMVC_le_card_of_isVertexCover hS
  omega

/-- For a finite bipartite graph `G`, `G.matchingNum.toNat = optMVC G`. -/
theorem matchingNum_toNat_eq_optMVC_of_isBipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) :
    G.matchingNum.toNat = optMVC G := by
  rw [hbip.matchingNum_eq_vertexCoverNum, optMVC]

/-- `C` is an `α`-approximate minimum vertex cover of `G`. -/
@[expose] def IsApproxMVC {V : Type*} (G : SimpleGraph V) (α : ℝ) (C : Finset V) : Prop :=
  G.IsVertexCover (C : Set V) ∧ (C.card : ℝ) ≤ α * (optMVC G : ℝ)

/-- `M` is a maximal matching of `G`: every edge of `G` has at least one endpoint matched in `M`. -/
@[expose] def IsMaximalMatching {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ ∀ u v : V, G.Adj u v → u ∈ M.verts ∨ v ∈ M.verts

/-- `M` is an `α`-approximate maximum matching of `G`. -/
@[expose] def IsApproxMatching {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ)
    (M : G.Subgraph) : Prop :=
  M.IsMatching ∧
    let _ := SimpleGraph.instFintypeEdgeSet M
    α * (G.matchingNum.toNat : ℝ) ≤ (M.edgeFinset.card : ℝ)

/-- `M` has no augmenting path of length at most `L` in `G`. -/
@[expose] def HasNoShortAugmentingPath {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (L : ℕ) : Prop :=
  ∀ (u v : V) (p : G.Walk u v), M.IsAugmentingPath p → L < p.length

/-- Characterization of `HasNoShortAugmentingPath`. -/
theorem hasNoShortAugmentingPath_iff {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} {L : ℕ} :
    HasNoShortAugmentingPath M L ↔
      ∀ (u v : V) (p : G.Walk u v), M.IsAugmentingPath p → L < p.length := Iff.rfl

/-- In any finite connected graph `G`, the diameter satisfies `G.diam ≤ 2 * optMVC G`. -/
theorem diam_le_two_mul_optMVC {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.diam ≤ 2 * optMVC G := by
  classical
  let _ := Fintype.ofFinite V
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_finite
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
  obtain ⟨C, hC, hCcard⟩ := exists_isVertexCover_card_eq_optMVC G
  have hdiam_eq : G.diam = p.length := by
    have hreach : G.Reachable u v := hconn u v
    rw [SimpleGraph.diam, ← huv, ← hreach.coe_dist_eq_edist, ENat.toNat_natCast, hp_len]
  rw [hdiam_eq, ← hCcard]
  let m := p.length / 2
  have hstep : ∀ i : Fin m, ∃ j : Fin 2, p.getVert (2 * i.val + j.val) ∈ C := by
    intro i
    have hi : 2 * i.val < p.length := by omega
    have hadj : G.Adj (p.getVert (2 * i.val)) (p.getVert (2 * i.val + 1)) :=
      p.adj_getVert_succ hi
    rcases hC hadj with h0 | h1
    · exact ⟨⟨0, by decide⟩, by simpa using h0⟩
    · exact ⟨⟨1, by decide⟩, h1⟩
  choose f hf using hstep
  let g : Fin m → V := fun i ↦ p.getVert (2 * i.val + (f i).val)
  have hginj : Function.Injective g := by
    intro i₁ i₂ heq
    have hlt₁ : 2 * i₁.val + (f i₁).val ≤ p.length := by omega
    have hlt₂ : 2 * i₂.val + (f i₂).val ≤ p.length := by omega
    have hidx : 2 * i₁.val + (f i₁).val = 2 * i₂.val + (f i₂).val :=
      hp_path.getVert_injOn (by simpa using hlt₁) (by simpa using hlt₂) heq
    ext
    have hf1 := (f i₁).isLt
    have hf2 := (f i₂).isLt
    omega
  have hsub : Finset.univ.image g ⊆ C := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, -, rfl⟩
    exact hf i
  have hm_le : m ≤ C.card := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hginj).symm
      _ ≤ C.card := Finset.card_le_card hsub
  by_cases heven : p.length % 2 = 0
  · omega
  · have hstep' : ∀ i : Fin (m + 1), ∃ j : Fin 2, p.getVert (2 * i.val + j.val) ∈ C := by
      intro i
      have hi : 2 * i.val < p.length := by omega
      have hadj : G.Adj (p.getVert (2 * i.val)) (p.getVert (2 * i.val + 1)) :=
        p.adj_getVert_succ hi
      rcases hC hadj with h0 | h1
      · exact ⟨⟨0, by decide⟩, by simpa using h0⟩
      · exact ⟨⟨1, by decide⟩, h1⟩
    choose f' hf' using hstep'
    let g' : Fin (m + 1) → V := fun i ↦ p.getVert (2 * i.val + (f' i).val)
    have hginj' : Function.Injective g' := by
      intro i₁ i₂ heq
      have hlt₁ : 2 * i₁.val + (f' i₁).val ≤ p.length := by omega
      have hlt₂ : 2 * i₂.val + (f' i₂).val ≤ p.length := by omega
      have hidx : 2 * i₁.val + (f' i₁).val = 2 * i₂.val + (f' i₂).val :=
        hp_path.getVert_injOn (by simpa using hlt₁) (by simpa using hlt₂) heq
      ext
      have hf1 := (f' i₁).isLt
      have hf2 := (f' i₂).isLt
      omega
    have hsub' : Finset.univ.image g' ⊆ C := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨i, -, rfl⟩
      exact hf' i
    have hm1_le : m + 1 ≤ C.card := by
      calc m + 1 = (Finset.univ : Finset (Fin (m + 1))).card := by simp
        _ = (Finset.univ.image g').card := (Finset.card_image_of_injective _ hginj').symm
        _ ≤ C.card := Finset.card_le_card hsub'
    omega

/-! ### Local Port-Indexed Graph Inputs -/

/-- Local input at each vertex `u` specifying its unique ID and membership in a subgraph
`G' = (V', E')` of `G` via its incident ports. -/
@[ext] structure LocalSubgraphInput where
  /-- Unique `O(log n)`-bit node identifier. -/
  uid : ℕ
  /-- Whether this vertex belongs to `V'`. -/
  inV' : Bool
  /-- For each incident port index `p < deg(u)`, whether the incident edge belongs to `E'`. -/
  edgeInE' : ℕ → Bool

/-- Local input at each vertex `u` specifying a subgraph `G'` together with a given matching `M`. -/
structure LocalMatchingInput extends LocalSubgraphInput where
  /-- Local port index of the matching edge incident to `u`, or `none` if unmatched in `M`. -/
  matchedPort : Option ℕ

/-- Local input at each vertex `u` when a bipartition `(U, V)` and matching `M` are given. -/
structure LocalBipartiteMatchingInput where
  /-- Unique `O(log n)`-bit node identifier. -/
  uid : ℕ
  /-- Bipartition side (`false` for `U`, `true` for `V`). -/
  side : Bool
  /-- Local port index of the matching edge incident to `u`, or `none` if unmatched in `M`. -/
  matchedPort : Option ℕ

/-- Construct the canonical `LocalSubgraphInput` for a subgraph `G'` of `G`. -/
@[expose] noncomputable def mkLocalSubgraphInput {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (G' : G.Subgraph) (u : V) : LocalSubgraphInput := by
  classical
  exact
    { uid := uid u
      inV' := decide (u ∈ G'.verts)
      edgeInE' := fun p ↦
        if hp : p < G.degree u then decide (G'.Adj u ((N.port u).symm ⟨p, hp⟩).1) else false }

/-- The `uid` field of `mkLocalSubgraphInput`. -/
theorem mkLocalSubgraphInput_uid {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (G' : G.Subgraph) (u : V) :
    (mkLocalSubgraphInput N uid G' u).uid = uid u := rfl

/-- The `inV'` field of `mkLocalSubgraphInput`. -/
theorem mkLocalSubgraphInput_inV' {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (G' : G.Subgraph) (u : V) :
    (mkLocalSubgraphInput N uid G' u).inV' = (by classical exact decide (u ∈ G'.verts)) := rfl

/-- Boolean membership characterization of `(mkLocalSubgraphInput N uid G' u).inV'`. -/
theorem mkLocalSubgraphInput_inV'_eq_true {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (G' : G.Subgraph) (u : V) :
    (mkLocalSubgraphInput N uid G' u).inV' = true ↔ u ∈ G'.verts := by
  classical
  simp [mkLocalSubgraphInput]

/-- The `edgeInE'` field of `mkLocalSubgraphInput`. -/
theorem mkLocalSubgraphInput_edgeInE' {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (G' : G.Subgraph) (u : V) (p : ℕ) :
    (mkLocalSubgraphInput N uid G' u).edgeInE' p =
      (by
        classical
        exact if hp : p < G.degree u then
            decide (G'.Adj u ((N.port u).symm ⟨p, hp⟩).1)
          else false) := rfl

/-- Adjacency characterization of `(mkLocalSubgraphInput N uid G' u).edgeInE'` on a valid port. -/
theorem mkLocalSubgraphInput_edgeInE'_eq_true {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (G' : G.Subgraph) (u : V) (p : Fin (G.degree u)) :
    (mkLocalSubgraphInput N uid G' u).edgeInE' p.val = true ↔
      G'.Adj u ((N.port u).symm p).1 := by
  classical
  simp [mkLocalSubgraphInput, p.isLt]

/-- Construct the canonical `LocalMatchingInput` for a subgraph `G'` and matching `M` of `G'`. -/
@[expose] noncomputable def mkLocalMatchingInput {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (G' : G.Subgraph) (M : G.Subgraph) (u : V) :
    LocalMatchingInput := by
  classical
  let mport : Option ℕ :=
    if h : ∃ p : Fin (G.degree u), M.Adj u ((N.port u).symm p).1 then
      some (Classical.choose h).val
    else none
  exact
    { toLocalSubgraphInput := mkLocalSubgraphInput N uid G' u
      matchedPort := mport }

/-- The underlying `LocalSubgraphInput` of `mkLocalMatchingInput`. -/
theorem mkLocalMatchingInput_toLocalSubgraphInput {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (G' M : G.Subgraph) (u : V) :
    (mkLocalMatchingInput N uid G' M u).toLocalSubgraphInput =
      mkLocalSubgraphInput N uid G' u := rfl

/-- The `uid` field of `mkLocalMatchingInput`. -/
theorem mkLocalMatchingInput_uid {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (G' M : G.Subgraph) (u : V) :
    (mkLocalMatchingInput N uid G' M u).uid = uid u := rfl

/-- The `inV'` field of `mkLocalMatchingInput`. -/
theorem mkLocalMatchingInput_inV' {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (G' M : G.Subgraph) (u : V) :
    (mkLocalMatchingInput N uid G' M u).inV' = (by classical exact decide (u ∈ G'.verts)) := rfl

/-- The `edgeInE'` field of `mkLocalMatchingInput`. -/
theorem mkLocalMatchingInput_edgeInE' {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (G' M : G.Subgraph) (u : V) (p : ℕ) :
    (mkLocalMatchingInput N uid G' M u).edgeInE' p =
      (mkLocalSubgraphInput N uid G' u).edgeInE' p := rfl

/-- The `matchedPort` field of `mkLocalMatchingInput`. -/
theorem mkLocalMatchingInput_matchedPort {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (G' M : G.Subgraph) (u : V) :
    (mkLocalMatchingInput N uid G' M u).matchedPort =
      (by
        classical
        exact if h : ∃ p : Fin (G.degree u), M.Adj u ((N.port u).symm p).1 then
            some (Classical.choose h).val
          else none) := rfl

/-- Construct the canonical `LocalBipartiteMatchingInput` from a bipartition side function `side`
and matching `M` of `G`. -/
@[expose] noncomputable def mkLocalBipartiteMatchingInput {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) (uid : V → ℕ) (side : V → Bool) (M : G.Subgraph)
    (u : V) : LocalBipartiteMatchingInput := by
  classical
  let mport : Option ℕ :=
    if h : ∃ p : Fin (G.degree u), M.Adj u ((N.port u).symm p).1 then
      some (Classical.choose h).val
    else none
  exact { uid := uid u, side := side u, matchedPort := mport }

/-! ### Low-Diameter Graph Clustering Definitions (Section 2) -/

/-- Vertices belonging to some cluster under cluster assignment `cl : V → Option ℕ`. -/
@[expose] def clusteredVerts {V : Type*} (cl : V → Option ℕ) : Set V :=
  {v : V | (cl v).isSome}

/-- Total edge weight of all edges in `G`. -/
@[expose] def totalEdgeWeight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e

/-- Sum representation of `totalEdgeWeight`. -/
theorem totalEdgeWeight_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) :
    totalEdgeWeight G w = ∑ e ∈ G.edgeFinset, w e := rfl

/-- Total edge weight of edges whose both endpoints lie in clustered vertices `S = ⋃ S_i`. -/
@[expose] noncomputable def clusteredEdgeWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (cl : V → Option ℕ) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, (cl v).isSome), w e

/-- Sum representation of `clusteredEdgeWeight`. -/
theorem clusteredEdgeWeight_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (cl : V → Option ℕ) :
    clusteredEdgeWeight G w cl =
      (by classical exact ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, (cl v).isSome), w e) := rfl

/-- A clustering `cl` is `λ`-dense with respect to edge weights `w` if the total weight of edges
in `G[⋃ S_i]` is at least `λ * W`. -/
@[expose] def IsLambdaDense {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (lam : ℝ) (cl : V → Option ℕ) : Prop :=
  lam * totalEdgeWeight G w ≤ clusteredEdgeWeight G w cl

/-- Inequality characterization of `IsLambdaDense`. -/
theorem isLambdaDense_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (lam : ℝ) (cl : V → Option ℕ) :
    IsLambdaDense G w lam cl ↔ lam * totalEdgeWeight G w ≤ clusteredEdgeWeight G w cl := Iff.rfl

/-- A clustering `cl` is `h`-hop separated if any two nodes in distinct clusters have
hop-distance at least `h` in `G` (using `G.edist` so unreachable pairs have distance `⊤ ≥ h`). -/
@[expose] def IsHopSeparated {V : Type*} (G : SimpleGraph V) (h : ℕ) (cl : V → Option ℕ) : Prop :=
  ∀ u v : V, ∀ c₁ c₂ : ℕ, cl u = some c₁ → cl v = some c₂ → c₁ ≠ c₂ → (h : ℕ∞) ≤ G.edist u v

/-- A rooted spanning tree `T` in `G`, represented by its vertex set, root, parent map, and
depth function. -/
structure RoutingTree {V : Type*} (G : SimpleGraph V) where
  /-- Vertices spanned by the tree. -/
  nodes : Finset V
  /-- Root vertex of the tree (relevant when `nodes` is nonempty). -/
  root : V
  /-- Parent pointer in the tree (`none` at the root and outside `nodes`). -/
  parent : V → Option V
  /-- Depth from the root in the tree. -/
  depth : V → ℕ
  /-- Whenever `nodes` is nonempty, `root ∈ nodes`. -/
  root_mem : nodes.Nonempty → root ∈ nodes
  /-- The root has no parent. -/
  parent_root : parent root = none
  /-- The root has depth `0`. -/
  depth_root : depth root = 0
  /-- Every non-root tree vertex has a tree parent adjacent in `G` at depth `depth v - 1`. -/
  parent_spec : ∀ v ∈ nodes, v ≠ root →
    ∃ p ∈ nodes, parent v = some p ∧ G.Adj v p ∧ depth v = depth p + 1

/-- Whether edge `e` belongs to routing tree `T`. -/
@[expose] def RoutingTree.usesEdge {V : Type*} {G : SimpleGraph V} (T : RoutingTree G)
    (e : Sym2 V) : Prop :=
  ∃ u v : V, e = s(u, v) ∧ u ∈ T.nodes ∧ v ∈ T.nodes ∧
    (T.parent u = some v ∨ T.parent v = some u)

/-- A `(c, d)`-routable clustering of `G`: a clustering `cl` equipped with routing trees `T_i`
containing each cluster `S_i` of height at most `d` such that every edge of `G` belongs to at
most `c` trees. -/
structure RoutableClustering {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c d : ℕ) where
  /-- Cluster assignment `V → Option ℕ`. -/
  cluster : V → Option ℕ
  /-- Finite set of active cluster identifiers. -/
  clusterIds : Finset ℕ
  /-- Routing tree for each cluster identifier. -/
  tree : ℕ → RoutingTree G
  /-- Every assigned cluster ID belongs to `clusterIds`. -/
  mem_clusterIds : ∀ v cid, cluster v = some cid → cid ∈ clusterIds
  /-- Each cluster's routing tree contains all nodes of the cluster. -/
  subset_tree : ∀ v cid, cluster v = some cid → v ∈ (tree cid).nodes
  /-- Every routing tree has height at most `d`. -/
  height_le : ∀ cid ∈ clusterIds, ∀ v ∈ (tree cid).nodes, (tree cid).depth v ≤ d
  /-- Every edge of `G` is used by at most `c` routing trees. -/
  congestion_le : ∀ e ∈ G.edgeFinset,
    (by classical exact (clusterIds.filter fun cid ↦ (tree cid).usesEdge e).card) ≤ c

/-- In any `2`-hop separated clustering, no edge connects two distinct clusters. -/
theorem eq_of_adj_of_isHopSeparated_two {V : Type*} {G : SimpleGraph V} {cl : V → Option ℕ}
    (hsep : IsHopSeparated G 2 cl) {u v : V} (hadj : G.Adj u v) {c₁ c₂ : ℕ}
    (hu : cl u = some c₁) (hv : cl v = some c₂) : c₁ = c₂ := by
  by_contra hne
  have h2 := hsep u v c₁ c₂ hu hv hne
  have h1 : G.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.2 hadj
  rw [h1] at h2
  exact absurd h2 (by decide)

end Papers.arxiv_2011_10014
