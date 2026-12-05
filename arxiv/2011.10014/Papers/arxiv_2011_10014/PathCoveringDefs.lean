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

public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.PathCounting
public import Papers.arxiv_2011_10014.PathCountingCore
public import Papers.arxiv_2011_10014.PathCoveringCore

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic CONGEST Path-Covering Protocol Definitions (Lemmas 3.3 & 3.4)

Defines the deterministic `PortProtocol` combinators (`portSeq2`, `portPad`, `portSeqIdx`),
the 2-round matching-partner deletion and incident-edge cleanup protocol
(`deleteWithPartnerProtocol`), and the single-level, single-stage (`oneStageProtocol`), and
multi-stage (`multiStageProtocol`) short-augmenting-path covering protocols of Section 3.1 of
Faour–Kuhn (2020), together with their round-complexity bounds and structural invariants.
-/

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph

public section

/-! ### Deterministic Protocol Combinators (`portSeq2`, `portPad`, `portSeqIdx`) -/

/-- Sequential composition of two deterministic `PortProtocol`s `A` (`t₁` rounds) then `B`. -/
@[expose] def portSeq2 {I S₁ S₂ M O₁ O₂ : Type*}
    (A : PortProtocol I S₁ M O₁) (t₁ : ℕ) (B : PortProtocol O₁ S₂ M O₂) :
    PortProtocol I (S₁ × Option S₂) M O₂ where
  init d x := (A.init d x, if t₁ = 0 then some (B.init d (A.output (A.init d x))) else none)
  send r d st p :=
    if r < t₁ then A.send r d st.1 p
    else match st.2 with
      | some s₂ => B.send (r - t₁) d s₂ p
      | none => A.send r d st.1 p
  recv r d st inc :=
    if r < t₁ then
      let s₁' := A.recv r d st.1 inc
      if r + 1 = t₁ then (s₁', some (B.init d (A.output s₁'))) else (s₁', none)
    else match st.2 with
      | some s₂ => (st.1, some (B.recv (r - t₁) d s₂ inc))
      | none => st
  output st :=
    match st.2 with
    | some s₂ => B.output s₂
    | none => B.output (B.init 0 (A.output st.1))

private theorem portSeq2_send_lt {I S₁ S₂ M O₁ O₂ : Type*} (A : PortProtocol I S₁ M O₁)
    {t₁ r : ℕ} (hr : r < t₁) (B : PortProtocol O₁ S₂ M O₂) (d : ℕ) (st : S₁ × Option S₂)
    (p : Fin d) :
    (portSeq2 A t₁ B).send r d st p = A.send r d st.1 p := by
  dsimp only [portSeq2]; simp only [hr, ↓reduceIte]

private theorem portSeq2_send_ge_some {I S₁ S₂ M O₁ O₂ : Type*} (A : PortProtocol I S₁ M O₁)
    {t₁ r : ℕ} (hr : ¬ r < t₁) (B : PortProtocol O₁ S₂ M O₂) (d : ℕ) (s₁ : S₁) (s₂ : S₂)
    (p : Fin d) :
    (portSeq2 A t₁ B).send r d (s₁, some s₂) p = B.send (r - t₁) d s₂ p := by
  dsimp only [portSeq2]; simp only [hr, ↓reduceIte]

private theorem portSeq2_recv_lt {I S₁ S₂ M O₁ O₂ : Type*} (A : PortProtocol I S₁ M O₁)
    {t₁ r : ℕ} (hr : r < t₁) (B : PortProtocol O₁ S₂ M O₂) (d : ℕ) (st : S₁ × Option S₂)
    (inc : Fin d → M) :
    (portSeq2 A t₁ B).recv r d st inc =
      let s₁' := A.recv r d st.1 inc
      if r + 1 = t₁ then (s₁', some (B.init d (A.output s₁'))) else (s₁', none) := by
  dsimp only [portSeq2]; simp only [hr, ↓reduceIte]

private theorem portSeq2_recv_ge_some {I S₁ S₂ M O₁ O₂ : Type*} (A : PortProtocol I S₁ M O₁)
    {t₁ r : ℕ} (hr : ¬ r < t₁) (B : PortProtocol O₁ S₂ M O₂) (d : ℕ) (s₁ : S₁) (s₂ : S₂)
    (inc : Fin d → M) :
    (portSeq2 A t₁ B).recv r d (s₁, some s₂) inc = (s₁, some (B.recv (r - t₁) d s₂ inc)) := by
  dsimp only [portSeq2]; simp only [hr, ↓reduceIte]

private theorem portSeq2_state_lt {V I S₁ S₂ M O₁ O₂ : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G)
    (A : PortProtocol I S₁ M O₁) (t₁ : ℕ) (B : PortProtocol O₁ S₂ M O₂) (x : V → I) :
    ∀ r < t₁, ∀ u, (portSeq2 A t₁ B).state N x r u = (A.state N x r u, none) := by
  intro r
  induction r with
  | zero =>
    intro hr u
    change (A.init (G.degree u) (x u), if t₁ = 0 then _ else none) = _
    simp [show t₁ ≠ 0 by omega, PortProtocol.state_zero]
  | succ r ih =>
    intro hr u
    have hlt : r < t₁ := by omega
    have hne : r + 1 ≠ t₁ := by omega
    rw [PortProtocol.state_succ, portSeq2_recv_lt A hlt, ih hlt u]
    simp only [hne, ↓reduceIte, portSeq2_send_lt A hlt, ih hlt]
    rw [PortProtocol.state_succ]

private theorem portSeq2_state_ge {V I S₁ S₂ M O₁ O₂ : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G)
    (A : PortProtocol I S₁ M O₁) (t₁ : ℕ) (B : PortProtocol O₁ S₂ M O₂) (x : V → I) :
    ∀ r u, (portSeq2 A t₁ B).state N x (t₁ + r) u =
      (A.state N x t₁ u, some (B.state N (A.run N x t₁) r u)) := by
  intro r
  induction r with
  | zero =>
    intro u
    rw [Nat.add_zero]
    cases t₁ with
    | zero => rfl
    | succ t =>
      have hlt : t < t + 1 := Nat.lt_succ_self t
      rw [PortProtocol.state_succ, portSeq2_recv_lt A hlt,
        portSeq2_state_lt N A (t + 1) B x t hlt u]
      simp only [↓reduceIte, portSeq2_send_lt A hlt, portSeq2_state_lt N A (t + 1) B x t hlt]
      rfl
  | succ r ih =>
    intro u
    have hlt : ¬ t₁ + r < t₁ := by omega
    rw [← Nat.add_assoc, PortProtocol.state_succ, ih u, portSeq2_recv_ge_some A hlt]
    simp only [Nat.add_sub_cancel_left, ih, portSeq2_send_ge_some A hlt]
    rw [PortProtocol.state_succ]

/-- Output characterization of `portSeq2`. -/
theorem portSeq2_run {V I S₁ S₂ M O₁ O₂ : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (A : PortProtocol I S₁ M O₁) (t₁ : ℕ) (B : PortProtocol O₁ S₂ M O₂)
    (x : V → I) (t₂ : ℕ) :
    (portSeq2 A t₁ B).run N x (t₁ + t₂) = B.run N (A.run N x t₁) t₂ := by
  funext u
  change (portSeq2 A t₁ B).output ((portSeq2 A t₁ B).state N x (t₁ + t₂) u) = _
  rw [portSeq2_state_ge]
  rfl

/-- Freeze a `PortProtocol` after `T` rounds so it idles on rounds `≥ T`. -/
@[expose] def portPad {I S M O : Type*} (T : ℕ) (P : PortProtocol I S M O) :
    PortProtocol I S M O where
  init := P.init
  send := P.send
  recv r d s inc := if r < T then P.recv r d s inc else s
  output := P.output

private theorem portPad_recv_lt {I S M O : Type*} {T r : ℕ} (hr : r < T)
    (P : PortProtocol I S M O) (d : ℕ) (s : S) (inc : Fin d → M) :
    (portPad T P).recv r d s inc = P.recv r d s inc := by
  dsimp only [portPad]; simp only [hr, ↓reduceIte]

private theorem portPad_recv_ge {I S M O : Type*} {T r : ℕ} (hr : ¬ r < T)
    (P : PortProtocol I S M O) (d : ℕ) (s : S) (inc : Fin d → M) :
    (portPad T P).recv r d s inc = s := by
  dsimp only [portPad]; simp only [hr, ↓reduceIte]

/-- Running `portPad T P` for `T' ≥ T` rounds produces the same output as `P.run N x T`. -/
theorem portPad_run {V I S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {T T' : ℕ} (hT : T ≤ T') (P : PortProtocol I S M O) (x : V → I) :
    (portPad T P).run N x T' = P.run N x T := by
  have hle : ∀ r ≤ T, ∀ u, (portPad T P).state N x r u = P.state N x r u := by
    intro r
    induction r with
    | zero => intro _ u; rfl
    | succ r ih =>
      intro hr u
      have hlt : r < T := by omega
      rw [PortProtocol.state_succ, portPad_recv_lt hlt, PortProtocol.state_succ]
      simp only [ih (by omega)]
      rfl
  have hge : ∀ k u, (portPad T P).state N x (T + k) u = P.state N x T u := by
    intro k
    induction k with
    | zero => intro u; rw [Nat.add_zero]; exact hle T le_rfl u
    | succ k ih =>
      intro u
      rw [← Nat.add_assoc, PortProtocol.state_succ, portPad_recv_ge (by omega)]
      exact ih u
  funext u
  change P.output ((portPad T P).state N x T' u) = P.output (P.state N x T u)
  rw [show T' = T + (T' - T) by omega, hge]

/-- Sequential composition of an indexed family `P : ℕ → PortProtocol I S M I`, running each
protocol `P k` for `T` rounds and feeding its output into `P (k + 1)`. -/
@[expose] def portSeqIdx {I S M : Type*} (T : ℕ) (P : ℕ → PortProtocol I S M I) :
    PortProtocol I (I × S) M I where
  init d x := (x, (P 0).init d x)
  send r d cs p := (P (r / T)).send (r % T) d cs.2 p
  recv r d cs inc :=
    let s' := (P (r / T)).recv (r % T) d cs.2 inc
    if (r + 1) % T = 0 then
      let y := (P (r / T)).output s'
      (y, (P ((r + 1) / T)).init d y)
    else (cs.1, s')
  output cs := cs.1

private theorem portSeqIdx_send {I S M : Type*} (T : ℕ) (P : ℕ → PortProtocol I S M I)
    (r d : ℕ) (cs : I × S) (p : Fin d) :
    (portSeqIdx T P).send r d cs p = (P (r / T)).send (r % T) d cs.2 p := rfl

private theorem portSeqIdx_recv_ne {I S M : Type*} {T r : ℕ} (hmod : (r + 1) % T ≠ 0)
    (P : ℕ → PortProtocol I S M I) (d : ℕ) (cs : I × S) (inc : Fin d → M) :
    (portSeqIdx T P).recv r d cs inc = (cs.1, (P (r / T)).recv (r % T) d cs.2 inc) := by
  dsimp only [portSeqIdx]; simp only [hmod, ↓reduceIte]

private theorem portSeqIdx_recv_eq {I S M : Type*} {T r : ℕ} (hmod : (r + 1) % T = 0)
    (P : ℕ → PortProtocol I S M I) (d : ℕ) (cs : I × S) (inc : Fin d → M) :
    (portSeqIdx T P).recv r d cs inc =
      let y := (P (r / T)).output ((P (r / T)).recv (r % T) d cs.2 inc)
      (y, (P ((r + 1) / T)).init d y) := by
  dsimp only [portSeqIdx]; simp only [hmod, ↓reduceIte]

/-- Reference fold of `m` steps of `P 0, ..., P (m - 1)` for `T` rounds each. -/
@[expose] def seqIdxRun {V I S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (T : ℕ) (P : ℕ → PortProtocol I S M I) (x : V → I) : ℕ → (V → I)
  | 0 => x
  | m + 1 => (P m).run N (seqIdxRun N T P x m) T

/-- Zero-step equation for `seqIdxRun`. -/
theorem seqIdxRun_zero {V I S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (T : ℕ) (P : ℕ → PortProtocol I S M I) (x : V → I) :
    seqIdxRun N T P x 0 = x := rfl

/-- Successor-step equation for `seqIdxRun`. -/
theorem seqIdxRun_succ {V I S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (T : ℕ) (P : ℕ → PortProtocol I S M I) (x : V → I) (m : ℕ) :
    seqIdxRun N T P x (m + 1) = (P m).run N (seqIdxRun N T P x m) T := rfl

/-- After `m * T` rounds (`T > 0`), `portSeqIdx T P` outputs `seqIdxRun N T P x m`. -/
theorem portSeqIdx_run {V I S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {T : ℕ} (hT : 0 < T) (P : ℕ → PortProtocol I S M I) (x : V → I) :
    ∀ m, (portSeqIdx T P).run N x (m * T) = seqIdxRun N T P x m := by
  have hst : ∀ m u, (portSeqIdx T P).state N x (m * T) u =
      (seqIdxRun N T P x m u, (P m).init (G.degree u) (seqIdxRun N T P x m u)) := by
    intro m
    induction m with
    | zero =>
      intro u
      rw [Nat.zero_mul, PortProtocol.state_zero]
      rfl
    | succ m ih =>
      have hsub : ∀ r < T, ∀ u, (portSeqIdx T P).state N x (m * T + r) u =
          (seqIdxRun N T P x m u, (P m).state N (seqIdxRun N T P x m) r u) := by
        intro r
        induction r with
        | zero =>
          intro _ u
          rw [Nat.add_zero, PortProtocol.state_zero]
          exact ih u
        | succ r ihr =>
          intro hr u
          have hr_lt : r < T := by omega
          have hdiv : (m * T + r) / T = m := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt hr_lt, zero_add]
          have hmod : (m * T + r) % T = r := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          have hmod1 : (m * T + r + 1) % T ≠ 0 := by
            have : (m * T + r + 1) % T = r + 1 := by
              rw [show m * T + r + 1 = (r + 1) + m * T by omega, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt hr]
            omega
          rw [← Nat.add_assoc, PortProtocol.state_succ, portSeqIdx_recv_ne hmod1, ihr hr_lt u]
          simp only [portSeqIdx_send, ihr hr_lt, hdiv, hmod]
          rw [PortProtocol.state_succ]
      intro u
      have hlast : (m + 1) * T = m * T + (T - 1) + 1 := by
        rw [Nat.add_mul, one_mul]; omega
      have hlt : T - 1 < T := by omega
      have hdiv : (m * T + (T - 1)) / T = m := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt hlt, zero_add]
      have hmod : (m * T + (T - 1)) % T = T - 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have hmod1 : (m * T + (T - 1) + 1) % T = 0 := by
        rw [← hlast, Nat.mul_mod_left]
      have hdiv1 : (m * T + (T - 1) + 1) / T = m + 1 := by
        rw [← hlast, Nat.mul_div_cancel _ hT]
      rw [hlast, PortProtocol.state_succ, portSeqIdx_recv_eq hmod1, hsub (T - 1) hlt u]
      simp only [portSeqIdx_send, hsub (T - 1) hlt, hdiv, hmod, hdiv1]
      have hT_eq : T - 1 + 1 = T := by omega
      have hstep_eq : (P m).recv (T - 1) (G.degree u)
            ((P m).state N (seqIdxRun N T P x m) (T - 1) u)
            (fun p ↦ (P m).send (T - 1) (G.degree ((N.port u).symm p).1)
              ((P m).state N (seqIdxRun N T P x m) (T - 1) ((N.port u).symm p).1)
              (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)) =
          (P m).state N (seqIdxRun N T P x m) T u := by
        have h1 := (PortProtocol.state_succ (P m) N (seqIdxRun N T P x m) (T - 1) u).symm
        rw [hT_eq] at h1
        exact h1
      rw [hstep_eq]
      rfl
  intro m
  funext u
  change ((portSeqIdx T P).state N x (m * T) u).1 = seqIdxRun N T P x m u
  rw [hst m u]

/-! ### 2-Round Partner Deletion & Edge-Cleanup Protocol -/

/-- Canonical `PathCountInput` for subgraph `H`, bipartition `side`, and port matching
`matchedPort`. -/
@[expose] noncomputable def mkPathCountInput {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (H : G.Subgraph) (side : V → Bool)
    (matchedPort : V → Option ℕ) (u : V) : PathCountInput where
  sub := mkLocalSubgraphInput N uid H u
  side := side u
  matchedPort := matchedPort u

/-- The `sub` field of `mkPathCountInput`. -/
theorem mkPathCountInput_sub {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (H : G.Subgraph) (side : V → Bool)
    (matchedPort : V → Option ℕ) (u : V) :
    (mkPathCountInput N uid H side matchedPort u).sub = mkLocalSubgraphInput N uid H u := rfl

/-- The `side` field of `mkPathCountInput`. -/
theorem mkPathCountInput_side {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (H : G.Subgraph) (side : V → Bool)
    (matchedPort : V → Option ℕ) (u : V) :
    (mkPathCountInput N uid H side matchedPort u).side = side u := rfl

/-- The `matchedPort` field of `mkPathCountInput`. -/
theorem mkPathCountInput_matchedPort {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (H : G.Subgraph) (side : V → Bool)
    (matchedPort : V → Option ℕ) (u : V) :
    (mkPathCountInput N uid H side matchedPort u).matchedPort = matchedPort u := rfl

/-- Local state for the 2-round matching-partner deletion and incident-edge cleanup protocol. -/
structure DelPartnerState where
  /-- Current local subgraph, bipartition, and matching input. -/
  inp : PathCountInput
  /-- Whether this vertex is marked for deletion (selected or matched partner of selected). -/
  del : Bool

/-- 2-round `CONGEST` protocol (`2 ≤ 2 ^ B`): given `(inp, sel)` at each vertex, marks every
selected vertex and its matching partner for deletion (round 0), then informs all neighbors so
deleted vertices and incident edges are removed from `PathCountInput` (round 1). -/
@[expose] def deleteWithPartnerProtocol (B : ℕ) (hB : 2 ≤ 2 ^ B) :
    CongestProtocol B (PathCountInput × Bool) DelPartnerState PathCountInput where
  init _ x := { inp := x.1, del := x.2 }
  send r _ s p :=
    if r = 0 then
      if s.del && (s.inp.matchedPort == some p.val) then ⟨1, by omega⟩ else ⟨0, by omega⟩
    else if r = 1 then
      if s.del then ⟨1, by omega⟩ else ⟨0, by omega⟩
    else ⟨0, by omega⟩
  recv r deg s inc :=
    if r = 0 then
      let partnerDel := (List.finRange deg).any fun p ↦
        (s.inp.matchedPort == some p.val) && ((inc p).val == 1)
      { s with del := s.del || partnerDel }
    else if r = 1 then
      if s.del then
        { s with
          inp := { s.inp with
            sub := { s.inp.sub with inV' := false, edgeInE' := fun _ ↦ false }
            matchedPort := none } }
      else
        { s with
          inp := { s.inp with
            sub := { s.inp.sub with
              edgeInE' := fun q ↦
                if hq : q < deg then s.inp.sub.edgeInE' q && !((inc ⟨q, hq⟩).val == 1)
                else false } } }
    else s
  output s := s.inp

private theorem delPartner_send_0 {B : ℕ} (hB : 2 ≤ 2 ^ B) (d : ℕ) (s : DelPartnerState)
    (p : Fin d) :
    ((deleteWithPartnerProtocol B hB).send 0 d s p).val =
      if s.del && (s.inp.matchedPort == some p.val) then 1 else 0 := by
  dsimp only [deleteWithPartnerProtocol]; simp only [↓reduceIte]; split_ifs <;> rfl

private theorem delPartner_send_1 {B : ℕ} (hB : 2 ≤ 2 ^ B) (d : ℕ) (s : DelPartnerState)
    (p : Fin d) :
    ((deleteWithPartnerProtocol B hB).send 1 d s p).val = if s.del then 1 else 0 := by
  dsimp only [deleteWithPartnerProtocol]; simp only [Nat.one_ne_zero, ↓reduceIte]; split_ifs <;> rfl

private theorem delPartner_recv_0 {B : ℕ} (hB : 2 ≤ 2 ^ B) (deg : ℕ) (s : DelPartnerState)
    (inc : Fin deg → Fin (2 ^ B)) :
    (deleteWithPartnerProtocol B hB).recv 0 deg s inc =
      { s with del := s.del || (List.finRange deg).any fun p ↦
          (s.inp.matchedPort == some p.val) && ((inc p).val == 1) } := rfl

private theorem delPartner_recv_1_inp {B : ℕ} (hB : 2 ≤ 2 ^ B) (deg : ℕ) (s : DelPartnerState)
    (inc : Fin deg → Fin (2 ^ B)) :
    ((deleteWithPartnerProtocol B hB).recv 1 deg s inc).inp =
      if s.del then
        { s.inp with
          sub := { s.inp.sub with inV' := false, edgeInE' := fun _ ↦ false }
          matchedPort := none }
      else
        { s.inp with
          sub := { s.inp.sub with
            edgeInE' := fun q ↦
              if hq : q < deg then s.inp.sub.edgeInE' q && !((inc ⟨q, hq⟩).val == 1)
              else false } } := by
  dsimp only [deleteWithPartnerProtocol]; simp only [Nat.one_ne_zero, ↓reduceIte]; split_ifs <;> rfl

/-- Deleting a matching-closed set `S` preserves `IsValidPortMatching` when setting `matchedPort`
to `none` on `S`. -/
theorem isValidPortMatching_deleteVerts {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {H : G.Subgraph} {matchedPort : V → Option ℕ}
    (hvalid : IsValidPortMatching N H matchedPort) {S : Set V}
    (hcl : IsMatchingClosed (portMatchingSubgraph N H matchedPort hvalid) S)
    [DecidablePred (· ∈ S)] :
    IsValidPortMatching N (deleteVertsSubgraph H S)
      (fun v ↦ if v ∈ S then none else matchedPort v) := by
  intro u p hp
  by_cases huS : u ∈ S
  · simp [huS] at hp
  · simp only [huS, ↓reduceIte] at hp
    obtain ⟨hlt, hadj, hback⟩ := hvalid u p hp
    let w := ((N.port u).symm ⟨p, hlt⟩).1
    have hMadj : (portMatchingSubgraph N H matchedPort hvalid).Adj u w :=
      (portMatchingSubgraph_adj_port N hvalid u ⟨p, hlt⟩).2 hp
    have hwS : w ∉ S := fun hw ↦ huS ((hcl u w hMadj).2 hw)
    exact ⟨hlt, ⟨hadj, huS, hwS⟩, by simpa [w, hwS] using hback⟩

/-- `portMatchingSubgraph` after matching-closed deletion equals `deleteVertsMatching`. -/
theorem portMatchingSubgraph_deleteVerts {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {H : G.Subgraph} {matchedPort : V → Option ℕ}
    (hvalid : IsValidPortMatching N H matchedPort) {S : Set V}
    (hcl : IsMatchingClosed (portMatchingSubgraph N H matchedPort hvalid) S)
    [DecidablePred (· ∈ S)] :
    portMatchingSubgraph N (deleteVertsSubgraph H S)
      (fun v ↦ if v ∈ S then none else matchedPort v)
      (isValidPortMatching_deleteVerts N hvalid hcl) =
    deleteVertsMatching H (portMatchingSubgraph N H matchedPort hvalid) S := by
  ext u v
  · rw [mem_portMatchingSubgraph_verts, deleteVertsMatching_verts, Set.mem_sdiff,
      mem_portMatchingSubgraph_verts]
    by_cases hu : u ∈ S <;> simp [hu]
  · rw [portMatchingSubgraph_adj, deleteVertsMatching_adj, portMatchingSubgraph_adj]
    constructor
    · rintro ⟨p, hp, hpu⟩
      by_cases hu : u ∈ S
      · simp [hu] at hp
      · simp only [hu, ↓reduceIte] at hp
        have hMadj : (portMatchingSubgraph N H matchedPort hvalid).Adj u v := ⟨p, hp, hpu⟩
        have hv : v ∉ S := fun h ↦ hu ((hcl u v hMadj).2 h)
        exact ⟨⟨p, hp, hpu⟩, hu, hv⟩
    · rintro ⟨⟨p, hp, hpu⟩, hu, _⟩
      exact ⟨p, by simp [hu, hp], hpu⟩

/-- Specification of `deleteWithPartnerProtocol`: after 2 rounds, every node outputs the exact
canonical `PathCountInput` for `(H \ Del, M \ Del)` where `Del = expandCoverReps M {u | sel u}`. -/
theorem deleteWithPartnerProtocol_spec {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {B : ℕ} (hB : 2 ≤ 2 ^ B)
    (uid : V → ℕ) (H : G.Subgraph) (side : V → Bool)
    (matchedPort : V → Option ℕ) (hvalid : IsValidPortMatching N H matchedPort)
    (sel : V → Bool) :
    let M := portMatchingSubgraph N H matchedPort hvalid
    let Del : Set V := expandCoverReps M {u | sel u = true}
    let x : V → PathCountInput × Bool :=
      fun u ↦ (mkPathCountInput N uid H side matchedPort u, sel u)
    ∀ u, (deleteWithPartnerProtocol B hB).run N x 2 u =
      mkPathCountInput N uid (deleteVertsSubgraph H Del) side
        (fun v ↦ by classical exact if v ∈ Del then none else matchedPort v) u := by
  classical
  intro M Del x
  let P := deleteWithPartnerProtocol B hB
  have hr1 : ∀ u, (P.state N x 1 u).inp = (x u).1 ∧
      ((P.state N x 1 u).del = true ↔ u ∈ Del) := by
    intro u
    change ((P.state N x (0 + 1) u).inp = (x u).1) ∧
      ((P.state N x (0 + 1) u).del = true ↔ u ∈ Del)
    rw [PortProtocol.state_succ, delPartner_recv_0]
    refine ⟨rfl, ?_⟩
    change (sel u || (List.finRange (G.degree u)).any fun p ↦
        (matchedPort u == some p.val) &&
          ((P.send 0 (G.degree ((N.port u).symm p).1) (P.state N x 0 ((N.port u).symm p).1)
            (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)).val == 1)) = true ↔
        u ∈ Del
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      beq_iff_eq, Del, mem_expandCoverReps_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨p, hmp, hping⟩)
      · exact Or.inl h
      · right
        let w := ((N.port u).symm p).1
        have hMw : M.Adj u w := (portMatchingSubgraph_adj_port N hvalid u p).2 hmp
        rw [delPartner_send_0 hB] at hping
        split_ifs at hping with hc
        rw [Bool.and_eq_true] at hc
        exact ⟨w, hc.1, hMw.symm⟩
    · rintro (h | ⟨w, hselw, hMwu⟩)
      · exact Or.inl h
      · right
        let p : Fin (G.degree u) := N.port u ⟨w, H.adj_sub (M.adj_sub hMwu.symm)⟩
        have hpw : ((N.port u).symm p).1 = w := by simp [p]
        have hmp : matchedPort u = some p.val :=
          (portMatchingSubgraph_adj_port N hvalid u p).1 (by rw [hpw]; exact hMwu.symm)
        refine ⟨p, hmp, ?_⟩
        obtain ⟨_, _, hback⟩ := hvalid u p.val hmp
        rw [delPartner_send_0 hB]
        have hcond : ((P.state N x 0 ((N.port u).symm p).1).del &&
            ((P.state N x 0 ((N.port u).symm p).1).inp.matchedPort ==
              some (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩).val)) = true := by
          change (sel ((N.port u).symm p).1 &&
              (matchedPort ((N.port u).symm p).1 ==
                some (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩).val)) = true
          rw [Bool.and_eq_true, beq_iff_eq]
          refine ⟨hpw ▸ hselw, ?_⟩
          simpa [p] using hback
        simp only [hcond, ↓reduceIte]
  intro u
  change (P.state N x (1 + 1) u).inp = _
  rw [PortProtocol.state_succ, delPartner_recv_1_inp, (hr1 u).1]
  have hping_iff : ∀ p : Fin (G.degree u),
      ((P.send 1 (G.degree ((N.port u).symm p).1) (P.state N x 1 ((N.port u).symm p).1)
        (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)).val == 1) =
      decide (((N.port u).symm p).1 ∈ Del) := by
    intro p
    rw [delPartner_send_1 hB]
    by_cases hw : ((N.port u).symm p).1 ∈ Del
    · have hdw : (P.state N x 1 ((N.port u).symm p).1).del = true := (hr1 _).2.2 hw
      simp [hdw, hw]
    · have hdw : (P.state N x 1 ((N.port u).symm p).1).del = false :=
        Bool.eq_false_iff.2 fun h ↦ hw ((hr1 _).2.1 h)
      simp [hdw, hw]
  by_cases hu : u ∈ Del
  · have hdu : (P.state N x 1 u).del = true := (hr1 u).2.2 hu
    rw [hdu]
    simp only [↓reduceIte]
    refine PathCountInput.ext ?_ rfl
      (by dsimp only; rw [mkPathCountInput_matchedPort, ite_eq_left hu])
    refine LocalSubgraphInput.ext rfl ?_ ?_
    · dsimp only
      rw [mkPathCountInput_sub, mkLocalSubgraphInput_inV', deleteVertsSubgraph_verts]
      simp [hu]
    · funext q
      dsimp only
      rw [mkPathCountInput_sub, mkLocalSubgraphInput_edgeInE']
      by_cases hq : q < G.degree u
      · simp [hq, deleteVertsSubgraph_adj, hu]
      · simp [hq]
  · have hdu : (P.state N x 1 u).del = false := Bool.eq_false_iff.2 fun h ↦ hu ((hr1 u).2.1 h)
    rw [hdu]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine PathCountInput.ext ?_ rfl
      (by dsimp only [x]; rw [mkPathCountInput_matchedPort, mkPathCountInput_matchedPort,
        ite_eq_right hu])
    refine LocalSubgraphInput.ext rfl ?_ ?_
    · dsimp only [x]
      rw [mkPathCountInput_sub, mkPathCountInput_sub, mkLocalSubgraphInput_inV',
        mkLocalSubgraphInput_inV', deleteVertsSubgraph_verts]
      simp [hu]
    · funext q
      dsimp only
      conv_rhs => rw [mkPathCountInput_sub, mkLocalSubgraphInput_edgeInE']
      by_cases hq : q < G.degree u
      · simp only [hq, ↓reduceDIte]
        have hp := hping_iff ⟨q, hq⟩
        have hedge : ((x u).1).sub.edgeInE' q = decide (H.Adj u ((N.port u).symm ⟨q, hq⟩).1) := by
          change (mkLocalSubgraphInput N uid H u).edgeInE' q = _
          rw [mkLocalSubgraphInput_edgeInE']; simp [hq]
        change (((x u).1).sub.edgeInE' q && !((P.send 1 _ _ _).val == 1)) = _
        rw [hedge, hp]
        rw [deleteVertsSubgraph_adj]
        by_cases hadj : H.Adj u ((N.port u).symm ⟨q, hq⟩).1 <;>
          by_cases hw : ((N.port u).symm ⟨q, hq⟩).1 ∈ Del <;> simp [hadj, hw, hu]
      · simp [hq]

/-! ### Single-Level, Single-Stage (Lemma 3.3), and Multi-Stage (Lemma 3.4) Protocols -/

/-- Local selection predicate at `(targetLayer, τ)` after running `pathCountProtocol`. -/
@[expose] def levelSelected (targetLayer τ : ℕ) (inp : PathCountInput)
    (res : Option ℕ × ℕ) : Bool :=
  inp.sub.inV' && (res.1 == some targetLayer) && decide (τ ≤ res.2) &&
    (inp.matchedPort.isNone || inp.side)

/-- Boolean characterization of `levelSelected`. -/
theorem levelSelected_eq (targetLayer τ : ℕ) (inp : PathCountInput) (res : Option ℕ × ℕ) :
    levelSelected targetLayer τ inp res =
      (inp.sub.inV' && (res.1 == some targetLayer) && decide (τ ≤ res.2) &&
        (inp.matchedPort.isNone || inp.side)) := rfl

/-- Single-level step protocol (`2 * d^2 + d + 2` rounds): counts length-`d` augmenting paths via
`pathCountProtocol`, selects cover representatives at `targetLayer` with count `≥ τ`, and deletes
selected vertices together with their matching partners and incident edges. -/
@[expose] def oneLevelProtocol (Δ d B : ℕ) (hfit : Δ + 2 ≤ 2 ^ B)
    (targetLayer τ : ℕ) :=
  portSeq2
    (portCarry (pathCountProtocol Δ d B hfit))
    (2 * d ^ 2 + d)
    (portComapInput
      (fun p : PathCountInput × (Option ℕ × ℕ) ↦ (p.1, levelSelected targetLayer τ p.1 p.2))
      (deleteWithPartnerProtocol B (by omega)))

/-- `oneLevelProtocol` takes `2 * d ^ 2 + d + 2` rounds and takes a `PathCountInput` directly. -/
@[expose] def oneLevelStep (Δ d B : ℕ) (hfit : Δ + 2 ≤ 2 ^ B) (targetLayer τ : ℕ) :=
  portComapInput (fun inp : PathCountInput ↦ (inp, inp))
    (oneLevelProtocol Δ d B hfit targetLayer τ)

/-- Exact run equation for `oneLevelStep`. -/
theorem oneLevelStep_run {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (Δ d B : ℕ) (hfit : Δ + 2 ≤ 2 ^ B) (targetLayer τ : ℕ)
    (x : V → PathCountInput) :
    (oneLevelStep Δ d B hfit targetLayer τ).run N x (2 * d ^ 2 + d + 2) =
      (deleteWithPartnerProtocol B (by omega)).run N
        (fun u ↦ (x u, levelSelected targetLayer τ (x u)
          ((pathCountProtocol Δ d B hfit).run N x (2 * d ^ 2 + d) u))) 2 := by
  funext u
  dsimp only [oneLevelStep, oneLevelProtocol]
  rw [portComapInput_run, portSeq2_run, portComapInput_run]
  have hf :
      ((fun p : PathCountInput × (Option ℕ × ℕ) ↦ (p.1, levelSelected targetLayer τ p.1 p.2)) ∘
        (portCarry (pathCountProtocol Δ d B hfit)).run N ((fun inp ↦ (inp, inp)) ∘ x)
          (2 * d ^ 2 + d)) =
      (fun w ↦ (x w, levelSelected targetLayer τ (x w)
        ((pathCountProtocol Δ d B hfit).run N x (2 * d ^ 2 + d) w))) := by
    funext w
    dsimp only [Function.comp_apply]
    rw [portCarry_run]
    rfl
  rw [hf]

/-- Number of threshold phases in one stage for maximum degree `Δ` and odd length `d`. -/
@[expose] def stagePhases (Δ d : ℕ) : ℕ :=
  Nat.clog 2 (Δ ^ d + 1)

/-- Formula for `stagePhases`. -/
theorem stagePhases_eq (Δ d : ℕ) : stagePhases Δ d = Nat.clog 2 (Δ ^ d + 1) := rfl

/-- Number of alternating cover-item levels in one stage for odd length `d`: `(d + 3) / 2`. -/
@[expose] def stageLevels (d : ℕ) : ℕ :=
  (d + 3) / 2

/-- Formula for `stageLevels`. -/
theorem stageLevels_eq (d : ℕ) : stageLevels d = (d + 3) / 2 := rfl

/-- Total level-iterations in one stage: `stagePhases Δ d * stageLevels d`. -/
@[expose] def stageSteps (Δ d : ℕ) : ℕ :=
  stagePhases Δ d * stageLevels d

/-- Formula for `stageSteps`. -/
theorem stageSteps_eq (Δ d : ℕ) : stageSteps Δ d = stagePhases Δ d * stageLevels d := rfl

/-- Alternating BFS layer targeted at step `s` within a stage of odd length `d`. -/
@[expose] def levelOfStep (d s : ℕ) : ℕ :=
  let t := s % stageLevels d
  if t = 0 then 0 else 2 * t - 1

/-- Formula for `levelOfStep`. -/
theorem levelOfStep_eq (d s : ℕ) :
    levelOfStep d s = if s % stageLevels d = 0 then 0 else 2 * (s % stageLevels d) - 1 := rfl

/-- Power-of-2 path-count threshold at step `s` within a stage for `(Δ, d)`. -/
@[expose] def threshOfStep (Δ d s : ℕ) : ℕ :=
  2 ^ (stagePhases Δ d - 1 - s / stageLevels d)

/-- Formula for `threshOfStep`. -/
theorem threshOfStep_eq (Δ d s : ℕ) :
    threshOfStep Δ d s = 2 ^ (stagePhases Δ d - 1 - s / stageLevels d) := rfl

/-- Total `CONGEST` rounds for one stage of odd length `d` and max degree `Δ`. -/
@[expose] def stageRounds (Δ d : ℕ) : ℕ :=
  stageSteps Δ d * (2 * d ^ 2 + d + 2)

/-- Formula for `stageRounds`. -/
theorem stageRounds_eq (Δ d : ℕ) : stageRounds Δ d = stageSteps Δ d * (2 * d ^ 2 + d + 2) := rfl

/-- Single-stage path-covering `CONGEST` protocol (Lemma 3.3) eliminating all augmenting paths of
length `d` in `stageRounds Δ d = O(d^4 log Δ)` rounds. -/
@[expose] def oneStageProtocol (Δ d B : ℕ) (hfit : Δ + 2 ≤ 2 ^ B) :=
  portSeqIdx (2 * d ^ 2 + d + 2)
    (fun s ↦ oneLevelStep Δ d B hfit (levelOfStep d s) (threshOfStep Δ d s))

/-- `stageRounds Δ d` is monotone in `d ≥ 1`. -/
theorem stageRounds_mono (Δ : ℕ) {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (h : d₁ ≤ d₂) :
    stageRounds Δ d₁ ≤ stageRounds Δ d₂ := by
  have hpow : Δ ^ d₁ ≤ Δ ^ d₂ := by
    cases Δ with
    | zero =>
      rw [zero_pow (by omega), zero_pow (by omega)]
    | succ m => exact Nat.pow_le_pow_right (Nat.succ_pos m) h
  have hph : stagePhases Δ d₁ ≤ stagePhases Δ d₂ :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right hpow 1)
  have hlv : stageLevels d₁ ≤ stageLevels d₂ := Nat.div_le_div_right (by omega)
  have hst : stageSteps Δ d₁ ≤ stageSteps Δ d₂ := Nat.mul_le_mul hph hlv
  have hrd : 2 * d₁ ^ 2 + d₁ + 2 ≤ 2 * d₂ ^ 2 + d₂ + 2 := by nlinarith
  exact Nat.mul_le_mul hst hrd

/-- Explicit `O(d^4 log Δ)` upper bound on `stageRounds Δ d`:
`stageRounds Δ d ≤ (d * ⌈log₂ (Δ + 1)⌉ + 1) * ((d + 3) / 2) * (2 * d^2 + d + 2)`. -/
theorem stageRounds_le (Δ d : ℕ) :
    stageRounds Δ d ≤
      (d * Nat.clog 2 (Δ + 1) + 1) * ((d + 3) / 2) * (2 * d ^ 2 + d + 2) := by
  have hph : stagePhases Δ d ≤ d * Nat.clog 2 (Δ + 1) + 1 := by
    unfold stagePhases
    rw [Nat.clog_le_iff_le_pow one_lt_two]
    have hbase : Δ + 1 ≤ 2 ^ Nat.clog 2 (Δ + 1) := Nat.le_pow_clog one_lt_two (Δ + 1)
    have hpow : Δ ^ d ≤ (2 ^ Nat.clog 2 (Δ + 1)) ^ d :=
      Nat.pow_le_pow_left (by omega) d
    rw [← pow_mul, mul_comm] at hpow
    have h1 : 1 ≤ 2 ^ (d * Nat.clog 2 (Δ + 1)) := Nat.one_le_two_pow
    calc Δ ^ d + 1 ≤ 2 ^ (d * Nat.clog 2 (Δ + 1)) + 2 ^ (d * Nat.clog 2 (Δ + 1)) := by omega
      _ = 2 ^ (d * Nat.clog 2 (Δ + 1) + 1) := by rw [pow_succ, mul_two]
  unfold stageRounds stageSteps stageLevels
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hph)

/-- Multi-stage path-covering `CONGEST` protocol (Lemma 3.4) iterating `oneStageProtocol` over odd
lengths `d = 1, 3, ..., 2k - 1` (each padded to `stageRounds Δ (2 * k - 1) + 1` rounds). -/
@[expose] def multiStageProtocol (Δ k B : ℕ) (hfit : Δ + 2 ≤ 2 ^ B) :=
  portSeqIdx (stageRounds Δ (2 * k - 1) + 1)
    (fun j ↦ portPad (stageRounds Δ (2 * j + 1)) (oneStageProtocol Δ (2 * j + 1) B hfit))

/-- Total `CONGEST` rounds for `multiStageProtocol Δ k B hfit`:
`k * (stageRounds Δ (2 * k - 1) + 1) = O(k^5 log Δ)`. -/
@[expose] def multiStageRounds (Δ k : ℕ) : ℕ :=
  k * (stageRounds Δ (2 * k - 1) + 1)

/-- Formula for `multiStageRounds`. -/
theorem multiStageRounds_eq (Δ k : ℕ) :
    multiStageRounds Δ k = k * (stageRounds Δ (2 * k - 1) + 1) := rfl

end

end Papers.arxiv_2011_10014
