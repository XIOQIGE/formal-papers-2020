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
public import Papers.arxiv_2011_10014.PushRelabelCore

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.Product
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Maximal Matching in the CONGEST Model

Implements a self-contained 1-bit, 3-round-per-phase randomized `CONGEST` maximal-matching
protocol (Israeli–Itai / Luby style) working on arbitrary subgraphs `H` of `G` without requiring
a bipartition.

## Main definitions

* `Papers.arxiv_2011_10014.MMLoopInput`, `MMPhaseState`: local state of the 3-round randomized
  maximal-matching phase.
* `Papers.arxiv_2011_10014.mmPhaseRaw`, `randMaximalMatchingProtocol`: 1-bit `CONGEST`
  randomized maximal-matching protocol (widened to any `B ≥ 1`).
* `Papers.arxiv_2011_10014.randMaximalMatchingRounds`: `120 * (c + 2) * Nat.clog 2 (n + 2)`
  rounds for failure probability at most `(n + 2)⁻¹ ^ c`.

## Main results

* `Papers.arxiv_2011_10014.randMaximalMatching_spec`: probability-1 valid partial matching and
  maximality failure probability at most `((n + 2 : ℝ≥0∞) ^ c)⁻¹` in `O((c + 2) log n)` rounds.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph
open scoped ENNReal

/-! ### Generic Product-PMF, Markov-Decay, and Real Product Helpers -/

private theorem pi_toOuterMeasure_pi {V R : Type} [Fintype V] [Finite R]
    (p : V → PMF R) (Q : V → Set R) :
    (Cslib.Probability.PMF.pi p).toOuterMeasure {ρ | ∀ u, ρ u ∈ Q u} =
      ∏ u : V, (p u).toOuterMeasure (Q u) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  have hterm (u : V) : (p u).toOuterMeasure (Q u) = ∑ r : R, (Q u).indicator (p u) r := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp_rw [hterm]
  rw [Fintype.prod_sum, PMF.toOuterMeasure_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  by_cases h : ∀ u, ρ u ∈ Q u
  · have hmem : ρ ∈ {ρ | ∀ u, ρ u ∈ Q u} := h
    rw [Set.indicator_of_mem hmem, Cslib.Probability.PMF.pi_apply]
    exact Finset.prod_congr rfl fun u _ ↦ (Set.indicator_of_mem (h u) (p u)).symm
  · have hnot : ρ ∉ {ρ | ∀ u, ρ u ∈ Q u} := h
    rw [Set.indicator_of_notMem hnot]
    push Not at h
    obtain ⟨u, hu⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ u) (Set.indicator_of_notMem hu (p u))).symm

private theorem prod_one_sub_le_inv_one_add_sum {α : Type*} (s : Finset α)
    (q : α → ℝ) (hq0 : ∀ a ∈ s, 0 ≤ q a) (hq1 : ∀ a ∈ s, q a ≤ 1) :
    ∏ a ∈ s, (1 - q a) ≤ 1 / (1 + ∑ a ∈ s, q a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ q a := hq0 a (Finset.mem_insert_self a s)
    have ha1 : q a ≤ 1 := hq1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ x ∈ s, 0 ≤ q x := fun x hx ↦ hq0 x (Finset.mem_insert_of_mem hx)
    have hs1 : ∀ x ∈ s, q x ≤ 1 := fun x hx ↦ hq1 x (Finset.mem_insert_of_mem hx)
    have hS0 : 0 ≤ ∑ x ∈ s, q x := Finset.sum_nonneg hs0
    have h1 : (1 - q a) * ∏ x ∈ s, (1 - q x) ≤ (1 - q a) * (1 / (1 + ∑ x ∈ s, q x)) :=
      mul_le_mul_of_nonneg_left (ih hs0 hs1) (by linarith)
    refine h1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

private theorem pmfIter_support_inv {α : Type*} (K : α → PMF α) (Inv : α → Prop)
    (hstep : ∀ a, Inv a → ∀ b ∈ (K a).support, Inv b) {x : α} (hx : Inv x) (m : ℕ) :
    ∀ b ∈ (RandPortProtocol.pmfIter K m x).support, Inv b := by
  induction m with
  | zero =>
    intro b hb
    rw [RandPortProtocol.pmfIter_zero, PMF.mem_support_pure_iff] at hb
    exact hb ▸ hx
  | succ m ih =>
    intro b hb
    rw [RandPortProtocol.pmfIter_succ, PMF.mem_support_bind_iff] at hb
    obtain ⟨a, ha, hba⟩ := hb
    exact hstep a (ih a ha) b hba

private theorem pow_mul_expect_pmfIter_le {α : Type*} (K : α → PMF α) (Inv : α → Prop)
    (f : α → ℝ≥0∞) {c d : ℝ≥0∞}
    (hinv : ∀ a, Inv a → ∀ b ∈ (K a).support, Inv b)
    (hstep : ∀ a, Inv a → c * ∑' b, K a b * f b ≤ d * f a)
    {x : α} (hx : Inv x) (m : ℕ) :
    c ^ m * ∑' b, RandPortProtocol.pmfIter K m x b * f b ≤ d ^ m * f x := by
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, RandPortProtocol.pmfIter_zero]
    rw [tsum_eq_single x]
    · simp
    · intro b hb; simp [PMF.pure_apply, hb]
  | succ m ih =>
    have hsupp := pmfIter_support_inv K Inv hinv hx m
    calc c ^ (m + 1) * ∑' b, RandPortProtocol.pmfIter K (m + 1) x b * f b
        = c ^ m * (c * ∑' a, RandPortProtocol.pmfIter K m x a * ∑' b, K a b * f b) := by
          rw [pow_succ, mul_assoc, RandPortProtocol.pmfIter_succ,
            Cslib.Probability.PMF.tsum_bind_mul]
      _ = c ^ m * ∑' a, RandPortProtocol.pmfIter K m x a * (c * ∑' b, K a b * f b) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1
          exact tsum_congr fun a ↦ by ring
      _ ≤ c ^ m * ∑' a, RandPortProtocol.pmfIter K m x a * (d * f a) := by
          refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun a ↦ ?_) zero_le
          by_cases ha : a ∈ (RandPortProtocol.pmfIter K m x).support
          · exact mul_le_mul_of_nonneg_left (hstep a (hsupp a ha)) zero_le
          · simp [(PMF.apply_eq_zero_iff _ a).2 ha]
      _ = d * (c ^ m * ∑' a, RandPortProtocol.pmfIter K m x a * f a) := by
          have hpull : (∑' a, RandPortProtocol.pmfIter K m x a * (d * f a)) =
              d * ∑' a, RandPortProtocol.pmfIter K m x a * f a := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun a ↦ by ring
          rw [hpull]; ring
      _ ≤ d * (d ^ m * f x) := mul_le_mul_of_nonneg_left ih zero_le
      _ = d ^ (m + 1) * f x := by rw [pow_succ', mul_assoc]

/-! ### 1-Bit Randomized Maximal-Matching Protocol -/

/-- Local loop state carried across 3-round phases of the randomized maximal-matching protocol. -/
structure MMLoopInput where
  /-- Original local subgraph input (`H`). -/
  sub : LocalSubgraphInput
  /-- Whether each local port still belongs to an active (unmatched-endpoints) edge of `H`. -/
  activeEdge : ℕ → Bool
  /-- Matching port locked in so far, or `none` if still unmatched. -/
  matchedPort : Option ℕ

/-- Local state inside a single 3-round randomized maximal-matching phase. -/
structure MMPhaseState where
  /-- Loop input at the start of the phase. -/
  inp : MMLoopInput
  /-- Port proposed to in round 0 (when acting as proposer). -/
  propPort : Option ℕ
  /-- Port accepted in round 0 (when acting as acceptor). -/
  accPort : Option ℕ
  /-- Newly matched port confirmed in round 1. -/
  newMatch : Option ℕ
  /-- Output loop state (initialized to `inp` and updated in round 2). -/
  out : MMLoopInput

/-- List of currently active incident ports at a degree-`deg` vertex. -/
@[expose] def mmActivePorts (deg : ℕ) (x : MMLoopInput) : List (Fin deg) :=
  (List.finRange deg).filter fun p ↦ x.activeEdge p.val

/-- Port selected from `mmActivePorts` by random index `k : Fin (n + 1)`. -/
@[expose] def mmChosenPort {n : ℕ} (deg : ℕ) (x : MMLoopInput) (k : Fin (n + 1)) : Option ℕ :=
  let ports := mmActivePorts deg x
  if h : k.val < ports.length then some (ports[k.val]).val else none

/-- Local round-0 randomized draw: uniform role (`true` = proposer, `false` = acceptor) and
uniform active port index (when unmatched with at least one active incident edge). -/
noncomputable def mmSample (n deg : ℕ) (x : MMLoopInput) : ProbComp (Bool × Fin (n + 1)) :=
  let ports := mmActivePorts deg x
  if x.matchedPort.isNone && decide (0 < ports.length) then do
    let b ← ProbComp.uniform Bool
    let k ← ProbComp.unifFin (min (ports.length - 1) n)
    return (b, Fin.castLE (Nat.succ_le_succ (min_le_right _ _)) k)
  else
    pure (false, ⟨0, Nat.succ_pos n⟩)

/-- Single 3-round, 1-bit randomized maximal-matching phase (Israeli–Itai / Luby style):
- Round 0: each active vertex picks role (`proposer`/`acceptor`) and a uniform active port;
  proposers send `true` on their chosen port; acceptors pick the first active proposing port.
- Round 1: acceptors send `true` on their accepted port; matched pairs lock in `newMatch`.
- Round 2: newly matched vertices broadcast `true` on all ports; all incident edges are removed. -/
noncomputable def mmPhaseRaw (n : ℕ) :
    RandPortProtocol MMLoopInput MMPhaseState Bool (Bool × Fin (n + 1)) MMLoopInput where
  init _ x :=
    { inp := x, propPort := none, accPort := none, newMatch := none, out := x }
  sample r deg s :=
    if r = 0 then mmSample n deg s.inp else pure (false, ⟨0, Nat.succ_pos n⟩)
  send r deg s ρ p :=
    if r = 0 then
      s.inp.matchedPort.isNone && ρ.1 && (mmChosenPort deg s.inp ρ.2 == some p.val)
    else if r = 1 then
      s.accPort == some p.val
    else
      s.newMatch.isSome
  recv r deg s ρ incoming :=
    if r = 0 then
      if s.inp.matchedPort.isNone then
        if ρ.1 then
          { s with propPort := mmChosenPort deg s.inp ρ.2, accPort := none }
        else
          let found := (List.finRange deg).find? fun p ↦ s.inp.activeEdge p.val && incoming p
          { s with propPort := none, accPort := found.map Fin.val }
      else s
    else if r = 1 then
      let nm : Option ℕ :=
        if s.accPort.isSome then s.accPort
        else match s.propPort with
          | some p => if hp : p < deg then if incoming ⟨p, hp⟩ then some p else none else none
          | none => none
      { s with newMatch := nm }
    else
      let m' := match s.inp.matchedPort with | some p => some p | none => s.newMatch
      let act' : ℕ → Bool := fun p ↦
        if s.newMatch.isSome then false
        else if hp : p < deg then s.inp.activeEdge p && !(incoming ⟨p, hp⟩) else false
      { s with out := { s.inp with activeEdge := act', matchedPort := m' } }
  output s := s.out

/-- 1-bit `RandCongestProtocol` encoding of `mmPhaseRaw`, widened to any bandwidth `B ≥ 1`. -/
noncomputable def mmPhaseProtocol (n B : ℕ) (hB : 1 ≤ B) :
    RandCongestProtocol B MMLoopInput MMPhaseState (Bool × Fin (n + 1)) MMLoopInput :=
  RandPortProtocol.widen hB
    (RandPortProtocol.encodeMsg
      (fun b ↦ if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)
      (fun m ↦ m.val == 1)
      (mmPhaseRaw n))

/-- Number of rounds for `randMaximalMatchingProtocol` with failure exponent `c`. -/
abbrev randMaximalMatchingRounds (n c : ℕ) : ℕ :=
  120 * (c + 2) * Nat.clog 2 (n + 2)

/-- Explicit arithmetic formula for `randMaximalMatchingRounds`. -/
theorem randMaximalMatchingRounds_eq (n c : ℕ) :
    randMaximalMatchingRounds n c = 120 * (c + 2) * Nat.clog 2 (n + 2) :=
  rfl

/-- Randomized `CONGEST` maximal-matching protocol working on any subgraph `H` of `G` with `B`-bit
messages (`B ≥ 1`), running `randMaximalMatchingRounds n c` rounds (`40 * (c + 2) * ⌈log₂(n+2)⌉`
3-round phases). -/
noncomputable def randMaximalMatchingProtocol (n B : ℕ) (hB : 1 ≤ B) :
    RandCongestProtocol B LocalSubgraphInput MMPhaseState (Bool × Fin (n + 1)) (Option ℕ) :=
  RandPortProtocol.mapOutput MMLoopInput.matchedPort
    (RandPortProtocol.comapInput
      (fun x : LocalSubgraphInput ↦
        { sub := x, activeEdge := fun p ↦ x.inV' && x.edgeInE' p, matchedPort := none })
      (RandPortProtocol.repeatLoop 3 (mmPhaseProtocol n B hB)))

/-! ### Deterministic Phase Semantics and Invariant Preservation -/

/-- Valid loop state representing a partial port matching `M` on `H`. -/
private def ValidMMLoop {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (H : G.Subgraph) (y : V → MMLoopInput) : Prop :=
  (∀ u, (y u).sub = mkLocalSubgraphInput N uid H u) ∧
  (∀ u p, (y u).matchedPort = some p → ∃ hp : p < G.degree u,
    let w := ((N.port u).symm ⟨p, hp⟩).1
    H.Adj u w ∧
    (y w).matchedPort = some (N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩).val) ∧
  (∀ u (p : Fin (G.degree u)),
    (y u).activeEdge p.val = true ↔
      H.Adj u ((N.port u).symm p).1 ∧
      (y u).matchedPort = none ∧ (y ((N.port u).symm p).1).matchedPort = none)

/-- Pure deterministic 3-round transition of `mmPhaseRaw` given round-0 randomness `ρ`. -/
private noncomputable def mmDetPhase {V : Type} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (n : ℕ) (y : V → MMLoopInput)
    (ρ : V → Bool × Fin (n + 1)) : V → MMLoopInput :=
  let dummy : V → Bool × Fin (n + 1) := fun _ ↦ (false, ⟨0, Nat.succ_pos n⟩)
  let st0 : V → MMPhaseState := fun u ↦ (mmPhaseRaw n).init (G.degree u) (y u)
  let st1 := (mmPhaseRaw n).detStep N 0 st0 ρ
  let st2 := (mmPhaseRaw n).detStep N 1 st1 dummy
  let st3 := (mmPhaseRaw n).detStep N 2 st2 dummy
  fun u ↦ (mmPhaseRaw n).output (st3 u)

private theorem eval_pi_pure {V R : Type} [Fintype V] [Finite R] (c : R) :
    Cslib.Probability.PMF.pi (fun _ : V ↦ PMF.pure c) = PMF.pure (fun _ : V ↦ c) := by
  ext f
  by_cases hf : f = fun _ : V ↦ c
  · subst hf
    simp [Cslib.Probability.PMF.pi_apply, PMF.pure_apply]
  · rw [PMF.pure_apply, ite_eq_right hf, Cslib.Probability.PMF.pi_apply]
    have hex : ∃ u : V, f u ≠ c := by
      by_contra h; push Not at h; exact hf (funext h)
    obtain ⟨u, hu⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [PMF.pure_apply, hu])

/-- Evaluating one 3-round phase `mmPhaseRaw` reduces to a single `PMF.pi` sample followed by
`mmDetPhase`. -/
private theorem eval_mmPhaseRaw_run_three {V : Type} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) (n : ℕ) (y : V → MMLoopInput) :
    ProbComp.eval ((mmPhaseRaw n).run N y 3) =
      (Cslib.Probability.PMF.pi fun u ↦ ProbComp.eval (mmSample n (G.degree u) (y u))).map
        (mmDetPhase N n y) := by
  have h1 : ∀ st : V → MMPhaseState,
      ProbComp.eval ((mmPhaseRaw n).step N 1 st) =
        PMF.pure ((mmPhaseRaw n).detStep N 1 st fun _ ↦ (false, ⟨0, Nat.succ_pos n⟩)) := by
    intro st
    rw [RandPortProtocol.step_eq, ProbComp.eval_bind, ProbComp.eval_sampleEach]
    have hsm : (fun u : V ↦ ProbComp.eval ((mmPhaseRaw n).sample 1 (G.degree u) (st u))) =
        fun _ : V ↦ PMF.pure (false, ⟨0, Nat.succ_pos n⟩) := by
      funext u; rfl
    rw [hsm, eval_pi_pure, PMF.pure_bind, ProbComp.eval_pure]
  have h2 : ∀ st : V → MMPhaseState,
      ProbComp.eval ((mmPhaseRaw n).step N 2 st) =
        PMF.pure ((mmPhaseRaw n).detStep N 2 st fun _ ↦ (false, ⟨0, Nat.succ_pos n⟩)) := by
    intro st
    rw [RandPortProtocol.step_eq, ProbComp.eval_bind, ProbComp.eval_sampleEach]
    have hsm : (fun u : V ↦ ProbComp.eval ((mmPhaseRaw n).sample 2 (G.degree u) (st u))) =
        fun _ : V ↦ PMF.pure (false, ⟨0, Nat.succ_pos n⟩) := by
      funext u; rfl
    rw [hsm, eval_pi_pure, PMF.pure_bind, ProbComp.eval_pure]
  rw [RandPortProtocol.run_eq, ProbComp.eval_map,
    RandPortProtocol.states_succ, RandPortProtocol.states_succ, RandPortProtocol.states_succ,
    RandPortProtocol.states_zero]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, h1, h2]
  rw [RandPortProtocol.step_eq, ProbComp.eval_bind, ProbComp.eval_sampleEach]
  have hsm0 : (fun u : V ↦ ProbComp.eval
      ((mmPhaseRaw n).sample 0 (G.degree u) ((mmPhaseRaw n).init (G.degree u) (y u)))) =
      fun u : V ↦ ProbComp.eval (mmSample n (G.degree u) (y u)) := by
    funext u; rfl
  rw [hsm0, PMF.bind_bind, PMF.bind_bind, PMF.map_bind, PMF.map]
  refine congrArg (PMF.bind _) (funext fun ρ ↦ ?_)
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  ext x
  simp [PMF.pure_apply, mmDetPhase]

private theorem mmPhaseProtocol_run {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {n B : ℕ} (hB : 1 ≤ B) (y : V → MMLoopInput) (r : ℕ) :
    (mmPhaseProtocol n B hB).run N y r = (mmPhaseRaw n).run N y r := by
  unfold mmPhaseProtocol
  rw [RandPortProtocol.widen_run, RandPortProtocol.encodeMsg_run]
  intro b; cases b <;> decide

private theorem mmDetPhase_valid {V : Type} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {H : G.Subgraph} {n : ℕ}
    {y : V → MMLoopInput} (hy : ValidMMLoop N uid H y) (ρ : V → Bool × Fin (n + 1)) :
    ValidMMLoop N uid H (mmDetPhase N n y ρ) := by
  obtain ⟨hsub, hmatch, hact⟩ := hy
  let dummy : V → Bool × Fin (n + 1) := fun _ ↦ (false, ⟨0, Nat.succ_pos n⟩)
  let st0 : V → MMPhaseState := fun u ↦ (mmPhaseRaw n).init (G.degree u) (y u)
  let st1 := (mmPhaseRaw n).detStep N 0 st0 ρ
  let st2 := (mmPhaseRaw n).detStep N 1 st1 dummy
  let st3 := (mmPhaseRaw n).detStep N 2 st2 dummy
  have hst1_inp : ∀ u, (st1 u).inp = y u := fun u ↦ by
    dsimp only [st1, RandPortProtocol.detStep_eq, mmPhaseRaw, st0]
    simp only [↓reduceIte]
    split_ifs <;> rfl
  have hst2_inp : ∀ u, (st2 u).inp = y u := fun u ↦ by
    dsimp only [st2, RandPortProtocol.detStep_eq, mmPhaseRaw]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    exact hst1_inp u
  -- Analyze `accPort` and `propPort` after round 0.
  have hacc : ∀ u p, (st1 u).accPort = some p →
      (y u).matchedPort = none ∧ (ρ u).1 = false ∧
      ∃ hp : p < G.degree u,
        let w := ((N.port u).symm ⟨p, hp⟩).1
        let q := N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩
        H.Adj u w ∧ (y w).matchedPort = none ∧ (ρ w).1 = true ∧
        (st1 w).propPort = some q.val ∧ (st1 w).accPort = none := by
    intro u p hp_acc
    dsimp only [st1, RandPortProtocol.detStep_eq, mmPhaseRaw, st0] at hp_acc
    simp only [↓reduceIte] at hp_acc
    by_cases hm : (y u).matchedPort.isNone = true
    · simp only [hm, ↓reduceIte] at hp_acc
      by_cases hrole : (ρ u).1 = true
      · simp [hrole] at hp_acc
      · simp only [hrole] at hp_acc
        have hm' : (y u).matchedPort = none := Option.isNone_iff_eq_none.1 hm
        have hr' : (ρ u).1 = false := Bool.eq_false_iff.2 hrole
        change Option.map Fin.val (List.find? _ (List.finRange (G.degree u))) = some p at hp_acc
        rw [Option.map_eq_some_iff] at hp_acc
        obtain ⟨pf, hfind, hpf_eq⟩ := hp_acc
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true] at hpred
        have hp_lt : p < G.degree u := hpf_eq ▸ pf.isLt
        have hpf_mk : (⟨p, hp_lt⟩ : Fin (G.degree u)) = pf := Fin.ext hpf_eq.symm
        rw [← hpf_mk] at hpred
        set w := ((N.port u).symm ⟨p, hp_lt⟩).1
        set q := N.port w ⟨u, ((N.port u).symm ⟨p, hp_lt⟩).2.symm⟩
        have hadj : H.Adj u w := ((hact u ⟨p, hp_lt⟩).1 hpred.1).1
        have hwm : (y w).matchedPort = none := Option.isNone_iff_eq_none.1 hpred.2.1.1
        have hwr : (ρ w).1 = true := hpred.2.1.2
        have hwch : mmChosenPort (G.degree w) (y w) (ρ w).2 = some q.val := beq_iff_eq.1 hpred.2.2
        have hst1w : (st1 w).propPort = some q.val ∧ (st1 w).accPort = none := by
          dsimp only [st1, RandPortProtocol.detStep_eq, mmPhaseRaw, st0]
          simp [hwm, hwr, hwch]
        exact ⟨hm', hr', hp_lt, hadj, hwm, hwr, hst1w.1, hst1w.2⟩
    · simp [hm] at hp_acc
  have hprop_imp : ∀ u p, (st1 u).propPort = some p →
      (y u).matchedPort = none ∧ (ρ u).1 = true ∧ (st1 u).accPort = none := by
    intro u p hp_prop
    dsimp only [st1, RandPortProtocol.detStep_eq, mmPhaseRaw, st0] at hp_prop
    simp only [↓reduceIte] at hp_prop
    by_cases hm : (y u).matchedPort.isNone = true
    · simp only [hm, ↓reduceIte] at hp_prop
      by_cases hrole : (ρ u).1 = true
      · refine ⟨Option.isNone_iff_eq_none.1 hm, hrole, ?_⟩
        dsimp only [st1, RandPortProtocol.detStep_eq, mmPhaseRaw, st0]
        simp only [↓reduceIte, hm, hrole]
      · simp [hrole] at hp_prop
    · simp [hm] at hp_prop
  -- Analyze `newMatch` after round 1: symmetric valid matching on unmatched active edges.
  have hnm_eq : ∀ u, (st2 u).newMatch =
      if (st1 u).accPort.isSome then (st1 u).accPort
      else match (st1 u).propPort with
        | some p =>
          if hp : p < G.degree u then
            let w := ((N.port u).symm ⟨p, hp⟩).1
            let q := N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩
            if (st1 w).accPort == some q.val then some p else none
          else none
        | none => none := fun u ↦ by
    dsimp only [st2, RandPortProtocol.detStep_eq, mmPhaseRaw]
    simp only [Nat.one_ne_zero, ↓reduceIte]
  have hnm_symm : ∀ u p, (st2 u).newMatch = some p →
      (y u).matchedPort = none ∧ ∃ hp : p < G.degree u,
        let w := ((N.port u).symm ⟨p, hp⟩).1
        let q := N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩
        H.Adj u w ∧ (y w).matchedPort = none ∧ (st2 w).newMatch = some q.val := by
    intro u p hnm
    rw [hnm_eq u] at hnm
    by_cases hacc_u : (st1 u).accPort.isSome = true
    · simp only [hacc_u, ↓reduceIte] at hnm
      obtain ⟨hu_m, -, hp_lt, hadj, hw_m, -, hw_prop, hw_acc⟩ := hacc u p hnm
      refine ⟨hu_m, hp_lt, hadj, hw_m, ?_⟩
      set w := ((N.port u).symm ⟨p, hp_lt⟩).1
      set q := N.port w ⟨u, ((N.port u).symm ⟨p, hp_lt⟩).2.symm⟩
      change (st1 w).propPort = some q.val at hw_prop
      change (st1 w).accPort = none at hw_acc
      rw [hnm_eq w, hw_acc]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [hw_prop]
      dsimp only
      rw [dite_eq_left q.isLt]
      have hback : ((N.port w).symm q).1 = u := by simp [q]
      have hrev : (N.port ((N.port w).symm q).1
          ⟨w, ((N.port w).symm q).2.symm⟩).val = p := by
        have h1 : (N.port w).symm q = ⟨u, ((N.port u).symm ⟨p, hp_lt⟩).2.symm⟩ := by
          simp [q]
        have h2 : ∀ (x : G.neighborSet w) (hx : x = ⟨u, ((N.port u).symm ⟨p, hp_lt⟩).2.symm⟩),
            (N.port x.1 ⟨w, x.2.symm⟩).val = p := by
          rintro x rfl
          have : (⟨w, ((N.port u).symm ⟨p, hp_lt⟩).2⟩ : G.neighborSet u) =
              (N.port u).symm ⟨p, hp_lt⟩ := Subtype.ext rfl
          rw [this, Equiv.apply_symm_apply]
        exact h2 _ h1
      have hacc_back : (st1 ((N.port w).symm q).1).accPort = some p := hback ▸ hnm
      have hq_eta : (⟨q.val, q.isLt⟩ : Fin (G.degree w)) = q := Fin.ext rfl
      rw [hq_eta, hacc_back, hrev]
      simp only [beq_self_eq_true, ↓reduceIte]
    · rw [ite_eq_right hacc_u] at hnm
      cases hpp : (st1 u).propPort with
      | none => simp [hpp] at hnm
      | some p0 =>
        rw [hpp] at hnm
        dsimp only at hnm
        by_cases hp0 : p0 < G.degree u
        · rw [dite_eq_left hp0] at hnm
          by_cases hwa : ((st1 ((N.port u).symm ⟨p0, hp0⟩).1).accPort ==
              some (N.port ((N.port u).symm ⟨p0, hp0⟩).1
                ⟨u, ((N.port u).symm ⟨p0, hp0⟩).2.symm⟩).val) = true
          · rw [ite_eq_left hwa] at hnm
            have hp_eq : p0 = p := Option.some.inj hnm
            subst hp_eq
            simp only [beq_iff_eq] at hwa
            obtain ⟨hu_m, -, -⟩ := hprop_imp u p0 hpp
            set w := ((N.port u).symm ⟨p0, hp0⟩).1
            set q := N.port w ⟨u, ((N.port u).symm ⟨p0, hp0⟩).2.symm⟩
            change (st1 w).accPort = some q.val at hwa
            obtain ⟨hw_m, -, hq_lt, hadj_wu, -, -, -, -⟩ := hacc w q.val hwa
            have hw_back : ((N.port w).symm ⟨q.val, hq_lt⟩).1 = u := by
              have : (⟨q.val, hq_lt⟩ : Fin (G.degree w)) = q := Fin.ext rfl
              rw [this]; simp [q]
            rw [hw_back] at hadj_wu
            refine ⟨hu_m, hp0, hadj_wu.symm, hw_m, ?_⟩
            rw [hnm_eq w, hwa]
            simp only [Option.isSome_some, ↓reduceIte]
            rfl
          · rw [ite_eq_right hwa] at hnm; simp at hnm
        · rw [dite_eq_right hp0] at hnm; simp at hnm
  -- Analyze round-2 output `st3`.
  have hout_eq : ∀ u, mmDetPhase N n y ρ u =
      { (y u) with
        activeEdge := fun p ↦
          if (st2 u).newMatch.isSome then false
          else if hp : p < G.degree u then
            (y u).activeEdge p && !((st2 ((N.port u).symm ⟨p, hp⟩).1).newMatch.isSome)
          else false
        matchedPort := match (y u).matchedPort with
          | some p => some p
          | none => (st2 u).newMatch } := fun u ↦ by
    change (mmPhaseRaw n).output ((mmPhaseRaw n).detStep N 2 st2 dummy u) = _
    dsimp only [RandPortProtocol.detStep_eq, mmPhaseRaw]
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hst2_inp u]
  refine ⟨fun u ↦ by rw [hout_eq u]; exact hsub u, ?_, ?_⟩
  · intro u p hp
    rw [hout_eq u] at hp
    dsimp only at hp
    cases hmu : (y u).matchedPort with
    | some p0 =>
      rw [hmu] at hp
      simp only [Option.some.injEq] at hp
      subst hp
      obtain ⟨hp_lt, hadj, hmw⟩ := hmatch u p0 hmu
      refine ⟨hp_lt, hadj, ?_⟩
      rw [hout_eq ((N.port u).symm ⟨p0, hp_lt⟩).1]
      dsimp only
      rw [hmw]
    | none =>
      rw [hmu] at hp
      obtain ⟨-, hp_lt, hadj, hmw, hnmw⟩ := hnm_symm u p hp
      refine ⟨hp_lt, hadj, ?_⟩
      rw [hout_eq ((N.port u).symm ⟨p, hp_lt⟩).1]
      dsimp only
      rw [hmw, hnmw]
  · intro u p
    rw [hout_eq u, hout_eq ((N.port u).symm p).1]
    dsimp only
    simp only [p.isLt, ↓reduceDIte]
    have hnone_iff : ∀ z, (match (y z).matchedPort with
        | some q => some q | none => (st2 z).newMatch) = none ↔
        (y z).matchedPort = none ∧ (st2 z).newMatch = none := fun z ↦ by
      cases (y z).matchedPort <;> simp
    rw [hnone_iff u, hnone_iff ((N.port u).symm p).1]
    cases hnu : (st2 u).newMatch with
    | some _ =>
      simp only [Option.isSome_some, ↓reduceIte, Bool.false_eq_true, false_iff]
      rintro ⟨_, ⟨_, hcontra⟩, _⟩; simp at hcontra
    | none =>
      cases hnw : (st2 ((N.port u).symm p).1).newMatch with
      | some _ =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some,
          Bool.not_true, Bool.and_false, false_iff]
        rintro ⟨_, _, ⟨_, hcontra⟩⟩; simp at hcontra
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.and_true, hact u p, and_true]

private theorem mmDetPhase_matchedPort_none_of_none {V : Type} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {n : ℕ} {y : V → MMLoopInput}
    {ρ : V → Bool × Fin (n + 1)} {u : V}
    (h : (mmDetPhase N n y ρ u).matchedPort = none) :
    (y u).matchedPort = none := by
  let dummy : V → Bool × Fin (n + 1) := fun _ ↦ (false, ⟨0, Nat.succ_pos n⟩)
  let st0 : V → MMPhaseState := fun z ↦ (mmPhaseRaw n).init (G.degree z) (y z)
  let st1 := (mmPhaseRaw n).detStep N 0 st0 ρ
  let st2 := (mmPhaseRaw n).detStep N 1 st1 dummy
  have hinp1 : (st1 u).inp = y u := by
    dsimp only [st1, RandPortProtocol.detStep_eq, mmPhaseRaw, st0]
    simp only [↓reduceIte]
    split_ifs <;> rfl
  have hinp2 : (st2 u).inp = y u := by
    dsimp only [st2, RandPortProtocol.detStep_eq, mmPhaseRaw]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    exact hinp1
  have hmatch : (mmDetPhase N n y ρ u).matchedPort =
      match (st2 u).inp.matchedPort with | some p => some p | none => (st2 u).newMatch := by
    change ((mmPhaseRaw n).output ((mmPhaseRaw n).detStep N 2 st2 dummy u)).matchedPort = _
    dsimp only [RandPortProtocol.detStep_eq, mmPhaseRaw]
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  rw [hmatch, hinp2] at h
  cases hmu : (y u).matchedPort with
  | none => rfl
  | some p0 => rw [hmu] at h; simp at h

/-! ### Exact Local Probabilities and Expected Directed-Edge Decay -/

/-- Active neighbors of `u` in loop state `y`. -/
private noncomputable def mmActNbrs {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (y : V → MMLoopInput) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦
    H.Adj u w ∧ (y u).matchedPort = none ∧ (y w).matchedPort = none

/-- Directed active edges `(u, v)` in loop state `y`. -/
private noncomputable def mmDirActEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (y : V → MMLoopInput) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e ↦
    H.Adj e.1 e.2 ∧ (y e.1).matchedPort = none ∧ (y e.2).matchedPort = none

/-- A vertex `v` is good if it has active degree `> 0` and at least a third of its active
neighbors have active degree at most that of `v`. -/
private def mmIsGood {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (y : V → MMLoopInput) (v : V) : Prop :=
  0 < (mmActNbrs H y v).card ∧
  (mmActNbrs H y v).card ≤
    3 * (by classical exact
      ((mmActNbrs H y v).filter fun u ↦ (mmActNbrs H y u).card ≤ (mmActNbrs H y v).card).card)

/-- Combinatorial good-edge lemma: at least half of all directed active edges have at least one
good endpoint. -/
private theorem two_mul_good_dirEdges_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (y : V → MMLoopInput) :
    (mmDirActEdges H y).card ≤
      2 * (by classical exact
        ((mmDirActEdges H y).filter fun e ↦ mmIsGood H y e.1 ∨ mmIsGood H y e.2).card) := by
  classical
  let D := mmDirActEdges H y
  let deg : V → ℕ := fun v ↦ (mmActNbrs H y v).card
  let B : Finset V := Finset.univ.filter fun v ↦ 0 < deg v ∧ ¬ mmIsGood H y v
  let D_good := D.filter fun e ↦ mmIsGood H y e.1 ∨ mmIsGood H y e.2
  let D_BB := D.filter fun e ↦ e.1 ∈ B ∧ e.2 ∈ B
  let D_BG := D.filter fun e ↦ e.1 ∈ B ∧ e.2 ∉ B
  let D_GB := D.filter fun e ↦ e.1 ∉ B ∧ e.2 ∈ B
  let D_BB_le := D_BB.filter fun e ↦ deg e.2 ≤ deg e.1
  let D_BB_gt := D_BB.filter fun e ↦ deg e.1 < deg e.2
  -- Every endpoint of an edge in `D` has positive active degree.
  have hpos_of_D : ∀ e ∈ D, 0 < deg e.1 ∧ 0 < deg e.2 := by
    intro e he
    simp only [D, mmDirActEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact ⟨Finset.card_pos.2 ⟨e.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩,
      Finset.card_pos.2 ⟨e.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, he.1.symm, he.2.2, he.2.1⟩⟩⟩
  -- `D_BG` and `D_GB` are disjoint subsets of `D_good` of equal cardinality.
  have hBG_sub : D_BG ⊆ D_good := by
    intro e he
    simp only [D_BG, D_good, Finset.mem_filter, B, Finset.mem_univ, true_and] at he ⊢
    refine ⟨he.1, Or.inr ?_⟩
    by_contra hng
    exact he.2.2 ⟨(hpos_of_D e he.1).2, hng⟩
  have hGB_sub : D_GB ⊆ D_good := by
    intro e he
    simp only [D_GB, D_good, Finset.mem_filter, B, Finset.mem_univ, true_and] at he ⊢
    refine ⟨he.1, Or.inl ?_⟩
    by_contra hng
    exact he.2.1 ⟨(hpos_of_D e he.1).1, hng⟩
  have hBG_GB_disj : Disjoint D_BG D_GB := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_filter.1 h2).2.1 (Finset.mem_filter.1 h1).2.1
  have hBG_eq_GB : D_BG.card = D_GB.card := by
    refine Finset.card_bij (fun e _ ↦ (e.2, e.1)) ?_ ?_ ?_
    · intro e he
      simp only [D_BG, D_GB, D, mmDirActEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨⟨he.1.1.symm, he.1.2.2, he.1.2.1⟩, he.2.2, he.2.1⟩
    · intro e₁ _ e₂ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
    · intro e he
      refine ⟨(e.2, e.1), ?_, rfl⟩
      simp only [D_BG, D_GB, D, mmDirActEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨⟨he.1.1.symm, he.1.2.2, he.1.2.1⟩, he.2.2, he.2.1⟩
  have h2BG_le_good : 2 * D_BG.card ≤ D_good.card := by
    have hu : D_BG ∪ D_GB ⊆ D_good := Finset.union_subset hBG_sub hGB_sub
    have hcard := Finset.card_le_card hu
    rw [Finset.card_union_of_disjoint hBG_GB_disj, ← hBG_eq_GB] at hcard
    omega
  -- `D_BB = D_BB_le ∪ D_BB_gt` and `|D_BB_gt| ≤ |D_BB_le|`.
  have hBB_split : D_BB.card = D_BB_le.card + D_BB_gt.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [Finset.mem_union, D_BB_le, D_BB_gt, Finset.mem_filter]
      constructor
      · intro he; by_cases h : deg e.2 ≤ deg e.1
        · exact Or.inl ⟨he, h⟩
        · exact Or.inr ⟨he, by omega⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · rw [Finset.disjoint_left]; intro e h1 h2
      have := (Finset.mem_filter.1 h1).2
      have := (Finset.mem_filter.1 h2).2; omega
  have hgt_le_le : D_BB_gt.card ≤ D_BB_le.card := by
    refine Finset.card_le_card_of_injOn (fun e ↦ (e.2, e.1)) ?_ ?_
    · intro e he
      simp only [Finset.mem_coe, D_BB_gt, D_BB_le, D_BB, D, mmDirActEdges,
        Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨⟨⟨he.1.1.1.symm, he.1.1.2.2, he.1.1.2.1⟩, he.1.2.2, he.1.2.1⟩, le_of_lt he.2⟩
    · intro e₁ _ e₂ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
  -- For every bad vertex `v ∈ B`, `2 * |low(v)| ≤ |high(v)|`.
  have hbad_deg : ∀ v ∈ B,
      2 * ((mmActNbrs H y v).filter fun u ↦ deg u ≤ deg v).card ≤
        ((mmActNbrs H y v).filter fun u ↦ deg v < deg u).card := by
    intro v hv
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, mmIsGood, not_and, not_le] at hv
    have hlt : 3 * ((mmActNbrs H y v).filter fun u ↦ deg u ≤ deg v).card < (mmActNbrs H y v).card :=
      hv.2 hv.1
    have hpart : (mmActNbrs H y v).card =
        ((mmActNbrs H y v).filter fun u ↦ deg u ≤ deg v).card +
        ((mmActNbrs H y v).filter fun u ↦ deg v < deg u).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hu; by_cases h : deg u ≤ deg v
          · exact Or.inl ⟨hu, h⟩
          · exact Or.inr ⟨hu, by omega⟩
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      · rw [Finset.disjoint_left]; intro u h1 h2
        have := (Finset.mem_filter.1 h1).2
        have := (Finset.mem_filter.1 h2).2; omega
    omega
  -- Sum over `v ∈ B`: `2 * |D_BB_le| ≤ |D_BB_gt| + |D_BG|`.
  have hsum_low : D_BB_le.card ≤
      ∑ v ∈ B, ((mmActNbrs H y v).filter fun u ↦ deg u ≤ deg v).card := by
    have hbi : D_BB_le ⊆ B.biUnion fun v ↦
        ((mmActNbrs H y v).filter fun u ↦ deg u ≤ deg v).map
          ⟨fun u ↦ (v, u), fun _ _ h ↦ congrArg Prod.snd h⟩ := by
      intro e he
      simp only [D_BB_le, D_BB, D, mmDirActEdges, Finset.mem_filter, Finset.mem_univ,
        true_and] at he
      refine Finset.mem_biUnion.2 ⟨e.1, he.1.2.1, Finset.mem_map.2 ⟨e.2, ?_, rfl⟩⟩
      simp only [Finset.mem_filter, mmActNbrs, Finset.mem_univ, true_and]
      exact ⟨he.1.1, he.2⟩
    refine (Finset.card_le_card hbi).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun v _ ↦ by rw [Finset.card_map]
  have hsum_high : ∑ v ∈ B, ((mmActNbrs H y v).filter fun u ↦ deg v < deg u).card ≤
      D_BB_gt.card + D_BG.card := by
    have hdisj : (B : Set V).PairwiseDisjoint fun v ↦
        ((mmActNbrs H y v).filter fun u ↦ deg v < deg u).map
          ⟨fun u ↦ (v, u), fun _ _ h ↦ congrArg Prod.snd h⟩ := by
      intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_map] at h1 h2
      obtain ⟨_, -, rfl⟩ := h1
      obtain ⟨_, -, h2⟩ := h2
      exact hne (congrArg Prod.fst h2).symm
    have hcard_eq : ∑ v ∈ B, ((mmActNbrs H y v).filter fun u ↦ deg v < deg u).card =
        (B.biUnion fun v ↦ ((mmActNbrs H y v).filter fun u ↦ deg v < deg u).map
          ⟨fun u ↦ (v, u), fun _ _ h ↦ congrArg Prod.snd h⟩).card := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun v _ ↦ (Finset.card_map _).symm
    rw [hcard_eq]
    have hsub : (B.biUnion fun v ↦ ((mmActNbrs H y v).filter fun u ↦ deg v < deg u).map
        ⟨fun u ↦ (v, u), fun _ _ h ↦ congrArg Prod.snd h⟩) ⊆ D_BB_gt ∪ D_BG := by
      intro e he
      rw [Finset.mem_biUnion] at he
      obtain ⟨v, hvB, hu⟩ := he
      rw [Finset.mem_map] at hu
      obtain ⟨u, hu, rfl⟩ := hu
      simp only [Finset.mem_filter, mmActNbrs, Finset.mem_univ, true_and] at hu
      rw [Finset.mem_union]
      by_cases huB : u ∈ B
      · left
        simp only [D_BB_gt, D_BB, D, mmDirActEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hu.1, hvB, huB⟩, hu.2⟩
      · right
        simp only [D_BG, D, mmDirActEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hu.1, hvB, huB⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2le : 2 * D_BB_le.card ≤ D_BB_gt.card + D_BG.card := by
    calc 2 * D_BB_le.card
        ≤ 2 * ∑ v ∈ B, ((mmActNbrs H y v).filter fun u ↦ deg u ≤ deg v).card :=
          Nat.mul_le_mul_left 2 hsum_low
      _ = ∑ v ∈ B, 2 * ((mmActNbrs H y v).filter fun u ↦ deg u ≤ deg v).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ v ∈ B, ((mmActNbrs H y v).filter fun u ↦ deg v < deg u).card :=
          Finset.sum_le_sum hbad_deg
      _ ≤ D_BB_gt.card + D_BG.card := hsum_high
  -- Combine: `D ⊆ D_good ∪ D_BB` and `|D_BB| ≤ |D_good|`.
  have hD_sub : D ⊆ D_good ∪ D_BB := by
    intro e he
    rw [Finset.mem_union]
    by_cases h : mmIsGood H y e.1 ∨ mmIsGood H y e.2
    · exact Or.inl (Finset.mem_filter.2 ⟨he, h⟩)
    · push Not at h
      refine Or.inr (Finset.mem_filter.2 ⟨he, ?_, ?_⟩)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hpos_of_D e he).1, h.1⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hpos_of_D e he).2, h.2⟩
  have hD_le : D.card ≤ D_good.card + D_BB.card :=
    (Finset.card_le_card hD_sub).trans (Finset.card_union_le _ _)
  change D.card ≤ 2 * D_good.card
  omega

/-- Exact count of `mmActivePorts` equals `mmActNbrs.card`. -/
private theorem mmActivePorts_length {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {H : G.Subgraph} {y : V → MMLoopInput}
    (hy : ValidMMLoop N uid H y) (u : V) :
    (mmActivePorts (G.degree u) (y u)).length = (mmActNbrs H y u).card := by
  classical
  have hnodup : (mmActivePorts (G.degree u) (y u)).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun p _ ↦ ((N.port u).symm p).1) ?_ ?_ ?_
  · intro p hp
    simp only [List.mem_toFinset, mmActivePorts, List.mem_filter, List.mem_finRange, true_and] at hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hy.2.2 u p).1 hp⟩
  · intro p₁ _ p₂ _ h
    exact (N.port u).symm.injective (Subtype.ext h)
  · intro w hw
    simp only [mmActNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    let p := N.port u ⟨w, H.adj_sub hw.1⟩
    refine ⟨p, ?_, by simp [p]⟩
    simp only [List.mem_toFinset, mmActivePorts, List.mem_filter, List.mem_finRange, true_and]
    refine (hy.2.2 u p).2 ?_
    simpa [p] using hw

/-- Exact PMF mass of `mmSample` when `u` has positive active degree `d ≤ n`. -/
private theorem eval_mmSample_apply {n deg : ℕ} {x : MMLoopInput}
    (hm : x.matchedPort = none) (hpos : 0 < (mmActivePorts deg x).length)
    (hle : (mmActivePorts deg x).length ≤ n + 1) (r : Bool × Fin (n + 1)) :
    ProbComp.eval (mmSample n deg x) r =
      if r.2.val < (mmActivePorts deg x).length then
        (2 * ((mmActivePorts deg x).length : ℝ≥0∞))⁻¹
      else 0 := by
  set L := (mmActivePorts deg x).length
  set m := min (L - 1) n
  have hcond : (x.matchedPort.isNone && decide (0 < L)) = true := by
    simp [hm, hpos]
  have hm1 : m + 1 = L := by dsimp only [m]; omega
  unfold mmSample
  simp only [L] at hcond ⊢
  rw [ite_eq_left hcond]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_unifFin, ProbComp.eval_pure]
  rw [PMF.bind_apply, tsum_fintype]
  have hb_mass : ∀ b : Bool, Cslib.Probability.PMF.uniformOfFintype Bool b = (2 : ℝ≥0∞)⁻¹ :=
    fun b ↦ by simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  have hk_mass : ∀ k : Fin (m + 1),
      Cslib.Probability.PMF.uniformOfFintype (Fin (m + 1)) k = (L : ℝ≥0∞)⁻¹ :=
    fun k ↦ by simp [Cslib.Probability.PMF.uniformOfFintype_apply, hm1]
  have hinner : ∀ b : Bool,
      (Cslib.Probability.PMF.uniformOfFintype (Fin (m + 1))).bind
          (fun k ↦ PMF.pure (b, Fin.castLE (Nat.succ_le_succ (min_le_right (L - 1) n)) k)) r =
        if b = r.1 ∧ r.2.val < L then (L : ℝ≥0∞)⁻¹ else 0 := by
    intro b
    rw [PMF.bind_apply, tsum_fintype]
    by_cases hbr : b = r.1 ∧ r.2.val < L
    · let k0 : Fin (m + 1) := ⟨r.2.val, by omega⟩
      rw [Finset.sum_eq_single k0]
      · have hpair : r = (b, Fin.castLE (Nat.succ_le_succ (min_le_right (L - 1) n)) k0) := by
          ext
          · exact hbr.1.symm
          · rfl
        rw [ite_eq_left hbr, hk_mass k0, hpair, PMF.pure_apply_self, mul_one]
      · intro k _ hk_ne
        have hne : r ≠ (b, Fin.castLE (Nat.succ_le_succ (min_le_right (L - 1) n)) k) := by
          intro heq
          apply hk_ne
          ext
          exact (congrArg (fun z : Bool × Fin (n + 1) ↦ z.2.val) heq).symm
        simp [PMF.pure_apply, hne]
      · intro hk0; exact absurd (Finset.mem_univ k0) hk0
    · rw [ite_eq_right hbr]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : r ≠ (b, Fin.castLE (Nat.succ_le_succ (min_le_right (L - 1) n)) k) := by
        intro heq
        apply hbr
        refine ⟨(congrArg Prod.fst heq).symm, ?_⟩
        have hval : r.2.val = k.val := congrArg (fun z : Bool × Fin (n + 1) ↦ z.2.val) heq
        omega
      simp [PMF.pure_apply, hne]
  have hsum_eq : (∑ b : Bool, Cslib.Probability.PMF.uniformOfFintype Bool b *
      (Cslib.Probability.PMF.uniformOfFintype (Fin (m + 1))).bind
        (fun k ↦ PMF.pure (b, Fin.castLE (Nat.succ_le_succ (min_le_right (L - 1) n)) k)) r) =
      ∑ b : Bool, (2 : ℝ≥0∞)⁻¹ * (if b = r.1 ∧ r.2.val < L then (L : ℝ≥0∞)⁻¹ else 0) :=
    Finset.sum_congr rfl fun b _ ↦ by rw [hb_mass b, hinner b]
  change (∑ b : Bool, Cslib.Probability.PMF.uniformOfFintype Bool b *
      (Cslib.Probability.PMF.uniformOfFintype (Fin (m + 1))).bind
        (fun k ↦ PMF.pure (b, Fin.castLE (Nat.succ_le_succ (min_le_right (L - 1) n)) k)) r) = _
  rw [hsum_eq, Fintype.sum_bool]
  cases hr1 : r.1 <;> by_cases hlt : r.2.val < L <;>
    simp [L, hlt, ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
      (Or.inl ENNReal.ofNat_ne_top)]

/-- Lower bound `1 / 14` on the probability that a good vertex becomes matched in one phase. -/
private theorem prob_matched_ge_of_good {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {H : G.Subgraph} {n : ℕ} (hcard : Fintype.card V ≤ n)
    {y : V → MMLoopInput} (hy : ValidMMLoop N uid H y) {v : V} (hv : mmIsGood H y v) :
    ((1 : ℝ≥0∞) / 14) ≤
      (Cslib.Probability.PMF.pi fun u ↦
        ProbComp.eval (mmSample n (G.degree u) (y u))).toOuterMeasure
        {ρ | ((mmDetPhase N n y ρ v).matchedPort).isSome = true} := by
  classical
  let p : V → PMF (Bool × Fin (n + 1)) := fun u ↦ ProbComp.eval (mmSample n (G.degree u) (y u))
  let μ := Cslib.Probability.PMF.pi p
  let deg : V → ℕ := fun u ↦ (mmActNbrs H y u).card
  let low : Finset V := (mmActNbrs H y v).filter fun u ↦ deg u ≤ deg v
  have hv_m : (y v).matchedPort = none := by
    obtain ⟨w, hw⟩ := Finset.card_pos.1 hv.1
    exact (Finset.mem_filter.1 hw).2.2.1
  have hdeg_le_n : ∀ u : V, (mmActivePorts (G.degree u) (y u)).length ≤ n := fun u ↦ by
    rw [mmActivePorts_length N hy u]
    exact (Finset.card_le_univ _).trans hcard
  -- For `u ∈ low`, `u` is adjacent to `v`, active, and has port `q_u` pointing to `v`.
  have hlow_prop : ∀ u ∈ low, H.Adj u v ∧ (y u).matchedPort = none ∧ 0 < deg u ∧ deg u ≤ deg v := by
    intro u hu
    simp only [low, mmActNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨hu.1.1.symm, hu.1.2.2, ?_, hu.2⟩
    exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu.1.1.symm, hu.1.2.2,
      hu.1.2.1⟩⟩
  have hv_not_low : v ∉ low := fun h ↦ G.loopless.irrefl v (H.adj_sub (hlow_prop v h).1)
  -- Define coordinate event `proposesTo v u r`: `r.1 = true` and `u` chooses port to `v`.
  let proposesTo : V → Bool × Fin (n + 1) → Prop := fun u r ↦
    ∃ hvu : G.Adj u v,
      r.1 = true ∧ mmChosenPort (G.degree u) (y u) r.2 = some (N.port u ⟨v, hvu⟩).val
  -- If `ρ v` is acceptor and some `u ∈ low` proposes to `v`, then `v` becomes matched!
  have hgood_imp : ∀ ρ, (ρ v).1 = false → (∃ u ∈ low, proposesTo u (ρ u)) →
      ((mmDetPhase N n y ρ v).matchedPort).isSome = true := by
    intro ρ hrv ⟨u, hu_low, huv_G, hru1, hru_port⟩
    obtain ⟨huv_H, hum, -, -⟩ := hlow_prop u hu_low
    let pv : Fin (G.degree v) := N.port v ⟨u, huv_G.symm⟩
    have hact_pv : (y v).activeEdge pv.val = true := by
      refine (hy.2.2 v pv).2 ?_
      simpa [pv] using ⟨huv_H.symm, hv_m, hum⟩
    -- Check that in round 0, `v` receives `true` on `pv`, so `accPort` is `some _`.
    let dummy : V → Bool × Fin (n + 1) := fun _ ↦ (false, ⟨0, Nat.succ_pos n⟩)
    let st0 : V → MMPhaseState := fun z ↦ (mmPhaseRaw n).init (G.degree z) (y z)
    let st1 := (mmPhaseRaw n).detStep N 0 st0 ρ
    let st2 := (mmPhaseRaw n).detStep N 1 st1 dummy
    have hinc_pv : (mmPhaseRaw n).send 0 (G.degree ((N.port v).symm pv).1)
        (st0 ((N.port v).symm pv).1) (ρ ((N.port v).symm pv).1)
        (N.port ((N.port v).symm pv).1 ⟨v, ((N.port v).symm pv).2.symm⟩) = true := by
      have hsymm : (N.port v).symm pv = ⟨u, huv_G.symm⟩ := by simp [pv]
      have hgen : ∀ (x : G.neighborSet v) (hx : x = ⟨u, huv_G.symm⟩),
          (mmPhaseRaw n).send 0 (G.degree x.1) (st0 x.1) (ρ x.1)
            (N.port x.1 ⟨v, x.2.symm⟩) = true := by
        rintro x rfl
        dsimp only [mmPhaseRaw, st0]
        simp only [↓reduceIte, hum, Option.isNone_none, hru1, hru_port, Bool.and_true,
          beq_self_eq_true]
      exact hgen _ hsymm
    have hacc_some : (st1 v).accPort.isSome = true := by
      have hinc_unfold :
          ((y ((N.port v).symm pv).1).matchedPort.isNone && (ρ ((N.port v).symm pv).1).1 &&
            (mmChosenPort (G.degree ((N.port v).symm pv).1) (y ((N.port v).symm pv).1)
              (ρ ((N.port v).symm pv).1).2 ==
                some (N.port ((N.port v).symm pv).1 ⟨v, ((N.port v).symm pv).2.symm⟩).val)) =
          true := by
        simpa only [mmPhaseRaw, st0, ↓reduceIte] using hinc_pv
      dsimp only [st1, RandPortProtocol.detStep_eq, mmPhaseRaw, st0]
      simp only [↓reduceIte, hv_m, Option.isNone_none, hrv, Bool.false_eq_true, Option.isSome_map]
      exact List.find?_isSome.2 ⟨pv, List.mem_finRange pv, by
        simp only [hact_pv, Bool.true_and]; exact hinc_unfold⟩
    have hnm_some : (st2 v).newMatch.isSome = true := by
      dsimp only [st2, RandPortProtocol.detStep_eq, mmPhaseRaw]
      simp only [Nat.one_ne_zero, ↓reduceIte, hacc_some]
    dsimp only [mmDetPhase, RandPortProtocol.detStep_eq, mmPhaseRaw]
    have hst2_inp : (st2 v).inp = y v := by
      dsimp only [st2, st1, RandPortProtocol.detStep_eq, mmPhaseRaw, st0]
      simp only [Nat.one_ne_zero, ↓reduceIte, hv_m, Option.isNone_none, hrv, Bool.false_eq_true]
    change (match (st2 v).inp.matchedPort with
      | some p => some p | none => (st2 v).newMatch).isSome = true
    rw [hst2_inp, hv_m]
    exact hnm_some
  -- Compute coordinate probabilities via `eval_mmSample_apply`.
  have hpv_false : (p v).toOuterMeasure {r | r.1 = false} = (2 : ℝ≥0∞)⁻¹ := by
    have hlen : (mmActivePorts (G.degree v) (y v)).length = deg v := mmActivePorts_length N hy v
    have hpos : 0 < (mmActivePorts (G.degree v) (y v)).length := hlen ▸ hv.1
    have hle : (mmActivePorts (G.degree v) (y v)).length ≤ n + 1 := (hdeg_le_n v).trans (by omega)
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hsum : (∑ r : Bool × Fin (n + 1), {r | r.1 = false}.indicator (p v) r) =
        ∑ k : Fin (n + 1),
          if k.val < (mmActivePorts (G.degree v) (y v)).length then
            (2 * ((mmActivePorts (G.degree v) (y v)).length : ℝ≥0∞))⁻¹
          else 0 := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue : (∑ k : Fin (n + 1), {r : Bool × Fin (n + 1) | r.1 = false}.indicator (p v)
          (true, k)) = 0 := Finset.sum_eq_zero fun k _ ↦ by
        rw [Set.indicator_of_notMem]; simp
      rw [htrue, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Set.indicator_of_mem (by rfl)]
      exact eval_mmSample_apply hv_m hpos hle (false, k)
    rw [hsum]
    set L := (mmActivePorts (G.degree v) (y v)).length
    have hcnt : (Finset.univ.filter fun k : Fin (n + 1) ↦ k.val < L).card = L := by
      have hbij : (Finset.univ.filter fun k : Fin (n + 1) ↦ k.val < L).card =
          (Finset.univ : Finset (Fin L)).card := by
        refine Finset.card_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.1 hk).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun k₁ _ k₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      rw [hbij, Finset.card_fin]
    rw [← Finset.sum_filter, Finset.sum_const, hcnt, nsmul_eq_mul,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
      ← mul_assoc, mul_comm (L : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hpos.ne') (ENNReal.natCast_ne_top L), mul_one]
  have hpu_prop : ∀ u ∈ low,
      (p u).toOuterMeasure {r | proposesTo u r} = (2 * (deg u : ℝ≥0∞))⁻¹ := by
    intro u hu
    obtain ⟨huv_H, hum, hpos_u, -⟩ := hlow_prop u hu
    have hlen : (mmActivePorts (G.degree u) (y u)).length = deg u := mmActivePorts_length N hy u
    have hpos : 0 < (mmActivePorts (G.degree u) (y u)).length := hlen ▸ hpos_u
    have hle : (mmActivePorts (G.degree u) (y u)).length ≤ n + 1 := (hdeg_le_n u).trans (by omega)
    let qu : Fin (G.degree u) := N.port u ⟨v, H.adj_sub huv_H⟩
    have hqu_mem : qu ∈ mmActivePorts (G.degree u) (y u) := by
      simp only [mmActivePorts, List.mem_filter, List.mem_finRange, true_and]
      refine (hy.2.2 u qu).2 ?_
      simpa [qu] using ⟨huv_H, hum, hv_m⟩
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 hqu_mem
    have hnodup : (mmActivePorts (G.degree u) (y u)).Nodup := (List.nodup_finRange _).filter _
    let r0 : Bool × Fin (n + 1) := (true, ⟨idx, by omega⟩)
    have hset : {r | proposesTo u r} = {r0} := by
      ext r
      simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨huv_G, hr1, hch⟩
        have hqu_eq : N.port u ⟨v, huv_G⟩ = qu := rfl
        rw [hqu_eq] at hch
        dsimp only [mmChosenPort] at hch
        split_ifs at hch with hlt
        simp only [Option.some.injEq] at hch
        have hget : (mmActivePorts (G.degree u) (y u))[r.2.val] =
            (mmActivePorts (G.degree u) (y u))[idx] := by
          rw [hidx_eq]; exact Fin.ext hch
        have hidx_r : r.2.val = idx := (List.Nodup.getElem_inj_iff hnodup).1 hget
        ext
        · exact hr1
        · exact hidx_r
      · rintro rfl
        refine ⟨H.adj_sub huv_H, rfl, ?_⟩
        dsimp only [mmChosenPort, r0]
        rw [dite_eq_left hidx_lt, hidx_eq]
    rw [hset, PMF.toOuterMeasure_apply_singleton]
    have hm_r0 := eval_mmSample_apply hum hpos hle r0
    dsimp only [r0] at hm_r0
    rw [ite_eq_left hidx_lt, hlen] at hm_r0
    exact hm_r0
  -- Apply rectangle identity `pi_toOuterMeasure_pi` to `A` and `A ∩ Bᶜ`.
  let QA : V → Set (Bool × Fin (n + 1)) := fun u ↦
    if u = v then {r | r.1 = false} else Set.univ
  let Qmiss : V → Set (Bool × Fin (n + 1)) := fun u ↦
    if u = v then {r | r.1 = false}
    else if u ∈ low then {r | ¬ proposesTo u r}
    else Set.univ
  have hA_meas : μ.toOuterMeasure {ρ | ∀ u, ρ u ∈ QA u} = (2 : ℝ≥0∞)⁻¹ := by
    rw [pi_toOuterMeasure_pi]
    rw [Finset.prod_eq_single v]
    · simp only [QA, ↓reduceIte, hpv_false]
    · intro u _ huv
      simp only [QA, huv, ↓reduceIte]
      rw [PMF.toOuterMeasure_apply, Set.indicator_univ, (p u).tsum_coe]
    · intro hv0; exact absurd (Finset.mem_univ v) hv0
  have hmiss_meas : μ.toOuterMeasure {ρ | ∀ u, ρ u ∈ Qmiss u} =
      (2 : ℝ≥0∞)⁻¹ * ∏ u ∈ low, (1 - (2 * (deg u : ℝ≥0∞))⁻¹) := by
    rw [pi_toOuterMeasure_pi]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    have hv_fac : (p v).toOuterMeasure (Qmiss v) = (2 : ℝ≥0∞)⁻¹ := by
      simp only [Qmiss, ↓reduceIte, hpv_false]
    rw [hv_fac]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_erase.2 ⟨Finset.subset_univ low, hv_not_low⟩)]
    · refine Finset.prod_congr rfl fun u hu ↦ ?_
      have huv : u ≠ v := fun h ↦ hv_not_low (h ▸ hu)
      simp only [Qmiss, huv, hu, ↓reduceIte]
      have hcomp := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal (p u)
        {r | proposesTo u r}
      rw [hpu_prop u hu, add_comm] at hcomp
      have hne : (2 * (deg u : ℝ≥0∞))⁻¹ ≠ ⊤ := by
        obtain ⟨-, -, hpos_u, -⟩ := hlow_prop u hu
        exact ENNReal.inv_ne_top.2 (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hpos_u.ne'))
      exact ENNReal.eq_sub_of_add_eq hne hcomp
    · intro u _ hu_not
      have huv : u ≠ v := (Finset.mem_erase.1 ‹u ∈ Finset.univ.erase v›).1
      simp only [Qmiss, huv, hu_not, ↓reduceIte]
      rw [PMF.toOuterMeasure_apply, Set.indicator_univ, (p u).tsum_coe]
  -- Bound the product in `ℝ` using `prod_one_sub_le_inv_one_add_sum`.
  have hprod_le : ∏ u ∈ low, (1 - (2 * (deg u : ℝ≥0∞))⁻¹) ≤ 6 / 7 := by
    let q : V → ℝ := fun u ↦ 1 / (2 * (deg u : ℝ))
    have hq0 : ∀ u ∈ low, 0 ≤ q u := fun u _ ↦ by dsimp [q]; positivity
    have hq1 : ∀ u ∈ low, q u ≤ 1 := fun u hu ↦ by
      have hpos : (1 : ℝ) ≤ (deg u : ℝ) := by exact_mod_cast (hlow_prop u hu).2.2.1
      dsimp [q]; rw [div_le_one (by linarith)]; linarith
    have hreal := prod_one_sub_le_inv_one_add_sum low q hq0 hq1
    have hsum_ge : (1 : ℝ) / 6 ≤ ∑ u ∈ low, q u := by
      have hdv_pos : (0 : ℝ) < (deg v : ℝ) := by exact_mod_cast hv.1
      have hlow_ge : (deg v : ℝ) ≤ 3 * (low.card : ℝ) := by exact_mod_cast hv.2
      have hterm : ∀ u ∈ low, 1 / (2 * (deg v : ℝ)) ≤ q u := fun u hu ↦ by
        have hdu_pos : (0 : ℝ) < (deg u : ℝ) := by exact_mod_cast (hlow_prop u hu).2.2.1
        have hdu_le : (deg u : ℝ) ≤ (deg v : ℝ) := by exact_mod_cast (hlow_prop u hu).2.2.2
        dsimp [q]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      calc (1 : ℝ) / 6 = (deg v : ℝ) / (6 * (deg v : ℝ)) := by field_simp
        _ ≤ (3 * (low.card : ℝ)) / (6 * (deg v : ℝ)) := by
            exact div_le_div_of_nonneg_right hlow_ge (by positivity)
        _ = (low.card : ℝ) * (1 / (2 * (deg v : ℝ))) := by field_simp; ring
        _ = ∑ _u ∈ low, 1 / (2 * (deg v : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ low, q u := Finset.sum_le_sum hterm
    have hreal_67 : ∏ u ∈ low, (1 - q u) ≤ 6 / 7 := by
      refine hreal.trans ?_
      rw [div_le_div_iff₀ (by linarith [Finset.sum_nonneg hq0]) (by norm_num)]
      linarith
    have hcast : ∏ u ∈ low, (1 - (2 * (deg u : ℝ≥0∞))⁻¹) =
        ENNReal.ofReal (∏ u ∈ low, (1 - q u)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun u hu ↦ by linarith [hq1 u hu]]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      have hpos_u : (0 : ℝ) < (deg u : ℝ) := by exact_mod_cast (hlow_prop u hu).2.2.1
      rw [ENNReal.ofReal_sub _ (hq0 u hu), ENNReal.ofReal_one]
      congr 1
      dsimp [q]
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [hcast]
    calc ENNReal.ofReal (∏ u ∈ low, (1 - q u))
        ≤ ENNReal.ofReal (6 / 7) := ENNReal.ofReal_le_ofReal hreal_67
      _ = 6 / 7 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  -- Combine `A ⊆ (A ∩ Bᶜ) ∪ Matched`: `μ(A) ≤ μ(A ∩ Bᶜ) + μ(Matched)`.
  have hsub : {ρ | ∀ u, ρ u ∈ QA u} ⊆
      {ρ | ∀ u, ρ u ∈ Qmiss u} ∪ {ρ | ((mmDetPhase N n y ρ v).matchedPort).isSome = true} := by
    intro ρ hA
    by_cases hex : ∃ u ∈ low, proposesTo u (ρ u)
    · right
      have hrv : (ρ v).1 = false := by
        have := hA v; simpa [QA] using this
      exact hgood_imp ρ hrv hex
    · left
      intro u
      by_cases huv : u = v
      · subst huv; have := hA u; simpa [QA, Qmiss] using this
      · by_cases hul : u ∈ low
        · simp only [Qmiss, huv, hul, ↓reduceIte]
          exact fun h ↦ hex ⟨u, hul, h⟩
        · simp [Qmiss, huv, hul]
  have hle_sum : μ.toOuterMeasure {ρ | ∀ u, ρ u ∈ QA u} ≤
      μ.toOuterMeasure {ρ | ∀ u, ρ u ∈ Qmiss u} +
        μ.toOuterMeasure {ρ | ((mmDetPhase N n y ρ v).matchedPort).isSome = true} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    refine tsum_le_tsum fun ρ ↦ ?_
    by_cases hA : ρ ∈ {ρ | ∀ u, ρ u ∈ QA u}
    · rw [Set.indicator_of_mem hA]
      rcases hsub hA with h1 | h2
      · rw [Set.indicator_of_mem h1]; exact le_add_right le_rfl
      · rw [Set.indicator_of_mem h2]; exact le_add_left le_rfl
    · rw [Set.indicator_of_notMem hA]; exact zero_le
  rw [hA_meas, hmiss_meas] at hle_sum
  have hmiss_le : (2 : ℝ≥0∞)⁻¹ * ∏ u ∈ low, (1 - (2 * (deg u : ℝ≥0∞))⁻¹) ≤ 3 / 7 := by
    calc (2 : ℝ≥0∞)⁻¹ * ∏ u ∈ low, (1 - (2 * (deg u : ℝ≥0∞))⁻¹)
        ≤ (2 : ℝ≥0∞)⁻¹ * (6 / 7) := mul_le_mul_of_nonneg_left hprod_le zero_le
      _ = 3 / 7 := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
            ← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_ofNat 7,
            ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 7),
            ← ENNReal.ofReal_mul (by positivity),
            show (2 : ℝ)⁻¹ * (6 / 7) = 3 / 7 by norm_num,
            ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hsum_le : (2 : ℝ≥0∞)⁻¹ ≤ (3 / 7 : ℝ≥0∞) +
      μ.toOuterMeasure {ρ | ((mmDetPhase N n y ρ v).matchedPort).isSome = true} :=
    hle_sum.trans (add_le_add hmiss_le le_rfl)
  have h14 : ((1 : ℝ≥0∞) / 14) + (3 / 7 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 14, ← ENNReal.ofReal_ofNat 3,
      ← ENNReal.ofReal_ofNat 7, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 14),
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 7),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; norm_num
  have h37_ne : (3 / 7 : ℝ≥0∞) ≠ ⊤ := by
    exact ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  rw [← h14, add_comm ((1 : ℝ≥0∞) / 14)] at hsum_le
  exact (ENNReal.add_le_add_iff_left h37_ne).1 hsum_le

/-- One-phase expected contraction: `28 * E[|D_act(y')|] ≤ 27 * |D_act(y)|`. -/
private theorem one_phase_expected_decay {V : Type} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {uid : V → ℕ} {H : G.Subgraph} {n : ℕ}
    (hcard : Fintype.card V ≤ n) {y : V → MMLoopInput} (hy : ValidMMLoop N uid H y) :
    (28 : ℝ≥0∞) *
      (∑' y', ProbComp.eval ((mmPhaseRaw n).run N y 3) y' * ((mmDirActEdges H y').card : ℝ≥0∞)) ≤
      (27 : ℝ≥0∞) * ((mmDirActEdges H y).card : ℝ≥0∞) := by
  classical
  let p : V → PMF (Bool × Fin (n + 1)) := fun u ↦ ProbComp.eval (mmSample n (G.degree u) (y u))
  let μ := Cslib.Probability.PMF.pi p
  rw [eval_mmPhaseRaw_run_three N n y, Cslib.Probability.PMF.tsum_map_mul]
  let D := mmDirActEdges H y
  let D_good := D.filter fun e ↦ mmIsGood H y e.1 ∨ mmIsGood H y e.2
  -- Every directed active edge of `mmDetPhase N n y ρ` belongs to `D`.
  have hsub_D : ∀ ρ, mmDirActEdges H (mmDetPhase N n y ρ) ⊆ D := by
    intro ρ e he
    simp only [D, mmDirActEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨he.1, mmDetPhase_matchedPort_none_of_none N he.2.1,
      mmDetPhase_matchedPort_none_of_none N he.2.2⟩
  -- Express `E[|D'|]` as sum over `e ∈ D` of survival probabilities.
  have hexp_eq : (∑' ρ, μ ρ * ((mmDirActEdges H (mmDetPhase N n y ρ)).card : ℝ≥0∞)) =
      ∑ e ∈ D, μ.toOuterMeasure {ρ | e ∈ mmDirActEdges H (mmDetPhase N n y ρ)} := by
    rw [tsum_fintype]
    have hcard_sum : ∀ ρ, ((mmDirActEdges H (mmDetPhase N n y ρ)).card : ℝ≥0∞) =
        ∑ e ∈ D, ({ρ | e ∈ mmDirActEdges H (mmDetPhase N n y ρ)} : Set _).indicator 1 ρ := by
      intro ρ
      have h1 : (mmDirActEdges H (mmDetPhase N n y ρ)) =
          D.filter (fun e ↦ e ∈ mmDirActEdges H (mmDetPhase N n y ρ)) := by
        ext e; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨hsub_D ρ h, h⟩, fun h ↦ h.2⟩
      rw [h1, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ mmDirActEdges H (mmDetPhase N n y ρ) <;> simp [he]
    simp_rw [hcard_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, tsum_fintype]
  -- Bound each edge's survival probability: `≤ 13/14` if `e ∈ D_good`, `≤ 1` otherwise.
  have hsurv_good : ∀ e ∈ D_good,
      μ.toOuterMeasure {ρ | e ∈ mmDirActEdges H (mmDetPhase N n y ρ)} ≤ 13 / 14 := by
    intro e he
    have hgood : mmIsGood H y e.1 ∨ mmIsGood H y e.2 := (Finset.mem_filter.1 he).2
    have hmatch_ge : ∀ v, mmIsGood H y v →
        (∀ ρ, e ∈ mmDirActEdges H (mmDetPhase N n y ρ) →
          ¬ ((mmDetPhase N n y ρ v).matchedPort).isSome = true) →
        μ.toOuterMeasure {ρ | e ∈ mmDirActEdges H (mmDetPhase N n y ρ)} ≤ 13 / 14 := by
      intro v hv hdisj
      have hge := prob_matched_ge_of_good N hcard hy hv
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_compl_le_one_sub μ _ hge
      have hsub : {ρ | e ∈ mmDirActEdges H (mmDetPhase N n y ρ)} ⊆
          {ρ | ((mmDetPhase N n y ρ v).matchedPort).isSome = true}ᶜ := fun ρ hρ ↦ hdisj ρ hρ
      refine (MeasureTheory.OuterMeasure.mono _ hsub).trans (hcompl.trans_eq ?_)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 14, ← ENNReal.ofReal_ofNat 13,
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 14),
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 14),
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; norm_num
    rcases hgood with h1 | h2
    · exact hmatch_ge e.1 h1 fun ρ hρ ↦ by
        simp only [mmDirActEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
        simp [hρ.2.1]
    · exact hmatch_ge e.2 h2 fun ρ hρ ↦ by
        simp only [mmDirActEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
        simp [hρ.2.2]
  -- Sum the per-edge bounds in `ℝ≥0∞`.
  rw [hexp_eq, Finset.mul_sum]
  have hsplit := (Finset.sum_filter_add_sum_filter_not D
    (fun e ↦ mmIsGood H y e.1 ∨ mmIsGood H y e.2)
    (fun e ↦ (28 : ℝ≥0∞) * μ.toOuterMeasure {ρ | e ∈ mmDirActEdges H (mmDetPhase N n y ρ)})).symm
  rw [hsplit]
  have h1 : (∑ e ∈ D_good, (28 : ℝ≥0∞) *
      μ.toOuterMeasure {ρ | e ∈ mmDirActEdges H (mmDetPhase N n y ρ)}) ≤
      26 * (D_good.card : ℝ≥0∞) := by
    calc (∑ e ∈ D_good, (28 : ℝ≥0∞) *
          μ.toOuterMeasure {ρ | e ∈ mmDirActEdges H (mmDetPhase N n y ρ)})
        ≤ ∑ _e ∈ D_good, (28 : ℝ≥0∞) * (13 / 14) :=
          Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hsurv_good e he) zero_le
      _ = (D_good.card : ℝ≥0∞) * ((28 : ℝ≥0∞) * (13 / 14)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 26 * (D_good.card : ℝ≥0∞) := by
          have h26 : (28 : ℝ≥0∞) * (13 / 14) = 26 := by
            rw [← ENNReal.ofReal_ofNat 28, ← ENNReal.ofReal_ofNat 13, ← ENNReal.ofReal_ofNat 14,
              ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 14),
              ← ENNReal.ofReal_mul (by norm_num),
              show (28 : ℝ) * (13 / 14) = 26 by norm_num, ENNReal.ofReal_ofNat]
          rw [h26, mul_comm]
  have h2 : (∑ e ∈ D.filter (fun e ↦ ¬ (mmIsGood H y e.1 ∨ mmIsGood H y e.2)),
      (28 : ℝ≥0∞) * μ.toOuterMeasure {ρ | e ∈ mmDirActEdges H (mmDetPhase N n y ρ)}) ≤
      28 * ((D.filter fun e ↦ ¬ (mmIsGood H y e.1 ∨ mmIsGood H y e.2)).card : ℝ≥0∞) := by
    calc _ ≤ ∑ _e ∈ D.filter (fun e ↦ ¬ (mmIsGood H y e.1 ∨ mmIsGood H y e.2)), (28 : ℝ≥0∞) * 1 :=
          Finset.sum_le_sum fun e _ ↦
            mul_le_mul_of_nonneg_left (Cslib.Probability.PMF.toOuterMeasure_le_one _ _) zero_le
      _ = 28 * ((D.filter fun e ↦ ¬ (mmIsGood H y e.1 ∨ mmIsGood H y e.2)).card : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm]
  have hcard_sum : D_good.card +
      (D.filter fun e ↦ ¬ (mmIsGood H y e.1 ∨ mmIsGood H y e.2)).card = D.card :=
    Finset.card_filter_add_card_filter_not _
  have h2good : D.card ≤ 2 * D_good.card := two_mul_good_dirEdges_ge H y
  have hnat : 26 * D_good.card +
      28 * (D.filter fun e ↦ ¬ (mmIsGood H y e.1 ∨ mmIsGood H y e.2)).card ≤ 27 * D.card := by
    omega
  refine (add_le_add h1 h2).trans ?_
  exact_mod_cast hnat

/-- **Randomized Maximal Matching Specification**: on any subgraph `H` of an `n`-node graph `G`,
`randMaximalMatchingProtocol n B hB` runs in `120 * (c + 2) * Nat.clog 2 (n + 2)` `B`-bit
`CONGEST` rounds (`B ≥ 1`), ALWAYS outputs a valid partial port matching on `H` (probability-1
validity), and fails to be a maximal matching on `H` with probability at most
`((n + 2 : ℝ≥0∞) ^ c)⁻¹`. -/
theorem randMaximalMatching_spec {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {n B c : ℕ} (hB : 1 ≤ B) (hcard : Fintype.card V ≤ n)
    (uid : V → ℕ) (H : G.Subgraph) :
    let μ := ProbComp.eval
      ((randMaximalMatchingProtocol n B hB).run N (mkLocalSubgraphInput N uid H)
        (randMaximalMatchingRounds n c))
    (∀ out ∈ μ.support, ∀ u p, out u = some p → ∃ hp : p < G.degree u,
      let w := ((N.port u).symm ⟨p, hp⟩).1
      H.Adj u w ∧ out w = some (N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩).val) ∧
    μ.toOuterMeasure {out | ¬ IsMaximalPortMatching N H out} ≤
      ((n + 2 : ℝ≥0∞) ^ c)⁻¹ := by
  classical
  let K : (V → MMLoopInput) → PMF (V → MMLoopInput) :=
    fun y ↦ ProbComp.eval ((mmPhaseRaw n).run N y 3)
  let x0 : V → MMLoopInput := fun u ↦
    let sub := mkLocalSubgraphInput N uid H u
    { sub := sub, activeEdge := fun p ↦ sub.inV' && sub.edgeInE' p, matchedPort := none }
  let m : ℕ := 40 * (c + 2) * Nat.clog 2 (n + 2)
  have hrounds : randMaximalMatchingRounds n c = m * 3 := by
    dsimp only [randMaximalMatchingRounds, m]; ring
  have hμ_eq : ProbComp.eval ((randMaximalMatchingProtocol n B hB).run N
      (mkLocalSubgraphInput N uid H) (randMaximalMatchingRounds n c)) =
      (RandPortProtocol.pmfIter K m x0).map (fun y u ↦ (y u).matchedPort) := by
    unfold randMaximalMatchingProtocol
    rw [RandPortProtocol.eval_mapOutput_run, RandPortProtocol.comapInput_run, hrounds]
    have hinit_id : ∀ deg y, (mmPhaseProtocol n B hB).output
        ((mmPhaseProtocol n B hB).init deg y) = y := fun _ _ ↦ rfl
    rw [RandPortProtocol.eval_repeatLoop_run N (by decide : 0 < 3) _ hinit_id _ m]
    have hK : (fun y ↦ ProbComp.eval ((mmPhaseProtocol n B hB).run N y 3)) = K := by
      funext y; rw [mmPhaseProtocol_run]
    rw [hK]
    rfl
  have hx0_valid : ValidMMLoop N uid H x0 := by
    refine ⟨fun _ ↦ rfl, (fun _ _ h ↦ nomatch h), fun u p ↦ ?_⟩
    dsimp only [x0]
    rw [Bool.and_eq_true, mkLocalSubgraphInput_inV'_eq_true, mkLocalSubgraphInput_edgeInE'_eq_true]
    exact ⟨fun h ↦ ⟨h.2, rfl, rfl⟩, fun h ↦ ⟨H.edge_vert h.1, h.1⟩⟩
  have hK_inv : ∀ y, ValidMMLoop N uid H y → ∀ y' ∈ (K y).support, ValidMMLoop N uid H y' := by
    intro y hy y' hy'
    dsimp only [K] at hy'
    rw [eval_mmPhaseRaw_run_three, PMF.mem_support_map_iff] at hy'
    obtain ⟨ρ, -, rfl⟩ := hy'
    exact mmDetPhase_valid N hy ρ
  have hsupp_valid := pmfIter_support_inv K (ValidMMLoop N uid H) hK_inv hx0_valid m
  dsimp only
  rw [hμ_eq]
  refine ⟨?_, ?_⟩
  · intro out hout
    rw [PMF.mem_support_map_iff] at hout
    obtain ⟨y, hy_supp, rfl⟩ := hout
    exact (hsupp_valid y hy_supp).2.1
  · -- Markov inequality on `|mmDirActEdges H y|`.
    have hdecay := pow_mul_expect_pmfIter_le K (ValidMMLoop N uid H)
      (fun y ↦ ((mmDirActEdges H y).card : ℝ≥0∞)) hK_inv
      (fun y hy ↦ one_phase_expected_decay N hcard hy) hx0_valid m
    have hbad_sub : (fun y u ↦ (y u).matchedPort) ⁻¹' {out | ¬ IsMaximalPortMatching N H out} ∩
        (RandPortProtocol.pmfIter K m x0).support ⊆
        {y | (1 : ℝ≥0∞) ≤ ((mmDirActEdges H y).card : ℝ≥0∞)} := by
      intro y ⟨hy_bad, hy_supp⟩
      have hval := hsupp_valid y hy_supp
      have hnot_max : ¬ (∀ u v, H.Adj u v →
          ((y u).matchedPort).isSome ∨ ((y v).matchedPort).isSome) := fun hall ↦
        hy_bad ⟨hval.2.1, hall⟩
      push Not at hnot_max
      obtain ⟨u, v, huv, hu, hv⟩ := hnot_max
      have hu' : (y u).matchedPort = none :=
        Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 (Bool.eq_false_iff.2 hu))
      have hv' : (y v).matchedPort = none :=
        Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 (Bool.eq_false_iff.2 hv))
      have hpos : 1 ≤ (mmDirActEdges H y).card :=
        Finset.card_pos.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, huv, hu', hv'⟩⟩
      exact_mod_cast hpos
    have hprob_le_markov :
        ((RandPortProtocol.pmfIter K m x0).map (fun y u ↦ (y u).matchedPort)).toOuterMeasure
          {out | ¬ IsMaximalPortMatching N H out} ≤
        (RandPortProtocol.pmfIter K m x0).toOuterMeasure
          {y | (1 : ℝ≥0∞) ≤ ((mmDirActEdges H y).card : ℝ≥0∞)} := by
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun y ↦ ?_
      by_cases hy_s : y ∈ (RandPortProtocol.pmfIter K m x0).support
      · by_cases hy_b : y ∈ (fun y u ↦ (y u).matchedPort) ⁻¹'
            {out | ¬ IsMaximalPortMatching N H out}
        · rw [Set.indicator_of_mem hy_b, Set.indicator_of_mem (hbad_sub ⟨hy_b, hy_s⟩)]
        · rw [Set.indicator_of_notMem hy_b]; exact zero_le
      · rw [Set.indicator_apply, Set.indicator_apply, (PMF.apply_eq_zero_iff _ y).2 hy_s]
        split_ifs <;> simp
    have hmarkov := Cslib.Probability.PMF.mul_toOuterMeasure_le_tsum
      (RandPortProtocol.pmfIter K m x0) (fun y ↦ ((mmDirActEdges H y).card : ℝ≥0∞)) 1
    rw [one_mul] at hmarkov
    -- Arithmetic bound: `27^m * (n + 2)^(c + 2) ≤ 28^m`.
    have hD0_le : (mmDirActEdges H x0).card ≤ (n + 2) ^ 2 := by
      have h1 : (mmDirActEdges H x0).card ≤ Fintype.card (V × V) := Finset.card_le_univ _
      rw [Fintype.card_prod] at h1
      nlinarith
    have h27_28 : 27 ^ 40 * 2 ≤ 28 ^ 40 := by norm_num
    have hpow_nat : 27 ^ m * (n + 2) ^ (c + 2) ≤ 28 ^ m := by
      set L := Nat.clog 2 (n + 2)
      have hn_le : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
      have hpow_n : (n + 2) ^ (c + 2) ≤ 2 ^ ((c + 2) * L) := by
        rw [Nat.mul_comm, pow_mul]
        exact Nat.pow_le_pow_left hn_le (c + 2)
      have hstep : (27 ^ 40 * 2) ^ ((c + 2) * L) ≤ (28 ^ 40) ^ ((c + 2) * L) :=
        Nat.pow_le_pow_left h27_28 ((c + 2) * L)
      rw [mul_pow, ← pow_mul, ← pow_mul] at hstep
      have hm_eq : 40 * ((c + 2) * L) = m := by dsimp only [m, L]; ring
      rw [hm_eq] at hstep
      exact (Nat.mul_le_mul_left (27 ^ m) hpow_n).trans hstep
    have h28_ne0 : ((28 : ℝ≥0∞) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    have h28_ne_top : ((28 : ℝ≥0∞) ^ m) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [ENNReal.le_inv_iff_mul_le]
    have hmul_le : ((28 : ℝ≥0∞) ^ m) *
        (((RandPortProtocol.pmfIter K m x0).map (fun y u ↦ (y u).matchedPort)).toOuterMeasure
          {out | ¬ IsMaximalPortMatching N H out} * ((n + 2 : ℝ≥0∞) ^ c)) ≤
        ((28 : ℝ≥0∞) ^ m) * 1 := by
      calc ((28 : ℝ≥0∞) ^ m) *
            (((RandPortProtocol.pmfIter K m x0).map (fun y u ↦ (y u).matchedPort)).toOuterMeasure
              {out | ¬ IsMaximalPortMatching N H out} * ((n + 2 : ℝ≥0∞) ^ c))
          = ((n + 2 : ℝ≥0∞) ^ c) * (((28 : ℝ≥0∞) ^ m) *
              ((RandPortProtocol.pmfIter K m x0).map (fun y u ↦ (y u).matchedPort)).toOuterMeasure
                {out | ¬ IsMaximalPortMatching N H out}) := by ring
        _ ≤ ((n + 2 : ℝ≥0∞) ^ c) * (((28 : ℝ≥0∞) ^ m) *
              (∑' y, RandPortProtocol.pmfIter K m x0 y * ((mmDirActEdges H y).card : ℝ≥0∞))) := by
            gcongr; exact hprob_le_markov.trans hmarkov
        _ ≤ ((n + 2 : ℝ≥0∞) ^ c) * (((27 : ℝ≥0∞) ^ m) * ((mmDirActEdges H x0).card : ℝ≥0∞)) := by
            gcongr
        _ ≤ ((n + 2 : ℝ≥0∞) ^ c) * (((27 : ℝ≥0∞) ^ m) * ((n + 2 : ℝ≥0∞) ^ 2)) := by
            gcongr; exact_mod_cast hD0_le
        _ = ((27 : ℝ≥0∞) ^ m) * ((n + 2 : ℝ≥0∞) ^ (c + 2)) := by
            rw [pow_add]; ring
        _ ≤ ((28 : ℝ≥0∞) ^ m) * 1 := by
            rw [mul_one]; exact_mod_cast hpow_nat
    exact (ENNReal.mul_le_mul_iff_right h28_ne0 h28_ne_top).1 hmul_le

end Papers.arxiv_2011_10014
