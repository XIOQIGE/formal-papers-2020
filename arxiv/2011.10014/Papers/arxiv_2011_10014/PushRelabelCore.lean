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
public import Papers.arxiv_2011_10014.Primitives

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2011_10014.MatchingHelpers

/-!
# Push-Relabel Dual-Threshold Engine for Diameter-Linear Bipartite MVC Approximation

Implements a self-contained deterministic and randomized `O(log n)`-bit `CONGEST` push-relabel
engine converting any bipartite maximal-matching subroutine (of round complexity `T_mm`) into a
`(1 + ε)`-approximate minimum vertex cover of a subgraph `G'` of a diameter-`D` bipartite graph `G`
in `O(D + (T_mm + 1) / ε^3)` rounds.

## Main definitions

* `Papers.arxiv_2011_10014.IsMaximalPortMatching`: specification for a port-numbered maximal
  matching subroutine on a subgraph `H` of `G`.
* `Papers.arxiv_2011_10014.PRConfig`, `PRInvariant`, `prStep`: pure combinatorial push-relabel
  matching-and-label state and transition.
* `Papers.arxiv_2011_10014.pushRelabelDetProtocol`, `pushRelabelRandProtocol`: deterministic and
  randomized `CONGEST` compilers producing `(1 + ε)`-approximate minimum vertex covers from any
  maximal-matching protocol.

## Main results

* `Papers.arxiv_2011_10014.pushRelabelDet_spec`: deterministic `(1 + ε)`-approximation in
  `4 * D + (k' + k'^3) * (T_mm + 2) + k'^3 + k'` CONGEST rounds.
* `Papers.arxiv_2011_10014.pushRelabelRand_spec`: randomized `(1 + ε)`-approximation with
  probability-1 vertex-cover validity and failure probability at most `(k' + k'^3) * p_fail`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Randomized Context-Carrying & Block-Repeat Combinators -/

namespace RandPortProtocol

/-- Run randomized protocol `P` while carrying an immutable per-node context `C`. -/
@[expose] def carry {C I S M R O : Type} (P : RandPortProtocol I S M R O) :
    RandPortProtocol (C × I) (C × S) M R (C × O) where
  init d ci := (ci.1, P.init d ci.2)
  sample r d cs := P.sample r d cs.2
  send r d cs ρ p := P.send r d cs.2 ρ p
  recv r d cs ρ inc := (cs.1, P.recv r d cs.2 ρ inc)
  output cs := (cs.1, P.output cs.2)

private theorem pmf_map_pure {α β : Type*} (a : α) (f : α → β) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext b; simp [PMF.pure_apply]

/-- `carry` preserves the output distribution on the second component while carrying `C`. -/
theorem eval_carry_run {V C I S M R O : Type} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    (P : RandPortProtocol I S M R O) (x : V → C × I) (r : ℕ) :
    ProbComp.eval (P.carry.run N x r) =
      (ProbComp.eval (P.run N (fun u ↦ (x u).2) r)).map fun out u ↦ ((x u).1, out u) := by
  suffices h : ProbComp.eval (P.carry.states N x r) =
      (ProbComp.eval (P.states N (fun u ↦ (x u).2) r)).map fun st u ↦ ((x u).1, st u) by
    rw [run_eq, run_eq, ProbComp.eval_map, ProbComp.eval_map, h, PMF.map_comp, PMF.map_comp]
    rfl
  induction r with
  | zero =>
    rw [states_zero, states_zero, ProbComp.eval_pure, ProbComp.eval_pure, pmf_map_pure]
    rfl
  | succ r ih =>
    rw [states_succ, states_succ, ProbComp.eval_bind, ProbComp.eval_bind, ih,
      PMF.bind_map, PMF.map_bind]
    congr 1; funext st
    dsimp only [Function.comp_apply]
    rw [step_eq, step_eq]
    simp only [carry, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind]
    congr 1; funext ρ
    rw [pmf_map_pure]
    rfl

/-- Repeat an `L`-round randomized protocol `P : RandPortProtocol I S M R I` sequentially,
feeding the round-`L` output back as the next block's input. -/
@[expose] def repeatLoop {I S M R : Type} (L : ℕ)
    (P : RandPortProtocol I S M R I) : RandPortProtocol I S M R I where
  init := P.init
  sample r d s := P.sample (r % L) d s
  send r d s ρ p := P.send (r % L) d s ρ p
  recv r d s ρ inc :=
    let s' := P.recv (r % L) d s ρ inc
    if (r + 1) % L = 0 then P.init d (P.output s') else s'
  output := P.output

/-- Kleisli `m`-fold iterate of a Markov kernel `K : α → PMF α`. -/
@[expose] noncomputable def pmfIter {α : Type*} (K : α → PMF α) : ℕ → α → PMF α
  | 0, x => PMF.pure x
  | m + 1, x => (pmfIter K m x).bind K

/-- Zero-step equation for `pmfIter`. -/
theorem pmfIter_zero {α : Type*} (K : α → PMF α) (x : α) :
    pmfIter K 0 x = PMF.pure x := rfl

/-- Successor-step equation for `pmfIter`. -/
theorem pmfIter_succ {α : Type*} (K : α → PMF α) (m : ℕ) (x : α) :
    pmfIter K (m + 1) x = (pmfIter K m x).bind K := rfl

/-- Running `repeatLoop L P` for `m * L` rounds equals the `m`-fold Markov iterate of `P` run for
`L` rounds (provided `L ≥ 1` and `P.output (P.init d x) = x`). -/
theorem eval_repeatLoop_run {V I S M R : Type} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    {L : ℕ} (hL : 0 < L) (P : RandPortProtocol I S M R I)
    (hinit : ∀ d x, P.output (P.init d x) = x) (x : V → I) (m : ℕ) :
    ProbComp.eval ((repeatLoop L P).run N x (m * L)) =
      pmfIter (fun y ↦ ProbComp.eval (P.run N y L)) m x := by
  have hblk : ∀ q : ℕ,
      ProbComp.eval ((repeatLoop L P).states N x (q * L)) =
        (pmfIter (fun y ↦ ProbComp.eval (P.run N y L)) q x).map
          fun y u ↦ P.init (G.degree u) (y u) := by
    intro q
    induction q with
    | zero =>
      rw [Nat.zero_mul, states_zero, ProbComp.eval_pure, pmfIter, pmf_map_pure]
      rfl
    | succ q ihq =>
      have hsub : ∀ rem < L,
          ProbComp.eval ((repeatLoop L P).states N x (q * L + rem)) =
            (pmfIter (fun y ↦ ProbComp.eval (P.run N y L)) q x).bind
              fun y ↦ ProbComp.eval (P.states N y rem) := by
        intro rem hrem
        induction rem with
        | zero =>
          rw [Nat.add_zero, ihq, PMF.map]
          congr 1; funext y
          rw [states_zero, ProbComp.eval_pure]; rfl
        | succ k ihk =>
          rw [← Nat.add_assoc, states_succ, ProbComp.eval_bind, ihk (by omega), PMF.bind_bind]
          congr 1; funext y
          rw [states_succ, ProbComp.eval_bind]
          congr 1; funext st
          have hm1 : (q * L + k) % L = k := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (q * L + k + 1) % L ≠ 0 := by
            rw [show q * L + k + 1 = (k + 1) + q * L by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]; omega
          rw [step_eq, step_eq, ProbComp.eval_bind, ProbComp.eval_bind]
          simp only [repeatLoop, hm1]
          congr 1; funext ρ
          rw [ProbComp.eval_pure, ProbComp.eval_pure]
          congr 1; funext u
          simp only [detStep_eq, hm1, hm2, ↓reduceIte]
      have hstep : (q + 1) * L = (q * L + (L - 1)) + 1 := by
        rw [Nat.add_mul, one_mul]; omega
      rw [hstep, states_succ, ProbComp.eval_bind, hsub (L - 1) (by omega), PMF.bind_bind,
        pmfIter, PMF.map_bind]
      congr 1; funext y
      have hm1 : (q * L + (L - 1)) % L = L - 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (q * L + (L - 1) + 1) % L = 0 := by
        rw [show q * L + (L - 1) + 1 = (q + 1) * L by omega, Nat.mul_mod_left]
      have hL1 : L = (L - 1) + 1 := by omega
      rw [run_eq, ProbComp.eval_map, PMF.map_comp]
      conv_rhs => rw [hL1, states_succ, ProbComp.eval_bind, PMF.map_bind]
      congr 1; funext st
      rw [step_eq, step_eq, ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind]
      simp only [repeatLoop, hm1]
      congr 1; funext ρ
      rw [ProbComp.eval_pure, ProbComp.eval_pure, pmf_map_pure]
      congr 1; funext u
      simp only [Function.comp_apply, detStep_eq, hm1, hm2, ↓reduceIte]
  rw [run_eq, ProbComp.eval_map, hblk m, PMF.map_comp]
  have hid : ((fun st u ↦ (repeatLoop L P).output (st u)) ∘
      (fun y u ↦ P.init (G.degree u) (y u))) = id := by
    funext y u; exact hinit (G.degree u) (y u)
  rw [hid, PMF.map_id]

end RandPortProtocol

/-! ### Port-Numbered Maximal Matching Specification -/

/-- Local port matching validity and maximality on a subgraph `H` of `G`. -/
@[expose] def IsMaximalPortMatching {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (H : G.Subgraph) (out : V → Option ℕ) : Prop :=
  (∀ u p, out u = some p → ∃ hp : p < G.degree u,
    let w := ((N.port u).symm ⟨p, hp⟩).1
    H.Adj u w ∧ out w = some (N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩).val) ∧
  (∀ u v, H.Adj u v → (out u).isSome ∨ (out v).isSome)

/-- Convert a local port pointer `out : V → Option ℕ` to a vertex partner map `V → Option V`. -/
@[expose] def portToPartner {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (out : V → Option ℕ) (u : V) : Option V :=
  match out u with
  | none => none
  | some p => if hp : p < G.degree u then some ((N.port u).symm ⟨p, hp⟩).1 else none

/-- Explicit match formula for `portToPartner`. -/
theorem portToPartner_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (out : V → Option ℕ) (u : V) :
    portToPartner N out u =
      match out u with
      | none => none
      | some p => if hp : p < G.degree u then some ((N.port u).symm ⟨p, hp⟩).1 else none := rfl

/-- `portToPartner` at an unmatched vertex (`out u = none`). -/
theorem portToPartner_none {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {out : V → Option ℕ} {u : V} (h : out u = none) :
    portToPartner N out u = none := by
  simp [portToPartner, h]

/-- `portToPartner` at a valid matched port (`out u = some p`, `p < G.degree u`). -/
theorem portToPartner_some {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {out : V → Option ℕ} {u : V} {p : ℕ}
    (h : out u = some p) (hp : p < G.degree u) :
    portToPartner N out u = some ((N.port u).symm ⟨p, hp⟩).1 := by
  simp [portToPartner, h, hp]

/-- Check whether `out` induces a symmetric partial matching on `G'`. -/
@[expose] def ValidPartner {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph)
    (partner : V → Option V) : Prop :=
  ∀ u v, partner u = some v → G'.Adj u v ∧ partner v = some u

/-! ### Pure Push-Relabel Configuration, Invariants, and Approximation Theorem -/

/-- Pure push-relabel configuration on a bipartite subgraph `G'`. -/
structure PRConfig (V : Type*) where
  /-- Node label (`ℓ_U(u) ∈ [0, k']` for `side u = false`, `ℓ_V(v) ∈ [0, k' - 1]` for `true`). -/
  label : V → ℕ
  /-- Current matching partner in `M`. -/
  partner : V → Option V

/-- The eligible bipartite subgraph `H_t` for a push-relabel phase: edges `(u, v) ∈ E'` with
`u ∈ U'` unmatched, `label u < k'`, and `label u = label v + 1`. -/
@[expose] def eligibleSubgraph {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph)
    (side : V → Bool) (k' : ℕ) (cfg : PRConfig V) : G.Subgraph where
  verts := G'.verts
  Adj a b := G'.Adj a b ∧
    ((side a = false ∧ side b = true ∧ cfg.partner a = none ∧ cfg.label a < k' ∧
        cfg.label a = cfg.label b + 1) ∨
     (side b = false ∧ side a = true ∧ cfg.partner b = none ∧ cfg.label b < k' ∧
        cfg.label b = cfg.label a + 1))
  adj_sub h := G'.adj_sub h.1
  edge_vert h := G'.edge_vert h.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩

/-- Adjacency characterization of `eligibleSubgraph`. -/
theorem eligibleSubgraph_adj {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph)
    (side : V → Bool) (k' : ℕ) (cfg : PRConfig V) (a b : V) :
    (eligibleSubgraph G' side k' cfg).Adj a b ↔
      G'.Adj a b ∧
        ((side a = false ∧ side b = true ∧ cfg.partner a = none ∧ cfg.label a < k' ∧
            cfg.label a = cfg.label b + 1) ∨
         (side b = false ∧ side a = true ∧ cfg.partner b = none ∧ cfg.label b < k' ∧
            cfg.label b = cfg.label a + 1)) := Iff.rfl

/-- Push-relabel invariant maintained before every phase `t`. -/
@[expose] def PRInvariant {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph) (side : V → Bool)
    (k' : ℕ) (cfg : PRConfig V) : Prop :=
  ValidPartner G' cfg.partner ∧
  (∀ u v, G'.Adj u v → side u = false → side v = true → cfg.label u ≤ cfg.label v + 1) ∧
  (∀ u v, cfg.partner u = some v → cfg.label u = cfg.label v) ∧
  (∀ v, side v = true → cfg.partner v = none → cfg.label v = 0) ∧
  (∀ u, side u = false → cfg.label u ≤ k') ∧
  (∀ v, side v = true → cfg.label v ≤ k' - 1)

/-- Pure one-phase push-relabel update given a new matching `mNew : V → Option V` on `H_t`. -/
@[expose] noncomputable def prStep {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph)
    (side : V → Bool) (k' : ℕ) (cfg : PRConfig V) (mNew : V → Option V) : PRConfig V :=
  { label := fun x ↦
      if side x = false then
        if @Decidable.decide (cfg.partner x = none ∧ mNew x = none ∧ x ∈ G'.verts ∧
            cfg.label x < k') (Classical.propDecidable _) then
          cfg.label x + 1
        else cfg.label x
      else
        if (mNew x).isSome then cfg.label x + 1 else cfg.label x
    partner := fun x ↦
      if side x = false then
        match mNew x with
        | some v => some v
        | none =>
          match cfg.partner x with
          | some v => if (mNew v).isSome then none else some v
          | none => none
      else
        match mNew x with
        | some u => some u
        | none => cfg.partner x }

/-- Label update projection of `prStep`. -/
theorem prStep_label {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph)
    (side : V → Bool) (k' : ℕ) (cfg : PRConfig V) (mNew : V → Option V) (x : V) :
    (prStep G' side k' cfg mNew).label x =
      if side x = false then
        if @Decidable.decide (cfg.partner x = none ∧ mNew x = none ∧ x ∈ G'.verts ∧
            cfg.label x < k') (Classical.propDecidable _) then
          cfg.label x + 1
        else cfg.label x
      else
        if (mNew x).isSome then cfg.label x + 1 else cfg.label x := rfl

/-- Partner update projection of `prStep`. -/
theorem prStep_partner {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph)
    (side : V → Bool) (k' : ℕ) (cfg : PRConfig V) (mNew : V → Option V) (x : V) :
    (prStep G' side k' cfg mNew).partner x =
      if side x = false then
        match mNew x with
        | some v => some v
        | none =>
          match cfg.partner x with
          | some v => if (mNew v).isSome then none else some v
          | none => none
      else
        match mNew x with
        | some u => some u
        | none => cfg.partner x := rfl

/-- Initial push-relabel configuration (`label = 0`, `partner = none`). -/
@[expose] def prInit (V : Type*) : PRConfig V :=
  { label := fun _ ↦ 0, partner := fun _ ↦ none }

/-- `prInit V` satisfies `PRInvariant`. -/
theorem prInit_invariant {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph)
    (side : V → Bool) (k' : ℕ) : PRInvariant G' side k' (prInit V) := by
  refine ⟨(fun _ _ h ↦ nomatch h), fun _ _ _ _ _ ↦ ?_,
    (fun _ _ h ↦ nomatch h), fun _ _ _ ↦ rfl,
    fun _ _ ↦ Nat.zero_le _, fun _ _ ↦ Nat.zero_le _⟩
  dsimp only [prInit]; omega

/-- `prStep` preserves `PRInvariant` whenever `mNew` is a maximal matching of `eligibleSubgraph`. -/
theorem prStep_invariant {V : Type*} {G : SimpleGraph V} {G' : G.Subgraph} {side : V → Bool}
    (hbip : ∀ u v, G'.Adj u v → side u ≠ side v) {k' : ℕ}
    {cfg : PRConfig V} (hinv : PRInvariant G' side k' cfg)
    {mNew : V → Option V}
    (hm_valid : ValidPartner (eligibleSubgraph G' side k' cfg) mNew)
    (hm_max : ∀ u v, (eligibleSubgraph G' side k' cfg).Adj u v →
      (mNew u).isSome ∨ (mNew v).isSome) :
    PRInvariant G' side k' (prStep G' side k' cfg mNew) := by
  classical
  obtain ⟨hvp, hlip, hmeq, hv0, hlu, hlv⟩ := hinv
  have hm_adj_G' : ∀ a b, mNew a = some b → G'.Adj a b := fun a b h ↦ (hm_valid a b h).1.1
  have hm_side_ne : ∀ a b, mNew a = some b → side a ≠ side b := fun a b h ↦
    hbip a b (hm_adj_G' a b h)
  have hm_elig_uv : ∀ u v, mNew u = some v → side u = false →
      side v = true ∧ cfg.partner u = none ∧ cfg.label u < k' ∧ cfg.label u = cfg.label v + 1 := by
    intro u v huv hsu
    have hne := hm_side_ne u v huv
    have hsv : side v = true := by cases h : side v <;> [exact absurd (hsu.trans h.symm) hne; rfl]
    rcases (hm_valid u v huv).1.2 with h1 | h2
    · exact ⟨hsv, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
    · rw [hsu] at h2; exact nomatch h2.2.1
  have hvp' : ValidPartner G' (prStep G' side k' cfg mNew).partner := by
    intro a b hab
    dsimp only [prStep] at hab ⊢
    by_cases hsa : side a = false
    · simp only [hsa, ↓reduceIte] at hab
      cases hma : mNew a with
      | some v =>
        simp only [hma] at hab
        obtain rfl : v = b := Option.some.inj hab
        obtain ⟨hsv, -, -, -⟩ := hm_elig_uv a v hma hsa
        refine ⟨hm_adj_G' a v hma, ?_⟩
        simp only [hsv, Bool.true_eq_false, ↓reduceIte, (hm_valid a v hma).2]
      | none =>
        simp only [hma] at hab
        cases hpa : cfg.partner a with
        | none => simp only [hpa] at hab; exact nomatch hab
        | some v =>
          simp only [hpa] at hab
          split_ifs at hab with hmv
          obtain rfl : v = b := Option.some.inj hab
          obtain ⟨hadj, hpv⟩ := hvp a v hpa
          have hsv : side v = true := by
            cases h : side v <;> [exact absurd (hsa.trans h.symm) (hbip a v hadj); rfl]
          have hmv_none : mNew v = none := by
            cases h : mNew v <;> [rfl; (rw [h] at hmv; simp at hmv)]
          refine ⟨hadj, ?_⟩
          simp only [hsv, Bool.true_eq_false, ↓reduceIte, hmv_none, hpv]
    · simp only [hsa] at hab
      have hsa_t : side a = true := by cases h : side a <;> [exact absurd h hsa; rfl]
      cases hma : mNew a with
      | some u =>
        simp only [hma] at hab
        obtain rfl : u = b := Option.some.inj hab
        have hmu := (hm_valid a u hma).2
        have hsu : side u = false := by
          cases h : side u <;> [rfl; exact absurd (hsa_t.trans h.symm) (hm_side_ne a u hma)]
        refine ⟨hm_adj_G' a u hma, ?_⟩
        simp only [hsu, ↓reduceIte, hmu]
      | none =>
        simp only [hma] at hab
        obtain ⟨hadj, hpb⟩ := hvp a b hab
        have hsb : side b = false := by
          cases h : side b <;> [rfl; exact absurd (hsa_t.trans h.symm) (hbip a b hadj)]
        have hmb_none : mNew b = none := by
          cases h : mNew b with
          | none => rfl
          | some w =>
            have hpb_n := (hm_elig_uv b w h hsb).2.1
            rw [hpb] at hpb_n; exact nomatch hpb_n
        refine ⟨hadj, ?_⟩
        simp only [hsb, ↓reduceIte, hmb_none, hpb, hma, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte]
  refine ⟨hvp', ?_, ?_, ?_, ?_, ?_⟩
  · -- Lipshitz: `label' u ≤ label' v + 1`.
    intro u v huv hsu hsv
    dsimp only [prStep]
    simp only [hsu, hsv, Bool.true_eq_false, ↓reduceIte]
    split_ifs with hu_inc hv_inc
    · have := hlip u v huv hsu hsv; omega
    · simp only [decide_eq_true_eq] at hu_inc
      obtain ⟨hpu, hmu, huV, hlu_lt⟩ := hu_inc
      have hle := hlip u v huv hsu hsv
      by_cases heq : cfg.label u = cfg.label v + 1
      · exfalso
        have helig : (eligibleSubgraph G' side k' cfg).Adj u v :=
          ⟨huv, Or.inl ⟨hsu, hsv, hpu, hlu_lt, heq⟩⟩
        rcases hm_max u v helig with h1 | h2
        · rw [hmu] at h1; exact nomatch h1
        · exact hv_inc h2
      · omega
    · have := hlip u v huv hsu hsv; omega
    · exact hlip u v huv hsu hsv
  · -- Matching equality: `partner' a = some b → label' a = label' b`.
    intro a b hab
    suffices hdir : ∀ u v, (prStep G' side k' cfg mNew).partner u = some v →
        side u = false → side v = true →
        (prStep G' side k' cfg mNew).label u = (prStep G' side k' cfg mNew).label v by
      have hadj := (hvp' a b hab).1
      cases ha : side a <;> cases hb : side b
      · exact absurd (ha.trans hb.symm) (hbip a b hadj)
      · exact hdir a b hab ha hb
      · exact (hdir b a (hvp' a b hab).2 hb ha).symm
      · exact absurd (ha.trans hb.symm) (hbip a b hadj)
    intro u v huv hsu hsv
    dsimp only [prStep] at huv ⊢
    simp only [hsu, hsv, Bool.true_eq_false, ↓reduceIte] at huv ⊢
    cases hmu : mNew u with
    | some w =>
      simp only [hmu] at huv
      obtain rfl : w = v := Option.some.inj huv
      have hmv := (hm_valid u w hmu).2
      have hlv_eq := (hm_elig_uv u w hmu hsu).2.2.2
      simp only [hmv, Option.isSome_some, ↓reduceIte, Option.some_ne_none, and_false,
        false_and, decide_false, Bool.false_eq_true]
      exact hlv_eq
    | none =>
      simp only [hmu] at huv
      cases hpu : cfg.partner u with
      | none => simp only [hpu] at huv; exact nomatch huv
      | some w =>
        simp only [hpu] at huv
        split_ifs at huv with hmw
        obtain rfl : w = v := Option.some.inj huv
        simp only [hmw, ↓reduceIte, Option.some_ne_none, false_and, decide_false,
          Bool.false_eq_true]
        exact hmeq u w hpu
  · -- Unmatched `V'`-nodes stay at label `0`.
    intro v hsv hpn
    dsimp only [prStep] at hpn ⊢
    simp only [hsv, Bool.true_eq_false, ↓reduceIte] at hpn ⊢
    cases hmv : mNew v with
    | some u => simp only [hmv] at hpn; exact nomatch hpn
    | none =>
      simp only [hmv] at hpn
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact hv0 v hsv hpn
  · -- `label' u ≤ k'` for `u ∈ U'`.
    intro u hsu
    dsimp only [prStep]
    simp only [hsu, ↓reduceIte]
    split_ifs with h
    · simp only [decide_eq_true_eq] at h; omega
    · exact hlu u hsu
  · -- `label' v ≤ k' - 1` for `v ∈ V'`.
    intro v hsv
    dsimp only [prStep]
    simp only [hsv, Bool.true_eq_false, ↓reduceIte]
    split_ifs with hmv
    · obtain ⟨u, hmu⟩ := Option.isSome_iff_exists.1 hmv
      have hvu := (hm_valid v u hmu).2
      have hsu : side u = false := by
        cases h : side u <;> [rfl; exact absurd (hsv.trans h.symm) (hm_side_ne v u hmu)]
      obtain ⟨-, -, hlu_lt, heq⟩ := hm_elig_uv u v hvu hsu
      omega
    · exact hlv v hsv

/-- Matching cardinality of a `ValidPartner` configuration is at most `optMVC G'.spanningCoe`. -/
private theorem card_matched_side_le_optMVC {V : Type*} [Fintype V] {G : SimpleGraph V}
    {G' : G.Subgraph} {side : V → Bool} (hbip : ∀ u v, G'.Adj u v → side u ≠ side v)
    {partner : V → Option V} (hvp : ValidPartner G' partner) (b : Bool) :
    (by classical exact (Finset.univ.filter fun x ↦ side x = b ∧ (partner x).isSome).card) ≤
      optMVC G'.spanningCoe := by
  classical
  let M : G'.spanningCoe.Subgraph :=
    { verts := {x | (partner x).isSome}
      Adj := fun x y ↦ partner x = some y
      adj_sub := fun h ↦ (hvp _ _ h).1
      edge_vert := fun h ↦ by simp [h]
      symm := ⟨fun _ _ h ↦ (hvp _ _ h).2⟩ }
  have hM : M.IsMatching := by
    intro x hx
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hx
    exact ⟨y, hy, fun z hz ↦ (Option.some.inj (hy.symm.trans hz)).symm⟩
  have hcard_eq : (Finset.univ.filter fun x ↦ side x = b ∧ (partner x).isSome).card =
      M.edgeFinset.card := by
    refine Finset.card_bij
      (fun x hx ↦ s(x, Classical.choose (Option.isSome_iff_exists.1 (Finset.mem_filter.1 hx).2.2)))
      ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.Subgraph.mem_edgeFinset]
      exact Classical.choose_spec (Option.isSome_iff_exists.1 (Finset.mem_filter.1 hx).2.2)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.1 hx₁).2
      have h2 := (Finset.mem_filter.1 hx₂).2
      rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨_, h21⟩
      · rfl
      · exfalso
        have hch := Classical.choose_spec (Option.isSome_iff_exists.1 h1.2)
        have hne := hbip _ _ (hvp _ _ hch).1
        rw [h21] at hne
        exact hne (h1.1.trans h2.1.symm)
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.Subgraph.mem_edgeFinset] at he
        have huv : partner u = some v := he
        have hvu : partner v = some u := (hvp u v huv).2
        have hne := hbip u v (hvp u v huv).1
        have hus : (partner u).isSome = true := by simp [huv]
        have hvs : (partner v).isSome = true := by simp [hvu]
        cases hu : side u <;> cases hv : side v
        · exact absurd (hu.trans hv.symm) hne
        · cases b
          · refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu, hus⟩, ?_⟩
            have hch := Classical.choose_spec (Option.isSome_iff_exists.1 hus)
            have heq : Classical.choose (Option.isSome_iff_exists.1 hus) = v :=
              Option.some.inj (hch.symm.trans huv)
            exact congrArg (fun w ↦ s(u, w)) heq
          · refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, hvs⟩, ?_⟩
            have hch := Classical.choose_spec (Option.isSome_iff_exists.1 hvs)
            have heq : Classical.choose (Option.isSome_iff_exists.1 hvs) = u :=
              Option.some.inj (hch.symm.trans hvu)
            exact (congrArg (fun w ↦ s(v, w)) heq).trans Sym2.eq_swap
        · cases b
          · refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, hvs⟩, ?_⟩
            have hch := Classical.choose_spec (Option.isSome_iff_exists.1 hvs)
            have heq : Classical.choose (Option.isSome_iff_exists.1 hvs) = u :=
              Option.some.inj (hch.symm.trans hvu)
            exact (congrArg (fun w ↦ s(v, w)) heq).trans Sym2.eq_swap
          · refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu, hus⟩, ?_⟩
            have hch := Classical.choose_spec (Option.isSome_iff_exists.1 hus)
            have heq : Classical.choose (Option.isSome_iff_exists.1 hus) = v :=
              Option.some.inj (hch.symm.trans huv)
            exact congrArg (fun w ↦ s(u, w)) heq
        · exact absurd (hu.trans hv.symm) hne
  rw [hcard_eq]
  exact card_matching_le_optMVC hM

/-- Active unmatched `U'`-set `U_t` for a push-relabel configuration. -/
@[expose] noncomputable def prActiveU {V : Type*} [Fintype V] {G : SimpleGraph V}
    (G' : G.Subgraph) (side : V → Bool) (k' : ℕ) (cfg : PRConfig V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦
    u ∈ G'.verts ∧ side u = false ∧ cfg.partner u = none ∧ cfg.label u < k'

/-- Filter representation of `prActiveU`. -/
theorem prActiveU_eq_filter {V : Type*} [Fintype V] {G : SimpleGraph V}
    (G' : G.Subgraph) (side : V → Bool) (k' : ℕ) (cfg : PRConfig V) :
    prActiveU G' side k' cfg =
      (by
        classical
        exact Finset.univ.filter fun u ↦
          u ∈ G'.verts ∧ side u = false ∧ cfg.partner u = none ∧ cfg.label u < k') := rfl

/-- Dual-threshold vertex cover predicate `C_i` (`1 ≤ i ≤ k' - 1`). -/
@[expose] def prCoverPred (inV' side : Bool) (label i : ℕ) : Bool :=
  if !inV' then false
  else if !side then decide (label ≤ i)
  else decide (i ≤ label)

/-- `prCoverPred` is `false` whenever `inV' = false`. -/
theorem prCoverPred_false (side : Bool) (label i : ℕ) :
    prCoverPred false side label i = false := rfl

/-- Full combinatorial approximation theorem for a `T = k' + k'^3`-phase push-relabel trace. -/
theorem prTrace_approxMVC {V : Type*} [Fintype V] {G : SimpleGraph V}
    {G' : G.Subgraph} {side : V → Bool} (hbip : ∀ u v, G'.Adj u v → side u ≠ side v)
    {n k k' : ℕ} (hcard : Fintype.card V ≤ n) (hk : 2 ≤ k) (hk'_eq : k' = min k (n + 2))
    {cfg : ℕ → PRConfig V} {mNew : ℕ → V → Option V}
    (h0 : cfg 0 = prInit V)
    (hstep : ∀ t < k' + k' ^ 3,
      ValidPartner (eligibleSubgraph G' side k' (cfg t)) (mNew t) ∧
      (∀ u v, (eligibleSubgraph G' side k' (cfg t)).Adj u v →
        (mNew t u).isSome ∨ (mNew t v).isSome) ∧
      cfg (t + 1) = prStep G' side k' (cfg t) (mNew t))
    (tStar : Fin (k' ^ 3))
    (htStar : ∀ t : Fin (k' ^ 3),
      (prActiveU G' side k' (cfg (k' + tStar.val))).card ≤
      (prActiveU G' side k' (cfg (k' + t.val))).card)
    (iStar : Fin (k' - 1))
    (hiStar : ∀ i : Fin (k' - 1),
      ((by classical exact (Finset.univ.filter fun v : V ↦
        v ∈ G'.verts ∧ side v = true ∧ (cfg (k' + tStar.val)).label v = iStar.val + 1).card) : ℕ) ≤
      ((by classical exact (Finset.univ.filter fun v : V ↦
        v ∈ G'.verts ∧ side v = true ∧ (cfg (k' + tStar.val)).label v = i.val + 1).card) : ℕ)) :
    let C : Finset V := by
      classical
      exact Finset.univ.filter fun x ↦
        prCoverPred (decide (x ∈ G'.verts)) (side x)
          ((cfg (k' + tStar.val)).label x) (iStar.val + 1) = true
    IsApproxMVC G'.spanningCoe (1 + 2 / ((k - 1 : ℕ) : ℝ)) C ∧ (∀ x ∈ C, x ∈ G'.verts) := by
  classical
  set T := k' + k' ^ 3
  have hk'_ge2 : 2 ≤ k' := by omega
  have hinv : ∀ t ≤ T, PRInvariant G' side k' (cfg t) := by
    intro t ht
    induction t with
    | zero => rw [h0]; exact prInit_invariant G' side k'
    | succ t ih =>
      obtain ⟨hv_t, hm_t, hcfg_t⟩ := hstep t (by omega)
      rw [hcfg_t]
      exact prStep_invariant hbip (ih (by omega)) hv_t hm_t
  -- Bound total match events across all `T` phases via `∑_{v ∈ V'} label_T v`.
  have hmatch_step : ∀ t < T, ∀ v : V, side v = true →
      (cfg (t + 1)).label v = (cfg t).label v + if (mNew t v).isSome then 1 else 0 := by
    intro t ht v hsv
    rw [(hstep t ht).2.2]
    dsimp only [prStep]
    simp only [hsv, Bool.true_eq_false, ↓reduceIte]
    split_ifs <;> omega
  have hV_sum : ∀ t ≤ T,
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ side v = true), (cfg t).label v =
      ∑ s ∈ Finset.range t,
        (Finset.univ.filter fun v : V ↦ side v = true ∧ (mNew s v).isSome).card := by
    intro t ht
    induction t with
    | zero => simp [h0, prInit]
    | succ t ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have h1 : ∑ v ∈ Finset.univ.filter (fun v : V ↦ side v = true), (cfg (t + 1)).label v =
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ side v = true),
            ((cfg t).label v + if (mNew t v).isSome then 1 else 0) :=
        Finset.sum_congr rfl fun v hv ↦ hmatch_step t (by omega) v (Finset.mem_filter.1 hv).2
      rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.card_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hsv : side v = true <;> simp [hsv]
  have hV_final_le :
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ side v = true), (cfg T).label v ≤
        (k' - 1) * optMVC G'.spanningCoe := by
    obtain ⟨hvpT, -, -, hv0T, -, hlvT⟩ := hinv T le_rfl
    calc ∑ v ∈ Finset.univ.filter (fun v : V ↦ side v = true), (cfg T).label v
        ≤ ∑ v ∈ Finset.univ.filter (fun v : V ↦ side v = true ∧ ((cfg T).partner v).isSome),
            (k' - 1) := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_le_sum fun v _ ↦ ?_
          by_cases hsv : side v = true
          · by_cases hp : ((cfg T).partner v).isSome
            · simp [hsv, hp, hlvT v hsv]
            · have hpn : (cfg T).partner v = none := Option.not_isSome_iff_eq_none.1 hp
              simp [hsv, hp, hv0T v hsv hpn]
          · simp [hsv]
      _ = (Finset.univ.filter fun v : V ↦ side v = true ∧ ((cfg T).partner v).isSome).card *
            (k' - 1) := by simp
      _ ≤ optMVC G'.spanningCoe * (k' - 1) :=
          Nat.mul_le_mul_right _ (card_matched_side_le_optMVC hbip hvpT true)
      _ = (k' - 1) * optMVC G'.spanningCoe := Nat.mul_comm _ _
  -- Match count on `U'` equals match count on `V'` at each phase `t < T`.
  have hm_card_eq : ∀ t < T,
      (Finset.univ.filter fun u : V ↦ side u = false ∧ (mNew t u).isSome).card =
      (Finset.univ.filter fun v : V ↦ side v = true ∧ (mNew t v).isSome).card := by
    intro t ht
    have hv_t := (hstep t ht).1
    refine Finset.card_bij
      (fun u hu ↦ Classical.choose (Option.isSome_iff_exists.1 (Finset.mem_filter.1 hu).2.2))
      ?_ ?_ ?_
    · intro u hu
      have hu' := (Finset.mem_filter.1 hu).2
      have hch := Classical.choose_spec (Option.isSome_iff_exists.1 hu'.2)
      have hne := hbip _ _ (hv_t _ _ hch).1.1
      have hsv : side (Classical.choose (Option.isSome_iff_exists.1 hu'.2)) = true := by
        cases h : side (Classical.choose (Option.isSome_iff_exists.1 hu'.2))
        · exact absurd (hu'.1.trans h.symm) hne
        · rfl
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsv, by simp [(hv_t _ _ hch).2]⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := Classical.choose_spec (Option.isSome_iff_exists.1 (Finset.mem_filter.1 hu₁).2.2)
      have h2 := Classical.choose_spec (Option.isSome_iff_exists.1 (Finset.mem_filter.1 hu₂).2.2)
      have hv1 := (hv_t _ _ h1).2
      have hv2 := (hv_t _ _ h2).2
      rw [heq] at hv1
      exact Option.some.inj (hv1.symm.trans hv2)
    · intro v hv'
      have h' := (Finset.mem_filter.1 hv').2
      obtain ⟨u, hvu⟩ := Option.isSome_iff_exists.1 h'.2
      have huv := (hv_t v u hvu).2
      have hne := hbip v u (hv_t v u hvu).1.1
      have hsu : side u = false := by
        cases h : side u <;> [rfl; exact absurd (h'.1.trans h.symm) hne]
      have hus : (mNew t u).isSome = true := by simp [huv]
      refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsu, hus⟩, ?_⟩
      have hch := Classical.choose_spec (Option.isSome_iff_exists.1 hus)
      exact Option.some.inj (hch.symm.trans huv)
  have htotal_matches :
      ∑ s ∈ Finset.range T,
        (Finset.univ.filter fun u : V ↦ side u = false ∧ (mNew s u).isSome).card ≤
        (k' - 1) * optMVC G'.spanningCoe := by
    calc ∑ s ∈ Finset.range T,
          (Finset.univ.filter fun u : V ↦ side u = false ∧ (mNew s u).isSome).card
        = ∑ s ∈ Finset.range T,
            (Finset.univ.filter fun v : V ↦ side v = true ∧ (mNew s v).isSome).card :=
          Finset.sum_congr rfl fun s hs ↦ hm_card_eq s (Finset.mem_range.1 hs)
      _ = ∑ v ∈ Finset.univ.filter (fun v : V ↦ side v = true), (cfg T).label v :=
          (hV_sum T le_rfl).symm
      _ ≤ (k' - 1) * optMVC G'.spanningCoe := hV_final_le
  -- Set `A` of `U'`-vertices ever matched in any phase `s < T`.
  set A : Finset V := Finset.univ.filter fun u ↦
    u ∈ G'.verts ∧ side u = false ∧ ∃ s < T, (mNew s u).isSome
  have hA_card : A.card ≤ (k' - 1) * optMVC G'.spanningCoe := by
    have hsub : A ⊆ (Finset.range T).biUnion fun s ↦
        Finset.univ.filter fun u : V ↦ side u = false ∧ (mNew s u).isSome := by
      intro u hu
      obtain ⟨-, hsu, s, hs, hms⟩ := (Finset.mem_filter.1 hu).2
      exact Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hsu, hms⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans htotal_matches)
  -- Any `u ∈ G'.verts` with `side u = false` and `u ∉ A` reaches `label = k'` by phase `k'`.
  have hnotA_k' : ∀ u ∈ G'.verts, side u = false → u ∉ A →
      ∀ t ≤ T, k' ≤ t → (cfg t).label u = k' := by
    intro u huV hsu huNotA
    have hnever : ∀ s < T, mNew s u = none := fun s hs ↦
      Option.not_isSome_iff_eq_none.1 fun h ↦
        huNotA (Finset.mem_filter.2 ⟨Finset.mem_univ _, huV, hsu, s, hs, h⟩)
    have hexact : ∀ t ≤ T, (cfg t).partner u = none ∧ (cfg t).label u = min t k' := by
      intro t ht
      induction t with
      | zero => simp [h0, prInit]
      | succ t ih =>
        obtain ⟨hp, hl⟩ := ih (by omega)
        rw [(hstep t (by omega)).2.2]
        dsimp only [prStep]
        refine ⟨?_, ?_⟩
        · simp only [hsu, ↓reduceIte, hnever t (by omega), hp]
        · simp only [hsu, ↓reduceIte, hnever t (by omega), hp, true_and, huV, decide_eq_true_eq]
          rw [hl]
          split_ifs <;> omega
    intro t ht hge
    rw [(hexact t ht).2, min_eq_right hge]
  -- Track `label u` increases for `u ∈ U'`.
  have hU_inc : ∀ t < T, ∀ u : V, side u = false →
      (cfg (t + 1)).label u = (cfg t).label u +
        if (cfg t).partner u = none ∧ mNew t u = none ∧ u ∈ G'.verts ∧ (cfg t).label u < k' then 1
        else 0 := by
    intro t ht u hsu
    rw [(hstep t ht).2.2]
    dsimp only [prStep]
    simp only [hsu, ↓reduceIte, decide_eq_true_eq]
    split_ifs <;> omega
  have hU_sum : ∀ u : V, side u = false →
      ∑ s ∈ Finset.range T,
        (if (cfg s).partner u = none ∧ mNew s u = none ∧ u ∈ G'.verts ∧ (cfg s).label u < k' then 1
          else 0) = (cfg T).label u := by
    intro u hsu
    suffices h : ∀ t ≤ T,
        ∑ s ∈ Finset.range t,
          (if (cfg s).partner u = none ∧ mNew s u = none ∧ u ∈ G'.verts ∧ (cfg s).label u < k'
            then 1 else 0) = (cfg t).label u from h T le_rfl
    intro t ht
    induction t with
    | zero => simp [h0, prInit]
    | succ t ih =>
      rw [Finset.sum_range_succ, ih (by omega), hU_inc t (by omega) u hsu]
  -- Bound `∑_{t ∈ [k', k' + k'^3)} |U_t| ≤ (k'^2 - 1) * OPT`.
  have hUt_sum : ∑ j : Fin (k' ^ 3), (prActiveU G' side k' (cfg (k' + j.val))).card ≤
      (k' * k' - 1) * optMVC G'.spanningCoe := by
    have hsplit : ∀ j : Fin (k' ^ 3),
        (prActiveU G' side k' (cfg (k' + j.val))).card ≤
          (Finset.univ.filter fun u : V ↦ side u = false ∧ (mNew (k' + j.val) u).isSome).card +
          (A.filter fun u : V ↦
            (cfg (k' + j.val)).partner u = none ∧ mNew (k' + j.val) u = none ∧
              u ∈ G'.verts ∧ (cfg (k' + j.val)).label u < k').card := by
      intro j
      have hsub : prActiveU G' side k' (cfg (k' + j.val)) ⊆
          (Finset.univ.filter fun u : V ↦ side u = false ∧ (mNew (k' + j.val) u).isSome) ∪
          (A.filter fun u : V ↦
            (cfg (k' + j.val)).partner u = none ∧ mNew (k' + j.val) u = none ∧
              u ∈ G'.verts ∧ (cfg (k' + j.val)).label u < k') := by
        intro u hu
        simp only [prActiveU, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨huV, hsu, hpu, hlu⟩ := hu
        rw [Finset.mem_union]
        cases hmu : mNew (k' + j.val) u with
        | some w =>
          left; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsu, by simp [hmu]⟩
        | none =>
          right
          have huA : u ∈ A := by
            by_contra hnotA
            have heq := hnotA_k' u huV hsu hnotA (k' + j.val) (by omega) (by omega)
            omega
          exact Finset.mem_filter.2 ⟨huA, hpu, hmu, huV, hlu⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsum1 : ∑ j : Fin (k' ^ 3),
        (Finset.univ.filter fun u : V ↦ side u = false ∧ (mNew (k' + j.val) u).isSome).card ≤
        (k' - 1) * optMVC G'.spanningCoe := by
      refine (le_trans ?_ htotal_matches)
      have hinj : Function.Injective (fun j : Fin (k' ^ 3) ↦ k' + j.val) :=
        fun j₁ j₂ h ↦ by dsimp only at h; exact Fin.ext (by omega)
      have hsub : (Finset.univ.image fun j : Fin (k' ^ 3) ↦ k' + j.val) ⊆ Finset.range T := by
        intro s hs
        rcases Finset.mem_image.1 hs with ⟨j, -, rfl⟩
        exact Finset.mem_range.2 (by omega)
      calc ∑ j : Fin (k' ^ 3),
            (Finset.univ.filter fun u : V ↦ side u = false ∧ (mNew (k' + j.val) u).isSome).card
          = ∑ s ∈ Finset.univ.image (fun j : Fin (k' ^ 3) ↦ k' + j.val),
              (Finset.univ.filter fun u : V ↦ side u = false ∧ (mNew s u).isSome).card := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
        _ ≤ ∑ s ∈ Finset.range T,
              (Finset.univ.filter fun u : V ↦ side u = false ∧ (mNew s u).isSome).card :=
            Finset.sum_le_sum_of_subset hsub
    have hsum2 : ∑ j : Fin (k' ^ 3),
        (A.filter fun u : V ↦
          (cfg (k' + j.val)).partner u = none ∧ mNew (k' + j.val) u = none ∧
            u ∈ G'.verts ∧ (cfg (k' + j.val)).label u < k').card ≤
        k' * A.card := by
      have hstep_le : ∑ j : Fin (k' ^ 3),
          (A.filter fun u : V ↦
            (cfg (k' + j.val)).partner u = none ∧ mNew (k' + j.val) u = none ∧
              u ∈ G'.verts ∧ (cfg (k' + j.val)).label u < k').card ≤
          ∑ s ∈ Finset.range T,
            (A.filter fun u : V ↦
              (cfg s).partner u = none ∧ mNew s u = none ∧
                u ∈ G'.verts ∧ (cfg s).label u < k').card := by
        have hinj : Function.Injective (fun j : Fin (k' ^ 3) ↦ k' + j.val) :=
          fun j₁ j₂ h ↦ by dsimp only at h; exact Fin.ext (by omega)
        have hsub : (Finset.univ.image fun j : Fin (k' ^ 3) ↦ k' + j.val) ⊆ Finset.range T := by
          intro s hs
          rcases Finset.mem_image.1 hs with ⟨j, -, rfl⟩
          exact Finset.mem_range.2 (by omega)
        rw [← Finset.sum_image (f := fun s ↦ (A.filter fun u : V ↦
            (cfg s).partner u = none ∧ mNew s u = none ∧
              u ∈ G'.verts ∧ (cfg s).label u < k').card) (fun _ _ _ _ h ↦ hinj h)]
        exact Finset.sum_le_sum_of_subset hsub
      calc _ ≤ ∑ s ∈ Finset.range T, ∑ u ∈ A,
            (if (cfg s).partner u = none ∧ mNew s u = none ∧ u ∈ G'.verts ∧ (cfg s).label u < k'
              then 1 else 0) := by
            refine hstep_le.trans (le_of_eq (Finset.sum_congr rfl fun s _ ↦ ?_))
            rw [Finset.card_filter]
        _ = ∑ u ∈ A, ∑ s ∈ Finset.range T,
            (if (cfg s).partner u = none ∧ mNew s u = none ∧ u ∈ G'.verts ∧ (cfg s).label u < k'
              then 1 else 0) := Finset.sum_comm
        _ = ∑ u ∈ A, (cfg T).label u :=
            Finset.sum_congr rfl fun u hu ↦ hU_sum u (Finset.mem_filter.1 hu).2.2.1
        _ ≤ ∑ _u ∈ A, k' := Finset.sum_le_sum fun u hu ↦
            (hinv T le_rfl).2.2.2.2.1 u (Finset.mem_filter.1 hu).2.2.1
        _ = k' * A.card := by simp [Nat.mul_comm]
    have htotal : ∑ j : Fin (k' ^ 3), (prActiveU G' side k' (cfg (k' + j.val))).card ≤
        (k' - 1) * optMVC G'.spanningCoe + k' * ((k' - 1) * optMVC G'.spanningCoe) := by
      calc _ ≤ ∑ j : Fin (k' ^ 3),
            ((Finset.univ.filter fun u : V ↦ side u = false ∧ (mNew (k' + j.val) u).isSome).card +
            (A.filter fun u : V ↦
              (cfg (k' + j.val)).partner u = none ∧ mNew (k' + j.val) u = none ∧
                u ∈ G'.verts ∧ (cfg (k' + j.val)).label u < k').card) :=
          Finset.sum_le_sum fun j _ ↦ hsplit j
        _ = _ + _ := Finset.sum_add_distrib
        _ ≤ (k' - 1) * optMVC G'.spanningCoe + k' * A.card := add_le_add hsum1 hsum2
        _ ≤ (k' - 1) * optMVC G'.spanningCoe + k' * ((k' - 1) * optMVC G'.spanningCoe) :=
          add_le_add le_rfl (Nat.mul_le_mul_left k' hA_card)
    have hcoeff : (k' - 1) * optMVC G'.spanningCoe + k' * ((k' - 1) * optMVC G'.spanningCoe) =
        (k' * k' - 1) * optMVC G'.spanningCoe := by
      have h1 : (k' - 1) + k' * (k' - 1) = k' * k' - 1 := by
        zify [show 1 ≤ k' by omega, show 1 ≤ k' * k' by nlinarith]; ring
      calc (k' - 1) * optMVC G'.spanningCoe + k' * ((k' - 1) * optMVC G'.spanningCoe)
          = ((k' - 1) + k' * (k' - 1)) * optMVC G'.spanningCoe := by ring
        _ = (k' * k' - 1) * optMVC G'.spanningCoe := by rw [h1]
    omega
  -- Pigeonhole on `tStar` and `iStar` at snapshot `cfgStar := cfg (k' + tStar.val)`.
  set cfgStar := cfg (k' + tStar.val)
  have hinvStar : PRInvariant G' side k' cfgStar := hinv (k' + tStar.val) (by omega)
  obtain ⟨hvpS, hlipS, hmeqS, hv0S, hluS, hlvS⟩ := hinvStar
  set UStar := prActiveU G' side k' cfgStar
  have hUStar_mul : k' ^ 3 * UStar.card ≤ (k' * k' - 1) * optMVC G'.spanningCoe := by
    calc k' ^ 3 * UStar.card = ∑ _j : Fin (k' ^ 3), UStar.card := by simp
      _ ≤ ∑ j : Fin (k' ^ 3), (prActiveU G' side k' (cfg (k' + j.val))).card :=
          Finset.sum_le_sum fun j _ ↦ htStar j
      _ ≤ (k' * k' - 1) * optMVC G'.spanningCoe := hUt_sum
  set BSet : Fin (k' - 1) → Finset V := fun i ↦
    Finset.univ.filter fun v ↦ v ∈ G'.verts ∧ side v = true ∧ cfgStar.label v = i.val + 1
  have hBStar_mul : (k' - 1) * (BSet iStar).card ≤
      (Finset.univ.filter fun v : V ↦ side v = true ∧ (cfgStar.partner v).isSome).card := by
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin (k' - 1))) BSet := by
      intro i₁ _ i₂ _ hne
      change Disjoint (BSet i₁) (BSet i₂)
      rw [Finset.disjoint_left]
      intro v h1 h2
      have e1 := (Finset.mem_filter.1 h1).2.2.2
      have e2 := (Finset.mem_filter.1 h2).2.2.2
      rw [e1] at e2; exact hne (Fin.ext (by omega))
    have hsub : (Finset.univ : Finset (Fin (k' - 1))).biUnion BSet ⊆
        Finset.univ.filter fun v : V ↦ side v = true ∧ (cfgStar.partner v).isSome := by
      intro v hv
      rcases Finset.mem_biUnion.1 hv with ⟨i, -, hvi⟩
      have h' := (Finset.mem_filter.1 hvi).2
      have hpos : (cfgStar.partner v).isSome := by
        by_contra hnone
        have h0 := hv0S v h'.2.1 (Option.not_isSome_iff_eq_none.1 hnone)
        omega
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h'.2.1, hpos⟩
    calc (k' - 1) * (BSet iStar).card = ∑ _i : Fin (k' - 1), (BSet iStar).card := by simp
      _ ≤ ∑ i : Fin (k' - 1), (BSet i).card := Finset.sum_le_sum fun i _ ↦ hiStar i
      _ = ((Finset.univ : Finset (Fin (k' - 1))).biUnion BSet).card :=
          (Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ hdisj (Set.mem_univ _) (Set.mem_univ _) hne).symm
      _ ≤ (Finset.univ.filter fun v : V ↦ side v = true ∧ (cfgStar.partner v).isSome).card :=
          Finset.card_le_card hsub
  -- Show `C` is a valid vertex cover of `G'.spanningCoe` and `C ⊆ G'.verts`.
  set s := iStar.val + 1
  set C : Finset V := Finset.univ.filter fun x ↦
    prCoverPred (decide (x ∈ G'.verts)) (side x) (cfgStar.label x) s = true
  have hC_sub : ∀ x ∈ C, x ∈ G'.verts := fun x hx ↦ by
    have hpred := (Finset.mem_filter.1 hx).2
    by_contra hnot
    simp [prCoverPred, hnot] at hpred
  have hC_vc : G'.spanningCoe.IsVertexCover (C : Set V) := by
    intro a b hab
    have hab' : G'.Adj a b := hab
    have hne := hbip a b hab'
    suffices hdir : ∀ u v, G'.Adj u v → side u = false → side v = true →
        u ∈ (C : Set V) ∨ v ∈ (C : Set V) by
      cases ha : side a <;> cases hb : side b
      · exact absurd (ha.trans hb.symm) hne
      · exact hdir a b hab' ha hb
      · exact (hdir b a hab'.symm hb ha).symm
      · exact absurd (ha.trans hb.symm) hne
    intro u v huv hsu hsv
    by_cases hvge : s ≤ cfgStar.label v
    · right; rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [prCoverPred, G'.edge_vert huv.symm, hsv, hvge]⟩
    · left; rw [Finset.mem_coe, Finset.mem_filter]
      have hule : cfgStar.label u ≤ s := by have := hlipS u v huv hsu hsv; omega
      exact ⟨Finset.mem_univ _, by simp [prCoverPred, G'.edge_vert huv, hsu, hule]⟩
  -- Bound `C.card ≤ |M_{t*}| + |BSet iStar| + |UStar|`.
  set M_V : Finset V := Finset.univ.filter fun v ↦ side v = true ∧ (cfgStar.partner v).isSome
  have hC_card_le : C.card ≤ M_V.card + (BSet iStar).card + UStar.card := by
    set C_unm := C.filter fun x ↦ cfgStar.partner x = none
    set C_mA := C.filter fun x ↦ side x = false ∧ (cfgStar.partner x).isSome
    set C_mB := C.filter fun x ↦ side x = true ∧ (cfgStar.partner x).isSome
    have hC_parts : C.card ≤ C_unm.card + C_mA.card + C_mB.card := by
      have hsub : C ⊆ C_unm ∪ (C_mA ∪ C_mB) := by
        intro x hx
        rw [Finset.mem_union, Finset.mem_union]
        cases hp : cfgStar.partner x with
        | none => left; exact Finset.mem_filter.2 ⟨hx, hp⟩
        | some w =>
          right
          cases hs : side x
          · left; exact Finset.mem_filter.2 ⟨hx, hs, by simp [hp]⟩
          · right; exact Finset.mem_filter.2 ⟨hx, hs, by simp [hp]⟩
      calc C.card ≤ (C_unm ∪ (C_mA ∪ C_mB)).card := Finset.card_le_card hsub
        _ ≤ C_unm.card + (C_mA ∪ C_mB).card := Finset.card_union_le _ _
        _ ≤ C_unm.card + (C_mA.card + C_mB.card) := add_le_add le_rfl (Finset.card_union_le _ _)
        _ = C_unm.card + C_mA.card + C_mB.card := by omega
    have hCunm_le : C_unm.card ≤ UStar.card := by
      refine Finset.card_le_card fun x hx ↦ ?_
      obtain ⟨hxC, hpx⟩ := Finset.mem_filter.1 hx
      have hxV := hC_sub x hxC
      have hpred := (Finset.mem_filter.1 hxC).2
      cases hs : side x
      · simp only [prCoverPred, hxV, decide_true, Bool.not_true, hs, Bool.not_false, ↓reduceIte,
          Bool.false_eq_true, decide_eq_true_eq] at hpred
        have := iStar.isLt
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hxV, hs, hpx, by omega⟩
      · simp only [prCoverPred, hxV, decide_true, Bool.not_true, hs, Bool.false_eq_true,
          ↓reduceIte, decide_eq_true_eq] at hpred
        have h0 := hv0S x hs hpx
        omega
    -- Map `C_mA` into `M_V` via `cfgStar.partner`; image meets `C_mB` only in `BSet iStar`.
    set imgA : Finset V := C_mA.image fun u ↦ (cfgStar.partner u).getD u
    have himgA_card : imgA.card = C_mA.card := by
      refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦ ?_
      obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hu₁).2.2
      obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hu₂).2.2
      simp only [hv₁, hv₂, Option.getD_some] at heq
      have h1 := (hvpS u₁ v₁ hv₁).2
      have h2 := (hvpS u₂ v₂ hv₂).2
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    have himgA_sub : imgA ⊆ M_V := by
      intro v hv
      rcases Finset.mem_image.1 hv with ⟨u, hu, rfl⟩
      obtain ⟨_, hsu, hpu⟩ := Finset.mem_filter.1 hu
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hpu
      simp only [hw, Option.getD_some]
      have hadj := (hvpS u w hw).1
      have hsw : side w = true := by
        cases h : side w <;> [exact absurd (hsu.trans h.symm) (hbip u w hadj); rfl]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsw, by simp [(hvpS u w hw).2]⟩
    have hCmB_sub : C_mB ⊆ M_V := fun v hv ↦ by
      obtain ⟨_, hsv, hpv⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsv, hpv⟩
    have hinter_sub : imgA ∩ C_mB ⊆ BSet iStar := by
      intro v hv
      obtain ⟨hvA, hvB⟩ := Finset.mem_inter.1 hv
      rcases Finset.mem_image.1 hvA with ⟨u, hu, hget⟩
      obtain ⟨huC, hsu, hpu⟩ := Finset.mem_filter.1 hu
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hpu
      simp only [hw, Option.getD_some] at hget; subst hget
      have huV := hC_sub u huC
      have hpredU := (Finset.mem_filter.1 huC).2
      simp only [prCoverPred, huV, decide_true, Bool.not_true, hsu, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpredU
      obtain ⟨hvC, hsw, _⟩ := Finset.mem_filter.1 hvB
      have hvV := hC_sub w hvC
      have hpredV := (Finset.mem_filter.1 hvC).2
      simp only [prCoverPred, hvV, decide_true, Bool.not_true, hsw, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq] at hpredV
      have heq_lab : cfgStar.label u = cfgStar.label w := hmeqS u w hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hvV, hsw, by omega⟩
    have hunion_le : (imgA ∪ C_mB).card ≤ M_V.card :=
      Finset.card_le_card (Finset.union_subset himgA_sub hCmB_sub)
    have hinc_exc := Finset.card_union_add_card_inter imgA C_mB
    have hinter_le : (imgA ∩ C_mB).card ≤ (BSet iStar).card := Finset.card_le_card hinter_sub
    omega
  -- Conclude `(1 + 2 / (k - 1)) * OPT` in both cases `k ≤ n + 2` and `n + 2 < k`.
  have hMV_le_opt : M_V.card ≤ optMVC G'.spanningCoe := card_matched_side_le_optMVC hbip hvpS true
  have hMV_le_n : M_V.card ≤ Fintype.card V := Finset.card_le_univ M_V
  have hopt_le_n : optMVC G'.spanningCoe ≤ Fintype.card V :=
    optMVC_le_card_of_isVertexCover (C := Finset.univ) fun u _ _ ↦
      Or.inl (Finset.mem_coe.2 (Finset.mem_univ u))
  refine ⟨⟨hC_vc, ?_⟩, hC_sub⟩
  by_cases hkn : k ≤ n + 2
  · have hk'_eq_k : k' = k := by omega
    have hB_le : (k - 1) * (BSet iStar).card ≤ optMVC G'.spanningCoe := by
      rw [← hk'_eq_k]; exact hBStar_mul.trans hMV_le_opt
    have hU_le : k * UStar.card ≤ optMVC G'.spanningCoe := by
      have h1 : k ^ 3 * UStar.card ≤ (k * k - 1) * optMVC G'.spanningCoe := by
        rw [← hk'_eq_k]; exact hUStar_mul
      have h2 : (k * k - 1) * optMVC G'.spanningCoe ≤ k * k * optMVC G'.spanningCoe :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have h3 : k ^ 3 * UStar.card = k * k * (k * UStar.card) := by ring
      have hkk_pos : 0 < k * k := by nlinarith
      exact Nat.le_of_mul_le_mul_left (h3 ▸ h1.trans h2) hkk_pos
    have hU_le' : (k - 1) * UStar.card ≤ optMVC G'.spanningCoe :=
      (Nat.mul_le_mul_right _ (Nat.sub_le k 1)).trans hU_le
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hB_R : ((BSet iStar).card : ℝ) ≤ (optMVC G'.spanningCoe : ℝ) / ((k - 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hkm1_pos, mul_comm]; exact_mod_cast hB_le
    have hU_R : (UStar.card : ℝ) ≤ (optMVC G'.spanningCoe : ℝ) / ((k - 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hkm1_pos, mul_comm]; exact_mod_cast hU_le'
    have hC_R : (C.card : ℝ) ≤ (M_V.card : ℝ) + ((BSet iStar).card : ℝ) + (UStar.card : ℝ) := by
      exact_mod_cast hC_card_le
    have hM_R : (M_V.card : ℝ) ≤ (optMVC G'.spanningCoe : ℝ) := by exact_mod_cast hMV_le_opt
    calc (C.card : ℝ) ≤ (M_V.card : ℝ) + ((BSet iStar).card : ℝ) + (UStar.card : ℝ) := hC_R
      _ ≤ (optMVC G'.spanningCoe : ℝ) +
          (optMVC G'.spanningCoe : ℝ) / ((k - 1 : ℕ) : ℝ) +
          (optMVC G'.spanningCoe : ℝ) / ((k - 1 : ℕ) : ℝ) := add_le_add (add_le_add hM_R hB_R) hU_R
      _ = (1 + 2 / ((k - 1 : ℕ) : ℝ)) * (optMVC G'.spanningCoe : ℝ) := by ring
  · have hk'_eq_n : k' = n + 2 := by omega
    have hB_zero : (BSet iStar).card = 0 := by
      by_contra hne
      have h1 : 1 ≤ (BSet iStar).card := Nat.pos_of_ne_zero hne
      have h2 : (k' - 1) * 1 ≤ (k' - 1) * (BSet iStar).card := Nat.mul_le_mul_left _ h1
      omega
    have hU_zero : UStar.card = 0 := by
      by_contra hne
      have h1 : 1 ≤ UStar.card := Nat.pos_of_ne_zero hne
      have h2 : k' ^ 3 ≤ k' ^ 3 * UStar.card := Nat.le_mul_of_pos_right _ h1
      have h3 : (k' * k' - 1) * optMVC G'.spanningCoe < k' ^ 3 := by
        have hlt : optMVC G'.spanningCoe < k' := by omega
        have hmul : (k' * k' - 1) * optMVC G'.spanningCoe ≤ (k' * k' - 1) * (k' - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hstrict : (k' * k' - 1) * (k' - 1) < k' ^ 3 := by
          zify [show 1 ≤ k' by omega, show 1 ≤ k' * k' by nlinarith]
          nlinarith
        omega
      omega
    have hC_opt : C.card ≤ optMVC G'.spanningCoe := by omega
    have hC_R : (C.card : ℝ) ≤ (optMVC G'.spanningCoe : ℝ) := by exact_mod_cast hC_opt
    have hfac : (1 : ℝ) ≤ 1 + 2 / ((k - 1 : ℕ) : ℝ) := le_add_of_nonneg_right (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) (optMVC G'.spanningCoe)]


end Papers.arxiv_2011_10014
