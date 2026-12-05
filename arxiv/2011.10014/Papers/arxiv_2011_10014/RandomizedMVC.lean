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

public import Papers.arxiv_2011_10014.ClusteringGiven
public import Papers.arxiv_2011_10014.ClusteringGivenCore
public import Papers.arxiv_2011_10014.ClusteringRand
public import Papers.arxiv_2011_10014.ClusteringRandCore
public import Papers.arxiv_2011_10014.ClusteringRandGeom
public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.ExactMVC
public import Papers.arxiv_2011_10014.MaximalMatchingRand
public import Papers.arxiv_2011_10014.Model

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized `O(log n / ε³)`-Round Bipartite MVC Approximation (Theorem 1.2)

Formalizes **Theorem 1.2 (`thm:randomized`)** of Salwa Faour and Fabian Kuhn,
*Approximate Bipartite Vertex Cover in the CONGEST Model* (`arXiv:2011.10014`):
for every `ε ∈ (0, 1]`, there is a randomized `O(log n)`-bit `CONGEST` algorithm running in
`O(log n / ε³)` rounds that computes a vertex cover (with probability `1`) of expected size at
most `(1 + ε) · optMVC G` on every finite bipartite `n`-node graph `G`.

## Main definitions

* `Papers.arxiv_2011_10014.randCarry`: carries static local side-data alongside any randomized
  port protocol without extra bandwidth or randomness.
* `Papers.arxiv_2011_10014.vcCleanupProtocol`: 1-round deterministic vertex-cover cleanup
  protocol guaranteeing probability-1 validity and zero isolated vertices while never enlarging an
  already-valid vertex cover.
* `Papers.arxiv_2011_10014.matchingOfMaximalPort`: converts a maximal port-encoded matching on
  `⊤` into a `G.Subgraph` satisfying `IsMaximalMatching G M`.

## Main results

* `Papers.arxiv_2011_10014.outsideMatched_card_le_two_mul_unclustered`: pointwise upper bound
  `|outsideMatchedVerts M cl| ≤ 2 · (W_M - clusteredEdgeWeight G w_M cl)`.
* `Papers.arxiv_2011_10014.thm_randomized`: **Theorem 1.2 (`thm:randomized`)**.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph
open scoped ENNReal

/-! ### Carrying Side-Data, 1-Round VC Cleanup, and Matching Subgraph Bridge -/

/-- Carry static local side-data `K` alongside any `RandPortProtocol` with zero bandwidth or
randomness overhead. -/
@[expose] def randCarry {K I S M R O : Type} (P : RandPortProtocol I S M R O) :
    RandPortProtocol (K × I) (K × S) M R (K × O) where
  init d x := (x.1, P.init d x.2)
  sample r d s := P.sample r d s.2
  send r d s ρ p := P.send r d s.2 ρ p
  recv r d s ρ inc := (s.1, P.recv r d s.2 ρ inc)
  output s := (s.1, P.output s.2)

private theorem eval_randCarry_states {V K I S M R O : Type} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    (P : RandPortProtocol I S M R O) (k : V → K) (x : V → I) (r : ℕ) :
    ProbComp.eval ((randCarry P).states N (fun u ↦ (k u, x u)) r) =
      (ProbComp.eval (P.states N x r)).map (fun st u ↦ (k u, st u)) := by
  induction r with
  | zero =>
    rw [RandPortProtocol.states_zero, RandPortProtocol.states_zero, ProbComp.eval_pure,
      ProbComp.eval_pure]
    ext f
    simp [PMF.pure_apply, randCarry]
  | succ r ih =>
    rw [RandPortProtocol.states_succ, RandPortProtocol.states_succ, ProbComp.eval_bind,
      ProbComp.eval_bind, ih, PMF.bind_map, PMF.map_bind]
    congr 1
    funext st
    dsimp only [Function.comp_apply]
    simp only [RandPortProtocol.step_eq, randCarry, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind]
    congr 1
    funext ρ
    change PMF.pure (fun u ↦ (k u, P.detStep N r st ρ u)) =
      (PMF.pure (P.detStep N r st ρ)).map (fun st u ↦ (k u, st u))
    ext f
    simp [PMF.pure_apply]

/-- Running `randCarry P` preserves the static data `k` pointwise alongside `P`'s output
distribution. -/
theorem eval_randCarry_run {V K I S M R O : Type} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    (P : RandPortProtocol I S M R O) (k : V → K) (x : V → I) (r : ℕ) :
    ProbComp.eval ((randCarry P).run N (fun u ↦ (k u, x u)) r) =
      (ProbComp.eval (P.run N x r)).map (fun out u ↦ (k u, out u)) := by
  rw [RandPortProtocol.run_eq, RandPortProtocol.run_eq, ProbComp.eval_map, ProbComp.eval_map,
    eval_randCarry_states, PMF.map_comp, PMF.map_comp]
  rfl

/-- Pre-process input of a `RandPortProtocol` using both vertex degree and input value. -/
@[expose] def randComapInputWithDeg {I' I S M R O : Type} (f : ℕ → I' → I)
    (P : RandPortProtocol I S M R O) : RandPortProtocol I' S M R O where
  init d x := P.init d (f d x)
  sample := P.sample
  send := P.send
  recv := P.recv
  output := P.output

/-- Running `randComapInputWithDeg f P` equals running `P` on `fun u ↦ f (G.degree u) (x u)`. -/
theorem randComapInputWithDeg_run {V I' I S M R O : Type} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    (f : ℕ → I' → I) (P : RandPortProtocol I S M R O) (x : V → I') (r : ℕ) :
    (randComapInputWithDeg f P).run N x r = P.run N (fun u ↦ f (G.degree u) (x u)) r := by
  have hst : (randComapInputWithDeg f P).states N x r =
      P.states N (fun u ↦ f (G.degree u) (x u)) r := by
    induction r with
    | zero => rw [RandPortProtocol.states_zero, RandPortProtocol.states_zero]; rfl
    | succ r ih =>
      rw [RandPortProtocol.states_succ, RandPortProtocol.states_succ, ih]
      congr 1; funext st
      rw [RandPortProtocol.step_eq, RandPortProtocol.step_eq]; rfl
  rw [RandPortProtocol.run_eq, RandPortProtocol.run_eq, hst]; rfl

/-- 1-round deterministic `B`-bit `CONGEST` vertex-cover cleanup protocol:
- isolated vertices (`deg = 0`) output `false`,
- non-isolated vertices output `true` if they were already `true` or have a neighbor with `false`.
Thus the output is ALWAYS a valid vertex cover (even on failure events of upstream randomized
subroutines), equals `∅` whenever `G = ⊥`, and is a subset of any already-valid input cover. -/
def vcCleanupProtocol (B : ℕ) : CongestProtocol B Bool Bool Bool where
  init _ b := b
  send _ _ b _ :=
    if b then
      if h1 : 1 < 2 ^ B then ⟨1, h1⟩ else ⟨0, Nat.two_pow_pos B⟩
    else ⟨0, Nat.two_pow_pos B⟩
  recv _ deg b incoming :=
    if deg == 0 then false
    else b || (List.finRange deg).any fun p ↦ (incoming p).val == 0
  output b := b

/-- Exact specification of `vcCleanupProtocol`: always outputs a valid vertex cover, outputs
`false` everywhere if `G = ⊥`, and never adds vertices when the input is already a valid cover. -/
theorem vcCleanup_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {B : ℕ} (hB1 : 1 ≤ B) (b : V → Bool) :
    let out := (vcCleanupProtocol B).run N b 1
    G.IsVertexCover ((Finset.univ.filter fun u ↦ out u = true : Finset V) : Set V) ∧
    (G = ⊥ → ∀ u : V, out u = false) ∧
    (G.IsVertexCover ((Finset.univ.filter fun u ↦ b u = true : Finset V) : Set V) →
      (Finset.univ.filter fun u ↦ out u = true).card ≤
        (Finset.univ.filter fun u ↦ b u = true).card) := by
  intro out
  have h1_lt : 1 < 2 ^ B := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB1
  have hout_eq : ∀ u : V, out u =
      if G.degree u = 0 then false
      else b u || (List.finRange (G.degree u)).any
        fun p ↦ !b ((N.port u).symm p).1 := by
    intro u
    change (vcCleanupProtocol B).recv 0 (G.degree u) (b u)
      (fun p ↦ (vcCleanupProtocol B).send 0 (G.degree ((N.port u).symm p).1)
        (b ((N.port u).symm p).1)
        (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)) = _
    dsimp only [vcCleanupProtocol]
    by_cases hd0 : G.degree u = 0
    · simp [hd0]
    · simp only [beq_iff_eq, hd0, ↓reduceIte]
      congr 1
      have hfun : (fun p : Fin (G.degree u) ↦
          ((if b ((N.port u).symm p).1 then
              if h1 : 1 < 2 ^ B then (⟨1, h1⟩ : Fin (2 ^ B)) else ⟨0, Nat.two_pow_pos B⟩
            else ⟨0, Nat.two_pow_pos B⟩).val == 0)) =
          (fun p : Fin (G.degree u) ↦ !b ((N.port u).symm p).1) := by
        funext p
        cases hb : b ((N.port u).symm p).1 with
        | false => simp
        | true => simp [h1_lt]
      rw [hfun]
  refine ⟨?_, ?_, ?_⟩
  · -- Always a valid vertex cover!
    intro u v huv
    have hdu : G.degree u ≠ 0 := by
      have hpos : 0 < G.degree u := by
        rw [SimpleGraph.degree, Finset.card_pos]
        exact ⟨v, (SimpleGraph.mem_neighborFinset G u v).2 huv⟩
      omega
    have hdv : G.degree v ≠ 0 := by
      have hpos : 0 < G.degree v := by
        rw [SimpleGraph.degree, Finset.card_pos]
        exact ⟨u, (SimpleGraph.mem_neighborFinset G v u).2 huv.symm⟩
      omega
    by_cases hbu : b u = true
    · left
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hout_eq u,
        ite_eq_right hdu, hbu, Bool.true_or]
    · right
      have hbu_f : b u = false := Bool.eq_false_iff.2 hbu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hout_eq v,
        ite_eq_right hdv, Bool.or_eq_true, List.any_eq_true]
      right
      let p : Fin (G.degree v) := N.port v ⟨u, huv.symm⟩
      refine ⟨p, List.mem_finRange p, ?_⟩
      have hpu : ((N.port v).symm p).1 = u := by simp [p, Equiv.symm_apply_apply]
      rw [hpu, hbu_f]; rfl
  · -- If `G = ⊥`, every vertex has degree 0 and outputs `false`.
    intro hbot u
    have hd0 : G.degree u = 0 := by
      rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hadj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).1 hw
      rw [hbot] at hadj
      exact hadj
    rw [hout_eq u, ite_eq_left hd0]
  · -- If `b` is already a valid vertex cover, `out u = true → b u = true`.
    intro hvc
    refine Finset.card_le_card fun u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [hout_eq u] at hu
    by_cases hd0 : G.degree u = 0
    · rw [ite_eq_left hd0] at hu; cases hu
    · rw [ite_eq_right hd0, Bool.or_eq_true, List.any_eq_true] at hu
      rcases hu with hbu | ⟨p, _, hpw⟩
      · exact hbu
      · let w := ((N.port u).symm p).1
        have hadj : G.Adj u w := ((N.port u).symm p).2
        have hbw : b w = false := by
          cases hb : b w with
          | false => rfl
          | true => simp [w, hb] at hpw
        rcases hvc hadj with hu_c | hw_c
        · exact (Finset.mem_filter.1 (Finset.mem_coe.1 hu_c)).2
        · have : b w = true := (Finset.mem_filter.1 (Finset.mem_coe.1 hw_c)).2
          rw [hbw] at this; cases this

/-- Convert a valid maximal port matching `mport` on `⊤ : G.Subgraph` into a `G.Subgraph`
satisfying `IsMaximalMatching G M` and matching `mkGivenClusteringInput` identically. -/
def matchingOfMaximalPort {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (mport : V → Option ℕ)
    (hmax : IsMaximalPortMatching N (⊤ : G.Subgraph) mport) : G.Subgraph where
  verts := {u : V | (mport u).isSome = true}
  Adj u v := ∃ p : Fin (G.degree u), mport u = some p.val ∧ ((N.port u).symm p).1 = v
  adj_sub := by
    rintro u v ⟨p, _, rfl⟩
    exact ((N.port u).symm p).2
  edge_vert := by
    rintro u v ⟨p, hp, _⟩
    simp [hp]
  symm := ⟨by
    rintro u v ⟨p, hp, rfl⟩
    obtain ⟨_, _, hback⟩ := hmax.1 u p.val hp
    let w := ((N.port u).symm p).1
    let q : Fin (G.degree w) := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
    refine ⟨q, hback, ?_⟩
    dsimp only [q, w]
    simp⟩

/-- `matchingOfMaximalPort` is a maximal matching of `G` matching `mkGivenClusteringInput`. -/
theorem matchingOfMaximalPort_spec {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (clOut : V → LocalClusteringOutput)
    (mport : V → Option ℕ) (hmax : IsMaximalPortMatching N (⊤ : G.Subgraph) mport) :
    let M := matchingOfMaximalPort N mport hmax
    IsMaximalMatching G M ∧
    mkGivenClusteringInput N uid M clOut =
      fun u ↦ { uid := uid u, matchedPort := mport u, clustering := clOut u } := by
  classical
  intro M
  have hM_adj_port : ∀ (u : V) (p : Fin (G.degree u)),
      M.Adj u ((N.port u).symm p).1 ↔ mport u = some p.val := by
    intro u p
    constructor
    · rintro ⟨p', hp', heq⟩
      have : p' = p := (N.port u).symm.injective (Subtype.ext heq)
      rwa [← this]
    · intro hp; exact ⟨p, hp, rfl⟩
  constructor
  · refine ⟨?_, ?_⟩
    · intro u hu
      have hsome : (mport u).isSome = true := hu
      cases hp : mport u with
      | none => rw [hp] at hsome; cases hsome
      | some k =>
        obtain ⟨hk_lt, _, _⟩ := hmax.1 u k hp
        let p : Fin (G.degree u) := ⟨k, hk_lt⟩
        refine ⟨((N.port u).symm p).1, ⟨p, hp, rfl⟩, ?_⟩
        rintro v ⟨p', hp', rfl⟩
        have hval : p'.val = p.val := Option.some.inj (hp'.symm.trans hp)
        have hpeq : p' = p := Fin.ext hval
        rw [hpeq]
    · intro u v huv
      exact hmax.2 u v huv
  · funext u
    apply GivenClusteringInput.ext
    · rw [mkGivenClusteringInput_uid]
    · rw [mkGivenClusteringInput_matchedPort]
      by_cases hex : ∃ p : Fin (G.degree u), M.Adj u ((N.port u).symm p).1
      · rw [dite_eq_left hex]
        have hspec := Classical.choose_spec hex
        exact ((hM_adj_port u (Classical.choose hex)).1 hspec).symm
      · rw [dite_eq_right hex]
        cases hp : mport u with
        | none => rfl
        | some k =>
          obtain ⟨hk_lt, _, _⟩ := hmax.1 u k hp
          exact absurd ⟨⟨k, hk_lt⟩, (hM_adj_port u ⟨k, hk_lt⟩).2 hp⟩ hex
    · rw [mkGivenClusteringInput_clustering]

/-- Pointwise combinatorial bound: for any matching `M` and clustering `cl`, the number of matched
vertices outside all clusters is at most twice the unclustered matching-edge weight. -/
theorem outsideMatched_card_le_two_mul_unclustered {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : G.Subgraph} (hM : M.IsMatching) (cl : V → Option ℕ) :
    ((outsideMatchedVerts M cl).card : ℝ) ≤
      2 * (totalEdgeWeight G (matchingEdgeWeight M) -
        clusteredEdgeWeight G (matchingEdgeWeight M) cl) := by
  classical
  let E_M : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ e ∈ M.edgeSet
  let E_in : Finset (Sym2 V) := E_M.filter fun e ↦ ∀ v ∈ e, (cl v).isSome
  let E_out : Finset (Sym2 V) := E_M.filter fun e ↦ ¬ ∀ v ∈ e, (cl v).isSome
  have hW_tot : totalEdgeWeight G (matchingEdgeWeight M) = (E_M.card : ℝ) := by
    dsimp only [E_M]
    rw [totalEdgeWeight_eq_sum]
    simp_rw [matchingEdgeWeight_eq_ite]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hW_cl : clusteredEdgeWeight G (matchingEdgeWeight M) cl = (E_in.card : ℝ) := by
    dsimp only [E_in, E_M]
    rw [clusteredEdgeWeight_eq_sum]
    simp_rw [matchingEdgeWeight_eq_ite]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1
    ext e; simp only [Finset.mem_filter]; tauto
  have hpart : E_in.card + E_out.card = E_M.card :=
    Finset.card_filter_add_card_filter_not _
  have hX_le : (outsideMatchedVerts M cl).card ≤ 2 * E_out.card := by
    let edgeOf (u : V) : Option (Sym2 V) :=
      if h : ∃ v : V, M.Adj u v then some s(u, Classical.choose h) else none
    have hmem_Eout : ∀ u ∈ outsideMatchedVerts M cl,
        ∃ e ∈ E_out, edgeOf u = some e ∧ u ∈ e := by
      intro u hu
      have hcl_u : cl u = none := (Finset.mem_filter.1 hu).2.1
      obtain ⟨v0, hv0, _⟩ := hM (Finset.mem_filter.1 hu).2.2
      have hex : ∃ v : V, M.Adj u v := ⟨v0, hv0⟩
      let v := Classical.choose hex
      have huv : M.Adj u v := Classical.choose_spec hex
      have heM : s(u, v) ∈ E_M :=
        Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 (M.adj_sub huv), huv⟩
      refine ⟨s(u, v), Finset.mem_filter.2 ⟨heM, fun hall ↦ ?_⟩,
        by dsimp only [edgeOf]; rw [dite_eq_left hex], Sym2.mem_mk_left u v⟩
      have := hall u (Sym2.mem_mk_left u v)
      rw [hcl_u] at this; cases this
    have hfib : ∀ e ∈ E_out,
        ((outsideMatchedVerts M cl).filter fun u ↦ edgeOf u = some e).card ≤ 2 := by
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
        have hsub : ((outsideMatchedVerts M cl).filter fun u ↦ edgeOf u = some s(a, b)) ⊆
            {a, b} := by
          intro u hu
          have hmem_u := (Finset.mem_filter.1 hu).1
          have heq_u := (Finset.mem_filter.1 hu).2
          obtain ⟨e', _, he', hue'⟩ := hmem_Eout u hmem_u
          rw [heq_u] at he'
          have : e' = s(a, b) := Option.some.inj he'.symm
          rw [this] at hue'
          rcases Sym2.mem_iff.1 hue' with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    calc (outsideMatchedVerts M cl).card
        = ∑ e ∈ E_out, ((outsideMatchedVerts M cl).filter fun u ↦ edgeOf u = some e).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext u
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            refine ⟨fun hu ↦ ?_, fun ⟨_, _, hu, _⟩ ↦ hu⟩
            obtain ⟨e, he, heo, _⟩ := hmem_Eout u hu
            exact ⟨e, he, hu, heo⟩
          · intro e₁ _ e₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro u h1 h2
            have := ((Finset.mem_filter.1 h1).2).symm.trans (Finset.mem_filter.1 h2).2
            exact hne (Option.some.inj this)
      _ ≤ ∑ _e ∈ E_out, 2 := Finset.sum_le_sum hfib
      _ = 2 * E_out.card := by simp [Nat.mul_comm]
  rw [hW_tot, hW_cl]
  have hpart_R : (E_in.card : ℝ) + (E_out.card : ℝ) = (E_M.card : ℝ) := by exact_mod_cast hpart
  have hX_R : ((outsideMatchedVerts M cl).card : ℝ) ≤ 2 * (E_out.card : ℝ) := by
    exact_mod_cast hX_le
  linarith

/-! ### `ℝ≥0∞` Expectation Helpers for Composed Randomized Protocols -/

private theorem tsum_pmf_bind_mul {α β : Type*} (μ : PMF α) (K : α → PMF β) (F : β → ℝ≥0∞) :
    (∑' b : β, (μ.bind K) b * F b) = ∑' a : α, μ a * ∑' b : β, K a b * F b := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  ring

private theorem tsum_pmf_map_mul {α β : Type*} (μ : PMF α) (g : α → β) (F : β → ℝ≥0∞) :
    (∑' b : β, (μ.map g) b * F b) = ∑' a : α, μ a * F (g a) := by
  rw [← PMF.bind_pure_comp, tsum_pmf_bind_mul]
  refine tsum_congr fun a ↦ ?_
  congr 1
  rw [tsum_eq_single (g a) (fun b hne ↦ by simp [PMF.pure_apply_of_ne _ _ hne])]
  simp

private theorem tsum_pmf_split_le {α : Type*} (μ : PMF α) (Good : Set α) (F : α → ℝ≥0∞)
    (c₁ c₂ : ℝ≥0∞)
    (h1 : ∀ a ∈ μ.support, a ∈ Good → F a ≤ c₁)
    (h2 : ∀ a ∈ μ.support, a ∉ Good → F a ≤ c₂) :
    (∑' a : α, μ a * F a) ≤ c₁ + c₂ * μ.toOuterMeasure Goodᶜ := by
  have hle : ∀ a : α, μ a * F a ≤ μ a * c₁ + c₂ * Goodᶜ.indicator μ a := by
    intro a
    by_cases hs : a ∈ μ.support
    · by_cases hg : a ∈ Good
      · have hmul : μ a * F a ≤ μ a * c₁ := mul_le_mul_of_nonneg_left (h1 a hs hg) zero_le
        exact hmul.trans (le_add_right le_rfl)
      · have hmem : a ∈ Goodᶜ := hg
        rw [Set.indicator_of_mem hmem]
        have hmul : μ a * F a ≤ c₂ * μ a := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h2 a hs hg) zero_le
        exact hmul.trans (le_add_left le_rfl)
    · have h0 : μ a = 0 := (PMF.apply_eq_zero_iff μ a).2 hs
      rw [h0, zero_mul]
      exact zero_le
  calc (∑' a : α, μ a * F a)
      ≤ ∑' a : α, (μ a * c₁ + c₂ * Goodᶜ.indicator μ a) := tsum_le_tsum hle
    _ = (∑' a : α, μ a * c₁) + ∑' a : α, c₂ * Goodᶜ.indicator μ a :=
        Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
    _ = (∑' a : α, μ a) * c₁ + c₂ * ∑' a : α, Goodᶜ.indicator μ a := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = c₁ + c₂ * μ.toOuterMeasure Goodᶜ := by
        rw [PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply]

/-! ### Theorem 1.2 (`thm:randomized`) -/

private theorem clog2_add_two_pos (n : ℕ) : 1 ≤ Nat.clog 2 (n + 2) :=
  Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hpow : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hpow; omega

private theorem diameterApproxBandwidth_pos (n c_id : ℕ) :
    1 ≤ diameterApproxBandwidth n c_id :=
  Nat.mul_pos (by omega) (clog2_add_two_pos n)

private theorem diameterApproxBandwidth_fit (n c_id : ℕ) :
    (n + 2) ^ c_id + 1 ≤ 2 ^ diameterApproxBandwidth n c_id := by
  have h1 : (n + 2) ^ c_id ≤ 2 ^ (c_id * Nat.clog 2 (n + 2)) := pow_le_two_pow_mul_clog n c_id
  have h2 : 2 ^ (c_id * Nat.clog 2 (n + 2)) * 2 ≤ 2 ^ diameterApproxBandwidth n c_id := by
    rw [← pow_succ]
    have hL := clog2_add_two_pos n
    exact Nat.pow_le_pow_right (by decide)
      (by rw [diameterApproxBandwidth_eq]; nlinarith)
  have hpos : 1 ≤ 2 ^ (c_id * Nat.clog 2 (n + 2)) := Nat.two_pow_pos _
  omega

private noncomputable def randMVCMainM (ε : ℝ) : ℕ := max 16 (Nat.ceil (128 / ε))

private theorem randMVCMainM_ge_16 (ε : ℝ) : 16 ≤ randMVCMainM ε := le_max_left 16 _

private noncomputable def randMVCMainR (n : ℕ) (ε : ℝ) : ℕ :=
  6 * randMVCMainM ε * Nat.clog 2 (n + 2)

private noncomputable def randMVCMainProtocol (n c_id : ℕ) (ε : ℝ) :=
  let B := diameterApproxBandwidth n c_id
  let hB1 : 1 ≤ B := diameterApproxBandwidth_pos n c_id
  let M_geo := randMVCMainM ε
  let hM2 : 2 ≤ M_geo := le_trans (by decide : 2 ≤ 16) (randMVCMainM_ge_16 ε)
  let r := randMVCMainR n ε
  let P_mm0 := randCarry (K := ℕ) (randMaximalMatchingProtocol n B hB1)
  let P_mm := randComapInputWithDeg (fun deg u_id ↦
    (u_id, LocalSubgraphInput.mk u_id true (fun p ↦ decide (p < deg)))) P_mm0
  let T_mm := randMaximalMatchingRounds n 5
  let P_cl0 := randCarry (K := ℕ × Option ℕ) (mpxClusterProtocol B M_geo hM2 r)
  let P_cl := P_cl0.comapInput (fun (x : ℕ × Option ℕ) ↦ (x, x.1))
  let T_cl := 1 + (r + 2)
  let P_mvc0 := approxMVCGivenClusteringRandProtocol n c_id 5 1 r (ε / 2)
  let P_mvc := P_mvc0.comapInput (fun (x : (ℕ × Option ℕ) × LocalClusteringOutput) ↦
    GivenClusteringInput.mk x.1.1 x.1.2 x.2)
  let T_mvc := approxMVCGivenClusteringRandRounds n 5 1 r (ε / 2)
  let P_clean := RandPortProtocol.ofDet (vcCleanupProtocol B)
  ((P_mm.seq T_mm P_cl).seq (T_mm + T_cl) P_mvc).seq ((T_mm + T_cl) + T_mvc) P_clean

private noncomputable def randMVCMainRounds (n : ℕ) (ε : ℝ) : ℕ :=
  ((randMaximalMatchingRounds n 5 + (1 + (randMVCMainR n ε + 2))) +
    approxMVCGivenClusteringRandRounds n 5 1 (randMVCMainR n ε) (ε / 2)) + 1

private theorem randMVCMainRounds_le (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (randMVCMainRounds n ε : ℝ) ≤ 2500000 * (Nat.clog 2 (n + 2) : ℝ) / ε ^ 3 := by
  set L := Nat.clog 2 (n + 2)
  have hL1 : 1 ≤ L := clog2_add_two_pos n
  have hL_real : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  set M_geo := randMVCMainM ε
  have hM16 : 16 ≤ M_geo := randMVCMainM_ge_16 ε
  have hM_le : (M_geo : ℝ) ≤ 129 / ε := by
    have hceil_lt : (Nat.ceil (128 / ε) : ℝ) < 128 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hmax_le : (M_geo : ℝ) ≤ max (16 : ℝ) (Nat.ceil (128 / ε) : ℝ) := by
      dsimp only [M_geo, randMVCMainM]; exact_mod_cast le_rfl
    have hmax_r : max (16 : ℝ) (Nat.ceil (128 / ε) : ℝ) ≤ 129 / ε := by
      refine max_le (by rw [le_div_iff₀ hε0]; linarith) ?_
      have hadd : 128 / ε + 1 / ε = 129 / ε := by ring
      linarith
    exact hmax_le.trans hmax_r
  set r := randMVCMainR n ε
  have hr_pos : 0 < r := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hL1
  have hr_le : (r : ℝ) ≤ 774 * (L : ℝ) / ε := by
    have h1 : (r : ℝ) = 6 * (M_geo : ℝ) * (L : ℝ) := by
      dsimp only [r, randMVCMainR, M_geo]; push_cast; ring
    rw [h1]
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := by positivity
    have h2 : 6 * (M_geo : ℝ) * (L : ℝ) ≤ 6 * (129 / ε) * (L : ℝ) := by nlinarith
    have h3 : 6 * (129 / ε) * (L : ℝ) = 774 * (L : ℝ) / ε := by ring
    linarith
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hε3_le : ε ^ 3 ≤ ε := by nlinarith
  have hinv1_le_inv3 : (L : ℝ) / ε ≤ (L : ℝ) / ε ^ 3 := by
    rw [div_le_div_iff₀ hε0 (by positivity)]
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := by positivity
    nlinarith
  have hTmm_le : (randMaximalMatchingRounds n 5 : ℝ) ≤ 840 * (L : ℝ) / ε ^ 3 := by
    have h1 : (randMaximalMatchingRounds n 5 : ℝ) = 840 * (L : ℝ) := by
      dsimp only [L]; rw [randMaximalMatchingRounds_eq]; push_cast; ring
    rw [h1, le_div_iff₀ (by positivity)]
    nlinarith
  have hTcl_le : ((1 + (r + 2) : ℕ) : ℝ) ≤ 777 * (L : ℝ) / ε ^ 3 := by
    have h1 : ((1 + (r + 2) : ℕ) : ℝ) = (r : ℝ) + 3 := by push_cast; ring
    have h3 : (3 : ℝ) ≤ 3 * (L : ℝ) / ε ^ 3 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have h774 : 774 * (L : ℝ) / ε ≤ 774 * (L : ℝ) / ε ^ 3 := by
      have := mul_le_mul_of_nonneg_left hinv1_le_inv3 (by norm_num : (0 : ℝ) ≤ 774)
      linarith [show 774 * ((L : ℝ) / ε) = 774 * (L : ℝ) / ε by ring,
        show 774 * ((L : ℝ) / ε ^ 3) = 774 * (L : ℝ) / ε ^ 3 by ring]
    have hadd : 774 * (L : ℝ) / ε ^ 3 + 3 * (L : ℝ) / ε ^ 3 = 777 * (L : ℝ) / ε ^ 3 := by ring
    rw [h1]; linarith
  have hTmvc_le :
      (approxMVCGivenClusteringRandRounds n 5 1 r (ε / 2) : ℝ) ≤ 1800000 * (L : ℝ) / ε ^ 3 := by
    have hbase := approxMVCGivenClusteringRandRounds_le n 5 1 r (by decide) hr_pos
      (by linarith : 0 < ε / 2) (by linarith : ε / 2 ≤ 1)
    have hr40 : 40 * (r : ℝ) ≤ 30960 * (L : ℝ) / ε ^ 3 := by
      have h40 := mul_le_mul_of_nonneg_left hr_le (by norm_num : (0 : ℝ) ≤ 40)
      have hmul : 40 * (774 * (L : ℝ) / ε) = 30960 * (L : ℝ) / ε := by ring
      have h30960 : 30960 * (L : ℝ) / ε ≤ 30960 * (L : ℝ) / ε ^ 3 := by
        have := mul_le_mul_of_nonneg_left hinv1_le_inv3 (by norm_num : (0 : ℝ) ≤ 30960)
        linarith [show 30960 * ((L : ℝ) / ε) = 30960 * (L : ℝ) / ε by ring,
          show 30960 * ((L : ℝ) / ε ^ 3) = 30960 * (L : ℝ) / ε ^ 3 by ring]
      linarith
    have hsec : 18024 * ((5 + 7 : ℕ) : ℝ) * (L : ℝ) / (ε / 2) ^ 3 =
        1730304 * (L : ℝ) / ε ^ 3 := by push_cast; ring
    have h1 : (approxMVCGivenClusteringRandRounds n 5 1 r (ε / 2) : ℝ) ≤
        40 * (r : ℝ) + 1730304 * (L : ℝ) / ε ^ 3 := by
      have hbase' : (approxMVCGivenClusteringRandRounds n 5 1 r (ε / 2) : ℝ) ≤
          ((1 : ℕ) : ℝ) * (40 * (r : ℝ) +
            18024 * ((5 + 7 : ℕ) : ℝ) * (L : ℝ) / (ε / 2) ^ 3) := hbase
      rw [Nat.cast_one, one_mul, hsec] at hbase'
      exact hbase'
    have hsum : 30960 * (L : ℝ) / ε ^ 3 + 1730304 * (L : ℝ) / ε ^ 3 =
        1761264 * (L : ℝ) / ε ^ 3 := by ring
    have hfin : 1761264 * (L : ℝ) / ε ^ 3 ≤ 1800000 * (L : ℝ) / ε ^ 3 := by
      rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
    linarith
  have h1_le : (1 : ℝ) ≤ (L : ℝ) / ε ^ 3 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hsum_all : (randMVCMainRounds n ε : ℝ) =
      (randMaximalMatchingRounds n 5 : ℝ) + ((1 + (r + 2) : ℕ) : ℝ) +
        (approxMVCGivenClusteringRandRounds n 5 1 r (ε / 2) : ℝ) + 1 := by
    dsimp only [randMVCMainRounds, r]; push_cast; ring
  rw [hsum_all]
  have hconst : 840 * (L : ℝ) / ε ^ 3 + 777 * (L : ℝ) / ε ^ 3 +
      1800000 * (L : ℝ) / ε ^ 3 + (L : ℝ) / ε ^ 3 ≤ 2500000 * (L : ℝ) / ε ^ 3 := by
    have := mul_le_mul_of_nonneg_right (by norm_num : (840 + 777 + 1800000 + 1 : ℝ) ≤ 2500000)
      (by positivity : (0 : ℝ) ≤ (L : ℝ) / ε ^ 3)
    linarith [show 840 * (L : ℝ) / ε ^ 3 + 777 * (L : ℝ) / ε ^ 3 +
      1800000 * (L : ℝ) / ε ^ 3 + (L : ℝ) / ε ^ 3 =
      (840 + 777 + 1800000 + 1 : ℝ) * ((L : ℝ) / ε ^ 3) by ring,
      show 2500000 * (L : ℝ) / ε ^ 3 = 2500000 * ((L : ℝ) / ε ^ 3) by ring]
  linarith

private theorem randMVCMain_eval_eq {V : Type} [Fintype V] {n c_id : ℕ} {ε : ℝ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (N : PortNumbering G) (uid : V → ℕ) :
    let B := diameterApproxBandwidth n c_id
    let hB1 := diameterApproxBandwidth_pos n c_id
    let M_geo := randMVCMainM ε
    let hM2 : 2 ≤ M_geo := le_trans (by decide : 2 ≤ 16) (randMVCMainM_ge_16 ε)
    let r := randMVCMainR n ε
    ProbComp.eval ((randMVCMainProtocol n c_id ε).run N uid (randMVCMainRounds n ε)) =
      (ProbComp.eval ((randMaximalMatchingProtocol n B hB1).run N
          (mkLocalSubgraphInput N uid (⊤ : G.Subgraph)) (randMaximalMatchingRounds n 5))).bind
        fun mport ↦
          (Cslib.Probability.PMF.pi (fun _ : V ↦ ProbComp.eval (geomTrunc M_geo hM2 r))).bind
            fun δ ↦
              (ProbComp.eval ((approxMVCGivenClusteringRandProtocol n c_id 5 1 r (ε / 2)).run N
                (fun u ↦ GivenClusteringInput.mk (uid u) (mport u)
                  ((mpxDetProtocol B r).run N (fun v ↦ (uid v, δ v)) (r + 2) u))
                (approxMVCGivenClusteringRandRounds n 5 1 r (ε / 2)))).map
                  (fun b ↦ (vcCleanupProtocol B).run N b 1) := by
  classical
  have htop_in : (fun u : V ↦ LocalSubgraphInput.mk (uid u) true
      (fun p ↦ decide (p < G.degree u))) =
      mkLocalSubgraphInput N uid (⊤ : G.Subgraph) := by
    funext u
    apply LocalSubgraphInput.ext
    · rw [mkLocalSubgraphInput_uid]
    · rw [mkLocalSubgraphInput_inV']; simp
    · funext p
      rw [mkLocalSubgraphInput_edgeInE']
      by_cases hp : p < G.degree u
      · simp only [hp, ↓reduceDIte]
        have hadj : (⊤ : G.Subgraph).Adj u ((N.port u).symm ⟨p, hp⟩).1 :=
          ((N.port u).symm ⟨p, hp⟩).2
        simp [hadj]
      · simp [hp]
  dsimp only [randMVCMainProtocol, randMVCMainRounds]
  rw [RandPortProtocol.eval_seq_run, RandPortProtocol.eval_seq_run,
    RandPortProtocol.eval_seq_run]
  have hPmm :
      ProbComp.eval ((randComapInputWithDeg
        (fun deg u_id ↦ (u_id, LocalSubgraphInput.mk u_id true (fun p ↦ decide (p < deg))))
        (randCarry (K := ℕ)
          (randMaximalMatchingProtocol n (diameterApproxBandwidth n c_id)
            (diameterApproxBandwidth_pos n c_id)))).run N uid
        (randMaximalMatchingRounds n 5)) =
      (ProbComp.eval ((randMaximalMatchingProtocol n (diameterApproxBandwidth n c_id)
          (diameterApproxBandwidth_pos n c_id)).run N
        (mkLocalSubgraphInput N uid (⊤ : G.Subgraph)) (randMaximalMatchingRounds n 5))).map
          (fun mport u ↦ (uid u, mport u)) := by
    rw [randComapInputWithDeg_run]
    have harg : (fun u : V ↦ (uid u, LocalSubgraphInput.mk (uid u) true
        (fun p ↦ decide (p < G.degree u)))) =
        (fun u ↦ (uid u, mkLocalSubgraphInput N uid (⊤ : G.Subgraph) u)) := by
      funext u; rw [← htop_in]
    rw [harg, eval_randCarry_run]
  rw [hPmm, PMF.bind_map]
  simp_rw [PMF.bind_bind]
  congr 1
  funext mport
  dsimp only [Function.comp_apply]
  have hPcl :
      ProbComp.eval ((RandPortProtocol.comapInput (fun (x : ℕ × Option ℕ) ↦ (x, x.1))
        (randCarry (K := ℕ × Option ℕ)
          (mpxClusterProtocol (diameterApproxBandwidth n c_id) (randMVCMainM ε)
            (le_trans (by decide : 2 ≤ 16) (randMVCMainM_ge_16 ε))
            (randMVCMainR n ε)))).run N (fun u ↦ (uid u, mport u))
        (1 + (randMVCMainR n ε + 2))) =
      (Cslib.Probability.PMF.pi (fun _ : V ↦ ProbComp.eval (geomTrunc (randMVCMainM ε)
        (le_trans (by decide : 2 ≤ 16) (randMVCMainM_ge_16 ε)) (randMVCMainR n ε)))).map
          (fun δ u ↦ ((uid u, mport u),
            (mpxDetProtocol (diameterApproxBandwidth n c_id) (randMVCMainR n ε)).run N
              (fun v ↦ (uid v, δ v)) (randMVCMainR n ε + 2) u)) := by
    rw [RandPortProtocol.comapInput_run]
    have harg : ((fun x : ℕ × Option ℕ ↦ (x, x.1)) ∘ fun u ↦ (uid u, mport u)) =
        (fun u ↦ ((uid u, mport u), uid u)) := rfl
    rw [harg, eval_randCarry_run, eval_mpxCluster_run, PMF.map_comp]
    rfl
  rw [hPcl, PMF.bind_map]
  congr 1
  funext δ
  dsimp only [Function.comp_apply]
  rw [RandPortProtocol.comapInput_run]
  have hclean : (fun b ↦ ProbComp.eval
      ((RandPortProtocol.ofDet (vcCleanupProtocol (diameterApproxBandwidth n c_id))).run N b 1)) =
      PMF.pure ∘ fun b ↦ (vcCleanupProtocol (diameterApproxBandwidth n c_id)).run N b 1 := by
    funext b
    exact RandPortProtocol.eval_ofDet_run N
      (vcCleanupProtocol (diameterApproxBandwidth n c_id)) b 1
  rw [hclean, PMF.bind_pure_comp]
  rfl

private theorem randMVCMain_mpx_coeff_bound (n : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hsmall : 1 / ((n + 2 : ℕ) : ℝ) < ε) :
    let M_geo := randMVCMainM ε
    let r := randMVCMainR n ε
    1 - ε / 8 ≤
      1 - (8 : ℝ) / (M_geo : ℝ) - (2 * n : ℝ) * (((M_geo - 1 : ℕ) : ℝ) / (M_geo : ℝ)) ^ r := by
  set L := Nat.clog 2 (n + 2)
  set M_geo := randMVCMainM ε
  set r := randMVCMainR n ε
  have hM16 : 16 ≤ M_geo := randMVCMainM_ge_16 ε
  have hM2 : 2 ≤ M_geo := by omega
  have hM_ge : 128 / ε ≤ (M_geo : ℝ) :=
    (Nat.le_ceil (128 / ε)).trans (by exact_mod_cast le_max_right 16 (Nat.ceil (128 / ε)))
  have h8M : (8 : ℝ) / (M_geo : ℝ) ≤ ε / 16 := by
    have hM_pos : (0 : ℝ) < (M_geo : ℝ) := by positivity
    rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 16)]
    have h1 := (div_le_iff₀ hε0).1 hM_ge
    linarith
  have hdec : (2 * n : ℝ) * (((M_geo - 1 : ℕ) : ℝ) / (M_geo : ℝ)) ^ r ≤ ε / 16 := by
    have hr_eq : r = M_geo * (6 * L) := by dsimp only [r, randMVCMainR, M_geo, L]; ring
    rw [hr_eq]
    have hd1 := geom_decay_real_le_half_pow hM2 (6 * L)
    have h2pow : ((2 : ℝ)⁻¹) ^ (6 * L) ≤ (((n + 2 : ℕ) : ℝ) ^ 6)⁻¹ := by
      have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
      have hpow6 : ((n + 2 : ℕ) : ℝ) ^ 6 ≤ ((2 : ℝ) ^ L) ^ 6 :=
        pow_le_pow_left₀ (by positivity) hn2_le 6
      have hpow_eq : ((2 : ℝ) ^ L) ^ 6 = (2 : ℝ) ^ (6 * L) := by rw [← pow_mul, mul_comm]
      rw [inv_pow, inv_le_inv₀ (by positivity) (by positivity), ← hpow_eq]
      exact hpow6
    have h2n_le : (2 * n : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 6)⁻¹ ≤
        1 / (16 * ((n + 2 : ℕ) : ℝ)) := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have hnat : 32 * n * (n + 2) ≤ (n + 2) ^ 6 := by
        have h5 : 32 * n ≤ (n + 2) ^ 5 := by
          have hpow5 : (n + 2) ^ 5 =
              n ^ 5 + 10 * n ^ 4 + 40 * n ^ 3 + 80 * n ^ 2 + 80 * n + 32 := by ring
          rw [hpow5]; omega
        calc 32 * n * (n + 2) ≤ (n + 2) ^ 5 * (n + 2) := Nat.mul_le_mul_right _ h5
          _ = (n + 2) ^ 6 := by ring
      have hR : (32 * n * (n + 2) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 6 := by exact_mod_cast hnat
      push_cast at hR ⊢
      linarith
    have h16_small : 1 / (16 * ((n + 2 : ℕ) : ℝ)) ≤ ε / 16 := by
      have heq : 1 / (16 * ((n + 2 : ℕ) : ℝ)) = (1 / ((n + 2 : ℕ) : ℝ)) / 16 := by ring
      linarith
    calc (2 * n : ℝ) * (((M_geo - 1 : ℕ) : ℝ) / (M_geo : ℝ)) ^ (M_geo * (6 * L))
        ≤ (2 * n : ℝ) * ((2 : ℝ)⁻¹) ^ (6 * L) := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ ≤ (2 * n : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 6)⁻¹ :=
          mul_le_mul_of_nonneg_left h2pow (by positivity)
      _ ≤ 1 / (16 * ((n + 2 : ℕ) : ℝ)) := h2n_le
      _ ≤ ε / 16 := h16_small
  linarith

private theorem randMVCMain_err_bound (n opt : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hopt : 1 ≤ opt)
    (hsmall : 1 / ((n + 2 : ℕ) : ℝ) < ε) :
    (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹ + (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹ ≤
      ENNReal.ofReal ((ε / 4) * (opt : ℝ)) := by
  have hcast :
      (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹ + (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹ =
      ENNReal.ofReal (2 * (n : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 5) := by
    have h2 : (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹ + (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹ =
        (2 * (n : ℝ≥0∞)) / ((n + 2 : ℝ≥0∞) ^ 5) := by rw [ENNReal.div_eq_inv_mul]; ring
    rw [h2, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
    push_cast; rfl
  rw [hcast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h8n : 2 * (n : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 5 ≤ 1 / (4 * ((n + 2 : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : 8 * n * (n + 2) ≤ (n + 2) ^ 5 := by
      have h4 : 8 * n ≤ (n + 2) ^ 4 := by
        have hpow4 : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
        rw [hpow4]; omega
      calc 8 * n * (n + 2) ≤ (n + 2) ^ 4 * (n + 2) := Nat.mul_le_mul_right _ h4
        _ = (n + 2) ^ 5 := by ring
    have hR : (8 * n * (n + 2) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 5 := by exact_mod_cast hnat
    push_cast at hR ⊢
    linarith
  have h4_small : 1 / (4 * ((n + 2 : ℕ) : ℝ)) ≤ ε / 4 := by
    have heq : 1 / (4 * ((n + 2 : ℕ) : ℝ)) = (1 / ((n + 2 : ℕ) : ℝ)) / 4 := by ring
    linarith
  have hopt_R : (1 : ℝ) ≤ (opt : ℝ) := by exact_mod_cast hopt
  have hε_opt : ε / 4 ≤ (ε / 4) * (opt : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hopt_R (by positivity)
  linarith

private theorem randMVCMain_spec {V : Type} [Fintype V] {n c_id : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hn_pos : 0 < n) (hsmall : 1 / ((n + 2 : ℕ) : ℝ) < ε)
    (hcard : Fintype.card V = n) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (N : PortNumbering G) (uid : V → ℕ) (huid : ValidIDs c_id uid) :
    let μ := ProbComp.eval ((randMVCMainProtocol n c_id ε).run N uid (randMVCMainRounds n ε))
    (∀ out ∈ μ.support,
      G.IsVertexCover ((Finset.univ.filter fun u ↦ out u = true : Finset V) : Set V)) ∧
    (∑' out : V → Bool, (μ out).toReal *
      ((Finset.univ.filter fun u ↦ out u = true : Finset V).card : ℝ)) ≤
      (1 + ε) * (optMVC G : ℝ) := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  set B := diameterApproxBandwidth n c_id
  have hB1 : 1 ≤ B := diameterApproxBandwidth_pos n c_id
  have hB_fit : (n + 2) ^ c_id + 1 ≤ 2 ^ B := diameterApproxBandwidth_fit n c_id
  set M_geo := randMVCMainM ε
  have hM16 : 16 ≤ M_geo := randMVCMainM_ge_16 ε
  have hM4 : 4 ≤ M_geo := by omega
  have hM2 : 2 ≤ M_geo := by omega
  set r := randMVCMainR n ε
  let μ_mm : PMF (V → Option ℕ) :=
    ProbComp.eval ((randMaximalMatchingProtocol n B hB1).run N
      (mkLocalSubgraphInput N uid (⊤ : G.Subgraph)) (randMaximalMatchingRounds n 5))
  let μ_δ : PMF (V → Fin (r + 1)) :=
    Cslib.Probability.PMF.pi (fun _ : V ↦ ProbComp.eval (geomTrunc M_geo hM2 r))
  let clOf : (V → Fin (r + 1)) → (V → LocalClusteringOutput) :=
    fun δ ↦ (mpxDetProtocol B r).run N (fun u ↦ (uid u, δ u)) (r + 2)
  let mvcOf (mport : V → Option ℕ) (clOut : V → LocalClusteringOutput) : PMF (V → Bool) :=
    ProbComp.eval ((approxMVCGivenClusteringRandProtocol n c_id 5 1 r (ε / 2)).run N
      (fun u ↦ GivenClusteringInput.mk (uid u) (mport u) (clOut u))
      (approxMVCGivenClusteringRandRounds n 5 1 r (ε / 2)))
  let clean : (V → Bool) → (V → Bool) := fun b ↦ (vcCleanupProtocol B).run N b 1
  let μ_fin : PMF (V → Bool) :=
    μ_mm.bind fun mport ↦ μ_δ.bind fun δ ↦ (mvcOf mport (clOf δ)).map clean
  have hμ_eq :
      ProbComp.eval ((randMVCMainProtocol n c_id ε).run N uid (randMVCMainRounds n ε)) = μ_fin :=
    randMVCMain_eval_eq N uid
  dsimp only
  rw [hμ_eq, tsum_fintype]
  constructor
  · intro out hout
    dsimp only [μ_fin] at hout
    rw [PMF.mem_support_bind_iff] at hout
    obtain ⟨mport, _, hout⟩ := hout
    rw [PMF.mem_support_bind_iff] at hout
    obtain ⟨δ, _, hout⟩ := hout
    rw [PMF.mem_support_map_iff] at hout
    obtain ⟨b, _, rfl⟩ := hout
    exact (vcCleanup_spec N hB1 b).1
  · by_cases hbot : G = ⊥
    · have h0 : (∑ out : V → Bool, (μ_fin out).toReal *
          ((Finset.univ.filter fun u ↦ out u = true : Finset V).card : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun out _ ↦ ?_
        by_cases hmem : out ∈ μ_fin.support
        · dsimp only [μ_fin] at hmem
          rw [PMF.mem_support_bind_iff] at hmem
          obtain ⟨mport, _, hmem⟩ := hmem
          rw [PMF.mem_support_bind_iff] at hmem
          obtain ⟨δ, _, hmem⟩ := hmem
          rw [PMF.mem_support_map_iff] at hmem
          obtain ⟨b, _, rfl⟩ := hmem
          have hcl0 : ∀ u : V, clean b u = false := (vcCleanup_spec N hB1 b).2.1 hbot
          have hc0 : (Finset.univ.filter fun u : V ↦ clean b u = true).card = 0 :=
            Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun u hu ↦ by
              have h := (Finset.mem_filter.1 hu).2; rw [hcl0 u] at h; cases h)
          simp [hc0]
        · rw [(PMF.apply_eq_zero_iff _ out).2 hmem]; simp
      rw [h0]; positivity
    · have hopt_pos : 1 ≤ optMVC G := by
        by_contra h0
        have : optMVC G = 0 := by omega
        exact hbot (optMVC_eq_zero_iff.1 this)
      let cardF : (V → Bool) → ℝ≥0∞ :=
        fun out ↦ ((Finset.univ.filter fun u ↦ out u = true : Finset V).card : ℝ≥0∞)
      have hcardF_le : ∀ out : V → Bool, cardF out ≤ (n : ℝ≥0∞) := fun out ↦ by
        dsimp only [cardF]
        exact_mod_cast (Finset.card_filter_le Finset.univ _).trans (by rw [Finset.card_univ, hcard])
      have hexp_eq :
          (∑ out : V → Bool, (μ_fin out).toReal *
            ((Finset.univ.filter fun u ↦ out u = true : Finset V).card : ℝ)) =
          (∑' out : V → Bool, μ_fin out * cardF out).toReal := by
        rw [tsum_fintype, ENNReal.toReal_sum fun out _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top μ_fin out) (ENNReal.natCast_ne_top _)]
        refine Finset.sum_congr rfl fun out _ ↦ ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
      rw [hexp_eq]
      have hbound_enn :
          (∑' out : V → Bool, μ_fin out * cardF out) ≤
            ENNReal.ofReal ((1 + ε) * (optMVC G : ℝ)) := by
        dsimp only [μ_fin]
        rw [tsum_pmf_bind_mul]
        let Good₁ : Set (V → Option ℕ) :=
          {mport | IsMaximalPortMatching N (⊤ : G.Subgraph) mport}
        have hmm_fail : μ_mm.toOuterMeasure Good₁ᶜ ≤ ((n + 2 : ℝ≥0∞) ^ 5)⁻¹ :=
          (randMaximalMatching_spec N hB1 (le_of_eq hcard) uid (⊤ : G.Subgraph)).2
        have hinner_good : ∀ mport : V → Option ℕ, mport ∈ Good₁ →
            (∑' out : V → Bool, (μ_δ.bind fun δ ↦ (mvcOf mport (clOf δ)).map clean) out *
              cardF out) ≤
            ENNReal.ofReal ((1 + 3 * ε / 4) * (optMVC G : ℝ)) +
              (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹ := by
          intro mport hmax
          rw [tsum_pmf_bind_mul]
          let M := matchingOfMaximalPort N mport hmax
          have hM_max : IsMaximalMatching G M :=
            (matchingOfMaximalPort_spec N uid
              (fun _ ↦ { cluster := none, treeEdgeCids := fun _ ↦ [] }) mport hmax).1
          have hper_δ : ∀ δ : V → Fin (r + 1),
              (∑' out : V → Bool, ((mvcOf mport (clOf δ)).map clean) out * cardF out) ≤
              ENNReal.ofReal
                (((outsideMatchedVerts M (fun u ↦ (clOf δ u).cluster)).card : ℝ) +
                  (1 + ε / 2) * (optMVC G : ℝ)) +
                (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹ := by
            intro δ
            rw [tsum_pmf_map_mul]
            obtain ⟨RC, hsep, hcid_lt, hreal, _⟩ := mpxDet_spec N hcard hB_fit hB1 huid δ
            have hM_in_δ :
                mkGivenClusteringInput N uid M (clOf δ) =
                  fun u ↦ GivenClusteringInput.mk (uid u) (mport u) (clOf δ u) :=
              (matchingOfMaximalPort_spec N uid (clOf δ) mport hmax).2
            have hmvc_spec := approxMVCGivenClusteringRand_spec_general N (c_conf := 5)
              (half_pos hε0) hcard hbip huid hM_max RC hsep hcid_lt (clOf δ) hreal
            rw [hM_in_δ] at hmvc_spec
            let Good₃ : Set (V → Bool) :=
              {b | ((Finset.univ.filter fun u ↦ b u = true : Finset V).card : ℝ) ≤
                ((outsideMatchedVerts M RC.cluster).card : ℝ) + (1 + ε / 2) * (optMVC G : ℝ)}
            have hX_eq : outsideMatchedVerts M RC.cluster =
                outsideMatchedVerts M (fun u ↦ (clOf δ u).cluster) := by
              ext u; dsimp only [clOf]; simp only [mem_outsideMatchedVerts_iff, hreal.1 u]
            rw [← hX_eq]
            refine (tsum_pmf_split_le (mvcOf mport (clOf δ)) Good₃ (fun b ↦ cardF (clean b))
              (ENNReal.ofReal (((outsideMatchedVerts M RC.cluster).card : ℝ) +
                (1 + ε / 2) * (optMVC G : ℝ)))
              (n : ℝ≥0∞) ?_ ?_).trans ?_
            · intro b hb hgood
              have hle_b := (vcCleanup_spec N hB1 b).2.2 (hmvc_spec.1 b hb)
              have hle_bR : ((Finset.univ.filter fun u ↦ clean b u = true).card : ℝ) ≤
                  ((Finset.univ.filter fun u ↦ b u = true).card : ℝ) := by exact_mod_cast hle_b
              dsimp only [cardF]
              rw [← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal (hle_bR.trans hgood)
            · intro b _ _; exact hcardF_le (clean b)
            · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmvc_spec.2 zero_le)
          have hsum_δ :
              (∑' δ : V → Fin (r + 1), μ_δ δ *
                ENNReal.ofReal
                  (((outsideMatchedVerts M (fun u ↦ (clOf δ u).cluster)).card : ℝ) +
                    (1 + ε / 2) * (optMVC G : ℝ))) ≤
              ENNReal.ofReal ((1 + 3 * ε / 4) * (optMVC G : ℝ)) := by
            rw [tsum_fintype]
            have hcast_sum :
                (∑ δ : V → Fin (r + 1), μ_δ δ *
                  ENNReal.ofReal
                    (((outsideMatchedVerts M (fun u ↦ (clOf δ u).cluster)).card : ℝ) +
                      (1 + ε / 2) * (optMVC G : ℝ))) =
                ENNReal.ofReal (∑ δ : V → Fin (r + 1), (μ_δ δ).toReal *
                  (((outsideMatchedVerts M (fun u ↦ (clOf δ u).cluster)).card : ℝ) +
                    (1 + ε / 2) * (optMVC G : ℝ))) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun δ _ ↦ by positivity]
              refine Finset.sum_congr rfl fun δ _ ↦ ?_
              rw [ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_toReal (PMF.apply_ne_top μ_δ δ)]
            rw [hcast_sum]
            refine ENNReal.ofReal_le_ofReal ?_
            have htot_δ : (∑ δ : V → Fin (r + 1), (μ_δ δ).toReal) = 1 := by
              have h1 := PMF.tsum_coe μ_δ
              rw [tsum_fintype] at h1
              rw [← ENNReal.toReal_sum fun δ _ ↦ PMF.apply_ne_top μ_δ δ, h1, ENNReal.toReal_one]
            have hsplit_sum :
                (∑ δ : V → Fin (r + 1), (μ_δ δ).toReal *
                  (((outsideMatchedVerts M (fun u ↦ (clOf δ u).cluster)).card : ℝ) +
                    (1 + ε / 2) * (optMVC G : ℝ))) =
                (∑ δ : V → Fin (r + 1), (μ_δ δ).toReal *
                  ((outsideMatchedVerts M (fun u ↦ (clOf δ u).cluster)).card : ℝ)) +
                (1 + ε / 2) * (optMVC G : ℝ) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, htot_δ, one_mul]
            rw [hsplit_sum]
            have hwM_nn : ∀ e : Sym2 V, 0 ≤ matchingEdgeWeight M e := fun e ↦
              matchingEdgeWeight_nonneg M e
            have hexp_cl := mpxCluster_expected_weight_ge (r := r) N hcard hB_fit hB1 hM4
              huid hwM_nn
            dsimp only at hexp_cl
            rw [eval_mpxCluster_run, tsum_pmf_map_toReal] at hexp_cl
            have hWM_le : totalEdgeWeight G (matchingEdgeWeight M) ≤ (optMVC G : ℝ) := by
              have hW_eq : totalEdgeWeight G (matchingEdgeWeight M) =
                  ((G.edgeFinset.filter fun e ↦ e ∈ M.edgeSet).card : ℝ) := by
                rw [totalEdgeWeight_eq_sum]
                simp_rw [matchingEdgeWeight_eq_ite]
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                  nsmul_eq_mul, mul_one]
              have hEM_eq : (G.edgeFinset.filter fun e ↦ e ∈ M.edgeSet) = M.edgeFinset := by
                ext e
                simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset,
                  SimpleGraph.Subgraph.mem_edgeFinset]
                exact ⟨fun h ↦ h.2, fun h ↦ ⟨M.edgeSet_subset h, h⟩⟩
              rw [hW_eq, hEM_eq]
              exact_mod_cast card_matching_le_optMVC hM_max.1
            have hWM_nn : 0 ≤ totalEdgeWeight G (matchingEdgeWeight M) :=
              Finset.sum_nonneg fun e _ ↦ hwM_nn e
            have h1 :
                (∑ δ : V → Fin (r + 1), (μ_δ δ).toReal *
                  ((outsideMatchedVerts M (fun u ↦ (clOf δ u).cluster)).card : ℝ)) ≤
                2 * (totalEdgeWeight G (matchingEdgeWeight M) -
                  ∑ δ : V → Fin (r + 1), (μ_δ δ).toReal *
                    clusteredEdgeWeight G (matchingEdgeWeight M)
                      (fun u ↦ (clOf δ u).cluster)) := by
              calc _ ≤ ∑ δ : V → Fin (r + 1), (μ_δ δ).toReal *
                      (2 * (totalEdgeWeight G (matchingEdgeWeight M) -
                        clusteredEdgeWeight G (matchingEdgeWeight M)
                          (fun u ↦ (clOf δ u).cluster))) :=
                    Finset.sum_le_sum fun δ _ ↦ mul_le_mul_of_nonneg_left
                      (outsideMatched_card_le_two_mul_unclustered hM_max.1 _)
                      ENNReal.toReal_nonneg
                _ = 2 * ((∑ δ : V → Fin (r + 1), (μ_δ δ).toReal) *
                      totalEdgeWeight G (matchingEdgeWeight M) -
                      ∑ δ : V → Fin (r + 1), (μ_δ δ).toReal *
                        clusteredEdgeWeight G (matchingEdgeWeight M)
                          (fun u ↦ (clOf δ u).cluster)) := by
                    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun δ _ ↦ by ring
                _ = 2 * (totalEdgeWeight G (matchingEdgeWeight M) -
                      ∑ δ : V → Fin (r + 1), (μ_δ δ).toReal *
                        clusteredEdgeWeight G (matchingEdgeWeight M)
                          (fun u ↦ (clOf δ u).cluster)) := by rw [htot_δ, one_mul]
            have hcoeff := randMVCMain_mpx_coeff_bound n hε0 hsmall
            have hexp_cl' : (1 - ε / 8) * totalEdgeWeight G (matchingEdgeWeight M) ≤
                ∑ δ : V → Fin (r + 1), (μ_δ δ).toReal *
                  clusteredEdgeWeight G (matchingEdgeWeight M) (fun u ↦ (clOf δ u).cluster) :=
              (mul_le_mul_of_nonneg_right hcoeff hWM_nn).trans hexp_cl
            have hε_w : (ε / 4) * totalEdgeWeight G (matchingEdgeWeight M) ≤
                (ε / 4) * (optMVC G : ℝ) :=
              mul_le_mul_of_nonneg_left hWM_le (by positivity)
            have halg : 2 * (totalEdgeWeight G (matchingEdgeWeight M) -
                (1 - ε / 8) * totalEdgeWeight G (matchingEdgeWeight M)) =
                (ε / 4) * totalEdgeWeight G (matchingEdgeWeight M) := by ring
            have hcomb : (ε / 4) * (optMVC G : ℝ) + (1 + ε / 2) * (optMVC G : ℝ) =
                (1 + 3 * ε / 4) * (optMVC G : ℝ) := by ring
            linarith only [h1, hexp_cl', hε_w, halg, hcomb]
          calc (∑' δ : V → Fin (r + 1), μ_δ δ *
                  ∑' out : V → Bool, ((mvcOf mport (clOf δ)).map clean) out * cardF out)
              ≤ ∑' δ : V → Fin (r + 1), μ_δ δ *
                  (ENNReal.ofReal
                    (((outsideMatchedVerts M (fun u ↦ (clOf δ u).cluster)).card : ℝ) +
                      (1 + ε / 2) * (optMVC G : ℝ)) +
                    (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹) :=
                tsum_le_tsum fun δ ↦ mul_le_mul_of_nonneg_left (hper_δ δ) zero_le
            _ = (∑' δ : V → Fin (r + 1), μ_δ δ *
                  ENNReal.ofReal
                    (((outsideMatchedVerts M (fun u ↦ (clOf δ u).cluster)).card : ℝ) +
                      (1 + ε / 2) * (optMVC G : ℝ))) +
                (∑' δ : V → Fin (r + 1), μ_δ δ *
                  ((n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹)) := by
                simp_rw [mul_add]
                exact Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
            _ = (∑' δ : V → Fin (r + 1), μ_δ δ *
                  ENNReal.ofReal
                    (((outsideMatchedVerts M (fun u ↦ (clOf δ u).cluster)).card : ℝ) +
                      (1 + ε / 2) * (optMVC G : ℝ))) +
                (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹ := by
                rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            _ ≤ ENNReal.ofReal ((1 + 3 * ε / 4) * (optMVC G : ℝ)) +
                (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹ := add_le_add hsum_δ le_rfl
        have hinner_any : ∀ mport : V → Option ℕ,
            (∑' out : V → Bool, (μ_δ.bind fun δ ↦ (mvcOf mport (clOf δ)).map clean) out *
              cardF out) ≤ (n : ℝ≥0∞) := fun mport ↦ by
          calc (∑' out : V → Bool, (μ_δ.bind fun δ ↦ (mvcOf mport (clOf δ)).map clean) out *
                  cardF out)
              ≤ ∑' out : V → Bool, (μ_δ.bind fun δ ↦ (mvcOf mport (clOf δ)).map clean) out *
                  (n : ℝ≥0∞) :=
                tsum_le_tsum fun out ↦ mul_le_mul_of_nonneg_left (hcardF_le out) zero_le
            _ = (n : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        have houter := tsum_pmf_split_le μ_mm Good₁
          (fun mport ↦ ∑' out : V → Bool,
            (μ_δ.bind fun δ ↦ (mvcOf mport (clOf δ)).map clean) out * cardF out)
          (ENNReal.ofReal ((1 + 3 * ε / 4) * (optMVC G : ℝ)) +
            (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹)
          (n : ℝ≥0∞)
          (fun mport _ hm ↦ hinner_good mport hm)
          (fun mport _ _ ↦ hinner_any mport)
        have h2n_err := randMVCMain_err_bound n (optMVC G) hε0 hopt_pos hsmall
        calc (∑' mport, μ_mm mport *
                ∑' out, (μ_δ.bind fun δ ↦ (mvcOf mport (clOf δ)).map clean) out * cardF out)
            ≤ ENNReal.ofReal ((1 + 3 * ε / 4) * (optMVC G : ℝ)) +
                (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹ +
                (n : ℝ≥0∞) * μ_mm.toOuterMeasure Good₁ᶜ := houter
          _ ≤ ENNReal.ofReal ((1 + 3 * ε / 4) * (optMVC G : ℝ)) +
                ((n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹ +
                  (n : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ 5)⁻¹) := by
              rw [add_assoc]
              exact add_le_add le_rfl (add_le_add le_rfl
                (mul_le_mul_of_nonneg_left hmm_fail zero_le))
          _ ≤ ENNReal.ofReal ((1 + 3 * ε / 4) * (optMVC G : ℝ)) +
                ENNReal.ofReal ((ε / 4) * (optMVC G : ℝ)) := add_le_add le_rfl h2n_err
          _ = ENNReal.ofReal ((1 + ε) * (optMVC G : ℝ)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn
      rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- **Theorem 1.2 (`thm:randomized`)** (Faour–Kuhn 2020):
For every `ε ∈ (0, 1]`, there is a randomized `O(log n)`-bit `CONGEST` algorithm running in
`O(log n / ε³)` rounds that, for any bipartite `n`-node graph `G`, ALWAYS outputs a valid vertex
cover of `G` (probability `1`) whose expected cardinality is at most `(1 + ε) · optMVC G`. -/
theorem thm_randomized (n c_id : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (B : ℕ) (S R : Type) (_ : Finite R)
      (P : RandCongestProtocol B ℕ S R Bool) (T : ℕ),
      B ≤ (c_id + 4) * Nat.clog 2 (n + 2) ∧
      (T : ℝ) ≤ 2500000 * (Nat.clog 2 (n + 2) : ℝ) / ε ^ 3 ∧
      ∀ {V : Type} [Fintype V] (_hcard : Fintype.card V = n)
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hbip : G.IsBipartite) (N : PortNumbering G)
        (uid : V → ℕ) (_huid : ValidIDs c_id uid),
        let μ := ProbComp.eval (P.run N uid T)
        (∀ out ∈ μ.support,
          G.IsVertexCover ((Finset.univ.filter fun u ↦ out u = true : Finset V) : Set V)) ∧
        (∑' out : V → Bool, (μ out).toReal *
          ((Finset.univ.filter fun u ↦ out u = true : Finset V).card : ℝ)) ≤
          (1 + ε) * (optMVC G : ℝ) := by
  have hL1 : 1 ≤ Nat.clog 2 (n + 2) := clog2_add_two_pos n
  have hL_real : (1 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := by exact_mod_cast hL1
  by_cases hn0 : n = 0
  · let P0_det : CongestProtocol 0 ℕ Bool Bool :=
      { init := fun _ _ ↦ false
        send := fun _ _ _ _ ↦ ⟨0, by decide⟩
        recv := fun _ _ s _ ↦ s
        output := fun s ↦ s }
    let P0 : RandCongestProtocol 0 ℕ Bool PUnit Bool := RandPortProtocol.ofDet P0_det
    refine ⟨0, Bool, PUnit, inferInstance, P0, 0, Nat.zero_le _, by push_cast; positivity, ?_⟩
    intro V _ hcard G _ _ N uid _
    classical
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.1 (by omega)
    dsimp only
    rw [RandPortProtocol.eval_ofDet_run, tsum_fintype]
    refine ⟨fun out _ u ↦ hempty.elim u, ?_⟩
    have hsum : (∑ out : V → Bool, ((PMF.pure (P0_det.run N uid 0)) out).toReal *
        ((Finset.univ.filter fun u : V ↦ out u = true).card : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun out _ ↦ ?_
      have hc0 : (Finset.univ.filter fun u : V ↦ out u = true).card = 0 :=
        Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun u _ ↦ hempty.elim u)
      rw [hc0]; simp
    rw [hsum]; positivity
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hsmall : ε ≤ 1 / ((n + 2 : ℕ) : ℝ)
    · set T_ex := 288 * (n * Nat.clog 2 (n + 2) + 1)
      have hT_ex_bound : (T_ex : ℝ) ≤ 2500000 * (Nat.clog 2 (n + 2) : ℝ) / ε ^ 3 := by
        have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ 1 / ε := by
          rw [le_div_iff₀ hε0]
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))).1 hsmall
          linarith
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        have hε3_le : ε ^ 3 ≤ ε := by nlinarith
        have hinv_le : 1 / ε ≤ 1 / ε ^ 3 := by
          rw [div_le_div_iff₀ hε0 (by positivity)]; nlinarith
        have h1 : (T_ex : ℝ) ≤ 288 * (((n + 2 : ℕ) : ℝ) * (Nat.clog 2 (n + 2) : ℝ)) := by
          dsimp only [T_ex]; push_cast; nlinarith
        have h2 : ((n + 2 : ℕ) : ℝ) * (Nat.clog 2 (n + 2) : ℝ) ≤
            (Nat.clog 2 (n + 2) : ℝ) / ε ^ 3 := by
          have := mul_le_mul_of_nonneg_right (hn2_le.trans hinv_le)
            (by positivity : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ))
          linarith [show (1 / ε ^ 3) * (Nat.clog 2 (n + 2) : ℝ) =
            (Nat.clog 2 (n + 2) : ℝ) / ε ^ 3 by ring]
        have h3 : 288 * ((Nat.clog 2 (n + 2) : ℝ) / ε ^ 3) ≤
            2500000 * (Nat.clog 2 (n + 2) : ℝ) / ε ^ 3 := by
          have hpos : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) / ε ^ 3 := by positivity
          have : 288 * ((Nat.clog 2 (n + 2) : ℝ) / ε ^ 3) ≤
              2500000 * ((Nat.clog 2 (n + 2) : ℝ) / ε ^ 3) := by nlinarith
          linarith [show 2500000 * ((Nat.clog 2 (n + 2) : ℝ) / ε ^ 3) =
            2500000 * (Nat.clog 2 (n + 2) : ℝ) / ε ^ 3 by ring]
        linarith
      obtain ⟨B_ex, S_ex, P_ex, hB_ex, hspec_ex⟩ := thm_exact n c_id
      refine ⟨B_ex, S_ex, PUnit, inferInstance, RandPortProtocol.ofDet P_ex, T_ex, hB_ex,
        hT_ex_bound, ?_⟩
      intro V _ hcard G _ hbip N uid huid
      classical
      obtain ⟨T_opt, hT_opt_le, hrun_ex⟩ := hspec_ex hcard G hbip N uid huid
      have hopt_le_n : optMVC G ≤ n := by
        rw [← hcard]
        exact optMVC_le_card_of_isVertexCover (C := Finset.univ)
          (fun u _ _ ↦ Or.inl (Finset.mem_coe.2 (Finset.mem_univ u)))
      have hT_ge : T_opt ≤ T_ex := by
        have hclog : Nat.clog 2 (optMVC G + 2) ≤ Nat.clog 2 (n + 2) :=
          Nat.clog_mono_right 2 (by omega)
        have hmul : optMVC G * Nat.clog 2 (optMVC G + 2) ≤ n * Nat.clog 2 (n + 2) :=
          Nat.mul_le_mul hopt_le_n hclog
        dsimp only [T_ex]; omega
      obtain ⟨hvc, hcard_eq⟩ := hrun_ex T_ex hT_ge
      dsimp only
      rw [RandPortProtocol.eval_ofDet_run, tsum_fintype]
      refine ⟨?_, ?_⟩
      · intro out hout
        rw [PMF.mem_support_pure_iff] at hout
        subst hout; exact hvc
      · rw [Finset.sum_eq_single (P_ex.run N uid T_ex)]
        · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hcard_eq]; nlinarith
        · intro b _ hne; simp [PMF.pure_apply_of_ne _ _ hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hsmall
      exact ⟨diameterApproxBandwidth n c_id, _, _, inferInstance,
        randMVCMainProtocol n c_id ε, randMVCMainRounds n ε,
        le_rfl, randMVCMainRounds_le n hε0 hε1,
        fun hcard G _ hbip N uid huid ↦
          randMVCMain_spec hε0 hn_pos hsmall hcard G hbip N uid huid⟩

end Papers.arxiv_2011_10014
