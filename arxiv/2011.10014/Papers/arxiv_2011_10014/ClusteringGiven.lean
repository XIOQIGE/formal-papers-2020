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

public import Papers.arxiv_2011_10014.ApproxMVCRand
public import Papers.arxiv_2011_10014.ClusteringGivenCore
public import Papers.arxiv_2011_10014.ClusteringGivenDet
public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.Model

import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Split
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 4.1 (Randomized): Parallel Randomized Cluster Simulation and MVC Approximation

Implements the `(c + 1)`-slot TDM black-box randomized cluster simulator (`simClusterRand`) with
exact per-cluster marginal equivalence (`simClusterRand_marginal`) and proves the randomized half
of **Lemma 4.1** (`approxMVC_givenclustering_rand`) as well as the density-free form
`approxMVCGivenClusteringRand_spec_general` used in Theorem 1.2.

## Main definitions

* `Papers.arxiv_2011_10014.simClusterRand`: `(c + 1)`-slot TDM black-box parallel simulator for
  randomized `CONGEST` protocols over `clusterGraph RC cid`.
* `Papers.arxiv_2011_10014.approxMVCGivenClusteringRandProtocol`,
  `approxMVCGivenClusteringRandRounds`: randomized protocol and round count for Lemma 4.1.

## Main results

* `Papers.arxiv_2011_10014.simClusterRand_marginal`: exact per-cluster marginal distribution
  theorem for `simClusterRand`.
* `Papers.arxiv_2011_10014.approxMVCGivenClusteringRand_spec_general`: density-free randomized
  specification yielding `|C| ≤ |X| + (1 + ψ) · optMVC G` w.h.p.
* `Papers.arxiv_2011_10014.approxMVC_givenclustering_rand`: randomized half of **Lemma 4.1
  (`approxMVC:givenclustering`)**.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph
open scoped ENNReal

/-! ### Randomized `(c + 1)`-Slot Black-Box Parallel Cluster Simulator -/

/-- State of the randomized `(c + 1)`-slot TDM parallel cluster simulator. -/
structure SimClusterRandState (B : ℕ) (S R : Type) where
  /-- Prepared cluster metadata at this vertex. -/
  prep : PrepClusterData
  /-- Inner protocol state for each cluster identifier `cid`. -/
  st : ℕ → S
  /-- Randomness sampled at slot `0` of the current virtual round, indexed by `cid`. -/
  curRand : ℕ → Option R
  /-- Incoming message buffer `buf cid p_phys` for the current virtual round. -/
  buf : ℕ → ℕ → Fin (2 ^ B)

/-- Extract the active virtual-round sample for cluster `cid` at slot `slot`. -/
private def simEffRand {B : ℕ} {S R : Type} {K : ℕ} (slot : ℕ)
    (s : SimClusterRandState B S R) (ρ : Fin K → Option R) (cid : ℕ) : Option R :=
  if slot = 0 then
    match s.prep.myCids.idxOf? cid with
    | some i => if hi : i < K then ρ ⟨i, hi⟩ else none
    | none => none
  else s.curRand cid

/-- Lookup the message sent by randomized inner protocol `P` during slot `slot` of virtual round
`r_virt` on physical port `p_val`. -/
private def simRandSendMsg {B : ℕ} {S R : Type}
    (P : RandCongestProtocol B LocalSubgraphInput S R Bool)
    (r_virt : ℕ) (prep : PrepClusterData) (st : ℕ → S) (effR : ℕ → Option R)
    (slot p_val : ℕ) : Fin (2 ^ B) :=
  let cids := prep.edgeCids p_val
  if hslot : slot < cids.length then
    let cid := cids[slot]'hslot
    match effR cid with
    | some r_cid =>
        if hp : p_val < prep.deg then
          match cidPortRank prep cid ⟨p_val, hp⟩ with
          | some q =>
              if hq : q < cidLocalDeg prep cid then
                P.send r_virt (cidLocalDeg prep cid) (st cid) r_cid ⟨q, hq⟩
              else ⟨0, Nat.two_pow_pos B⟩
          | none => ⟨0, Nat.two_pow_pos B⟩
        else ⟨0, Nat.two_pow_pos B⟩
    | none => ⟨0, Nat.two_pow_pos B⟩
  else ⟨0, Nat.two_pow_pos B⟩

private theorem simRandSendMsg_eq {B : ℕ} {S R : Type}
    (P : RandCongestProtocol B LocalSubgraphInput S R Bool)
    {r_virt slot p_val cid q : ℕ} {prep : PrepClusterData} {st : ℕ → S}
    {effR : ℕ → Option R} {r_cid : R}
    (hslot : slot < (prep.edgeCids p_val).length)
    (hget : (prep.edgeCids p_val)[slot]'hslot = cid)
    (heff : effR cid = some r_cid)
    (hp : p_val < prep.deg)
    (hrank : cidPortRank prep cid ⟨p_val, hp⟩ = some q)
    (hq : q < cidLocalDeg prep cid) :
    simRandSendMsg P r_virt prep st effR slot p_val =
      P.send r_virt (cidLocalDeg prep cid) (st cid) r_cid ⟨q, hq⟩ := by
  subst hget
  unfold simRandSendMsg
  rw [dite_eq_left hslot]
  dsimp only
  rw [heff]
  dsimp only
  rw [dite_eq_left hp, hrank]
  dsimp only
  rw [dite_eq_left hq]

/-- Local per-node randomized draw for slot `0` of virtual round `r_virt`: independently samples
`P.sample` for every cluster index `i < min K myCids.length` via `ProbComp.sampleEach`. -/
private noncomputable def simSlotZeroSample {B : ℕ} {S R : Type} (K : ℕ)
    (P : RandCongestProtocol B LocalSubgraphInput S R Bool)
    (r_virt : ℕ) (s : SimClusterRandState B S R) : ProbComp (Fin K → Option R) :=
  ProbComp.sampleEach fun i : Fin K ↦
    if hi : i.val < s.prep.myCids.length then
      let cid := s.prep.myCids[i.val]'hi
      some <$> P.sample r_virt (cidLocalDeg s.prep cid) (s.st cid)
    else pure none

/-- Randomized `(c + 1)`-slot TDM black-box simulator executing ANY `RandCongestProtocol` `P`
independently in parallel across every active cluster graph `clusterGraph RC cid`. -/
noncomputable def simClusterRand (n c B : ℕ) {S R : Type}
    (P : RandCongestProtocol B LocalSubgraphInput S R Bool) :
    RandCongestProtocol B PrepClusterData (SimClusterRandState B S R)
      (Fin (n * (c + 1) + 1) → Option R) Bool where
  init _ prep :=
    { prep := prep
      st := fun cid ↦ P.init (cidLocalDeg prep cid) (cidLocalSubInput prep cid)
      curRand := fun _ ↦ none
      buf := fun _ _ ↦ ⟨0, Nat.two_pow_pos B⟩ }
  sample r _ s :=
    if r % (c + 1) = 0 then simSlotZeroSample (n * (c + 1) + 1) P (r / (c + 1)) s
    else pure (fun _ ↦ none)
  send r _ s ρ p :=
    simRandSendMsg P (r / (c + 1)) s.prep s.st (simEffRand (r % (c + 1)) s ρ) (r % (c + 1)) p.val
  recv r deg s ρ incoming :=
    let slot := r % (c + 1)
    let r_virt := r / (c + 1)
    let effR := simEffRand slot s ρ
    let buf' := simUpdateBuf slot deg s.prep s.buf incoming
    if slot + 1 = c + 1 then
      let st' : ℕ → S := fun cid ↦
        match effR cid with
        | some r_cid =>
            let ports := cidPhysPorts s.prep cid
            P.recv r_virt (cidLocalDeg s.prep cid) (s.st cid) r_cid fun q ↦
              buf' cid (ports[q.val]'q.isLt).val
        | none => s.st cid
      { prep := s.prep, st := st', curRand := fun _ ↦ none,
        buf := fun _ _ ↦ ⟨0, Nat.two_pow_pos B⟩ }
    else
      { prep := s.prep, st := s.st, curRand := effR, buf := buf' }
  output s :=
    s.prep.inX ||
      match s.prep.extCluster with
      | some cid => P.output (s.st cid)
      | none => false

/-- Deterministically execute slots `0 .. k` (`k ≤ c`) of virtual round `r_virt` of
`simClusterRand` given the slot-0 randomness draw `ρ : V → Fin K → Option R`. -/
private noncomputable def simRandSlotsDet {V S R : Type} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) (n c B : ℕ)
    (P : RandCongestProtocol B LocalSubgraphInput S R Bool)
    (r_virt : ℕ) (st : V → SimClusterRandState B S R)
    (ρ : V → Fin (n * (c + 1) + 1) → Option R) : ℕ → (V → SimClusterRandState B S R)
  | 0 => (simClusterRand n c B P).detStep N (r_virt * (c + 1)) st ρ
  | k + 1 =>
      (simClusterRand n c B P).detStep N (r_virt * (c + 1) + (k + 1))
        (simRandSlotsDet N n c B P r_virt st ρ k) (fun _ _ ↦ none)

/-- Unfold `c + 1` physical rounds of `simClusterRand` starting from a deterministic state `st`
into a single slot-0 sample followed by the deterministic macro-step `simRandSlotsDet ... c`. -/
private theorem simClusterRand_macro_step {V S R : Type} [Fintype V] [Finite R]
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    (n c B : ℕ) (P : RandCongestProtocol B LocalSubgraphInput S R Bool)
    (x : V → PrepClusterData) (r_virt : ℕ) :
    ProbComp.eval ((simClusterRand n c B P).states N x ((r_virt + 1) * (c + 1))) =
      (ProbComp.eval ((simClusterRand n c B P).states N x (r_virt * (c + 1)))).bind fun st ↦
        (ProbComp.eval (ProbComp.sampleEach fun u : V ↦
          simSlotZeroSample (n * (c + 1) + 1) P r_virt (st u))).map fun ρ ↦
            simRandSlotsDet N n c B P r_virt st ρ c := by
  -- Prove by induction on `k ≤ c` that `r_virt * (c + 1) + (k + 1)` equals binding `r_virt * (c+1)`
  -- with slot-0 sample mapped by `simRandSlotsDet ... k`.
  have haux : ∀ k ≤ c,
      ProbComp.eval ((simClusterRand n c B P).states N x (r_virt * (c + 1) + (k + 1))) =
        (ProbComp.eval ((simClusterRand n c B P).states N x (r_virt * (c + 1)))).bind fun st ↦
          (ProbComp.eval (ProbComp.sampleEach fun u : V ↦
            simSlotZeroSample (n * (c + 1) + 1) P r_virt (st u))).map fun ρ ↦
              simRandSlotsDet N n c B P r_virt st ρ k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [RandPortProtocol.states_succ, ProbComp.eval_bind]
      congr 1; funext st
      rw [RandPortProtocol.step_eq, ProbComp.eval_bind]
      have hmod0 : (r_virt * (c + 1)) % (c + 1) = 0 := Nat.mul_mod_left r_virt (c + 1)
      have hdiv0 : (r_virt * (c + 1)) / (c + 1) = r_virt :=
        Nat.mul_div_cancel r_virt (Nat.succ_pos c)
      have hsamp : (fun u : V ↦ (simClusterRand n c B P).sample (r_virt * (c + 1))
          (G.degree u) (st u)) =
          (fun u : V ↦ simSlotZeroSample (n * (c + 1) + 1) P r_virt (st u)) := by
        funext u; dsimp only [simClusterRand]; rw [hmod0, hdiv0, ite_eq_left rfl]
      rw [hsamp]
      simp only [ProbComp.eval_pure]
      rw [PMF.map]
      rfl
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc, RandPortProtocol.states_succ, ProbComp.eval_bind, ih (by omega),
        PMF.bind_bind]
      congr 1; funext st
      rw [PMF.bind_map, PMF.map]
      congr 1; funext ρ
      dsimp only [Function.comp_apply]
      rw [RandPortProtocol.step_eq, ProbComp.eval_bind]
      have hmod_ne : (r_virt * (c + 1) + (k + 1)) % (c + 1) ≠ 0 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have hsamp : (fun u : V ↦ (simClusterRand n c B P).sample (r_virt * (c + 1) + (k + 1))
          (G.degree u) (simRandSlotsDet N n c B P r_virt st ρ k u)) =
          (fun _ : V ↦ pure (fun _ ↦ none)) := by
        funext u; dsimp only [simClusterRand]; rw [ite_eq_right hmod_ne]
      rw [hsamp, ProbComp.eval_sampleEach]
      have hpi : (Cslib.Probability.PMF.pi fun _ : V ↦
          ProbComp.eval (pure (fun _ : Fin (n * (c + 1) + 1) ↦ (none : Option R)))) =
          PMF.pure (fun _ _ ↦ none) := by
        ext f
        by_cases hf : f = fun _ _ ↦ none
        · subst hf
          simp only [Cslib.Probability.PMF.pi_apply, ProbComp.eval_pure, PMF.pure_apply_self,
            Finset.prod_const_one]
        · rw [PMF.pure_apply_of_ne _ _ hf, Cslib.Probability.PMF.pi_apply]
          have hex : ∃ u : V, f u ≠ fun _ ↦ none := by
            by_contra hall; push Not at hall; exact hf (funext hall)
          obtain ⟨u, hu⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ u) (by
            rw [ProbComp.eval_pure, PMF.pure_apply_of_ne _ _ hu])
      rw [hpi, PMF.pure_bind, ProbComp.eval_pure]
      rfl
  have heq : (r_virt + 1) * (c + 1) = r_virt * (c + 1) + (c + 1) := by ring
  rw [heq]
  exact haux c le_rfl

/-- Every state in the support of `simClusterRand` preserves `.prep = prep u`. -/
private theorem simClusterRand_prep_support {V S R : Type} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G)
    (n c B : ℕ) (P : RandCongestProtocol B LocalSubgraphInput S R Bool)
    (prep : V → PrepClusterData) (r : ℕ) :
    ∀ st ∈ (ProbComp.eval ((simClusterRand n c B P).states N prep r)).support,
      ∀ u : V, (st u).prep = prep u := by
  induction r with
  | zero =>
    intro st hst u
    rw [RandPortProtocol.states_zero, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hst
    subst hst; rfl
  | succ r ih =>
    intro st hst u
    rw [RandPortProtocol.states_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hst
    obtain ⟨st0, hst0, hstep⟩ := hst
    rw [RandPortProtocol.step_eq, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hstep
    obtain ⟨ρ, _, hdet⟩ := hstep
    rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hdet
    subst hdet
    dsimp only [RandPortProtocol.detStep_eq, simClusterRand]
    split_ifs <;> exact ih st0 hst0 u

/-- Deterministic per-cluster action of one macro-step `simRandSlotsDet ... c` when every vertex
holds `prep` and every vertex `u : ClusterVert RC cid` received `some (ρ_c u)` for cluster `cid`
at slot `0`. -/
private theorem simRandSlotsDet_proj {V S R : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
    {n c_id c d B : ℕ} (hcard : Fintype.card V = n)
    (hB : (n + 2) ^ c_id + 1 ≤ 2 ^ B)
    (RC : RoutableClustering G c d) (hsep : IsHopSeparated G 3 RC.cluster)
    (hcid_lt : ∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id)
    {M : G.Subgraph} (hM : M.IsMatching)
    (uid : V → ℕ) (clOut : V → LocalClusteringOutput)
    (hreal : RealizesRoutableClustering N RC clOut)
    (P : RandCongestProtocol B LocalSubgraphInput S R Bool) (r_virt : ℕ)
    (st : V → SimClusterRandState B S R)
    (hprep_st : ∀ u : V, (st u).prep =
      (prepClusterProtocol B).run N (mkGivenClusteringInput N uid M clOut) 1 u)
    (ρ : V → Fin (n * (c + 1) + 1) → Option R)
    {cid : ℕ} (hcid : cid ∈ activeClusterIds RC)
    (ρ_c : ClusterVert RC cid → R)
    (hρ_c : ∀ u : ClusterVert RC cid,
      simEffRand 0 (st u.1) (ρ u.1) cid = some (ρ_c u)) :
    (fun u : ClusterVert RC cid ↦ (simRandSlotsDet N n c B P r_virt st ρ c u.1).st cid) =
      P.detStep (clusterPortNumbering N RC cid) r_virt (fun u ↦ (st u.1).st cid) ρ_c := by
  let prep := (prepClusterProtocol B).run N (mkGivenClusteringInput N uid M clOut) 1
  obtain ⟨hpart1, hpart2, _, hpart4⟩ :=
    prepCluster_spec N hcard hB RC hsep hcid_lt hM hreal
  have hcid_in : cid ∈ RC.clusterIds := (Finset.mem_filter.1 hcid).1
  -- Inner invariant for slots `0 .. k` (`k < c`): `.prep`, `.st`, `.curRand`, and `buf` filled
  -- for all slots `≤ k`.
  have hbefore_last : ∀ (k : ℕ), k < c →
      (∀ u : V, (simRandSlotsDet N n c B P r_virt st ρ k u).prep = prep u) ∧
      (∀ u : V, (simRandSlotsDet N n c B P r_virt st ρ k u).st = (st u).st) ∧
      (∀ u : V, (simRandSlotsDet N n c B P r_virt st ρ k u).curRand =
        simEffRand 0 (st u) (ρ u)) ∧
      (∀ u : ClusterVert RC cid, ∀ q : Fin ((clusterGraph RC cid).degree u),
        let nb := ((clusterPortNumbering N RC cid).port u).symm q
        let p_phys : Fin (G.degree u.1) := N.port u.1 ⟨nb.1.1, nb.2.1⟩
        let q_rev := (clusterPortNumbering N RC cid).port nb.1
          ⟨u, (clusterGraph RC cid).adj_symm nb.2⟩
        ∀ slot ≤ k, ∀ hlt : slot < ((prep u.1).edgeCids p_phys.val).length,
          ((prep u.1).edgeCids p_phys.val)[slot]'hlt = cid →
          (simRandSlotsDet N n c B P r_virt st ρ k u.1).buf cid p_phys.val =
            P.send r_virt ((clusterGraph RC cid).degree nb.1) ((st nb.1.1).st cid)
              (ρ_c nb.1) q_rev) := by
    intro k
    induction k with
    | zero =>
      intro hc_pos
      have hdiv0 : (r_virt * (c + 1)) / (c + 1) = r_virt :=
        Nat.mul_div_cancel r_virt (Nat.succ_pos c)
      have hmod0 : (r_virt * (c + 1)) % (c + 1) = 0 := Nat.mul_mod_left r_virt (c + 1)
      have hne0 : 0 + 1 ≠ c + 1 := by omega
      have hstep0 : ∀ u : V,
          simRandSlotsDet N n c B P r_virt st ρ 0 u =
          { prep := prep u
            st := (st u).st
            curRand := simEffRand 0 (st u) (ρ u)
            buf := simUpdateBuf 0 (G.degree u) (prep u) (st u).buf fun p ↦
              let w := (N.port u).symm p
              simRandSendMsg P r_virt (prep w.1) (st w.1).st (simEffRand 0 (st w.1) (ρ w.1)) 0
                (N.port w.1 ⟨u, w.2.symm⟩).val } := by
        intro u
        dsimp only [simRandSlotsDet, RandPortProtocol.detStep_eq, simClusterRand]
        rw [hdiv0, hmod0, ite_eq_right hne0, hprep_st u]
        congr 1; funext cid' p'
        rw [simUpdateBuf_eq, simUpdateBuf_eq]
        split_ifs <;> try rfl
        rw [hprep_st _]
      refine ⟨fun u ↦ by rw [hstep0 u], fun u ↦ by rw [hstep0 u], fun u ↦ by rw [hstep0 u], ?_⟩
      intro u q nb p_phys q_rev slot hslot_le hlt hget
      have hs0 : slot = 0 := by omega
      subst hs0
      rw [hstep0 u.1]
      dsimp only
      rw [simUpdateBuf_eq, dite_eq_left p_phys.isLt, dite_eq_left hlt, ite_eq_left hget]
      have hw_eq : ((N.port u.1).symm p_phys).1 = nb.1.1 := by
        simp [p_phys, Equiv.symm_apply_apply]
      let p_rev : Fin (G.degree nb.1.1) := N.port nb.1.1 ⟨u.1, nb.2.1.symm⟩
      have hsub : (N.port u.1).symm p_phys = ⟨nb.1.1, nb.2.1⟩ := Subtype.ext hw_eq
      have hsym_eq :
          simRandSendMsg P r_virt (prep ((N.port u.1).symm p_phys).1)
            (st ((N.port u.1).symm p_phys).1).st
            (simEffRand 0 (st ((N.port u.1).symm p_phys).1) (ρ ((N.port u.1).symm p_phys).1)) 0
            (N.port ((N.port u.1).symm p_phys).1 ⟨u.1, ((N.port u.1).symm p_phys).2.symm⟩).val =
          simRandSendMsg P r_virt (prep nb.1.1) (st nb.1.1).st
            (simEffRand 0 (st nb.1.1) (ρ nb.1.1)) 0 p_rev.val := by
        rw [hsub]
      rw [hsym_eq]
      have hedge_eq : (prep nb.1.1).edgeCids p_rev.val = (prep u.1).edgeCids p_phys.val := by
        have hsym := (hpart2 u.1 p_phys).1
        rw [hsub] at hsym; exact hsym.symm
      have hlt_rev : 0 < ((prep nb.1.1).edgeCids p_rev.val).length := by rwa [hedge_eq]
      have hget_rev : ((prep nb.1.1).edgeCids p_rev.val)[0]'hlt_rev = cid := by
        simpa only [hedge_eq] using hget
      obtain ⟨hdeg_w, _, hport_w⟩ := hpart4 cid hcid_in nb.1
      have hrev_spec := hport_w q_rev
      have hnb_rev : ((clusterPortNumbering N RC cid).port nb.1).symm q_rev =
          ⟨u, (clusterGraph RC cid).adj_symm nb.2⟩ := by
        simp [q_rev, Equiv.symm_apply_apply]
      have hprev_eq : (N.port nb.1.1 ⟨(((clusterPortNumbering N RC cid).port nb.1).symm
          q_rev).1.1, (((clusterPortNumbering N RC cid).port nb.1).symm q_rev).2.1⟩) = p_rev := by
        rw [hnb_rev]
      have hrank_w : cidPortRank (prep nb.1.1) cid
          ⟨p_rev.val, (hpart1 nb.1.1).2.1.symm ▸ p_rev.isLt⟩ = some q_rev.val := by
        have h := hrev_spec.2; simpa only [hprev_eq] using h
      have hp_rev_lt : p_rev.val < (prep nb.1.1).deg := (hpart1 nb.1.1).2.1.symm ▸ p_rev.isLt
      have hqrev_lt : q_rev.val < cidLocalDeg (prep nb.1.1) cid :=
        q_rev.isLt.trans_eq hdeg_w.symm
      rw [simRandSendMsg_eq P hlt_rev hget_rev (hρ_c nb.1) hp_rev_lt hrank_w hqrev_lt]
      exact rand_send_eq_of_deg_eq P r_virt hdeg_w rfl rfl rfl
    | succ k ihk =>
      intro hk_lt_c
      obtain ⟨hp_k, hst_k, hcr_k, hbuf_k⟩ := ihk (by omega)
      have hdiv : (r_virt * (c + 1) + (k + 1)) / (c + 1) = r_virt := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos c), Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : (r_virt * (c + 1) + (k + 1)) % (c + 1) = k + 1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hne_last : (k + 1) + 1 ≠ c + 1 := by omega
      have heff_k1 : ∀ u : V,
          simEffRand (k + 1) (simRandSlotsDet N n c B P r_virt st ρ k u)
            (fun _ : Fin (n * (c + 1) + 1) ↦ none) =
          simEffRand 0 (st u) (ρ u) := fun u ↦ by
        funext cid'
        dsimp only [simEffRand]
        rw [ite_eq_right (Nat.succ_ne_zero k), hcr_k u]
        rfl
      have hstep_k1 : ∀ u : V,
          simRandSlotsDet N n c B P r_virt st ρ (k + 1) u =
          { prep := prep u
            st := (st u).st
            curRand := simEffRand 0 (st u) (ρ u)
            buf := simUpdateBuf (k + 1) (G.degree u) (prep u)
              (simRandSlotsDet N n c B P r_virt st ρ k u).buf fun p ↦
                let w := (N.port u).symm p
                simRandSendMsg P r_virt (prep w.1) (st w.1).st (simEffRand 0 (st w.1) (ρ w.1))
                  (k + 1) (N.port w.1 ⟨u, w.2.symm⟩).val } := by
        intro u
        dsimp only [simRandSlotsDet, RandPortProtocol.detStep_eq, simClusterRand]
        rw [hdiv, hmod, ite_eq_right hne_last, hp_k u, hst_k u, heff_k1 u]
        congr 1; funext cid' p'
        rw [simUpdateBuf_eq, simUpdateBuf_eq]
        split_ifs <;> try rfl
        rw [hp_k _, hst_k _, heff_k1 _]
      refine ⟨fun u ↦ by rw [hstep_k1 u], fun u ↦ by rw [hstep_k1 u], fun u ↦ by rw [hstep_k1 u],
        ?_⟩
      intro u q nb p_phys q_rev slot hslot_le hlt hget
      rw [hstep_k1 u.1]
      dsimp only
      rw [simUpdateBuf_eq, dite_eq_left p_phys.isLt]
      by_cases hsk : slot = k + 1
      · subst hsk
        rw [dite_eq_left hlt, ite_eq_left hget]
        have hw_eq : ((N.port u.1).symm p_phys).1 = nb.1.1 := by
          simp [p_phys, Equiv.symm_apply_apply]
        let p_rev : Fin (G.degree nb.1.1) := N.port nb.1.1 ⟨u.1, nb.2.1.symm⟩
        have hsub : (N.port u.1).symm p_phys = ⟨nb.1.1, nb.2.1⟩ := Subtype.ext hw_eq
        have hsym_eq :
            simRandSendMsg P r_virt (prep ((N.port u.1).symm p_phys).1)
              (st ((N.port u.1).symm p_phys).1).st
              (simEffRand 0 (st ((N.port u.1).symm p_phys).1) (ρ ((N.port u.1).symm p_phys).1))
              (k + 1)
              (N.port ((N.port u.1).symm p_phys).1 ⟨u.1, ((N.port u.1).symm p_phys).2.symm⟩).val =
            simRandSendMsg P r_virt (prep nb.1.1) (st nb.1.1).st
              (simEffRand 0 (st nb.1.1) (ρ nb.1.1)) (k + 1) p_rev.val := by
          rw [hsub]
        rw [hsym_eq]
        have hedge_eq : (prep nb.1.1).edgeCids p_rev.val = (prep u.1).edgeCids p_phys.val := by
          have hsym := (hpart2 u.1 p_phys).1
          rw [hsub] at hsym; exact hsym.symm
        have hlt_rev : k + 1 < ((prep nb.1.1).edgeCids p_rev.val).length := by rwa [hedge_eq]
        have hget_rev : ((prep nb.1.1).edgeCids p_rev.val)[k + 1]'hlt_rev = cid := by
          simpa only [hedge_eq] using hget
        obtain ⟨hdeg_w, _, hport_w⟩ := hpart4 cid hcid_in nb.1
        have hrev_spec := hport_w q_rev
        have hnb_rev : ((clusterPortNumbering N RC cid).port nb.1).symm q_rev =
          ⟨u, (clusterGraph RC cid).adj_symm nb.2⟩ := by
          simp [q_rev, Equiv.symm_apply_apply]
        have hprev_eq : (N.port nb.1.1 ⟨(((clusterPortNumbering N RC cid).port nb.1).symm
            q_rev).1.1, (((clusterPortNumbering N RC cid).port nb.1).symm q_rev).2.1⟩) =
            p_rev := by
          rw [hnb_rev]
        have hrank_w : cidPortRank (prep nb.1.1) cid
            ⟨p_rev.val, (hpart1 nb.1.1).2.1.symm ▸ p_rev.isLt⟩ = some q_rev.val := by
          have h := hrev_spec.2; simpa only [hprev_eq] using h
        have hp_rev_lt : p_rev.val < (prep nb.1.1).deg := (hpart1 nb.1.1).2.1.symm ▸ p_rev.isLt
        have hqrev_lt : q_rev.val < cidLocalDeg (prep nb.1.1) cid :=
          q_rev.isLt.trans_eq hdeg_w.symm
        rw [simRandSendMsg_eq P hlt_rev hget_rev (hρ_c nb.1) hp_rev_lt hrank_w hqrev_lt]
        exact rand_send_eq_of_deg_eq P r_virt hdeg_w rfl rfl rfl
      · have hslot_le_k : slot ≤ k := by omega
        dsimp only
        split_ifs with hk_lt hk_eq
        · exfalso
          have hnd := (hpart2 u.1 p_phys).2.1
          have hidx := (List.Nodup.getElem_inj_iff hnd).1 (hk_eq.trans hget.symm)
          omega
        · exact hbuf_k u q slot hslot_le_k hlt hget
        · exact hbuf_k u q slot hslot_le_k hlt hget
  -- Final slot `c` (handling both `c = 0` and `c = c' + 1` uniformly!).
  funext u
  obtain ⟨hdeg_u, _, hport_u⟩ := hpart4 cid hcid_in u
  -- Helper proving the slot-`c` incoming message from neighbor `nb.1` equals `P.send ...`.
  have hsend_at_c : ∀ (q : Fin ((clusterGraph RC cid).degree u)),
      let nb := ((clusterPortNumbering N RC cid).port u).symm q
      let p_phys : Fin (G.degree u.1) := N.port u.1 ⟨nb.1.1, nb.2.1⟩
      let q_rev := (clusterPortNumbering N RC cid).port nb.1
        ⟨u, (clusterGraph RC cid).adj_symm nb.2⟩
      ∀ (hlt : c < ((prep u.1).edgeCids p_phys.val).length),
        ((prep u.1).edgeCids p_phys.val)[c]'hlt = cid →
        simRandSendMsg P r_virt (prep ((N.port u.1).symm p_phys).1)
          (st ((N.port u.1).symm p_phys).1).st
          (simEffRand 0 (st ((N.port u.1).symm p_phys).1) (ρ ((N.port u.1).symm p_phys).1)) c
          (N.port ((N.port u.1).symm p_phys).1 ⟨u.1, ((N.port u.1).symm p_phys).2.symm⟩).val =
        P.send r_virt ((clusterGraph RC cid).degree nb.1) ((st nb.1.1).st cid)
          (ρ_c nb.1) q_rev := by
    intro q nb p_phys q_rev hlt hget
    have hw_eq : ((N.port u.1).symm p_phys).1 = nb.1.1 := by
      simp [p_phys, Equiv.symm_apply_apply]
    let p_rev : Fin (G.degree nb.1.1) := N.port nb.1.1 ⟨u.1, nb.2.1.symm⟩
    have hsub : (N.port u.1).symm p_phys = ⟨nb.1.1, nb.2.1⟩ := Subtype.ext hw_eq
    have hsym_eq :
        simRandSendMsg P r_virt (prep ((N.port u.1).symm p_phys).1)
          (st ((N.port u.1).symm p_phys).1).st
          (simEffRand 0 (st ((N.port u.1).symm p_phys).1) (ρ ((N.port u.1).symm p_phys).1)) c
          (N.port ((N.port u.1).symm p_phys).1 ⟨u.1, ((N.port u.1).symm p_phys).2.symm⟩).val =
        simRandSendMsg P r_virt (prep nb.1.1) (st nb.1.1).st
          (simEffRand 0 (st nb.1.1) (ρ nb.1.1)) c p_rev.val := by
      rw [hsub]
    rw [hsym_eq]
    have hedge_eq : (prep nb.1.1).edgeCids p_rev.val = (prep u.1).edgeCids p_phys.val := by
      have hsym := (hpart2 u.1 p_phys).1
      rw [hsub] at hsym; exact hsym.symm
    have hlt_rev : c < ((prep nb.1.1).edgeCids p_rev.val).length := by rwa [hedge_eq]
    have hget_rev : ((prep nb.1.1).edgeCids p_rev.val)[c]'hlt_rev = cid := by
      simpa only [hedge_eq] using hget
    obtain ⟨hdeg_w, _, hport_w⟩ := hpart4 cid hcid_in nb.1
    have hrev_spec := hport_w q_rev
    have hnb_rev : ((clusterPortNumbering N RC cid).port nb.1).symm q_rev =
        ⟨u, (clusterGraph RC cid).adj_symm nb.2⟩ := by
      simp [q_rev, Equiv.symm_apply_apply]
    have hprev_eq : (N.port nb.1.1 ⟨(((clusterPortNumbering N RC cid).port nb.1).symm
        q_rev).1.1, (((clusterPortNumbering N RC cid).port nb.1).symm q_rev).2.1⟩) = p_rev := by
      rw [hnb_rev]
    have hrank_w : cidPortRank (prep nb.1.1) cid
        ⟨p_rev.val, (hpart1 nb.1.1).2.1.symm ▸ p_rev.isLt⟩ = some q_rev.val := by
      have h := hrev_spec.2; simpa only [hprev_eq] using h
    have hp_rev_lt : p_rev.val < (prep nb.1.1).deg := (hpart1 nb.1.1).2.1.symm ▸ p_rev.isLt
    have hqrev_lt : q_rev.val < cidLocalDeg (prep nb.1.1) cid := q_rev.isLt.trans_eq hdeg_w.symm
    rw [simRandSendMsg_eq P hlt_rev hget_rev (hρ_c nb.1) hp_rev_lt hrank_w hqrev_lt]
    exact rand_send_eq_of_deg_eq P r_virt hdeg_w rfl rfl rfl
  by_cases hc0 : c = 0
  · have hsim0 : simRandSlotsDet N n c B P r_virt st ρ c u.1 =
        simRandSlotsDet N n c B P r_virt st ρ 0 u.1 :=
      congrFun (congrArg (simRandSlotsDet N n c B P r_virt st ρ) hc0) u.1
    rw [hsim0]
    have hdiv0 : (r_virt * (c + 1)) / (c + 1) = r_virt :=
      Nat.mul_div_cancel r_virt (Nat.succ_pos c)
    have hmod0 : (r_virt * (c + 1)) % (c + 1) = 0 := Nat.mul_mod_left r_virt (c + 1)
    have hlast0 : 0 + 1 = c + 1 := by omega
    dsimp only [simRandSlotsDet, RandPortProtocol.detStep_eq, simClusterRand]
    rw [hdiv0, hmod0, ite_eq_left hlast0]
    dsimp only
    rw [hρ_c u]
    dsimp only
    have hdeg_st : cidLocalDeg (st u.1).prep cid = (clusterGraph RC cid).degree u := by
      rw [hprep_st u.1]; exact hdeg_u
    refine rand_recv_eq_of_deg_eq P r_virt hdeg_st rfl rfl fun q ↦ ?_
    let nb := ((clusterPortNumbering N RC cid).port u).symm q
    let p_phys : Fin (G.degree u.1) := N.port u.1 ⟨nb.1.1, nb.2.1⟩
    obtain ⟨hmem_cid, hrank_u⟩ := hport_u q
    have hport_val :
        ((cidPhysPorts (st u.1).prep cid)[(Fin.cast hdeg_st.symm q).val]'(
          (Fin.cast hdeg_st.symm q).isLt)).val = p_phys.val := by
      have h1 : ∀ (pr : PrepClusterData) (hpr : pr = prep u.1)
          (hd : cidLocalDeg pr cid = (clusterGraph RC cid).degree u),
          ((cidPhysPorts pr cid)[(Fin.cast hd.symm q).val]'((Fin.cast hd.symm q).isLt)).val =
            p_phys.val := by
        rintro _ rfl hd
        rw [cidPortRank_eq_idxOf?] at hrank_u
        obtain ⟨_, hget_p, _⟩ := List.idxOf?_eq_some_iff.1 hrank_u
        simpa only [Fin.val_cast] using congrArg Fin.val hget_p
      exact h1 _ (hprep_st u.1) hdeg_st
    rw [hport_val, hprep_st u.1]
    obtain ⟨slot, hslot_lt, hget_slot⟩ := List.mem_iff_getElem.1 hmem_cid
    have hslot_lt' : slot < ((prep u.1).edgeCids p_phys.val).length := hslot_lt
    have hlen_le : ((prep u.1).edgeCids p_phys.val).length ≤ c + 1 := (hpart2 u.1 p_phys).2.2.1
    have hs0 : slot = 0 := by omega
    have hlt0 : 0 < ((prep u.1).edgeCids p_phys.val).length := hs0 ▸ hslot_lt'
    have hget0 : ((prep u.1).edgeCids p_phys.val)[0]'hlt0 = cid := by
      simpa only [hs0] using hget_slot
    rw [simUpdateBuf_eq, dite_eq_left p_phys.isLt, dite_eq_left hlt0, ite_eq_left hget0, hprep_st _]
    have hsc := hsend_at_c q (by simpa only [hc0] using hlt0) (by simpa only [hc0] using hget0)
    simpa only [hc0] using hsc
  · obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero hc0
    obtain ⟨hp_prev, hst_prev, hcr_prev, hbuf_prev⟩ := hbefore_last c' (by omega)
    have hsim_s : simRandSlotsDet N n c B P r_virt st ρ c u.1 =
        simRandSlotsDet N n c B P r_virt st ρ (c' + 1) u.1 :=
      congrFun (congrArg (simRandSlotsDet N n c B P r_virt st ρ) hc') u.1
    rw [hsim_s]
    have hdiv : (r_virt * (c + 1) + (c' + 1)) / (c + 1) = r_virt := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos c), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (r_virt * (c + 1) + (c' + 1)) % (c + 1) = c := by
      rw [Nat.mul_comm, Nat.mul_add_mod, show c' + 1 = c by omega,
        Nat.mod_eq_of_lt (Nat.lt_succ_self c)]
    have heff_prev : ∀ v : V,
        simEffRand c (simRandSlotsDet N n c B P r_virt st ρ c' v)
          (fun _ : Fin (n * (c + 1) + 1) ↦ none) =
        simEffRand 0 (st v) (ρ v) := fun v ↦ by
      funext cid'
      dsimp only [simEffRand]
      rw [ite_eq_right hc0, hcr_prev v]
      rfl
    dsimp only [simRandSlotsDet, RandPortProtocol.detStep_eq, simClusterRand]
    rw [hdiv, hmod, ite_eq_left rfl]
    dsimp only
    rw [heff_prev u.1, hρ_c u]
    dsimp only
    have hdeg_prev : cidLocalDeg (simRandSlotsDet N n c B P r_virt st ρ c' u.1).prep cid =
        (clusterGraph RC cid).degree u := by
      rw [hp_prev u.1]; exact hdeg_u
    have hst_prev_cid : (simRandSlotsDet N n c B P r_virt st ρ c' u.1).st cid = (st u.1).st cid :=
      congrFun (hst_prev u.1) cid
    refine rand_recv_eq_of_deg_eq P r_virt hdeg_prev hst_prev_cid rfl fun q ↦ ?_
    let nb := ((clusterPortNumbering N RC cid).port u).symm q
    let p_phys : Fin (G.degree u.1) := N.port u.1 ⟨nb.1.1, nb.2.1⟩
    obtain ⟨hmem_cid, hrank_u⟩ := hport_u q
    have hport_val :
        ((cidPhysPorts (simRandSlotsDet N n c B P r_virt st ρ c' u.1).prep cid)[
          (Fin.cast hdeg_prev.symm q).val]'((Fin.cast hdeg_prev.symm q).isLt)).val =
          p_phys.val := by
      have h1 : ∀ (pr : PrepClusterData) (hpr : pr = prep u.1)
          (hd : cidLocalDeg pr cid = (clusterGraph RC cid).degree u),
          ((cidPhysPorts pr cid)[(Fin.cast hd.symm q).val]'((Fin.cast hd.symm q).isLt)).val =
            p_phys.val := by
        rintro _ rfl hd
        rw [cidPortRank_eq_idxOf?] at hrank_u
        obtain ⟨_, hget_p, _⟩ := List.idxOf?_eq_some_iff.1 hrank_u
        simpa only [Fin.val_cast] using congrArg Fin.val hget_p
      exact h1 _ (hp_prev u.1) hdeg_prev
    rw [hport_val, hp_prev u.1]
    obtain ⟨slot, hslot_lt, hget_slot⟩ := List.mem_iff_getElem.1 hmem_cid
    have hslot_lt' : slot < ((prep u.1).edgeCids p_phys.val).length := hslot_lt
    have hlen_le : ((prep u.1).edgeCids p_phys.val).length ≤ c + 1 := (hpart2 u.1 p_phys).2.2.1
    rw [simUpdateBuf_eq, dite_eq_left p_phys.isLt]
    by_cases hsc : slot = c
    · have hlt_c : c < ((prep u.1).edgeCids p_phys.val).length := hsc ▸ hslot_lt'
      have hget_c : ((prep u.1).edgeCids p_phys.val)[c]'hlt_c = cid := by
        simpa only [hsc] using hget_slot
      rw [dite_eq_left hlt_c, ite_eq_left hget_c, hp_prev _, hst_prev _, heff_prev _]
      exact hsend_at_c q hlt_c hget_c
    · have hslot_le : slot ≤ c' := by omega
      dsimp only
      split_ifs with hlt_c heq_c
      · exfalso
        have hnd := (hpart2 u.1 p_phys).2.1
        have hidx := (List.Nodup.getElem_inj_iff hnd).1 (heq_c.trans hget_slot.symm)
        omega
      · exact hbuf_prev u q slot hslot_le hslot_lt' hget_slot
      · exact hbuf_prev u q slot hslot_le hslot_lt' hget_slot

/-- Exact marginal simulation theorem for `simClusterRand`: for EVERY active cluster
`cid ∈ activeClusterIds RC`, projecting the global state distribution of `simClusterRand` at round
`T * (c + 1)` onto `ClusterVert RC cid` equals the EXACT distribution of running `P` independently
on `clusterGraph RC cid` for `T` rounds. -/
theorem simClusterRand_marginal {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
    {n c_id c d B : ℕ} (hcard : Fintype.card V = n)
    (hB : (n + 2) ^ c_id + 1 ≤ 2 ^ B)
    (RC : RoutableClustering G c d) (hsep : IsHopSeparated G 3 RC.cluster)
    (hcid_lt : ∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id)
    {M : G.Subgraph} (hM : M.IsMatching)
    (uid : V → ℕ) (clOut : V → LocalClusteringOutput)
    (hreal : RealizesRoutableClustering N RC clOut)
    {S R : Type} [Finite R]
    (P : RandCongestProtocol B LocalSubgraphInput S R Bool)
    {cid : ℕ} (hcid : cid ∈ activeClusterIds RC) (T : ℕ) :
    let prep := (prepClusterProtocol B).run N (mkGivenClusteringInput N uid M clOut) 1
    let proj : (V → SimClusterRandState B S R) → (ClusterVert RC cid → S) :=
      fun st v ↦ (st v.1).st cid
    (ProbComp.eval ((simClusterRand n c B P).states N prep (T * (c + 1)))).map proj =
      ProbComp.eval (P.states (clusterPortNumbering N RC cid)
        (mkLocalSubgraphInput (clusterPortNumbering N RC cid)
          (fun v ↦ uid v.1) (clusterSubgraph RC cid)) T) := by
  intro prep proj
  obtain ⟨hpart1, hpart2, hpart3, hpart4⟩ :=
    prepCluster_spec N hcard hB RC hsep hcid_lt hM hreal
  have hcid_in : cid ∈ RC.clusterIds := (Finset.mem_filter.1 hcid).1
  set K := n * (c + 1) + 1
  -- For each `v : ClusterVert RC cid`, `cid` sits at a unique index `idx v < K` in `myCids`.
  have hmem_v : ∀ v : ClusterVert RC cid, cid ∈ (prep v.1).myCids :=
    fun v ↦ mem_myCids_of_active N RC hsep (fun u p ↦ (hpart2 u p).2.2.2.1)
      (fun u ↦ (hpart3 u).2.2) hcid v
  let idxOfVert (v : ClusterVert RC cid) : Fin K :=
    ⟨(prep v.1).myCids.idxOf cid,
      lt_of_lt_of_le (List.idxOf_lt_length_of_mem (hmem_v v)) (hpart3 v.1).2.1⟩
  have hidx_lt_len : ∀ v : ClusterVert RC cid,
      (idxOfVert v).val < (prep v.1).myCids.length :=
    fun v ↦ List.idxOf_lt_length_of_mem (hmem_v v)
  have hidx_get : ∀ v : ClusterVert RC cid,
      (prep v.1).myCids[(idxOfVert v).val]'(hidx_lt_len v) = cid :=
    fun v ↦ List.getElem_idxOf (hidx_lt_len v)
  have hidx_opt : ∀ v : ClusterVert RC cid,
      (prep v.1).myCids.idxOf? cid = some (idxOfVert v).val := by
    intro v
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hidx_lt_len v, hidx_get v, fun j hj hget ↦ ?_⟩
    exact absurd ((List.Nodup.getElem_inj_iff (hpart3 v.1).1).1 (hget.trans (hidx_get v).symm))
      (Nat.ne_of_lt hj)
  induction T with
  | zero =>
    rw [Nat.zero_mul, RandPortProtocol.states_zero, RandPortProtocol.states_zero,
      ProbComp.eval_pure, ProbComp.eval_pure]
    have hpmf_pure : ∀ {α β : Type} (a : α) (f : α → β), (PMF.pure a).map f = PMF.pure (f a) :=
      fun a f ↦ by ext b; simp [PMF.pure_apply]
    refine (hpmf_pure _ proj).trans ?_
    congr 1; funext v
    obtain ⟨hdeg_v, hsub_v, _⟩ := hpart4 cid hcid_in v
    exact rand_init_eq_of_deg_eq P hdeg_v hsub_v
  | succ r ih =>
    rw [simClusterRand_macro_step, PMF.map_bind]
    rw [RandPortProtocol.states_succ, ProbComp.eval_bind, ← ih, PMF.bind_map]
    -- Show the two kernels agree on every `st` in the support of `states N prep (r * (c + 1))`.
    have hbind_congr : ∀ {α β : Type} (p : PMF α) (f g : α → PMF β),
        (∀ a ∈ p.support, f a = g a) → p.bind f = p.bind g := by
      intro α β p f g hfg
      ext b
      simp only [PMF.bind_apply]
      refine tsum_congr fun a ↦ ?_
      by_cases ha : a ∈ p.support
      · rw [hfg a ha]
      · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul, zero_mul]
    refine hbind_congr _ _ _ fun st hst_supp ↦ ?_
    have hprep_st : ∀ u : V, (st u).prep = prep u :=
      simClusterRand_prep_support N n c B P prep (r * (c + 1)) st hst_supp
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp, RandPortProtocol.step_eq, ProbComp.eval_bind]
    have hstep_map :
        (ProbComp.eval (ProbComp.sampleEach fun v : ClusterVert RC cid ↦
            P.sample r ((clusterGraph RC cid).degree v) (proj st v))).bind
          (fun ρ_c ↦ ProbComp.eval (pure (P.detStep (clusterPortNumbering N RC cid) r
            (proj st) ρ_c))) =
        (ProbComp.eval (ProbComp.sampleEach fun v : ClusterVert RC cid ↦
            P.sample r ((clusterGraph RC cid).degree v) (proj st v))).map
          (fun ρ_c ↦ P.detStep (clusterPortNumbering N RC cid) r (proj st) ρ_c) := by
      simp only [ProbComp.eval_pure]; rw [PMF.map]; rfl
    rw [hstep_map]
    -- Project the slot-0 product distribution onto active cluster coordinates `(v, idxOfVert v)`.
    let μ_slot := ProbComp.eval (ProbComp.sampleEach fun u : V ↦
      simSlotZeroSample K P r (st u))
    let μ_c := ProbComp.eval (ProbComp.sampleEach fun v : ClusterVert RC cid ↦
      P.sample r ((clusterGraph RC cid).degree v) (proj st v))
    have hproj_dist :
        μ_slot.map (fun ρ (v : ClusterVert RC cid) ↦ ρ v.1 (idxOfVert v)) =
          μ_c.map (fun ρ_c v ↦ some (ρ_c v)) := by
      dsimp only [μ_slot, μ_c]
      rw [ProbComp.eval_sampleEach, ProbComp.eval_sampleEach]
      have hsplit : (Cslib.Probability.PMF.pi fun u : V ↦
          ProbComp.eval (simSlotZeroSample K P r (st u))).map
          (fun ρ (v : ClusterVert RC cid) ↦ ρ v.1) =
          Cslib.Probability.PMF.pi fun v : ClusterVert RC cid ↦
            ProbComp.eval (simSlotZeroSample K P r (st v.1)) :=
        Cslib.Probability.PMF.pi_map_comp_injective _ Subtype.val_injective
      have hcomp :
          (fun ρ (v : ClusterVert RC cid) ↦ ρ v.1 (idxOfVert v)) =
          (fun (f : ClusterVert RC cid → Fin K → Option R) (v : ClusterVert RC cid) ↦
            f v (idxOfVert v)) ∘
          (fun (ρ : V → Fin K → Option R) (v : ClusterVert RC cid) ↦ ρ v.1) := rfl
      rw [hcomp, ← PMF.map_comp, hsplit]
      have hpi_lhs := Cslib.Probability.PMF.pi_map
        (fun v : ClusterVert RC cid ↦ ProbComp.eval (simSlotZeroSample K P r (st v.1)))
        (fun (v : ClusterVert RC cid) (f : Fin K → Option R) ↦ f (idxOfVert v))
      have hpi_rhs := Cslib.Probability.PMF.pi_map
        (fun v : ClusterVert RC cid ↦
          ProbComp.eval (P.sample r ((clusterGraph RC cid).degree v) (proj st v)))
        (fun (_ : ClusterVert RC cid) (a : R) ↦ some a)
      rw [← hpi_lhs, ← hpi_rhs]
      congr 1; funext v
      dsimp only [simSlotZeroSample]
      rw [ProbComp.eval_sampleEach, Cslib.Probability.PMF.pi_map_eval]
      have hlt_v : (idxOfVert v).val < (st v.1).prep.myCids.length := by
        rw [hprep_st v.1]; exact hidx_lt_len v
      rw [dite_eq_left hlt_v]
      have hget_v : (st v.1).prep.myCids[(idxOfVert v).val]'hlt_v = cid := by
        have h := hidx_get v; simpa only [hprep_st v.1] using h
      simp only [hget_v, ProbComp.eval_map]
      congr 1
      obtain ⟨hdeg_v, _, _⟩ := hpart4 cid hcid_in v
      have hdeg_st : cidLocalDeg (st v.1).prep cid = (clusterGraph RC cid).degree v := by
        rw [hprep_st v.1]; exact hdeg_v
      exact congrArg ProbComp.eval (rand_sample_eq_of_deg_eq P r hdeg_st rfl)
    -- Every `ρ ∈ μ_slot.support` has `ρ v.1 (idxOfVert v) = some _` for all `v`, and on such `ρ`
    -- `proj (simRandSlotsDet ... ρ c)` depends ONLY on `fun v ↦ ρ v.1 (idxOfVert v)`.
    have hmap_eq :
        μ_slot.map (proj ∘ fun ρ ↦ simRandSlotsDet N n c B P r st ρ c) =
        (μ_c.map (fun ρ_c v ↦ some (ρ_c v))).map fun (opt : ClusterVert RC cid → Option R) ↦
          if h : ∀ v, (opt v).isSome then
            P.detStep (clusterPortNumbering N RC cid) r (proj st)
              (fun v ↦ (opt v).get (h v))
          else proj st := by
      rw [← hproj_dist, PMF.map_comp]
      -- Agree on every `ρ ∈ μ_slot.support`.
      have hmap_congr : ∀ {α β : Type} (p : PMF α) (f g : α → β),
          (∀ a ∈ p.support, f a = g a) → p.map f = p.map g := by
        intro α β p f g hfg
        rw [PMF.map, PMF.map]
        exact hbind_congr p _ _ fun a ha ↦ by
          dsimp only [Function.comp_apply]; rw [hfg a ha]
      refine hmap_congr μ_slot _ _ fun ρ hρ_supp ↦ ?_
      have hisSome : ∀ v : ClusterVert RC cid, (ρ v.1 (idxOfVert v)).isSome = true := by
        intro v
        have hmem_pi : (fun v' : ClusterVert RC cid ↦ ρ v'.1 (idxOfVert v')) ∈
            (μ_slot.map (fun ρ (v' : ClusterVert RC cid) ↦ ρ v'.1 (idxOfVert v'))).support :=
          (PMF.mem_support_map_iff _ _ _).2 ⟨ρ, hρ_supp, rfl⟩
        rw [hproj_dist, PMF.mem_support_map_iff] at hmem_pi
        obtain ⟨ρ_c, _, hEq⟩ := hmem_pi
        have hv := congrFun hEq v
        rw [← hv]; rfl
      dsimp only [Function.comp_apply]
      rw [dite_eq_left hisSome]
      refine simRandSlotsDet_proj N hcard hB RC hsep hcid_lt hM uid clOut hreal P r st
        hprep_st ρ hcid (fun v ↦ (ρ v.1 (idxOfVert v)).get (hisSome v)) fun v ↦ ?_
      dsimp only [simEffRand]
      rw [ite_eq_left rfl, hprep_st v.1, hidx_opt v]
      dsimp only
      rw [dite_eq_left (idxOfVert v).isLt]
      exact (Option.some_get (hisSome v)).symm
    rw [hmap_eq, PMF.map_comp]
    congr 1; funext ρ_c
    dsimp only [Function.comp_apply]
    have hsome : ∀ v : ClusterVert RC cid, (some (ρ_c v)).isSome = true := fun _ ↦ rfl
    rw [dite_eq_left hsome]
    rfl

/-! ### Randomized Half of Lemma 4.1 (`approxMVC:givenclustering`) & Density-Free Form -/

/-- Randomized `CONGEST` protocol for Lemma 4.1 (`approxMVC:givenclustering`) and Theorem 1.2. -/
noncomputable def approxMVCGivenClusteringRandProtocol (n c_id c_conf c d : ℕ) (ψ : ℝ) :=
  let B := diameterApproxBandwidth n c_id
  (RandPortProtocol.ofDet (prepClusterProtocol B)).seq 1
    (simClusterRand n c B (approxMVCRandProtocol n c_id (c_conf + 1) (2 * (d + 1)) ψ))

/-- Exact round count of `approxMVCGivenClusteringRandProtocol`. -/
noncomputable abbrev approxMVCGivenClusteringRandRounds (n c_conf c d : ℕ) (ψ : ℝ) : ℕ :=
  1 + approxMVCRandRounds n (c_conf + 1) (2 * (d + 1)) ψ * (c + 1)

/-- Round-complexity upper bound for `approxMVCGivenClusteringRandProtocol`. -/
theorem approxMVCGivenClusteringRandRounds_le (n c_conf c d : ℕ) {ψ : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hψ0 : 0 < ψ) (hψ1 : ψ ≤ 1) :
    (approxMVCGivenClusteringRandRounds n c_conf c d ψ : ℝ) ≤
      (c : ℝ) * (40 * (d : ℝ) +
        18024 * ((c_conf + 7 : ℕ) : ℝ) * (Nat.clog 2 (n + 2) : ℝ) / ψ ^ 3) := by
  set L := Nat.clog 2 (n + 2)
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hpow : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hpow; omega
  have hCL : (1 : ℝ) ≤ ((c_conf + 7 : ℕ) : ℝ) * (L : ℝ) / ψ ^ 3 := by
    have hnum : (1 : ℝ) ≤ ((c_conf + 7 : ℕ) : ℝ) * (L : ℝ) := by
      have : 1 ≤ (c_conf + 7) * L := Nat.mul_pos (by omega) hL1
      exact_mod_cast this
    have hden : ψ ^ 3 ≤ 1 := by
      have h2 : ψ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    rw [le_div_iff₀ (pow_pos hψ0 3)]
    linarith
  have hinner := approxMVCRandRounds_le n (c_conf + 1) (2 * (d + 1)) hψ0 hψ1
  have hc1 : (c + 1 : ℝ) ≤ 2 * (c : ℝ) := by
    have : c + 1 ≤ 2 * c := by omega
    exact_mod_cast this
  have h1c : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcast : (approxMVCGivenClusteringRandRounds n c_conf c d ψ : ℝ) =
      1 + (approxMVCRandRounds n (c_conf + 1) (2 * (d + 1)) ψ : ℝ) * ((c : ℝ) + 1) := by
    dsimp only [approxMVCGivenClusteringRandRounds]
    push_cast; rfl
  rw [hcast]
  have hinner' : (approxMVCRandRounds n (c_conf + 1) (2 * (d + 1)) ψ : ℝ) ≤
      10 * (d : ℝ) + 10 + 9000 * ((c_conf + 7 : ℕ) : ℝ) * (L : ℝ) / ψ ^ 3 := by
    have h2d : ((2 * (d + 1) : ℕ) : ℝ) = 2 * (d : ℝ) + 2 := by push_cast; ring
    have hc7 : ((c_conf + 1 + 6 : ℕ) : ℝ) = ((c_conf + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [h2d, hc7] at hinner
    linarith
  calc 1 + (approxMVCRandRounds n (c_conf + 1) (2 * (d + 1)) ψ : ℝ) * ((c : ℝ) + 1)
      ≤ (c : ℝ) + (10 * (d : ℝ) + 10 +
          9000 * ((c_conf + 7 : ℕ) : ℝ) * (L : ℝ) / ψ ^ 3) * (2 * (c : ℝ)) := by
        have hm := mul_le_mul hinner' hc1 (by positivity) (by positivity)
        linarith
    _ = (c : ℝ) * (20 * (d : ℝ) + 21 +
          18000 * ((c_conf + 7 : ℕ) : ℝ) * (L : ℝ) / ψ ^ 3) := by ring
    _ ≤ (c : ℝ) * (40 * (d : ℝ) +
          18024 * ((c_conf + 7 : ℕ) : ℝ) * (L : ℝ) / ψ ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg c)
        have hsplit : 18024 * ((c_conf + 7 : ℕ) : ℝ) * (L : ℝ) / ψ ^ 3 =
            18000 * ((c_conf + 7 : ℕ) : ℝ) * (L : ℝ) / ψ ^ 3 +
              24 * (((c_conf + 7 : ℕ) : ℝ) * (L : ℝ) / ψ ^ 3) := by ring
        linarith

/-- Density-free randomized specification of `approxMVCGivenClusteringRandProtocol`:
ALWAYS outputs a valid vertex cover of `G` (probability 1), and with failure probability at most
`((n + 2) ^ c_conf)⁻¹` outputs a cover `C` satisfying
`|C| ≤ |outsideMatchedVerts M RC.cluster| + (1 + ψ) * optMVC G`.

Used both to prove Lemma 4.1 (`approxMVC_givenclustering_rand`) and to compose with the random
in-expectation-dense clustering of Lemma 4.2 in Theorem 1.2 (`thm_randomized`). -/
theorem approxMVCGivenClusteringRand_spec_general {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
    {n c_id c_conf c d : ℕ} {ψ : ℝ} (hψ0 : 0 < ψ)
    (hcard : Fintype.card V = n) (hbip : G.IsBipartite)
    {uid : V → ℕ} (huid : ValidIDs c_id uid)
    {M : G.Subgraph} (hM : IsMaximalMatching G M)
    (RC : RoutableClustering G c d)
    (hsep : IsHopSeparated G 3 RC.cluster)
    (hcid_lt : ∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id)
    (clOut : V → LocalClusteringOutput)
    (hreal : RealizesRoutableClustering N RC clOut) :
    let μ := ProbComp.eval
      ((approxMVCGivenClusteringRandProtocol n c_id c_conf c d ψ).run N
        (mkGivenClusteringInput N uid M clOut)
        (approxMVCGivenClusteringRandRounds n c_conf c d ψ))
    (∀ out ∈ μ.support,
      G.IsVertexCover ((Finset.univ.filter fun u ↦ out u = true : Finset V) : Set V)) ∧
    μ.toOuterMeasure
      {out | ¬ ((Finset.univ.filter fun u ↦ out u = true : Finset V).card : ℝ) ≤
        ((outsideMatchedVerts M RC.cluster).card : ℝ) + (1 + ψ) * (optMVC G : ℝ)} ≤
      ((n + 2 : ℝ≥0∞) ^ c_conf)⁻¹ := by
  classical
  set B := diameterApproxBandwidth n c_id
  set P_inner := approxMVCRandProtocol n c_id (c_conf + 1) (2 * (d + 1)) ψ
  set T_inner := approxMVCRandRounds n (c_conf + 1) (2 * (d + 1)) ψ
  set prep := (prepClusterProtocol B).run N (mkGivenClusteringInput N uid M clOut) 1
  have hB : (n + 2) ^ c_id + 1 ≤ 2 ^ B := diameterApproxBandwidth_fits_cid n c_id
  obtain ⟨hpart1, _, _, _⟩ := prepCluster_spec N hcard hB RC hsep hcid_lt hM.1 hreal
  set μ_st := ProbComp.eval ((simClusterRand n c B P_inner).states N prep (T_inner * (c + 1)))
  have hμ_eq :
      ProbComp.eval
        ((approxMVCGivenClusteringRandProtocol n c_id c_conf c d ψ).run N
          (mkGivenClusteringInput N uid M clOut)
          (approxMVCGivenClusteringRandRounds n c_conf c d ψ)) =
      μ_st.map (fun st u ↦ (simClusterRand n c B P_inner).output (st u)) := by
    dsimp only [approxMVCGivenClusteringRandProtocol, approxMVCGivenClusteringRandRounds]
    rw [RandPortProtocol.eval_seq_run, RandPortProtocol.eval_ofDet_run, PMF.pure_bind,
      RandPortProtocol.run_eq, ProbComp.eval_map]
  rw [hμ_eq]
  -- Per-cluster specification from `approxMVC_rand_of_le` + `simClusterRand_marginal`.
  have hclust_out : ∀ cid ∈ activeClusterIds RC,
      let projOut : (V → SimClusterRandState B _ _) → (ClusterVert RC cid → Bool) :=
        fun st v ↦ P_inner.output ((st v.1).st cid)
      (∀ out_c ∈ (μ_st.map projOut).support,
        let C_c : Finset (ClusterVert RC cid) := Finset.univ.filter fun u ↦ out_c u = true
        (clusterSubgraph RC cid).spanningCoe.IsVertexCover (C_c : Set _) ∧
          ∀ u ∈ C_c, u ∈ (clusterSubgraph RC cid).verts) ∧
      (μ_st.map projOut).toOuterMeasure
        {out_c | ¬ IsApproxMVC (clusterSubgraph RC cid).spanningCoe (1 + ψ)
          (Finset.univ.filter fun u ↦ out_c u = true)} ≤
        ((n + 2 : ℝ≥0∞) ^ (c_conf + 1))⁻¹ := by
    intro cid hcid projOut
    have hm := simClusterRand_marginal N hcard hB RC hsep hcid_lt hM.1 uid clOut hreal
      P_inner hcid T_inner
    have hmap_out : μ_st.map projOut =
        ProbComp.eval (P_inner.run (clusterPortNumbering N RC cid)
          (mkLocalSubgraphInput (clusterPortNumbering N RC cid)
            (fun v ↦ uid v.1) (clusterSubgraph RC cid)) T_inner) := by
      have hcomp : projOut = (fun st_c v ↦ P_inner.output (st_c v)) ∘
          (fun st v ↦ (st v.1).st cid) := rfl
      rw [hcomp, ← PMF.map_comp, hm, RandPortProtocol.run_eq, ProbComp.eval_map]
    rw [hmap_out]
    have hcard_c : Fintype.card (ClusterVert RC cid) ≤ n :=
      (card_clusterVert_le RC cid).trans (le_of_eq hcard)
    have hconn_c : (clusterGraph RC cid).Connected := clusterGraph_connected RC hcid
    have hdiam_c : (clusterGraph RC cid).diam ≤ 2 * (d + 1) := clusterGraph_diam_le RC hcid
    have hbip_c : (clusterGraph RC cid).IsBipartite := clusterGraph_isBipartite RC cid hbip
    have hinj_c : Function.Injective (fun v : ClusterVert RC cid ↦ uid v.1) :=
      huid.1.comp Subtype.val_injective
    have hlt_c : ∀ v : ClusterVert RC cid, uid v.1 < (n + 2) ^ c_id := fun v ↦ by
      simpa only [← hcard] using huid.2 v.1
    exact approxMVC_rand_of_le (clusterPortNumbering N RC cid) hψ0 hcard_c hconn_c hdiam_c hbip_c
      hinj_c hlt_c (clusterSubgraph RC cid)
  -- Express `output (st u)` via `givenClustering_cover_spec` for every `st ∈ μ_st.support`.
  have hst_out_eq : ∀ st ∈ μ_st.support, ∀ u : V,
      (simClusterRand n c B P_inner).output (st u) =
      (decide (u ∈ outsideMatchedVerts M RC.cluster) ||
        match extClusterOf G RC.cluster u with
        | some cid =>
            if _ : u ∈ extClusterSet G RC.cluster cid then
              P_inner.output ((st u).st cid)
            else false
        | none => false) := by
    intro st hst u
    have hpu := simClusterRand_prep_support N n c B P_inner prep (T_inner * (c + 1)) st hst u
    dsimp only [simClusterRand]
    rw [hpu, (hpart1 u).2.2.1, (hpart1 u).2.2.2]
    congr 1
    cases hext : extClusterOf G RC.cluster u with
    | none => rfl
    | some cid =>
      have hu_ext : u ∈ extClusterSet G RC.cluster cid := (extClusterOf_eq_some_iff hsep).1 hext
      dsimp only; rw [dite_eq_left hu_ext]
  have hst_vc : ∀ st ∈ μ_st.support,
      ∀ cid ∈ activeClusterIds RC,
        let C_c : Finset (ClusterVert RC cid) :=
          Finset.univ.filter fun v ↦ P_inner.output ((st v.1).st cid) = true
        (clusterSubgraph RC cid).spanningCoe.IsVertexCover (C_c : Set _) ∧
          ∀ v ∈ C_c, v ∈ (clusterSubgraph RC cid).verts := by
    intro st hst cid hcid
    have hmem : (fun v : ClusterVert RC cid ↦ P_inner.output ((st v.1).st cid)) ∈
        (μ_st.map fun st' (v : ClusterVert RC cid) ↦ P_inner.output ((st' v.1).st cid)).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨st, hst, rfl⟩
    exact (hclust_out cid hcid).1 _ hmem
  constructor
  · -- Part 1: Probability-1 vertex cover validity.
    intro out hout
    rw [PMF.mem_support_map_iff] at hout
    obtain ⟨st, hst, rfl⟩ := hout
    have hcomb := givenClustering_cover_spec RC hsep hM
      (fun cid v ↦ P_inner.output ((st v.1).st cid)) (hst_vc st hst)
    have hC_eq :
        (Finset.univ.filter fun u : V ↦
          (simClusterRand n c B P_inner).output (st u) = true) =
        (Finset.univ.filter fun u : V ↦
          (decide (u ∈ outsideMatchedVerts M RC.cluster) ||
            match extClusterOf G RC.cluster u with
            | some cid =>
                if h : u ∈ extClusterSet G RC.cluster cid then
                  P_inner.output ((st (⟨u, Or.inr h⟩ : ClusterVert RC cid).1).st cid)
                else false
            | none => false) = true) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hst_out_eq st hst u]
    rw [hC_eq]
    exact hcomb.1
  · -- Part 2: Union bound over `cid ∈ activeClusterIds RC` (cardinality `≤ n`).
    let badCluster (cid : ℕ) :=
      {st : V → SimClusterRandState B _
          ((PUnit ⊕ (PUnit ⊕ Bool × Fin (n + 1)) ⊕ PUnit) ⊕ PUnit) |
        ¬ IsApproxMVC (clusterSubgraph RC cid).spanningCoe (1 + ψ)
          (Finset.univ.filter fun v : ClusterVert RC cid ↦
            P_inner.output ((st v.1).st cid) = true)}
    let badGlobal : Set (V → Bool) :=
      {out | ¬ ((Finset.univ.filter fun u ↦ out u = true : Finset V).card : ℝ) ≤
        ((outsideMatchedVerts M RC.cluster).card : ℝ) + (1 + ψ) * (optMVC G : ℝ)}
    have hsub :
        ((fun st u ↦ (simClusterRand n c B P_inner).output (st u)) ⁻¹' badGlobal) ∩
          μ_st.support ⊆
        ⋃ cid ∈ activeClusterIds RC, badCluster cid := by
      rintro st ⟨hbad, hst⟩
      by_contra hnone
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnone
      have hall : ∀ cid ∈ activeClusterIds RC,
          IsApproxMVC (clusterSubgraph RC cid).spanningCoe (1 + ψ)
            (Finset.univ.filter fun v : ClusterVert RC cid ↦
              P_inner.output ((st v.1).st cid) = true) := fun cid hcid ↦
        by_contra fun hnot ↦ hnone cid hcid hnot
      have hcomb := givenClustering_cover_spec RC hsep hM
        (fun cid v ↦ P_inner.output ((st v.1).st cid)) (hst_vc st hst)
      have hbound := hcomb.2 (le_of_lt hψ0) hall
      have hC_eq :
          (Finset.univ.filter fun u : V ↦
            (simClusterRand n c B P_inner).output (st u) = true) =
          (Finset.univ.filter fun u : V ↦
            (decide (u ∈ outsideMatchedVerts M RC.cluster) ||
              match extClusterOf G RC.cluster u with
              | some cid =>
                  if h : u ∈ extClusterSet G RC.cluster cid then
                    P_inner.output ((st (⟨u, Or.inr h⟩ : ClusterVert RC cid).1).st cid)
                  else false
              | none => false) = true) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hst_out_eq st hst u]
      have hcard_eq :
          (Finset.univ.filter fun u : V ↦
            (simClusterRand n c B P_inner).output (st u) = true).card =
          (Finset.univ.filter fun u : V ↦
            (decide (u ∈ outsideMatchedVerts M RC.cluster) ||
              match extClusterOf G RC.cluster u with
              | some cid =>
                  if h : u ∈ extClusterSet G RC.cluster cid then
                    P_inner.output ((st (⟨u, Or.inr h⟩ : ClusterVert RC cid).1).st cid)
                  else false
              | none => false) = true).card := congrArg Finset.card hC_eq
      apply hbad
      change ((Finset.univ.filter fun u : V ↦
          (simClusterRand n c B P_inner).output (st u) = true).card : ℝ) ≤ _
      rw [hcard_eq]
      exact hbound
    have hprob_inter :
        (μ_st.map (fun st u ↦ (simClusterRand n c B P_inner).output (st u))).toOuterMeasure
          badGlobal ≤
        μ_st.toOuterMeasure (⋃ cid ∈ activeClusterIds RC, badCluster cid) := by
      rw [PMF.toOuterMeasure_map_apply]
      calc μ_st.toOuterMeasure ((fun st u ↦ (simClusterRand n c B P_inner).output (st u)) ⁻¹'
              badGlobal)
          = μ_st.toOuterMeasure
              (((fun st u ↦ (simClusterRand n c B P_inner).output (st u)) ⁻¹' badGlobal) ∩
                μ_st.support) := by
            rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
            refine tsum_congr fun st ↦ ?_
            by_cases hst : st ∈ μ_st.support
            · simp only [Set.indicator_apply, Set.mem_inter_iff, hst, and_true]
            · rw [Set.indicator_apply, Set.indicator_apply, (PMF.apply_eq_zero_iff μ_st st).2 hst]
              split_ifs <;> rfl
        _ ≤ μ_st.toOuterMeasure (⋃ cid ∈ activeClusterIds RC, badCluster cid) :=
            MeasureTheory.OuterMeasure.mono _ hsub
    have hunion :
        μ_st.toOuterMeasure (⋃ cid ∈ activeClusterIds RC, badCluster cid) ≤
        ∑ cid ∈ activeClusterIds RC, μ_st.toOuterMeasure (badCluster cid) := by
      have hbi : (⋃ cid ∈ activeClusterIds RC, badCluster cid) =
          ⋃ cid : {cid // cid ∈ activeClusterIds RC}, badCluster cid.1 := by
        ext st; simp
      rw [hbi]
      calc μ_st.toOuterMeasure (⋃ cid : {cid // cid ∈ activeClusterIds RC}, badCluster cid.1)
          ≤ ∑' cid : {cid // cid ∈ activeClusterIds RC}, μ_st.toOuterMeasure (badCluster cid.1) :=
            MeasureTheory.measure_iUnion_le _
        _ = ∑ cid : {cid // cid ∈ activeClusterIds RC}, μ_st.toOuterMeasure (badCluster cid.1) :=
            tsum_fintype _
        _ = ∑ cid ∈ activeClusterIds RC, μ_st.toOuterMeasure (badCluster cid) :=
            Finset.sum_attach (activeClusterIds RC) (fun cid ↦ μ_st.toOuterMeasure (badCluster cid))
    have hterm : ∀ cid ∈ activeClusterIds RC,
        μ_st.toOuterMeasure (badCluster cid) ≤ ((n + 2 : ℝ≥0∞) ^ (c_conf + 1))⁻¹ := by
      intro cid hcid
      have h := (hclust_out cid hcid).2
      rwa [PMF.toOuterMeasure_map_apply] at h
    have hcard_act : ((activeClusterIds RC).card : ℝ≥0∞) ≤ (n + 2 : ℝ≥0∞) := by
      have h1 : (activeClusterIds RC).card ≤ n :=
        (card_activeClusterIds_le RC).trans (le_of_eq hcard)
      exact_mod_cast (h1.trans (by omega : n ≤ n + 2))
    calc (μ_st.map (fun st u ↦ (simClusterRand n c B P_inner).output (st u))).toOuterMeasure
            badGlobal
        ≤ ∑ cid ∈ activeClusterIds RC, μ_st.toOuterMeasure (badCluster cid) :=
          hprob_inter.trans hunion
      _ ≤ ∑ _cid ∈ activeClusterIds RC, ((n + 2 : ℝ≥0∞) ^ (c_conf + 1))⁻¹ :=
          Finset.sum_le_sum hterm
      _ = ((activeClusterIds RC).card : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ (c_conf + 1))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n + 2 : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ (c_conf + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right hcard_act zero_le
      _ = (n + 2 : ℝ≥0∞) * (((n + 2 : ℝ≥0∞) ^ c_conf)⁻¹ * (n + 2 : ℝ≥0∞)⁻¹) := by
          rw [pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero c_conf (by positivity)))
            (Or.inl (ENNReal.pow_ne_top
              (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.ofNat_ne_top⟩)))]
      _ = ((n + 2 : ℝ≥0∞) ^ c_conf)⁻¹ * ((n + 2 : ℝ≥0∞) * (n + 2 : ℝ≥0∞)⁻¹) := by ring
      _ = ((n + 2 : ℝ≥0∞) ^ c_conf)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (by positivity)
            (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.ofNat_ne_top⟩), mul_one]

/-- **Lemma 4.1 (`approxMVC:givenclustering`, randomized half)** (Faour–Kuhn 2020):
Given a maximal matching `M` of a bipartite `n`-node graph `G` and a `(1 - η)`-dense, `3`-hop
separated, `(c, d)`-routable clustering (`c, d > 0`) with respect to the `{0, 1}`-indicator weights
of `M`, for any `ψ ∈ (0, 1]` and confidence exponent `c_conf : ℕ`, there is a randomized
`O(log n)`-bit `CONGEST` protocol running in `O(c · (d + (c_conf + 7) · log n / ψ³))` rounds that
ALWAYS outputs a valid vertex cover of `G` (probability-1 validity) and achieves a
`(1 + 2η + ψ)`-approximate minimum vertex cover with failure probability at most
`((n + 2) ^ c_conf)⁻¹`. -/
theorem approxMVC_givenclustering_rand (n c_id c_conf c d : ℕ) (hc : 0 < c) (hd : 0 < d)
    (η ψ : ℝ) (hη0 : 0 < η) (_hη1 : η ≤ 1) (hψ0 : 0 < ψ) (hψ1 : ψ ≤ 1) :
    ∃ (B : ℕ) (S R : Type) (_ : Finite R)
      (P : RandCongestProtocol B GivenClusteringInput S R Bool) (T : ℕ),
      B ≤ (c_id + 4) * Nat.clog 2 (n + 2) ∧
      (T : ℝ) ≤ (c : ℝ) * (40 * (d : ℝ) +
        18024 * ((c_conf + 7 : ℕ) : ℝ) * (Nat.clog 2 (n + 2) : ℝ) / ψ ^ 3) ∧
      ∀ {V : Type} [Fintype V] (_hcard : Fintype.card V = n)
        (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
        (_hbip : G.IsBipartite) (uid : V → ℕ) (_huid : ValidIDs c_id uid)
        (M : G.Subgraph) (_hM : IsMaximalMatching G M)
        (RC : RoutableClustering G c d)
        (_hdense : IsLambdaDense G (matchingEdgeWeight M) (1 - η) RC.cluster)
        (_hsep : IsHopSeparated G 3 RC.cluster)
        (_hcid_lt : ∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id)
        (clOut : V → LocalClusteringOutput)
        (_hreal : RealizesRoutableClustering N RC clOut),
        let μ := ProbComp.eval (P.run N (mkGivenClusteringInput N uid M clOut) T)
        (∀ out ∈ μ.support,
          G.IsVertexCover ((Finset.univ.filter fun u ↦ out u = true : Finset V) : Set V)) ∧
        μ.toOuterMeasure
          {out | ¬ IsApproxMVC G (1 + 2 * η + ψ)
            (Finset.univ.filter fun u ↦ out u = true)} ≤
          ((n + 2 : ℝ≥0∞) ^ c_conf)⁻¹ := by
  refine ⟨diameterApproxBandwidth n c_id, _, _, inferInstance,
    approxMVCGivenClusteringRandProtocol n c_id c_conf c d ψ,
    approxMVCGivenClusteringRandRounds n c_conf c d ψ, le_rfl,
    approxMVCGivenClusteringRandRounds_le n c_conf c d hc hd hψ0 hψ1, ?_⟩
  intro V _ hcard G _ _ N hbip uid huid M hM RC hdense hsep hcid_lt clOut hreal
  classical
  have hgen := approxMVCGivenClusteringRand_spec_general N (c_conf := c_conf) hψ0 hcard hbip huid
    hM RC hsep hcid_lt clOut hreal
  refine ⟨hgen.1, ?_⟩
  set μ := ProbComp.eval
    ((approxMVCGivenClusteringRandProtocol n c_id c_conf c d ψ).run N
      (mkGivenClusteringInput N uid M clOut)
      (approxMVCGivenClusteringRandRounds n c_conf c d ψ))
  have hX := outsideMatched_card_le hM.1 (le_of_lt hη0) hdense
  have hsub :
      {out : V → Bool | ¬ IsApproxMVC G (1 + 2 * η + ψ)
        (Finset.univ.filter fun u ↦ out u = true)} ∩ μ.support ⊆
      {out : V → Bool | ¬ ((Finset.univ.filter fun u ↦ out u = true : Finset V).card : ℝ) ≤
        ((outsideMatchedVerts M RC.cluster).card : ℝ) + (1 + ψ) * (optMVC G : ℝ)} := by
    rintro out ⟨hnot, hout⟩ hle
    apply hnot
    refine ⟨hgen.1 out hout, ?_⟩
    linarith
  calc μ.toOuterMeasure {out | ¬ IsApproxMVC G (1 + 2 * η + ψ)
          (Finset.univ.filter fun u ↦ out u = true)}
      = μ.toOuterMeasure ({out | ¬ IsApproxMVC G (1 + 2 * η + ψ)
          (Finset.univ.filter fun u ↦ out u = true)} ∩ μ.support) := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun out ↦ ?_
        by_cases hout : out ∈ μ.support
        · simp only [Set.indicator_apply, Set.mem_inter_iff, hout, and_true]
        · rw [Set.indicator_apply, Set.indicator_apply, (PMF.apply_eq_zero_iff μ out).2 hout]
          split_ifs <;> rfl
    _ ≤ μ.toOuterMeasure
          {out | ¬ ((Finset.univ.filter fun u ↦ out u = true : Finset V).card : ℝ) ≤
            ((outsideMatchedVerts M RC.cluster).card : ℝ) + (1 + ψ) * (optMVC G : ℝ)} :=
        MeasureTheory.OuterMeasure.mono _ hsub
    _ ≤ ((n + 2 : ℝ≥0∞) ^ c_conf)⁻¹ := hgen.2

end Papers.arxiv_2011_10014
