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

public import Papers.arxiv_2011_10014.ClusteringGivenCore
public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.MaximalMatchingDet
public import Papers.arxiv_2011_10014.Model

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 4.1: Approximate Bipartite MVC from a Given Routable Clustering

Implements the `(c + 1)`-slot TDM parallel cluster simulators (`simClusterDet` and
`simClusterRand`) over the prepared cluster data of `ClusteringGivenCore` and wires Theorems 3.1
and 3.2 to establish **Lemma 4.1** (`approxMVC:givenclustering`) of Faour–Kuhn
(`arXiv:2011.10014`), in both deterministic and randomized forms, as well as the density-free
randomized composition lemma `approxMVCGivenClusteringRand_spec_general` used in Theorem 1.2.

## Main definitions

* `Papers.arxiv_2011_10014.simClusterDet`, `simClusterRand`: `(c + 1)`-slot TDM parallel
  simulators executing a `CONGEST` protocol independently on every cluster graph `clusterGraph RC`.
* `Papers.arxiv_2011_10014.approxMVCGivenClusteringDetProtocol`,
  `approxMVCGivenClusteringRandProtocol`: deterministic and randomized protocols for Lemma 4.1.

## Main results

* `Papers.arxiv_2011_10014.approxMVC_givenclustering_det`: deterministic half of **Lemma 4.1
  (`approxMVC:givenclustering`)**, computing a `(1 + 2η + ψ)`-approximate MVC in
  `O(c · (d + (c_id + 4) log⁴ n / ψ³))` deterministic `CONGEST` rounds.
* `Papers.arxiv_2011_10014.approxMVC_givenclustering_rand`: randomized half of **Lemma 4.1
  (`approxMVC:givenclustering`)**, computing a `(1 + 2η + ψ)`-approximate MVC in
  `O(c · (d + (c_conf + 7) log n / ψ³))` randomized `CONGEST` rounds with probability-1
  vertex-cover validity and failure probability at most `((n + 2) ^ c_conf)⁻¹`.
* `Papers.arxiv_2011_10014.approxMVCGivenClusteringRand_spec_general`: density-free randomized
  specification yielding `|C| ≤ |X| + (1 + ψ) · optMVC G` w.h.p. for Theorem 1.2.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph
open scoped ENNReal

/-! ### Dependent-Degree Congruence & Active-Cluster Membership Helpers -/

private theorem init_eq_of_deg_eq {I S M O : Type*} (P : PortProtocol I S M O)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) {x₁ x₂ : I} (hx : x₁ = x₂) :
    P.init d₁ x₁ = P.init d₂ x₂ := by
  subst hd hx; rfl

private theorem send_eq_of_deg_eq {I S M O : Type*} (P : PortProtocol I S M O)
    (r : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂) {s₁ s₂ : S} (hs : s₁ = s₂)
    {p₁ : Fin d₁} {p₂ : Fin d₂} (hp : p₁.val = p₂.val) :
    P.send r d₁ s₁ p₁ = P.send r d₂ s₂ p₂ := by
  subst hd hs
  have : p₁ = p₂ := Fin.ext hp
  subst this; rfl

private theorem recv_eq_of_deg_eq {I S M O : Type*} (P : PortProtocol I S M O)
    (r : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂) {s₁ s₂ : S} (hs : s₁ = s₂)
    {inc₁ : Fin d₁ → M} {inc₂ : Fin d₂ → M}
    (hinc : ∀ i : Fin d₂, inc₁ (Fin.cast hd.symm i) = inc₂ i) :
    P.recv r d₁ s₁ inc₁ = P.recv r d₂ s₂ inc₂ := by
  subst hd hs
  congr 1
  funext i
  exact hinc i

/-- Congruence for `RandPortProtocol.init` across equal degrees and inputs. -/
theorem rand_init_eq_of_deg_eq {I S M R O : Type} (P : RandPortProtocol I S M R O)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) {x₁ x₂ : I} (hx : x₁ = x₂) :
    P.init d₁ x₁ = P.init d₂ x₂ := by
  subst hd hx; rfl

/-- Congruence for `RandPortProtocol.sample` across equal degrees and states. -/
theorem rand_sample_eq_of_deg_eq {I S M R O : Type} (P : RandPortProtocol I S M R O)
    (r : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂) {s₁ s₂ : S} (hs : s₁ = s₂) :
    P.sample r d₁ s₁ = P.sample r d₂ s₂ := by
  subst hd hs; rfl

/-- Congruence for `RandPortProtocol.send` across equal degrees, states, samples, and ports. -/
theorem rand_send_eq_of_deg_eq {I S M R O : Type} (P : RandPortProtocol I S M R O)
    (r : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂) {s₁ s₂ : S} (hs : s₁ = s₂) {ρ₁ ρ₂ : R} (hρ : ρ₁ = ρ₂)
    {p₁ : Fin d₁} {p₂ : Fin d₂} (hp : p₁.val = p₂.val) :
    P.send r d₁ s₁ ρ₁ p₁ = P.send r d₂ s₂ ρ₂ p₂ := by
  subst hd hs hρ
  have : p₁ = p₂ := Fin.ext hp
  subst this; rfl

/-- Congruence for `RandPortProtocol.recv` across equal degrees, states, samples, and messages. -/
theorem rand_recv_eq_of_deg_eq {I S M R O : Type} (P : RandPortProtocol I S M R O)
    (r : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂) {s₁ s₂ : S} (hs : s₁ = s₂) {ρ₁ ρ₂ : R} (hρ : ρ₁ = ρ₂)
    {inc₁ : Fin d₁ → M} {inc₂ : Fin d₂ → M}
    (hinc : ∀ i : Fin d₂, inc₁ (Fin.cast hd.symm i) = inc₂ i) :
    P.recv r d₁ s₁ ρ₁ inc₁ = P.recv r d₂ s₂ ρ₂ inc₂ := by
  subst hd hs hρ
  congr 1
  funext i
  exact hinc i

/-- Bandwidth `diameterApproxBandwidth n c_id` always fits cluster IDs `< (n + 2) ^ c_id`
under `encodeOptCid` (which requires `(n + 2) ^ c_id + 1 ≤ 2 ^ B`). -/
theorem diameterApproxBandwidth_fits_cid (n c_id : ℕ) :
    (n + 2) ^ c_id + 1 ≤ 2 ^ diameterApproxBandwidth n c_id := by
  set L := Nat.clog 2 (n + 2)
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hpow : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hpow; omega
  have hpow1 : (n + 2) ^ c_id ≤ 2 ^ (c_id * L) := pow_le_two_pow_mul_clog n c_id
  have h16 : 2 ≤ 2 ^ (4 * L) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsplit : 2 ^ diameterApproxBandwidth n c_id = 2 ^ (c_id * L) * 2 ^ (4 * L) := by
    change 2 ^ ((c_id + 4) * L) = _
    rw [Nat.add_mul, pow_add]
  have hpos : 1 ≤ 2 ^ (c_id * L) := Nat.one_le_pow _ _ (by decide)
  rw [hsplit]
  nlinarith

/-- Every vertex of an active cluster graph `ClusterVert RC cid` belongs to `(prep u.1).myCids`. -/
theorem mem_myCids_of_active {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
    {c d : ℕ} (RC : RoutableClustering G c d) (hsep : IsHopSeparated G 3 RC.cluster)
    {prep : V → PrepClusterData}
    (hpart2 : ∀ u (p : Fin (G.degree u)),
      ∀ cid, cid ∈ (prep u).edgeCids p.val ↔
        cid ∈ RC.clusterIds ∧
          ((RC.tree cid).usesEdge s(u, ((N.port u).symm p).1) ∨
            extClusterEdgePred RC.cluster cid u ((N.port u).symm p).1))
    (hpart3 : ∀ u cid, cid ∈ (prep u).myCids ↔
      extClusterOf G RC.cluster u = some cid ∨
        ∃ p : Fin (G.degree u), cid ∈ (prep u).edgeCids p.val)
    {cid : ℕ} (hcid : cid ∈ activeClusterIds RC) (u : ClusterVert RC cid) :
    cid ∈ (prep u.1).myCids := by
  have hcid_in : cid ∈ RC.clusterIds := (Finset.mem_filter.1 hcid).1
  obtain ⟨v0, hv0⟩ := (Finset.mem_filter.1 hcid).2
  rw [hpart3 u.1 cid]
  by_cases hu_ext : u.1 ∈ extClusterSet G RC.cluster cid
  · exact Or.inl ((extClusterOf_eq_some_iff hsep).2 hu_ext)
  · right
    have hu_t : u.1 ∈ (RC.tree cid).nodes := u.2.resolve_right hu_ext
    have hv0_t : v0 ∈ (RC.tree cid).nodes := RC.subset_tree v0 cid hv0
    have hne_v0 : v0 ≠ u.1 := fun h ↦ hu_ext (Or.inl (h ▸ hv0))
    -- Either `u.1` has a tree parent, or `u.1 = root` and `v0` has an ancestor under `u.1`.
    by_cases hur : u.1 = (RC.tree cid).root
    · -- Walk up from `v0` (`v0 ≠ root`) to find a child `w` of `root = u.1`.
      have hchild : ∀ (k : ℕ) (v : V), v ∈ (RC.tree cid).nodes → v ≠ (RC.tree cid).root →
          (RC.tree cid).depth v = k →
          ∃ w ∈ (RC.tree cid).nodes, (RC.tree cid).parent w = some (RC.tree cid).root ∧
            G.Adj w (RC.tree cid).root := by
        intro k
        induction k with
        | zero =>
          intro v hv hvr hdep
          obtain ⟨_, _, _, _, hdp⟩ := (RC.tree cid).parent_spec v hv hvr
          omega
        | succ k ih =>
          intro v hv hvr hdep
          obtain ⟨par, hpar_mem, hpar_eq, hadj, hdp⟩ := (RC.tree cid).parent_spec v hv hvr
          by_cases hpr : par = (RC.tree cid).root
          · subst hpr; exact ⟨v, hv, hpar_eq, hadj⟩
          · exact ih par hpar_mem hpr (by omega)
      obtain ⟨w, hw_mem, hw_par, hw_adj⟩ :=
        hchild ((RC.tree cid).depth v0) v0 hv0_t (hur ▸ hne_v0) rfl
      rw [← hur] at hw_par hw_adj
      let p : Fin (G.degree u.1) := N.port u.1 ⟨w, hw_adj.symm⟩
      refine ⟨p, (hpart2 u.1 p cid).2 ⟨hcid_in, Or.inl ?_⟩⟩
      have hpw : ((N.port u.1).symm p).1 = w := by simp [p, Equiv.symm_apply_apply]
      rw [hpw]
      exact ⟨u.1, w, rfl, hu_t, hw_mem, Or.inr hw_par⟩
    · obtain ⟨par, hpar_mem, hpar_eq, hadj, _⟩ := (RC.tree cid).parent_spec u.1 hu_t hur
      let p : Fin (G.degree u.1) := N.port u.1 ⟨par, hadj⟩
      refine ⟨p, (hpart2 u.1 p cid).2 ⟨hcid_in, Or.inl ?_⟩⟩
      have hpp : ((N.port u.1).symm p).1 = par := by simp [p, Equiv.symm_apply_apply]
      rw [hpp]
      exact ⟨u.1, par, rfl, hu_t, hpar_mem, Or.inl hpar_eq⟩

/-! ### Deterministic `(c + 1)`-Slot Parallel Cluster Simulator -/

/-- State of the deterministic `(c + 1)`-slot TDM parallel cluster simulator. -/
structure SimClusterDetState (B : ℕ) (S : Type*) where
  /-- Prepared cluster metadata at this vertex. -/
  prep : PrepClusterData
  /-- Inner protocol state for each cluster identifier `cid`. -/
  st : ℕ → S
  /-- Incoming message buffer `buf cid p_phys` for the current virtual round. -/
  buf : ℕ → ℕ → Fin (2 ^ B)

/-- Lookup the message sent by inner protocol `P` during slot `slot` of virtual round `r_virt`
on physical port `p`. -/
private def simDetSendMsg {B : ℕ} {S : Type*}
    (P : CongestProtocol B LocalSubgraphInput S Bool)
    (r_virt slot : ℕ) (prep : PrepClusterData) (st : ℕ → S) (p_val : ℕ) : Fin (2 ^ B) :=
  let cids := prep.edgeCids p_val
  if hslot : slot < cids.length then
    let cid := cids[slot]'hslot
    if hp : p_val < prep.deg then
      match cidPortRank prep cid ⟨p_val, hp⟩ with
      | some q =>
          if hq : q < cidLocalDeg prep cid then
            P.send r_virt (cidLocalDeg prep cid) (st cid) ⟨q, hq⟩
          else ⟨0, Nat.two_pow_pos B⟩
      | none => ⟨0, Nat.two_pow_pos B⟩
    else ⟨0, Nat.two_pow_pos B⟩
  else ⟨0, Nat.two_pow_pos B⟩

private theorem simDetSendMsg_eq {B : ℕ} {S : Type*}
    (P : CongestProtocol B LocalSubgraphInput S Bool)
    {r_virt slot p_val cid q : ℕ} {prep : PrepClusterData} {st : ℕ → S}
    (hslot : slot < (prep.edgeCids p_val).length)
    (hget : (prep.edgeCids p_val)[slot]'hslot = cid)
    (hp : p_val < prep.deg)
    (hrank : cidPortRank prep cid ⟨p_val, hp⟩ = some q)
    (hq : q < cidLocalDeg prep cid) :
    simDetSendMsg P r_virt slot prep st p_val =
      P.send r_virt (cidLocalDeg prep cid) (st cid) ⟨q, hq⟩ := by
  subst hget
  unfold simDetSendMsg
  rw [dite_eq_left hslot, dite_eq_left hp, hrank]
  dsimp only
  rw [dite_eq_left hq]

/-- Update incoming buffer `buf` with messages received in slot `slot`. -/
@[expose] def simUpdateBuf {B : ℕ} (slot deg : ℕ) (prep : PrepClusterData)
    (buf : ℕ → ℕ → Fin (2 ^ B)) (incoming : Fin deg → Fin (2 ^ B)) :
    ℕ → ℕ → Fin (2 ^ B) :=
  fun cid p ↦
    if hp : p < deg then
      let cids := prep.edgeCids p
      if hslot : slot < cids.length then
        if cids[slot]'hslot = cid then incoming ⟨p, hp⟩ else buf cid p
      else buf cid p
    else buf cid p

/-- Pointwise evaluation equation for `simUpdateBuf`. -/
theorem simUpdateBuf_eq {B : ℕ} (slot deg : ℕ) (prep : PrepClusterData)
    (buf : ℕ → ℕ → Fin (2 ^ B)) (incoming : Fin deg → Fin (2 ^ B)) (cid p : ℕ) :
    simUpdateBuf slot deg prep buf incoming cid p =
      if hp : p < deg then
        let cids := prep.edgeCids p
        if hslot : slot < cids.length then
          if cids[slot]'hslot = cid then incoming ⟨p, hp⟩ else buf cid p
        else buf cid p
      else buf cid p :=
  rfl

/-- Deterministic `(c + 1)`-slot TDM simulator executing `P` independently on every cluster
graph `clusterGraph RC cid` simultaneously, outputting `inX || P.output (st extCluster)`. -/
def simClusterDet (c B : ℕ) {S : Type*}
    (P : CongestProtocol B LocalSubgraphInput S Bool) :
    CongestProtocol B PrepClusterData (SimClusterDetState B S) Bool where
  init _ prep :=
    { prep := prep
      st := fun cid ↦ P.init (cidLocalDeg prep cid) (cidLocalSubInput prep cid)
      buf := fun _ _ ↦ ⟨0, Nat.two_pow_pos B⟩ }
  send r _ s p := simDetSendMsg P (r / (c + 1)) (r % (c + 1)) s.prep s.st p.val
  recv r deg s incoming :=
    let slot := r % (c + 1)
    let r_virt := r / (c + 1)
    let buf' := simUpdateBuf slot deg s.prep s.buf incoming
    if slot + 1 = c + 1 then
      let st' : ℕ → S := fun cid ↦
        let ports := cidPhysPorts s.prep cid
        P.recv r_virt (cidLocalDeg s.prep cid) (s.st cid) fun q ↦
          buf' cid (ports[q.val]'q.isLt).val
      { prep := s.prep, st := st', buf := fun _ _ ↦ ⟨0, Nat.two_pow_pos B⟩ }
    else
      { prep := s.prep, st := s.st, buf := buf' }
  output s :=
    s.prep.inX ||
      match s.prep.extCluster with
      | some cid => P.output (s.st cid)
      | none => false

private theorem simClusterDet_send_eq (c B : ℕ) {S : Type*}
    (P : CongestProtocol B LocalSubgraphInput S Bool) (r deg : ℕ)
    (s : SimClusterDetState B S) (p : Fin deg) :
    (simClusterDet c B P).send r deg s p =
      simDetSendMsg P (r / (c + 1)) (r % (c + 1)) s.prep s.st p.val := rfl

private theorem simClusterDet_recv_lt (c B : ℕ) {S : Type*}
    (P : CongestProtocol B LocalSubgraphInput S Bool) {r : ℕ} (hne : r % (c + 1) + 1 ≠ c + 1)
    (deg : ℕ) (s : SimClusterDetState B S) (incoming : Fin deg → Fin (2 ^ B)) :
    (simClusterDet c B P).recv r deg s incoming =
      { prep := s.prep, st := s.st,
        buf := simUpdateBuf (r % (c + 1)) deg s.prep s.buf incoming } := by
  change (if r % (c + 1) + 1 = c + 1 then _ else _) = _
  rw [ite_eq_right hne]

private theorem simClusterDet_recv_last (c B : ℕ) {S : Type*}
    (P : CongestProtocol B LocalSubgraphInput S Bool) {r : ℕ} (heq : r % (c + 1) + 1 = c + 1)
    (deg : ℕ) (s : SimClusterDetState B S) (incoming : Fin deg → Fin (2 ^ B)) :
    (simClusterDet c B P).recv r deg s incoming =
      let buf' := simUpdateBuf (r % (c + 1)) deg s.prep s.buf incoming
      { prep := s.prep
        st := fun cid ↦
          let ports := cidPhysPorts s.prep cid
          P.recv (r / (c + 1)) (cidLocalDeg s.prep cid) (s.st cid) fun q ↦
            buf' cid (ports[q.val]'q.isLt).val
        buf := fun _ _ ↦ ⟨0, Nat.two_pow_pos B⟩ } := by
  change (if r % (c + 1) + 1 = c + 1 then _ else _) = _
  rw [ite_eq_left heq]

/-- Exact per-cluster simulation theorem for `simClusterDet`: after `(c + 1) * T` physical rounds
on `prep = prepClusterProtocol.run ... 1`, every cluster `cid ∈ RC.clusterIds` holds the exact
round-`T` state of `P` on `clusterGraph RC cid`, and the output combines `inX` with the extended
cluster cover. -/
theorem simClusterDet_spec {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
    {n c_id c d B : ℕ} (hcard : Fintype.card V = n)
    (hB : (n + 2) ^ c_id + 1 ≤ 2 ^ B)
    (RC : RoutableClustering G c d) (hsep : IsHopSeparated G 3 RC.cluster)
    (hcid_lt : ∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id)
    {M : G.Subgraph} (hM : M.IsMatching)
    (uid : V → ℕ) (clOut : V → LocalClusteringOutput)
    (hreal : RealizesRoutableClustering N RC clOut)
    {S : Type*} (P : CongestProtocol B LocalSubgraphInput S Bool) (T : ℕ) :
    let prep := (prepClusterProtocol B).run N (mkGivenClusteringInput N uid M clOut) 1
    let simOut := (simClusterDet c B P).run N prep (T * (c + 1))
    ∀ u : V, simOut u =
      (by
        classical
        exact decide (u ∈ outsideMatchedVerts M RC.cluster) ||
          match extClusterOf G RC.cluster u with
          | some cid =>
              if h : u ∈ extClusterSet G RC.cluster cid then
                P.run (clusterPortNumbering N RC cid)
                  (mkLocalSubgraphInput (clusterPortNumbering N RC cid)
                    (fun v ↦ uid v.1) (clusterSubgraph RC cid))
                  T ⟨u, Or.inr h⟩
              else false
          | none => false) := by
  classical
  intro prep simOut
  obtain ⟨hpart1, hpart2, _, hpart4⟩ :=
    prepCluster_spec N hcard hB RC hsep hcid_lt hM hreal
  -- Helper shorthand for inner cluster state at virtual round `r`.
  let innerSt (cid : ℕ) (r : ℕ) (u : ClusterVert RC cid) : S :=
    P.state (clusterPortNumbering N RC cid)
      (mkLocalSubgraphInput (clusterPortNumbering N RC cid)
        (fun v ↦ uid v.1) (clusterSubgraph RC cid)) r u
  -- Key invariant after `r * (c + 1)` rounds: `.prep = prep u` and `.st cid = innerSt cid r u`.
  have hinv : ∀ (r : ℕ),
      (∀ u : V, ((simClusterDet c B P).state N prep (r * (c + 1)) u).prep = prep u) ∧
      (∀ cid ∈ RC.clusterIds, ∀ u : ClusterVert RC cid,
        ((simClusterDet c B P).state N prep (r * (c + 1)) u.1).st cid = innerSt cid r u) := by
    intro r
    induction r with
    | zero =>
      rw [Nat.zero_mul]
      refine ⟨fun _ ↦ rfl, fun cid hcid u ↦ ?_⟩
      obtain ⟨hdeg_c, hsub_c, _⟩ := hpart4 cid hcid u
      exact init_eq_of_deg_eq P hdeg_c hsub_c
    | succ r ih =>
      obtain ⟨ih_prep, ih_st⟩ := ih
      -- Inner invariant across slots `k = 0 .. c`: `.prep`, `.st` unchanged, and `buf` filled
      -- for all clusters whose slot is `< k`.
      have hslot_inv : ∀ (k : ℕ), k ≤ c →
          (∀ u : V, ((simClusterDet c B P).state N prep (r * (c + 1) + k) u).prep = prep u) ∧
          (∀ u : V, ((simClusterDet c B P).state N prep (r * (c + 1) + k) u).st =
            ((simClusterDet c B P).state N prep (r * (c + 1)) u).st) ∧
          (∀ cid ∈ RC.clusterIds, ∀ u : ClusterVert RC cid,
            ∀ q : Fin ((clusterGraph RC cid).degree u),
              let nb := ((clusterPortNumbering N RC cid).port u).symm q
              let p_phys : Fin (G.degree u.1) := N.port u.1 ⟨nb.1.1, nb.2.1⟩
              let q_rev := (clusterPortNumbering N RC cid).port nb.1
                ⟨u, (clusterGraph RC cid).adj_symm nb.2⟩
              ∀ slot < k, ∀ hlt : slot < ((prep u.1).edgeCids p_phys.val).length,
                ((prep u.1).edgeCids p_phys.val)[slot]'hlt = cid →
                ((simClusterDet c B P).state N prep (r * (c + 1) + k) u.1).buf cid p_phys.val =
                  P.send r ((clusterGraph RC cid).degree nb.1) (innerSt cid r nb.1) q_rev) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨ih_prep, fun _ ↦ rfl, fun _ _ _ _ _ hlt ↦ by omega⟩
        | succ k ihk =>
          intro hk_le
          obtain ⟨hp_k, hst_k, hbuf_k⟩ := ihk (by omega)
          have hdiv : (r * (c + 1) + k) / (c + 1) = r := by
            rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos c), Nat.div_eq_of_lt (by omega),
              add_zero]
          have hmod : (r * (c + 1) + k) % (c + 1) = k := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hnot_last : k + 1 ≠ c + 1 := by omega
          -- Every vertex executes the non-final `recv` branch at round `r * (c + 1) + k`.
          have hst_succ : ∀ u : V,
              (simClusterDet c B P).state N prep (r * (c + 1) + (k + 1)) u =
              { prep := prep u
                st := ((simClusterDet c B P).state N prep (r * (c + 1)) u).st
                buf := simUpdateBuf k (G.degree u) (prep u)
                  (((simClusterDet c B P).state N prep (r * (c + 1) + k) u).buf)
                  (fun p ↦
                    let w := (N.port u).symm p
                    simDetSendMsg P r k (prep w.1)
                      (((simClusterDet c B P).state N prep (r * (c + 1)) w.1).st)
                      (N.port w.1 ⟨u, w.2.symm⟩).val) } := by
            intro u
            rw [← Nat.add_assoc, PortProtocol.state_succ,
              simClusterDet_recv_lt c B P (by rw [hmod]; exact hnot_last), hmod, hp_k u, hst_k u]
            have hinc :
                (fun i : Fin (G.degree u) ↦
                  (simClusterDet c B P).send (r * (c + 1) + k) (G.degree ((N.port u).symm i).1)
                    ((simClusterDet c B P).state N prep (r * (c + 1) + k) ((N.port u).symm i).1)
                    (N.port ((N.port u).symm i).1 ⟨u, ((N.port u).symm i).2.symm⟩)) =
                (fun p : Fin (G.degree u) ↦
                  let w := (N.port u).symm p
                  simDetSendMsg P r k (prep w.1)
                    (((simClusterDet c B P).state N prep (r * (c + 1)) w.1).st)
                    (N.port w.1 ⟨u, w.2.symm⟩).val) := by
              funext i
              rw [simClusterDet_send_eq, hdiv, hmod, hp_k _, hst_k _]
            rw [hinc]
          refine ⟨fun u ↦ by rw [hst_succ u], fun u ↦ by rw [hst_succ u], ?_⟩
          intro cid hcid u q nb p_phys q_rev slot hslot_lt hlt hget
          rw [hst_succ u.1]
          dsimp only [simUpdateBuf]
          rw [dite_eq_left p_phys.isLt]
          by_cases hsk : slot = k
          · subst hsk
            rw [dite_eq_left hlt, ite_eq_left hget]
            -- Evaluate `simDetSendMsg` at neighbor `w = nb.1` along reverse port `p_rev`.
            have hw_eq : ((N.port u.1).symm p_phys).1 = nb.1.1 := by
              simp [p_phys, Equiv.symm_apply_apply]
            let p_rev : Fin (G.degree nb.1.1) := N.port nb.1.1 ⟨u.1, nb.2.1.symm⟩
            have hsym_eq :
                simDetSendMsg P r slot (prep ((N.port u.1).symm p_phys).1)
                  (((simClusterDet c B P).state N prep (r * (c + 1))
                    ((N.port u.1).symm p_phys).1).st)
                  (N.port ((N.port u.1).symm p_phys).1
                    ⟨u.1, ((N.port u.1).symm p_phys).2.symm⟩).val =
                simDetSendMsg P r slot (prep nb.1.1)
                  (((simClusterDet c B P).state N prep (r * (c + 1)) nb.1.1).st) p_rev.val := by
              have hsub : (N.port u.1).symm p_phys = ⟨nb.1.1, nb.2.1⟩ := Subtype.ext hw_eq
              rw [hsub]
            rw [hsym_eq]
            have hedge_eq : (prep nb.1.1).edgeCids p_rev.val = (prep u.1).edgeCids p_phys.val := by
              have hsym := (hpart2 u.1 p_phys).1
              have hsub : (N.port u.1).symm p_phys = ⟨nb.1.1, nb.2.1⟩ := Subtype.ext hw_eq
              rw [hsub] at hsym
              exact hsym.symm
            have hlt_rev : slot < ((prep nb.1.1).edgeCids p_rev.val).length := by
              rwa [hedge_eq]
            have hget_rev : ((prep nb.1.1).edgeCids p_rev.val)[slot]'hlt_rev = cid := by
              simpa only [hedge_eq] using hget
            obtain ⟨hdeg_w, _, hport_w⟩ := hpart4 cid hcid nb.1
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
              have h := hrev_spec.2
              simpa only [hprev_eq] using h
            have hp_rev_lt : p_rev.val < (prep nb.1.1).deg :=
              (hpart1 nb.1.1).2.1.symm ▸ p_rev.isLt
            have hqrev_lt : q_rev.val < cidLocalDeg (prep nb.1.1) cid :=
              q_rev.isLt.trans_eq hdeg_w.symm
            rw [simDetSendMsg_eq P hlt_rev hget_rev hp_rev_lt hrank_w hqrev_lt]
            exact send_eq_of_deg_eq P r hdeg_w (ih_st cid hcid nb.1) rfl
          · -- `slot < k`: slot `k` cannot also hold `cid` by `Nodup`, so `buf` keeps old value.
            have hslot_lt_k : slot < k := by omega
            split_ifs with hk_lt hk_eq
            · exfalso
              have hnd := (hpart2 u.1 p_phys).2.1
              have hidx := (List.Nodup.getElem_inj_iff hnd).1 (hk_eq.trans hget.symm)
              omega
            · exact hbuf_k cid hcid u q slot hslot_lt_k hlt hget
            · exact hbuf_k cid hcid u q slot hslot_lt_k hlt hget
      -- Now process the final slot `c` (round `r * (c + 1) + c`).
      obtain ⟨hp_c, hst_c, hbuf_c⟩ := hslot_inv c le_rfl
      have hstep_eq : (r + 1) * (c + 1) = (r * (c + 1) + c) + 1 := by ring
      have hdiv_c : (r * (c + 1) + c) / (c + 1) = r := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos c), Nat.div_eq_of_lt (Nat.lt_succ_self c),
          add_zero]
      have hmod_c : (r * (c + 1) + c) % (c + 1) = c := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self c)]
      have hst_final : ∀ u : V,
          (simClusterDet c B P).state N prep ((r + 1) * (c + 1)) u =
          let buf' := simUpdateBuf c (G.degree u) (prep u)
            (((simClusterDet c B P).state N prep (r * (c + 1) + c) u).buf)
            (fun p ↦
              let w := (N.port u).symm p
              simDetSendMsg P r c (prep w.1)
                (((simClusterDet c B P).state N prep (r * (c + 1)) w.1).st)
                (N.port w.1 ⟨u, w.2.symm⟩).val)
          { prep := prep u
            st := fun cid ↦
              let ports := cidPhysPorts (prep u) cid
              P.recv r (cidLocalDeg (prep u) cid)
                (((simClusterDet c B P).state N prep (r * (c + 1)) u).st cid)
                (fun q ↦ buf' cid (ports[q.val]'q.isLt).val)
            buf := fun _ _ ↦ ⟨0, Nat.two_pow_pos B⟩ } := by
        intro u
        rw [hstep_eq, PortProtocol.state_succ,
          simClusterDet_recv_last c B P (by rw [hmod_c]), hdiv_c, hmod_c, hp_c u, hst_c u]
        dsimp only
        have hinc_eq :
            (fun i : Fin (G.degree u) ↦
              (simClusterDet c B P).send (r * (c + 1) + c) (G.degree ((N.port u).symm i).1)
                ((simClusterDet c B P).state N prep (r * (c + 1) + c) ((N.port u).symm i).1)
                (N.port ((N.port u).symm i).1 ⟨u, ((N.port u).symm i).2.symm⟩)) =
            (fun p : Fin (G.degree u) ↦
              let w := (N.port u).symm p
              simDetSendMsg P r c (prep w.1)
                (((simClusterDet c B P).state N prep (r * (c + 1)) w.1).st)
                (N.port w.1 ⟨u, w.2.symm⟩).val) := by
          funext i
          rw [simClusterDet_send_eq, hdiv_c, hmod_c, hp_c _, hst_c _]
        rw [hinc_eq]
      refine ⟨fun u ↦ by rw [hst_final u], fun cid hcid u ↦ ?_⟩
      rw [hst_final u.1]
      dsimp only
      obtain ⟨hdeg_u, _, hport_u⟩ := hpart4 cid hcid u
      change P.recv r (cidLocalDeg (prep u.1) cid) _ _ =
        P.recv r ((clusterGraph RC cid).degree u) (innerSt cid r u) _
      refine recv_eq_of_deg_eq P r hdeg_u (ih_st cid hcid u) fun q ↦ ?_
      -- Show `buf' cid ((cidPhysPorts (prep u.1) cid)[q].val) = P.send r ... nb.1 q_rev`.
      let nb := ((clusterPortNumbering N RC cid).port u).symm q
      let p_phys : Fin (G.degree u.1) := N.port u.1 ⟨nb.1.1, nb.2.1⟩
      let q_rev := (clusterPortNumbering N RC cid).port nb.1
        ⟨u, (clusterGraph RC cid).adj_symm nb.2⟩
      obtain ⟨hmem_cid, hrank_u⟩ := hport_u q
      have hport_val :
          ((cidPhysPorts (prep u.1) cid)[(Fin.cast hdeg_u.symm q).val]'(
            (Fin.cast hdeg_u.symm q).isLt)).val = p_phys.val := by
        rw [cidPortRank_eq_idxOf?] at hrank_u
        obtain ⟨hlt_p, hget_p, _⟩ := List.idxOf?_eq_some_iff.1 hrank_u
        simpa only [Fin.val_cast] using congrArg Fin.val hget_p
      rw [hport_val]
      -- Find the unique slot `slot < c + 1` where `cid` lies in `(prep u.1).edgeCids p_phys.val`.
      obtain ⟨slot, hslot_lt_len, hget_slot⟩ := List.mem_iff_getElem.1 hmem_cid
      have hslot_lt_len' : slot < ((prep u.1).edgeCids p_phys.val).length := hslot_lt_len
      have hlen_le : ((prep u.1).edgeCids p_phys.val).length ≤ c + 1 := (hpart2 u.1 p_phys).2.2.1
      have hslot_le_c : slot ≤ c := by omega
      dsimp only [simUpdateBuf]
      rw [dite_eq_left p_phys.isLt]
      by_cases hsc : slot = c
      · have hlt_c : c < ((prep u.1).edgeCids p_phys.val).length := hsc ▸ hslot_lt_len
        have hget_c : ((prep u.1).edgeCids p_phys.val)[c]'hlt_c = cid := by
          simpa only [hsc] using hget_slot
        rw [dite_eq_left hlt_c, ite_eq_left hget_c]
        -- Identical neighbor send evaluation as above for `slot = c`.
        have hw_eq : ((N.port u.1).symm p_phys).1 = nb.1.1 := by
          simp [p_phys, Equiv.symm_apply_apply]
        let p_rev : Fin (G.degree nb.1.1) := N.port nb.1.1 ⟨u.1, nb.2.1.symm⟩
        have hsym_eq :
            simDetSendMsg P r c (prep ((N.port u.1).symm p_phys).1)
              (((simClusterDet c B P).state N prep (r * (c + 1))
                ((N.port u.1).symm p_phys).1).st)
              (N.port ((N.port u.1).symm p_phys).1 ⟨u.1, ((N.port u.1).symm p_phys).2.symm⟩).val =
            simDetSendMsg P r c (prep nb.1.1)
              (((simClusterDet c B P).state N prep (r * (c + 1)) nb.1.1).st) p_rev.val := by
          have hsub : (N.port u.1).symm p_phys = ⟨nb.1.1, nb.2.1⟩ := Subtype.ext hw_eq
          rw [hsub]
        rw [hsym_eq]
        have hedge_eq : (prep nb.1.1).edgeCids p_rev.val = (prep u.1).edgeCids p_phys.val := by
          have hsym := (hpart2 u.1 p_phys).1
          have hsub : (N.port u.1).symm p_phys = ⟨nb.1.1, nb.2.1⟩ := Subtype.ext hw_eq
          rw [hsub] at hsym
          exact hsym.symm
        have hlt_rev : c < ((prep nb.1.1).edgeCids p_rev.val).length := by rwa [hedge_eq]
        have hget_rev : ((prep nb.1.1).edgeCids p_rev.val)[c]'hlt_rev = cid := by
          simpa only [hedge_eq] using hget_c
        obtain ⟨hdeg_w, _, hport_w⟩ := hpart4 cid hcid nb.1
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
          have h := hrev_spec.2
          simpa only [hprev_eq] using h
        have hp_rev_lt : p_rev.val < (prep nb.1.1).deg :=
          (hpart1 nb.1.1).2.1.symm ▸ p_rev.isLt
        have hqrev_lt : q_rev.val < cidLocalDeg (prep nb.1.1) cid :=
          q_rev.isLt.trans_eq hdeg_w.symm
        rw [simDetSendMsg_eq P hlt_rev hget_rev hp_rev_lt hrank_w hqrev_lt]
        exact send_eq_of_deg_eq P r hdeg_w (ih_st cid hcid nb.1) rfl
      · have hslot_lt_c : slot < c := by omega
        split_ifs with hc_lt hc_eq
        · exfalso
          have hnd := (hpart2 u.1 p_phys).2.1
          have hidx := (List.Nodup.getElem_inj_iff hnd).1 (hc_eq.trans hget_slot.symm)
          omega
        · exact hbuf_c cid hcid u q slot hslot_lt_c hslot_lt_len hget_slot
        · exact hbuf_c cid hcid u q slot hslot_lt_c hslot_lt_len hget_slot
  -- Extract final output at round `T * (c + 1)`.
  intro u
  obtain ⟨hprep_T, hst_T⟩ := hinv T
  have hout_eq : ∀ s : SimClusterDetState B S,
      (simClusterDet c B P).output s =
        (s.prep.inX ||
          match s.prep.extCluster with | some cid => P.output (s.st cid) | none => false) :=
    fun _ ↦ rfl
  change (simClusterDet c B P).output
    ((simClusterDet c B P).state N prep (T * (c + 1)) u) = _
  rw [hout_eq, hprep_T u, (hpart1 u).2.2.1, (hpart1 u).2.2.2]
  congr 1
  cases hext : extClusterOf G RC.cluster u with
  | none => rfl
  | some cid =>
    have hu_ext : u ∈ extClusterSet G RC.cluster cid := (extClusterOf_eq_some_iff hsep).1 hext
    have hcid_in : cid ∈ RC.clusterIds := by
      rcases hu_ext with hu0 | ⟨_, w, _, hw0⟩
      · exact RC.mem_clusterIds u cid hu0
      · exact RC.mem_clusterIds w cid hw0
    dsimp only
    rw [dite_eq_left hu_ext]
    have hst_u := hst_T cid hcid_in ⟨u, Or.inr hu_ext⟩
    exact congrArg P.output hst_u

/-! ### Deterministic Half of Lemma 4.1 (`approxMVC:givenclustering`) -/

/-- Deterministic `CONGEST` protocol for Lemma 4.1 (`approxMVC:givenclustering`). -/
noncomputable def approxMVCGivenClusteringDetProtocol (n c_id c d : ℕ) (ψ : ℝ) :=
  let B := diameterApproxBandwidth n c_id
  portSeq (prepClusterProtocol B) 1
    (simClusterDet c B (approxMVCDetProtocol n c_id (2 * (d + 1)) ψ))

/-- Exact round count of `approxMVCGivenClusteringDetProtocol`. -/
noncomputable abbrev approxMVCGivenClusteringDetRounds (n c_id c d : ℕ) (ψ : ℝ) : ℕ :=
  1 + approxMVCDetRounds n c_id (2 * (d + 1)) ψ * (c + 1)

/-- Round-complexity upper bound for `approxMVCGivenClusteringDetProtocol`. -/
theorem approxMVCGivenClusteringDetRounds_le (n c_id c d : ℕ) {ψ : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hψ0 : 0 < ψ) (hψ1 : ψ ≤ 1) :
    (approxMVCGivenClusteringDetRounds n c_id c d ψ : ℝ) ≤
      (c : ℝ) * (40 * (d : ℝ) +
        2000024 * ((c_id + 4 : ℕ) : ℝ) * (Nat.clog 2 (n + 2) : ℝ) ^ 4 / ψ ^ 3) := by
  set L := Nat.clog 2 (n + 2)
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hpow : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hpow; omega
  have hCL4 : (1 : ℝ) ≤ ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ψ ^ 3 := by
    have hnum : (1 : ℝ) ≤ ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 := by
      have : 1 ≤ (c_id + 4) * L ^ 4 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      exact_mod_cast this
    have hden : ψ ^ 3 ≤ 1 := by
      have h2 : ψ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    rw [le_div_iff₀ (pow_pos hψ0 3)]
    linarith
  have hinner := approxMVCDetRounds_le n c_id (2 * (d + 1)) hψ0 hψ1
  have hc1 : (c + 1 : ℝ) ≤ 2 * (c : ℝ) := by
    have : c + 1 ≤ 2 * c := by omega
    exact_mod_cast this
  have h1c : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcast : (approxMVCGivenClusteringDetRounds n c_id c d ψ : ℝ) =
      1 + (approxMVCDetRounds n c_id (2 * (d + 1)) ψ : ℝ) * ((c : ℝ) + 1) := by
    dsimp only [approxMVCGivenClusteringDetRounds]
    push_cast; rfl
  rw [hcast]
  have hinner_nn : (0 : ℝ) ≤ (approxMVCDetRounds n c_id (2 * (d + 1)) ψ : ℝ) := Nat.cast_nonneg _
  have hinner' : (approxMVCDetRounds n c_id (2 * (d + 1)) ψ : ℝ) ≤
      10 * (d : ℝ) + 10 + 1000000 * ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ψ ^ 3 := by
    have h2d : ((2 * (d + 1) : ℕ) : ℝ) = 2 * (d : ℝ) + 2 := by push_cast; ring
    rw [h2d] at hinner
    linarith
  calc 1 + (approxMVCDetRounds n c_id (2 * (d + 1)) ψ : ℝ) * ((c : ℝ) + 1)
      ≤ (c : ℝ) + (10 * (d : ℝ) + 10 +
          1000000 * ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ψ ^ 3) * (2 * (c : ℝ)) := by
        have hm := mul_le_mul hinner' hc1 (by positivity) (by positivity)
        linarith
    _ = (c : ℝ) * (20 * (d : ℝ) + 21 +
          2000000 * ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ψ ^ 3) := by ring
    _ ≤ (c : ℝ) * (40 * (d : ℝ) +
          2000024 * ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ψ ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg c)
        have hsplit : 2000024 * ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ψ ^ 3 =
            2000000 * ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ψ ^ 3 +
              24 * (((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ψ ^ 3) := by ring
        linarith

/-- Full specification of `approxMVCGivenClusteringDetProtocol` (used in Lemma 4.1 and
Theorem 1.3). -/
theorem approxMVCGivenClusteringDet_spec {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
    {n c_id c d : ℕ} {η ψ : ℝ} (hη0 : 0 ≤ η) (hψ0 : 0 < ψ)
    (hcard : Fintype.card V = n) (hbip : G.IsBipartite)
    {uid : V → ℕ} (huid : ValidIDs c_id uid)
    {M : G.Subgraph} (hM : IsMaximalMatching G M)
    (RC : RoutableClustering G c d)
    (hdense : IsLambdaDense G (matchingEdgeWeight M) (1 - η) RC.cluster)
    (hsep : IsHopSeparated G 3 RC.cluster)
    (hcid_lt : ∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id)
    (clOut : V → LocalClusteringOutput)
    (hreal : RealizesRoutableClustering N RC clOut) :
    let C : Finset V := Finset.univ.filter fun u ↦
      (approxMVCGivenClusteringDetProtocol n c_id c d ψ).run N
        (mkGivenClusteringInput N uid M clOut)
        (approxMVCGivenClusteringDetRounds n c_id c d ψ) u = true
    IsApproxMVC G (1 + 2 * η + ψ) C := by
  classical
  set B := diameterApproxBandwidth n c_id
  set P_inner := approxMVCDetProtocol n c_id (2 * (d + 1)) ψ
  set T_inner := approxMVCDetRounds n c_id (2 * (d + 1)) ψ
  have hB : (n + 2) ^ c_id + 1 ≤ 2 ^ B := diameterApproxBandwidth_fits_cid n c_id
  have hrun_eq : ∀ u : V,
      (approxMVCGivenClusteringDetProtocol n c_id c d ψ).run N
        (mkGivenClusteringInput N uid M clOut)
        (approxMVCGivenClusteringDetRounds n c_id c d ψ) u =
      (decide (u ∈ outsideMatchedVerts M RC.cluster) ||
        match extClusterOf G RC.cluster u with
        | some cid =>
            if h : u ∈ extClusterSet G RC.cluster cid then
              P_inner.run (clusterPortNumbering N RC cid)
                (mkLocalSubgraphInput (clusterPortNumbering N RC cid)
                  (fun v ↦ uid v.1) (clusterSubgraph RC cid))
                T_inner ⟨u, Or.inr h⟩
            else false
        | none => false) := by
    intro u
    dsimp only [approxMVCGivenClusteringDetProtocol, approxMVCGivenClusteringDetRounds]
    rw [portSeq_run]
    exact simClusterDet_spec N hcard hB RC hsep hcid_lt hM.1 uid clOut hreal P_inner T_inner u
  let clusterCover : ∀ cid, ClusterVert RC cid → Bool := fun cid u ↦
    P_inner.run (clusterPortNumbering N RC cid)
      (mkLocalSubgraphInput (clusterPortNumbering N RC cid)
        (fun v ↦ uid v.1) (clusterSubgraph RC cid))
      T_inner u
  have hcluster_spec : ∀ cid ∈ activeClusterIds RC,
      IsApproxMVC (clusterSubgraph RC cid).spanningCoe (1 + ψ)
        (Finset.univ.filter fun u : ClusterVert RC cid ↦ clusterCover cid u = true) ∧
      ∀ u ∈ (Finset.univ.filter fun u : ClusterVert RC cid ↦ clusterCover cid u = true),
        u ∈ (clusterSubgraph RC cid).verts := by
    intro cid hcid
    have hcard_c : Fintype.card (ClusterVert RC cid) ≤ n :=
      (card_clusterVert_le RC cid).trans (le_of_eq hcard)
    have hconn_c : (clusterGraph RC cid).Connected := clusterGraph_connected RC hcid
    have hdiam_c : (clusterGraph RC cid).diam ≤ 2 * (d + 1) := clusterGraph_diam_le RC hcid
    have hbip_c : (clusterGraph RC cid).IsBipartite := clusterGraph_isBipartite RC cid hbip
    have hinj_c : Function.Injective (fun v : ClusterVert RC cid ↦ uid v.1) :=
      huid.1.comp Subtype.val_injective
    have hlt_c : ∀ v : ClusterVert RC cid, uid v.1 < (n + 2) ^ c_id := fun v ↦ by
      simpa only [← hcard] using huid.2 v.1
    exact approxMVC_det_of_le (clusterPortNumbering N RC cid) hψ0 hcard_c hconn_c hdiam_c hbip_c
      hinj_c hlt_c (clusterSubgraph RC cid)
  have hcomb := givenClustering_cover_spec RC hsep hM clusterCover
    (fun cid hcid ↦ ⟨(hcluster_spec cid hcid).1.1, (hcluster_spec cid hcid).2⟩)
  have hC_eq :
      (Finset.univ.filter fun u : V ↦
        (approxMVCGivenClusteringDetProtocol n c_id c d ψ).run N
          (mkGivenClusteringInput N uid M clOut)
          (approxMVCGivenClusteringDetRounds n c_id c d ψ) u = true) =
      (Finset.univ.filter fun u : V ↦
        (decide (u ∈ outsideMatchedVerts M RC.cluster) ||
          match extClusterOf G RC.cluster u with
          | some cid =>
              if h : u ∈ extClusterSet G RC.cluster cid then clusterCover cid ⟨u, Or.inr h⟩
              else false
          | none => false) = true) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrun_eq u]; rfl
  rw [hC_eq]
  refine ⟨hcomb.1, ?_⟩
  have hbound := hcomb.2 (le_of_lt hψ0) fun cid hcid ↦ (hcluster_spec cid hcid).1
  have hX := outsideMatched_card_le hM.1 hη0 hdense
  calc ((Finset.univ.filter fun u : V ↦
          (decide (u ∈ outsideMatchedVerts M RC.cluster) ||
            match extClusterOf G RC.cluster u with
            | some cid =>
                if h : u ∈ extClusterSet G RC.cluster cid then clusterCover cid ⟨u, Or.inr h⟩
                else false
            | none => false) = true).card : ℝ)
      ≤ ((outsideMatchedVerts M RC.cluster).card : ℝ) + (1 + ψ) * (optMVC G : ℝ) := hbound
    _ ≤ 2 * η * (optMVC G : ℝ) + (1 + ψ) * (optMVC G : ℝ) := by linarith
    _ = (1 + 2 * η + ψ) * (optMVC G : ℝ) := by ring

/-- **Lemma 4.1 (`approxMVC:givenclustering`, deterministic half)** (Faour–Kuhn 2020):
Given a maximal matching `M` of a bipartite `n`-node graph `G` and a `(1 - η)`-dense, `3`-hop
separated, `(c, d)`-routable clustering (`c, d > 0`) with respect to the `{0, 1}`-indicator weights
of `M`, for any `ψ ∈ (0, 1]` there is a deterministic `O(log n)`-bit `CONGEST` protocol computing
a `(1 + 2η + ψ)`-approximate minimum vertex cover of `G` in
`O(c · (d + (c_id + 4) · log⁴ n / ψ³))` rounds. -/
theorem approxMVC_givenclustering_det (n c_id c d : ℕ) (hc : 0 < c) (hd : 0 < d)
    (η ψ : ℝ) (hη0 : 0 < η) (_hη1 : η ≤ 1) (hψ0 : 0 < ψ) (hψ1 : ψ ≤ 1) :
    ∃ (B : ℕ) (S : Type) (P : CongestProtocol B GivenClusteringInput S Bool) (T : ℕ),
      B ≤ (c_id + 4) * Nat.clog 2 (n + 2) ∧
      (T : ℝ) ≤ (c : ℝ) * (40 * (d : ℝ) +
        2000024 * ((c_id + 4 : ℕ) : ℝ) * (Nat.clog 2 (n + 2) : ℝ) ^ 4 / ψ ^ 3) ∧
      ∀ {V : Type*} [Fintype V] (_hcard : Fintype.card V = n)
        (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
        (_hbip : G.IsBipartite) (uid : V → ℕ) (_huid : ValidIDs c_id uid)
        (M : G.Subgraph) (_hM : IsMaximalMatching G M)
        (RC : RoutableClustering G c d)
        (_hdense : IsLambdaDense G (matchingEdgeWeight M) (1 - η) RC.cluster)
        (_hsep : IsHopSeparated G 3 RC.cluster)
        (_hcid_lt : ∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id)
        (clOut : V → LocalClusteringOutput)
        (_hreal : RealizesRoutableClustering N RC clOut),
        IsApproxMVC G (1 + 2 * η + ψ)
          (Finset.univ.filter fun u ↦ P.run N (mkGivenClusteringInput N uid M clOut) T u = true) :=
  ⟨diameterApproxBandwidth n c_id, _, approxMVCGivenClusteringDetProtocol n c_id c d ψ,
    approxMVCGivenClusteringDetRounds n c_id c d ψ, le_rfl,
    approxMVCGivenClusteringDetRounds_le n c_id c d hc hd hψ0 hψ1,
    fun hcard _ _ _ N hbip _uid huid _M hM RC hdense hsep hcid_lt clOut hreal ↦
      approxMVCGivenClusteringDet_spec N (le_of_lt hη0) hψ0 hcard hbip huid hM RC hdense hsep
        hcid_lt clOut hreal⟩


end Papers.arxiv_2011_10014
