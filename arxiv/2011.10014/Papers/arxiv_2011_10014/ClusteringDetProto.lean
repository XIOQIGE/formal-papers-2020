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

public import Papers.arxiv_2011_10014.ClusteringDetCore
public import Papers.arxiv_2011_10014.ClusteringDetDefs
public import Papers.arxiv_2011_10014.ClusteringDetStep
public import Papers.arxiv_2011_10014.ClusteringGivenCore
public import Papers.arxiv_2011_10014.ClusteringGivenDet
public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 4.3: Deterministic Low-Diameter Clustering in the `CONGEST` Model

Completes the deterministic `O(log n)`-bit `CONGEST` protocol simulating the weighted
Rozhoň–Ghaffari clustering state machine (broadcast, decision forwarding, symmetric edge-tree
acknowledgment, and full `b`-phase loop) and proves **Lemma 4.3** (`clustering:det`) of
Faour–Kuhn (`arXiv:2011.10014`).

## Main definitions

* `Papers.arxiv_2011_10014.rgBroadcastProtocol`, `rgDecideUpdateProtocol`, `rgStepProtocol`:
  parallel TDM broadcast, 3-round decision update, and full single-step `CONGEST` protocol.
* `Papers.arxiv_2011_10014.clusteringDetProtocol`, `clusteringDetCongestion`,
  `clusteringDetHeight`, `clusteringDetRounds`: full deterministic `CONGEST` protocol for
  Lemma 4.3.

## Main results

* `Papers.arxiv_2011_10014.rgStepProtocol_spec`: exact round-for-round simulation of `rgStep`.
* `Papers.arxiv_2011_10014.clusteringDetProtocol_spec`: `(1 - lam)`-dense, `3`-hop separated,
  `(O(log n), O(log³ n / lam))`-routable deterministic clustering in `poly(log n / lam)` rounds.
* `Papers.arxiv_2011_10014.clustering_det`: **Lemma 4.3 (`clustering:det`)** of Faour–Kuhn.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Sub-Protocol 4: Parallel TDM Tree Broadcast (`rgBroadcastProtocol`) -/

/-- `H_cap * C_cap`-round parallel TDM broadcast over all Steiner trees `T_c`: sweeps levels
`step = 0, 1, ..., H_cap - 1`, propagating `initFlag r (uid r)` to every vertex in `T_{uid r}`. -/
@[expose] def rgBroadcastProtocol (B C_cap H_cap : ℕ) :
    CongestProtocol B (RGNode × (ℕ → Bool)) (RGNode × (ℕ → Bool)) (ℕ → Bool) where
  init _ x := x
  send r _ st port :=
    let step := r / C_cap
    let slot := r % C_cap
    if step < H_cap then
      match (st.1.edgeTrees port.val)[slot]? with
      | some c =>
        if st.1.treeIn c && decide (st.1.treeLevel c ≤ step) then
          encodeNat B (if st.2 c then 2 else 1)
        else encodeNat B 0
      | none => encodeNat B 0
    else encodeNat B 0
  recv r d st inc :=
    let step := r / C_cap
    let slot := r % C_cap
    if step < H_cap then
      (st.1, fun c ↦
        match st.1.treeParent c with
        | some p =>
          if hp : p < d then
            if (st.1.edgeTrees p)[slot]? = some c then
              match (inc ⟨p, hp⟩).val with
              | 2 => true
              | 1 => false
              | _ => st.2 c
            else st.2 c
          else st.2 c
        | none => st.2 c)
    else st
  output st := st.2

/-- Exact specification of `rgBroadcastProtocol`: after `H_cap * C_cap` rounds, every vertex
`u ∈ T_{uid r}` holds `initFlag r (uid r)`. -/
theorem rgBroadcast_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {x : V → WeightedClusterInput} {B C_cap H_cap i stepLvl : ℕ}
    {cfg : V → RGNode} (hinv : RGInvariant N x i stepLvl cfg)
    (hB2 : 2 < 2 ^ B) (hC_pos : 0 < C_cap) (hH_ge : stepLvl ≤ H_cap)
    (hcong : ∀ u (p : Fin (G.degree u)), ((cfg u).edgeTrees p.val).length ≤ C_cap)
    (initFlag : V → ℕ → Bool) (r u : V) (hu : (cfg u).treeIn (x r).uid = true) :
    (rgBroadcastProtocol B C_cap H_cap).run N (fun v ↦ (cfg v, initFlag v)) (H_cap * C_cap) u
      (x r).uid = initFlag r (x r).uid := by
  let P := rgBroadcastProtocol B C_cap H_cap
  let inp := fun v ↦ (cfg v, initFlag v)
  set c := (x r).uid
  have hedge_symm : ∀ v (p : Fin (G.degree v)),
      let w := ((N.port v).symm p).1
      let p_rev := (N.port w ⟨v, ((N.port v).symm p).2.symm⟩).val
      (cfg v).edgeTrees p.val = (cfg w).edgeTrees p_rev := by
    intro v p
    let w := ((N.port v).symm p).1
    let q : Fin (G.degree w) := N.port w ⟨v, ((N.port v).symm p).2.symm⟩
    have h1 := hinv.edge_trees v p
    have h2 := hinv.edge_trees w q
    obtain ⟨hv_eq, hp_eq⟩ := port_symm_rev' N v p
    refine eq_of_pairwise_lt_mem_iff_det h1.1 h2.1 fun cid ↦ ?_
    rw [h1.2 cid, h2.2 cid]
    have hpar_eq : (cfg ((N.port w).symm q).1).treeParent cid = (cfg v).treeParent cid :=
      congrArg (fun z ↦ (cfg z).treeParent cid) hv_eq
    rw [hp_eq, hpar_eq]; tauto
  have hzero_eq_r : ∀ v : V, (cfg v).treeIn c = true → (cfg v).treeLevel c = 0 → v = r := by
    intro v hv hl0
    by_contra hne
    obtain ⟨_, _, _, hwlvl, _⟩ := hinv.tree_parent r v hv hne
    dsimp only [c] at hl0
    omega
  have hstep_inv : ∀ step ≤ H_cap,
      (∀ v, (P.state N inp (step * C_cap) v).1 = cfg v) ∧
      (∀ v, (cfg v).treeIn c = true → (cfg v).treeLevel c ≤ step →
        (P.state N inp (step * C_cap) v).2 c = initFlag r c) := by
    intro step
    induction step with
    | zero =>
      intro _
      refine ⟨fun v ↦ by rw [Nat.zero_mul]; rfl, fun v hv hl ↦ ?_⟩
      rw [Nat.zero_mul]
      have hvr := hzero_eq_r v hv (Nat.le_zero.1 hl)
      subst hvr; rfl
    | succ step ih =>
      intro hstep_le
      obtain ⟨hcfg_s, hfl_s⟩ := ih (by omega)
      have hstep_lt : step < H_cap := by omega
      -- Inner induction on slot `t ≤ C_cap`:
      have hslot : ∀ t ≤ C_cap,
          (∀ v, (P.state N inp (step * C_cap + t) v).1 = cfg v) ∧
          (∀ v, (cfg v).treeIn c = true → (cfg v).treeLevel c ≤ step →
            (P.state N inp (step * C_cap + t) v).2 c = initFlag r c) ∧
          (∀ v, (cfg v).treeIn c = true → (cfg v).treeLevel c = step + 1 →
            ∀ (p : Fin (G.degree v)), (cfg v).treeParent c = some p.val →
              (∃ sl < t, ((cfg v).edgeTrees p.val)[sl]? = some c) →
              (P.state N inp (step * C_cap + t) v).2 c = initFlag r c) := by
        intro t
        induction t with
        | zero =>
          intro _
          refine ⟨fun v ↦ by simpa using hcfg_s v, fun v hv hl ↦ by simpa using hfl_s v hv hl,
            fun _ _ _ _ _ ⟨sl, hsl, _⟩ ↦ by omega⟩
        | succ t iht =>
          intro ht_le
          obtain ⟨hcfg_t, hfl_t, hnew_t⟩ := iht (by omega)
          have ht_lt : t < C_cap := by omega
          have hdiv : (step * C_cap + t) / C_cap = step := by
            rw [Nat.mul_comm, Nat.mul_add_div hC_pos, Nat.div_eq_of_lt ht_lt, add_zero]
          have hmod : (step * C_cap + t) % C_cap = t := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_lt]
          have hsend_eq : ∀ r_rnd d (st : RGNode × (ℕ → Bool)) (port : Fin d),
              r_rnd / C_cap < H_cap →
              P.send r_rnd d st port =
                match (st.1.edgeTrees port.val)[r_rnd % C_cap]? with
                | some c' =>
                  if st.1.treeIn c' && decide (st.1.treeLevel c' ≤ r_rnd / C_cap) then
                    encodeNat B (if st.2 c' then 2 else 1)
                  else encodeNat B 0
                | none => encodeNat B 0 := by
            intro r_rnd d st port hlt
            dsimp only [P, rgBroadcastProtocol]; rw [ite_eq_left hlt]
          have hrecv1 : ∀ r_rnd d (st : RGNode × (ℕ → Bool)) inc,
              (P.recv r_rnd d st inc).1 = st.1 := by
            intro r_rnd d st inc; dsimp only [P, rgBroadcastProtocol]; split_ifs <;> rfl
          have hrecv2 : ∀ r_rnd d (st : RGNode × (ℕ → Bool)) inc, r_rnd / C_cap < H_cap →
              (P.recv r_rnd d st inc).2 c =
                match st.1.treeParent c with
                | some p =>
                  if hp : p < d then
                    if (st.1.edgeTrees p)[r_rnd % C_cap]? = some c then
                      match (inc ⟨p, hp⟩).val with
                      | 2 => true
                      | 1 => false
                      | _ => st.2 c
                    else st.2 c
                  else st.2 c
                | none => st.2 c := by
            intro r_rnd d st inc hlt
            dsimp only [P, rgBroadcastProtocol]; rw [ite_eq_left hlt]
          -- Helper: message received by non-root `v` with parent `p` at level `≤ step + 1`.
          have hpar_msg : ∀ v, (cfg v).treeIn c = true → (cfg v).treeLevel c ≤ step + 1 →
              ∀ p : Fin (G.degree v), (cfg v).treeParent c = some p.val →
              ((cfg v).edgeTrees p.val)[t]? = some c →
              (P.send (step * C_cap + t) (G.degree ((N.port v).symm p).1)
                (P.state N inp (step * C_cap + t) ((N.port v).symm p).1)
                (N.port ((N.port v).symm p).1 ⟨v, ((N.port v).symm p).2.symm⟩)).val =
                if initFlag r c then 2 else 1 := by
            intro v hv hlvl p hpar hget
            have hv_ne : v ≠ r := fun h ↦ by
              subst h; rw [(hinv.tree_root v).2.1] at hpar; cases hpar
            obtain ⟨p', hp', hwin, hwlvl, _⟩ := hinv.tree_parent r v hv hv_ne
            have hpeq : p' = p := Fin.ext (Option.some.inj (hp'.symm.trans hpar))
            subst hpeq
            change (cfg ((N.port v).symm p').1).treeIn c = true at hwin
            have hw_le : (cfg ((N.port v).symm p').1).treeLevel c ≤ step := by
              change (cfg ((N.port v).symm p').1).treeLevel c < (cfg v).treeLevel c at hwlvl
              omega
            rw [hsend_eq _ _ _ _ (by rw [hdiv]; exact hstep_lt), hdiv, hmod, hcfg_t _,
              ← hedge_symm v p', hget]
            dsimp only
            have hcond : ((cfg ((N.port v).symm p').1).treeIn c &&
                decide ((cfg ((N.port v).symm p').1).treeLevel c ≤ step)) = true := by
              simp [hwin, hw_le]
            rw [ite_eq_left hcond, hfl_t _ hwin hw_le]
            exact encodeNat_val (by split_ifs <;> omega)
          refine ⟨fun v ↦ ?_, fun v hv hl ↦ ?_, fun v hv hl p hpar ⟨sl, hsl, hget⟩ ↦ ?_⟩
          · rw [← Nat.add_assoc, PortProtocol.state_succ, hrecv1, hcfg_t v]
          · rw [← Nat.add_assoc, PortProtocol.state_succ,
              hrecv2 _ _ _ _ (by rw [hdiv]; exact hstep_lt), hmod, hcfg_t v]
            cases hpar : (cfg v).treeParent c with
            | none => exact hfl_t v hv hl
            | some pv =>
              dsimp only
              by_cases hpv : pv < G.degree v
              · rw [dite_eq_left hpv]
                by_cases hget : ((cfg v).edgeTrees pv)[t]? = some c
                · rw [ite_eq_left hget]
                  have hm := hpar_msg v hv (by omega) ⟨pv, hpv⟩ hpar hget
                  rw [hm]; cases initFlag r c <;> rfl
                · rw [ite_eq_right hget]; exact hfl_t v hv hl
              · rw [dite_eq_right hpv]; exact hfl_t v hv hl
          · rw [← Nat.add_assoc, PortProtocol.state_succ,
              hrecv2 _ _ _ _ (by rw [hdiv]; exact hstep_lt), hmod, hcfg_t v, hpar]
            dsimp only
            rw [dite_eq_left p.isLt]
            by_cases hst : sl = t
            · subst hst
              rw [ite_eq_left hget]
              have hm := hpar_msg v hv (by omega) p hpar hget
              rw [hm]; cases initFlag r c <;> rfl
            · by_cases hget_t : ((cfg v).edgeTrees p.val)[t]? = some c
              · rw [ite_eq_left hget_t]
                have hm := hpar_msg v hv (by omega) p hpar hget_t
                rw [hm]; cases initFlag r c <;> rfl
              · rw [ite_eq_right hget_t]
                exact hnew_t v hv hl p hpar ⟨sl, by omega, hget⟩
      obtain ⟨hcfg_next, hfl_old, hfl_new⟩ := hslot C_cap le_rfl
      have hmul_eq : (step + 1) * C_cap = step * C_cap + C_cap := by ring
      rw [hmul_eq]
      refine ⟨hcfg_next, fun v hv hl ↦ ?_⟩
      by_cases hle : (cfg v).treeLevel c ≤ step
      · exact hfl_old v hv hle
      · have heq : (cfg v).treeLevel c = step + 1 := by omega
        have hv_ne : v ≠ r := fun h ↦ by subst h; rw [(hinv.tree_root v).2.2] at heq; omega
        obtain ⟨p, hpar, _, _, _⟩ := hinv.tree_parent r v hv hv_ne
        have hmem : c ∈ (cfg v).edgeTrees p.val := ((hinv.edge_trees v p).2 c).2 (Or.inl hpar)
        obtain ⟨sl, hsl_lt, hsl_get⟩ := List.mem_iff_getElem.1 hmem
        exact hfl_new v hv heq p hpar ⟨sl, lt_of_lt_of_le hsl_lt (hcong v p),
          List.getElem?_eq_some_iff.2 ⟨hsl_lt, hsl_get⟩⟩
  exact (hstep_inv H_cap le_rfl).2 u hu ((hinv.tree_level_le u c hu).trans hH_ge)

/-! ### Sub-Protocol 5: 3-Round Decision Forwarding & Symmetric Edge-Tree Ack -/

/-- Local input to `rgDecideUpdateProtocol` after broadcast completes. -/
abbrev RGDecideInput := RGNode × Option (ℕ × ℕ) × Option (Bool × ℕ × ℕ) × ℕ × (ℕ → Bool)

/-- Local state of `rgDecideUpdateProtocol` during rounds 0–2. -/
structure RGDecideState where
  /-- Current vertex `RGNode`. -/
  node : RGNode
  /-- Best 1-hop active blue `(cid, port)`. -/
  best1 : Option (ℕ × ℕ)
  /-- Proposal choice `some (isTwoHop, targetCid, chosenPort)`. -/
  propChoice : Option (Bool × ℕ × ℕ)
  /-- Total 2-hop proposal weight routed through this vertex. -/
  midSum : ℕ
  /-- Broadcast acceptance flags `accFlag c` for each tree `T_c` containing this vertex. -/
  accFlag : ℕ → Bool
  /-- Decision learned in Round 0 for a 1-hop proposal. -/
  dec1 : Bool
  /-- Decision learned in Round 0 for a middle node (`some b` if `0 < midSum`). -/
  midDec : Option Bool
  /-- Newly added tree parent triple `some (c, p, lvl)` computed after Round 1. -/
  added : Option (ℕ × ℕ × ℕ)
  /-- Updated `RGNode` (with `edgeTrees` finalized in Round 2). -/
  nextNode : RGNode

/-- 3-round `CONGEST` protocol implementing Decision Forwarding (D1, D2) and Symmetric
Edge-Tree Ack (D3), producing the exact updated `RGNode` matching `rgStep`. -/
@[expose] def rgDecideUpdateProtocol (B stepLvl : ℕ) :
    CongestProtocol B RGDecideInput RGDecideState RGNode where
  init _ x :=
    { node := x.1, best1 := x.2.1, propChoice := x.2.2.1, midSum := x.2.2.2.1,
      accFlag := x.2.2.2.2, dec1 := false, midDec := none, added := none, nextNode := x.1 }
  send r _ st port :=
    if r = 0 then
      if st.node.active then
        match st.node.cluster with
        | some c => encodeNat B (if st.accFlag c then 2 else 1)
        | none => encodeNat B 0
      else encodeNat B 0
    else if r = 1 then
      match st.midDec with
      | some true => encodeNat B 2
      | some false => encodeNat B 1
      | none => encodeNat B 0
    else
      let ocSelf : Option ℕ :=
        match st.added with
        | some (c₀, p₀, _) => if p₀ = port.val then some c₀ else none
        | none => none
      encodeOptCid B ocSelf
  recv r d st inc :=
    if r = 0 then
      let d1 : Bool :=
        match st.propChoice with
        | some (false, _, p) => if hp : p < d then decide ((inc ⟨p, hp⟩).val = 2) else false
        | _ => false
      let md : Option Bool :=
        if 0 < st.midSum then
          match st.best1 with
          | some (_, p) => if hp : p < d then some (decide ((inc ⟨p, hp⟩).val = 2)) else none
          | none => none
        else none
      { st with dec1 := d1, midDec := md }
    else if r = 1 then
      let s := st.node
      let d2 : Bool :=
        match st.propChoice with
        | some (true, _, p) => if hp : p < d then decide ((inc ⟨p, hp⟩).val = 2) else false
        | _ => false
      let (cl', act') :=
        match st.propChoice with
        | some (false, c, _) => if st.dec1 then (some c, true) else (none, false)
        | some (true, c, _) => if d2 then (some c, true) else (none, false)
        | none =>
          if s.active then
            match s.cluster with
            | some c => (some c, st.accFlag c)
            | none => (none, false)
          else (s.cluster, s.active)
      let added : Option (ℕ × ℕ × ℕ) :=
        match st.propChoice with
        | some (false, c, p) => if st.dec1 && !s.treeIn c then some (c, p, stepLvl + 1) else none
        | some (true, c, p) => if d2 && !s.treeIn c then some (c, p, stepLvl + 2) else none
        | none =>
          match st.midDec, st.best1 with
          | some true, some (c, p) => if !s.treeIn c then some (c, p, stepLvl + 1) else none
          | _, _ => none
      let tIn' : ℕ → Bool := fun c ↦
        match added with
        | some (c₀, _, _) => if c = c₀ then true else s.treeIn c
        | none => s.treeIn c
      let tPar' : ℕ → Option ℕ := fun c ↦
        match added with
        | some (c₀, p₀, _) => if c = c₀ then some p₀ else s.treeParent c
        | none => s.treeParent c
      let tLvl' : ℕ → ℕ := fun c ↦
        match added with
        | some (c₀, _, lvl₀) => if c = c₀ then lvl₀ else s.treeLevel c
        | none => s.treeLevel c
      let nextN : RGNode :=
        { s with
          cluster := cl'
          active := act'
          treeIn := tIn'
          treeParent := tPar'
          treeLevel := tLvl' }
      { st with added := added, nextNode := nextN }
    else if r = 2 then
      let s := st.node
      let eTr' : ℕ → List ℕ := fun p ↦
        let ocSelf : Option ℕ :=
          match st.added with
          | some (c₀, p₀, _) => if p₀ = p then some c₀ else none
          | none => none
        let ocNbr : Option ℕ :=
          if hp : p < d then decodeOptCid (inc ⟨p, hp⟩) else none
        insertOptNatUnique ocNbr (insertOptNatUnique ocSelf (s.edgeTrees p))
      { st with nextNode := { st.nextNode with edgeTrees := eTr' } }
    else st
  output st := st.nextNode

theorem rgDecideUpdate_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {B i stepLvl M_thr : ℕ} {cfg : V → RGNode}
    (hB2 : 2 < 2 ^ B)
    (hfit : ∀ u c, (cfg u).cluster = some c → c + 1 < 2 ^ B)
    (hpos : ∀ u c, (cfg u).cluster = some c → 0 < (cfg u).weight)
    (accFlag : V → ℕ → Bool)
    (hacc_ok : ∀ u c, (cfg u).cluster = some c → (cfg u).active = true →
      accFlag u c = rgAccept N i M_thr cfg c) (u : V) :
    let inp : V → RGDecideInput := fun v ↦
      (cfg v, rgBest1 N cfg v, rgPropChoice N i cfg v, rgMidSum N i cfg v, accFlag v)
    (rgDecideUpdateProtocol B stepLvl).run N inp 3 u = rgStep N i stepLvl M_thr cfg u := by
  let P := rgDecideUpdateProtocol B stepLvl
  let inp : V → RGDecideInput := fun v ↦
    (cfg v, rgBest1 N cfg v, rgPropChoice N i cfg v, rgMidSum N i cfg v, accFlag v)
  -- Helper: round-0 send from active blue `w ∈ c`.
  have hsend0 : ∀ w q, (cfg w).active = true → ∀ c, (cfg w).cluster = some c →
      (P.send 0 (G.degree w) (P.init (G.degree w) (inp w)) q).val =
        if rgAccept N i M_thr cfg c then 2 else 1 := by
    intro w q hact c hcl
    dsimp only [P, rgDecideUpdateProtocol, inp]
    rw [ite_eq_left rfl, ite_eq_left hact, hcl]
    dsimp only
    simp only [hacc_ok w c hcl hact]
    exact encodeNat_val (by split_ifs <;> omega)
  -- State after round 0:
  have hst1 : ∀ v,
      (P.state N inp 1 v).node = cfg v ∧
      (P.state N inp 1 v).best1 = rgBest1 N cfg v ∧
      (P.state N inp 1 v).propChoice = rgPropChoice N i cfg v ∧
      (P.state N inp 1 v).midSum = rgMidSum N i cfg v ∧
      (P.state N inp 1 v).accFlag = accFlag v ∧
      (∀ c p, rgPropChoice N i cfg v = some (false, c, p) →
        (P.state N inp 1 v).dec1 = rgAccept N i M_thr cfg c) ∧
      (P.state N inp 1 v).midDec =
        if 0 < rgMidSum N i cfg v then
          match rgBest1 N cfg v with
          | some (c, _) => some (rgAccept N i M_thr cfg c)
          | none => none
        else none := by
    intro v
    rw [PortProtocol.state_succ]
    simp only [PortProtocol.state_zero]
    dsimp only [P, rgDecideUpdateProtocol, inp]
    rw [ite_eq_left rfl]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro c p hch
      rw [hch]
      have hb1 : rgBest1 N cfg v = some (c, p) := by
        rw [rgPropChoice_eq] at hch
        split_ifs at hch
        cases hb : rgBest1 N cfg v with
        | none => rw [hb] at hch; cases hb2 : rgBest2 N cfg v <;> simp [hb2] at hch
        | some cp =>
          rcases cp with ⟨c1, p1⟩; rw [hb] at hch
          rcases Option.some.inj hch with heq
          rcases Prod.mk.inj heq with ⟨_, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩; rfl
      obtain ⟨hp, hact_w, hcl_w⟩ := rgBest1_spec N cfg hb1
      dsimp only
      rw [dite_eq_left hp]
      have hs := hsend0 ((N.port v).symm ⟨p, hp⟩).1
        (N.port ((N.port v).symm ⟨p, hp⟩).1 ⟨v, ((N.port v).symm ⟨p, hp⟩).2.symm⟩) hact_w c hcl_w
      dsimp only [P, rgDecideUpdateProtocol, inp] at hs
      rw [hs]; cases rgAccept N i M_thr cfg c <;> decide
    · by_cases hm : 0 < rgMidSum N i cfg v
      · rw [ite_eq_left hm, ite_eq_left hm]
        cases hb1 : rgBest1 N cfg v with
        | none => rfl
        | some cp =>
          rcases cp with ⟨c, p⟩
          obtain ⟨hp, hact_w, hcl_w⟩ := rgBest1_spec N cfg hb1
          dsimp only; rw [dite_eq_left hp]
          have hs := hsend0 ((N.port v).symm ⟨p, hp⟩).1
            (N.port ((N.port v).symm ⟨p, hp⟩).1 ⟨v, ((N.port v).symm ⟨p, hp⟩).2.symm⟩)
            hact_w c hcl_w
          dsimp only [P, rgDecideUpdateProtocol, inp] at hs
          rw [hs]; cases rgAccept N i M_thr cfg c <;> decide
      · rw [ite_eq_right hm, ite_eq_right hm]
  -- State after round 1: `added = rgAddedParent`, `nextNode` matches except `edgeTrees`.
  have hst2 : ∀ v,
      (P.state N inp 2 v).node = cfg v ∧
      (P.state N inp 2 v).added = rgAddedParent N i stepLvl M_thr cfg v ∧
      (P.state N inp 2 v).nextNode =
        { rgStep N i stepLvl M_thr cfg v with edgeTrees := (cfg v).edgeTrees } := by
    intro v
    have h1 := hst1 v
    have hrecv_r1 : ∀ d (st : RGDecideState) (inc : Fin d → Fin (2 ^ B)),
        P.recv 1 d st inc =
          let s := st.node
          let d2 : Bool :=
            match st.propChoice with
            | some (true, _, p) =>
              if hp : p < d then decide ((inc ⟨p, hp⟩).val = 2) else false
            | _ => false
          let clAct : Option ℕ × Bool :=
            match st.propChoice with
            | some (false, c, _) => if st.dec1 then (some c, true) else (none, false)
            | some (true, c, _) => if d2 then (some c, true) else (none, false)
            | none =>
              if s.active then
                match s.cluster with
                | some c => (some c, st.accFlag c)
                | none => (none, false)
              else (s.cluster, s.active)
          let added : Option (ℕ × ℕ × ℕ) :=
            match st.propChoice with
            | some (false, c, p) =>
              if st.dec1 && !s.treeIn c then some (c, p, stepLvl + 1) else none
            | some (true, c, p) =>
              if d2 && !s.treeIn c then some (c, p, stepLvl + 2) else none
            | none =>
              match st.midDec, st.best1 with
              | some true, some (c, p) =>
                if !s.treeIn c then some (c, p, stepLvl + 1) else none
              | _, _ => none
          let nextN : RGNode :=
            { s with
              cluster := clAct.1
              active := clAct.2
              treeIn := fun c ↦ match added with
                | some (c₀, _, _) => if c = c₀ then true else s.treeIn c | none => s.treeIn c
              treeParent := fun c ↦ match added with
                | some (c₀, p₀, _) => if c = c₀ then some p₀ else s.treeParent c
                | none => s.treeParent c
              treeLevel := fun c ↦ match added with
                | some (c₀, _, lvl₀) => if c = c₀ then lvl₀ else s.treeLevel c
                | none => s.treeLevel c }
          { st with added := added, nextNode := nextN } := fun _ _ _ ↦ rfl
    rw [PortProtocol.state_succ, hrecv_r1]
    dsimp only
    rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2.1]
    -- Compute `d2` when `rgPropChoice N i cfg v = some (true, c, p)`.
    have hd2 : ∀ c p, rgPropChoice N i cfg v = some (true, c, p) →
        (match rgPropChoice N i cfg v with
         | some (true, _, p) =>
           if hp : p < G.degree v then
             decide ((P.send 1 (G.degree ((N.port v).symm ⟨p, hp⟩).1)
               (P.state N inp 1 ((N.port v).symm ⟨p, hp⟩).1)
               (N.port ((N.port v).symm ⟨p, hp⟩).1 ⟨v, ((N.port v).symm ⟨p, hp⟩).2.symm⟩)).val = 2)
           else false
         | _ => false) = rgAccept N i M_thr cfg c := by
      intro c p hch
      rw [hch]
      have hb2 : rgBest2 N cfg v = some (c, p) := by
        rw [rgPropChoice_eq] at hch
        split_ifs at hch
        cases hb1 : rgBest1 N cfg v with
        | some _ => simp [hb1] at hch
        | none =>
          rw [hb1] at hch
          cases hb : rgBest2 N cfg v with
          | none => simp [hb] at hch
          | some cp =>
            rcases cp with ⟨c1, p1⟩; rw [hb] at hch
            rcases Option.some.inj hch with heq
            rcases Prod.mk.inj heq with ⟨_, heq2⟩
            rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩; rfl
      obtain ⟨hp, pw, hmb1⟩ := rgBest2_spec N cfg hb2
      let m := ((N.port v).symm ⟨p, hp⟩).1
      have hmid_pos : 0 < rgMidSum N i cfg m := by
        rw [rgMidSum_pos_iff N i cfg hpos m]
        let q : Fin (G.degree m) := N.port m ⟨v, ((N.port v).symm ⟨p, hp⟩).2.symm⟩
        obtain ⟨hsym, hprev⟩ := port_symm_rev' N v ⟨p, hp⟩
        refine ⟨q, c, ?_⟩
        dsimp only; rw [hprev, hsym]; exact hch
      have hm_md : (P.state N inp 1 m).midDec = some (rgAccept N i M_thr cfg c) := by
        rw [(hst1 m).2.2.2.2.2.2, ite_eq_left hmid_pos, hmb1]
      dsimp only; rw [dite_eq_left hp]
      have hsend_r1 : ∀ d (st : RGDecideState) (port : Fin d),
          P.send 1 d st port =
            match st.midDec with
            | some true => encodeNat B 2
            | some false => encodeNat B 1
            | none => encodeNat B 0 := fun _ _ _ ↦ rfl
      rw [hsend_r1, hm_md]
      cases rgAccept N i M_thr cfg c <;>
        simp [encodeNat_val hB2, encodeNat_val (by omega : 1 < 2 ^ B)]
    have hadd_eq :
        (match rgPropChoice N i cfg v with
         | some (false, c, p) =>
           if (P.state N inp 1 v).dec1 && !(cfg v).treeIn c then some (c, p, stepLvl + 1) else none
         | some (true, c, p) =>
           if (match rgPropChoice N i cfg v with
               | some (true, _, p) =>
                 if hp : p < G.degree v then
                   decide ((P.send 1 (G.degree ((N.port v).symm ⟨p, hp⟩).1)
                     (P.state N inp 1 ((N.port v).symm ⟨p, hp⟩).1)
                     (N.port ((N.port v).symm ⟨p, hp⟩).1
                       ⟨v, ((N.port v).symm ⟨p, hp⟩).2.symm⟩)).val = 2)
                 else false
               | _ => false) && !(cfg v).treeIn c then some (c, p, stepLvl + 2) else none
         | none =>
           match (P.state N inp 1 v).midDec, rgBest1 N cfg v with
           | some true, some (c, p) => if !(cfg v).treeIn c then some (c, p, stepLvl + 1) else none
           | _, _ => none) =
        rgAddedParent N i stepLvl M_thr cfg v := by
      rw [rgAddedParent_eq]
      cases hch : rgPropChoice N i cfg v with
      | some tr =>
        rcases tr with ⟨bh, c, p⟩
        cases bh with
        | false => rw [h1.2.2.2.2.2.1 c p hch]
        | true =>
          have hd := hd2 c p hch
          rw [hch] at hd
          dsimp only; simp only [hd]
      | none =>
        rw [h1.2.2.2.2.2.2]
        by_cases hm : 0 < rgMidSum N i cfg v
        · rw [ite_eq_left hm, ite_eq_left hm]
          cases rgBest1 N cfg v with
          | none => rfl
          | some cp =>
            rcases cp with ⟨c, p⟩
            dsimp only
            cases rgAccept N i M_thr cfg c <;> simp
        · rw [ite_eq_right hm, ite_eq_right hm]
    have hcl_act_eq :
        (match rgPropChoice N i cfg v with
         | some (false, c, _) => if (P.state N inp 1 v).dec1 then (some c, true) else (none, false)
         | some (true, c, _) =>
           if (match rgPropChoice N i cfg v with
               | some (true, _, p) =>
                 if hp : p < G.degree v then
                   decide ((P.send 1 (G.degree ((N.port v).symm ⟨p, hp⟩).1)
                     (P.state N inp 1 ((N.port v).symm ⟨p, hp⟩).1)
                     (N.port ((N.port v).symm ⟨p, hp⟩).1
                       ⟨v, ((N.port v).symm ⟨p, hp⟩).2.symm⟩)).val = 2)
                 else false
               | _ => false) then (some c, true) else (none, false)
         | none =>
           if (cfg v).active then
             match (cfg v).cluster with
             | some c => (some c, accFlag v c)
             | none => (none, false)
           else ((cfg v).cluster, (cfg v).active)) =
        (match rgPropChoice N i cfg v with
         | some (_, c, _) =>
           if rgAccept N i M_thr cfg c then (some c, true) else (none, false)
         | none =>
           if (cfg v).active then
             match (cfg v).cluster with
             | some c => (some c, rgAccept N i M_thr cfg c)
             | none => (none, false)
           else ((cfg v).cluster, (cfg v).active)) := by
      cases hch : rgPropChoice N i cfg v with
      | some tr =>
        rcases tr with ⟨bh, c, p⟩
        cases bh with
        | false => rw [h1.2.2.2.2.2.1 c p hch]
        | true =>
          have hd := hd2 c p hch
          rw [hch] at hd; dsimp only; simp only [hd]
      | none =>
        by_cases hact : (cfg v).active = true
        · rw [ite_eq_left hact, ite_eq_left hact]
          cases hcl : (cfg v).cluster with
          | none => rfl
          | some c => dsimp only; rw [hacc_ok v c hcl hact]
        · rw [ite_eq_right hact, ite_eq_right hact]
    refine ⟨rfl, hadd_eq, ?_⟩
    apply RGNode.ext
    · rfl
    · rfl
    · rfl
    · exact (congrArg Prod.fst hcl_act_eq).trans (congrArg Prod.fst (rgStep_cluster_active ..)).symm
    · exact (congrArg Prod.snd hcl_act_eq).trans (congrArg Prod.snd (rgStep_cluster_active ..)).symm
    · funext c; dsimp only; rw [rgStep_treeIn, hadd_eq]; rfl
    · funext c; dsimp only; rw [rgStep_treeParent, hadd_eq]; rfl
    · funext c; dsimp only; rw [rgStep_treeLevel, hadd_eq]; rfl
    · rfl
  -- Round 2: Symmetric Edge-Tree Ack (`edgeTrees` finalized!).
  have hfit_add : ∀ v c p lvl, rgAddedParent N i stepLvl M_thr cfg v = some (c, p, lvl) →
      c + 1 < 2 ^ B := by
    intro v c p lvl hadd
    rw [rgAddedParent_eq] at hadd
    cases hch : rgPropChoice N i cfg v with
    | some tr =>
      rcases tr with ⟨bh, c', p'⟩; rw [hch] at hadd
      cases bh <;> dsimp only at hadd <;> split_ifs at hadd
      · rcases Option.some.inj hadd with heq; rcases Prod.mk.inj heq with ⟨rfl, _⟩
        obtain ⟨w, _, hcw, _⟩ := rgPropChoice_target_active N i cfg hch
        exact hfit w c' hcw
      · rcases Option.some.inj hadd with heq; rcases Prod.mk.inj heq with ⟨rfl, _⟩
        obtain ⟨w, _, hcw, _⟩ := rgPropChoice_target_active N i cfg hch
        exact hfit w c' hcw
    | none =>
      rw [hch] at hadd; dsimp only at hadd; split_ifs at hadd
      cases hb1 : rgBest1 N cfg v with
      | none => simp [hb1] at hadd
      | some cp =>
        rcases cp with ⟨c', p'⟩; rw [hb1] at hadd; dsimp only at hadd; split_ifs at hadd
        rcases Option.some.inj hadd with heq; rcases Prod.mk.inj heq with ⟨rfl, _⟩
        obtain ⟨_, _, hcw⟩ := rgBest1_spec N cfg hb1
        exact hfit _ c' hcw
  have h2 := hst2 u
  have hsend2 : ∀ d (st : RGDecideState) (port : Fin d),
      P.send 2 d st port =
        encodeOptCid B (match st.added with
          | some (c, p, _) => if p = port.val then some c else none
          | none => none) := fun _ _ _ ↦ rfl
  have hrecv2 : ∀ d (st : RGDecideState) (inc : Fin d → Fin (2 ^ B)),
      P.output (P.recv 2 d st inc) =
        { st.nextNode with
          edgeTrees := fun p ↦
            let ocSelf : Option ℕ :=
              match st.added with
              | some (c₀, p₀, _) => if p₀ = p then some c₀ else none
              | none => none
            let ocNbr : Option ℕ :=
              if hp : p < d then decodeOptCid (inc ⟨p, hp⟩) else none
            insertOptNatUnique ocNbr (insertOptNatUnique ocSelf (st.node.edgeTrees p)) } :=
    fun _ _ _ ↦ rfl
  change P.output (P.state N inp 3 u) = _
  rw [PortProtocol.state_succ, hrecv2, h2.1, h2.2.1, h2.2.2]
  apply RGNode.ext <;> try rfl
  funext p
  rw [rgStep_edgeTrees]
  dsimp only
  congr 1
  by_cases hp : p < G.degree u
  · rw [dite_eq_left hp, dite_eq_left hp, hsend2, (hst2 ((N.port u).symm ⟨p, hp⟩).1).2.1]
    refine decode_encodeOptCid fun c hc ↦ ?_
    cases ha : rgAddedParent N i stepLvl M_thr cfg ((N.port u).symm ⟨p, hp⟩).1 with
    | none => simp [ha] at hc
    | some tr =>
      rcases tr with ⟨c₁, p₁, lvl₁⟩
      rw [ha] at hc; dsimp only at hc; split_ifs at hc
      rcases Option.some.inj hc with rfl
      exact hfit_add _ c₁ p₁ lvl₁ ha
  · rw [dite_eq_right hp, dite_eq_right hp]

/-! ### Full Single-Step Protocol (`rgStepProtocol`) & `b`-Phase Protocol -/

/-- Full single-step `CONGEST` protocol simulating `rgStep N i stepLvl M_thr` in
`7 + 3 * H_cap * C_cap` rounds. -/
@[expose] def rgStepProtocol (B C_cap H_cap i stepLvl M_thr : ℕ) :=
  let P1 := rgDiscoverProtocol B
  let P2 := rgPropSumProtocol B i
  let P3 := portComapInputWithDeg
    (fun _ (x : RGNode × Option (ℕ × ℕ) × Option (Bool × ℕ × ℕ) × ℕ × ℕ) ↦
      (x, (x.1, fun c ↦ if x.1.cluster = some c then x.1.weight else 0)))
    (portCarry (rgConvergecastProtocol B C_cap H_cap))
  let P4 := portComapInputWithDeg
    (fun _ (x : (RGNode × Option (ℕ × ℕ) × Option (Bool × ℕ × ℕ) × ℕ × ℕ) × (ℕ → ℕ)) ↦
      (x, (x.1.1, fun c ↦ if x.1.1.cluster = some c && x.1.1.active then x.1.2.2.2.2 else 0)))
    (portCarry (rgConvergecastProtocol B C_cap H_cap))
  let P5 := portComapInputWithDeg
    (fun _ (x : ((RGNode × Option (ℕ × ℕ) × Option (Bool × ℕ × ℕ) × ℕ × ℕ) × (ℕ → ℕ)) × (ℕ → ℕ)) ↦
      (x.1.1, (x.1.1.1, fun c ↦
        decide (0 < x.1.2 c ∧ x.1.2 c ≤ M_thr * x.2 c))))
    (portCarry (rgBroadcastProtocol B C_cap H_cap))
  let P6 := portComapInputWithDeg
    (fun _ (x : (RGNode × Option (ℕ × ℕ) × Option (Bool × ℕ × ℕ) × ℕ × ℕ) × (ℕ → Bool)) ↦
      (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.2))
    (rgDecideUpdateProtocol B stepLvl)
  let tC := H_cap * C_cap
  portSeq (portSeq (portSeq (portSeq (portSeq P1 2 P2) 4 P3) (4 + tC) P4) (4 + tC + tC) P5)
    (4 + tC + tC + tC) P6

/-- Exact round count of a single Rozhoň–Ghaffari step (`7 + 3 * H_cap * C_cap`). -/
@[expose] def rgStepRounds (C_cap H_cap : ℕ) : ℕ :=
  4 + H_cap * C_cap + H_cap * C_cap + H_cap * C_cap + 3

theorem rgStepRounds_pos (C_cap H_cap : ℕ) : 0 < rgStepRounds C_cap H_cap := by
  dsimp only [rgStepRounds]; omega

theorem rgStepProtocol_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {x : V → WeightedClusterInput} {B C_cap H_cap i stepLvl M_thr : ℕ}
    {cfg : V → RGNode} (hinv : RGInvariant N x i stepLvl cfg)
    (hB2 : 2 < 2 ^ B)
    (hfit : ∀ u c, (cfg u).cluster = some c → c + 1 < 2 ^ B)
    (hB_w : ∀ u, 2 * (cfg u).weight + 2 < 2 ^ B)
    (hB_tot : (∑ u : V, (cfg u).weight) < 2 ^ B)
    (hC_pos : 0 < C_cap) (hH_ge : stepLvl ≤ H_cap)
    (hcong : ∀ u (p : Fin (G.degree u)), ((cfg u).edgeTrees p.val).length ≤ C_cap) (u : V) :
    (rgStepProtocol B C_cap H_cap i stepLvl M_thr).run N cfg (rgStepRounds C_cap H_cap) u =
      rgStep N i stepLvl M_thr cfg u := by
  set tC := H_cap * C_cap
  -- 1. Discover
  have h1 : (rgDiscoverProtocol B).run N cfg 2 =
      fun v ↦ (cfg v, rgBest1 N cfg v, rgBest2 N cfg v) :=
    funext fun v ↦ rgDiscover_spec N hfit v
  -- 2. PropSum
  obtain ⟨h2_fields, h2_sum⟩ := rgPropSum_spec (B := B) (i := i) N hB_w hB_tot
  let out2 := (rgPropSumProtocol B i).run N (fun v ↦ (cfg v, rgBest1 N cfg v, rgBest2 N cfg v)) 2
  -- 3. Convergecast `W`
  let valW : V → ℕ → ℕ := fun v c ↦ if (cfg v).cluster = some c then (cfg v).weight else 0
  have hvalW_supp : ∀ v c, (cfg v).treeIn c = false → valW v c = 0 := fun v c hf ↦ by
    dsimp only [valW]
    split_ifs with hcl
    · have ht := hinv.cluster_in_tree v c hcl; rw [hf] at ht; cases ht
    · rfl
  have hvalW_sum : ∀ r : V, (∑ v : V, valW v (x r).uid) < 2 ^ B := fun r ↦
    lt_of_le_of_lt (Finset.sum_le_sum fun v _ ↦ by dsimp only [valW]; split_ifs <;> omega) hB_tot
  let P3 := portComapInputWithDeg
    (fun _ (y : RGNode × Option (ℕ × ℕ) × Option (Bool × ℕ × ℕ) × ℕ × ℕ) ↦
      (y, (y.1, fun c ↦ if y.1.cluster = some c then y.1.weight else 0)))
    (portCarry (rgConvergecastProtocol B C_cap H_cap))
  let outW := (rgConvergecastProtocol B C_cap H_cap).run N (fun z ↦ (cfg z, valW z)) tC
  have houtW_root : ∀ r : V, outW r (x r).uid = rgClusterWeight cfg (x r).uid := fun r ↦
    rgConvergecast_spec N hinv hC_pos hH_ge hcong valW hvalW_supp hvalW_sum r
  have h3_fn : P3.run N out2 tC = fun v ↦ (out2 v, outW v) := by
    funext v
    dsimp only [P3, outW]
    rw [portComapInputWithDeg_run, portCarry_run]
    refine Prod.ext rfl ?_
    dsimp only
    have hin : (fun z ↦ ((out2 z).1,
        fun c ↦ if (out2 z).1.cluster = some c then (out2 z).1.weight else 0)) =
        fun z ↦ (cfg z, valW z) := by
      funext z; dsimp only [valW]; rw [(h2_fields z).1]
    rw [hin]
  -- 4. Convergecast `W_prop`
  let valP : V → ℕ → ℕ :=
    fun v c ↦ if (cfg v).cluster = some c ∧ (cfg v).active = true then (out2 v).2.2.2.2 else 0
  have hvalP_supp : ∀ v c, (cfg v).treeIn c = false → valP v c = 0 := fun v c hf ↦ by
    dsimp only [valP]
    split_ifs with hcl
    · have ht := hinv.cluster_in_tree v c hcl.1; rw [hf] at ht; cases ht
    · rfl
  have hvalP_sum : ∀ r : V, (∑ v : V, valP v (x r).uid) < 2 ^ B := fun r ↦ by
    have heq : (∑ v : V, valP v (x r).uid) = rgPropWeight N i cfg (x r).uid := h2_sum (x r).uid
    rw [heq]
    exact lt_of_le_of_lt (Finset.sum_le_sum fun v _ ↦ by split_ifs <;> omega) hB_tot
  let P4 := portComapInputWithDeg
    (fun _ (y : (RGNode × Option (ℕ × ℕ) × Option (Bool × ℕ × ℕ) × ℕ × ℕ) × (ℕ → ℕ)) ↦
      (y, (y.1.1, fun c ↦ if y.1.1.cluster = some c && y.1.1.active then y.1.2.2.2.2 else 0)))
    (portCarry (rgConvergecastProtocol B C_cap H_cap))
  let outP := (rgConvergecastProtocol B C_cap H_cap).run N (fun z ↦ (cfg z, valP z)) tC
  have houtP_root : ∀ r : V, outP r (x r).uid = rgPropWeight N i cfg (x r).uid := fun r ↦
    (rgConvergecast_spec N hinv hC_pos hH_ge hcong valP hvalP_supp hvalP_sum r).trans
      (h2_sum (x r).uid)
  have h4_fn : P4.run N (fun z ↦ (out2 z, outW z)) tC = fun v ↦ ((out2 v, outW v), outP v) := by
    funext v
    dsimp only [P4, outP]
    rw [portComapInputWithDeg_run, portCarry_run]
    congr 1; congr 1; funext z
    dsimp only [Function.comp_apply, valP]
    rw [(h2_fields z).1]
    congr 1; funext c
    by_cases h1 : (cfg z).cluster = some c <;> by_cases h2 : (cfg z).active = true <;>
      simp [h1, h2]
  -- 5. Broadcast `accept`
  let initAcc : V → ℕ → Bool :=
    fun v c ↦ decide (0 < outW v c ∧ outW v c ≤ M_thr * outP v c)
  let P5 := portComapInputWithDeg
    (fun _ (y : ((RGNode × Option (ℕ × ℕ) × Option (Bool × ℕ × ℕ) × ℕ × ℕ) × (ℕ → ℕ)) ×
        (ℕ → ℕ)) ↦
      (y.1.1, (y.1.1.1, fun c ↦ decide (0 < y.1.2 c ∧ y.1.2 c ≤ M_thr * y.2 c))))
    (portCarry (rgBroadcastProtocol B C_cap H_cap))
  let accFlag := (rgBroadcastProtocol B C_cap H_cap).run N (fun z ↦ (cfg z, initAcc z)) tC
  have h5_fn : P5.run N (fun z ↦ ((out2 z, outW z), outP z)) tC = fun v ↦ (out2 v, accFlag v) := by
    funext v
    dsimp only [P5, accFlag]
    rw [portComapInputWithDeg_run, portCarry_run]
    refine Prod.ext rfl ?_
    dsimp only
    have hin : (fun z ↦ ((out2 z).1,
        fun c ↦ decide (0 < outW z c ∧ outW z c ≤ M_thr * outP z c))) =
        fun z ↦ (cfg z, initAcc z) := by
      funext z; dsimp only [initAcc]; rw [(h2_fields z).1]
    rw [hin]
  -- Compose all 6 stages cleanly!
  have h12 : (portSeq (rgDiscoverProtocol B) 2 (rgPropSumProtocol B i)).run N cfg 4 = out2 :=
    funext fun v ↦ by rw [show (4 : ℕ) = 2 + 2 from rfl, portSeq_run, h1]
  have h123 : (portSeq (portSeq (rgDiscoverProtocol B) 2 (rgPropSumProtocol B i)) 4 P3).run N
      cfg (4 + tC) = fun v ↦ (out2 v, outW v) :=
    funext fun v ↦ by rw [portSeq_run, h12]; exact congrFun h3_fn v
  have h1234 : (portSeq (portSeq (portSeq (rgDiscoverProtocol B) 2 (rgPropSumProtocol B i)) 4 P3)
      (4 + tC) P4).run N cfg (4 + tC + tC) = fun v ↦ ((out2 v, outW v), outP v) :=
    funext fun v ↦ by rw [portSeq_run, h123]; exact congrFun h4_fn v
  have h12345 : (portSeq (portSeq (portSeq (portSeq (rgDiscoverProtocol B) 2
      (rgPropSumProtocol B i)) 4 P3) (4 + tC) P4) (4 + tC + tC) P5).run N
      cfg (4 + tC + tC + tC) = fun v ↦ (out2 v, accFlag v) :=
    funext fun v ↦ by rw [portSeq_run, h1234]; exact congrFun h5_fn v
  dsimp only [rgStepProtocol, rgStepRounds]
  rw [portSeq_run]
  change (portComapInputWithDeg
    (fun _ (y : (RGNode × Option (ℕ × ℕ) × Option (Bool × ℕ × ℕ) × ℕ × ℕ) × (ℕ → Bool)) ↦
      (y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2.1, y.2))
    (rgDecideUpdateProtocol B stepLvl)).run N
      ((portSeq (portSeq (portSeq (portSeq (rgDiscoverProtocol B) 2
        (rgPropSumProtocol B i)) 4 P3) (4 + tC) P4) (4 + tC + tC) P5).run N
        cfg (4 + tC + tC + tC)) 3 u = _
  rw [h12345, portComapInputWithDeg_run]
  have hin6 :
      (fun v ↦ ((out2 v).1, (out2 v).2.1, (out2 v).2.2.1, (out2 v).2.2.2.1, accFlag v)) =
      (fun v ↦ (cfg v, rgBest1 N cfg v, rgPropChoice N i cfg v,
        rgMidSum N i cfg v, accFlag v)) := by
    funext v
    obtain ⟨f1, f2, f3, f4⟩ := h2_fields v
    rw [f1, f2, f3, f4]
  rw [hin6]
  refine rgDecideUpdate_spec N hB2 hfit hinv.pos_weight accFlag (fun v c hcl _ ↦ ?_) u
  obtain ⟨r, hr⟩ := hinv.cluster_uid v c hcl
  subst hr
  have hv_in := hinv.cluster_in_tree v (x r).uid hcl
  dsimp only [accFlag, tC]
  rw [rgBroadcast_spec N hinv hB2 hC_pos hH_ge hcong initAcc r v hv_in]
  dsimp only [initAcc]
  rw [rgAccept_eq, houtW_root r, houtP_root r]

/-! ### Full `b`-Phase Deterministic Clustering Protocol & Lemma 4.3 (`clustering:det`) -/

/-- Number of bit-phases `b = c_id * clog₂(n + 2) + 1`. -/
@[expose] def clusteringDetPhases (n c_id : ℕ) : ℕ :=
  c_id * Nat.clog 2 (n + 2) + 1

/-- Proposal acceptance threshold `M_thr = max 4 ⌈2 b / lam⌉₊`. -/
@[expose] noncomputable def clusteringDetThreshold (n c_id : ℕ) (lam : ℝ) : ℕ :=
  max 4 (Nat.ceil (2 * (clusteringDetPhases n c_id : ℝ) / lam))

/-- Steps per bit-phase `S_steps = M_thr * (2 * clog₂(n + 2))`. -/
@[expose] noncomputable def clusteringDetSteps (n c_id : ℕ) (lam : ℝ) : ℕ :=
  clusteringDetThreshold n c_id lam * (2 * Nat.clog 2 (n + 2))

/-- Routing congestion `c_rg = 2 * b = O(log n)` for Lemma 4.3. -/
@[expose] def clusteringDetCongestion (n c_id : ℕ) : ℕ :=
  2 * clusteringDetPhases n c_id

/-- Routing tree height `d_rg = 2 * b * S_steps = O(log³ n / lam)` for Lemma 4.3. -/
@[expose] noncomputable def clusteringDetHeight (n c_id : ℕ) (lam : ℝ) : ℕ :=
  2 * clusteringDetPhases n c_id * clusteringDetSteps n c_id lam

/-- `clusteringDetCongestion n c_id` is strictly positive. -/
theorem clusteringDetCongestion_pos (n c_id : ℕ) : 0 < clusteringDetCongestion n c_id := by
  dsimp only [clusteringDetCongestion, clusteringDetPhases]; omega

/-- `clusteringDetHeight n c_id lam` is strictly positive. -/
theorem clusteringDetHeight_pos (n c_id : ℕ) (lam : ℝ) :
    0 < clusteringDetHeight n c_id lam := by
  dsimp only [clusteringDetHeight, clusteringDetPhases, clusteringDetSteps, clusteringDetThreshold]
  have hL : 1 ≤ Nat.clog 2 (n + 2) := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hp : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hp; omega
  have hM : 4 ≤ max 4 (Nat.ceil (2 * ((c_id * Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) / lam)) :=
    le_max_left 4 _
  exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.mul_pos (by omega) (by omega))

/-- Exact round count of `clusteringDetProtocol`. -/
@[expose] noncomputable def clusteringDetRounds (n c_id : ℕ) (lam : ℝ) : ℕ :=
  clusteringDetPhases n c_id * clusteringDetSteps n c_id lam *
    rgStepRounds (clusteringDetCongestion n c_id) (clusteringDetHeight n c_id lam)

/-- Deterministic `O(log n)`-bit `CONGEST` protocol for **Lemma 4.3** (`clustering:det`). -/
@[expose] noncomputable def clusteringDetProtocol (n c_id : ℕ) (lam : ℝ) :=
  let B := diameterApproxBandwidth n c_id
  let M_thr := clusteringDetThreshold n c_id lam
  let S_steps := clusteringDetSteps n c_id lam
  let C_cap := clusteringDetCongestion n c_id
  let H_cap := clusteringDetHeight n c_id lam
  let T_step := rgStepRounds C_cap H_cap
  let stepProto (idx : ℕ) :=
    let i := idx / S_steps
    let s := idx % S_steps
    portComapInputWithDeg
      (fun _ (node : RGNode) ↦ if s = 0 then rgStartPhase i node else node)
      (rgStepProtocol B C_cap H_cap i (2 * idx) M_thr)
  portMapOutput (fun node : RGNode ↦ LocalClusteringOutput.mk node.cluster node.edgeTrees)
    (portComapInputWithDeg rgInitNode (portIndexedLoop T_step stepProto))

/-- Exact specification of `clusteringDetProtocol` (used in Lemma 4.3 and Theorem 1.3). -/
theorem clusteringDetProtocol_spec {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
    {n c_id : ℕ} {lam : ℝ} (hcard : Fintype.card V = n) (hn_pos : 0 < n)
    (hlam0 : 0 < lam) {uid : V → ℕ} (huid : ValidIDs c_id uid)
    {w : Sym2 V → ℝ} (hw01 : ∀ e ∈ G.edgeFinset, w e = 0 ∨ w e = 1) :
    let out := (clusteringDetProtocol n c_id lam).run N
      (mkWeightedClusterInput N uid w) (clusteringDetRounds n c_id lam)
    ∃ RC : RoutableClustering G (clusteringDetCongestion n c_id)
        (clusteringDetHeight n c_id lam),
      IsLambdaDense G w (1 - lam) RC.cluster ∧
      IsHopSeparated G 3 RC.cluster ∧
      (∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id) ∧
      RealizesRoutableClustering N RC out := by
  set B := diameterApproxBandwidth n c_id
  set L := Nat.clog 2 (n + 2)
  set b := clusteringDetPhases n c_id
  set M_thr := clusteringDetThreshold n c_id lam
  set S_steps := clusteringDetSteps n c_id lam
  set C_cap := clusteringDetCongestion n c_id
  set H_cap := clusteringDetHeight n c_id lam
  set T_step := rgStepRounds C_cap H_cap
  let x := mkWeightedClusterInput N uid w
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hp : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hp; omega
  have hM4 : 4 ≤ M_thr := le_max_left 4 _
  have hM1 : 1 ≤ M_thr := by omega
  have hS_pos : 0 < S_steps := Nat.mul_pos hM1 (by omega)
  have hC_pos : 0 < C_cap := by
    dsimp only [C_cap, clusteringDetCongestion, b, clusteringDetPhases]; omega
  have hb_fit : (n + 2) ^ c_id ≤ 2 ^ b := by
    have h1 := pow_le_two_pow_mul_clog n c_id
    exact h1.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hM_ge : 2 * (b : ℝ) / lam ≤ (M_thr : ℝ) :=
    (Nat.le_ceil (2 * (b : ℝ) / lam)).trans
      (Nat.cast_le.2 (le_max_right 4 (Nat.ceil (2 * (b : ℝ) / lam))))
  have hB_fit : (n + 2) ^ c_id + 1 ≤ 2 ^ B := diameterApproxBandwidth_fits_cid n c_id
  have hB_n2 : (n + 2) ^ 4 ≤ 2 ^ B := by
    have hn2 : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    have h4 : (n + 2) ^ 4 ≤ (2 ^ L) ^ 4 := Nat.pow_le_pow_left hn2 4
    have h4eq : (2 ^ L) ^ 4 = 2 ^ (4 * L) := by rw [← pow_mul, mul_comm]
    have hle : 4 * L ≤ B := by dsimp only [B]; rw [diameterApproxBandwidth_eq]; nlinarith
    exact h4.trans (h4eq ▸ Nat.pow_le_pow_right (by decide) hle)
  have hB2 : 2 < 2 ^ B := by
    have : 2 < (n + 2) ^ 4 := by
      have h1 : 2 ≤ n + 2 := by omega
      have h2 : 16 ≤ (n + 2) ^ 4 := by calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left h1 4
      omega
    omega
  have hsum_lt_B : (∑ v : V, nodeWeightOf (G.degree v) (x v).edgeWeight) < 2 ^ B := by
    have hle : (∑ v : V, nodeWeightOf (G.degree v) (x v).edgeWeight) ≤ n * n := by
      calc (∑ v : V, nodeWeightOf (G.degree v) (x v).edgeWeight)
          ≤ ∑ _v : V, n := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have h1 := nodeWeightOf_le (G.degree v) (x v).edgeWeight
            have h2 : G.degree v ≤ n := by
              rw [← hcard, ← Finset.card_univ]
              exact Finset.card_le_card (Finset.subset_univ (G.neighborFinset v))
            omega
        _ = n * n := by simp [hcard]
    have hlt : n * n < (n + 2) ^ 4 := by
      have : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
      nlinarith
    omega
  have h2w_lt_B : ∀ v : V, 2 * nodeWeightOf (G.degree v) (x v).edgeWeight + 2 < 2 ^ B := by
    intro v
    have h1 := nodeWeightOf_le (G.degree v) (x v).edgeWeight
    have h2 : G.degree v ≤ n := by
      rw [← hcard, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ (G.neighborFinset v))
    have hlt : 2 * n + 2 < (n + 2) ^ 4 := by
      have : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
      nlinarith
    omega
  -- Show `portIndexedLoop` executes `rgRunAll N M_thr S_steps x b` bit-for-bit!
  let stepProto (idx : ℕ) :=
    let i := idx / S_steps
    let s := idx % S_steps
    portComapInputWithDeg
      (fun _ (node : RGNode) ↦ if s = 0 then rgStartPhase i node else node)
      (rgStepProtocol B C_cap H_cap i (2 * idx) M_thr)
  let initCfg := fun v : V ↦ rgInitNode (G.degree v) (x v)
  let cur : ℕ → V → RGNode := Nat.rec initCfg (fun m c ↦ (stepProto m).run N c T_step)
  -- Track phase-by-phase equality + invariant + congestion `≤ 2 * k ≤ C_cap`!
  have hsim : ∀ k ≤ b,
      cur (k * S_steps) = rgRunAll N M_thr S_steps x k ∧
      RGInvariant N x k (2 * (k * S_steps)) (rgRunAll N M_thr S_steps x k) ∧
      ∀ v (p : Fin (G.degree v)),
        ((rgRunAll N M_thr S_steps x k v).edgeTrees p.val).length ≤ 2 * k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by rw [Nat.zero_mul]; rfl,
        by rw [rgRunAll_zero, zero_mul, mul_zero]; exact rgInitNode_inv N x huid.1,
        fun v p ↦ by rw [rgRunAll_zero]; simp [rgInitNode_edgeTrees]⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨hcur_k, hinv_k, hcong_k⟩ := ih (by omega)
      -- Inner induction on `s ≤ S_steps` inside phase `k`:
      have hinner : ∀ s ≤ S_steps,
          (s = 0 → cur (k * S_steps) = rgRunAll N M_thr S_steps x k) ∧
          (0 < s → cur (k * S_steps + s) =
            rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k) s) ∧
          RGInvariant N x k (2 * (k * S_steps + s))
            (rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k) s) ∧
          ∀ v (p : Fin (G.degree v)),
            ((rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k) s v).edgeTrees
              p.val).length ≤ C_cap := by
        intro s
        induction s with
        | zero =>
          intro _
          refine ⟨fun _ ↦ hcur_k, fun h ↦ by omega,
            by rw [rgRunPhasePrefix_zero, add_zero]
               exact rgStartPhase_inv N x hinv_k hinv_k.prefix_sep,
            fun v p ↦ (hcong_k v p).trans (by dsimp only [C_cap, clusteringDetCongestion]; omega)⟩
        | succ s ihs =>
          intro hs_le
          obtain ⟨hs0, hspos, hinv_s, hcong_s⟩ := ihs (by omega)
          have hs_lt : s < S_steps := by omega
          have hidx_div : (k * S_steps + s) / S_steps = k := by
            rw [Nat.mul_comm, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hs_lt, add_zero]
          have hidx_mod : (k * S_steps + s) % S_steps = s := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs_lt]
          let cfg_s := rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k) s
          have hpre_eq :
              (fun v ↦ if s = 0 then rgStartPhase k (cur (k * S_steps + s) v)
                else cur (k * S_steps + s) v) = cfg_s := by
            funext v
            by_cases hz : s = 0
            · subst hz; rw [ite_eq_left rfl, add_zero, hs0 rfl]; rfl
            · rw [ite_eq_right hz, hspos (Nat.pos_of_ne_zero hz)]
          have hfit_s : ∀ v cid, (cfg_s v).cluster = some cid → cid + 1 < 2 ^ B := by
            intro v cid hcl
            obtain ⟨r, hr⟩ := hinv_s.cluster_uid v cid hcl
            have hlt : uid r < (n + 2) ^ c_id := by simpa only [← hcard] using huid.2 r
            have hr' : uid r = cid := hr
            omega
          have hBw_s : ∀ v, 2 * (cfg_s v).weight + 2 < 2 ^ B := fun v ↦ by
            rw [(hinv_s.static v).2.2]; exact h2w_lt_B v
          have hBtot_s : (∑ v : V, (cfg_s v).weight) < 2 ^ B := by
            have heq : (∑ v : V, (cfg_s v).weight) =
                ∑ v : V, nodeWeightOf (G.degree v) (x v).edgeWeight :=
              Finset.sum_congr rfl fun v _ ↦ (hinv_s.static v).2.2
            rw [heq]; exact hsum_lt_B
          have hH_le : 2 * (k * S_steps + s) ≤ H_cap := by
            have hH_eq : H_cap = 2 * (b * S_steps) := by
              dsimp only [H_cap, clusteringDetHeight, b, S_steps]; ring
            have h1 : (k + 1) * S_steps ≤ b * S_steps := Nat.mul_le_mul_right S_steps hk_le
            have h2 : (k + 1) * S_steps = k * S_steps + S_steps := by ring
            omega
          have hstep_eq : cur (k * S_steps + (s + 1)) =
              rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k) (s + 1) := by
            funext v
            rw [← Nat.add_assoc]
            change (stepProto (k * S_steps + s)).run N (cur (k * S_steps + s)) T_step v = _
            dsimp only [stepProto]
            rw [hidx_div, hidx_mod, portComapInputWithDeg_run, hpre_eq]
            exact rgStepProtocol_spec N hinv_s hB2 hfit_s hBw_s hBtot_s hC_pos hH_le
              hcong_s v
          have hinv_s1 : RGInvariant N x k (2 * (k * S_steps + (s + 1)))
              (rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k) (s + 1)) := by
            have heq : 2 * (k * S_steps + (s + 1)) = 2 * (k * S_steps + s) + 2 := by ring
            rw [heq]; exact rgStep_inv N x hinv_s
          -- Prove congestion stays `≤ 2 * (k + 1) ≤ C_cap` at every intermediate step `s + 1`!
          have hcong_s1 : ∀ v (p : Fin (G.degree v)),
              ((rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k)
                (s + 1) v).edgeTrees p.val).length ≤ C_cap := by
            intro v p
            -- `edgeTrees` only grows during phase `k`.
            have hmono : ∀ t₁ t₂ (h : t₁ ≤ t₂) (c : ℕ),
                c ∈ (rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k)
                  t₁ v).edgeTrees p.val →
                c ∈ (rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k)
                  t₂ v).edgeTrees p.val := by
              intro t₁ t₂ hle c hc
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
              induction d with
              | zero => simpa using hc
              | succ d ihd =>
                rw [← Nat.add_assoc]
                have hprev := ihd (Nat.le_add_right t₁ d)
                rw [rgRunPhasePrefix_succ, rgStep_edgeTrees]
                have hmem_opt : ∀ oc l, c ∈ l → c ∈ insertOptNatUnique oc l := fun oc l hl ↦ by
                  cases oc with
                  | none => exact hl
                  | some c₀ => exact mem_insertNatUnique.2 (Or.inr hl)
                exact hmem_opt _ _ (hmem_opt _ _ hprev)
            have hinv_end : RGInvariant N x k (2 * (k * S_steps + S_steps))
                (rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k) S_steps) := by
              have hstep_all : ∀ t, RGInvariant N x k (2 * (k * S_steps + t))
                  (rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k) t) := by
                intro t; induction t with
                | zero =>
                  rw [rgRunPhasePrefix_zero, add_zero]
                  exact rgStartPhase_inv N x hinv_k hinv_k.prefix_sep
                | succ t iht =>
                  have heq : 2 * (k * S_steps + (t + 1)) = 2 * (k * S_steps + t) + 2 := by ring
                  rw [heq]; exact rgStep_inv N x iht
              exact hstep_all S_steps
            have hnd1 := ((hinv_s1.edge_trees v p).1).imp fun h ↦ Nat.ne_of_lt h
            have hnd2 := ((hinv_end.edge_trees v p).1).imp fun h ↦ Nat.ne_of_lt h
            have hsub : ((rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k)
                (s + 1) v).edgeTrees p.val).toFinset ⊆
                ((rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k)
                S_steps v).edgeTrees p.val).toFinset := fun c hc ↦
              List.mem_toFinset.2 (hmono (s + 1) S_steps hs_le c (List.mem_toFinset.1 hc))
            have hle_end :
                ((rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k)
                  (s + 1) v).edgeTrees p.val).length ≤
                ((rgRunPhase N k M_thr S_steps (rgRunAll N M_thr S_steps x k)
                  v).edgeTrees p.val).length := by
              rw [← List.toFinset_card_of_nodup hnd1]
              change _ ≤ ((rgRunPhasePrefix N k M_thr S_steps (rgRunAll N M_thr S_steps x k)
                S_steps v).edgeTrees p.val).length
              rw [← List.toFinset_card_of_nodup hnd2]
              exact Finset.card_le_card hsub
            have hgrow := rgRunPhase_edgeTrees_growth (M_thr := M_thr) N x hinv_k v p
            have h2k := hcong_k v p
            dsimp only [C_cap, clusteringDetCongestion]; omega
          exact ⟨fun h ↦ by omega, fun _ ↦ hstep_eq, hinv_s1, hcong_s1⟩
      obtain ⟨_, hcur_end, hinv_end_pre, _⟩ := hinner S_steps le_rfl
      have hmul_eq : (k + 1) * S_steps = k * S_steps + S_steps := by ring
      rw [← hmul_eq] at hinv_end_pre
      have hcur_next : cur ((k + 1) * S_steps) = rgRunAll N M_thr S_steps x (k + 1) := by
        rw [hmul_eq]; exact hcur_end hS_pos
      have hsep_next := rgRunPhase_bit_sep N x hcard hM1 hinv_k
      have hinv_next : RGInvariant N x (k + 1) (2 * ((k + 1) * S_steps))
          (rgRunAll N M_thr S_steps x (k + 1)) :=
        { static := hinv_end_pre.static
          pos_weight := hinv_end_pre.pos_weight
          cluster_uid := hinv_end_pre.cluster_uid
          tree_uid := hinv_end_pre.tree_uid
          active_blue := fun v hact ↦ by
            have hf := rgRunPhase_all_inactive N x hcard hM1 hinv_k v
            change (rgRunPhase N k M_thr (M_thr * (2 * Nat.clog 2 (n + 2)))
              (rgRunAll N M_thr S_steps x k) v).active = true at hact
            rw [hf] at hact; cases hact
          active_sync := hinv_end_pre.active_sync
          cluster_in_tree := hinv_end_pre.cluster_in_tree
          tree_root := hinv_end_pre.tree_root
          tree_out := hinv_end_pre.tree_out
          tree_parent := hinv_end_pre.tree_parent
          tree_level_le := hinv_end_pre.tree_level_le
          edge_trees := hinv_end_pre.edge_trees
          prefix_sep := hsep_next }
      have hcong_next : ∀ v (p : Fin (G.degree v)),
          ((rgRunAll N M_thr S_steps x (k + 1) v).edgeTrees p.val).length ≤ 2 * (k + 1) :=
        fun v p ↦ (rgRunPhase_edgeTrees_growth N x hinv_k v p).trans (by have := hcong_k v p; omega)
      exact ⟨hcur_next, hinv_next, hcong_next⟩
  -- Output of `clusteringDetProtocol` matches `rgRunAll`!
  have hout_eq :
      (clusteringDetProtocol n c_id lam).run N x (clusteringDetRounds n c_id lam) =
      fun u ↦ LocalClusteringOutput.mk (rgRunAll N M_thr S_steps x b u).cluster
        (rgRunAll N M_thr S_steps x b u).edgeTrees := by
    funext u
    dsimp only [clusteringDetProtocol, clusteringDetRounds]
    rw [portMapOutput_run, portComapInputWithDeg_run,
      portIndexedLoop_run N (rgStepRounds_pos C_cap H_cap) stepProto initCfg (b * S_steps) u]
    have hcur_b := (hsim b le_rfl).1
    have hval := congrFun hcur_b u
    change LocalClusteringOutput.mk (cur (b * S_steps) u).cluster
      (cur (b * S_steps) u).edgeTrees = _
    rw [hval]
  rw [hout_eq]
  exact rgRunAll_spec N hcard hn_pos huid hb_fit hM1 hlam0 hM_ge hw01

/-- Explicit asymptotic bounds for Lemma 4.3 (`clusteringDetCongestion`, `clusteringDetHeight`,
`clusteringDetRounds`). -/
theorem clusteringDet_bounds (n c_id : ℕ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let L := Nat.clog 2 (n + 2)
    (clusteringDetCongestion n c_id : ℝ) ≤ 2 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) ∧
    (clusteringDetHeight n c_id lam : ℝ) ≤
      20 * ((c_id + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 3 / lam ∧
    (clusteringDetRounds n c_id lam : ℝ) ≤
      1270 * ((c_id + 1 : ℕ) : ℝ) ^ 5 * (L : ℝ) ^ 7 / lam ^ 2 := by
  set L := Nat.clog 2 (n + 2)
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hp : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hp; omega
  have hL_R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hc1_R : (1 : ℝ) ≤ ((c_id + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ c_id + 1)
  set b := clusteringDetPhases n c_id
  have hb_le : (b : ℝ) ≤ ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) := by
    have hnat : b ≤ (c_id + 1) * L := by
      dsimp only [b, clusteringDetPhases]; nlinarith
    exact_mod_cast hnat
  have h1_inv : (1 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam0]; linarith
  set M_thr := clusteringDetThreshold n c_id lam
  have hM_le : (M_thr : ℝ) ≤ 5 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) / lam := by
    have hceil_lt : (Nat.ceil (2 * (b : ℝ) / lam) : ℝ) < 2 * (b : ℝ) / lam + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmax_le : (M_thr : ℝ) ≤ max (4 : ℝ) (Nat.ceil (2 * (b : ℝ) / lam) : ℝ) := by
      dsimp only [M_thr, clusteringDetThreshold]; exact_mod_cast le_rfl
    refine hmax_le.trans (max_le ?_ ?_)
    · rw [le_div_iff₀ hlam0]
      have hprod : (1 : ℝ) ≤ ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) := by nlinarith
      nlinarith
    · have h2b : 2 * (b : ℝ) / lam ≤ 2 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) / lam := by
        rw [div_le_div_iff_of_pos_right hlam0]; linarith
      have h1le : (1 : ℝ) ≤ 3 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) / lam := by
        rw [le_div_iff₀ hlam0]
        have hprod : (1 : ℝ) ≤ ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) := by nlinarith
        nlinarith
      have hadd : 2 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) / lam +
          3 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) / lam =
          5 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) / lam := by ring
      linarith
  set S_steps := clusteringDetSteps n c_id lam
  have hS_le : (S_steps : ℝ) ≤ 10 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 / lam := by
    have h1 : (S_steps : ℝ) = (M_thr : ℝ) * (2 * (L : ℝ)) := by
      dsimp only [S_steps, clusteringDetSteps, M_thr]; push_cast; ring
    rw [h1]
    have hm := mul_le_mul_of_nonneg_right hM_le (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))
    have heq : 5 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) / lam * (2 * (L : ℝ)) =
        10 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 / lam := by ring
    linarith
  have hC_le : (clusteringDetCongestion n c_id : ℝ) ≤ 2 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) := by
    have h1 : (clusteringDetCongestion n c_id : ℝ) = 2 * (b : ℝ) := by
      dsimp only [clusteringDetCongestion, b]; push_cast; ring
    linarith
  have hH_le : (clusteringDetHeight n c_id lam : ℝ) ≤
      20 * ((c_id + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 3 / lam := by
    have h1 : (clusteringDetHeight n c_id lam : ℝ) = 2 * (b : ℝ) * (S_steps : ℝ) := by
      dsimp only [clusteringDetHeight, b, S_steps]; push_cast; ring
    rw [h1]
    have hm := mul_le_mul (by linarith : 2 * (b : ℝ) ≤ 2 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ))
      hS_le (by positivity) (by positivity)
    have heq : (2 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ)) *
        (10 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 / lam) =
        20 * ((c_id + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 3 / lam := by ring
    linarith
  refine ⟨hC_le, hH_le, ?_⟩
  -- Bound `clusteringDetRounds = b * S_steps * (7 + 3 * H_cap * C_cap)`.
  have hbS_le : ((b * S_steps : ℕ) : ℝ) ≤ 10 * ((c_id + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 3 / lam := by
    rw [Nat.cast_mul]
    have hm := mul_le_mul hb_le hS_le (by positivity) (by positivity)
    have heq : (((c_id + 1 : ℕ) : ℝ) * (L : ℝ)) *
        (10 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 / lam) =
        10 * ((c_id + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 3 / lam := by ring
    linarith
  have hHC_le :
      (clusteringDetHeight n c_id lam : ℝ) * (clusteringDetCongestion n c_id : ℝ) ≤
        40 * ((c_id + 1 : ℕ) : ℝ) ^ 3 * (L : ℝ) ^ 4 / lam := by
    have hm := mul_le_mul hH_le hC_le (by positivity) (by positivity)
    have heq : (20 * ((c_id + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 3 / lam) *
        (2 * ((c_id + 1 : ℕ) : ℝ) * (L : ℝ)) =
        40 * ((c_id + 1 : ℕ) : ℝ) ^ 3 * (L : ℝ) ^ 4 / lam := by ring
    linarith
  have hTstep_le :
      (rgStepRounds (clusteringDetCongestion n c_id) (clusteringDetHeight n c_id lam) : ℝ) ≤
        127 * ((c_id + 1 : ℕ) : ℝ) ^ 3 * (L : ℝ) ^ 4 / lam := by
    have h1 :
        (rgStepRounds (clusteringDetCongestion n c_id) (clusteringDetHeight n c_id lam) : ℝ) =
        7 + 3 * ((clusteringDetHeight n c_id lam : ℝ) * (clusteringDetCongestion n c_id : ℝ)) := by
      dsimp only [rgStepRounds]; push_cast; ring
    have h7_le : (7 : ℝ) ≤ 7 * ((c_id + 1 : ℕ) : ℝ) ^ 3 * (L : ℝ) ^ 4 / lam := by
      rw [le_div_iff₀ hlam0]
      have hp1 : (1 : ℝ) ≤ ((c_id + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ hc1_R
      have hp2 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL_R
      nlinarith
    have h3_le : 3 * ((clusteringDetHeight n c_id lam : ℝ) * (clusteringDetCongestion n c_id : ℝ)) ≤
        120 * ((c_id + 1 : ℕ) : ℝ) ^ 3 * (L : ℝ) ^ 4 / lam := by
      have hm := mul_le_mul_of_nonneg_left hHC_le (by norm_num : (0 : ℝ) ≤ 3)
      have heq : 3 * (40 * ((c_id + 1 : ℕ) : ℝ) ^ 3 * (L : ℝ) ^ 4 / lam) =
          120 * ((c_id + 1 : ℕ) : ℝ) ^ 3 * (L : ℝ) ^ 4 / lam := by ring
      linarith
    have hadd : 7 * ((c_id + 1 : ℕ) : ℝ) ^ 3 * (L : ℝ) ^ 4 / lam +
        120 * ((c_id + 1 : ℕ) : ℝ) ^ 3 * (L : ℝ) ^ 4 / lam =
        127 * ((c_id + 1 : ℕ) : ℝ) ^ 3 * (L : ℝ) ^ 4 / lam := by ring
    linarith
  have hcast : (clusteringDetRounds n c_id lam : ℝ) =
      ((b * S_steps : ℕ) : ℝ) *
        (rgStepRounds (clusteringDetCongestion n c_id) (clusteringDetHeight n c_id lam) : ℝ) := by
    dsimp only [clusteringDetRounds, b, S_steps]; push_cast; ring
  rw [hcast]
  have hm := mul_le_mul hbS_le hTstep_le (by positivity) (by positivity)
  have heq : (10 * ((c_id + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 3 / lam) *
      (127 * ((c_id + 1 : ℕ) : ℝ) ^ 3 * (L : ℝ) ^ 4 / lam) =
      1270 * ((c_id + 1 : ℕ) : ℝ) ^ 5 * (L : ℝ) ^ 7 / lam ^ 2 := by ring
  linarith

/-- **Lemma 4.3 (`clustering:det`)** (Faour–Kuhn 2020):
For any `{0, 1}`-edge-weighted `n`-node graph `G` (`n > 0`) and any `lam ∈ (0, 1]`, there is a
deterministic `O(log n)`-bit `CONGEST` algorithm running in `poly(log n / lam)` rounds that
computes a `(1 - lam)`-dense, `3`-hop separated, `(O(log n), O(log³ n / lam))`-routable clustering
of `G`. -/
theorem clustering_det (n c_id : ℕ) (hn : 0 < n) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ (B c d : ℕ) (S : Type) (P : CongestProtocol B WeightedClusterInput S LocalClusteringOutput)
      (T : ℕ),
      0 < c ∧ 0 < d ∧
      B ≤ (c_id + 4) * Nat.clog 2 (n + 2) ∧
      (c : ℝ) ≤ 2 * ((c_id + 1 : ℕ) : ℝ) * (Nat.clog 2 (n + 2) : ℝ) ∧
      (d : ℝ) ≤ 20 * ((c_id + 1 : ℕ) : ℝ) ^ 2 * (Nat.clog 2 (n + 2) : ℝ) ^ 3 / lam ∧
      (T : ℝ) ≤ 1270 * ((c_id + 1 : ℕ) : ℝ) ^ 5 * (Nat.clog 2 (n + 2) : ℝ) ^ 7 / lam ^ 2 ∧
      ∀ {V : Type*} [Fintype V] (_hcard : Fintype.card V = n)
        (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
        (uid : V → ℕ) (_huid : ValidIDs c_id uid)
        (w : Sym2 V → ℝ) (_hw01 : ∀ e ∈ G.edgeFinset, w e = 0 ∨ w e = 1),
        ∃ RC : RoutableClustering G c d,
          IsLambdaDense G w (1 - lam) RC.cluster ∧
          IsHopSeparated G 3 RC.cluster ∧
          (∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id) ∧
          RealizesRoutableClustering N RC
            (P.run N (mkWeightedClusterInput N uid w) T) := by
  obtain ⟨hc_bd, hd_bd, hT_bd⟩ := clusteringDet_bounds n c_id hlam0 hlam1
  have hL1 : 1 ≤ Nat.clog 2 (n + 2) := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hp : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hp; omega
  have hc_pos : 0 < clusteringDetCongestion n c_id := by
    dsimp only [clusteringDetCongestion, clusteringDetPhases]; omega
  have hd_pos : 0 < clusteringDetHeight n c_id lam := by
    dsimp only [clusteringDetHeight, clusteringDetPhases,
      clusteringDetSteps, clusteringDetThreshold]
    have hM : 4 ≤ max 4 (Nat.ceil (2 * ((c_id * Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) / lam)) :=
      le_max_left 4 _
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.mul_pos (by omega) (by omega))
  exact ⟨diameterApproxBandwidth n c_id, clusteringDetCongestion n c_id,
    clusteringDetHeight n c_id lam, _, clusteringDetProtocol n c_id lam,
    clusteringDetRounds n c_id lam, hc_pos, hd_pos, le_rfl, hc_bd, hd_bd, hT_bd,
    fun hcard _ _ _ N _uid huid _w hw01 ↦
      clusteringDetProtocol_spec N hcard hn hlam0 huid hw01⟩

end Papers.arxiv_2011_10014
