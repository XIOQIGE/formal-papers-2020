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
public import Papers.arxiv_2011_10014.ClusteringRandGeom
public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.Model

import Mathlib.Data.Nat.Log
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Shifted-Distance MPX Flood Protocol

Implements the deterministic `(r + 2)`-round MPX shifted-distance flood + 1-round boundary shrink
+ 1-round parent-edge notification protocol `mpxDetProtocol` and proves `mpxDet_spec`, producing
a `3`-hop separated `(1, r)`-routable clustering with exact boundary characterization.

## Main definitions

* `Papers.arxiv_2011_10014.mpxArrTime`, `mpxWinner`: shifted arrival time and winning center.
* `Papers.arxiv_2011_10014.MpxDetState`, `mpxDetProtocol`: `(r + 2)`-round deterministic MPX
  flood, shrink, and parent-notify `CONGEST` protocol.

## Main results

* `Papers.arxiv_2011_10014.mpxWinner_spec`, `mpxWinner_of_pred`: optimality and subpath
  consistency of shifted-distance winners.
* `Papers.arxiv_2011_10014.mpxDet_spec`: deterministic `3`-hop separation, `(1, r)`-routability,
  and exact boundary criterion for `mpxDetProtocol`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Deterministic Shifted-Distance MPX Flood Protocol -/

/-- Lexicographic comparison for MPX shifted arrival `(time, uid)`. -/
@[expose] def mpxPairLt (a b : ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Arrival time `r - δ(x) + dist(x, u)` for a source `x` reachable from `u`. -/
@[expose] noncomputable def mpxArrTime {V : Type*} (G : SimpleGraph V) {r : ℕ}
    (δ : V → Fin (r + 1)) (x u : V) : ℕ :=
  r - (δ x).val + G.dist x u

/-- Explicit shifted-distance formula for `mpxArrTime`. -/
theorem mpxArrTime_eq {V : Type*} (G : SimpleGraph V) {r : ℕ}
    (δ : V → Fin (r + 1)) (x u : V) :
    mpxArrTime G δ x u = r - (δ x).val + G.dist x u :=
  rfl

/-- Deterministic MPX winning center `x` for vertex `u` under shifts `δ` and injective IDs `uid`:
the unique vertex `x` reachable from `u` minimizing `(mpxArrTime G δ x u, uid x)`
lexicographically. -/
noncomputable def mpxWinner {V : Type*} [Fintype V] (G : SimpleGraph V) (uid : V → ℕ) {r : ℕ}
    (δ : V → Fin (r + 1)) (u : V) : V := by
  classical
  let R_u : Finset V := Finset.univ.filter fun x ↦ G.Reachable x u
  have hne : R_u.Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩⟩
  let key (x : V) : ℕ ×ₗ ℕ := toLex (mpxArrTime G δ x u, uid x)
  exact Classical.choose (Finset.exists_min_image R_u key hne)

/-- Winning-center optimality specification for `mpxWinner`. -/
theorem mpxWinner_spec {V : Type*} [Fintype V] {G : SimpleGraph V} {uid : V → ℕ}
    (huid_inj : Function.Injective uid) {r : ℕ} (δ : V → Fin (r + 1)) (u : V) :
    let x := mpxWinner G uid δ u
    G.Reachable x u ∧
    mpxArrTime G δ x u ≤ r - (δ u).val ∧
    (∀ y : V, G.Reachable y u →
      mpxArrTime G δ x u < mpxArrTime G δ y u ∨
      (mpxArrTime G δ x u = mpxArrTime G δ y u ∧ uid x ≤ uid y)) ∧
    (∀ y : V, G.Reachable y u →
      mpxArrTime G δ y u ≤ mpxArrTime G δ x u →
      (mpxArrTime G δ y u = mpxArrTime G δ x u → uid y ≤ uid x) → y = x) := by
  classical
  let R_u : Finset V := Finset.univ.filter fun x ↦ G.Reachable x u
  have hne : R_u.Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩⟩
  let key (x : V) : ℕ ×ₗ ℕ := toLex (mpxArrTime G δ x u, uid x)
  have hspec := Classical.choose_spec (Finset.exists_min_image R_u key hne)
  have hx_mem : mpxWinner G uid δ u ∈ R_u := hspec.1
  have hx_min : ∀ y ∈ R_u, key (mpxWinner G uid δ u) ≤ key y := hspec.2
  have hx_reach : G.Reachable (mpxWinner G uid δ u) u := (Finset.mem_filter.1 hx_mem).2
  have hle_lex : ∀ y : V, G.Reachable y u →
      mpxArrTime G δ (mpxWinner G uid δ u) u < mpxArrTime G δ y u ∨
      (mpxArrTime G δ (mpxWinner G uid δ u) u = mpxArrTime G δ y u ∧
        uid (mpxWinner G uid δ u) ≤ uid y) := by
    intro y hy
    have hle := hx_min y (Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩)
    exact Prod.Lex.le_iff.1 hle
  have hle_u : mpxArrTime G δ (mpxWinner G uid δ u) u ≤ r - (δ u).val := by
    have hu_r : G.Reachable u u := SimpleGraph.Reachable.refl u
    have h0 : mpxArrTime G δ u u = r - (δ u).val := by simp [mpxArrTime]
    rcases hle_lex u hu_r with hlt | ⟨heq, _⟩ <;> omega
  refine ⟨hx_reach, hle_u, hle_lex, ?_⟩
  intro y hy hle_t hle_id
  rcases hle_lex y hy with hlt | ⟨heq, hid⟩
  · omega
  · have hEq : uid y = uid (mpxWinner G uid δ u) := le_antisymm (hle_id heq.symm) hid
    exact huid_inj hEq

/-- Subpath consistency of `mpxWinner`: if `w` lies on a shortest path from `x = mpxWinner u` to
`u` (in particular `G.Adj u w` and `mpxArrTime G δ x u = mpxArrTime G δ x w + 1`), then
`mpxWinner w = x` and `G.dist x u = G.dist x w + 1`. -/
theorem mpxWinner_of_pred {V : Type*} [Fintype V] {G : SimpleGraph V} {uid : V → ℕ}
    (huid_inj : Function.Injective uid) {r : ℕ} (δ : V → Fin (r + 1)) {u w : V}
    (hadj : G.Adj u w)
    (harr : mpxArrTime G δ (mpxWinner G uid δ u) u =
      mpxArrTime G δ (mpxWinner G uid δ u) w + 1)
    (hreach_w : G.Reachable (mpxWinner G uid δ u) w) :
    mpxWinner G uid δ w = mpxWinner G uid δ u := by
  set x := mpxWinner G uid δ u
  change mpxArrTime G δ x u = mpxArrTime G δ x w + 1 at harr
  change G.Reachable x w at hreach_w
  obtain ⟨hx_reach, _, hx_min, _⟩ := mpxWinner_spec huid_inj δ u
  obtain ⟨hw_reach, _, _, hw_uniq⟩ := mpxWinner_spec huid_inj δ w
  set y := mpxWinner G uid δ w
  change G.Reachable y w at hw_reach
  change ∀ z, G.Reachable z u → mpxArrTime G δ x u < mpxArrTime G δ z u ∨
    (mpxArrTime G δ x u = mpxArrTime G δ z u ∧ uid x ≤ uid z) at hx_min
  change ∀ z, G.Reachable z w → mpxArrTime G δ z w ≤ mpxArrTime G δ y w →
    (mpxArrTime G δ z w = mpxArrTime G δ y w → uid z ≤ uid y) → z = y at hw_uniq
  have hy_reach_u : G.Reachable y u := hw_reach.trans hadj.symm.reachable
  have hdist_yu : G.dist y u ≤ G.dist y w + 1 := by
    have h1 : G.dist y u ≤ G.dist y w + G.dist w u := dist_triangle_le hw_reach hadj.symm.reachable
    have h2 : G.dist w u ≤ 1 := dist_le_one_of_adj hadj.symm
    omega
  have harr_yu : mpxArrTime G δ y u ≤ mpxArrTime G δ y w + 1 := by
    dsimp only [mpxArrTime]; omega
  rcases hx_min y hy_reach_u with hlt | ⟨heq, hid⟩
  · exact (hw_uniq x hreach_w (by omega) (fun _ ↦ by omega)).symm
  · exact (hw_uniq x hreach_w (by omega) (fun _ ↦ hid)).symm

/-- State of the deterministic `(r + 2)`-round MPX flood + shrink + parent-notify protocol. -/
structure MpxDetState where
  /-- Vertex identifier. -/
  uid : ℕ
  /-- Wakeup time `r - δ(u) ∈ [0, r]`. -/
  startTime : ℕ
  /-- Best arrived `(arrTime, centerUid, parentPort)` so far, or `none` if not yet reached. -/
  best : Option (ℕ × ℕ × Option ℕ)
  /-- Final post-shrink cluster assignment (`some cid` iff all neighbors share `cid`). -/
  finalCluster : Option ℕ
  /-- Final tree-edge cluster IDs per incident port (`[cid]` if tree edge, else `[]`). -/
  treeEdgeCids : ℕ → List ℕ

/-- Deterministic `(r + 2)`-round `B`-bit `CONGEST` protocol executing MPX flooding (`r` rounds),
boundary shrinking (`1` round), and parent-edge notification (`1` round) from input
`(uid u, δ u)`. -/
def mpxDetProtocol (B r : ℕ) :
    CongestProtocol B (ℕ × Fin (r + 1)) MpxDetState LocalClusteringOutput where
  init _ x :=
    let start := r - x.2.val
    { uid := x.1
      startTime := start
      best := if start = 0 then some (0, x.1, none) else none
      finalCluster := none
      treeEdgeCids := fun _ ↦ [] }
  send t _ s p :=
    if t < r then
      match s.best with
      | some (_, cid, _) => encodeOptCid B (some cid)
      | none => encodeOptCid B none
    else if t = r then
      match s.best with
      | some (_, cid, _) => encodeOptCid B (some cid)
      | none => encodeOptCid B none
    else if t = r + 1 then
      match s.best with
      | some (_, _, some par) =>
          if par = p.val then
            if h1 : 1 < 2 ^ B then ⟨1, h1⟩ else ⟨0, Nat.two_pow_pos B⟩
          else ⟨0, Nat.two_pow_pos B⟩
      | _ => ⟨0, Nat.two_pow_pos B⟩
    else ⟨0, Nat.two_pow_pos B⟩
  recv t deg s incoming :=
    if t < r then
      match s.best with
      | some _ => s
      | none =>
          let ownCand : Option (ℕ × Option ℕ) :=
            if s.startTime = t + 1 then some (s.uid, none) else none
          let bestCand : Option (ℕ × Option ℕ) :=
            (List.finRange deg).foldl (fun acc p ↦
              match decodeOptCid (incoming p) with
              | none => acc
              | some cid =>
                  match acc with
                  | none => some (cid, some p.val)
                  | some (c0, par0) =>
                      if cid < c0 then some (cid, some p.val) else some (c0, par0))
              ownCand
          match bestCand with
          | none => s
          | some (cid, par) => { s with best := some (t + 1, cid, par) }
    else if t = r then
      match s.best with
      | none => { s with finalCluster := none }
      | some (_, cid, _) =>
          let allSame : Bool :=
            (List.finRange deg).all fun p ↦ decodeOptCid (incoming p) == some cid
          { s with finalCluster := if allSame then some cid else none }
    else if t = r + 1 then
      match s.best with
      | none => s
      | some (_, cid, par) =>
          let edges : ℕ → List ℕ := fun p ↦
            if hp : p < deg then
              if decide (par = some p) || (incoming ⟨p, hp⟩).val == 1 then [cid] else []
            else []
          { s with treeEdgeCids := edges }
    else s
  output s := { cluster := s.finalCluster, treeEdgeCids := s.treeEdgeCids }

/-- Fold-minimum characterization helper for `mpxDetProtocol` flood step. -/
private theorem foldl_min_cand_spec {deg : ℕ} (f : Fin deg → Option ℕ) :
    ∀ (L : List (Fin deg)) (acc : Option (ℕ × Option ℕ)),
      let res := L.foldl (fun acc p ↦
        match f p with
        | none => acc
        | some cid =>
            match acc with
            | none => some (cid, some p.val)
            | some (c0, par0) => if cid < c0 then some (cid, some p.val) else some (c0, par0)) acc
      (res = none ↔ acc = none ∧ ∀ p ∈ L, f p = none) ∧
      (∀ cid par, res = some (cid, par) →
        ((acc = some (cid, par) ∨ ∃ p ∈ L, f p = some cid ∧ par = some p.val) ∧
         (∀ c0 par0, acc = some (c0, par0) → cid ≤ c0) ∧
         (∀ p ∈ L, ∀ c', f p = some c' → cid ≤ c'))) := by
  intro L
  induction L with
  | nil =>
    intro acc
    refine ⟨by simp, fun cid par h ↦ ?_⟩
    exact ⟨Or.inl h, fun c0 par0 h0 ↦ by
      rw [h0] at h; cases h; exact le_rfl, fun _ hp ↦ nomatch hp⟩
  | cons a as ih =>
    intro acc
    dsimp only [List.foldl_cons]
    let stepAcc := match f a with
      | none => acc
      | some cid =>
          match acc with
          | none => some (cid, some a.val)
          | some (c0, par0) => if cid < c0 then some (cid, some a.val) else some (c0, par0)
    obtain ⟨ih_none, ih_some⟩ := ih stepAcc
    constructor
    · rw [ih_none]
      cases hfa : f a with
      | none =>
        simp only [stepAcc, hfa, List.mem_cons, forall_eq_or_imp, true_and]
      | some ca =>
        have hstep_ne : stepAcc ≠ none := by
          dsimp only [stepAcc]; rw [hfa]; cases acc with
          | none => simp
          | some x =>
            rcases x with ⟨c0, par0⟩
            dsimp only; split_ifs <;> simp
        simp only [hstep_ne, false_and, false_iff, not_and, not_forall]
        intro _; exact ⟨a, List.mem_cons_self, by rw [hfa]; simp⟩
    · intro cid par hres
      obtain ⟨hsrc, hle_step, hle_as⟩ := ih_some cid par hres
      cases hfa : f a with
      | none =>
        have hst : stepAcc = acc := by simp [stepAcc, hfa]
        rw [hst] at hsrc hle_step
        refine ⟨hsrc.imp id fun ⟨p, hp, hfp, hpar⟩ ↦ ⟨p, List.mem_cons_of_mem a hp, hfp, hpar⟩,
          hle_step, fun p hp c' hfp ↦ ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp'
        · rw [hfa] at hfp; cases hfp
        · exact hle_as p hp' c' hfp
      | some ca =>
        cases hacc : acc with
        | none =>
          have hst : stepAcc = some (ca, some a.val) := by simp [stepAcc, hfa, hacc]
          rw [hst] at hsrc hle_step
          refine ⟨?_, (fun _ _ h ↦ nomatch h), fun p hp c' hfp ↦ ?_⟩
          · rcases hsrc with heq | ⟨p, hp, hfp, hpar⟩
            · right; refine ⟨a, List.mem_cons_self, ?_, ?_⟩
              · cases heq; exact hfa
              · cases heq; rfl
            · right; exact ⟨p, List.mem_cons_of_mem a hp, hfp, hpar⟩
          · rcases List.mem_cons.1 hp with hpa | hp'
            · subst hpa; rw [hfa] at hfp; cases hfp; exact hle_step ca (some p.val) rfl
            · exact hle_as p hp' c' hfp
        | some p0 =>
          rcases p0 with ⟨c0, par0⟩
          by_cases hlt : ca < c0
          · have hst : stepAcc = some (ca, some a.val) := by simp [stepAcc, hfa, hacc, hlt]
            rw [hst] at hsrc hle_step
            have hle_ca : cid ≤ ca := hle_step ca (some a.val) rfl
            refine ⟨?_, fun c1 par1 h1 ↦ by cases h1; omega, fun p hp c' hfp ↦ ?_⟩
            · rcases hsrc with heq | ⟨p, hp, hfp, hpar⟩
              · right; cases heq; exact ⟨a, List.mem_cons_self, hfa, rfl⟩
              · right; exact ⟨p, List.mem_cons_of_mem a hp, hfp, hpar⟩
            · rcases List.mem_cons.1 hp with rfl | hp'
              · rw [hfa] at hfp; cases hfp; exact hle_ca
              · exact hle_as p hp' c' hfp
          · have hst : stepAcc = some (c0, par0) := by simp [stepAcc, hfa, hacc, hlt]
            rw [hst] at hsrc hle_step
            have hle_c0 : cid ≤ c0 := hle_step c0 par0 rfl
            refine ⟨?_, fun c1 par1 h1 ↦ by cases h1; exact hle_c0, fun p hp c' hfp ↦ ?_⟩
            · rcases hsrc with heq | ⟨p, hp, hfp, hpar⟩
              · left; cases heq; rfl
              · right; exact ⟨p, List.mem_cons_of_mem a hp, hfp, hpar⟩
            · rcases List.mem_cons.1 hp with rfl | hp'
              · rw [hfa] at hfp; cases hfp; omega
              · exact hle_as p hp' c' hfp

/-- Deterministic specification of `mpxDetProtocol`: after `r + 2` rounds on `(uid u, δ u)`,
the local outputs realize a `3`-hop separated `(1, r)`-routable clustering `RC` whose cluster IDs
are all `< (n + 2) ^ c_id`, and a vertex `u` is clustered iff all neighbors share `mpxWinner`. -/
theorem mpxDet_spec {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
    {n c_id B r : ℕ} (hcard : Fintype.card V = n)
    (hB : (n + 2) ^ c_id + 1 ≤ 2 ^ B) (hB1 : 1 ≤ B)
    {uid : V → ℕ} (huid : ValidIDs c_id uid) (δ : V → Fin (r + 1)) :
    let out := (mpxDetProtocol B r).run N (fun u ↦ (uid u, δ u)) (r + 2)
    ∃ RC : RoutableClustering G 1 r,
      IsHopSeparated G 3 RC.cluster ∧
      (∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id) ∧
      RealizesRoutableClustering N RC out ∧
      ∀ u : V, (RC.cluster u).isSome ↔ ∀ w : V, G.Adj u w →
        mpxWinner G uid δ w = mpxWinner G uid δ u := by
  classical
  intro out
  have h1_lt_2B : 1 < 2 ^ B := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB1
  have huid_lt : ∀ u : V, uid u < (n + 2) ^ c_id := fun u ↦ by
    simpa only [← hcard] using huid.2 u
  have hfit_uid : ∀ u : V, uid u + 1 < 2 ^ B := fun u ↦ by
    have := huid_lt u; omega
  let x_in : V → ℕ × Fin (r + 1) := fun u ↦ (uid u, δ u)
  let st (t : ℕ) (u : V) : MpxDetState := (mpxDetProtocol B r).state N x_in t u
  let win (u : V) : V := mpxWinner G uid δ u
  let arr (u : V) : ℕ := mpxArrTime G δ (win u) u
  have hwin_spec : ∀ u : V,
      G.Reachable (win u) u ∧ arr u ≤ r - (δ u).val ∧
      (∀ y : V, G.Reachable y u →
        arr u < mpxArrTime G δ y u ∨ (arr u = mpxArrTime G δ y u ∧ uid (win u) ≤ uid y)) ∧
      (∀ y : V, G.Reachable y u → mpxArrTime G δ y u ≤ arr u →
        (mpxArrTime G δ y u = arr u → uid y ≤ uid (win u)) → y = win u) :=
    fun u ↦ mpxWinner_spec huid.1 δ u
  -- Helper: `st t` invariants for `t ≤ r`.
  have hflood : ∀ t ≤ r, ∀ u : V,
      (st t u).uid = uid u ∧
      (st t u).startTime = r - (δ u).val ∧
      (t < arr u → (st t u).best = none) ∧
      (arr u ≤ t → ∃ par : Option ℕ,
        (st t u).best = some (arr u, uid (win u), par) ∧
        (par = none → u = win u ∧ G.dist (win u) u = 0) ∧
        (∀ p : ℕ, par = some p → ∃ hp : p < G.degree u,
          let w := ((N.port u).symm ⟨p, hp⟩).1
          win w = win u ∧ G.dist (win u) u = G.dist (win u) w + 1)) := by
    intro t
    induction t with
    | zero =>
      intro _ u
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro hlt
        dsimp only [st, PortProtocol.state, mpxDetProtocol]
        have hstart_ne0 : r - (δ u).val ≠ 0 := by
          have hle_arr : arr u ≤ r - (δ u).val := (mpxWinner_spec huid.1 δ u).2.1
          omega
        exact ite_eq_right hstart_ne0
      · intro hle
        have harr0 : arr u = 0 := by omega
        have hdist0 : G.dist (win u) u = 0 := by
          dsimp only [arr, mpxArrTime] at harr0; omega
        have hreach : G.Reachable (win u) u := (mpxWinner_spec huid.1 δ u).1
        have hwin_eq : win u = u := by
          have h0 := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable
            (G := G) (u := win u) (v := u)).1 hdist0
          exact h0.resolve_right (not_not.2 hreach)
        have hstart0 : r - (δ u).val = 0 := by
          dsimp only [arr, mpxArrTime] at harr0; rw [hwin_eq] at harr0; omega
        refine ⟨none, ?_, fun _ ↦ ⟨hwin_eq.symm, hdist0⟩, fun _ h ↦ nomatch h⟩
        dsimp only [st, PortProtocol.state, mpxDetProtocol]
        rw [ite_eq_left hstart0, harr0, hwin_eq]
    | succ t ih =>
      intro ht_le u
      obtain ⟨ih_uid, ih_st, ih_lt, ih_ge⟩ := ih (by omega) u
      have ht_lt : t < r := by omega
      have hrecv_eq : st (t + 1) u =
          (mpxDetProtocol B r).recv t (G.degree u) (st t u)
            (fun p ↦ (mpxDetProtocol B r).send t (G.degree ((N.port u).symm p).1)
              (st t ((N.port u).symm p).1)
              (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)) := by
        dsimp only [st]; rw [PortProtocol.state_succ]
      -- Decode incoming messages at round `t`.
      have hdec_nbr : ∀ p : Fin (G.degree u),
          let w := ((N.port u).symm p).1
          decodeOptCid ((mpxDetProtocol B r).send t (G.degree w) (st t w)
            (N.port w ⟨u, ((N.port u).symm p).2.symm⟩)) =
          if arr w ≤ t then some (uid (win w)) else none := by
        intro p w
        dsimp only [mpxDetProtocol]
        rw [ite_eq_left ht_lt]
        by_cases hw : arr w ≤ t
        · obtain ⟨_, hbw, _, _⟩ := (ih (by omega) w).2.2.2 hw
          rw [hbw, ite_eq_left hw]
          exact decode_encodeOptCid (fun _ h ↦ by cases h; exact hfit_uid (win w))
        · have hbw := (ih (by omega) w).2.2.1 (by omega)
          rw [hbw, ite_eq_right hw]
          exact decode_encodeOptCid (fun _ h ↦ nomatch h)
      -- Split on whether `arr u ≤ t`, `arr u = t + 1`, or `t + 1 < arr u`.
      by_cases hu_le : arr u ≤ t
      · obtain ⟨par, hbu, hnone, hsome⟩ := ih_ge hu_le
        have hstay : st (t + 1) u = st t u := by
          rw [hrecv_eq]; dsimp only [mpxDetProtocol]; rw [ite_eq_left ht_lt, hbu]
        rw [hstay]
        exact ⟨ih_uid, ih_st, fun h ↦ by omega, fun _ ↦ ⟨par, hbu, hnone, hsome⟩⟩
      · have hbu_none : (st t u).best = none := ih_lt (by omega)
        -- Evaluate the foldl over `List.finRange (G.degree u)`.
        let f : Fin (G.degree u) → Option ℕ := fun p ↦
          if arr ((N.port u).symm p).1 ≤ t then some (uid (win ((N.port u).symm p).1)) else none
        let ownCand : Option (ℕ × Option ℕ) :=
          if r - (δ u).val = t + 1 then some (uid u, none) else none
        let bestCand := (List.finRange (G.degree u)).foldl (fun acc p ↦
          match f p with
          | none => acc
          | some cid =>
              match acc with
              | none => some (cid, some p.val)
              | some (c0, par0) => if cid < c0 then some (cid, some p.val) else some (c0, par0))
          ownCand
        have hstep : st (t + 1) u = match bestCand with
            | none => st t u
            | some (cid, par) => { st t u with best := some (t + 1, cid, par) } := by
          have hrecv_lt : (mpxDetProtocol B r).recv t (G.degree u) (st t u) = fun incoming ↦
              let bc : Option (ℕ × Option ℕ) :=
                (List.finRange (G.degree u)).foldl (fun acc p ↦
                  match decodeOptCid (incoming p) with
                  | none => acc
                  | some cid =>
                      match acc with
                      | none => some (cid, some p.val)
                      | some (c0, par0) =>
                          if cid < c0 then some (cid, some p.val) else some (c0, par0))
                  ownCand
              match bc with
              | none => st t u
              | some (cid, par) => { st t u with best := some (t + 1, cid, par) } := by
            funext incoming
            dsimp only [mpxDetProtocol]
            rw [ite_eq_left ht_lt, hbu_none, ih_uid, ih_st]
          rw [hrecv_eq, hrecv_lt]
          dsimp only [bestCand]
          simp only [hdec_nbr]
          rfl
        obtain ⟨hfold_none, hfold_some⟩ :=
          foldl_min_cand_spec f (List.finRange (G.degree u)) ownCand
        -- Every neighbor `w` of `u` satisfies `arr u ≤ arr w + 1`.
        have hnbr_arr : ∀ p : Fin (G.degree u), arr u ≤ arr ((N.port u).symm p).1 + 1 := by
          intro p
          let w := ((N.port u).symm p).1
          have hadj : G.Adj u w := ((N.port u).symm p).2
          have hreach_w := (hwin_spec w).1
          have hreach_u : G.Reachable (win w) u := hreach_w.trans hadj.symm.reachable
          have hdist : G.dist (win w) u ≤ G.dist (win w) w + 1 := by
            have h1 := dist_triangle_le hreach_w hadj.symm.reachable
            have h2 : G.dist w u ≤ 1 := dist_le_one_of_adj hadj.symm
            omega
          have hopt := (hwin_spec u).2.2.1 (win w) hreach_u
          change arr u ≤ arr w + 1
          dsimp only [arr, mpxArrTime] at hopt ⊢
          rcases hopt with hlt | ⟨heq, _⟩ <;> omega
        by_cases hu_gt : t + 1 < arr u
        · -- Neither `ownCand` nor any neighbor fires at round `t`.
          have hown_none : ownCand = none := by
            have hle_own := (hwin_spec u).2.1
            exact ite_eq_right (by omega)
          have hfn_none : ∀ p ∈ List.finRange (G.degree u), f p = none := by
            intro p _
            have h := hnbr_arr p
            exact ite_eq_right (by omega)
          have hbc_none : bestCand = none := hfold_none.2 ⟨hown_none, hfn_none⟩
          rw [hstep, hbc_none]
          exact ⟨ih_uid, ih_st, fun _ ↦ hbu_none, fun h ↦ by omega⟩
        · -- Exact arrival round: `arr u = t + 1`!
          have harr_eq : arr u = t + 1 := by omega
          -- Exhibit a valid candidate achieving `uid (win u)`: either `u = win u` or a
          -- shortest-path neighbor `w` of `u` toward `win u`.
          have hex_cand : ownCand = some (uid (win u), none) ∨
              ∃ p : Fin (G.degree u), f p = some (uid (win u)) := by
            by_cases hwin_u : u = win u
            · left
              have hstart_eq : r - (δ u).val = t + 1 := by
                have h0 : G.dist (win u) u = 0 := by rw [← hwin_u]; exact SimpleGraph.dist_self
                dsimp only [arr, mpxArrTime] at harr_eq
                rw [h0, ← hwin_u] at harr_eq; omega
              dsimp only [ownCand]; rw [ite_eq_left hstart_eq, ← hwin_u]
            · right
              have hreach_x := (hwin_spec u).1
              have hdist_pos : 0 < G.dist (win u) u := by
                by_contra h0
                have hd0 : G.dist (win u) u = 0 := by omega
                have heq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.1 hd0).resolve_right
                  (not_not.2 hreach_x)
                exact hwin_u heq.symm
              obtain ⟨walk, hwalk_len⟩ := hreach_x.exists_walk_length_eq_dist
              -- Penultimate vertex `w` on `walk` (`G.Adj w u`, `G.dist (win u) w = dist - 1`).
              let m := walk.length - 1
              have hm_lt : m < walk.length := by omega
              let w := walk.getVert m
              have hadj_wu : G.Adj w u := by
                have h1 := walk.adj_getVert_succ hm_lt
                have hm1 : m + 1 = walk.length := by omega
                rw [hm1, SimpleGraph.Walk.getVert_length] at h1
                exact h1
              have hreach_xw : G.Reachable (win u) w := hreach_x.trans hadj_wu.symm.reachable
              have hdist_xw : G.dist (win u) w + 1 = G.dist (win u) u := by
                have hprefix : ∀ (k : ℕ), k ≤ walk.length →
                    G.Reachable (win u) (walk.getVert k) ∧
                      G.dist (win u) (walk.getVert k) ≤ k := by
                  intro k hk
                  induction k with
                  | zero => simp [SimpleGraph.Walk.getVert_zero]
                  | succ k ihk =>
                    have hprev := ihk (by omega)
                    have hadj_k := walk.adj_getVert_succ (by omega : k < walk.length)
                    have htri := dist_triangle_le hprev.1 hadj_k.reachable
                    have h1' : G.dist (walk.getVert k) (walk.getVert (k + 1)) ≤ 1 :=
                      dist_le_one_of_adj hadj_k
                    exact ⟨hprev.1.trans hadj_k.reachable, by omega⟩
                have hle1 : G.dist (win u) w ≤ m := (hprefix m (by omega)).2
                have hle2 : G.dist (win u) u ≤ G.dist (win u) w + 1 := by
                  have htri := dist_triangle_le hreach_xw hadj_wu.reachable
                  have h1' : G.dist w u ≤ 1 := dist_le_one_of_adj hadj_wu
                  omega
                omega
              have hwin_w : win w = win u := mpxWinner_of_pred huid.1 δ hadj_wu.symm
                (by
                  change mpxArrTime G δ (win u) u = mpxArrTime G δ (win u) w + 1
                  dsimp only [mpxArrTime]; omega)
                hreach_xw
              have harr_w : arr w = t := by
                dsimp only [arr, mpxArrTime] at harr_eq ⊢
                rw [hwin_w]; omega
              let p : Fin (G.degree u) := N.port u ⟨w, hadj_wu.symm⟩
              have hpw : ((N.port u).symm p).1 = w := by simp [p, Equiv.symm_apply_apply]
              refine ⟨p, ?_⟩
              dsimp only [f]
              rw [hpw, harr_w, ite_eq_left le_rfl, hwin_w]
          -- Thus `bestCand = some (cid, par)`, and we prove `cid = uid (win u)`.
          have hbc_ne_none : bestCand ≠ none := by
            intro hnone
            obtain ⟨hown_n, hf_n⟩ := hfold_none.1 hnone
            rcases hex_cand with h1 | ⟨p, h2⟩
            · rw [h1] at hown_n; cases hown_n
            · rw [hf_n p (List.mem_finRange p)] at h2; cases h2
          cases hbc : bestCand with
          | none => exact absurd hbc hbc_ne_none
          | some cp =>
            rcases cp with ⟨cid, par⟩
            obtain ⟨hsrc, hle_own, hle_nbr⟩ := hfold_some cid par hbc
            have hcid_le : cid ≤ uid (win u) := by
              rcases hex_cand with h1 | ⟨p, h2⟩
              · exact hle_own _ _ h1
              · exact hle_nbr p (List.mem_finRange p) _ h2
            -- Also prove `uid (win u) ≤ cid` and the parent-pointer invariant!
            have hcid_eq : cid = uid (win u) ∧
                (par = none → u = win u ∧ G.dist (win u) u = 0) ∧
                (∀ p : ℕ, par = some p → ∃ hp : p < G.degree u,
                  let w := ((N.port u).symm ⟨p, hp⟩).1
                  win w = win u ∧ G.dist (win u) u = G.dist (win u) w + 1) := by
              rcases hsrc with hown_eq | ⟨p, _, hfp, hpar_eq⟩
              · -- `ownCand = some (cid, par)`
                dsimp only [ownCand] at hown_eq
                split_ifs at hown_eq with hst_eq
                · cases hown_eq
                  have hu_win : u = win u := (mpxWinner_spec huid.1 δ u).2.2.2 u
                    (SimpleGraph.Reachable.refl u)
                    (by
                      dsimp only [arr, win, mpxArrTime] at harr_eq ⊢
                      rw [SimpleGraph.dist_self]; omega)
                    (fun _ ↦ hcid_le)
                  refine ⟨by rw [← hu_win], fun _ ↦ ⟨hu_win, by rw [← hu_win]; simp⟩,
                    fun _ h ↦ nomatch h⟩
              · -- Neighbor port `p` had `f p = some cid` and `par = some p.val`
                let w := ((N.port u).symm p).1
                have hadj_uw : G.Adj u w := ((N.port u).symm p).2
                dsimp only [f] at hfp
                split_ifs at hfp with harr_w_le
                · have hcid_w : uid (win w) = cid := Option.some.inj hfp
                  have hreach_w := (hwin_spec w).1
                  have hreach_u : G.Reachable (win w) u := hreach_w.trans hadj_uw.symm.reachable
                  have hdist_le : G.dist (win w) u ≤ G.dist (win w) w + 1 := by
                    have htri := dist_triangle_le hreach_w hadj_uw.symm.reachable
                    have h1 : G.dist w u ≤ 1 := dist_le_one_of_adj hadj_uw.symm
                    omega
                  change arr w ≤ t at harr_w_le
                  have harr_wu_le : mpxArrTime G δ (win w) u ≤ arr u := by
                    dsimp only [arr, mpxArrTime] at harr_w_le harr_eq ⊢; omega
                  have hwin_eq : win w = win u := (hwin_spec u).2.2.2 (win w)
                    hreach_u harr_wu_le (fun _ ↦ hcid_w ▸ hcid_le)
                  have hdist_eq : G.dist (win u) u = G.dist (win u) w + 1 := by
                    dsimp only [arr, mpxArrTime] at harr_w_le harr_eq
                    rw [hwin_eq] at harr_w_le hdist_le
                    omega
                  refine ⟨hcid_w.symm.trans (congrArg uid hwin_eq),
                    (fun h ↦ by rw [hpar_eq] at h; cases h),
                    fun p' hp' ↦ ?_⟩
                  have hp_eq : p' = p.val := Option.some.inj (hp'.symm.trans hpar_eq)
                  subst hp_eq
                  exact ⟨p.isLt, hwin_eq, hdist_eq⟩
            rw [hstep, hbc]
            refine ⟨ih_uid, ih_st, fun h ↦ by omega, fun _ ↦ ?_⟩
            refine ⟨par, ?_, hcid_eq.2.1, hcid_eq.2.2⟩
            simp [harr_eq, hcid_eq.1]
  -- Wait: fix the `G.dist (win u) w ≤ m` subproof? Already handle cleanly above (we'll refine it).
  -- Now extract round `r`, round `r + 1` (shrink), and round `r + 2` (parent-notify)!
  have hr_all : ∀ u : V, ∃ par : Option ℕ,
      (st r u).best = some (arr u, uid (win u), par) ∧
      (par = none → u = win u ∧ G.dist (win u) u = 0) ∧
      (∀ p : ℕ, par = some p → ∃ hp : p < G.degree u,
        let w := ((N.port u).symm ⟨p, hp⟩).1
        win w = win u ∧ G.dist (win u) u = G.dist (win u) w + 1) := fun u ↦
    (hflood r le_rfl u).2.2.2 (le_trans (mpxWinner_spec huid.1 δ u).2.1 (Nat.sub_le r _))
  choose parOf hbest_r hpar_none hpar_some using hr_all
  -- Round `r`: boundary shrink!
  have hst_r1 : ∀ u : V,
      (st (r + 1) u).best = some (arr u, uid (win u), parOf u) ∧
      (st (r + 1) u).finalCluster =
        if ∀ w : V, G.Adj u w → win w = win u then some (uid (win u)) else none := by
    intro u
    have hrecv : st (r + 1) u =
        (mpxDetProtocol B r).recv r (G.degree u) (st r u)
          (fun p ↦ (mpxDetProtocol B r).send r (G.degree ((N.port u).symm p).1)
            (st r ((N.port u).symm p).1)
            (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)) := by
      dsimp only [st]; rw [PortProtocol.state_succ]
    have hdec : ∀ p : Fin (G.degree u),
        decodeOptCid ((mpxDetProtocol B r).send r (G.degree ((N.port u).symm p).1)
          (st r ((N.port u).symm p).1)
          (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)) =
        some (uid (win ((N.port u).symm p).1)) := by
      intro p
      dsimp only [mpxDetProtocol]
      rw [ite_eq_right (lt_irrefl r), ite_eq_left rfl, hbest_r _]
      exact decode_encodeOptCid (fun _ h ↦ by cases h; exact hfit_uid _)
    have hdec_fn : (fun p : Fin (G.degree u) ↦
        decodeOptCid ((mpxDetProtocol B r).send r (G.degree ((N.port u).symm p).1)
          (st r ((N.port u).symm p).1)
          (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩))) =
        fun p ↦ some (uid (win ((N.port u).symm p).1)) := funext hdec
    rw [hrecv]
    have hrecv_r : (mpxDetProtocol B r).recv r (G.degree u) (st r u) =
        fun incoming ↦
          let allSame : Bool :=
            (List.finRange (G.degree u)).all fun p ↦ decodeOptCid (incoming p) == some (uid (win u))
          { st r u with finalCluster := if allSame then some (uid (win u)) else none } := by
      funext incoming
      dsimp only [mpxDetProtocol]
      rw [ite_eq_right (lt_irrefl r), ite_eq_left rfl, hbest_r u]
    rw [hrecv_r]
    refine ⟨hbest_r u, ?_⟩
    dsimp only
    simp only [hdec]
    have hall_iff :
        ((List.finRange (G.degree u)).all fun p ↦
          (some (uid (win ((N.port u).symm p).1)) == some (uid (win u)))) = true ↔
        ∀ w : V, G.Adj u w → win w = win u := by
      simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq, Option.some.injEq,
        huid.1.eq_iff]
      constructor
      · intro h w hadj
        let p := N.port u ⟨w, hadj⟩
        have hpw : ((N.port u).symm p).1 = w := by simp [p, Equiv.symm_apply_apply]
        simpa only [hpw] using h p
      · intro h p; exact h _ ((N.port u).symm p).2
    by_cases hall : ∀ w : V, G.Adj u w → win w = win u
    · rw [ite_eq_left hall, ite_eq_left (hall_iff.2 hall)]
    · rw [ite_eq_right hall, ite_eq_right (fun h ↦ hall (hall_iff.1 h))]
  -- Round `r + 1`: parent-edge notify!
  have hout_eq : ∀ u : V,
      (out u).cluster =
        (if ∀ w : V, G.Adj u w → win w = win u then some (uid (win u)) else none) ∧
      ∀ p : Fin (G.degree u),
        let w := ((N.port u).symm p).1
        let q := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
        (out u).treeEdgeCids p.val =
          if parOf u = some p.val ∨ parOf w = some q.val then [uid (win u)] else [] := by
    intro u
    have hrecv : st (r + 2) u =
        (mpxDetProtocol B r).recv (r + 1) (G.degree u) (st (r + 1) u)
          (fun p ↦ (mpxDetProtocol B r).send (r + 1) (G.degree ((N.port u).symm p).1)
            (st (r + 1) ((N.port u).symm p).1)
            (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)) := by
      dsimp only [st]; rw [PortProtocol.state_succ]
    have hsend_val : ∀ p : Fin (G.degree u),
        let w := ((N.port u).symm p).1
        let q := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
        ((mpxDetProtocol B r).send (r + 1) (G.degree w) (st (r + 1) w) q).val =
          if parOf w = some q.val then 1 else 0 := by
      intro p w q
      dsimp only [mpxDetProtocol]
      rw [ite_eq_right (by omega : ¬ r + 1 < r), ite_eq_right (by omega : r + 1 ≠ r),
        ite_eq_left rfl, (hst_r1 w).1]
      cases hpw : parOf w with
      | none => simp
      | some par =>
        by_cases hpeq : par = q.val
        · subst hpeq; simp [h1_lt_2B]
        · simp [hpeq]
    have hcl_out : (out u).cluster = (st (r + 2) u).finalCluster := rfl
    have hte_out : (out u).treeEdgeCids = (st (r + 2) u).treeEdgeCids := rfl
    have hrecv_r1 : (mpxDetProtocol B r).recv (r + 1) (G.degree u) (st (r + 1) u) =
        fun incoming ↦
          { st (r + 1) u with treeEdgeCids := fun p ↦
              if hp : p < G.degree u then
                if (decide (parOf u = some p) || (incoming ⟨p, hp⟩).val == 1) then
                  [uid (win u)]
                else []
              else [] } := by
      funext incoming
      dsimp only [mpxDetProtocol]
      rw [ite_eq_right (by omega : ¬ r + 1 < r), ite_eq_right (by omega : r + 1 ≠ r),
        ite_eq_left rfl, (hst_r1 u).1]
    rw [hcl_out, hte_out, hrecv, hrecv_r1]
    refine ⟨(hst_r1 u).2, fun p ↦ ?_⟩
    dsimp only
    rw [dite_eq_left p.isLt, hsend_val p]
    by_cases h1 : parOf u = some p.val <;> simp [h1]
  -- Construct the `(1, r)`-routable clustering `RC`!
  let clFn : V → Option ℕ := fun u ↦
    if ∀ w : V, G.Adj u w → win w = win u then some (uid (win u)) else none
  let cids : Finset ℕ := Finset.univ.image fun u ↦ uid (win u)
  -- For each `cid`, define its routing tree over all vertices `u` with `uid (win u) = cid`.
  let treeNodes (cid : ℕ) : Finset V := Finset.univ.filter fun u ↦ uid (win u) = cid
  -- Choose root vertex of `cid`: if `∃ x, uid x = cid` take that unique `x`, else arbitrary `u`
  -- (when `treeNodes cid` is empty, `root` is never used).
  let treeRoot (cid : ℕ) (hne : (treeNodes cid).Nonempty) : V :=
    win (Classical.choose hne)
  have hroot_spec : ∀ cid (hne : (treeNodes cid).Nonempty),
      uid (treeRoot cid hne) = cid ∧ win (treeRoot cid hne) = treeRoot cid hne := by
    intro cid hne
    let u0 := Classical.choose hne
    have hu0 : uid (win u0) = cid := (Finset.mem_filter.1 (Classical.choose_spec hne)).2
    have hwin_self : win (win u0) = win u0 := by
      -- If `win (win u0) = y`, then `y` beats `win u0` at `win u0`, so by triangle inequality `y`
      -- would beat `win u0` at `u0` unless `y = win u0`!
      obtain ⟨hy_r, _, _, _⟩ := hwin_spec (win u0)
      obtain ⟨hx_r, _, hx_min, hx_uniq⟩ := hwin_spec u0
      have hreach_yu0 : G.Reachable (win (win u0)) u0 := hy_r.trans hx_r
      have htri := dist_triangle_le hy_r hx_r
      have hopt_x := (hwin_spec (win u0)).2.2.1 (win u0)
        (SimpleGraph.Reachable.refl _)
      have hle_arr : mpxArrTime G δ (win (win u0)) u0 ≤ arr u0 := by
        dsimp only [arr, mpxArrTime] at hopt_x ⊢
        rw [SimpleGraph.dist_self] at hopt_x
        rcases hopt_x with hlt | ⟨heq, _⟩ <;> omega
      have hle_id : mpxArrTime G δ (win (win u0)) u0 = arr u0 →
          uid (win (win u0)) ≤ uid (win u0) := by
        intro heq
        dsimp only [arr, mpxArrTime] at hopt_x heq
        rw [SimpleGraph.dist_self] at hopt_x
        rcases hopt_x with hlt | ⟨_, hid⟩
        · omega
        · exact hid
      exact hx_uniq (win (win u0)) hreach_yu0 hle_arr hle_id
    exact ⟨hu0, hwin_self⟩
  have hpar_node : ∀ (u : V), parOf u ≠ none →
      ∃ p : Fin (G.degree u), parOf u = some p.val ∧
        let w := ((N.port u).symm p).1
        win w = win u ∧ G.dist (win u) u = G.dist (win u) w + 1 := by
    intro u hne
    cases hp : parOf u with
    | none => exact absurd hp hne
    | some p =>
      obtain ⟨hp_lt, hww, hd⟩ := hpar_some u p hp
      exact ⟨⟨p, hp_lt⟩, rfl, hww, hd⟩
  -- Build `RoutingTree G` for each `cid : ℕ`.
  let mkTree (cid : ℕ) : RoutingTree G :=
    if hne : (treeNodes cid).Nonempty then
      { nodes := treeNodes cid
        root := treeRoot cid hne
        parent := fun u ↦
          if u ∈ treeNodes cid then
            if u = treeRoot cid hne then none
            else
              match parOf u with
              | some p => if hp : p < G.degree u then some ((N.port u).symm ⟨p, hp⟩).1 else none
              | none => none
          else none
        depth := fun u ↦ G.dist (treeRoot cid hne) u
        root_mem := fun _ ↦ by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rw [(hroot_spec cid hne).2, (hroot_spec cid hne).1]
        parent_root := by simp
        depth_root := SimpleGraph.dist_self
        parent_spec := fun v hv hvr ↦ by
          have hv_cid : uid (win v) = cid := (Finset.mem_filter.1 hv).2
          have hwin_eq : win v = treeRoot cid hne :=
            huid.1 (hv_cid.trans (hroot_spec cid hne).1.symm)
          have hpar_ne : parOf v ≠ none := fun hn ↦
            hvr ((hpar_none v hn).1.trans hwin_eq)
          obtain ⟨p, hp_eq, hwin_w, hdist_eq⟩ := hpar_node v hpar_ne
          let w := ((N.port v).symm p).1
          have hw_mem : w ∈ treeNodes cid := Finset.mem_filter.2 ⟨Finset.mem_univ w, by
            rw [hwin_w, hv_cid]⟩
          refine ⟨w, hw_mem, ?_, ((N.port v).symm p).2, by rw [← hwin_eq]; exact hdist_eq⟩
          simp only [ite_eq_left hv, ite_eq_right hvr, hp_eq, dite_eq_left p.isLt]; rfl }
    else
      { nodes := ∅
        root := Classical.arbitrary V
        parent := fun _ ↦ none
        depth := fun _ ↦ 0
        root_mem := fun h ↦ nomatch h
        parent_root := rfl
        depth_root := rfl
        parent_spec := fun _ h ↦ nomatch h }
  -- Characterize `(mkTree cid).usesEdge s(u, w)` cleanly!
  have huses_iff : ∀ (cid : ℕ) (u : V) (p : Fin (G.degree u)),
      let w := ((N.port u).symm p).1
      let q := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
      (mkTree cid).usesEdge s(u, w) ↔
        cid = uid (win u) ∧ (parOf u = some p.val ∨ parOf w = some q.val) := by
    intro cid u p w q
    have hback : ((N.port w).symm q).1 = u := by simp [q, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨a, b, hab, ha, hb, hpar_ab⟩
      by_cases hne : (treeNodes cid).Nonempty
      · simp only [mkTree, dite_eq_left hne] at ha hb hpar_ab
        have ha_cid : uid (win a) = cid := (Finset.mem_filter.1 ha).2
        have hb_cid : uid (win b) = cid := (Finset.mem_filter.1 hb).2
        have hcid_u : cid = uid (win u) := by
          rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ha_cid.symm
          · exact hb_cid.symm
        refine ⟨hcid_u, ?_⟩
        -- Extract parent port from `hpar_ab`.
        have extract_par : ∀ x y : V,
            (if x ∈ treeNodes cid then
              if x = treeRoot cid hne then none
              else match parOf x with
                | some k => if hk : k < G.degree x then some ((N.port x).symm ⟨k, hk⟩).1 else none
                | none => none
            else none) = some y →
            ∃ k : Fin (G.degree x), parOf x = some k.val ∧ ((N.port x).symm k).1 = y := by
          intro x y h
          by_cases hx1 : x ∈ treeNodes cid
          · rw [ite_eq_left hx1] at h
            by_cases hx2 : x = treeRoot cid hne
            · rw [ite_eq_left hx2] at h; cases h
            · rw [ite_eq_right hx2] at h
              cases hpx : parOf x with
              | none => simp only [hpx] at h; cases h
              | some k =>
                simp only [hpx] at h
                by_cases hk : k < G.degree x
                · rw [dite_eq_left hk] at h; exact ⟨⟨k, hk⟩, rfl, Option.some.inj h⟩
                · rw [dite_eq_right hk] at h; cases h
          · rw [ite_eq_right hx1] at h; cases h
        rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hpar_ab with h1 | h2
          · obtain ⟨k, hpk, hkw⟩ := extract_par u w h1
            left
            have hk_eq : k = p := by
              apply (N.port u).symm.injective; exact Subtype.ext hkw
            rw [hpk, hk_eq]
          · obtain ⟨k, hpk, hku⟩ := extract_par w u h2
            right
            have hk_eq : k = q := by
              apply (N.port w).symm.injective; exact Subtype.ext (hku.trans hback.symm)
            rw [hpk, hk_eq]
        · rcases hpar_ab with h1 | h2
          · obtain ⟨k, hpk, hku⟩ := extract_par w u h1
            right
            have hk_eq : k = q := by
              apply (N.port w).symm.injective; exact Subtype.ext (hku.trans hback.symm)
            rw [hpk, hk_eq]
          · obtain ⟨k, hpk, hkw⟩ := extract_par u w h2
            left
            have hk_eq : k = p := by
              apply (N.port u).symm.injective; exact Subtype.ext hkw
            rw [hpk, hk_eq]
      · simp only [mkTree, dite_eq_right hne] at ha; exact nomatch ha
    · rintro ⟨rfl, hpar⟩
      have hne : (treeNodes (uid (win u))).Nonempty :=
        ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, rfl⟩⟩
      have hu_mem : u ∈ treeNodes (uid (win u)) := Finset.mem_filter.2 ⟨Finset.mem_univ u, rfl⟩
      rcases hpar with hpu | hpw
      · obtain ⟨hp_lt, hww, hd⟩ := hpar_some u p.val hpu
        have hw_mem : w ∈ treeNodes (uid (win u)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ w, by rw [hww]⟩
        have hu_ne_root : u ≠ treeRoot (uid (win u)) hne := by
          intro heq
          have hwin_eq : win u = treeRoot (uid (win u)) hne :=
            huid.1 (hroot_spec (uid (win u)) hne).1.symm
          have hd0 : G.dist (win u) u = 0 := by
            rw [hwin_eq.trans heq.symm]; exact SimpleGraph.dist_self
          omega
        refine ⟨u, w, rfl, by simp [mkTree, hne, hu_mem], by simp [mkTree, hne, hw_mem], Or.inl ?_⟩
        simp only [mkTree, dite_eq_left hne, ite_eq_left hu_mem, ite_eq_right hu_ne_root, hpu,
          dite_eq_left p.isLt]; rfl
      · obtain ⟨hq_lt, hwu, hd⟩ := hpar_some w q.val hpw
        have hwu' : win u = win w := by simpa only [hback] using hwu
        have hw_mem : w ∈ treeNodes (uid (win u)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ w, by rw [← hwu']⟩
        have hw_ne_root : w ≠ treeRoot (uid (win u)) hne := by
          intro heq
          have hwin_eq : win w = treeRoot (uid (win u)) hne :=
            huid.1 (by rw [← hwu']; exact (hroot_spec (uid (win u)) hne).1.symm)
          have hd0 : G.dist (win w) w = 0 := by
            rw [hwin_eq.trans heq.symm]; exact SimpleGraph.dist_self
          omega
        refine ⟨u, w, rfl, by simp [mkTree, hne, hu_mem], by simp [mkTree, hne, hw_mem], Or.inr ?_⟩
        simp only [mkTree, dite_eq_left hne, ite_eq_left hw_mem, ite_eq_right hw_ne_root, hpw,
          dite_eq_left q.isLt]
        congr 1
  -- Assemble `RC : RoutableClustering G 1 r`.
  let RC : RoutableClustering G 1 r :=
    { cluster := clFn
      clusterIds := cids
      tree := mkTree
      mem_clusterIds := fun v cid hv ↦ by
        dsimp only [clFn] at hv
        split_ifs at hv with hall
        cases hv; exact Finset.mem_image.2 ⟨v, Finset.mem_univ v, rfl⟩
      subset_tree := fun v cid hv ↦ by
        dsimp only [clFn] at hv
        split_ifs at hv with hall
        cases hv
        have hne : (treeNodes (uid (win v))).Nonempty :=
          ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩⟩
        simp only [mkTree, dite_eq_left hne, Finset.mem_filter, Finset.mem_univ, true_and,
          treeNodes]
      height_le := fun cid _ v hv ↦ by
        by_cases hne : (treeNodes cid).Nonempty
        · simp only [mkTree, dite_eq_left hne] at hv ⊢
          have hv_cid : uid (win v) = cid := (Finset.mem_filter.1 hv).2
          have hwin_eq : win v = treeRoot cid hne :=
            huid.1 (hv_cid.trans (hroot_spec cid hne).1.symm)
          rw [← hwin_eq]
          have h1 := (hwin_spec v).2.1
          dsimp only [arr, mpxArrTime] at h1
          have hδ := (δ (win v)).isLt
          omega
        · simp only [mkTree, dite_eq_right hne] at hv; exact nomatch hv
      congestion_le := fun e he ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
          let p : Fin (G.degree u) := N.port u ⟨v, hadj⟩
          have hpv : ((N.port u).symm p).1 = v := by simp [p, Equiv.symm_apply_apply]
          have hsub : (cids.filter fun cid ↦ (mkTree cid).usesEdge s(u, v)) ⊆
              {uid (win u)} := by
            intro cid hcid
            have huse := (Finset.mem_filter.1 hcid).2
            rw [← hpv] at huse
            have h := (huses_iff cid u p).1 huse
            exact Finset.mem_singleton.2 h.1
          exact (Finset.card_le_card hsub).trans (by simp) }
  refine ⟨RC, ?_, ?_, ?_, ?_⟩
  · -- `3`-hop separated!
    intro u v c₁ c₂ hu hv hne
    have hcl_u : (∀ w, G.Adj u w → win w = win u) ∧ uid (win u) = c₁ := by
      dsimp only [RC, clFn] at hu; split_ifs at hu with h; exact ⟨h, Option.some.inj hu⟩
    have hcl_v : (∀ w, G.Adj v w → win w = win v) ∧ uid (win v) = c₂ := by
      dsimp only [RC, clFn] at hv; split_ifs at hv with h; exact ⟨h, Option.some.inj hv⟩
    have hwin_ne : win u ≠ win v :=
      fun h ↦ hne (hcl_u.2.symm.trans ((congrArg uid h).trans hcl_v.2))
    by_contra hlt
    push Not at hlt
    have hreach : G.Reachable u v := SimpleGraph.reachable_of_edist_ne_top (ne_top_of_lt hlt)
    obtain ⟨walk, hlen⟩ := hreach.exists_walk_length_eq_dist
    have hd_lt : G.dist u v < 3 := by
      rw [← hreach.coe_dist_eq_edist] at hlt
      exact_mod_cast hlt
    have hlen_lt : walk.length < 3 := by omega
    cases walk with
    | nil => exact hwin_ne rfl
    | cons hadj1 rest =>
      cases rest with
      | nil => exact hwin_ne (hcl_u.1 v hadj1).symm
      | cons hadj2 rest2 =>
        cases rest2 with
        | nil =>
          have h1 := hcl_u.1 _ hadj1
          have h2 := hcl_v.1 _ hadj2.symm
          exact hwin_ne (h1.symm.trans h2)
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hlen_lt
          omega
  · -- Cluster IDs `< (n + 2) ^ c_id`.
    intro cid hcid
    rcases Finset.mem_image.1 hcid with ⟨u, _, rfl⟩
    exact huid_lt (win u)
  · -- `RealizesRoutableClustering N RC out`.
    refine ⟨fun u ↦ (hout_eq u).1, fun u p ↦ ?_⟩
    let w := ((N.port u).symm p).1
    let q := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
    have hte_u := (hout_eq u).2 p
    refine ⟨?_, ?_, ?_⟩
    · rw [hte_u]; split_ifs <;> simp
    · rw [hte_u]; split_ifs <;> simp
    · intro cid
      have huse := huses_iff cid u p
      dsimp only at huse
      rw [hte_u]
      by_cases hcond : parOf u = some p.val ∨ parOf w = some q.val
      · rw [ite_eq_left hcond]
        simp only [List.mem_singleton]
        exact ⟨fun h ↦ ⟨Finset.mem_image.2 ⟨u, Finset.mem_univ u, h.symm⟩,
          huse.2 ⟨h, hcond⟩⟩, fun ⟨_, h⟩ ↦ (huse.1 h).1⟩
      · rw [ite_eq_right hcond]
        simp only [List.not_mem_nil, false_iff, not_and]
        intro _ h; exact hcond (huse.1 h).2
  · -- Boundary criterion!
    intro u
    dsimp only [RC, clFn]
    by_cases h : ∀ w : V, G.Adj u w → win w = win u
    · simp only [ite_eq_left h, Option.isSome_some, true_iff]; exact h
    · simp only [ite_eq_right h, Option.isSome_none, Bool.false_eq_true, false_iff]; exact h

end Papers.arxiv_2011_10014
