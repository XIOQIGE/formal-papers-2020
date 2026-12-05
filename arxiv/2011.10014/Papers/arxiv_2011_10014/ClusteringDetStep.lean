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
public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Clustering Sub-Protocols (Combinators, Discovery, Aggregation, Convergecast)

Provides generic deterministic `PortProtocol` combinators and the first three sub-protocols of
each weighted Rozhoň–Ghaffari clustering step (`rgDiscoverProtocol`, `rgPropSumProtocol`,
`rgConvergecastProtocol`), supporting `ClusteringDetProto`.

## Main definitions

* `Papers.arxiv_2011_10014.portCarry`, `portComapInputWithDeg`, `portMapOutput`,
  `portIndexedLoop`: generic deterministic `PortProtocol` combinators with zero bandwidth overhead.
* `Papers.arxiv_2011_10014.rgDiscoverProtocol`, `rgPropSumProtocol`,
  `rgConvergecastProtocol`: 2-round active blue discovery, 2-round proposal weight aggregation,
  and parallel TDM Steiner-tree convergecast.

## Main results

* `Papers.arxiv_2011_10014.portIndexedLoop_run`: loop semantics for flat-state iteration.
* `Papers.arxiv_2011_10014.rgDiscover_spec`, `rgPropSum_spec`, `rgConvergecast_spec`:
  exact functional specifications of the first three sub-protocols.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph SimpleGraph

/-- Two strictly increasing `List ℕ` values with identical membership are equal. -/
theorem eq_of_pairwise_lt_mem_iff_det {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have := (hmem y).2 (List.mem_cons_self ..)
      simp at this
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      have := (hmem x).1 (List.mem_cons_self ..)
      simp at this
    | cons y ys =>
      rcases List.pairwise_cons.1 h₁ with ⟨hxh, hxs⟩
      rcases List.pairwise_cons.1 h₂ with ⟨hyh, hys⟩
      have hxy : x = y := by
        have hx_in : x ∈ y :: ys := (hmem x).1 (List.mem_cons_self ..)
        have hy_in : y ∈ x :: xs := (hmem y).2 (List.mem_cons_self ..)
        rcases List.mem_cons.1 hx_in with rfl | hx_ys
        · rfl
        · rcases List.mem_cons.1 hy_in with rfl | hy_xs
          · rfl
          · have h1 := hyh x hx_ys
            have h2 := hxh y hy_xs
            omega
      subst hxy
      congr 1
      refine ih hxs hys fun a ↦ ?_
      constructor
      · intro ha
        have hne : a ≠ x := Nat.ne_of_gt (hxh a ha)
        rcases List.mem_cons.1 ((hmem a).1 (List.mem_cons_of_mem x ha)) with rfl | h
        · exact (hne rfl).elim
        · exact h
      · intro ha
        have hne : a ≠ x := Nat.ne_of_gt (hyh a ha)
        rcases List.mem_cons.1 ((hmem a).2 (List.mem_cons_of_mem x ha)) with rfl | h
        · exact (hne rfl).elim
        · exact h

/-! ### Generic Deterministic `PortProtocol` Combinators & Double-Counting Helpers -/

/-- Transform the input of a deterministic `PortProtocol` using the local vertex degree. -/
@[expose] def portComapInputWithDeg {I' I S M O : Type*} (f : ℕ → I' → I)
    (P : PortProtocol I S M O) : PortProtocol I' S M O where
  init d x := P.init d (f d x)
  send := P.send
  recv := P.recv
  output := P.output

theorem portComapInputWithDeg_run {V I' I S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (f : ℕ → I' → I) (P : PortProtocol I S M O)
    (x : V → I') (r : ℕ) (u : V) :
    (portComapInputWithDeg f P).run N x r u = P.run N (fun v ↦ f (G.degree v) (x v)) r u := by
  suffices h : ∀ s v, (portComapInputWithDeg f P).state N x s v =
      P.state N (fun w ↦ f (G.degree w) (x w)) s v from congrArg P.output (h r u)
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro v
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    simp only [ih]
    rfl

/-- Execute an indexed family `P : ℕ → PortProtocol X S M X` of `T_step`-round protocols
sequentially with a single flat state type `X × S`. -/
@[expose] def portIndexedLoop {X S M : Type*} (T_step : ℕ) (P : ℕ → PortProtocol X S M X) :
    PortProtocol X (X × S) M X where
  init d x := (x, (P 0).init d x)
  send r d st port := (P (r / T_step)).send (r % T_step) d st.2 port
  recv r d st inc :=
    let k := r / T_step
    let j := r % T_step
    let s' := (P k).recv j d st.2 inc
    if j + 1 = T_step then
      let x' := (P k).output s'
      (x', (P (k + 1)).init d x')
    else (st.1, s')
  output st := st.1

/-- Output of `portIndexedLoop` after `k * T_step` rounds equals `k`-fold iteration of `P`. -/
theorem portIndexedLoop_run {V X S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {T_step : ℕ} (hT : 0 < T_step) (P : ℕ → PortProtocol X S M X)
    (x : V → X) (k : ℕ) :
    let cur : ℕ → V → X := Nat.rec x (fun m c ↦ (P m).run N c T_step)
    ∀ u : V, (portIndexedLoop T_step P).run N x (k * T_step) u = cur k u := by
  let cur : ℕ → V → X := Nat.rec x (fun m c ↦ (P m).run N c T_step)
  have hst : ∀ m u, (portIndexedLoop T_step P).state N x (m * T_step) u =
      (cur m u, (P m).init (G.degree u) (cur m u)) := by
    intro m
    induction m with
    | zero => intro u; rw [Nat.zero_mul]; rfl
    | succ m ih =>
      -- Inner induction on `j < T_step`.
      have hinner : ∀ j, j < T_step → ∀ u,
          (portIndexedLoop T_step P).state N x (m * T_step + j) u =
            (cur m u, (P m).state N (cur m) j u) := by
        intro j
        induction j with
        | zero => intro _ u; simpa using ih u
        | succ j ihj =>
          intro hj_lt u
          have hj_lt' : j < T_step := by omega
          have hdiv : (m * T_step + j) / T_step = m := by
            rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt hj_lt', add_zero]
          have hmod : (m * T_step + j) % T_step = j := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt']
          have hne : j + 1 ≠ T_step := by omega
          rw [← Nat.add_assoc, PortProtocol.state_succ]
          simp only [ihj hj_lt']
          dsimp only [portIndexedLoop]
          rw [hdiv, hmod, ite_eq_right hne]
          congr 1
      -- Final sub-round `j = T_step - 1` transitions `m → m + 1`.
      intro u
      have hlast_eq : (m + 1) * T_step = (m * T_step + (T_step - 1)) + 1 := by
        have : m * T_step + T_step = (m + 1) * T_step := by ring
        omega
      have hlt_last : T_step - 1 < T_step := by omega
      have hdiv : (m * T_step + (T_step - 1)) / T_step = m := by
        rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt hlt_last, add_zero]
      have hmod : (m * T_step + (T_step - 1)) % T_step = T_step - 1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_last]
      have hlast_add : T_step - 1 + 1 = T_step := by omega
      rw [hlast_eq, PortProtocol.state_succ]
      simp only [hinner (T_step - 1) hlt_last]
      dsimp only [portIndexedLoop]
      rw [hdiv, hmod, ite_eq_left hlast_add]
      have hst_T : (P m).recv (T_step - 1) (G.degree u) ((P m).state N (cur m) (T_step - 1) u)
          (fun i ↦
            have w := (N.port u).symm i
            (P m).send (T_step - 1) (G.degree w.1) ((P m).state N (cur m) (T_step - 1) w.1)
              (N.port w.1 ⟨u, w.2.symm⟩)) =
          (P m).state N (cur m) T_step u := by
        conv_rhs => rw [← hlast_add, PortProtocol.state_succ]
      rw [hst_T]
      rfl
  dsimp only
  intro u
  change (portIndexedLoop T_step P).output ((portIndexedLoop T_step P).state N x (k * T_step) u) = _
  rw [hst k u]
  rfl

private theorem foldl_finRange_add_eq_sum {deg : ℕ} (f : Fin deg → ℕ) :
    (List.finRange deg).foldl (fun a q ↦ a + f q) 0 = ∑ q : Fin deg, f q := by
  have hgen : ∀ (l : List (Fin deg)) (acc : ℕ),
      l.foldl (fun a q ↦ a + f q) acc = acc + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega
  rw [hgen, zero_add]
  have hnd : (List.finRange deg).Nodup := List.nodup_finRange deg
  have hfin : (List.finRange deg).toFinset = (Finset.univ : Finset (Fin deg)) := by
    ext q; simp
  rw [← hfin, List.sum_toFinset _ hnd]

/-- Reversing an incident port recovers the origin vertex and port. -/
theorem port_symm_rev' {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) :
    let m := ((N.port u).symm p).1
    let q : Fin (G.degree m) := N.port m ⟨u, ((N.port u).symm p).2.symm⟩
    ((N.port m).symm q).1 = u ∧
    (N.port ((N.port m).symm q).1 ⟨m, ((N.port m).symm q).2.symm⟩).val = p.val := by
  intro m q
  have hsub : (N.port m).symm q = ⟨u, ((N.port u).symm p).2.symm⟩ := by simp [q]
  refine ⟨congrArg Subtype.val hsub, ?_⟩
  have h1 : ∀ (a : G.neighborSet m), a = ⟨u, ((N.port u).symm p).2.symm⟩ →
      (N.port a.1 ⟨m, a.2.symm⟩).val = p.val := by
    rintro a rfl
    have hm : (⟨m, ((N.port u).symm p).2⟩ : G.neighborSet u) = (N.port u).symm p := Subtype.ext rfl
    change (N.port u ⟨m, ((N.port u).symm p).2⟩).val = p.val
    rw [hm]; simp
  exact h1 ((N.port m).symm q) hsub

/-- Edge-orientation swap for double sums over incident ports. -/
private theorem sum_port_swap {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (f : V → V → ℕ) :
    (∑ u : V, ∑ p : Fin (G.degree u), f u ((N.port u).symm p).1) =
    (∑ v : V, ∑ q : Fin (G.degree v), f ((N.port v).symm q).1 v) := by
  rw [← Fintype.sum_sigma (fun up : Σ u : V, Fin (G.degree u) ↦ f up.1 ((N.port up.1).symm up.2).1),
    ← Fintype.sum_sigma (fun vq : Σ v : V, Fin (G.degree v) ↦ f ((N.port vq.1).symm vq.2).1 vq.1)]
  refine Finset.sum_bij (fun (up : Σ u : V, Fin (G.degree u)) _ ↦
      ⟨((N.port up.1).symm up.2).1,
       N.port ((N.port up.1).symm up.2).1 ⟨up.1, ((N.port up.1).symm up.2).2.symm⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨u₁, p₁⟩ _ ⟨u₂, p₂⟩ _ heq
    have hinv := fun (u : V) (p : Fin (G.degree u)) ↦ port_symm_rev' N u p
    have h1 := hinv u₁ p₁
    have h2 := hinv u₂ p₂
    have hfst : ((N.port u₁).symm p₁).1 = ((N.port u₂).symm p₂).1 := congrArg Sigma.fst heq
    have hsnd :
        (⟨((N.port u₁).symm p₁).1,
          N.port ((N.port u₁).symm p₁).1 ⟨u₁, ((N.port u₁).symm p₁).2.symm⟩⟩ :
          Σ v : V, Fin (G.degree v)) =
        ⟨((N.port u₂).symm p₂).1,
          N.port ((N.port u₂).symm p₂).1 ⟨u₂, ((N.port u₂).symm p₂).2.symm⟩⟩ := heq
    have hu : u₁ = u₂ := by
      have hback : ∀ (a b : Σ v : V, Fin (G.degree v)), a = b →
          ((N.port a.1).symm a.2).1 = ((N.port b.1).symm b.2).1 := fun _ _ h ↦ by subst h; rfl
      have hb := hback _ _ hsnd
      dsimp only at hb
      rw [h1.1, h2.1] at hb
      exact hb
    subst hu
    have hp : p₁.val = p₂.val := by
      have hback : ∀ (a b : Σ v : V, Fin (G.degree v)), a = b →
          (N.port ((N.port a.1).symm a.2).1 ⟨a.1, ((N.port a.1).symm a.2).2.symm⟩).val =
          (N.port ((N.port b.1).symm b.2).1 ⟨b.1, ((N.port b.1).symm b.2).2.symm⟩).val :=
        fun _ _ h ↦ by subst h; rfl
      have hb := hback _ _ hsnd
      dsimp only at hb
      rw [h1.2, h2.2] at hb
      exact hb
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hp))
  · rintro ⟨v, q⟩ _
    let u := ((N.port v).symm q).1
    let p : Fin (G.degree u) := N.port u ⟨v, ((N.port v).symm q).2.symm⟩
    refine ⟨⟨u, p⟩, Finset.mem_univ _, ?_⟩
    obtain ⟨hv, hq⟩ := port_symm_rev' N v q
    refine Sigma.ext hv ?_
    refine heq_of_cast_eq (congrArg (fun z ↦ Fin (G.degree z)) hv) (Fin.ext ?_)
    have hval : ∀ (a : V) (ha : a = v) (x : Fin (G.degree a)),
        (cast (congrArg (fun z ↦ Fin (G.degree z)) ha) x).val = x.val := by
      rintro a rfl x; rfl
    rw [hval _ hv]
    exact hq
  · rintro ⟨u, p⟩ _
    dsimp only
    rw [(port_symm_rev' N u p).1]

/-- Safe `B`-bit encoding of a natural number `v` (returning `0` on overflow). -/
@[expose] def encodeNat (B v : ℕ) : Fin (2 ^ B) :=
  if h : v < 2 ^ B then ⟨v, h⟩ else ⟨0, Nat.two_pow_pos B⟩

theorem encodeNat_val {B v : ℕ} (h : v < 2 ^ B) : (encodeNat B v).val = v := by
  simp [encodeNat, dite_eq_left h]

/-! ### Sub-Protocol 1: 2-Round Active Blue Discovery (`rgDiscoverProtocol`) -/

/-- 2-round `CONGEST` protocol computing `(s, rgBest1, rgBest2)` at every vertex. -/
@[expose] def rgDiscoverProtocol (B : ℕ) :
    CongestProtocol B RGNode (RGNode × Option (ℕ × ℕ) × Option (ℕ × ℕ))
      (RGNode × Option (ℕ × ℕ) × Option (ℕ × ℕ)) where
  init _ s := (s, none, none)
  send r _ st _ :=
    if r = 0 then encodeOptCid B (rgAdv1 st.1)
    else encodeOptCid B (st.2.1.map Prod.fst)
  recv r d st inc :=
    if r = 0 then (st.1, minPortCid d fun p ↦ decodeOptCid (inc p), none)
    else if r = 1 then (st.1, st.2.1, minPortCid d fun p ↦ decodeOptCid (inc p))
    else st
  output st := st

theorem rgDiscover_spec {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {B : ℕ} {cfg : V → RGNode}
    (hfit : ∀ u c, (cfg u).cluster = some c → c + 1 < 2 ^ B) (u : V) :
    (rgDiscoverProtocol B).run N cfg 2 u = (cfg u, rgBest1 N cfg u, rgBest2 N cfg u) := by
  have hst1 : ∀ v, (rgDiscoverProtocol B).state N cfg 1 v = (cfg v, rgBest1 N cfg v, none) := by
    intro v
    rw [PortProtocol.state_succ]
    dsimp only [rgDiscoverProtocol]
    simp only [↓reduceIte]
    congr 1; congr 1
    rw [rgBest1_eq]; congr 1; funext p
    refine decode_encodeOptCid fun c hc ↦ ?_
    rw [rgAdv1_eq] at hc
    split_ifs at hc; exact hfit _ c hc
  change (rgDiscoverProtocol B).output ((rgDiscoverProtocol B).state N cfg 2 u) = _
  rw [PortProtocol.state_succ]
  simp only [hst1]
  dsimp only [rgDiscoverProtocol]
  simp only [one_ne_zero, ↓reduceIte]
  congr 1; congr 1
  rw [rgBest2_eq]; congr 1; funext p
  refine decode_encodeOptCid fun c hc ↦ ?_
  cases hb1 : rgBest1 N cfg ((N.port u).symm p).1 with
  | none => simp [hb1] at hc
  | some cp =>
    rcases cp with ⟨c', p'⟩
    simp only [hb1, Option.map_some, Option.some.injEq] at hc
    subst hc
    obtain ⟨_, _, hcl⟩ := rgBest1_spec N cfg hb1
    exact hfit _ c' hcl

/-! ### Sub-Protocol 2: 2-Round Proposal Aggregation (`rgPropSumProtocol`) -/

/-- Local proposal choice computed directly from `(s, best1, best2)`. -/
@[expose] def localPropChoice (i : ℕ) (s : RGNode) (best1 best2 : Option (ℕ × ℕ)) :
    Option (Bool × ℕ × ℕ) :=
  if isLivingRed i s then
    match best1 with
    | some (c, p) => some (false, c, p)
    | none =>
      match best2 with
      | some (c, p) => some (true, c, p)
      | none => none
  else none

/-- 2-round `CONGEST` protocol aggregating 1-hop and 2-hop proposal weights to active blue
vertices and computing `rgMidSum` at every middle vertex. -/
@[expose] def rgPropSumProtocol (B i : ℕ) :
    CongestProtocol B (RGNode × Option (ℕ × ℕ) × Option (ℕ × ℕ))
      (RGNode × Option (ℕ × ℕ) × Option (Bool × ℕ × ℕ) × ℕ × ℕ)
      (RGNode × Option (ℕ × ℕ) × Option (Bool × ℕ × ℕ) × ℕ × ℕ) where
  init _ x := (x.1, x.2.1, localPropChoice i x.1 x.2.1 x.2.2, 0, 0)
  send r _ st port :=
    if r = 0 then
      match st.2.2.1 with
      | some (false, _, pt) =>
        if pt = port.val then encodeNat B (2 * st.1.weight + 1) else encodeNat B 0
      | some (true, _, pt) =>
        if pt = port.val then encodeNat B (2 * st.1.weight + 2) else encodeNat B 0
      | none => encodeNat B 0
    else
      if 0 < st.2.2.2.1 then
        match st.2.1 with
        | some (_, pw) => if pw = port.val then encodeNat B st.2.2.2.1 else encodeNat B 0
        | none => encodeNat B 0
      else encodeNat B 0
  recv r d st inc :=
    if r = 0 then
      let loc1 := (List.finRange d).foldl (fun acc q ↦
        let m := (inc q).val
        if m % 2 = 1 then acc + m / 2 else acc) 0
      let mid := (List.finRange d).foldl (fun acc q ↦
        let m := (inc q).val
        if 0 < m ∧ m % 2 = 0 then acc + (m - 2) / 2 else acc) 0
      (st.1, st.2.1, st.2.2.1, mid, loc1)
    else if r = 1 then
      let loc2 := (List.finRange d).foldl (fun acc q ↦ acc + (inc q).val) 0
      (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2 + loc2)
    else st
  output st := st

theorem rgPropSum_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {B i : ℕ} {cfg : V → RGNode}
    (hB_w : ∀ u, 2 * (cfg u).weight + 2 < 2 ^ B)
    (hB_tot : (∑ u : V, (cfg u).weight) < 2 ^ B) :
    let inp := fun u ↦ (cfg u, rgBest1 N cfg u, rgBest2 N cfg u)
    let out := (rgPropSumProtocol B i).run N inp 2
    (∀ u, (out u).1 = cfg u ∧ (out u).2.1 = rgBest1 N cfg u ∧
      (out u).2.2.1 = rgPropChoice N i cfg u ∧ (out u).2.2.2.1 = rgMidSum N i cfg u) ∧
    (∀ c : ℕ,
      (∑ w : V, if (cfg w).cluster = some c ∧ (cfg w).active = true then (out w).2.2.2.2 else 0) =
        rgPropWeight N i cfg c) := by
  classical
  intro inp out
  have hch_eq : ∀ u, localPropChoice i (cfg u) (rgBest1 N cfg u) (rgBest2 N cfg u) =
      rgPropChoice N i cfg u := fun _ ↦ rfl
  -- Helper: decode round-0 message from neighbor `r` along port `p_rev`.
  let loc1Val (u : V) (q : Fin (G.degree u)) : ℕ :=
    let r := ((N.port u).symm q).1
    let p_rev := (N.port r ⟨u, ((N.port u).symm q).2.symm⟩).val
    match rgPropChoice N i cfg r with
    | some (false, _, pt) => if pt = p_rev then (cfg r).weight else 0
    | _ => 0
  let midVal (m : V) (q : Fin (G.degree m)) : ℕ :=
    let r := ((N.port m).symm q).1
    let p_rev := (N.port r ⟨m, ((N.port m).symm q).2.symm⟩).val
    match rgPropChoice N i cfg r with
    | some (true, _, pt) => if pt = p_rev then (cfg r).weight else 0
    | _ => 0
  have hmid_eq_sum : ∀ m, rgMidSum N i cfg m = ∑ q : Fin (G.degree m), midVal m q := by
    intro m
    rw [← foldl_finRange_add_eq_sum (midVal m), rgMidSum_eq]
    dsimp only [midVal]
    congr 1; funext acc q
    cases rgPropChoice N i cfg ((N.port m).symm q).1 with
    | none => simp
    | some tr =>
      rcases tr with ⟨bh, c, pt⟩
      cases bh with
      | false => simp
      | true => dsimp only; split_ifs <;> simp
  have hst1 : ∀ u, (rgPropSumProtocol B i).state N inp 1 u =
      (cfg u, rgBest1 N cfg u, rgPropChoice N i cfg u, rgMidSum N i cfg u,
        ∑ q : Fin (G.degree u), loc1Val u q) := by
    intro u
    rw [PortProtocol.state_succ]
    simp only [PortProtocol.state_zero]
    dsimp only [rgPropSumProtocol, inp]
    simp only [↓reduceIte]
    have hdec_loc1 : ∀ q : Fin (G.degree u),
        let r := ((N.port u).symm q).1
        let p_rev := (N.port r ⟨u, ((N.port u).symm q).2.symm⟩).val
        let m := (match rgPropChoice N i cfg r with
          | some (false, _, pt) =>
            if pt = p_rev then encodeNat B (2 * (cfg r).weight + 1) else encodeNat B 0
          | some (true, _, pt) =>
            if pt = p_rev then encodeNat B (2 * (cfg r).weight + 2) else encodeNat B 0
          | none => encodeNat B 0).val
        (if m % 2 = 1 then m / 2 else 0) = loc1Val u q := by
      intro q
      dsimp only [loc1Val]
      cases hch : rgPropChoice N i cfg ((N.port u).symm q).1 with
      | none => simp [encodeNat_val (Nat.two_pow_pos B)]
      | some tr =>
        rcases tr with ⟨bh, c, pt⟩
        cases bh with
        | false =>
          dsimp only
          by_cases hpt : pt = (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val
          · simp only [hpt, ↓reduceIte]
            have hlt : 2 * (cfg ((N.port u).symm q).1).weight + 1 < 2 ^ B := by
              have := hB_w ((N.port u).symm q).1; omega
            rw [encodeNat_val hlt]
            have hmod : (2 * (cfg ((N.port u).symm q).1).weight + 1) % 2 = 1 := by omega
            rw [ite_eq_left hmod]; omega
          · simp only [hpt, ↓reduceIte, encodeNat_val (Nat.two_pow_pos B)]; decide
        | true =>
          dsimp only
          by_cases hpt : pt = (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val
          · simp only [hpt, ↓reduceIte, encodeNat_val (hB_w _)]
            have hmod : (2 * (cfg ((N.port u).symm q).1).weight + 2) % 2 ≠ 1 := by omega
            rw [ite_eq_right hmod]
          · simp only [hpt, ↓reduceIte, encodeNat_val (Nat.two_pow_pos B)]; decide
    have hdec_mid : ∀ q : Fin (G.degree u),
        let r := ((N.port u).symm q).1
        let p_rev := (N.port r ⟨u, ((N.port u).symm q).2.symm⟩).val
        let m := (match rgPropChoice N i cfg r with
          | some (false, _, pt) =>
            if pt = p_rev then encodeNat B (2 * (cfg r).weight + 1) else encodeNat B 0
          | some (true, _, pt) =>
            if pt = p_rev then encodeNat B (2 * (cfg r).weight + 2) else encodeNat B 0
          | none => encodeNat B 0).val
        (if 0 < m ∧ m % 2 = 0 then (m - 2) / 2 else 0) = midVal u q := by
      intro q
      dsimp only [midVal]
      cases hch : rgPropChoice N i cfg ((N.port u).symm q).1 with
      | none => simp [encodeNat_val (Nat.two_pow_pos B)]
      | some tr =>
        rcases tr with ⟨bh, c, pt⟩
        cases bh with
        | false =>
          dsimp only
          by_cases hpt : pt = (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val
          · simp only [hpt, ↓reduceIte]
            have hlt : 2 * (cfg ((N.port u).symm q).1).weight + 1 < 2 ^ B := by
              have := hB_w ((N.port u).symm q).1; omega
            rw [encodeNat_val hlt]
            have hne : ¬(0 < 2 * (cfg ((N.port u).symm q).1).weight + 1 ∧
                (2 * (cfg ((N.port u).symm q).1).weight + 1) % 2 = 0) := by omega
            rw [ite_eq_right hne]
          · simp only [hpt, ↓reduceIte, encodeNat_val (Nat.two_pow_pos B)]; decide
        | true =>
          dsimp only
          by_cases hpt : pt = (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val
          · simp only [hpt, ↓reduceIte, encodeNat_val (hB_w _)]
            have hok : 0 < 2 * (cfg ((N.port u).symm q).1).weight + 2 ∧
                (2 * (cfg ((N.port u).symm q).1).weight + 2) % 2 = 0 := by omega
            rw [ite_eq_left hok]; omega
          · simp only [hpt, ↓reduceIte, encodeNat_val (Nat.two_pow_pos B)]; decide
    have hfold_loc1 :
        (List.finRange (G.degree u)).foldl (fun acc q ↦
          let m := (match rgPropChoice N i cfg ((N.port u).symm q).1 with
            | some (false, _, pt) =>
              if pt = (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val then
                encodeNat B (2 * (cfg ((N.port u).symm q).1).weight + 1) else encodeNat B 0
            | some (true, _, pt) =>
              if pt = (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val then
                encodeNat B (2 * (cfg ((N.port u).symm q).1).weight + 2) else encodeNat B 0
            | none => encodeNat B 0).val
          if m % 2 = 1 then acc + m / 2 else acc) 0 = ∑ q : Fin (G.degree u), loc1Val u q := by
      rw [← foldl_finRange_add_eq_sum (loc1Val u)]
      congr 1; funext acc q
      dsimp only
      have hq := hdec_loc1 q
      dsimp only at hq
      rw [← hq]; split_ifs <;> omega
    have hfold_mid :
        (List.finRange (G.degree u)).foldl (fun acc q ↦
          let m := (match rgPropChoice N i cfg ((N.port u).symm q).1 with
            | some (false, _, pt) =>
              if pt = (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val then
                encodeNat B (2 * (cfg ((N.port u).symm q).1).weight + 1) else encodeNat B 0
            | some (true, _, pt) =>
              if pt = (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val then
                encodeNat B (2 * (cfg ((N.port u).symm q).1).weight + 2) else encodeNat B 0
            | none => encodeNat B 0).val
          if 0 < m ∧ m % 2 = 0 then acc + (m - 2) / 2 else acc) 0 = rgMidSum N i cfg u := by
      rw [hmid_eq_sum u, ← foldl_finRange_add_eq_sum (midVal u)]
      congr 1; funext acc q
      dsimp only
      have hq := hdec_mid q
      dsimp only at hq
      rw [← hq]; split_ifs <;> omega
    congr 1; congr 1; congr 1
    exact Prod.ext (by simpa only [hch_eq] using hfold_mid)
      (by simpa only [hch_eq] using hfold_loc1)
  -- Bound `rgMidSum N i cfg m ≤ ∑ v, (cfg v).weight < 2 ^ B`.
  have hmid_lt_B : ∀ m, rgMidSum N i cfg m < 2 ^ B := by
    intro m
    have hle : rgMidSum N i cfg m ≤ ∑ v : V, (cfg v).weight := by
      rw [hmid_eq_sum m]
      have hinj : Function.Injective (fun q : Fin (G.degree m) ↦ ((N.port m).symm q).1) :=
        fun q₁ q₂ h ↦ (N.port m).symm.injective (Subtype.ext h)
      calc (∑ q : Fin (G.degree m), midVal m q)
          ≤ ∑ q : Fin (G.degree m), (cfg ((N.port m).symm q).1).weight := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            dsimp only [midVal]
            cases rgPropChoice N i cfg ((N.port m).symm q).1 with
            | none => exact Nat.zero_le _
            | some tr =>
              rcases tr with ⟨bh, _, _⟩
              cases bh with
              | false => exact Nat.zero_le _
              | true => dsimp only; split_ifs <;> omega
        _ = ∑ v ∈ Finset.univ.image (fun q : Fin (G.degree m) ↦ ((N.port m).symm q).1),
              (cfg v).weight :=
            (Finset.sum_image (f := fun v ↦ (cfg v).weight)
              (g := fun q : Fin (G.degree m) ↦ ((N.port m).symm q).1)
              (fun _ _ _ _ h ↦ hinj h)).symm
        _ ≤ ∑ v : V, (cfg v).weight :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega
  -- Round 2 state.
  let loc2Val (w : V) (q : Fin (G.degree w)) : ℕ :=
    let m := ((N.port w).symm q).1
    let p_rev := (N.port m ⟨w, ((N.port w).symm q).2.symm⟩).val
    match rgBest1 N cfg m with
    | some (_, pw) => if pw = p_rev then rgMidSum N i cfg m else 0
    | none => 0
  have hout_eq : ∀ u, out u =
      (cfg u, rgBest1 N cfg u, rgPropChoice N i cfg u, rgMidSum N i cfg u,
        (∑ q : Fin (G.degree u), loc1Val u q) + ∑ q : Fin (G.degree u), loc2Val u q) := by
    intro u
    change (rgPropSumProtocol B i).output ((rgPropSumProtocol B i).state N inp 2 u) = _
    rw [PortProtocol.state_succ]
    simp only [hst1]
    dsimp only [rgPropSumProtocol]
    simp only [one_ne_zero, ↓reduceIte]
    congr 1; congr 1; congr 1; congr 1; congr 1
    rw [foldl_finRange_add_eq_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [loc2Val]
    by_cases hmpos : 0 < rgMidSum N i cfg ((N.port u).symm q).1
    · rw [ite_eq_left hmpos]
      cases hb1 : rgBest1 N cfg ((N.port u).symm q).1 with
      | none => simp [encodeNat_val (Nat.two_pow_pos B)]
      | some cp =>
        dsimp only
        split_ifs with hp
        · exact encodeNat_val (hmid_lt_B _)
        · exact encodeNat_val (Nat.two_pow_pos B)
    · rw [ite_eq_right hmpos, encodeNat_val (Nat.two_pow_pos B)]
      have h0 : rgMidSum N i cfg ((N.port u).symm q).1 = 0 := by omega
      cases rgBest1 N cfg ((N.port u).symm q).1 <;> simp [h0]
  refine ⟨fun u ↦ by rw [hout_eq u]; exact ⟨rfl, rfl, rfl, rfl⟩, fun c ↦ ?_⟩
  -- Prove `∑ w active in c, loc1 w + loc2 w = rgPropWeight N i cfg c` via `sum_port_swap`!
  have h1 :
      (∑ w : V, if (cfg w).cluster = some c ∧ (cfg w).active = true then
          ∑ q : Fin (G.degree w), loc1Val w q else 0) =
      ∑ r : V, match rgPropChoice N i cfg r with
        | some (false, c', _) => if c' = c then (cfg r).weight else 0
        | _ => 0 := by
    have hlhs :
        (∑ w : V, if (cfg w).cluster = some c ∧ (cfg w).active = true then
            ∑ q : Fin (G.degree w), loc1Val w q else 0) =
        ∑ w : V, ∑ q : Fin (G.degree w),
          (if (cfg w).cluster = some c ∧ (cfg w).active = true then
            match rgPropChoice N i cfg ((N.port w).symm q).1 with
            | some (false, _, pt) =>
              if ∃ hp : pt < G.degree ((N.port w).symm q).1,
                  ((N.port ((N.port w).symm q).1).symm ⟨pt, hp⟩).1 = w
                then (cfg ((N.port w).symm q).1).weight else 0
            | _ => 0
          else 0) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs with hw
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [loc1Val]
        cases rgPropChoice N i cfg ((N.port w).symm q).1 with
        | none => rfl
        | some tr =>
          rcases tr with ⟨bh, c', pt⟩
          cases bh with
          | true => rfl
          | false =>
            dsimp only
            set r := ((N.port w).symm q).1
            set p_rev := N.port r ⟨w, ((N.port w).symm q).2.symm⟩
            have hiff : pt = p_rev.val ↔
                ∃ hp : pt < G.degree r, ((N.port r).symm ⟨pt, hp⟩).1 = w := by
              constructor
              · rintro rfl; exact ⟨p_rev.isLt, by simp [p_rev]⟩
              · rintro ⟨hp, hw_eq⟩
                have hpeq : (⟨pt, hp⟩ : Fin (G.degree r)) = p_rev :=
                  (N.port r).symm.injective (Subtype.ext (by simp [p_rev, hw_eq]))
                exact congrArg Fin.val hpeq
            by_cases h : pt = p_rev.val
            · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
            · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h)]
      · simp
    rw [hlhs, sum_port_swap N (fun w r ↦
      if (cfg w).cluster = some c ∧ (cfg w).active = true then
        match rgPropChoice N i cfg r with
        | some (false, _, pt) =>
          if ∃ hp : pt < G.degree r, ((N.port r).symm ⟨pt, hp⟩).1 = w then (cfg r).weight else 0
        | _ => 0
      else 0)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    cases hch : rgPropChoice N i cfg r with
    | none => simp
    | some tr =>
      rcases tr with ⟨bh, c', pt⟩
      cases bh with
      | true => simp
      | false =>
        have hb1 : rgBest1 N cfg r = some (c', pt) := by
          rw [rgPropChoice_eq] at hch
          split_ifs at hch
          cases hb : rgBest1 N cfg r with
          | none => rw [hb] at hch; cases hb2 : rgBest2 N cfg r <;> simp [hb2] at hch
          | some cp =>
            rcases cp with ⟨c1, p1⟩; rw [hb] at hch
            rcases Option.some.inj hch with heq
            rcases Prod.mk.inj heq with ⟨_, heq2⟩
            rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩; rfl
        obtain ⟨hp, hact_w, hcl_w⟩ := rgBest1_spec N cfg hb1
        let q₀ : Fin (G.degree r) := ⟨pt, hp⟩
        rw [Finset.sum_eq_single q₀]
        · have hex : ∃ hp' : pt < G.degree r,
              ((N.port r).symm ⟨pt, hp'⟩).1 = ((N.port r).symm q₀).1 :=
            ⟨hp, rfl⟩
          dsimp only
          rw [ite_eq_left hex]
          by_cases hce : c' = c
          · subst hce; rw [ite_eq_left ⟨hcl_w, hact_w⟩, ite_eq_left rfl]
          · rw [ite_eq_right (fun h ↦ hce (Option.some.inj (hcl_w.symm.trans h.1))),
              ite_eq_right hce]
        · intro q _ hne
          dsimp only
          have hno : ¬∃ hp' : pt < G.degree r,
              ((N.port r).symm ⟨pt, hp'⟩).1 = ((N.port r).symm q).1 := by
            rintro ⟨hp', heq⟩
            have := (N.port r).symm.injective (Subtype.ext heq)
            exact hne this.symm
          rw [ite_eq_right hno]; split_ifs <;> rfl
        · intro h; exact absurd (Finset.mem_univ q₀) h
  have h2_mid :
      (∑ w : V, if (cfg w).cluster = some c ∧ (cfg w).active = true then
          ∑ q : Fin (G.degree w), loc2Val w q else 0) =
      ∑ m : V, if (rgBest1 N cfg m).map Prod.fst = some c then rgMidSum N i cfg m else 0 := by
    have hlhs :
        (∑ w : V, if (cfg w).cluster = some c ∧ (cfg w).active = true then
            ∑ q : Fin (G.degree w), loc2Val w q else 0) =
        ∑ w : V, ∑ q : Fin (G.degree w),
          (if (cfg w).cluster = some c ∧ (cfg w).active = true then
            match rgBest1 N cfg ((N.port w).symm q).1 with
            | some (_, pw) =>
              if ∃ hp : pw < G.degree ((N.port w).symm q).1,
                  ((N.port ((N.port w).symm q).1).symm ⟨pw, hp⟩).1 = w
                then rgMidSum N i cfg ((N.port w).symm q).1 else 0
            | none => 0
          else 0) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs with hw
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [loc2Val]
        cases rgBest1 N cfg ((N.port w).symm q).1 with
        | none => rfl
        | some cp =>
          rcases cp with ⟨c', pw⟩
          dsimp only
          set m := ((N.port w).symm q).1
          set p_rev := N.port m ⟨w, ((N.port w).symm q).2.symm⟩
          have hiff : pw = p_rev.val ↔
              ∃ hp : pw < G.degree m, ((N.port m).symm ⟨pw, hp⟩).1 = w := by
            constructor
            · rintro rfl; exact ⟨p_rev.isLt, by simp [p_rev]⟩
            · rintro ⟨hp, hw_eq⟩
              have hpeq : (⟨pw, hp⟩ : Fin (G.degree m)) = p_rev :=
                (N.port m).symm.injective (Subtype.ext (by simp [p_rev, hw_eq]))
              exact congrArg Fin.val hpeq
          by_cases h : pw = p_rev.val
          · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
          · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h)]
      · simp
    rw [hlhs, sum_port_swap N (fun w m ↦
      if (cfg w).cluster = some c ∧ (cfg w).active = true then
        match rgBest1 N cfg m with
        | some (_, pw) =>
          if ∃ hp : pw < G.degree m, ((N.port m).symm ⟨pw, hp⟩).1 = w then rgMidSum N i cfg m else 0
        | none => 0
      else 0)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    cases hb1 : rgBest1 N cfg m with
    | none => simp
    | some cp =>
      rcases cp with ⟨c', pw⟩
      obtain ⟨hp, hact_w, hcl_w⟩ := rgBest1_spec N cfg hb1
      let q₀ : Fin (G.degree m) := ⟨pw, hp⟩
      rw [Finset.sum_eq_single q₀]
      · have hex : ∃ hp' : pw < G.degree m,
            ((N.port m).symm ⟨pw, hp'⟩).1 = ((N.port m).symm q₀).1 :=
          ⟨hp, rfl⟩
        dsimp only
        rw [ite_eq_left hex]
        by_cases hce : c' = c
        · subst hce; rw [ite_eq_left ⟨hcl_w, hact_w⟩]; simp
        · rw [ite_eq_right (fun h ↦ hce (Option.some.inj (hcl_w.symm.trans h.1)))]; simp [hce]
      · intro q _ hne
        dsimp only
        have hno : ¬∃ hp' : pw < G.degree m,
            ((N.port m).symm ⟨pw, hp'⟩).1 = ((N.port m).symm q).1 := by
          rintro ⟨hp', heq⟩
          exact hne ((N.port m).symm.injective (Subtype.ext heq)).symm
        rw [ite_eq_right hno]; split_ifs <;> rfl
      · intro h; exact absurd (Finset.mem_univ q₀) h
  have h2 :
      (∑ m : V, if (rgBest1 N cfg m).map Prod.fst = some c then rgMidSum N i cfg m else 0) =
      ∑ r : V, match rgPropChoice N i cfg r with
        | some (true, c', _) => if c' = c then (cfg r).weight else 0
        | _ => 0 := by
    have hlhs :
        (∑ m : V, if (rgBest1 N cfg m).map Prod.fst = some c then rgMidSum N i cfg m else 0) =
        ∑ m : V, ∑ q : Fin (G.degree m),
          (if (rgBest1 N cfg m).map Prod.fst = some c then
            match rgPropChoice N i cfg ((N.port m).symm q).1 with
            | some (true, _, pt) =>
              if ∃ hp : pt < G.degree ((N.port m).symm q).1,
                  ((N.port ((N.port m).symm q).1).symm ⟨pt, hp⟩).1 = m
                then (cfg ((N.port m).symm q).1).weight else 0
            | _ => 0
          else 0) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hm
      · rw [hmid_eq_sum m]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [midVal]
        cases rgPropChoice N i cfg ((N.port m).symm q).1 with
        | none => rfl
        | some tr =>
          rcases tr with ⟨bh, c', pt⟩
          cases bh with
          | false => rfl
          | true =>
            dsimp only
            set r := ((N.port m).symm q).1
            set p_rev := N.port r ⟨m, ((N.port m).symm q).2.symm⟩
            have hiff : pt = p_rev.val ↔
                ∃ hp : pt < G.degree r, ((N.port r).symm ⟨pt, hp⟩).1 = m := by
              constructor
              · rintro rfl; exact ⟨p_rev.isLt, by simp [p_rev]⟩
              · rintro ⟨hp, hm_eq⟩
                have hpeq : (⟨pt, hp⟩ : Fin (G.degree r)) = p_rev :=
                  (N.port r).symm.injective (Subtype.ext (by simp [p_rev, hm_eq]))
                exact congrArg Fin.val hpeq
            by_cases h : pt = p_rev.val
            · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
            · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h)]
      · simp
    rw [hlhs, sum_port_swap N (fun m r ↦
      if (rgBest1 N cfg m).map Prod.fst = some c then
        match rgPropChoice N i cfg r with
        | some (true, _, pt) =>
          if ∃ hp : pt < G.degree r, ((N.port r).symm ⟨pt, hp⟩).1 = m then (cfg r).weight else 0
        | _ => 0
      else 0)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    cases hch : rgPropChoice N i cfg r with
    | none => simp
    | some tr =>
      rcases tr with ⟨bh, c', pt⟩
      cases bh with
      | false => simp
      | true =>
        have hb2 : rgBest2 N cfg r = some (c', pt) := by
          rw [rgPropChoice_eq] at hch
          split_ifs at hch
          cases hb1 : rgBest1 N cfg r with
          | some _ => simp [hb1] at hch
          | none =>
            rw [hb1] at hch
            cases hb : rgBest2 N cfg r with
            | none => simp [hb] at hch
            | some cp =>
              rcases cp with ⟨c1, p1⟩; rw [hb] at hch
              rcases Option.some.inj hch with heq
              rcases Prod.mk.inj heq with ⟨_, heq2⟩
              rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩; rfl
        obtain ⟨hp, pw, hmb1⟩ := rgBest2_spec N cfg hb2
        let q₀ : Fin (G.degree r) := ⟨pt, hp⟩
        rw [Finset.sum_eq_single q₀]
        · have hex : ∃ hp' : pt < G.degree r,
              ((N.port r).symm ⟨pt, hp'⟩).1 = ((N.port r).symm q₀).1 :=
            ⟨hp, rfl⟩
          dsimp only
          rw [ite_eq_left hex, hmb1]
          by_cases hce : c' = c <;> simp [hce]
        · intro q _ hne
          dsimp only
          have hno : ¬∃ hp' : pt < G.degree r,
              ((N.port r).symm ⟨pt, hp'⟩).1 = ((N.port r).symm q).1 := by
            rintro ⟨hp', heq⟩
            exact hne ((N.port r).symm.injective (Subtype.ext heq)).symm
          rw [ite_eq_right hno]; split_ifs <;> rfl
        · intro h; exact absurd (Finset.mem_univ q₀) h
  have hsplit :
      (∑ w : V, if (cfg w).cluster = some c ∧ (cfg w).active = true then (out w).2.2.2.2 else 0) =
      (∑ w : V, if (cfg w).cluster = some c ∧ (cfg w).active = true then
          ∑ q : Fin (G.degree w), loc1Val w q else 0) +
      (∑ w : V, if (cfg w).cluster = some c ∧ (cfg w).active = true then
          ∑ q : Fin (G.degree w), loc2Val w q else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hout_eq w]; dsimp only
    split_ifs <;> omega
  rw [hsplit, h1, h2_mid, h2, ← Finset.sum_add_distrib, rgPropWeight_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases rgPropChoice N i cfg r with
  | none => simp
  | some tr =>
    rcases tr with ⟨bh, c', pt⟩
    cases bh <;> dsimp only <;> by_cases hce : c' = c <;> simp [hce]

/-! ### Sub-Protocol 3: Parallel TDM Tree Convergecast (`rgConvergecastProtocol`) -/

/-- `H_cap * C_cap`-round parallel TDM convergecast over all Steiner trees `T_c`: sweeps levels
`h = H_cap, H_cap - 1, ..., 1`, accumulating `initVal` into each tree root `r`. -/
@[expose] def rgConvergecastProtocol (B C_cap H_cap : ℕ) :
    CongestProtocol B (RGNode × (ℕ → ℕ)) (RGNode × (ℕ → ℕ)) (ℕ → ℕ) where
  init _ x := x
  send r _ st port :=
    let step := r / C_cap
    let slot := r % C_cap
    let h := H_cap - step
    if step < H_cap then
      match (st.1.edgeTrees port.val)[slot]? with
      | some c =>
        if st.1.treeIn c && decide (st.1.treeLevel c = h) &&
            decide (st.1.treeParent c = some port.val) then
          encodeNat B (st.2 c)
        else encodeNat B 0
      | none => encodeNat B 0
    else encodeNat B 0
  recv r d st inc :=
    let step := r / C_cap
    let slot := r % C_cap
    if step < H_cap then
      (st.1, fun c ↦ st.2 c + (List.finRange d).foldl (fun a q ↦
        if (st.1.edgeTrees q.val)[slot]? = some c then a + (inc q).val else a) 0)
    else st
  output st := st.2

/-- Exact specification of `rgConvergecastProtocol` via the level-sweep conservation law:
every root `r` receives `∑ u, initVal u (uid r)`. -/
theorem rgConvergecast_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {x : V → WeightedClusterInput} {B C_cap H_cap i stepLvl : ℕ}
    {cfg : V → RGNode} (hinv : RGInvariant N x i stepLvl cfg)
    (hC_pos : 0 < C_cap) (hH_ge : stepLvl ≤ H_cap)
    (hcong : ∀ u (p : Fin (G.degree u)), ((cfg u).edgeTrees p.val).length ≤ C_cap)
    (val : V → ℕ → ℕ)
    (hsupp : ∀ u c, (cfg u).treeIn c = false → val u c = 0)
    (hB_sum : ∀ r : V, (∑ u : V, val u (x r).uid) < 2 ^ B) (r : V) :
    (rgConvergecastProtocol B C_cap H_cap).run N (fun u ↦ (cfg u, val u)) (H_cap * C_cap) r
      (x r).uid = ∑ u : V, val u (x r).uid := by
  classical
  let P := rgConvergecastProtocol B C_cap H_cap
  let inp := fun u ↦ (cfg u, val u)
  set c := (x r).uid
  -- Symmetry of `edgeTrees` across every edge `{u, w}`!
  have hedge_symm : ∀ u (p : Fin (G.degree u)),
      let w := ((N.port u).symm p).1
      let p_rev := (N.port w ⟨u, ((N.port u).symm p).2.symm⟩).val
      (cfg u).edgeTrees p.val = (cfg w).edgeTrees p_rev := by
    intro u p
    let w := ((N.port u).symm p).1
    let q : Fin (G.degree w) := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
    have h1 := hinv.edge_trees u p
    have h2 := hinv.edge_trees w q
    obtain ⟨hu_eq, hp_eq⟩ := port_symm_rev' N u p
    have hmem : ∀ cid, cid ∈ (cfg u).edgeTrees p.val ↔ cid ∈ (cfg w).edgeTrees q.val := by
      intro cid
      rw [h1.2 cid, h2.2 cid]
      have hpar_eq : (cfg ((N.port w).symm q).1).treeParent cid = (cfg u).treeParent cid :=
        congrArg (fun v ↦ (cfg v).treeParent cid) hu_eq
      rw [hp_eq, hpar_eq]
      tauto
    exact eq_of_pairwise_lt_mem_iff_det h1.1 h2.1 hmem
  -- Unique `treeLevel = 0` vertex in `T_c` is root `r`.
  have hzero_eq_r : ∀ u : V, (cfg u).treeIn c = true → (cfg u).treeLevel c = 0 → u = r := by
    intro u hu hl0
    by_contra hne
    obtain ⟨_, _, _, hwlvl, _⟩ := hinv.tree_parent r u hu hne
    dsimp only [c] at hl0
    omega
  -- Conservation invariant across `step = 0 .. H_cap` (and static `st.1 = cfg u`).
  have hinv_step : ∀ step ≤ H_cap,
      (∀ u, (P.state N inp (step * C_cap) u).1 = cfg u) ∧
      (∑ u ∈ Finset.univ.filter fun u ↦
          (cfg u).treeIn c = true ∧ (cfg u).treeLevel c ≤ H_cap - step,
          (P.state N inp (step * C_cap) u).2 c) = ∑ u : V, val u c := by
    intro step
    induction step with
    | zero =>
      intro _
      refine ⟨fun u ↦ by rw [Nat.zero_mul]; rfl, ?_⟩
      rw [Nat.zero_mul, Nat.sub_zero, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hin : (cfg u).treeIn c = true
      · have hle : (cfg u).treeLevel c ≤ H_cap := (hinv.tree_level_le u c hin).trans hH_ge
        rw [ite_eq_left ⟨hin, hle⟩]; rfl
      · have hf : (cfg u).treeIn c = false := Bool.eq_false_iff.2 hin
        rw [ite_eq_right (fun h ↦ by rw [hf] at h; cases h.1)]
        exact (hsupp u c hf).symm
    | succ step ih =>
      intro hstep_le
      obtain ⟨hcfg_s, hcons_s⟩ := ih (by omega)
      have hstep_lt : step < H_cap := by omega
      let h_cur := H_cap - step
      have hh_pos : 0 < h_cur := by omega
      have hacc_lt_B : ∀ u : V, (cfg u).treeIn c = true → (cfg u).treeLevel c = h_cur →
          (P.state N inp (step * C_cap) u).2 c < 2 ^ B := by
        intro u hu hl
        have hmem : u ∈ Finset.univ.filter fun v ↦
            (cfg v).treeIn c = true ∧ (cfg v).treeLevel c ≤ H_cap - step :=
          Finset.mem_filter.2 ⟨Finset.mem_univ u, hu, by omega⟩
        have hle := Finset.single_le_sum (f := fun v ↦ (P.state N inp (step * C_cap) v).2 c)
          (fun _ _ ↦ Nat.zero_le _) hmem
        rw [hcons_s] at hle
        exact lt_of_le_of_lt hle (hB_sum r)
      -- Track slot `t = 0 .. C_cap` within `step`:
      -- `sendVal u q` = what neighbor `q` sends to `u` for cluster `c` in `step`.
      let sendChild (u : V) (q : Fin (G.degree u)) : ℕ :=
        let v := ((N.port u).symm q).1
        let p_rev := (N.port v ⟨u, ((N.port u).symm q).2.symm⟩).val
        if (cfg v).treeIn c = true ∧ (cfg v).treeLevel c = h_cur ∧
            (cfg v).treeParent c = some p_rev
          then (P.state N inp (step * C_cap) v).2 c else 0
      -- Inner induction on `t ≤ C_cap`: static `st.1 = cfg u`, and accumulated slot sums.
      have hslot_inv : ∀ t ≤ C_cap,
          (∀ u, (P.state N inp (step * C_cap + t) u).1 = cfg u) ∧
          (∀ u, (P.state N inp (step * C_cap + t) u).2 c =
            (P.state N inp (step * C_cap) u).2 c +
              ∑ q : Fin (G.degree u),
                if ∃ sl < t, ((cfg u).edgeTrees q.val)[sl]? = some c then
                  sendChild u q else 0) := by
        intro t
        induction t with
        | zero =>
          intro _
          refine ⟨fun u ↦ by simpa using hcfg_s u, fun u ↦ by simp⟩
        | succ t iht =>
          intro ht_le
          obtain ⟨hcfg_t, hacc_t⟩ := iht (by omega)
          have ht_lt : t < C_cap := by omega
          have hdiv : (step * C_cap + t) / C_cap = step := by
            rw [Nat.mul_comm, Nat.mul_add_div hC_pos, Nat.div_eq_of_lt ht_lt, add_zero]
          have hmod : (step * C_cap + t) % C_cap = t := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_lt]
          -- Any vertex `v` at level `h_cur` has no child at level `h_cur`, so `sendChild v q = 0`.
          have hno_child_at_h : ∀ v, (cfg v).treeLevel c = h_cur →
              ∀ q : Fin (G.degree v), sendChild v q = 0 := by
            intro v hlv q
            dsimp only [sendChild]
            split_ifs with hcond
            · rcases hcond with ⟨hvin, hvlvl, hvpar⟩
              let ch := ((N.port v).symm q).1
              have hch_ne : ch ≠ r := fun h ↦ by
                subst h; rw [(hinv.tree_root ch).2.2] at hvlvl; omega
              obtain ⟨p', hp', _, hpar_lvl, _⟩ := hinv.tree_parent r ch hvin hch_ne
              have hpeq : p'.val = (N.port ch ⟨v, ((N.port v).symm q).2.symm⟩).val :=
                Option.some.inj (hp'.symm.trans hvpar)
              have hpar_eq : ((N.port ch).symm p').1 = v := by
                have hp_fin : p' = N.port ch ⟨v, ((N.port v).symm q).2.symm⟩ := Fin.ext hpeq
                rw [hp_fin]; simp
              rw [hpar_eq] at hpar_lvl
              change (cfg v).treeLevel c < (cfg ((N.port v).symm q).1).treeLevel c at hpar_lvl
              omega
            · rfl
          have hacc_unch : ∀ v, (cfg v).treeIn c = true → (cfg v).treeLevel c = h_cur →
              (P.state N inp (step * C_cap + t) v).2 c = (P.state N inp (step * C_cap) v).2 c := by
            intro v _ hlv
            rw [hacc_t v]
            have h0 : (∑ q : Fin (G.degree v),
                if ∃ sl < t, ((cfg v).edgeTrees q.val)[sl]? = some c then
                  sendChild v q else 0) = 0 :=
              Finset.sum_eq_zero fun q _ ↦ by rw [hno_child_at_h v hlv q]; simp
            rw [h0, add_zero]
          have hrecv1 : ∀ r_rnd d (st : RGNode × (ℕ → ℕ)) inc,
              (P.recv r_rnd d st inc).1 = st.1 := by
            intro r_rnd d st inc; dsimp only [P, rgConvergecastProtocol]; split_ifs <;> rfl
          have hrecv2 : ∀ r_rnd d (st : RGNode × (ℕ → ℕ)) inc, r_rnd / C_cap < H_cap →
              (P.recv r_rnd d st inc).2 c = st.2 c + (List.finRange d).foldl (fun a q ↦
                if (st.1.edgeTrees q.val)[r_rnd % C_cap]? = some c then
                  a + (inc q).val else a) 0 := by
            intro r_rnd d st inc hlt
            dsimp only [P, rgConvergecastProtocol]; rw [ite_eq_left hlt]
          refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
          · rw [← Nat.add_assoc, PortProtocol.state_succ, hrecv1, hcfg_t u]
          · rw [← Nat.add_assoc, PortProtocol.state_succ,
              hrecv2 _ _ _ _ (by rw [hdiv]; exact hstep_lt), hmod, hcfg_t u, hacc_t u, add_assoc]
            congr 1
            have hfold_eq :
                (List.finRange (G.degree u)).foldl (fun a q ↦
                  if ((cfg u).edgeTrees q.val)[t]? = some c then
                    a + (P.send (step * C_cap + t) (G.degree ((N.port u).symm q).1)
                      (P.state N inp (step * C_cap + t) ((N.port u).symm q).1)
                      (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩)).val
                  else a) 0 =
                ∑ q : Fin (G.degree u),
                  if ((cfg u).edgeTrees q.val)[t]? = some c then sendChild u q else 0 := by
              rw [← foldl_finRange_add_eq_sum]
              congr 1; funext a q
              by_cases hsl : ((cfg u).edgeTrees q.val)[t]? = some c
              · rw [ite_eq_left hsl, ite_eq_left hsl]
                congr 1
                have hsend_eq : ∀ r_rnd d (st : RGNode × (ℕ → ℕ)) (port : Fin d),
                    r_rnd / C_cap < H_cap →
                    P.send r_rnd d st port =
                      match (st.1.edgeTrees port.val)[r_rnd % C_cap]? with
                      | some c' =>
                        if st.1.treeIn c' && decide (st.1.treeLevel c' = H_cap - r_rnd / C_cap) &&
                            decide (st.1.treeParent c' = some port.val) then
                          encodeNat B (st.2 c')
                        else encodeNat B 0
                      | none => encodeNat B 0 := by
                  intro r_rnd d st port hlt
                  dsimp only [P, rgConvergecastProtocol]; rw [ite_eq_left hlt]
                rw [hsend_eq _ _ _ _ (by rw [hdiv]; exact hstep_lt), hdiv, hmod, hcfg_t _]
                have hsym_q := hedge_symm u q
                rw [← hsym_q, hsl]
                dsimp only [sendChild]
                by_cases hcond : (cfg ((N.port u).symm q).1).treeIn c = true ∧
                    (cfg ((N.port u).symm q).1).treeLevel c = h_cur ∧
                    (cfg ((N.port u).symm q).1).treeParent c =
                      some (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val
                · have hb : ((cfg ((N.port u).symm q).1).treeIn c &&
                      decide ((cfg ((N.port u).symm q).1).treeLevel c = h_cur) &&
                      decide ((cfg ((N.port u).symm q).1).treeParent c =
                        some (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val)) =
                      true := by simp [hcond.1, hcond.2.1, hcond.2.2]
                  rw [ite_eq_left hb, ite_eq_left hcond, hacc_unch _ hcond.1 hcond.2.1]
                  exact encodeNat_val (hacc_lt_B _ hcond.1 hcond.2.1)
                · have hb : ¬(((cfg ((N.port u).symm q).1).treeIn c &&
                      decide ((cfg ((N.port u).symm q).1).treeLevel c = h_cur) &&
                      decide ((cfg ((N.port u).symm q).1).treeParent c =
                        some (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val)) =
                      true) := by
                    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
                    exact fun ⟨h1, h2⟩ h3 ↦ hcond ⟨h1, h2, h3⟩
                  rw [ite_eq_right hb, ite_eq_right hcond]
                  exact encodeNat_val (Nat.two_pow_pos B)
              · rw [ite_eq_right hsl, ite_eq_right hsl, add_zero]
            rw [hfold_eq, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            have hnd : ((cfg u).edgeTrees q.val).Nodup :=
              ((hinv.edge_trees u q).1).imp fun h ↦ Nat.ne_of_lt h
            by_cases hex_lt : ∃ sl < t, ((cfg u).edgeTrees q.val)[sl]? = some c
            · obtain ⟨sl, hsl_lt, hsl_eq⟩ := hex_lt
              have hnot_t : ((cfg u).edgeTrees q.val)[t]? ≠ some c := by
                intro ht_eq
                have h1 := List.getElem?_eq_some_iff.1 hsl_eq
                have h2 := List.getElem?_eq_some_iff.1 ht_eq
                rcases h1 with ⟨hl1, hg1⟩; rcases h2 with ⟨hl2, hg2⟩
                have := (List.Nodup.getElem_inj_iff hnd).1 (hg1.trans hg2.symm)
                omega
              have hex_succ : ∃ sl < t + 1, ((cfg u).edgeTrees q.val)[sl]? = some c :=
                ⟨sl, by omega, hsl_eq⟩
              rw [ite_eq_left ⟨sl, hsl_lt, hsl_eq⟩, ite_eq_right hnot_t, ite_eq_left hex_succ,
                add_zero]
            · by_cases ht_eq : ((cfg u).edgeTrees q.val)[t]? = some c
              · have hex_succ : ∃ sl < t + 1, ((cfg u).edgeTrees q.val)[sl]? = some c :=
                  ⟨t, Nat.lt_succ_self t, ht_eq⟩
                rw [ite_eq_right hex_lt, ite_eq_left ht_eq, ite_eq_left hex_succ, zero_add]
              · have hnot_succ : ¬∃ sl < t + 1, ((cfg u).edgeTrees q.val)[sl]? = some c := by
                  rintro ⟨sl, hsl, hget⟩
                  by_cases hst : sl = t
                  · exact ht_eq (hst ▸ hget)
                  · exact hex_lt ⟨sl, by omega, hget⟩
                rw [ite_eq_right hex_lt, ite_eq_right ht_eq, ite_eq_right hnot_succ, add_zero]
      -- Finish `step → step + 1` using `hslot_inv C_cap le_rfl` and `sum_port_swap`!
      obtain ⟨hcfg_next, hacc_next⟩ := hslot_inv C_cap le_rfl
      have hmul_eq : (step + 1) * C_cap = step * C_cap + C_cap := by ring
      rw [hmul_eq]
      refine ⟨hcfg_next, ?_⟩
      -- For every `u` and `q`, `edgeTrees[sl]? = some c` holds for some `sl < C_cap` when active.
      have hacc_clean : ∀ u, (P.state N inp (step * C_cap + C_cap) u).2 c =
          (P.state N inp (step * C_cap) u).2 c + ∑ q : Fin (G.degree u), sendChild u q := by
        intro u
        rw [hacc_next u]; congr 1
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hex : ∃ sl < C_cap, ((cfg u).edgeTrees q.val)[sl]? = some c
        · rw [ite_eq_left hex]
        · rw [ite_eq_right hex]
          dsimp only [sendChild]
          split_ifs with hcond
          · exfalso
            have hmem : c ∈ (cfg u).edgeTrees q.val :=
              ((hinv.edge_trees u q).2 c).2 (Or.inr hcond.2.2)
            obtain ⟨sl, hsl_lt, hsl_get⟩ := List.mem_iff_getElem.1 hmem
            exact hex ⟨sl, lt_of_lt_of_le hsl_lt (hcong u q),
              List.getElem?_eq_some_iff.2 ⟨hsl_lt, hsl_get⟩⟩
          · rfl
      -- Compute sum over `T_c` at level `≤ H_cap - (step + 1) = h_cur - 1`!
      let S_lt := Finset.univ.filter fun u ↦
        (cfg u).treeIn c = true ∧ (cfg u).treeLevel c ≤ H_cap - (step + 1)
      let S_eq := Finset.univ.filter fun u ↦ (cfg u).treeIn c = true ∧ (cfg u).treeLevel c = h_cur
      let S_le := Finset.univ.filter fun u ↦ (cfg u).treeIn c = true ∧ (cfg u).treeLevel c ≤ h_cur
      have hrecv_eq_eq :
          (∑ u ∈ S_lt, ∑ q : Fin (G.degree u), sendChild u q) =
          ∑ v ∈ S_eq, (P.state N inp (step * C_cap) v).2 c := by
        rw [Finset.sum_filter]
        have hlhs :
            (∑ u : V, if (cfg u).treeIn c = true ∧ (cfg u).treeLevel c ≤ H_cap - (step + 1) then
                ∑ q : Fin (G.degree u), sendChild u q else 0) =
            ∑ u : V, ∑ q : Fin (G.degree u),
              (if (cfg u).treeIn c = true ∧ (cfg u).treeLevel c ≤ H_cap - (step + 1) then
                if (cfg ((N.port u).symm q).1).treeIn c = true ∧
                    (cfg ((N.port u).symm q).1).treeLevel c = h_cur ∧
                    (∃ hp : ∃ p, (cfg ((N.port u).symm q).1).treeParent c = some p,
                      ∃ hlt : Classical.choose hp < G.degree ((N.port u).symm q).1,
                        ((N.port ((N.port u).symm q).1).symm ⟨Classical.choose hp, hlt⟩).1 = u)
                  then (P.state N inp (step * C_cap) ((N.port u).symm q).1).2 c else 0
              else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          split_ifs with hu
          · refine Finset.sum_congr rfl fun q _ ↦ ?_
            dsimp only [sendChild]
            set v := ((N.port u).symm q).1
            set p_rev := N.port v ⟨u, ((N.port u).symm q).2.symm⟩
            have hiff : (cfg v).treeParent c = some p_rev.val ↔
                ∃ hp : ∃ p, (cfg v).treeParent c = some p,
                  ∃ hlt : Classical.choose hp < G.degree v,
                    ((N.port v).symm ⟨Classical.choose hp, hlt⟩).1 = u := by
              constructor
              · intro hpar
                have hex : ∃ p, (cfg v).treeParent c = some p := ⟨p_rev.val, hpar⟩
                have hc_eq : Classical.choose hex = p_rev.val :=
                  Option.some.inj ((Classical.choose_spec hex).symm.trans hpar)
                refine ⟨hex, hc_eq ▸ p_rev.isLt, ?_⟩
                have hfin :
                    (⟨Classical.choose hex, hc_eq ▸ p_rev.isLt⟩ : Fin (G.degree v)) = p_rev :=
                  Fin.ext hc_eq
                rw [hfin]; simp [p_rev]
              · rintro ⟨hex, hlt, hu_eq⟩
                have hfin : (⟨Classical.choose hex, hlt⟩ : Fin (G.degree v)) = p_rev :=
                  (N.port v).symm.injective (Subtype.ext (by simp [p_rev, hu_eq]))
                rw [← congrArg Fin.val hfin]; exact Classical.choose_spec hex
            by_cases hc1 : (cfg v).treeIn c = true ∧ (cfg v).treeLevel c = h_cur
            · by_cases hp : (cfg v).treeParent c = some p_rev.val
              · rw [ite_eq_left ⟨hc1.1, hc1.2, hp⟩, ite_eq_left ⟨hc1.1, hc1.2, hiff.1 hp⟩]
              · rw [ite_eq_right (fun h ↦ hp h.2.2), ite_eq_right (fun h ↦ hp (hiff.2 h.2.2))]
            · rw [ite_eq_right (fun h ↦ hc1 ⟨h.1, h.2.1⟩), ite_eq_right (fun h ↦ hc1 ⟨h.1, h.2.1⟩)]
          · simp
        rw [hlhs, sum_port_swap N (fun u v ↦
          if (cfg u).treeIn c = true ∧ (cfg u).treeLevel c ≤ H_cap - (step + 1) then
            if (cfg v).treeIn c = true ∧ (cfg v).treeLevel c = h_cur ∧
                (∃ hp : ∃ p, (cfg v).treeParent c = some p,
                  ∃ hlt : Classical.choose hp < G.degree v,
                    ((N.port v).symm ⟨Classical.choose hp, hlt⟩).1 = u)
              then (P.state N inp (step * C_cap) v).2 c else 0
          else 0), Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : (cfg v).treeIn c = true ∧ (cfg v).treeLevel c = h_cur
        · rw [ite_eq_left hv]
          have hv_ne : v ≠ r := fun h ↦ by subst h; rw [(hinv.tree_root v).2.2] at hv; omega
          obtain ⟨p₀, hp₀, hpin, hplvl, _⟩ := hinv.tree_parent r v hv.1 hv_ne
          rw [Finset.sum_eq_single p₀]
          · have hplvl_le :
                (cfg ((N.port v).symm p₀).1).treeLevel c ≤ H_cap - (step + 1) := by
              change (cfg ((N.port v).symm p₀).1).treeLevel c < (cfg v).treeLevel c at hplvl
              dsimp only [h_cur] at hv
              omega
            have hex_p : ∃ p, (cfg v).treeParent c = some p := ⟨p₀.val, hp₀⟩
            have hc_eq : Classical.choose hex_p = p₀.val :=
              Option.some.inj ((Classical.choose_spec hex_p).symm.trans hp₀)
            have hex_u : ∃ hp : ∃ p, (cfg v).treeParent c = some p,
                ∃ hlt : Classical.choose hp < G.degree v,
                  ((N.port v).symm ⟨Classical.choose hp, hlt⟩).1 = ((N.port v).symm p₀).1 :=
              ⟨hex_p, hc_eq ▸ p₀.isLt, by
                have : (⟨Classical.choose hex_p, hc_eq ▸ p₀.isLt⟩ : Fin (G.degree v)) = p₀ :=
                  Fin.ext hc_eq
                rw [this]⟩
            rw [ite_eq_left ⟨hpin, hplvl_le⟩, ite_eq_left ⟨hv.1, hv.2, hex_u⟩]
          · intro q _ hne
            have hno : ¬∃ hp : ∃ p, (cfg v).treeParent c = some p,
                ∃ hlt : Classical.choose hp < G.degree v,
                  ((N.port v).symm ⟨Classical.choose hp, hlt⟩).1 = ((N.port v).symm q).1 := by
              rintro ⟨hex, hlt, heq⟩
              have hc_eq : Classical.choose hex = p₀.val :=
                Option.some.inj ((Classical.choose_spec hex).symm.trans hp₀)
              have hfin : (⟨Classical.choose hex, hlt⟩ : Fin (G.degree v)) = p₀ := Fin.ext hc_eq
              rw [hfin] at heq
              exact hne ((N.port v).symm.injective (Subtype.ext heq)).symm
            split_ifs with _ hv_in
            · exact (hno hv_in.2.2).elim
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ p₀) h
        · rw [ite_eq_right hv]
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          split_ifs with _ hv_in
          · exact (hv ⟨hv_in.1, hv_in.2.1⟩).elim
          · rfl
          · rfl
      have hpart : S_lt ∪ S_eq = S_le ∧ Disjoint S_lt S_eq := by
        constructor
        · ext u; simp only [S_lt, S_eq, S_le, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]; constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩
            by_cases he : (cfg u).treeLevel c = h_cur
            · exact Or.inr ⟨h1, he⟩
            · exact Or.inl ⟨h1, by omega⟩
        · rw [Finset.disjoint_left]
          intro u h1 h2
          simp only [S_lt, S_eq, Finset.mem_filter] at h1 h2; omega
      calc (∑ u ∈ S_lt, (P.state N inp (step * C_cap + C_cap) u).2 c)
          = (∑ u ∈ S_lt, (P.state N inp (step * C_cap) u).2 c) +
              (∑ u ∈ S_lt, ∑ q : Fin (G.degree u), sendChild u q) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ ↦ hacc_clean u
        _ = (∑ u ∈ S_lt, (P.state N inp (step * C_cap) u).2 c) +
              (∑ v ∈ S_eq, (P.state N inp (step * C_cap) v).2 c) := by rw [hrecv_eq_eq]
        _ = ∑ u ∈ S_le, (P.state N inp (step * C_cap) u).2 c := by
            rw [← hpart.1, Finset.sum_union hpart.2]
        _ = ∑ u : V, val u c := hcons_s
  -- At `step = H_cap`, `H_cap - H_cap = 0`, so the filter is `{r}`!
  have hfin := (hinv_step H_cap le_rfl).2
  have hfilt_eq :
      (Finset.univ.filter fun u ↦ (cfg u).treeIn c = true ∧ (cfg u).treeLevel c ≤ H_cap - H_cap) =
      {r} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Nat.sub_self,
      Nat.le_zero]
    exact ⟨fun ⟨hu, hl⟩ ↦ hzero_eq_r u hu hl,
      fun h ↦ by subst h; exact ⟨(hinv.tree_root u).1, (hinv.tree_root u).2.2⟩⟩
  rw [hfilt_eq, Finset.sum_singleton] at hfin
  exact hfin

end Papers.arxiv_2011_10014

