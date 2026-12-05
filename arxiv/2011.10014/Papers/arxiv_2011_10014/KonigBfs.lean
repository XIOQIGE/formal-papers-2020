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

public import Papers.arxiv_2011_10014.BfsAugment
public import Papers.arxiv_2011_10014.MatchingHelpers
public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.Primitives

import Mathlib.Tactic.Linarith

/-!
# Connected-Component Restriction, BFS Certification, and König Alternating BFS

Shared distributed primitives and specifications used by both Theorem 1.1 (`ExactMVC.lean`) and
Lemma 3.1 (`DiameterApprox.lean`) of Salwa Faour and Fabian Kuhn,
*Approximate Bipartite Vertex Cover in the CONGEST Model* (`arXiv:2011.10014`).

## Main definitions

* `Papers.arxiv_2011_10014.componentPortNumbering`: restriction of a port numbering to a
  connected component `c.supp`.
* `Papers.arxiv_2011_10014.idCheckRaw`: 1-round neighbor `bestID` agreement check.
* `Papers.arxiv_2011_10014.konigBfsRaw`: 1-bit alternating BFS from unmatched `U`-vertices.
* `Papers.arxiv_2011_10014.konigCheckRaw`: 1-round local optimality check for König's theorem.

## Main results

* `portProtocol_state_component`, `portProtocol_run_component`: exact agreement of any
  `PortProtocol` on each connected component.
* `bfsCheck_sound`, `bfsCheck_complete`: soundness and completeness of truncated BFS plus
  `OR`-flooding component certification.
* `konigBfsRaw_reach_iff`: exact characterization of round-`r` reachability in `konigBfsRaw` by
  simple alternating paths of length at most `r` starting at unmatched `U`-vertices.
* `konigBfs_sound`, `konigBfs_complete`: soundness and completeness of König alternating BFS.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Connected-Component Restriction of Port-Numbered Protocols -/

/-- Adjacency preserves connected-component membership. -/
theorem mem_component_of_adj {V : Type*} {G : SimpleGraph V}
    {c : G.ConnectedComponent} {u w : V} (hu : u ∈ c.supp) (hadj : G.Adj u w) :
    w ∈ c.supp := by
  rw [ConnectedComponent.mem_supp_iff] at hu ⊢
  exact (ConnectedComponent.eq.2 hadj.reachable.symm).trans hu

private noncomputable def componentNeighborEquiv {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) (v : c.supp) :
    (G.induce c.supp).neighborSet v ≃ G.neighborSet v.1 where
  toFun w := ⟨w.1.1, w.2⟩
  invFun w := ⟨⟨w.1, mem_component_of_adj v.2 w.2⟩, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem component_degree_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (c : G.ConnectedComponent) (v : c.supp) [Fintype ((G.induce c.supp).neighborSet v)] :
    @SimpleGraph.degree c.supp (G.induce c.supp) v ‹_› = G.degree v.1 := by
  classical
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]
  exact Fintype.card_congr (componentNeighborEquiv c v)

/-- Induced port numbering on the connected component `G.induce c.supp`. -/
noncomputable def componentPortNumbering {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) (c : G.ConnectedComponent)
    [(G.induce c.supp).LocallyFinite] : PortNumbering (G.induce c.supp) where
  port v :=
    (componentNeighborEquiv c v).trans
      ((N.port v.1).trans (finCongr (component_degree_eq c v).symm))

private theorem init_congr {I S M O : Type*} (P : PortProtocol I S M O)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (x : I) :
    P.init d₁ x = P.init d₂ x := by
  subst hd; rfl

private theorem send_congr {I S M O : Type*} (P : PortProtocol I S M O) (r : ℕ)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (s : S) (p₁ : Fin d₁) (p₂ : Fin d₂) (hp : p₁.val = p₂.val) :
    P.send r d₁ s p₁ = P.send r d₂ s p₂ := by
  subst hd; congr 1; exact Fin.ext hp

private theorem recv_congr {I S M O : Type*} (P : PortProtocol I S M O) (r : ℕ)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (s : S) (f₁ : Fin d₁ → M) (f₂ : Fin d₂ → M)
    (hf : ∀ i : Fin d₁, f₁ i = f₂ (i.cast hd)) :
    P.recv r d₁ s f₁ = P.recv r d₂ s f₂ := by
  subst hd; congr 1; funext i; exact hf i

/-- Running any `PortProtocol` on `G` agrees at every round with running it on each connected
component `G.induce c.supp`. -/
theorem portProtocol_state_component {V I S M O : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) (c : G.ConnectedComponent)
    [(G.induce c.supp).LocallyFinite] (P : PortProtocol I S M O) (x : V → I) (r : ℕ)
    (v : c.supp) :
    P.state (componentPortNumbering N c) (fun w ↦ x w.1) r v = P.state N x r v.1 := by
  induction r generalizing v with
  | zero => exact init_congr P (component_degree_eq c v) (x v.1)
  | succ r ih =>
    rw [PortProtocol.state_succ, PortProtocol.state_succ, ih v]
    apply recv_congr P r (component_degree_eq c v)
    intro i
    set Nc := componentPortNumbering N c
    set w1 := (Nc.port v).symm i
    set w2 := (N.port v.1).symm (i.cast (component_degree_eq c v))
    have hw_val : w1.1.1 = w2.1 := by
      simp [w1, w2, Nc, componentPortNumbering, componentNeighborEquiv]
    have hst : P.state Nc (fun w ↦ x w.1) r w1.1 = P.state N x r w2.1 := by
      rw [ih w1.1, hw_val]
    have hdeg : (G.induce c.supp).degree w1.1 = G.degree w2.1 := by
      rw [component_degree_eq c w1.1, hw_val]
    have hport : (Nc.port w1.1 ⟨v, w1.2.symm⟩).val = (N.port w2.1 ⟨v.1, w2.2.symm⟩).val := by
      have h1 : (Nc.port w1.1 ⟨v, w1.2.symm⟩).val = (N.port w1.1.1 ⟨v.1, w1.2.symm⟩).val := by
        simp [Nc, componentPortNumbering, componentNeighborEquiv]
      rw [h1]
      have h2 : ∀ (a b : V) (ha : G.Adj a v.1) (hb : G.Adj b v.1), a = b →
          (N.port a ⟨v.1, ha⟩).val = (N.port b ⟨v.1, hb⟩).val := by
        rintro a _ ha hb rfl; rfl
      exact h2 w1.1.1 w2.1 w1.2.symm w2.2.symm hw_val
    dsimp only
    rw [hst]
    exact send_congr P r hdeg _ _ _ hport

/-- Running any `PortProtocol` on `G` has identical outputs to running it on `G.induce c.supp`. -/
theorem portProtocol_run_component {V I S M O : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) (c : G.ConnectedComponent)
    [(G.induce c.supp).LocallyFinite] (P : PortProtocol I S M O) (x : V → I) (r : ℕ)
    (v : c.supp) :
    P.run (componentPortNumbering N c) (fun w ↦ x w.1) r v = P.run N x r v.1 :=
  congrArg P.output (portProtocol_state_component N c P x r v)

/-! ### Positive-Length `portAppend` Helpers and Bounded Message Encoding -/

/-- Before the switch round `t₁`, `portAppend P₁ t₁ P₂` has identical states to `P₁`. -/
theorem portAppend_state_lt {V I S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (P₁ : PortProtocol I S M I) {t₁ : ℕ}
    (P₂ : PortProtocol I S M I) (x : V → I) {r : ℕ} (hr : r < t₁) (u : V) :
    (portAppend P₁ t₁ P₂).state N x r u = P₁.state N x r u := by
  induction r generalizing u with
  | zero =>
    have ht : t₁ ≠ 0 := by omega
    simp [PortProtocol.state_zero, portAppend_init, ht]
  | succ r ih =>
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    change (if r < t₁ then
        let s' := P₁.recv r (G.degree u) ((portAppend P₁ t₁ P₂).state N x r u)
          (fun p ↦ if r < t₁ then
              P₁.send r (G.degree ((N.port u).symm p).1)
                ((portAppend P₁ t₁ P₂).state N x r ((N.port u).symm p).1)
                (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)
            else _)
        if r + 1 = t₁ then P₂.init (G.degree u) (P₁.output s') else s'
      else _) = _
    simp only [show r < t₁ by omega, show r + 1 ≠ t₁ by omega, ↓reduceIte]
    rw [ih (by omega) u]
    congr 1; funext p; rw [ih (by omega) ((N.port u).symm p).1]

/-- For `t₁ > 0`, at round `t₁ + s`, `portAppend P₁ t₁ P₂` has identical state to `P₂` run on the
round-`t₁` outputs of `P₁`. -/
theorem portAppend_state_ge_of_pos {V I S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (P₁ : PortProtocol I S M I) {t₁ : ℕ} (ht₁ : 0 < t₁)
    (P₂ : PortProtocol I S M I) (x : V → I) (s : ℕ) (u : V) :
    (portAppend P₁ t₁ P₂).state N x (t₁ + s) u = P₂.state N (P₁.run N x t₁) s u := by
  have hbase : ∀ v, (portAppend P₁ t₁ P₂).state N x t₁ v =
      P₂.init (G.degree v) (P₁.run N x t₁ v) := by
    intro v
    have ht1 : (t₁ - 1) + 1 = t₁ := by omega
    have hlast : (portAppend P₁ t₁ P₂).state N x ((t₁ - 1) + 1) v =
        P₂.init (G.degree v) (P₁.run N x ((t₁ - 1) + 1) v) := by
      rw [PortProtocol.state_succ]
      change (if t₁ - 1 < t₁ then
          let s' := P₁.recv (t₁ - 1) (G.degree v)
            ((portAppend P₁ t₁ P₂).state N x (t₁ - 1) v)
            (fun p ↦ if t₁ - 1 < t₁ then
                P₁.send (t₁ - 1) (G.degree ((N.port v).symm p).1)
                  ((portAppend P₁ t₁ P₂).state N x (t₁ - 1) ((N.port v).symm p).1)
                  (N.port ((N.port v).symm p).1 ⟨v, ((N.port v).symm p).2.symm⟩)
              else _);
          if t₁ - 1 + 1 = t₁ then P₂.init (G.degree v) (P₁.output s') else s'
        else _) = _
      simp only [show t₁ - 1 < t₁ by omega, ht1, ↓reduceIte]
      congr 1
      conv_rhs => rw [PortProtocol.run, ← ht1, PortProtocol.state_succ]
      congr 1
      rw [portAppend_state_lt N P₁ P₂ x (by omega) v]
      congr 1; funext p; rw [portAppend_state_lt N P₁ P₂ x (by omega) ((N.port v).symm p).1]
    rwa [ht1] at hlast
  induction s generalizing u with
  | zero => simpa using hbase u
  | succ s ih =>
    rw [← Nat.add_assoc, PortProtocol.state_succ, PortProtocol.state_succ]
    change (if t₁ + s < t₁ then _ else
        P₂.recv (t₁ + s - t₁) (G.degree u) ((portAppend P₁ t₁ P₂).state N x (t₁ + s) u)
          (fun p ↦ if t₁ + s < t₁ then _ else
            P₂.send (t₁ + s - t₁) (G.degree ((N.port u).symm p).1)
              ((portAppend P₁ t₁ P₂).state N x (t₁ + s) ((N.port u).symm p).1)
              (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩))) = _
    simp only [show ¬ t₁ + s < t₁ by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [ih u]
    congr 1; funext p; rw [ih ((N.port u).symm p).1]

/-- For `t₁ > 0`, running `portAppend P₁ t₁ P₂` for `t₁ + t₂` rounds equals running `P₁` for `t₁`
rounds and then `P₂` for `t₂` rounds. -/
theorem portAppend_run_of_pos {V I S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (P₁ : PortProtocol I S M I) {t₁ : ℕ} (ht₁ : 0 < t₁)
    (P₂ : PortProtocol I S M I) (x : V → I) (t₂ : ℕ) :
    (portAppend P₁ t₁ P₂).run N x (t₁ + t₂) = P₂.run N (P₁.run N x t₁) t₂ := by
  funext u
  exact congrArg P₂.output (portAppend_state_ge_of_pos N P₁ ht₁ P₂ x t₂ u)

/-- Conditional message encoding invariance: if `dec (enc m) = m` on every message actually sent
at rounds `< R`, then `encodeMsg enc dec P` agrees with `P` at all rounds `r ≤ R`. -/
theorem encodeMsg_state_of_inv_lt {V I S M O : Type*} {B : ℕ} {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) (enc : M → Fin (2 ^ B)) (dec : Fin (2 ^ B) → M)
    (P : PortProtocol I S M O) (x : V → I) {R : ℕ}
    (hinv : ∀ r < R, ∀ u (p : Fin (G.degree u)),
      dec (enc (P.send r (G.degree u) (P.state N x r u) p)) =
        P.send r (G.degree u) (P.state N x r u) p)
    {r : ℕ} (hr : r ≤ R) (u : V) :
    (encodeMsg enc dec P).state N x r u = P.state N x r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    change P.recv r (G.degree u) ((encodeMsg enc dec P).state N x r u)
      (fun i ↦ dec (enc (P.send r (G.degree ((N.port u).symm i).1)
        ((encodeMsg enc dec P).state N x r ((N.port u).symm i).1)
        (N.port ((N.port u).symm i).1 ⟨u, ((N.port u).symm i).2.symm⟩)))) = _
    rw [ih (by omega) u]
    congr 1; funext i
    rw [ih (by omega) ((N.port u).symm i).1, hinv r (by omega)]

/-! ### 1-Round `bestID` Agreement Check and Component-Wise BFS Certification -/

/-- 1-round protocol checking whether every neighbor holds the same `bestID` as the local node. -/
@[expose] def idCheckRaw : PortProtocol ℕ (ℕ × Bool) ℕ Bool where
  init _ b := (b, true)
  send _ _ s _ := s.1
  recv _ d s inc := (s.1, (List.finRange d).all fun p ↦ decide (inc p = s.1))
  output s := s.2

/-- Exact specification of `idCheckRaw` after 1 round. -/
theorem idCheckRaw_run_one {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (b : V → ℕ) (u : V) :
    idCheckRaw.run N b 1 u = true ↔ ∀ w : V, G.Adj u w → b w = b u := by
  change ((List.finRange (G.degree u)).all fun p ↦
    decide (b ((N.port u).symm p).1 = b u)) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro h w hw
    have h1 := h (N.port u ⟨w, hw⟩) (List.mem_finRange _)
    simp only [Equiv.symm_apply_apply, decide_eq_true_eq] at h1
    exact h1
  · intro h p _
    simp only [decide_eq_true_eq]
    exact h _ ((N.port u).symm p).2

private theorem reachable_of_edist_le_nat {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ}
    (h : G.edist u v ≤ (k : ℕ∞)) : G.Reachable u v :=
  SimpleGraph.edist_ne_top_iff_reachable.1 fun htop ↦ by
    rw [htop] at h
    exact absurd h (not_le.2 (ENat.natCast_lt_top k))

private theorem bip_dist_parity_ne {V : Type*} {G : SimpleGraph V} (hbip : G.IsBipartite)
    (r : V) {a b : V} (hra : G.Reachable r a) (hab : G.Adj a b) :
    G.dist r a % 2 ≠ G.dist r b % 2 := by
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  have hwalk : ∀ {x y : V} (p : G.Walk x y),
      (y ∈ s ↔ if p.length % 2 = 0 then x ∈ s else x ∈ t) := by
    intro x y p
    induction p with
    | nil => simp
    | @cons x y z hxy tail ih =>
      have hne := hst.mem_of_adj hxy
      have hdisj := hst.disjoint
      rw [ih, Walk.length_cons]
      rcases hne with ⟨hxs, hyt⟩ | ⟨hxt, hys⟩
      · have hynots : y ∉ s := Set.disjoint_right.1 hdisj hyt
        have hxnott : x ∉ t := Set.disjoint_left.1 hdisj hxs
        by_cases hp : tail.length % 2 = 0
        · have hp1 : (tail.length + 1) % 2 ≠ 0 := by omega
          simp [hp, hp1, hynots, hxnott]
        · have hp1 : (tail.length + 1) % 2 = 0 := by omega
          simp [hp, hp1, hyt, hxs]
      · have hynott : y ∉ t := Set.disjoint_left.1 hdisj hys
        have hxnots : x ∉ s := Set.disjoint_right.1 hdisj hxt
        by_cases hp : tail.length % 2 = 0
        · have hp1 : (tail.length + 1) % 2 ≠ 0 := by omega
          simp [hp, hp1, hys, hxt]
        · have hp1 : (tail.length + 1) % 2 = 0 := by omega
          simp [hp, hp1, hynott, hxnots]
  obtain ⟨pa, hpa⟩ := hra.exists_walk_length_eq_dist
  obtain ⟨pb, hpb⟩ := (hra.trans hab.reachable).exists_walk_length_eq_dist
  have ha := hwalk pa; rw [hpa] at ha
  have hb := hwalk pb; rw [hpb] at hb
  intro heq
  rcases hst.mem_of_adj hab with ⟨has, hbt⟩ | ⟨hat, hbs⟩
  · have hbnots : b ∉ s := Set.disjoint_right.1 hst.disjoint hbt
    rw [heq] at ha; exact hbnots (hb.2 (ha.1 has))
  · have hanots : a ∉ s := Set.disjoint_right.1 hst.disjoint hat
    rw [heq] at ha; exact hanots (ha.2 (hb.1 hbs))

/-- Soundness of truncated BFS certification: if the `4 * m`-round `OR`-flood of neighbor-`bestID`
disagreements returns `false` at `u`, then the entire connected component of `u` has diameter at
most `4 * m`, shares the same `bestID`, certifies identically at every vertex, and is properly
2-colored by BFS depth parity. -/
theorem bfsCheck_sound {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} (huid : Function.Injective uid)
    (hbip : G.IsBipartite) (m : ℕ) (u : V)
    (hok : orFloodProtocol.run N
      (fun v ↦ !idCheckRaw.run N (fun w ↦ (bfsTreeRawProtocol.state N uid (2 * m) w).bestID) 1 v)
      (4 * m) u = false) :
    let sB := bfsTreeRawProtocol.state N uid (2 * m)
    (∀ w : V, G.Reachable u w →
      G.edist u w ≤ 4 * m ∧
      (sB w).bestID = (sB u).bestID ∧
      orFloodProtocol.run N
        (fun v ↦ !idCheckRaw.run N (fun z ↦ (sB z).bestID) 1 v) (4 * m) w = false) ∧
    (∀ a b : V, G.Reachable u a → G.Adj a b →
      decide ((sB a).depth % 2 = 1) ≠ decide ((sB b).depth % 2 = 1)) := by
  set sB := bfsTreeRawProtocol.state N uid (2 * m)
  set bad := fun v ↦ !idCheckRaw.run N (fun z ↦ (sB z).bestID) 1 v
  have hno_bad : ∀ z : V, G.edist z u ≤ 4 * m → bad z = false := by
    intro z hz
    by_contra hne
    have htrue : bad z = true := by cases h : bad z <;> [exact absurd h hne; rfl]
    have hfl := (orFloodProtocol_run_eq_true_iff N bad (4 * m) u).2 ⟨z, hz, htrue⟩
    rw [hfl] at hok; exact nomatch hok
  obtain ⟨⟨r, hru, hrid, -⟩, -, -, -, -⟩ := bfsTreeRawProtocol_state_spec N huid (2 * m) u
  have hstep : ∀ a b : V, G.Adj a b →
      (G.edist r a ≤ 2 * m ∧ (sB a).bestID = uid r) →
      G.edist r b ≤ 2 * m ∧ (sB b).bestID = uid r := by
    intro a b hab ⟨hra, haid⟩
    have hau : G.edist a u ≤ 4 * m := by
      calc G.edist a u ≤ G.edist a r + G.edist r u := SimpleGraph.edist_triangle
        _ = G.edist r a + G.edist r u := by rw [SimpleGraph.edist_comm]
        _ ≤ ↑(2 * m) + ↑(2 * m) := add_le_add hra hru
        _ = ↑(4 * m) := by norm_cast; omega
    have hok_a : idCheckRaw.run N (fun z ↦ (sB z).bestID) 1 a = true := by
      have := hno_bad a hau
      dsimp only [bad] at this
      cases h : idCheckRaw.run N (fun z ↦ (sB z).bestID) 1 a
      · rw [h] at this; exact nomatch this
      · rfl
    have hbid : (sB b).bestID = uid r :=
      ((idCheckRaw_run_one N (fun z ↦ (sB z).bestID) a).1 hok_a b hab).trans haid
    obtain ⟨⟨w', hw'b, hw'id, -⟩, -, -, -, -⟩ := bfsTreeRawProtocol_state_spec N huid (2 * m) b
    have hw'r : w' = r := huid (hw'id.trans hbid)
    exact ⟨hw'r ▸ hw'b, hbid⟩
  have hreach_prop : ∀ w : V, G.Reachable u w →
      G.edist r w ≤ 2 * m ∧ (sB w).bestID = uid r := by
    intro w hreach
    obtain ⟨p⟩ := hreach
    have hgv : ∀ i ≤ p.length,
        G.edist r (p.getVert i) ≤ 2 * m ∧ (sB (p.getVert i)).bestID = uid r := by
      intro i
      induction i with
      | zero => intro _; rw [p.getVert_zero]; exact ⟨hru, hrid.symm⟩
      | succ i ih =>
        intro hi
        exact hstep _ _ (p.adj_getVert_succ (by omega)) (ih (by omega))
    have hlast := hgv p.length le_rfl
    rwa [Walk.getVert_length] at hlast
  have hdepth_eq : ∀ w : V, G.Reachable u w → (sB w).depth = G.dist r w := by
    intro w hw
    obtain ⟨-, hwid⟩ := hreach_prop w hw
    obtain ⟨⟨w', -, hw'id, hw'd⟩, -, -, -, -⟩ := bfsTreeRawProtocol_state_spec N huid (2 * m) w
    have hw'r : w' = r := huid (hw'id.trans hwid)
    rw [← hw'd, hw'r]
  refine ⟨fun w hw ↦ ?_, fun a b ha hab ↦ ?_⟩
  · obtain ⟨hrw, hwid⟩ := hreach_prop w hw
    have huw : G.edist u w ≤ 4 * m := by
      calc G.edist u w ≤ G.edist u r + G.edist r w := SimpleGraph.edist_triangle
        _ = G.edist r u + G.edist r w := by rw [SimpleGraph.edist_comm]
        _ ≤ ↑(2 * m) + ↑(2 * m) := add_le_add hru hrw
        _ = ↑(4 * m) := by norm_cast; omega
    have hfl_w : orFloodProtocol.run N bad (4 * m) w = false := by
      by_contra hne
      have htrue : orFloodProtocol.run N bad (4 * m) w = true := by
        cases h : orFloodProtocol.run N bad (4 * m) w <;> [exact absurd h hne; rfl]
      obtain ⟨z, hzw, hbadz⟩ := (orFloodProtocol_run_eq_true_iff N bad (4 * m) w).1 htrue
      have hz_reach : G.Reachable u z :=
        hw.trans (reachable_of_edist_le_nat (k := 4 * m) (by simpa using hzw)).symm
      obtain ⟨hrz, -⟩ := hreach_prop z hz_reach
      have hzu : G.edist z u ≤ 4 * m := by
        calc G.edist z u ≤ G.edist z r + G.edist r u := SimpleGraph.edist_triangle
          _ = G.edist r z + G.edist r u := by rw [SimpleGraph.edist_comm]
          _ ≤ ↑(2 * m) + ↑(2 * m) := add_le_add hrz hru
          _ = ↑(4 * m) := by norm_cast; omega
      rw [hno_bad z hzu] at hbadz
      exact nomatch hbadz
    exact ⟨huw, hwid.trans hrid, hfl_w⟩
  · have hb : G.Reachable u b := ha.trans hab.reachable
    rw [hdepth_eq a ha, hdepth_eq b hb]
    have hra : G.Reachable r a :=
      reachable_of_edist_le_nat (k := 2 * m) (by simpa using (hreach_prop a ha).1)
    have hpar := bip_dist_parity_ne hbip r hra hab
    intro heq
    have hiff : G.dist r a % 2 = 1 ↔ G.dist r b % 2 = 1 := by
      simpa only [decide_eq_decide] using heq
    by_cases h1 : G.dist r a % 2 = 1
    · exact hpar (h1.trans (hiff.1 h1).symm)
    · have h2 : G.dist r b % 2 ≠ 1 := fun h ↦ h1 (hiff.2 h)
      exact hpar (by omega)

/-- Completeness of truncated BFS certification: whenever `optMVC (G.induce c.supp) ≤ m`, the
diameter of component `c` is at most `2 * m` and the BFS certification succeeds at every `u ∈ c`. -/
theorem bfsCheck_complete {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} (huid : Function.Injective uid)
    (c : G.ConnectedComponent) {m : ℕ} (hopt : optMVC (G.induce c.supp) ≤ m)
    (u : V) (hu : u ∈ c.supp) :
    orFloodProtocol.run N
      (fun v ↦ !idCheckRaw.run N (fun w ↦ (bfsTreeRawProtocol.state N uid (2 * m) w).bestID) 1 v)
      (4 * m) u = false := by
  classical
  let _ := Fintype.ofFinite V
  set sB := bfsTreeRawProtocol.state N uid (2 * m)
  set bad := fun v ↦ !idCheckRaw.run N (fun z ↦ (sB z).bestID) 1 v
  have hconn : (G.induce c.supp).Connected := by
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨u, hu⟩⟩ }
    have hxy : G.Reachable x.1 y.1 := by
      rw [← ConnectedComponent.eq]
      exact ((ConnectedComponent.mem_supp_iff c x.1).1 x.2).trans
        ((ConnectedComponent.mem_supp_iff c y.1).1 y.2).symm
    obtain ⟨p⟩ := hxy
    have hlift : ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ c.supp),
        ∃ hb : b ∈ c.supp, Nonempty ((G.induce c.supp).Walk ⟨a, ha⟩ ⟨b, hb⟩) := by
      intro a b q
      induction q with
      | nil => intro ha; exact ⟨ha, ⟨Walk.nil⟩⟩
      | @cons a d b had tail ih =>
        intro ha
        have hd : d ∈ c.supp := mem_component_of_adj ha had
        obtain ⟨hb, ⟨q'⟩⟩ := ih hd
        exact ⟨hb, ⟨Walk.cons (G := G.induce c.supp) (u := ⟨a, ha⟩) (v := ⟨d, hd⟩) had q'⟩⟩
    obtain ⟨hb, ⟨q'⟩⟩ := hlift p x.2
    exact ⟨q'⟩
  have hdiam : (G.induce c.supp).diam ≤ 2 * m :=
    (diam_le_two_mul_optMVC hconn).trans (by omega)
  have hedist_le : ∀ x y : c.supp, G.edist x.1 y.1 ≤ 2 * m := by
    intro x y
    obtain ⟨q, hq_len⟩ := (hconn x y).exists_walk_length_eq_dist
    have hq_le : q.length ≤ 2 * m := by
      rw [hq_len]
      have hed := SimpleGraph.edist_le_ediam (G := G.induce c.supp) (u := x) (v := y)
      rw [← (hconn x y).coe_dist_eq_edist] at hed
      have _ : Nonempty c.supp := hconn.nonempty
      obtain ⟨a, b, hab⟩ := (G.induce c.supp).exists_edist_eq_ediam_of_finite
      have hne_top : (G.induce c.supp).ediam ≠ ⊤ := by
        rw [← hab]; exact SimpleGraph.edist_ne_top_iff_reachable.2 (hconn a b)
      have hd : (G.induce c.supp).dist x y ≤ (G.induce c.supp).diam := by
        rw [SimpleGraph.diam]
        exact (ENat.toNat_le_toNat hed hne_top).trans (by simp)
      exact hd.trans hdiam
    let f : G.induce c.supp →g G := { toFun := Subtype.val, map_rel' := fun h ↦ h }
    have h1 : G.edist x.1 y.1 ≤ (q.map f).length := SimpleGraph.edist_le (q.map f)
    rw [Walk.length_map] at h1
    exact h1.trans (by exact_mod_cast hq_le)
  have hne : (Finset.univ : Finset c.supp).Nonempty := ⟨⟨u, hu⟩, Finset.mem_univ _⟩
  obtain ⟨r, -, hr_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset c.supp) (fun v ↦ uid v.1) hne
  have hbest_eq : ∀ w : c.supp, (sB w.1).bestID = uid r.1 := by
    intro w
    obtain ⟨⟨z, hzw, hzid, -⟩, hle, -, -, -⟩ := bfsTreeRawProtocol_state_spec N huid (2 * m) w.1
    change uid z = (sB w.1).bestID at hzid
    have h1 : (sB w.1).bestID ≤ uid r.1 := hle r.1 (hedist_le r w)
    have hzr : G.Reachable z w.1 :=
      reachable_of_edist_le_nat (k := 2 * m) (by simpa using hzw)
    have hz_mem : z ∈ c.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.eq.2 hzr).trans ((ConnectedComponent.mem_supp_iff c w.1).1 w.2)
    have h2 : uid r.1 ≤ uid z := hr_min ⟨z, hz_mem⟩ (Finset.mem_univ _)
    omega
  by_contra hfl
  have hflT : orFloodProtocol.run N bad (4 * m) u = true := by
    cases h : orFloodProtocol.run N bad (4 * m) u <;> [exact absurd h hfl; rfl]
  obtain ⟨z, hzu, hbadz⟩ := (orFloodProtocol_run_eq_true_iff N bad (4 * m) u).1 hflT
  have hz_mem : z ∈ c.supp := by
    have hzr : G.Reachable z u :=
      reachable_of_edist_le_nat (k := 4 * m) (by simpa using hzu)
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.2 hzr).trans ((ConnectedComponent.mem_supp_iff c u).1 hu)
  have hok_z : idCheckRaw.run N (fun w ↦ (sB w).bestID) 1 z = true := by
    rw [idCheckRaw_run_one]
    intro w hw
    rw [hbest_eq ⟨w, mem_component_of_adj hz_mem hw⟩, hbest_eq ⟨z, hz_mem⟩]
  dsimp only [bad] at hbadz
  rw [hok_z] at hbadz
  exact nomatch hbadz

/-! ### Alternating-Walk Shortcutting and König Alternating BFS -/

private def walkCast {V : Type*} {G : SimpleGraph V} {a b a' b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) : G.Walk a' b' := by
  subst ha; subst hb; exact w

private theorem walkCast_length {V : Type*} {G : SimpleGraph V} {a b a' b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) :
    (walkCast ha hb w).length = w.length := by
  subst ha; subst hb; rfl

private theorem walkCast_getVert {V : Type*} {G : SimpleGraph V} {a b a' b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) (i : ℕ) :
    (walkCast ha hb w).getVert i = w.getVert i := by
  subst ha; subst hb; rfl

private theorem walk_getVert_append_le {V : Type*} {G : SimpleGraph V} {a b c : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) {i : ℕ} (hi : i ≤ w1.length) :
    (w1.append w2).getVert i = w1.getVert i := by
  induction w1 generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    rw [hi0, Walk.nil_append, Walk.getVert_zero, Walk.getVert_zero]
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => rw [Walk.length_cons] at hi; exact ih w2 (by omega)

private theorem walk_getVert_append_ge {V : Type*} {G : SimpleGraph V} {a b c : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) {i : ℕ} (hi : w1.length ≤ i) :
    (w1.append w2).getVert i = w2.getVert (i - w1.length) := by
  induction w1 generalizing i with
  | nil => simp
  | cons _ _ ih =>
    cases i with
    | zero => rw [Walk.length_cons] at hi; omega
    | succ i =>
      rw [Walk.length_cons] at hi ⊢
      simpa [Nat.succ_sub_succ] using ih w2 (by omega)

private theorem walk_getVert_concat_le {V : Type*} {G : SimpleGraph V} {u v w : V}
    (q : G.Walk u v) (h : G.Adj v w) {i : ℕ} (hi : i ≤ q.length) :
    (q.concat h).getVert i = q.getVert i := by
  induction q generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    rw [hi0]; rfl
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => rw [Walk.length_cons] at hi; exact ih h (by omega)

private theorem walk_subwalk {V : Type*} {G : SimpleGraph V} {u v : V} (q : G.Walk u v)
    {k1 k2 : ℕ} (hk : k1 ≤ k2) (hk2 : k2 ≤ q.length) :
    ∃ w : G.Walk (q.getVert k1) (q.getVert k2),
      w.length = k2 - k1 ∧ ∀ t ≤ k2 - k1, w.getVert t = q.getVert (k1 + t) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero =>
    refine ⟨Walk.nil, by simp, fun t ht ↦ ?_⟩
    have ht0 : t = 0 := by omega
    rw [ht0]; simp
  | succ d ihd =>
    obtain ⟨w, hwlen, hwgv⟩ := ihd (by omega)
    have hadj : G.Adj (q.getVert (k1 + d)) (q.getVert (k1 + d + 1)) :=
      q.adj_getVert_succ (by omega)
    refine ⟨w.concat hadj, by rw [Walk.length_concat, hwlen]; omega, fun t ht ↦ ?_⟩
    by_cases htw : t ≤ w.length
    · rw [walk_getVert_concat_le w hadj htw, hwgv t (by omega)]
    · have ht_eq : t = (w.concat hadj).length := by rw [Walk.length_concat, hwlen]; omega
      rw [ht_eq, Walk.getVert_length]; congr 1; omega

/-- Any alternating walk on a bipartite graph (respecting `side` parity and `M`-alternation) can be
shortened to a simple alternating path between the same endpoints of length at most the original. -/
theorem exists_simple_alt_walk {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    {M : G.Subgraph} {u0 v : V} (q0 : G.Walk u0 v)
    (hqs0 : ∀ i ≤ q0.length, side (q0.getVert i) = true ↔ i % 2 = 1)
    (hqa0 : ∀ i < q0.length, M.Adj (q0.getVert i) (q0.getVert (i + 1)) ↔ i % 2 = 1) :
    ∃ q : G.Walk u0 v,
      q.IsPath ∧ q.length ≤ q0.length ∧
      (∀ i ≤ q.length, side (q.getVert i) = true ↔ i % 2 = 1) ∧
      (∀ i < q.length, M.Adj (q.getVert i) (q.getVert (i + 1)) ↔ i % 2 = 1) := by
  classical
  have hex : ∃ l : ℕ, ∃ q : G.Walk u0 v,
      q.length = l ∧
      (∀ i ≤ q.length, side (q.getVert i) = true ↔ i % 2 = 1) ∧
      (∀ i < q.length, M.Adj (q.getVert i) (q.getVert (i + 1)) ↔ i % 2 = 1) :=
    ⟨q0.length, q0, rfl, hqs0, hqa0⟩
  obtain ⟨q, hqlen, hqs, hqa⟩ := Nat.find_spec hex
  have hle : q.length ≤ q0.length := hqlen ▸ Nat.find_min' hex ⟨q0, rfl, hqs0, hqa0⟩
  have hmin := fun l' (hl' : l' < Nat.find hex) ↦ Nat.find_min hex hl'
  have hpath : q.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    dsimp only at hij
    have hsup : q.support.length = q.length + 1 := Walk.length_support q
    have hi : i.val ≤ q.length := by have := i.isLt; omega
    have hj : j.val ≤ q.length := by have := j.isLt; omega
    rw [← Walk.getVert_eq_support_getElem q hi, ← Walk.getVert_eq_support_getElem q hj] at hij
    by_contra hne_ij
    suffices hcut : ∀ a b, a < b → b ≤ q.length → q.getVert a = q.getVert b → False by
      rcases lt_or_gt_of_ne (fun h ↦ hne_ij (Fin.ext h)) with h | h
      · exact hcut i.val j.val h hj hij
      · exact hcut j.val i.val h hi hij.symm
    intro a b hab hb heq_ab
    have hpar_ab : a % 2 = b % 2 := by
      have h1 := hqs a (by omega)
      have h2 := hqs b hb
      rw [heq_ab] at h1
      have hiff := h1.symm.trans h2
      by_cases ha1 : a % 2 = 1
      · have := hiff.1 ha1; omega
      · have : b % 2 ≠ 1 := fun h ↦ ha1 (hiff.2 h); omega
    obtain ⟨w1, hw1_len, hw1_gv⟩ := walk_subwalk q (Nat.zero_le a) (by omega)
    obtain ⟨w2, hw2_len, hw2_gv⟩ := walk_subwalk q hb le_rfl
    let hw1' : G.Walk u0 (q.getVert a) := walkCast q.getVert_zero rfl w1
    let hw2' : G.Walk (q.getVert a) v := walkCast heq_ab.symm q.getVert_length w2
    let q2 : G.Walk u0 v := hw1'.append hw2'
    have h1_len : hw1'.length = a := by rw [walkCast_length, hw1_len]; omega
    have h2_len : hw2'.length = q.length - b := by rw [walkCast_length, hw2_len]
    have hlen2 : q2.length = a + (q.length - b) := by
      simp only [q2, Walk.length_append, h1_len, h2_len]
    have hgv2 : ∀ t ≤ q2.length, q2.getVert t =
        if t ≤ a then q.getVert t else q.getVert (b + (t - a)) := by
      intro t ht
      by_cases hta : t ≤ a
      · simp only [hta, ↓reduceIte]
        rw [walk_getVert_append_le hw1' hw2' (by omega), walkCast_getVert, hw1_gv t (by omega),
          Nat.zero_add]
      · simp only [hta, ↓reduceIte]
        rw [walk_getVert_append_ge hw1' hw2' (by omega), h1_len, walkCast_getVert,
          hw2_gv (t - a) (by omega)]
    refine hmin q2.length (by omega) ⟨q2, rfl, ?_, ?_⟩
    · intro t ht
      rw [hgv2 t ht]
      split_ifs with hta
      · exact hqs t (by omega)
      · have := hqs (b + (t - a)) (by omega)
        have hmod : (b + (t - a)) % 2 = t % 2 := by omega
        rwa [hmod] at this
    · intro t ht
      rw [hgv2 t (by omega), hgv2 (t + 1) (by omega)]
      by_cases hta : t + 1 ≤ a
      · simp only [show t ≤ a by omega, hta, ↓reduceIte]; exact hqa t (by omega)
      · by_cases hta' : t ≤ a
        · have hteq : t = a := by omega
          rw [hteq]
          simp only [le_rfl, show ¬ a + 1 ≤ a by omega, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [heq_ab]
          have := hqa b (by omega)
          have hmod : b % 2 = a % 2 := hpar_ab.symm
          rwa [hmod] at this
        · simp only [hta', show ¬ t + 1 ≤ a by omega, ↓reduceIte]
          have hidx : b + (t + 1 - a) = b + (t - a) + 1 := by omega
          rw [hidx]
          have := hqa (b + (t - a)) (by omega)
          have hmod : (b + (t - a)) % 2 = t % 2 := by omega
          rwa [hmod] at this
  exact ⟨q, hpath, hle, hqs, hqa⟩

/-- A simple alternating path from an unmatched `U`-vertex to an unmatched `V`-vertex is an
`M`-augmenting path. -/
theorem isAugmentingPath_of_simple_alt_walk {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    {M : G.Subgraph} {u0 v : V} (q : G.Walk u0 v) (hq_path : q.IsPath)
    (hsu0 : side u0 = false) (hsv : side v = true) (hu0 : u0 ∉ M.verts) (hv : v ∉ M.verts)
    (hqa : ∀ i < q.length, M.Adj (q.getVert i) (q.getVert (i + 1)) ↔ i % 2 = 1) :
    M.IsAugmentingPath q := by
  have hne : u0 ≠ v := fun h ↦ by rw [h, hsv] at hsu0; exact nomatch hsu0
  have hadj_iff : ∀ a b, q.toSubgraph.Adj a b ↔
      ∃ j < q.length, (q.getVert j = a ∧ q.getVert (j + 1) = b) ∨
        (q.getVert j = b ∧ q.getVert (j + 1) = a) := by
    intro a b
    clear hq_path hqa hne hsu0 hsv hu0 hv
    induction q with
    | nil => simp
    | @cons x y z hxy tail ih =>
      simp only [Walk.toSubgraph, Subgraph.sup_adj, ih, Walk.length_cons]
      constructor
      · rintro (h | ⟨j, hj, h⟩)
        · exact ⟨0, Nat.succ_pos _, by simpa [Sym2.eq_iff] using h⟩
        · exact ⟨j + 1, Nat.succ_lt_succ hj, h⟩
      · rintro ⟨j, hj, h⟩
        cases j with
        | zero => exact Or.inl (by simpa [Sym2.eq_iff] using h)
        | succ j => exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, h⟩
  refine ⟨hq_path, hne, hu0, hv, ?_⟩
  intro a b c hbc hab hac
  simp only [Subgraph.spanningCoe_adj] at hab hac ⊢
  have ha_mem : a ∈ q.support := q.mem_support_of_adj_toSubgraph hab
  obtain ⟨i, ha_eq, hi_le⟩ := q.mem_support_iff_exists_getVert.mp ha_mem
  have hi0 : i ≠ 0 := by
    rintro rfl
    have ha_u0 : a = u0 := ha_eq.symm.trans q.getVert_zero
    rw [ha_u0] at hab hac
    have h1 : ∀ z, q.toSubgraph.Adj u0 z → z = q.getVert 1 := by
      intro z hz
      obtain ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hadj_iff u0 z).1 hz
      · have hj0 : j = 0 := hq_path.getVert_injOn (by simp; omega) (by simp)
          (h1.trans q.getVert_zero.symm)
        subst hj0; exact h2.symm
      · have := hq_path.getVert_injOn (by simp; omega) (by simp)
          (h2.trans q.getVert_zero.symm)
        omega
    exact hbc ((h1 b hab).trans (h1 c hac).symm)
  have hil : i < q.length := by
    rcases hi_le.lt_or_eq with h | h
    · exact h
    · subst h
      have ha_v : a = v := ha_eq.symm.trans q.getVert_length
      rw [ha_v] at hab hac
      have h1 : ∀ z, q.toSubgraph.Adj v z → z = q.getVert (q.length - 1) := by
        intro z hz
        obtain ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hadj_iff v z).1 hz
        · have := hq_path.getVert_injOn (by simp; omega) (by simp)
            (h1.trans q.getVert_length.symm)
          omega
        · have := hq_path.getVert_injOn (by simp; omega) (by simp)
            (h2.trans q.getVert_length.symm)
          have hjeq : j = q.length - 1 := by omega
          subst hjeq; exact h1.symm
      exact absurd ((h1 b hab).trans (h1 c hac).symm) hbc
  have hN := hq_path.neighborSet_toSubgraph_internal hi0 hil
  have hbN : b ∈ ({q.getVert (i - 1), q.getVert (i + 1)} : Set V) := by
    rw [← hN]; exact ha_eq.symm ▸ hab
  have hcN : c ∈ ({q.getVert (i - 1), q.getVert (i + 1)} : Set V) := by
    rw [← hN]; exact ha_eq.symm ▸ hac
  have hprev : M.Adj (q.getVert (i - 1)) (q.getVert i) ↔ (i - 1) % 2 = 1 := by
    have := hqa (i - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hnext : M.Adj (q.getVert i) (q.getVert (i + 1)) ↔ i % 2 = 1 := hqa i (by omega)
  subst ha_eq
  rcases hbN with rfl | rfl <;> rcases hcN with rfl | rfl
  · exact absurd rfl hbc
  · constructor
    · intro h1 h2; have := hprev.1 h1.symm; have := hnext.1 h2; omega
    · intro h2; have : i % 2 ≠ 1 := fun h ↦ h2 (hnext.2 h); exact (hprev.2 (by omega)).symm
  · constructor
    · intro h1 h2; have := hnext.1 h1; have := hprev.1 h2.symm; omega
    · intro h2; have : (i - 1) % 2 ≠ 1 := fun h ↦ h2 (hprev.2 h).symm
      exact hnext.2 (by omega)
  · exact absurd rfl hbc

/-- 1-bit König alternating BFS starting from unmatched `U`-vertices (`side = false`,
`matchedPort = none`), traversing non-matching edges `U → V` and matching edges `V → U`. -/
@[expose] def konigBfsRaw :
    PortProtocol (Bool × Option ℕ) (Bool × Option ℕ × Bool) Bool Bool where
  init _ x := (x.1, x.2, !x.1 && x.2.isNone)
  send _ _ s p :=
    if s.2.2 then
      if !s.1 then decide (s.2.1 ≠ some p.val) else decide (s.2.1 = some p.val)
    else false
  recv _ d s inc := (s.1, s.2.1, s.2.2 || (List.finRange d).any inc)
  output s := s.2.2

/-- `konigBfsRaw` preserves `(side, matchedPort)` across all rounds. -/
theorem konigBfsRaw_static {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → Bool × Option ℕ) (r : ℕ) (u : V) :
    (konigBfsRaw.state N x r u).1 = (x u).1 ∧
    (konigBfsRaw.state N x r u).2.1 = (x u).2 := by
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih => exact ih

/-- Reachability in `konigBfsRaw` is monotone in the round number. -/
theorem konigBfsRaw_mono {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → Bool × Option ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (u : V)
    (hr : (konigBfsRaw.state N x r₁ u).2.2 = true) :
    (konigBfsRaw.state N x r₂ u).2.2 = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact hr
  | succ k ih =>
    rw [← Nat.add_assoc, PortProtocol.state_succ]
    change ((konigBfsRaw.state N x (r₁ + k) u).2.2 || _) = true
    rw [ih, Bool.true_or]

/-- Exact characterization of `konigBfsRaw`: after `r` rounds, `v` is reached iff there exists a
simple alternating path of length at most `r` starting at an unmatched `U`-vertex and ending
at `v`. -/
theorem konigBfsRaw_reach_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool} {M : G.Subgraph}
    {x : V → LocalBipartiteMatchingInput}
    (hx : IsValidBipartiteMatchingInput N uid side M x) (r : ℕ) (v : V) :
    (konigBfsRaw.state N (fun w ↦ (side w, (x w).matchedPort)) r v).2.2 = true ↔
      ∃ (u0 : V) (q : G.Walk u0 v),
        q.IsPath ∧ q.length ≤ r ∧ side u0 = false ∧ u0 ∉ M.verts ∧
        (∀ i ≤ q.length, side (q.getVert i) = true ↔ i % 2 = 1) ∧
        (∀ i < q.length, M.Adj (q.getVert i) (q.getVert (i + 1)) ↔ i % 2 = 1) := by
  rcases hx with ⟨hM, hbip, -, hx_mp⟩
  set y : V → Bool × Option ℕ := fun w ↦ (side w, (x w).matchedPort)
  have hstep_U : ∀ k a b, G.Adj a b → side a = false → ¬ M.Adj a b →
      (konigBfsRaw.state N y k a).2.2 = true → (konigBfsRaw.state N y (k + 1) b).2.2 = true := by
    intro k a b hab hsa hnotM ha
    rw [PortProtocol.state_succ]
    change ((konigBfsRaw.state N y k b).2.2 || (List.finRange (G.degree b)).any _) = true
    rw [Bool.or_eq_true, List.any_eq_true]
    right
    let pb : Fin (G.degree b) := N.port b ⟨a, hab.symm⟩
    refine ⟨pb, List.mem_finRange pb, ?_⟩
    have hsub : (N.port b).symm pb = ⟨a, hab.symm⟩ := (N.port b).symm_apply_apply _
    dsimp only; rw [hsub]
    have hst := konigBfsRaw_static N y k a
    change (if (konigBfsRaw.state N y k a).2.2 = true then
      if !(konigBfsRaw.state N y k a).1 then
        decide ((konigBfsRaw.state N y k a).2.1 ≠ some (N.port a ⟨b, hab⟩).val)
      else decide ((konigBfsRaw.state N y k a).2.1 = some (N.port a ⟨b, hab⟩).val)
    else false) = true
    simp only [ha, hst.1, hst.2, y, hsa, Bool.not_false, ↓reduceIte, decide_eq_true_eq]
    intro hmeq
    have h1 := hx_mp a; rw [hmeq] at h1
    obtain ⟨hp', hMab⟩ := h1
    have hsub' : (N.port a).symm ⟨(N.port a ⟨b, hab⟩).val, hp'⟩ = ⟨b, hab⟩ :=
      (N.port a).symm_apply_apply _
    rw [hsub'] at hMab; exact hnotM hMab
  have hstep_V : ∀ k a b, M.Adj a b → side a = true →
      (konigBfsRaw.state N y k a).2.2 = true → (konigBfsRaw.state N y (k + 1) b).2.2 = true := by
    intro k a b hMab hsa ha
    have hab : G.Adj a b := M.adj_sub hMab
    rw [PortProtocol.state_succ]
    change ((konigBfsRaw.state N y k b).2.2 || (List.finRange (G.degree b)).any _) = true
    rw [Bool.or_eq_true, List.any_eq_true]
    right
    let pb : Fin (G.degree b) := N.port b ⟨a, hab.symm⟩
    refine ⟨pb, List.mem_finRange pb, ?_⟩
    have hsub : (N.port b).symm pb = ⟨a, hab.symm⟩ := (N.port b).symm_apply_apply _
    dsimp only; rw [hsub]
    have hst := konigBfsRaw_static N y k a
    change (if (konigBfsRaw.state N y k a).2.2 = true then
      if !(konigBfsRaw.state N y k a).1 then
        decide ((konigBfsRaw.state N y k a).2.1 ≠ some (N.port a ⟨b, hab⟩).val)
      else decide ((konigBfsRaw.state N y k a).2.1 = some (N.port a ⟨b, hab⟩).val)
    else false) = true
    simp only [ha, hst.1, hst.2, y, hsa, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq]
    cases hmp : (x a).matchedPort with
    | none =>
      have h1 := hx_mp a; rw [hmp] at h1
      exact absurd (M.edge_vert hMab) h1
    | some pv =>
      have h1 := hx_mp a; rw [hmp] at h1
      obtain ⟨hpv, hMap⟩ := h1
      have hbeq : ((N.port a).symm ⟨pv, hpv⟩).1 = b := hM.eq_of_adj_left hMap hMab
      have hfin : (⟨pv, hpv⟩ : Fin (G.degree a)) = N.port a ⟨b, hab⟩ := by
        apply (N.port a).symm.injective; ext; simpa using hbeq
      rw [← congrArg Fin.val hfin]
  constructor
  · intro hv
    have hwalk : ∀ k w, (konigBfsRaw.state N y k w).2.2 = true →
        ∃ (u0 : V) (q : G.Walk u0 w),
          q.length ≤ k ∧ side u0 = false ∧ u0 ∉ M.verts ∧
          (∀ i ≤ q.length, side (q.getVert i) = true ↔ i % 2 = 1) ∧
          (∀ i < q.length, M.Adj (q.getVert i) (q.getVert (i + 1)) ↔ i % 2 = 1) := by
      intro k
      induction k with
      | zero =>
        intro w hw
        change (!side w && (x w).matchedPort.isNone) = true at hw
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hw
        have hw_notM : w ∉ M.verts := by
          have h1 := hx_mp w; rw [hw.2] at h1; exact h1
        exact ⟨w, Walk.nil, le_rfl, hw.1, hw_notM,
          fun i hi ↦ by
            have hi0 : i = 0 := by simpa using hi
            rw [hi0]; simp [hw.1],
          fun i hi ↦ by simp at hi⟩
      | succ k ih =>
        intro w hw
        rw [PortProtocol.state_succ] at hw
        change ((konigBfsRaw.state N y k w).2.2 ||
          (List.finRange (G.degree w)).any fun p ↦
            let z := ((N.port w).symm p).1
            let sz := konigBfsRaw.state N y k z
            let qport := N.port z ⟨w, ((N.port w).symm p).2.symm⟩
            if sz.2.2 then
              if !sz.1 then decide (sz.2.1 ≠ some qport.val) else decide (sz.2.1 = some qport.val)
            else false) = true at hw
        rw [Bool.or_eq_true, List.any_eq_true] at hw
        rcases hw with hprev | ⟨p, -, hsend⟩
        · obtain ⟨u0, q, hlen, hsu0, hu0, hqs, hqa⟩ := ih w hprev
          exact ⟨u0, q, by omega, hsu0, hu0, hqs, hqa⟩
        · set z := ((N.port w).symm p).1
          have hadj : G.Adj z w := ((N.port w).symm p).2.symm
          set qport := N.port z ⟨w, hadj⟩
          have hst := konigBfsRaw_static N y k z
          change (if (konigBfsRaw.state N y k z).2.2 = true then
            if !(konigBfsRaw.state N y k z).1 then
              decide ((konigBfsRaw.state N y k z).2.1 ≠ some qport.val)
            else decide ((konigBfsRaw.state N y k z).2.1 = some qport.val)
          else false) = true at hsend
          by_cases hzr : (konigBfsRaw.state N y k z).2.2 = true
          · simp only [hzr, ↓reduceIte, hst.1, hst.2, y] at hsend
            obtain ⟨u0, q, hlen, hsu0, hu0, hqs, hqa⟩ := ih z hzr
            have hlast_side : side z = true ↔ q.length % 2 = 1 := by
              have := hqs q.length le_rfl; rwa [Walk.getVert_length] at this
            have hM_zw : M.Adj z w ↔ q.length % 2 = 1 := by
              cases hsz : side z with
              | false =>
                simp only [hsz, Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hsend
                have hev : q.length % 2 ≠ 1 := fun h ↦ by
                  have := hlast_side.2 h; rw [hsz] at this; exact nomatch this
                constructor
                · intro hMzw
                  exfalso
                  cases hmpz : (x z).matchedPort with
                  | none =>
                    have h1 := hx_mp z; rw [hmpz] at h1; exact h1 (M.edge_vert hMzw)
                  | some pv =>
                    have h1 := hx_mp z; rw [hmpz] at h1
                    obtain ⟨hpv, hMzp⟩ := h1
                    have hweq : ((N.port z).symm ⟨pv, hpv⟩).1 = w := hM.eq_of_adj_left hMzp hMzw
                    have hfin : (⟨pv, hpv⟩ : Fin (G.degree z)) = qport := by
                      apply (N.port z).symm.injective; ext; simpa [qport] using hweq
                    exact hsend (by rw [hmpz, ← congrArg Fin.val hfin])
                · intro h; exact absurd h hev
              | true =>
                simp only [hsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  decide_eq_true_eq] at hsend
                have hodd : q.length % 2 = 1 := hlast_side.1 hsz
                constructor
                · intro _; exact hodd
                · intro _
                  have h1 := hx_mp z; rw [hsend] at h1
                  obtain ⟨hp', hMzp⟩ := h1
                  have hsub : (N.port z).symm ⟨qport.val, hp'⟩ = ⟨w, hadj⟩ :=
                    (N.port z).symm_apply_apply _
                  rw [hsub] at hMzp; exact hMzp
            refine ⟨u0, q.concat hadj, by rw [Walk.length_concat]; omega, hsu0, hu0, ?_, ?_⟩
            · intro i hi
              rw [Walk.length_concat] at hi
              by_cases hiq : i ≤ q.length
              · rw [walk_getVert_concat_le q hadj hiq]; exact hqs i hiq
              · have hi_eq : i = q.length + 1 := by omega
                rw [hi_eq]
                have hlen_c : (q.concat hadj).length = q.length + 1 := Walk.length_concat q hadj
                have hgv : (q.concat hadj).getVert (q.length + 1) = w := by
                  rw [← hlen_c, Walk.getVert_length]
                rw [hgv]
                have hne := hbip z w hadj
                cases hsz : side z <;> cases hsw : side w
                · rw [hsz, hsw] at hne; exact absurd rfl hne
                · rw [hsz] at hlast_side; simp only [reduceCtorEq, false_iff] at hlast_side
                  simp only [true_iff]; omega
                · rw [hsz] at hlast_side; simp only [true_iff] at hlast_side
                  simp only [reduceCtorEq, false_iff]; omega
                · rw [hsz, hsw] at hne; exact absurd rfl hne
            · intro i hi
              rw [Walk.length_concat] at hi
              by_cases hiq : i < q.length
              · rw [walk_getVert_concat_le q hadj (by omega),
                  walk_getVert_concat_le q hadj (by omega)]
                exact hqa i hiq
              · have hi_eq : i = q.length := by omega
                rw [hi_eq, walk_getVert_concat_le q hadj le_rfl]
                have hlen_c : (q.concat hadj).length = q.length + 1 := Walk.length_concat q hadj
                have hgv : (q.concat hadj).getVert (q.length + 1) = w := by
                  rw [← hlen_c, Walk.getVert_length]
                rw [hgv, Walk.getVert_length]
                exact hM_zw
          · simp only [hzr] at hsend
            exact nomatch hsend
    obtain ⟨u0, q0, hlen0, hsu0, hu0, hqs0, hqa0⟩ := hwalk r v hv
    obtain ⟨q, hpath, hle, hqs, hqa⟩ := exists_simple_alt_walk q0 hqs0 hqa0
    exact ⟨u0, q, hpath, hle.trans hlen0, hsu0, hu0, hqs, hqa⟩
  · rintro ⟨u0, q, -, hqlen, hsu0, hu0, hqs, hqa⟩
    have hreach_q : ∀ i ≤ q.length, (konigBfsRaw.state N y i (q.getVert i)).2.2 = true := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [q.getVert_zero]
        change (!side u0 && (x u0).matchedPort.isNone) = true
        have hmp0 : (x u0).matchedPort = none := by
          cases h : (x u0).matchedPort with
          | none => rfl
          | some p =>
            have h1 := hx_mp u0; rw [h] at h1
            obtain ⟨hp, hadj⟩ := h1; exact absurd (M.edge_vert hadj) hu0
        simp [hsu0, hmp0]
      | succ i ihi =>
        intro hi
        have hprev := ihi (by omega)
        have hadj := q.adj_getVert_succ (by omega : i < q.length)
        by_cases hev : i % 2 = 0
        · have hsa : side (q.getVert i) = false := by
            have h1 := hqs i (by omega)
            cases h : side (q.getVert i)
            · rfl
            · have := h1.1 h; omega
          have hnotM : ¬ M.Adj (q.getVert i) (q.getVert (i + 1)) := fun h ↦ by
            have := (hqa i (by omega)).1 h; omega
          exact hstep_U i _ _ hadj hsa hnotM hprev
        · have hsa : side (q.getVert i) = true := (hqs i (by omega)).2 (by omega)
          have hMab : M.Adj (q.getVert i) (q.getVert (i + 1)) := (hqa i (by omega)).2 (by omega)
          exact hstep_V i _ _ hMab hsa hprev
    have hlast := hreach_q q.length le_rfl
    rw [Walk.getVert_length] at hlast
    exact konigBfsRaw_mono N y hqlen v hlast

/-- 1-round local certificate for König's vertex cover condition on `(side, matchedPort, reached)`.
-/
@[expose] def konigCheckRaw :
    PortProtocol (Bool × Option ℕ × Bool) (Bool × Option ℕ × Bool × Bool) Bool Bool where
  init _ x := (x.1, x.2.1, x.2.2, true)
  send _ _ s _ := s.2.2.1
  recv _ d s inc :=
    let side := s.1
    let mp := s.2.1
    let reached := s.2.2.1
    let ok1 := !(side && mp.isNone && reached)
    let ok2 := if !side && reached then (List.finRange d).all inc else true
    let ok3 := if side && reached then
        match mp with
        | none => true
        | some p => if hp : p < d then inc ⟨p, hp⟩ else false
      else true
    (side, mp, reached, ok1 && ok2 && ok3)
  output s := s.2.2.2

/-- Exact specification of `konigCheckRaw` after 1 round. -/
theorem konigCheckRaw_run_one {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (side : V → Bool) (mp : V → Option ℕ) (reached : V → Bool) (u : V) :
    konigCheckRaw.run N (fun v ↦ (side v, mp v, reached v)) 1 u = true ↔
      (side u = true → mp u = none → reached u = false) ∧
      (side u = false → reached u = true → ∀ w : V, G.Adj u w → reached w = true) ∧
      (side u = true → reached u = true →
        ∀ p : ℕ, mp u = some p →
          ∃ hp : p < G.degree u, reached ((N.port u).symm ⟨p, hp⟩).1 = true) := by
  change (!((side u) && (mp u).isNone && reached u) &&
      (if !(side u) && reached u then
        (List.finRange (G.degree u)).all fun p ↦ reached ((N.port u).symm p).1
      else true) &&
      (if side u && reached u then
        match mp u with
        | none => true
        | some p => if hp : p < G.degree u then reached ((N.port u).symm ⟨p, hp⟩).1 else false
      else true)) = true ↔ _
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hs hmp; rw [hs, hmp] at h1; simpa using h1
    · intro hs hrc w hw
      rw [hs, hrc] at h2
      have h2' : ∀ p ∈ List.finRange (G.degree u), reached ((N.port u).symm p).1 = true := by
        simpa using h2
      simpa using h2' (N.port u ⟨w, hw⟩) (List.mem_finRange _)
    · intro hs hrc p hmp
      rw [hs, hrc, hmp] at h3
      have h3' :
          (if hp : p < G.degree u then reached ((N.port u).symm ⟨p, hp⟩).1 else false) = true := by
        simpa using h3
      by_cases hp : p < G.degree u
      · simp only [hp, ↓reduceDIte] at h3'; exact ⟨hp, h3'⟩
      · simp only [hp, ↓reduceDIte] at h3'; exact nomatch h3'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases hs : side u
      · simp
      · cases hmp : mp u
        · simp [h1 hs hmp]
        · simp
    · cases hs : side u
      · cases hrc : reached u
        · simp
        · simpa using fun p (_ : p ∈ List.finRange (G.degree u)) ↦
            h2 hs hrc _ ((N.port u).symm p).2
      · simp
    · cases hs : side u
      · simp
      · cases hrc : reached u
        · simp
        · cases hmp : mp u with
          | none => simp
          | some p => obtain ⟨hp, hr⟩ := h3 hs hrc p hmp; simp [hp, hr]

/-- Soundness of König alternating BFS: whenever `konigCheckRaw` certifies every vertex, the set
`S = (U \ L) ∪ (V ∩ L)` is unconditionally an exact minimum vertex cover of `G`. -/
theorem konigBfs_sound {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool} {M : G.Subgraph}
    {x : V → LocalBipartiteMatchingInput}
    (hx : IsValidBipartiteMatchingInput N uid side M x) (T : ℕ)
    (hok : ∀ u : V, konigCheckRaw.run N
      (fun v ↦ (side v, (x v).matchedPort,
        konigBfsRaw.run N (fun w ↦ (side w, (x w).matchedPort)) T v)) 1 u = true) :
    let _ := Fintype.ofFinite V
    let reached := fun u ↦ konigBfsRaw.run N (fun w ↦ (side w, (x w).matchedPort)) T u
    let S : Finset V := Finset.univ.filter fun u ↦
      (if !side u then !reached u else reached u) = true
    G.IsVertexCover (S : Set V) ∧ S.card = optMVC G := by
  classical
  let _ := Fintype.ofFinite V
  rcases hx with ⟨hM, hbip, -, hx_mp⟩
  set reached := fun u ↦ konigBfsRaw.run N (fun w ↦ (side w, (x w).matchedPort)) T u
  set S : Finset V := Finset.univ.filter fun u ↦
    (if !side u then !reached u else reached u) = true
  have hok' := fun u ↦
    (konigCheckRaw_run_one N side (fun v ↦ (x v).matchedPort) reached u).1 (hok u)
  have hvc : G.IsVertexCover (S : Set V) := by
    intro u v huv
    have hdir : ∀ a b, G.Adj a b → side a = false → side b = true →
        a ∈ (S : Set V) ∨ b ∈ (S : Set V) := by
      intro a b hab hsa hsb
      by_cases hra : reached a = true
      · right; have hrb := (hok' a).2.1 hsa hra b hab; simp [S, hsb, hrb]
      · left
        have hraF : reached a = false := by cases h : reached a <;> [rfl; exact absurd h hra]
        simp [S, hsa, hraF]
    cases hsu : side u with
    | false =>
      have hsv : side v = true := by
        have hne := hbip u v huv; rw [hsu] at hne
        cases h : side v <;> [exact absurd h.symm hne; rfl]
      exact hdir u v huv hsu hsv
    | true =>
      have hsv : side v = false := by
        have hne := hbip u v huv; rw [hsu] at hne
        cases h : side v <;> [rfl; exact absurd h.symm hne]
      exact (hdir v u huv.symm hsv hsu).symm
  have hS_in_M : ∀ u ∈ S, u ∈ M.verts := by
    intro u hu
    have hu' : (if !side u then !reached u else reached u) = true := (Finset.mem_filter.1 hu).2
    cases hsu : side u with
    | false =>
      simp only [hsu, Bool.not_false, ↓reduceIte, Bool.not_eq_true'] at hu'
      cases hmp : (x u).matchedPort with
      | none =>
        exfalso
        have h0 : (konigBfsRaw.state N (fun w ↦ (side w, (x w).matchedPort)) 0 u).2.2 = true := by
          change (!side u && (x u).matchedPort.isNone) = true; simp [hsu, hmp]
        have hT : reached u = true :=
          konigBfsRaw_mono N (fun w ↦ (side w, (x w).matchedPort)) (Nat.zero_le T) u h0
        rw [hT] at hu'; exact nomatch hu'
      | some p =>
        have h1 := hx_mp u; rw [hmp] at h1
        obtain ⟨hp, hadj⟩ := h1; exact M.edge_vert hadj
    | true =>
      simp only [hsu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hu'
      cases hmp : (x u).matchedPort with
      | none => rw [(hok' u).1 hsu hmp] at hu'; exact nomatch hu'
      | some p =>
        have h1 := hx_mp u; rw [hmp] at h1
        obtain ⟨hp, hadj⟩ := h1; exact M.edge_vert hadj
  have hno_both : ∀ u v, M.Adj u v → ¬ (u ∈ S ∧ v ∈ S) := by
    intro u v hMuv ⟨huS, hvS⟩
    have hdir : ∀ a b, M.Adj a b → side a = false → side b = true →
        a ∈ S → b ∈ S → False := by
      intro a b hMab hsa hsb haS hbS
      have ha' : reached a = false := by simpa [hsa] using (Finset.mem_filter.1 haS).2
      have hb' : reached b = true := by simpa [hsb] using (Finset.mem_filter.1 hbS).2
      cases hmpb : (x b).matchedPort with
      | none => have h1 := hx_mp b; rw [hmpb] at h1; exact h1 (M.edge_vert hMab.symm)
      | some p =>
        have h1 := hx_mp b; rw [hmpb] at h1
        obtain ⟨hp, hMbp⟩ := h1
        obtain ⟨hp', hreach_p⟩ := (hok' b).2.2 hsb hb' p hmpb
        have heq : ((N.port b).symm ⟨p, hp'⟩).1 = a := hM.eq_of_adj_left hMbp hMab.symm
        rw [heq, ha'] at hreach_p; exact nomatch hreach_p
    cases hsu : side u with
    | false =>
      have hsv : side v = true := by
        have hne := hbip u v (M.adj_sub hMuv); rw [hsu] at hne
        cases h : side v <;> [exact absurd h.symm hne; rfl]
      exact hdir u v hMuv hsu hsv huS hvS
    | true =>
      have hsv : side v = false := by
        have hne := hbip u v (M.adj_sub hMuv); rw [hsu] at hne
        cases h : side v <;> [rfl; exact absurd h.symm hne]
      exact hdir v u hMuv.symm hsv hsu hvS huS
  have hS_le_M : S.card ≤ M.edgeFinset.card := by
    have hpartner : ∀ u : S, ∃ w : V, M.Adj u.1 w := fun u ↦ (hM (hS_in_M u.1 u.2)).exists
    choose partner hpart using hpartner
    let f : S → M.edgeFinset := fun u ↦ ⟨s(u.1, partner u), by
      rw [SimpleGraph.Subgraph.mem_edgeFinset]; exact hpart u⟩
    have hfinj : Function.Injective f := by
      intro u₁ u₂ heq
      rcases Sym2.eq_iff.1 (congrArg Subtype.val heq) with ⟨hu, -⟩ | ⟨-, hv⟩
      · exact Subtype.ext hu
      · exact absurd ⟨u₁.2, u₂.2⟩ (hno_both u₁.1 u₂.1 (hv ▸ hpart u₁))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hfinj
  have h1 : optMVC G ≤ S.card := optMVC_le_card_of_isVertexCover hvc
  have h2 : M.edgeFinset.card ≤ optMVC G := card_matching_le_optMVC hM
  exact ⟨hvc, by change S.card = optMVC G; omega⟩

/-- Completeness of König alternating BFS: when `M` is a maximum matching of `G` and `optMVC G ≤ m`,
running `konigBfsRaw` for `2 * m + 1` rounds causes `konigCheckRaw` to certify every vertex. -/
theorem konigBfs_complete {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool} {M : G.Subgraph}
    {x : V → LocalBipartiteMatchingInput}
    (hx : IsValidBipartiteMatchingInput N uid side M x)
    (hMmax : M.IsMaximumMatching) {m : ℕ} (hopt : optMVC G ≤ m) :
    ∀ u : V, konigCheckRaw.run N
      (fun v ↦ (side v, (x v).matchedPort,
        konigBfsRaw.run N (fun w ↦ (side w, (x w).matchedPort)) (2 * m + 1) v)) 1 u = true := by
  classical
  let _ := Fintype.ofFinite V
  have hx_sym := isValidBipartiteMatchingInput_sym N hx
  have hreach := konigBfsRaw_reach_iff N hx
  rcases hx with ⟨hM, hbip, -, hx_mp⟩
  set y : V → Bool × Option ℕ := fun w ↦ (side w, (x w).matchedPort)
  have hV_matched : ∀ {u0 v : V} (q : G.Walk u0 v), q.IsPath → side u0 = false → u0 ∉ M.verts →
      side v = true →
      (∀ i < q.length, M.Adj (q.getVert i) (q.getVert (i + 1)) ↔ i % 2 = 1) →
      v ∈ M.verts := by
    intro u0 v q hqp hsu0 hu0 hsv hqa
    by_contra hv
    exact (hM.isMaximumMatching_iff_forall_not_isAugmentingPath.1 hMmax) u0 v q
      (isAugmentingPath_of_simple_alt_walk q hqp hsu0 hsv hu0 hv hqa)
  have hlen_bound : ∀ {u0 v : V} (q : G.Walk u0 v), q.IsPath → side u0 = false → u0 ∉ M.verts →
      (∀ i ≤ q.length, side (q.getVert i) = true ↔ i % 2 = 1) →
      (∀ i < q.length, M.Adj (q.getVert i) (q.getVert (i + 1)) ↔ i % 2 = 1) →
      (q.length + 1) / 2 ≤ m := by
    intro u0 v q hqp hsu0 hu0 hqs hqa
    have hV_ex : ∀ t : Fin ((q.length + 1) / 2),
        ∃ w : V, M.Adj (q.getVert (2 * t.val + 1)) w := by
      intro t
      have hlt : 2 * t.val + 1 ≤ q.length := by omega
      obtain ⟨w0, hw0_len, hw0_gv⟩ := walk_subwalk q (Nat.zero_le (2 * t.val + 1)) hlt
      let hw0' : G.Walk u0 (q.getVert (2 * t.val + 1)) := walkCast q.getVert_zero rfl w0
      have hlen' : hw0'.length = 2 * t.val + 1 := by rw [walkCast_length, hw0_len]; omega
      have hgv' : ∀ i ≤ hw0'.length, hw0'.getVert i = q.getVert i := fun i hi ↦ by
        rw [walkCast_getVert, hw0_gv i (by omega), Nat.zero_add]
      obtain ⟨p, hpp, -, -, hpa⟩ := exists_simple_alt_walk hw0'
        (fun i hi ↦ by rw [hgv' i hi]; exact hqs i (by omega))
        (fun i hi ↦ by rw [hgv' i (by omega), hgv' (i + 1) (by omega)]; exact hqa i (by omega))
      exact (hM (hV_matched p hpp hsu0 hu0 ((hqs _ hlt).2 (by omega)) hpa)).exists
    choose partner hpart using hV_ex
    let f : Fin ((q.length + 1) / 2) → M.edgeFinset := fun t ↦
      ⟨s(q.getVert (2 * t.val + 1), partner t), by
        rw [SimpleGraph.Subgraph.mem_edgeFinset]; exact hpart t⟩
    have hfinj : Function.Injective f := by
      intro t₁ t₂ heq
      rcases Sym2.eq_iff.1 (congrArg Subtype.val heq) with ⟨ha, -⟩ | ⟨ha, -⟩
      · have := hqp.getVert_injOn (by simp; omega) (by simp; omega) ha
        ext; omega
      · exfalso
        have hst1 : side (q.getVert (2 * t₁.val + 1)) = true := (hqs _ (by omega)).2 (by omega)
        have hst2 : side (q.getVert (2 * t₂.val + 1)) = true := (hqs _ (by omega)).2 (by omega)
        have hne := hbip _ _ (M.adj_sub (hpart t₂))
        rw [← ha, hst1, hst2] at hne; exact hne rfl
    have hcard : (q.length + 1) / 2 ≤ M.edgeFinset.card := by
      have h1 := Fintype.card_le_of_injective f hfinj
      rwa [Fintype.card_fin, Fintype.card_coe] at h1
    exact hcard.trans ((card_matching_le_optMVC hM).trans hopt)
  intro u
  rw [konigCheckRaw_run_one]
  refine ⟨?_, ?_, ?_⟩
  · intro hsu hmp
    by_contra hne
    have hru : (konigBfsRaw.state N y (2 * m + 1) u).2.2 = true := by
      cases h : (konigBfsRaw.state N y (2 * m + 1) u).2.2 <;> [exact absurd h hne; rfl]
    obtain ⟨u0, q, hqp, -, hsu0, hu0, -, hqa⟩ := (hreach (2 * m + 1) u).1 hru
    have huM := hV_matched q hqp hsu0 hu0 hsu hqa
    have h1 := hx_mp u; rw [hmp] at h1; exact h1 huM
  · intro hsu hru w hw
    obtain ⟨u0, q, hqp, -, hsu0, hu0, hqs, hqa⟩ := (hreach (2 * m + 1) u).1 hru
    have hdiv := hlen_bound q hqp hsu0 hu0 hqs hqa
    have hqev : q.length % 2 = 0 := by
      have h1 := hqs q.length le_rfl; rw [Walk.getVert_length, hsu] at h1
      by_contra h; exact nomatch (h1.2 (by omega))
    have hqle : q.length ≤ 2 * m := by omega
    by_cases hMuw : M.Adj u w
    · have hqpos : 0 < q.length := by
        by_contra h0
        have heq := Walk.eq_of_length_eq_zero (by omega : q.length = 0)
        rw [heq] at hu0; exact hu0 (M.edge_vert hMuw)
      have hprev_M : M.Adj (q.getVert (q.length - 1)) u := by
        have h1 := (hqa (q.length - 1) (by omega)).2 (by omega)
        have hidx : q.length - 1 + 1 = q.length := by omega
        rwa [hidx, Walk.getVert_length] at h1
      have hw_eq : q.getVert (q.length - 1) = w := hM.eq_of_adj_left hprev_M.symm hMuw
      obtain ⟨w0, hw0_len, hw0_gv⟩ := walk_subwalk q (Nat.zero_le (q.length - 1)) (by omega)
      let hw0' : G.Walk u0 w := walkCast q.getVert_zero hw_eq w0
      have hlen' : hw0'.length = q.length - 1 := by rw [walkCast_length, hw0_len]; omega
      have hgv' : ∀ i ≤ hw0'.length, hw0'.getVert i = q.getVert i := fun i hi ↦ by
        rw [walkCast_getVert, hw0_gv i (by omega), Nat.zero_add]
      obtain ⟨p, hpp, hple, hps, hpa⟩ := exists_simple_alt_walk hw0'
        (fun i hi ↦ by rw [hgv' i hi]; exact hqs i (by omega))
        (fun i hi ↦ by rw [hgv' i (by omega), hgv' (i + 1) (by omega)]; exact hqa i (by omega))
      exact (hreach (2 * m + 1) w).2 ⟨u0, p, hpp, by omega, hsu0, hu0, hps, hpa⟩
    · -- Extend `q` by the non-matching edge `u -- w` (length `q.length + 1 ≤ 2 * m + 1`).
      have hsw : side w = true := by
        have hne := hbip u w hw; rw [hsu] at hne
        cases h : side w <;> [exact absurd h.symm hne; rfl]
      obtain ⟨p, hpp, hple, hps, hpa⟩ := exists_simple_alt_walk (q.concat hw)
        (fun i hi ↦ by
          rw [Walk.length_concat] at hi
          by_cases hiq : i ≤ q.length
          · rw [walk_getVert_concat_le q hw hiq]; exact hqs i hiq
          · have hi_eq : i = q.length + 1 := by omega
            rw [hi_eq]
            have hlc : (q.concat hw).length = q.length + 1 := Walk.length_concat q hw
            have hgv : (q.concat hw).getVert (q.length + 1) = w := by
              rw [← hlc, Walk.getVert_length]
            rw [hgv, hsw]; simp only [true_iff]; omega)
        (fun i hi ↦ by
          rw [Walk.length_concat] at hi
          by_cases hiq : i < q.length
          · rw [walk_getVert_concat_le q hw (by omega), walk_getVert_concat_le q hw (by omega)]
            exact hqa i hiq
          · have hi_eq : i = q.length := by omega
            rw [hi_eq, walk_getVert_concat_le q hw le_rfl]
            have hlc : (q.concat hw).length = q.length + 1 := Walk.length_concat q hw
            have hgv : (q.concat hw).getVert (q.length + 1) = w := by
              rw [← hlc, Walk.getVert_length]
            rw [hgv, Walk.getVert_length]
            constructor
            · intro h; exact absurd h hMuw
            · intro h; omega)
      have hlen_c : (q.concat hw).length = q.length + 1 := Walk.length_concat q hw
      exact (hreach (2 * m + 1) w).2 ⟨u0, p, hpp, by omega, hsu0, hu0, hps, hpa⟩
  · intro hsu hru p hmp
    obtain ⟨hp, hMup, -⟩ := hx_sym u p hmp
    refine ⟨hp, ?_⟩
    set w := ((N.port u).symm ⟨p, hp⟩).1
    have huw : G.Adj u w := M.adj_sub hMup
    have hsw : side w = false := by
      have hne := hbip u w huw; rw [hsu] at hne
      cases h : side w <;> [rfl; exact absurd h.symm hne]
    obtain ⟨u0, q, hqp, -, hsu0, hu0, hqs, hqa⟩ := (hreach (2 * m + 1) u).1 hru
    have hdiv := hlen_bound q hqp hsu0 hu0 hqs hqa
    have hqodd : q.length % 2 = 1 := (hqs q.length le_rfl).1 (by rwa [Walk.getVert_length])
    have hqle : q.length + 1 ≤ 2 * m + 1 := by omega
    obtain ⟨p', hpp', hple', hps', hpa'⟩ := exists_simple_alt_walk (q.concat huw)
      (fun i hi ↦ by
        rw [Walk.length_concat] at hi
        by_cases hiq : i ≤ q.length
        · rw [walk_getVert_concat_le q huw hiq]; exact hqs i hiq
        · have hi_eq : i = q.length + 1 := by omega
          rw [hi_eq]
          have hlc : (q.concat huw).length = q.length + 1 := Walk.length_concat q huw
          have hgv : (q.concat huw).getVert (q.length + 1) = w := by rw [← hlc, Walk.getVert_length]
          rw [hgv, hsw]; simp only [reduceCtorEq, false_iff]; omega)
      (fun i hi ↦ by
        rw [Walk.length_concat] at hi
        by_cases hiq : i < q.length
        · rw [walk_getVert_concat_le q huw (by omega), walk_getVert_concat_le q huw (by omega)]
          exact hqa i hiq
        · have hi_eq : i = q.length := by omega
          rw [hi_eq, walk_getVert_concat_le q huw le_rfl]
          have hlc : (q.concat huw).length = q.length + 1 := Walk.length_concat q huw
          have hgv : (q.concat huw).getVert (q.length + 1) = w := by rw [← hlc, Walk.getVert_length]
          rw [hgv, Walk.getVert_length]
          exact ⟨fun _ ↦ hqodd, fun _ ↦ hMup⟩)
    have hlen_c : (q.concat huw).length = q.length + 1 := Walk.length_concat q huw
    exact (hreach (2 * m + 1) w).2 ⟨u0, p', hpp', by omega, hsu0, hu0, hps', hpa'⟩

end Papers.arxiv_2011_10014
