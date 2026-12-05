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

public import Papers.arxiv_2011_10014.Deg2SegmentCutCore

import Mathlib.Tactic.Linarith

/-!
# Correctness of Deterministic Degree-2 Segment Min-Weight Edge Deletion

Proves `segCutProtocol_spec`: given a degree-`≤ 2` graph `(S, N)`, unique IDs below `2 ^ B`,
symmetric edge weights below `2 ^ B`, and a `(2 ^ m, 2 ^ (m + 1) - 2)`-ruling set `A` with
`2 ≤ q ≤ 2 ^ m` and `L = 2 ^ (m + 2) < 2 ^ B` (`3 ≤ B`), running `segCutProtocol B q L` for
`segCutRounds L = 5 * (1 + 2 * L)` `B`-bit `CONGEST` rounds produces a symmetric retained edge
mask `keep` whose residual graph `maskGraph N hsymm` has component diameter `< 2 * L` and total
deleted weight at most `(1 / q)` of total edge weight.

## Main results

* `Papers.arxiv_2011_10014.segCutProtocol_spec`: symmetry, residual component diameter `< 2 * L`,
  and `(1 / q)` weight-loss bound for `segCutProtocol`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph

private noncomputable def pass2WalkOf {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (A : W → Bool)
    (delAt : ∀ cur : W, Fin (S.degree cur) → Option EdgeKey) :
    ℕ → (prev cur : W) → S.Adj prev cur → Option EdgeKey
  | 0, prev, cur, h => if A cur then delAt cur (N.port cur ⟨prev, h.symm⟩) else none
  | s + 1, prev, cur, h =>
    if A cur then none
    else match otherNeighbor N prev cur h with
      | none => none
      | some z => pass2WalkOf N A delAt s cur z.1 z.2

private theorem pass2WalkOf_iff_walk {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2) (A : W → Bool)
    (delAt : ∀ cur : W, Fin (S.degree cur) → Option EdgeKey) :
    ∀ s prev cur (h : S.Adj prev cur) k,
      pass2WalkOf N A delAt s prev cur h = some k ↔
        ∃ a : W, walkExact N A s prev cur h = some a ∧
          ∃ (p_back : S.Walk prev a),
            p_back.length = s + 1 ∧ NoBacktrack p_back ∧ InternalOutside A p_back ∧
            p_back.getVert 1 = cur ∧
            ∃ (hlast : S.Adj a (p_back.reverse.getVert 1)),
              delAt a (N.port a ⟨p_back.reverse.getVert 1, hlast⟩) = some k
  | 0, prev, cur, h, k => by
    dsimp only [pass2WalkOf, walkExact]
    by_cases ha : A cur = true
    · rw [ite_eq_left ha, ite_eq_left ha]
      constructor
      · intro hk
        refine ⟨cur, rfl, .cons h .nil, rfl, fun i hi ↦ by simp at hi,
          fun i h1 h2 ↦ by simp at h2; omega, by simp, h.symm, by simpa using hk⟩
      · rintro ⟨a, ha_eq, pb, hlen, _, _, _, hlast, hdel⟩
        obtain rfl := Option.some.inj ha_eq
        cases pb with
        | nil => simp at hlen
        | cons h' rest =>
          cases rest with
          | nil => simpa using hdel
          | cons _ _ => simp at hlen
    · rw [ite_eq_right ha, ite_eq_right ha]; simp
  | s + 1, prev, cur, h, k => by
    dsimp only [pass2WalkOf]
    rw [walkExact_succ]
    by_cases ha : A cur = true
    · rw [ite_eq_left ha, ite_eq_left ha]; simp
    · rw [ite_eq_right ha, ite_eq_right ha]
      cases ho : otherNeighbor N prev cur h with
      | none => simp
      | some z =>
        dsimp only
        rw [pass2WalkOf_iff_walk N hdeg A delAt s cur z.1 z.2 k]
        constructor
        · rintro ⟨a, hwx, pb, hlen, hnb, hio, hpb1, hlast, hdel⟩
          refine ⟨a, hwx, .cons h pb, by simp [hlen], ?_, ?_, by simp, ?_⟩
          · intro i hi
            cases i with
            | zero =>
              simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ, hpb1]
              exact (otherNeighbor_ne N ho).symm
            | succ j =>
              simp only [SimpleGraph.Walk.getVert_cons_succ]
              exact hnb j (by simp only [SimpleGraph.Walk.length_cons] at hi; omega)
          · intro i h1 h2
            cases i with
            | zero => omega
            | succ j =>
              simp only [SimpleGraph.Walk.getVert_cons_succ]
              cases j with
              | zero => simpa using Bool.eq_false_iff.2 ha
              | succ j' =>
                exact hio (j' + 1) (by omega)
                  (by simp only [SimpleGraph.Walk.length_cons] at h2; omega)
          · have hrev1 : (SimpleGraph.Walk.cons h pb).reverse.getVert 1 = pb.reverse.getVert 1 := by
              rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse]
              simp only [SimpleGraph.Walk.length_cons]
              have : pb.length + 1 - 1 = (pb.length - 1) + 1 := by omega
              rw [this, SimpleGraph.Walk.getVert_cons_succ]
            refine ⟨hrev1.symm ▸ hlast, ?_⟩
            have hgen : ∀ (x : W) (hx : x = pb.reverse.getVert 1) (h' : S.Adj a x),
                delAt a (N.port a ⟨pb.reverse.getVert 1, hlast⟩) = some k →
                delAt a (N.port a ⟨x, h'⟩) = some k := by rintro _ rfl _ hd; exact hd
            exact hgen _ hrev1 _ hdel
        · rintro ⟨a, hwx, pb, hlen, hnb, hio, hpb1, hlast, hdel⟩
          cases pb with
          | nil => simp at hlen
          | @cons _ b _ h₁ rest =>
            have hb : b = cur := by simpa using hpb1
            subst hb
            have hrest_len : rest.length = s + 1 := by
              simp only [SimpleGraph.Walk.length_cons] at hlen; omega
            have hrest_1 : rest.getVert 1 = z.1 := by
              cases rest with
              | nil => simp at hrest_len
              | @cons _ d _ h₂ rest₂ =>
                simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
                have hd_ne : d ≠ prev := by simpa using (hnb 0 (by simp)).symm
                have huniq := otherNeighbor_unique N hdeg h₁ h₂ hd_ne
                rw [ho] at huniq
                exact (congrArg Subtype.val (Option.some.inj huniq)).symm
            have hrev1 : (SimpleGraph.Walk.cons h₁ rest).reverse.getVert 1 =
                rest.reverse.getVert 1 := by
              rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse]
              simp only [SimpleGraph.Walk.length_cons]
              have : rest.length + 1 - 1 = (rest.length - 1) + 1 := by omega
              rw [this, SimpleGraph.Walk.getVert_cons_succ]
            refine ⟨a, hwx, rest, hrest_len,
              fun i hi ↦ by
                simpa [SimpleGraph.Walk.getVert_cons_succ] using hnb (i + 1) (by simp; omega),
              fun i h1 h2 ↦ by
                simpa [SimpleGraph.Walk.getVert_cons_succ] using
                  hio (i + 1) (by omega) (by simp; omega),
              hrest_1, hrev1 ▸ hlast, ?_⟩
            have hgen : ∀ (x : W) (hx : x = rest.reverse.getVert 1) (h' : S.Adj a x),
                delAt a (N.port a ⟨x, h'⟩) = some k →
                delAt a (N.port a ⟨rest.reverse.getVert 1, hx ▸ h'⟩) = some k := by
              rintro _ rfl _ hd; exact hd
            exact hgen _ hrev1 hlast hdel

/-- Protocol-level pass simulation for `segCutProtocol`: establishes symmetry of `keep`,
forward cutting of every `A`-to-`A` straight-through walk of length `≥ q`, and backward segment
witness extraction for every deleted directed edge. -/
private theorem segCut_pass_spec {W : Type*}
    {S : SimpleGraph W} [S.LocallyFinite] (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2)
    {B m q : ℕ} (hB : 3 ≤ B) (hq : 2 ≤ q) (hLB : 2 ^ (m + 2) < 2 ^ B)
    {uid : W → ℕ} (huid_inj : Function.Injective uid) (huid_lt : ∀ w, uid w < 2 ^ B)
    {wt : W → ℕ → ℕ} (hwt_symm : SymmPortWeight N wt) (hwt_lt : ∀ w p, wt w p < 2 ^ B)
    {A : W → Bool}
    (hcov : ∀ v, ∃ a, A a = true ∧ ∃ p : S.Walk v a, p.length ≤ 2 ^ (m + 1) - 2) :
    let L := 2 ^ (m + 2)
    let x : W → SegCutInput := fun u ↦ { uid := uid u, inA := A u, wt := wt u }
    let keep := (segCutProtocol B q L).run N x (segCutRounds L)
    SymmEdgeMask N keep ∧
    (∀ {a₁ a₂ : W} (p : S.Walk a₁ a₂),
      A a₁ = true → A a₂ = true → NoBacktrack p → InternalOutside A p → q ≤ p.length →
      ∃ (idx : ℕ) (_hidx : idx < p.length) (h : S.Adj (p.getVert idx) (p.getVert (idx + 1))),
        keep (p.getVert idx) (N.port (p.getVert idx) ⟨p.getVert (idx + 1), h⟩).val = false) ∧
    (∀ (u : W) (p : Fin (S.degree u)), keep u p.val = false →
      ∃ (a b : W) (pseg : S.Walk a b),
        A a = true ∧ A b = true ∧ NoBacktrack pseg ∧ InternalOutside A pseg ∧
        q ≤ pseg.length ∧ pseg.length < L ∧
        walkMinKey N uid wt pseg = some (edgeKeyOf N uid wt u p) ∧
        ∃ (idx : ℕ) (_hidx : idx < pseg.length),
          pseg.getVert idx = u ∧ pseg.getVert (idx + 1) = ((N.port u).symm p).1) := by
  intro L x keep
  have hL_pos : 1 ≤ L := Nat.one_le_two_pow
  have hkeep_eq : keep = (segCutRawProto B q L).run N x (1 + 2 * L) := by
    funext u
    dsimp only [keep]
    rw [segCutProtocol_eq, segCutRounds_eq, Nat.mul_comm 5 _,
      chunkCongest_run N (by omega : 0 < 5)]
  have hstatic : ∀ r u,
      ((segCutRawProto B q L).state N x r u).uid = uid u ∧
      ((segCutRawProto B q L).state N x r u).inA = A u ∧
      ((segCutRawProto B q L).state N x r u).wt = wt u := by
    intro r
    induction r with
    | zero => intro u; exact ⟨rfl, rfl, rfl⟩
    | succ r ih =>
      intro u
      rw [PortProtocol.state_succ]
      obtain ⟨h1, h2, h3⟩ := segCutRawProto_recv_static B q L r (S.degree u)
        ((segCutRawProto B q L).state N x r u) _
      exact ⟨h1.trans (ih u).1, h2.trans (ih u).2.1, h3.trans (ih u).2.2⟩
  have hnbr : ∀ r, 1 ≤ r → ∀ (u : W) (p : Fin (S.degree u)),
      let i : Fin 2 := ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩
      ((segCutRawProto B q L).state N x r u).nbrUid i = uid ((N.port u).symm p).1 ∧
      localEdgeKey ((segCutRawProto B q L).state N x r u) i = edgeKeyOf N uid wt u p := by
    intro r hr
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
    clear hr
    induction t with
    | zero =>
      intro u p i
      have h1 : ((segCutRawProto B q L).state N x 1 u).nbrUid i = uid ((N.port u).symm p).1 := by
        rw [PortProtocol.state_succ]
        have hstep : ∀ (f : Fin (S.degree u) → Fin (2 ^ (5 * B))),
            ((segCutRawProto B q L).recv 0 (S.degree u)
              ((segCutRawProto B q L).state N x 0 u) f).nbrUid i =
            match decodeSegMsg B (f p) with | .uidMsg u => u | _ => 0 := by
          intro f
          rw [segCutRawProto_recv_zero_nbrUid, dite_eq_left p.isLt]
          exact congrArg (fun q ↦ match decodeSegMsg B (f q) with
            | .uidMsg u => u | _ => 0) (Fin.ext rfl)
        rw [hstep]
        have hsend0 : segCutRawSend B L 0 (S.degree ((N.port u).symm p).1)
            ((segCutRawProto B q L).state N x 0 ((N.port u).symm p).1)
            (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩) =
            encodeSegMsg B (.uidMsg (uid ((N.port u).symm p).1)) := by
          rw [segCutRawSend_eq, ite_eq_left rfl]; rfl
        change (match decodeSegMsg B (segCutRawSend B L 0 (S.degree ((N.port u).symm p).1)
            ((segCutRawProto B q L).state N x 0 ((N.port u).symm p).1)
            (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)) with
          | .uidMsg u => u | _ => 0) = _
        rw [hsend0, decodeSegMsg_uid hB (huid_lt _)]
      refine ⟨h1, ?_⟩
      rw [localEdgeKey_eq, edgeKeyOf_eq, (hstatic 1 u).1, (hstatic 1 u).2.2, h1]
    | succ t ih =>
      intro u p i
      have hnb_eq : ((segCutRawProto B q L).state N x (1 + (t + 1)) u).nbrUid i =
          ((segCutRawProto B q L).state N x (1 + t) u).nbrUid i := by
        rw [← Nat.add_assoc, PortProtocol.state_succ]
        change SegCutState.nbrUid (if 1 + t = 0 then _ else if 1 + t < 1 + L then _ else
          if 1 + t < 1 + 2 * L then _ else _) i = _
        rw [ite_eq_right (by omega)]
        split_ifs <;> rfl
      refine ⟨hnb_eq.trans (ih u p).1, ?_⟩
      rw [localEdgeKey_eq, edgeKeyOf_eq, (hstatic (1 + (t + 1)) u).1,
        (hstatic (1 + (t + 1)) u).2.2, hnb_eq, (ih u p).1]
  have hdel_symm : ∀ r (u : W) (p : Fin (S.degree u)),
      let nb := (N.port u).symm p
      let q_p := N.port nb.1 ⟨u, nb.2.symm⟩
      ((segCutRawProto B q L).state N x r u).deleted ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ =
        ((segCutRawProto B q L).state N x r nb.1).deleted
          ⟨q_p.val, lt_of_lt_of_le q_p.isLt (hdeg nb.1)⟩ := by
    intro r
    induction r with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro u p nb q_p
      have hback : (N.port nb.1).symm q_p = ⟨u, nb.2.symm⟩ := (N.port nb.1).symm_apply_apply _
      rw [PortProtocol.state_succ, PortProtocol.state_succ]
      by_cases hr0 : r = 0
      · subst hr0; exact ih u p
      · by_cases hr1 : r < 1 + L
        · change SegCutState.deleted (if r = 0 then _ else if r < 1 + L then _ else _) _ =
            SegCutState.deleted (if r = 0 then _ else if r < 1 + L then _ else _) _
          rw [ite_eq_right hr0, ite_eq_left hr1, ite_eq_right hr0, ite_eq_left hr1]; exact ih u p
        · by_cases hr2 : r < 1 + 2 * L
          · change SegCutState.deleted (if r = 0 then _ else if r < 1 + L then _ else
              if r < 1 + 2 * L then _ else _) _ =
              SegCutState.deleted (if r = 0 then _ else if r < 1 + L then _ else
              if r < 1 + 2 * L then _ else _) _
            rw [ite_eq_right hr0, ite_eq_right hr1, ite_eq_left hr2,
              ite_eq_right hr0, ite_eq_right hr1, ite_eq_left hr2]
            dsimp only
            rw [dite_eq_left p.isLt, dite_eq_left p.isLt,
              dite_eq_left q_p.isLt, dite_eq_left q_p.isLt, ih u p]
            have hkey_eq : localEdgeKey ((segCutRawProto B q L).state N x r u)
                ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ =
                localEdgeKey ((segCutRawProto B q L).state N x r nb.1)
                  ⟨q_p.val, lt_of_lt_of_le q_p.isLt (hdeg nb.1)⟩ := by
              rw [(hnbr r (by omega) u p).2, (hnbr r (by omega) nb.1 q_p).2]
              exact edgeKeyOf_symm N hwt_symm u p
            have hp_eta : (⟨p.val, p.isLt⟩ : Fin (S.degree u)) = p := Fin.ext rfl
            have hq_eta : (⟨q_p.val, q_p.isLt⟩ : Fin (S.degree nb.1)) = q_p := Fin.ext rfl
            rw [hp_eta, hq_eta, hkey_eq]
            have hrecv_nb :
                segCutRawSend B L r (S.degree ((N.port nb.1).symm q_p).1)
                  ((segCutRawProto B q L).state N x r ((N.port nb.1).symm q_p).1)
                  (N.port ((N.port nb.1).symm q_p).1 ⟨nb.1, ((N.port nb.1).symm q_p).2.symm⟩) =
                segCutRawSend B L r (S.degree u) ((segCutRawProto B q L).state N x r u) p := by
              have hgen : ∀ (z : S.neighborSet nb.1), z = ⟨u, nb.2.symm⟩ →
                  segCutRawSend B L r (S.degree z.1)
                    ((segCutRawProto B q L).state N x r z.1) (N.port z.1 ⟨nb.1, z.2.symm⟩) =
                  segCutRawSend B L r (S.degree u)
                    ((segCutRawProto B q L).state N x r u) (N.port u ⟨nb.1, nb.2⟩) := by
                rintro _ rfl; rfl
              rw [hgen _ hback, (N.port u).apply_symm_apply p]
            change (_ || ((match decodeSegMsg B (segCutRawSend B L r (S.degree nb.1)
                ((segCutRawProto B q L).state N x r nb.1) q_p) with
              | .pass2Msg k => some k | _ => none) == _) ||
              ((match decodeSegMsg B (segCutRawSend B L r (S.degree u)
                ((segCutRawProto B q L).state N x r u) p) with
              | .pass2Msg k => some k | _ => none) == _)) =
              (_ || ((match decodeSegMsg B (segCutRawSend B L r
                (S.degree ((N.port nb.1).symm q_p).1)
                ((segCutRawProto B q L).state N x r ((N.port nb.1).symm q_p).1)
                (N.port ((N.port nb.1).symm q_p).1 ⟨nb.1, ((N.port nb.1).symm q_p).2.symm⟩)) with
              | .pass2Msg k => some k | _ => none) == _) ||
              ((match decodeSegMsg B (segCutRawSend B L r (S.degree nb.1)
                ((segCutRawProto B q L).state N x r nb.1) q_p) with
              | .pass2Msg k => some k | _ => none) == _))
            rw [hrecv_nb]
            generalize (match decodeSegMsg B (segCutRawSend B L r (S.degree nb.1)
                ((segCutRawProto B q L).state N x r nb.1) q_p) with
              | .pass2Msg k => some k | _ => none) = a
            generalize (match decodeSegMsg B (segCutRawSend B L r (S.degree u)
                ((segCutRawProto B q L).state N x r u) p) with
              | .pass2Msg k => some k | _ => none) = b
            generalize ((segCutRawProto B q L).state N x r nb.1).deleted
                ⟨q_p.val, lt_of_lt_of_le q_p.isLt (hdeg nb.1)⟩ = d
            generalize some (localEdgeKey ((segCutRawProto B q L).state N x r nb.1)
                ⟨q_p.val, lt_of_lt_of_le q_p.isLt (hdeg nb.1)⟩) = k
            cases d <;> cases (a == k) <;> cases (b == k) <;> rfl
          · change SegCutState.deleted (if r = 0 then _ else if r < 1 + L then _ else
              if r < 1 + 2 * L then _ else _) _ =
              SegCutState.deleted (if r = 0 then _ else if r < 1 + L then _ else
              if r < 1 + 2 * L then _ else _) _
            rw [ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2,
              ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2]
            exact ih u p
  have hsymm : SymmEdgeMask N keep := by
    intro u p hk
    rw [hkeep_eq] at hk ⊢
    have hpu : p.val < 2 := lt_of_lt_of_le p.isLt (hdeg u)
    set nb := (N.port u).symm p
    set q_p := N.port nb.1 ⟨u, nb.2.symm⟩
    have hqv : q_p.val < 2 := lt_of_lt_of_le q_p.isLt (hdeg nb.1)
    change (if h : p.val < 2 then
      !((segCutRawProto B q L).state N x (1 + 2 * L) u).deleted ⟨p.val, h⟩ else true) = true at hk
    change (if h : q_p.val < 2 then
      !((segCutRawProto B q L).state N x (1 + 2 * L) nb.1).deleted ⟨q_p.val, h⟩ else true) = true
    rw [dite_eq_left hpu] at hk
    rw [dite_eq_left hqv, ← hdel_symm (1 + 2 * L) u p]
    exact hk
  have hkey_lt : ∀ (u : W) (p : Fin (S.degree u)),
      (edgeKeyOf N uid wt u p).wt < 2 ^ B ∧
      (edgeKeyOf N uid wt u p).lo < 2 ^ B ∧
      (edgeKeyOf N uid wt u p).hi < 2 ^ B := fun u p ↦
    ⟨hwt_lt u p.val, lt_of_le_of_lt (min_le_left _ _) (huid_lt u),
      max_lt (huid_lt u) (huid_lt _)⟩
  have hpass1_lt : ∀ s prev cur (h : S.Adj prev cur) k len,
      pass1Walk N uid wt A s prev cur h = some (k, len) →
      k.wt < 2 ^ B ∧ k.lo < 2 ^ B ∧ k.hi < 2 ^ B ∧ len = s + 1 := by
    intro s
    induction s with
    | zero =>
      intro prev cur h k len htok
      rw [pass1Walk_zero] at htok; split_ifs at htok with ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj htok)
      exact ⟨(hkey_lt _ _).1, (hkey_lt _ _).2.1, (hkey_lt _ _).2.2, rfl⟩
    | succ s ih =>
      intro prev cur h k len htok
      rw [pass1Walk_succ] at htok; split_ifs at htok with ha
      cases ho : otherNeighbor N prev cur h with
      | none => rw [ho] at htok; cases htok
      | some z =>
        rw [ho] at htok; dsimp only at htok
        cases hp1 : pass1Walk N uid wt A s cur z.1 z.2 with
        | none => rw [hp1] at htok; cases htok
        | some kl =>
          rw [hp1] at htok
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj htok)
          obtain ⟨h1, h2, h3, h4⟩ := ih cur z.1 z.2 kl.1 kl.2 hp1
          rcases minEdgeKey_eq_left_or_right kl.1
              (edgeKeyOf N uid wt cur (N.port cur ⟨prev, h.symm⟩)) with hl | hr
          · rw [hl]; exact ⟨h1, h2, h3, by omega⟩
          · rw [hr]; exact ⟨(hkey_lt _ _).1, (hkey_lt _ _).2.1, (hkey_lt _ _).2.2, by omega⟩
  have hpass1_send : ∀ s < L, ∀ (prev cur : W) (h : S.Adj prev cur),
      segCutRawSend B L (1 + s) (S.degree cur)
        ((segCutRawProto B q L).state N x (1 + s) cur) (N.port cur ⟨prev, h.symm⟩) =
      match pass1Walk N uid wt A s prev cur h with
      | none => encodeSegMsg B .empty
      | some (k, len) => encodeSegMsg B (.pass1Msg k len) := by
    intro s
    induction s with
    | zero =>
      intro _ prev cur h
      rw [segCutRawSend_eq, ite_eq_right (by omega : 1 + 0 ≠ 0),
        ite_eq_left (by omega : 1 + 0 < 1 + L), ite_eq_left rfl]
      have hA : ((segCutRawProto B q L).state N x (1 + 0) cur).inA = A cur := (hstatic 1 cur).2.1
      have hp_lt : (N.port cur ⟨prev, h.symm⟩).val < 2 :=
        lt_of_lt_of_le (N.port cur ⟨prev, h.symm⟩).isLt (hdeg cur)
      by_cases ha : A cur = true
      · rw [dite_eq_left ⟨hA.trans ha, hp_lt⟩, (hnbr 1 le_rfl cur (N.port cur ⟨prev, h.symm⟩)).2]
        simp [pass1Walk_zero, ha]
      · rw [dite_eq_right (fun hc ↦ ha (hA.symm.trans hc.1))]; simp [pass1Walk_zero, ha]
    | succ s ih =>
      intro hs prev cur h
      have hs_lt : s < L := by omega
      rw [segCutRawSend_eq, ite_eq_right (by omega : 1 + (s + 1) ≠ 0),
        ite_eq_left (by omega : 1 + (s + 1) < 1 + L),
        ite_eq_right (by omega : 1 + (s + 1) ≠ 1)]
      have hA : ((segCutRawProto B q L).state N x (1 + (s + 1)) cur).inA = A cur :=
        (hstatic (1 + (s + 1)) cur).2.1
      by_cases ha : A cur = true
      · rw [dite_eq_right (fun hc ↦ by have := hc.1; rw [hA, ha] at this; cases this)]
        simp [pass1Walk_succ, ha]
      · simp only [pass1Walk_succ, ha]
        by_cases h2 : S.degree cur = 2
        · have hcond : (!((segCutRawProto B q L).state N x (1 + (s + 1)) cur).inA) = true ∧
              S.degree cur = 2 := ⟨by rw [hA]; simp [ha], h2⟩
          rw [dite_eq_left hcond]
          have hq_lt : (N.port cur ⟨prev, h.symm⟩).val < 2 :=
            h2 ▸ (N.port cur ⟨prev, h.symm⟩).isLt
          let oppIdx : Fin 2 := ⟨1 - (N.port cur ⟨prev, h.symm⟩).val, by omega⟩
          let oppPort : Fin (S.degree cur) := ⟨1 - (N.port cur ⟨prev, h.symm⟩).val, by omega⟩
          have ho : otherNeighbor N prev cur h = some ((N.port cur).symm oppPort) := by
            rw [otherNeighbor_eq, dite_eq_left h2]
          rw [ho]; dsimp only
          set z := (N.port cur).symm oppPort
          have hprev1_eq : ((segCutRawProto B q L).state N x (1 + (s + 1)) cur).prev1 oppIdx =
              pass1Walk N uid wt A s cur z.1 z.2 := by
            rw [← Nat.add_assoc, PortProtocol.state_succ]
            change SegCutState.prev1
              (if 1 + s = 0 then _ else if 1 + s < 1 + L then _ else _) oppIdx = _
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]; dsimp only
            rw [dite_eq_left oppPort.isLt]
            have heta : (⟨oppIdx.val, oppPort.isLt⟩ : Fin (S.degree cur)) = oppPort := Fin.ext rfl
            rw [heta]
            change (match decodeSegMsg B (segCutRawSend B L (1 + s) (S.degree z.1)
                ((segCutRawProto B q L).state N x (1 + s) z.1)
                (N.port z.1 ⟨cur, z.2.symm⟩)) with
              | .pass1Msg k len => some (k, len) | _ => none) = _
            rw [ih hs_lt cur z.1 z.2]
            cases hpw : pass1Walk N uid wt A s cur z.1 z.2 with
            | none => rw [decodeSegMsg_empty]
            | some kl =>
              obtain ⟨h1, h2', h3, h4⟩ := hpass1_lt s cur z.1 z.2 kl.1 kl.2 hpw
              rw [decodeSegMsg_pass1 hB h1 h2' h3 (by omega : kl.2 < 2 ^ B)]
          rw [hprev1_eq]
          cases pass1Walk N uid wt A s cur z.1 z.2 with
          | none => rfl
          | some kl =>
            dsimp only
            rw [(hnbr (1 + (s + 1)) (by omega) cur (N.port cur ⟨prev, h.symm⟩)).2]
            rfl
        · rw [dite_eq_right (fun hc ↦ h2 hc.2)]
          rw [otherNeighbor_eq, dite_eq_right h2]; rfl
  have hdelKey_before : ∀ t ≤ L, ∀ (a : W) (p : Fin (S.degree a)), A a = true →
      let nb := (N.port a).symm p
      let i : Fin 2 := ⟨p.val, lt_of_lt_of_le p.isLt (hdeg a)⟩
      ∀ k : EdgeKey,
        ((segCutRawProto B q L).state N x (1 + t) a).delKey i = some k ↔
          ∃ s < t, ∃ len, q ≤ len ∧ pass1Walk N uid wt A s a nb.1 nb.2 = some (k, len) := by
    intro t ht
    induction t with
    | zero =>
      intro a p _ nb i k
      have h1 : ((segCutRawProto B q L).state N x 1 a).delKey i = none := rfl
      rw [h1]; simp
    | succ t ih =>
      intro a p ha nb i k
      have hinc :
          (if h : i.val < S.degree a then
            match decodeSegMsg B (segCutRawSend B L (1 + t)
              (S.degree ((N.port a).symm ⟨i.val, h⟩).1)
              ((segCutRawProto B q L).state N x (1 + t) ((N.port a).symm ⟨i.val, h⟩).1)
              (N.port ((N.port a).symm ⟨i.val, h⟩).1 ⟨a, ((N.port a).symm ⟨i.val, h⟩).2.symm⟩))
            with | .pass1Msg k' len => some (k', len) | _ => none
          else none) = pass1Walk N uid wt A t a nb.1 nb.2 := by
        rw [dite_eq_left p.isLt]
        have hp_eta : (⟨i.val, p.isLt⟩ : Fin (S.degree a)) = p := Fin.ext rfl
        rw [hp_eta, hpass1_send t (by omega) a nb.1 nb.2]
        cases hpw : pass1Walk N uid wt A t a nb.1 nb.2 with
        | none => rw [decodeSegMsg_empty]
        | some kl =>
          obtain ⟨h1, h2, h3, h4⟩ := hpass1_lt t a nb.1 nb.2 kl.1 kl.2 hpw
          rw [decodeSegMsg_pass1 hB h1 h2 h3 (by omega : kl.2 < 2 ^ B)]
      have hdel_next : ((segCutRawProto B q L).state N x (1 + (t + 1)) a).delKey i =
          match pass1Walk N uid wt A t a nb.1 nb.2 with
          | some (k', len) =>
            if q ≤ len then some k' else ((segCutRawProto B q L).state N x (1 + t) a).delKey i
          | none => ((segCutRawProto B q L).state N x (1 + t) a).delKey i := by
        rw [← Nat.add_assoc, PortProtocol.state_succ]
        change SegCutState.delKey
          (if 1 + t = 0 then _ else if 1 + t < 1 + L then _ else _) i = _
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]; dsimp only
        rw [(hstatic (1 + t) a).2.1, ite_eq_left ha]
        exact congrArg (fun z ↦ match z with
          | some (k', len) =>
            if q ≤ len then some k' else ((segCutRawProto B q L).state N x (1 + t) a).delKey i
          | none => ((segCutRawProto B q L).state N x (1 + t) a).delKey i) hinc
      rw [hdel_next]
      cases hpw : pass1Walk N uid wt A t a nb.1 nb.2 with
      | none =>
        rw [ih (by omega) a p ha k]
        constructor
        · rintro ⟨s, hs, len, hqlen, hps⟩; exact ⟨s, by omega, len, hqlen, hps⟩
        · rintro ⟨s, hs, len, hqlen, hps⟩
          by_cases hst : s = t
          · subst hst; rw [hpw] at hps; cases hps
          · exact ⟨s, by omega, len, hqlen, hps⟩
      | some kl =>
        dsimp only
        have hno_prev : ∀ s < t, pass1Walk N uid wt A s a nb.1 nb.2 = none := by
          intro s hs; by_contra hne
          obtain ⟨kl', hkl'⟩ := Option.ne_none_iff_exists'.1 hne
          obtain ⟨_, w1, hw1, _⟩ := (pass1Walk_spec N hwt_symm A t a nb.1 nb.2).2 kl.1 kl.2 hpw
          obtain ⟨_, w2, hw2, _⟩ := (pass1Walk_spec N hwt_symm A s a nb.1 nb.2).2 kl'.1 kl'.2 hkl'
          have := (walkExact_unique N A hw1 hw2).1; omega
        by_cases hql : q ≤ kl.2
        · rw [ite_eq_left hql]
          constructor
          · intro heq; obtain rfl := Option.some.inj heq
            exact ⟨t, Nat.lt_succ_self t, kl.2, hql, hpw⟩
          · rintro ⟨s, hs, len, _, hps⟩
            by_cases hst : s = t
            · subst hst; rw [hpw] at hps
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hps); rfl
            · rw [hno_prev s (by omega)] at hps; cases hps
        · rw [ite_eq_right hql, ih (by omega) a p ha k]
          constructor
          · rintro ⟨s, hs, len, hqlen, hps⟩; exact ⟨s, by omega, len, hqlen, hps⟩
          · rintro ⟨s, hs, len, hqlen, hps⟩
            by_cases hst : s = t
            · subst hst; rw [hpw] at hps
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hps); omega
            · exact ⟨s, by omega, len, hqlen, hps⟩
  have hdelKey_lt : ∀ (a : W) (p : Fin (S.degree a)), A a = true → ∀ k,
      ((segCutRawProto B q L).state N x (1 + L) a).delKey
        ⟨p.val, lt_of_lt_of_le p.isLt (hdeg a)⟩ = some k →
      k.wt < 2 ^ B ∧ k.lo < 2 ^ B ∧ k.hi < 2 ^ B := by
    intro a p ha k hk
    obtain ⟨s, _, len, _, hpw⟩ := (hdelKey_before L le_rfl a p ha k).1 hk
    obtain ⟨h1, h2, h3, _⟩ := hpass1_lt s a _ _ k len hpw
    exact ⟨h1, h2, h3⟩
  have hdelKey_const : ∀ s u i,
      ((segCutRawProto B q L).state N x (1 + L + s) u).delKey i =
        ((segCutRawProto B q L).state N x (1 + L) u).delKey i := by
    intro s
    induction s with
    | zero => intro _ _; rfl
    | succ s ih =>
      intro u i
      rw [← Nat.add_assoc, PortProtocol.state_succ]
      change SegCutState.delKey (if 1 + L + s = 0 then _ else if 1 + L + s < 1 + L then _ else
        if 1 + L + s < 1 + 2 * L then _ else _) i = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      split_ifs <;> exact ih u i
  let delAt : ∀ (cur : W), Fin (S.degree cur) → Option EdgeKey := fun cur p ↦
    ((segCutRawProto B q L).state N x (1 + L) cur).delKey
      ⟨p.val, lt_of_lt_of_le p.isLt (hdeg cur)⟩
  have hpass2_lt : ∀ s prev cur (h : S.Adj prev cur) k,
      pass2WalkOf N A delAt s prev cur h = some k → k.wt < 2 ^ B ∧ k.lo < 2 ^ B ∧ k.hi < 2 ^ B := by
    intro s
    induction s with
    | zero =>
      intro prev cur h k hk
      dsimp only [pass2WalkOf] at hk; split_ifs at hk with ha
      exact hdelKey_lt cur (N.port cur ⟨prev, h.symm⟩) ha k hk
    | succ s ih =>
      intro prev cur h k hk
      dsimp only [pass2WalkOf] at hk; split_ifs at hk with ha
      cases ho : otherNeighbor N prev cur h with
      | none => rw [ho] at hk; cases hk
      | some z => rw [ho] at hk; exact ih cur z.1 z.2 k hk
  have hpass2_send : ∀ s < L, ∀ (prev cur : W) (h : S.Adj prev cur),
      segCutRawSend B L (1 + L + s) (S.degree cur)
        ((segCutRawProto B q L).state N x (1 + L + s) cur) (N.port cur ⟨prev, h.symm⟩) =
      match pass2WalkOf N A delAt s prev cur h with
      | none => encodeSegMsg B .empty
      | some k => encodeSegMsg B (.pass2Msg k) := by
    intro s
    induction s with
    | zero =>
      intro _ prev cur h
      rw [segCutRawSend_eq, ite_eq_right (by omega : 1 + L + 0 ≠ 0),
        ite_eq_right (by omega : ¬ 1 + L + 0 < 1 + L),
        ite_eq_left (by omega : 1 + L + 0 < 1 + 2 * L), ite_eq_left (by omega : 1 + L + 0 = 1 + L)]
      have hA : ((segCutRawProto B q L).state N x (1 + L + 0) cur).inA = A cur :=
        (hstatic (1 + L + 0) cur).2.1
      have hp_lt : (N.port cur ⟨prev, h.symm⟩).val < 2 :=
        lt_of_lt_of_le (N.port cur ⟨prev, h.symm⟩).isLt (hdeg cur)
      by_cases ha : A cur = true
      · rw [dite_eq_left ⟨hA.trans ha, hp_lt⟩, hdelKey_const 0]
        dsimp only [pass2WalkOf, delAt]; rw [ite_eq_left ha]
        cases ((segCutRawProto B q L).state N x (1 + L) cur).delKey
            ⟨(N.port cur ⟨prev, h.symm⟩).val, hp_lt⟩ <;> rfl
      · rw [dite_eq_right (fun hc ↦ ha (hA.symm.trans hc.1))]
        dsimp only [pass2WalkOf]; rw [ite_eq_right ha]
    | succ s ih =>
      intro hs prev cur h
      rw [segCutRawSend_eq, ite_eq_right (by omega : 1 + L + (s + 1) ≠ 0),
        ite_eq_right (by omega : ¬ 1 + L + (s + 1) < 1 + L),
        ite_eq_left (by omega : 1 + L + (s + 1) < 1 + 2 * L),
        ite_eq_right (by omega : 1 + L + (s + 1) ≠ 1 + L)]
      have hA : ((segCutRawProto B q L).state N x (1 + L + (s + 1)) cur).inA = A cur :=
        (hstatic (1 + L + (s + 1)) cur).2.1
      by_cases ha : A cur = true
      · rw [dite_eq_right (fun hc ↦ by have := hc.1; rw [hA, ha] at this; cases this)]
        dsimp only [pass2WalkOf]; rw [ite_eq_left ha]
      · dsimp only [pass2WalkOf]; rw [ite_eq_right ha]
        by_cases h2 : S.degree cur = 2
        · have hcond : (!((segCutRawProto B q L).state N x (1 + L + (s + 1)) cur).inA) = true ∧
              S.degree cur = 2 := ⟨by rw [hA]; simp [ha], h2⟩
          rw [dite_eq_left hcond]
          have hq_lt : (N.port cur ⟨prev, h.symm⟩).val < 2 :=
            h2 ▸ (N.port cur ⟨prev, h.symm⟩).isLt
          let oppIdx : Fin 2 := ⟨1 - (N.port cur ⟨prev, h.symm⟩).val, by omega⟩
          let oppPort : Fin (S.degree cur) := ⟨1 - (N.port cur ⟨prev, h.symm⟩).val, by omega⟩
          have ho : otherNeighbor N prev cur h = some ((N.port cur).symm oppPort) := by
            rw [otherNeighbor_eq, dite_eq_left h2]
          rw [ho]; dsimp only
          set z := (N.port cur).symm oppPort
          have hprev2_eq : ((segCutRawProto B q L).state N x (1 + L + (s + 1)) cur).prev2 oppIdx =
              pass2WalkOf N A delAt s cur z.1 z.2 := by
            rw [← Nat.add_assoc, PortProtocol.state_succ]
            change SegCutState.prev2 (if 1 + L + s = 0 then _ else if 1 + L + s < 1 + L then _ else
              if 1 + L + s < 1 + 2 * L then _ else _) oppIdx = _
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            dsimp only; rw [dite_eq_left oppPort.isLt]
            have heta : (⟨oppIdx.val, oppPort.isLt⟩ : Fin (S.degree cur)) = oppPort := Fin.ext rfl
            rw [heta]
            change (match decodeSegMsg B (segCutRawSend B L (1 + L + s) (S.degree z.1)
                ((segCutRawProto B q L).state N x (1 + L + s) z.1)
                (N.port z.1 ⟨cur, z.2.symm⟩)) with | .pass2Msg k => some k | _ => none) = _
            rw [ih (by omega) cur z.1 z.2]
            cases hp2 : pass2WalkOf N A delAt s cur z.1 z.2 with
            | none => rw [decodeSegMsg_empty]
            | some k =>
              obtain ⟨h1, h2', h3⟩ := hpass2_lt s cur z.1 z.2 k hp2
              rw [decodeSegMsg_pass2 hB h1 h2' h3]
          rw [hprev2_eq]
          cases pass2WalkOf N A delAt s cur z.1 z.2 <;> rfl
        · rw [dite_eq_right (fun hc ↦ h2 hc.2)]
          rw [otherNeighbor_eq, dite_eq_right h2]
  have hdel_iff_pass2 : ∀ (u : W) (p : Fin (S.degree u)),
      keep u p.val = false ↔
        ∃ s < L,
          pass2WalkOf N A delAt s u ((N.port u).symm p).1 ((N.port u).symm p).2 =
            some (edgeKeyOf N uid wt u p) ∨
          pass2WalkOf N A delAt s ((N.port u).symm p).1 u ((N.port u).symm p).2.symm =
            some (edgeKeyOf N uid wt u p) := by
    intro u p
    set nb := (N.port u).symm p
    have hpu : p.val < 2 := lt_of_lt_of_le p.isLt (hdeg u)
    let i : Fin 2 := ⟨p.val, hpu⟩
    have hkeep_del : keep u p.val = false ↔
        ((segCutRawProto B q L).state N x (1 + 2 * L) u).deleted i = true := by
      rw [hkeep_eq]
      change (if h : p.val < 2 then
        !((segCutRawProto B q L).state N x (1 + 2 * L) u).deleted ⟨p.val, h⟩ else true) = false ↔ _
      rw [dite_eq_left hpu, Bool.not_eq_false']
    rw [hkeep_del]
    have hdel_zero : ∀ r ≤ 1 + L, ((segCutRawProto B q L).state N x r u).deleted i = false := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [PortProtocol.state_succ]
        change SegCutState.deleted (if r = 0 then _ else if r < 1 + L then _ else _) i = false
        by_cases hr0 : r = 0
        · rw [ite_eq_left hr0]; exact ih (by omega)
        · rw [ite_eq_right hr0, ite_eq_left (by omega)]; exact ih (by omega)
    have hdel_step : ∀ t ≤ L,
        ((segCutRawProto B q L).state N x (1 + L + t) u).deleted i = true ↔
          ∃ s < t,
            pass2WalkOf N A delAt s u nb.1 nb.2 = some (edgeKeyOf N uid wt u p) ∨
            pass2WalkOf N A delAt s nb.1 u nb.2.symm = some (edgeKeyOf N uid wt u p) := by
      intro t ht
      induction t with
      | zero => simp [hdel_zero (1 + L) le_rfl]
      | succ t ih =>
        rw [← Nat.add_assoc, PortProtocol.state_succ]
        change SegCutState.deleted
          (if 1 + L + t = 0 then _ else if 1 + L + t < 1 + L then _ else
            if 1 + L + t < 1 + 2 * L then _ else _) i = true ↔ _
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        dsimp only; rw [dite_eq_left p.isLt, dite_eq_left p.isLt]
        have hp_eta : (⟨i.val, p.isLt⟩ : Fin (S.degree u)) = p := Fin.ext rfl
        rw [hp_eta, (hnbr (1 + L + t) (by omega) u p).2]
        have hinc2_eq :
            (match decodeSegMsg B (segCutRawSend B L (1 + L + t) (S.degree nb.1)
              ((segCutRawProto B q L).state N x (1 + L + t) nb.1)
              (N.port nb.1 ⟨u, nb.2.symm⟩)) with | .pass2Msg k => some k | _ => none) =
              pass2WalkOf N A delAt t u nb.1 nb.2 := by
          rw [hpass2_send t (by omega) u nb.1 nb.2]
          cases hp2 : pass2WalkOf N A delAt t u nb.1 nb.2 with
          | none => rw [decodeSegMsg_empty]
          | some k =>
            obtain ⟨h1, h2', h3⟩ := hpass2_lt t u nb.1 nb.2 k hp2
            rw [decodeSegMsg_pass2 hB h1 h2' h3]
        have hsent2_eq :
            (match decodeSegMsg B (segCutRawSend B L (1 + L + t) (S.degree u)
              ((segCutRawProto B q L).state N x (1 + L + t) u) p) with
            | .pass2Msg k => some k | _ => none) = pass2WalkOf N A delAt t nb.1 u nb.2.symm := by
          have hp_eq : p = N.port u ⟨nb.1, nb.2⟩ := ((N.port u).apply_symm_apply p).symm
          rw [hp_eq, hpass2_send t (by omega) nb.1 u nb.2.symm]
          cases hp2 : pass2WalkOf N A delAt t nb.1 u nb.2.symm with
          | none => rw [decodeSegMsg_empty]
          | some k =>
            obtain ⟨h1, h2', h3⟩ := hpass2_lt t nb.1 u nb.2.symm k hp2
            rw [decodeSegMsg_pass2 hB h1 h2' h3]
        change (_ || ((match decodeSegMsg B (segCutRawSend B L (1 + L + t) (S.degree nb.1)
              ((segCutRawProto B q L).state N x (1 + L + t) nb.1)
              (N.port nb.1 ⟨u, nb.2.symm⟩)) with | .pass2Msg k => some k | _ => none) == _) ||
            ((match decodeSegMsg B (segCutRawSend B L (1 + L + t) (S.degree u)
              ((segCutRawProto B q L).state N x (1 + L + t) u) p) with
            | .pass2Msg k => some k | _ => none) == _)) = true ↔ _
        rw [hinc2_eq, hsent2_eq, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq,
          ih (by omega)]
        constructor
        · rintro ((⟨s, hs, hor⟩ | h1) | h2)
          · exact ⟨s, by omega, hor⟩
          · exact ⟨t, Nat.lt_succ_self t, Or.inl h1⟩
          · exact ⟨t, Nat.lt_succ_self t, Or.inr h2⟩
        · rintro ⟨s, hs, hor⟩
          by_cases hst : s = t
          · subst hst; rcases hor with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
          · exact Or.inl (Or.inl ⟨s, by omega, hor⟩)
    simpa [show 1 + 2 * L = 1 + L + L by omega] using hdel_step L le_rfl
  refine ⟨hsymm, ?_, ?_⟩
  · -- Forward cutting
    intro a₁ a₂ p ha₁ ha₂ hnb hio hqlen
    have hlen_lt : p.length < L := segment_length_lt N hdeg hcov ha₁ ha₂ p hnb hio
    obtain ⟨kstar, hkstar, _, idx, hidx, hadj, heq_kstar⟩ :=
      walkMinKey_eq_some_of_pos N uid wt p (by omega)
    obtain ⟨hfirst, hwx_p⟩ := walkExact_of_walk N hdeg A p (t := p.length - 1)
      (by omega) hnb hio ha₂
    have hpw_some : pass1Walk N uid wt A (p.length - 1) a₁ (p.getVert 1) hfirst =
        some (kstar, p.length) := by
      cases hpw : pass1Walk N uid wt A (p.length - 1) a₁ (p.getVert 1) hfirst with
      | none =>
        have := (pass1Walk_spec N hwt_symm A (p.length - 1) a₁ (p.getVert 1) hfirst).1.1 hpw
        rw [hwx_p] at this; cases this
      | some kl =>
        obtain ⟨hkl2, w, hwx', hmin⟩ :=
          (pass1Walk_spec N hwt_symm A (p.length - 1) a₁ (p.getVert 1) hfirst).2 kl.1 kl.2 hpw
        have hw_eq : w = a₂ := (walkExact_unique N A hwx' hwx_p).2
        subst hw_eq
        have hk_eq := hmin p (by omega) hnb hio rfl
        rw [hkstar] at hk_eq
        obtain rfl := Option.some.inj hk_eq
        exact congrArg some (Prod.ext rfl (by omega))
    have hdel_a1 : delAt a₁ (N.port a₁ ⟨p.getVert 1, hfirst⟩) = some kstar := by
      dsimp only [delAt]
      rw [hdelKey_before L le_rfl a₁ (N.port a₁ ⟨p.getVert 1, hfirst⟩) ha₁ kstar]
      have hnb_eq : (N.port a₁).symm (N.port a₁ ⟨p.getVert 1, hfirst⟩) = ⟨p.getVert 1, hfirst⟩ :=
        (N.port a₁).symm_apply_apply _
      have hgen : ∀ (z : S.neighborSet a₁), z = ⟨p.getVert 1, hfirst⟩ →
          ∃ s < L, ∃ len, q ≤ len ∧ pass1Walk N uid wt A s a₁ z.1 z.2 = some (kstar, len) := by
        rintro _ rfl; exact ⟨p.length - 1, by omega, p.length, hqlen, hpw_some⟩
      exact hgen _ hnb_eq
    obtain ⟨r1, _, hr1_len, _, hr1_v, _⟩ := walk_split_at p (idx + 1) (by omega)
    have hr1_nb : NoBacktrack r1 := fun t ht ↦ by
      rw [hr1_v t (by omega), hr1_v (t + 2) (by omega)]; exact hnb t (by omega)
    have hr1_io : InternalOutside A r1 := fun t h1 h2 ↦ by
      rw [hr1_v t (by omega)]; exact hio t h1 (by omega)
    obtain ⟨hrev_step, hwx_rev⟩ := walkExact_of_walk N hdeg A r1.reverse (t := idx)
      (by rw [SimpleGraph.Walk.length_reverse, hr1_len])
      (noBacktrack_reverse hr1_nb) (internalOutside_reverse hr1_io) ha₁
    have hrev_v1 : r1.reverse.getVert 1 = p.getVert idx := by
      rw [SimpleGraph.Walk.getVert_reverse, hr1_len, Nat.add_sub_cancel, hr1_v idx (by omega)]
    have hr1_rev_rev : r1.reverse.reverse.getVert 1 = p.getVert 1 := by
      rw [SimpleGraph.Walk.reverse_reverse]; exact hr1_v 1 (by omega)
    have hp2_kstar :
        pass2WalkOf N A delAt idx (p.getVert (idx + 1)) (p.getVert idx) hadj.symm = some kstar := by
      have hgen : ∀ (z : W) (hz : z = p.getVert idx) (h' : S.Adj (p.getVert (idx + 1)) z),
          walkExact N A idx (p.getVert (idx + 1)) z h' = some a₁ →
          pass2WalkOf N A delAt idx (p.getVert (idx + 1)) (p.getVert idx) hadj.symm =
            some kstar := by
        rintro _ rfl h' hwx'
        rw [pass2WalkOf_iff_walk N hdeg A delAt]
        refine ⟨a₁, hwx', r1.reverse, by rw [SimpleGraph.Walk.length_reverse, hr1_len],
          noBacktrack_reverse hr1_nb, internalOutside_reverse hr1_io, hrev_v1,
          hr1_rev_rev.symm ▸ hfirst, ?_⟩
        have hgen2 : ∀ (y : W) (hy : y = p.getVert 1) (h'' : S.Adj a₁ y),
            delAt a₁ (N.port a₁ ⟨p.getVert 1, hfirst⟩) = some kstar →
            delAt a₁ (N.port a₁ ⟨y, h''⟩) = some kstar := by rintro _ rfl _ hd; exact hd
        exact hgen2 _ hr1_rev_rev _ hdel_a1
      exact hgen _ hrev_v1 hrev_step hwx_rev
    refine ⟨idx, hidx, hadj, ?_⟩
    set u := p.getVert idx
    set pu := N.port u ⟨p.getVert (idx + 1), hadj⟩
    rw [hdel_iff_pass2 u pu]
    have hnb_u : (N.port u).symm pu = ⟨p.getVert (idx + 1), hadj⟩ := (N.port u).symm_apply_apply _
    have hgen : ∀ (z : S.neighborSet u), z = ⟨p.getVert (idx + 1), hadj⟩ →
        ∃ s < L, pass2WalkOf N A delAt s u z.1 z.2 = some (edgeKeyOf N uid wt u pu) ∨
          pass2WalkOf N A delAt s z.1 u z.2.symm = some (edgeKeyOf N uid wt u pu) := by
      rintro _ rfl
      exact ⟨idx, by omega, Or.inr (hp2_kstar.trans (congrArg some heq_kstar.symm))⟩
    exact hgen _ hnb_u
  · -- Backward segment extraction
    intro u p hdel
    have hex_seg_from_pass2 : ∀ {z y : W} {hzy : S.Adj z y} {s : ℕ} {k : EdgeKey},
        pass2WalkOf N A delAt s z y hzy = some k →
        ∃ (a b : W) (pseg : S.Walk a b),
          A a = true ∧ A b = true ∧ NoBacktrack pseg ∧ InternalOutside A pseg ∧
          q ≤ pseg.length ∧ pseg.length < L ∧ walkMinKey N uid wt pseg = some k := by
      intro z y hzy s k hp2
      obtain ⟨a, hwx, pb, _, _, _, _, hlast, hdel_a⟩ :=
        (pass2WalkOf_iff_walk N hdeg A delAt s z y hzy k).1 hp2
      have ha : A a = true := (walkExact_to_walk N A hwx).1
      set p_a := N.port a ⟨pb.reverse.getVert 1, hlast⟩
      obtain ⟨t, _, len, hqlen, hpw⟩ := (hdelKey_before L le_rfl a p_a ha k).1 hdel_a
      obtain ⟨rfl, b, hwxb, hmin⟩ := (pass1Walk_spec N hwt_symm A t a _ _).2 k len hpw
      obtain ⟨hb, pseg, hplen, hpnb, hpio, hp1⟩ := walkExact_to_walk N A hwxb
      exact ⟨a, b, pseg, ha, hb, hpnb, hpio, hplen ▸ hqlen,
        segment_length_lt N hdeg hcov ha hb pseg hpnb hpio, hmin pseg hplen hpnb hpio hp1⟩
    obtain ⟨s, _, hor⟩ := (hdel_iff_pass2 u p).1 hdel
    have hraw : ∃ (a b : W) (pseg : S.Walk a b),
        A a = true ∧ A b = true ∧ NoBacktrack pseg ∧ InternalOutside A pseg ∧
        q ≤ pseg.length ∧ pseg.length < L ∧
        walkMinKey N uid wt pseg = some (edgeKeyOf N uid wt u p) := by
      rcases hor with h1 | h2
      · exact hex_seg_from_pass2 h1
      · exact hex_seg_from_pass2 h2
    obtain ⟨a, b, pseg, ha, hb, hnb, hio, hqlen, hltL, hmin_eq⟩ := hraw
    obtain ⟨k', hk', _, idx, hidx, hadj, heq_k⟩ :=
      walkMinKey_eq_some_of_pos N uid wt pseg (by omega)
    rw [hmin_eq] at hk'; obtain rfl := Option.some.inj hk'
    have hends := edgeKeyOf_eq_iff_endpoints N huid_inj wt heq_k
    have hnb_idx : ((N.port (pseg.getVert idx)).symm
        (N.port (pseg.getVert idx) ⟨pseg.getVert (idx + 1), hadj⟩)).1 = pseg.getVert (idx + 1) := by
      rw [Equiv.symm_apply_apply]
    dsimp only at hends; rw [hnb_idx] at hends
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a, b, pseg, ha, hb, hnb, hio, hqlen, hltL, hmin_eq, idx, hidx, h1, h2⟩
    · refine ⟨b, a, pseg.reverse, hb, ha, noBacktrack_reverse hnb, internalOutside_reverse hio,
        by rw [SimpleGraph.Walk.length_reverse]; exact hqlen,
        by rw [SimpleGraph.Walk.length_reverse]; exact hltL,
        (walkMinKey_reverse N hwt_symm pseg).trans hmin_eq,
        pseg.length - 1 - idx, by rw [SimpleGraph.Walk.length_reverse]; omega, ?_, ?_⟩
      · rw [SimpleGraph.Walk.getVert_reverse,
          show pseg.length - (pseg.length - 1 - idx) = idx + 1 by omega]
        exact h2
      · rw [SimpleGraph.Walk.getVert_reverse,
          show pseg.length - (pseg.length - 1 - idx + 1) = idx by omega]
        exact h1

/-- Exact `B`-bit `segCutProtocol` specification:
1. Retained mask `keep` is symmetric (`SymmEdgeMask N keep`).
2. Every connected component of `maskGraph N hsymm` has diameter `< 2 * L` (every pair of
   reachable vertices has a walk in `maskGraph N hsymm` of length `< 2 * L`).
3. Total deleted directed-edge weight is at most `(1 / q)` of total directed-edge weight:
   `q * ∑ u, ∑ p, (if keep u p then 0 else wt u p) ≤ ∑ u, ∑ p, wt u p`. -/
theorem segCutProtocol_spec {W : Type*} [Fintype W]
    {S : SimpleGraph W} [S.LocallyFinite] (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2)
    {B m q : ℕ} (hB : 3 ≤ B) (hq : 2 ≤ q) (hqm : q ≤ 2 ^ m)
    (hLB : 2 ^ (m + 2) < 2 ^ B)
    {uid : W → ℕ} (huid_inj : Function.Injective uid) (huid_lt : ∀ w, uid w < 2 ^ B)
    {wt : W → ℕ → ℕ} (hwt_symm : SymmPortWeight N wt) (hwt_lt : ∀ w p, wt w p < 2 ^ B)
    {A : W → Bool}
    (hsep : ∀ u v, u ≠ v → A u = true → A v = true → ∀ p : S.Walk u v, 2 ^ m ≤ p.length)
    (hcov : ∀ v, ∃ a, A a = true ∧ ∃ p : S.Walk v a, p.length ≤ 2 ^ (m + 1) - 2) :
    let L := 2 ^ (m + 2)
    let x : W → SegCutInput := fun u ↦ { uid := uid u, inA := A u, wt := wt u }
    let keep := (segCutProtocol B q L).run N x (segCutRounds L)
    ∃ hsymm : SymmEdgeMask N keep,
      (∀ u v, (maskGraph N hsymm).Reachable u v →
        ∃ p : (maskGraph N hsymm).Walk u v, p.length < 2 * L) ∧
      q * (∑ u : W, ∑ p : Fin (S.degree u), if keep u p.val then 0 else wt u p.val) ≤
        ∑ u : W, ∑ p : Fin (S.degree u), wt u p.val := by
  classical
  intro L x keep
  have hL_pos : 1 ≤ L := Nat.one_le_two_pow
  obtain ⟨hsymm, hlong_seg_cut, hdel_to_seg⟩ :=
    segCut_pass_spec N hdeg hB hq hLB huid_inj huid_lt hwt_symm hwt_lt hcov
  change SymmEdgeMask N keep at hsymm
  -- PROOF OF (1): Residual diameter `< 2 * L`!
  have hdiam : ∀ u v, (maskGraph N hsymm).Reachable u v →
      ∃ p : (maskGraph N hsymm).Walk u v, p.length < 2 * L := by
    have hlift : ∀ {u v : W} (p : S.Walk u v),
        (∀ i (hi : i < p.length),
          keep (p.getVert i)
            (N.port (p.getVert i) ⟨p.getVert (i + 1), p.adj_getVert_succ hi⟩).val = true) →
        ∃ p' : (maskGraph N hsymm).Walk u v, p'.length = p.length := by
      intro u v p
      induction p with
      | nil => intro _; exact ⟨.nil, rfl⟩
      | @cons a b c h rest ih =>
        intro hk
        have h0 : keep a (N.port a ⟨b, h⟩).val = true := by
          have hk0 := hk 0 (by simp)
          have hgen : ∀ (y : W) (hy : y = b) (h' : S.Adj a y),
              keep a (N.port a ⟨y, h'⟩).val = true → keep a (N.port a ⟨b, h⟩).val = true := by
            rintro _ rfl _ hk'; exact hk'
          exact hgen _ (SimpleGraph.Walk.getVert_zero rest) _ hk0
        obtain ⟨r', hr'⟩ := ih fun i hi ↦
          hk (i + 1) (by simp only [SimpleGraph.Walk.length_cons]; omega)
        exact ⟨.cons ⟨h, h0⟩ r', congrArg (· + 1) hr'⟩
    have hproj : ∀ {u v : W} (p : (maskGraph N hsymm).Walk u v),
        ∃ pS : S.Walk u v, pS.length = p.length ∧
          (∀ i ≤ p.length, pS.getVert i = p.getVert i) ∧
          (∀ i (hi : i < pS.length),
            keep (pS.getVert i)
              (N.port (pS.getVert i) ⟨pS.getVert (i + 1), pS.adj_getVert_succ hi⟩).val = true) := by
      intro u v p
      induction p with
      | nil => exact ⟨.nil, rfl, fun _ _ ↦ rfl, fun _ hi ↦ by simp at hi⟩
      | @cons a b c h rest ih =>
        obtain ⟨rS, hrS, hv, hk⟩ := ih
        refine ⟨.cons h.1 rS, by simp [hrS], ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => rfl
          | succ j =>
            simp only [SimpleGraph.Walk.getVert_cons_succ]
            exact hv j (by simp only [SimpleGraph.Walk.length_cons] at hi; omega)
        · intro i hi
          cases i with
          | zero =>
            have hgen : ∀ (y : W) (hy : y = b) (h' : S.Adj a y),
                keep a (N.port a ⟨b, h.1⟩).val = true → keep a (N.port a ⟨y, h'⟩).val = true := by
              rintro _ rfl _ hk'; exact hk'
            exact hgen _ (SimpleGraph.Walk.getVert_zero rS) _ h.2
          | succ j =>
            simp only [SimpleGraph.Walk.getVert_cons_succ]
            exact hk j (by simp only [SimpleGraph.Walk.length_cons] at hi; omega)
    have hno_two_A : ∀ a₁ a₂, a₁ ≠ a₂ → A a₁ = true → A a₂ = true →
        ¬ (maskGraph N hsymm).Reachable a₁ a₂ := by
      by_contra hex
      push Not at hex
      have hP : ∃ n, ∃ a₁ a₂, a₁ ≠ a₂ ∧ A a₁ = true ∧ A a₂ = true ∧
          ∃ p : (maskGraph N hsymm).Walk a₁ a₂, p.length = n := by
        obtain ⟨a₁, a₂, hne, ha₁, ha₂, ⟨p⟩⟩ := hex
        exact ⟨p.length, a₁, a₂, hne, ha₁, ha₂, p, rfl⟩
      let n := Nat.find hP
      obtain ⟨a₁, a₂, hne, ha₁, ha₂, p, hplen⟩ := Nat.find_spec hP
      have hpb_len : p.bypass.length = n :=
        le_antisymm
          (by dsimp only [n]; rw [← hplen]; exact SimpleGraph.Walk.length_bypass_le_length p)
          (Nat.find_min' hP ⟨a₁, a₂, hne, ha₁, ha₂, p.bypass, rfl⟩)
      obtain ⟨pS, hpS_len, hpS_v, hpS_keep⟩ := hproj p.bypass
      have hpS_path : pS.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        have hsupp_eq : pS.support = p.bypass.support := by
          apply List.ext_getElem
            (by rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support, hpS_len])
          intro i h1 h2
          have h1' : i < pS.length + 1 := by rwa [SimpleGraph.Walk.length_support] at h1
          have h2' : i < p.bypass.length + 1 := by rwa [SimpleGraph.Walk.length_support] at h2
          have hs1 : pS.support[i]'h1 = pS.getVert i := by
            have := SimpleGraph.Walk.getVert_eq_support_getElem? pS (by omega : i ≤ pS.length)
            rw [List.getElem?_eq_getElem h1] at this
            exact (Option.some.inj this).symm
          have hs2 : p.bypass.support[i]'h2 = p.bypass.getVert i := by
            have := SimpleGraph.Walk.getVert_eq_support_getElem? p.bypass
              (by omega : i ≤ p.bypass.length)
            rw [List.getElem?_eq_getElem h2] at this
            exact (Option.some.inj this).symm
          rw [hs1, hs2]; exact hpS_v i (by omega)
        rw [hsupp_eq]; exact p.bypass_isPath.support_nodup
      have hpS_io : InternalOutside A pS := by
        intro i hi1 hi2
        by_contra htr
        have hAi : A (pS.getVert i) = true := Bool.eq_true_of_not_eq_false htr
        have hne_a1 : a₁ ≠ pS.getVert i := by
          intro heq
          have h1 : 0 < pS.support.length := by rw [SimpleGraph.Walk.length_support]; omega
          have h2 : i < pS.support.length := by rw [SimpleGraph.Walk.length_support]; omega
          have hs0 : pS.support[0]'h1 = pS.getVert 0 := by
            have := SimpleGraph.Walk.getVert_eq_support_getElem? pS (Nat.zero_le _)
            rw [List.getElem?_eq_getElem h1] at this; exact (Option.some.inj this).symm
          have hsi : pS.support[i]'h2 = pS.getVert i := by
            have := SimpleGraph.Walk.getVert_eq_support_getElem? pS (by omega : i ≤ pS.length)
            rw [List.getElem?_eq_getElem h2] at this; exact (Option.some.inj this).symm
          have := (List.Nodup.getElem_inj_iff hpS_path.support_nodup).1
            (hs0.trans ((SimpleGraph.Walk.getVert_zero pS).trans (heq.trans hsi.symm)))
          omega
        obtain ⟨p1, _, hp1_len, _, _, _⟩ := walk_split_at p.bypass i (by omega)
        exact Nat.find_min hP (by omega : p1.length < n)
          ⟨a₁, p.bypass.getVert i, by rw [← hpS_v i (by omega)]; exact hne_a1, ha₁,
            by rw [← hpS_v i (by omega)]; exact hAi, p1, rfl⟩
      have hlen_ge : q ≤ pS.length := le_trans hqm (hsep a₁ a₂ hne ha₁ ha₂ pS)
      obtain ⟨idx, hidx, hadj_idx, hfalse⟩ :=
        hlong_seg_cut pS ha₁ ha₂ (noBacktrack_of_isPath hpS_path) hpS_io hlen_ge
      change keep (pS.getVert idx)
        (N.port (pS.getVert idx) ⟨pS.getVert (idx + 1), hadj_idx⟩).val = false at hfalse
      have htrue := hpS_keep idx hidx
      rw [htrue] at hfalse; cases hfalse
    have hnear_A : ∀ v, ∃ a, A a = true ∧ ∃ p : (maskGraph N hsymm).Walk v a, p.length < L := by
      intro v
      by_cases hav : A v = true
      · exact ⟨v, hav, .nil, by simp; omega⟩
      · obtain ⟨b0, hb0, r0, hr0⟩ := hcov v
        have hP : ∃ n, ∃ (c : W) (r : S.Walk v c),
            A c = true ∧ r.length = n ∧ r.length ≤ 2 ^ (m + 1) - 2 ∧ NoBacktrack r :=
          ⟨r0.bypass.length, b0, r0.bypass, hb0, rfl,
            le_trans (SimpleGraph.Walk.length_bypass_le_length r0) hr0,
            noBacktrack_of_isPath r0.bypass_isPath⟩
        obtain ⟨c, r, hc, hr_n, hr_le, hr_nb⟩ := Nat.find_spec hP
        have hr_io : InternalOutside A r := by
          intro i hi1 hi2
          by_contra htr
          have hAi : A (r.getVert i) = true := Bool.eq_true_of_not_eq_false htr
          obtain ⟨r', _, hr'_len, _, _, _⟩ := walk_split_at r i (by omega)
          have hlt : r'.bypass.length < Nat.find hP := by
            have := SimpleGraph.Walk.length_bypass_le_length r'; omega
          exact Nat.find_min hP hlt ⟨r.getVert i, r'.bypass, hAi, rfl, by omega,
            noBacktrack_of_isPath r'.bypass_isPath⟩
        by_cases hall : ∀ i (hi : i < r.length),
            keep (r.getVert i)
              (N.port (r.getVert i) ⟨r.getVert (i + 1), r.adj_getVert_succ hi⟩).val = true
        · obtain ⟨r', hr'⟩ := hlift r hall
          have hpow : 2 ^ (m + 1) ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right two_pos (by omega)
          exact ⟨c, hc, r', by omega⟩
        · push Not at hall
          obtain ⟨j, hj, hnotk⟩ := hall
          have hfalse : keep (r.getVert j)
              (N.port (r.getVert j) ⟨r.getVert (j + 1), r.adj_getVert_succ hj⟩).val = false :=
            Bool.eq_false_iff.2 hnotk
          obtain ⟨a, b, pseg, ha, hb, hnb_s, hio_s, _, hlt_s, hmin_s, idx, hidx, hsu, hsv⟩ :=
            hdel_to_seg (r.getVert j)
              (N.port (r.getVert j) ⟨r.getVert (j + 1), r.adj_getVert_succ hj⟩) hfalse
          have hsv' : pseg.getVert (idx + 1) = r.getVert (j + 1) := by
            simpa [Equiv.symm_apply_apply] using hsv
          have hv_on_pseg : ∃ pos, pos ≤ pseg.length ∧ pseg.getVert pos = v := by
            have hstep_back : ∀ k ≤ j, k ≤ idx ∧
                pseg.getVert (idx - k) = r.getVert (j - k) ∧
                pseg.getVert (idx - k + 1) = r.getVert (j - k + 1) := by
              intro k
              induction k with
              | zero => intro _; exact ⟨Nat.zero_le _, hsu, hsv'⟩
              | succ k ihk =>
                intro hkj
                obtain ⟨hk_le, hcur, hnxt⟩ := ihk (by omega)
                have hA_cur : A (r.getVert (j - k)) = false := hr_io (j - k) (by omega) (by omega)
                have hidx_pos : 0 < idx - k := by
                  by_contra h0
                  have heq0 : idx - k = 0 := by omega
                  rw [heq0, SimpleGraph.Walk.getVert_zero] at hcur
                  rw [← hcur, ha] at hA_cur; cases hA_cur
                have hadj_prev_p : S.Adj (pseg.getVert (idx - k)) (pseg.getVert (idx - k - 1)) := by
                  have := (pseg.adj_getVert_succ (i := idx - k - 1) (by omega)).symm
                  rwa [show idx - k - 1 + 1 = idx - k by omega] at this
                have hadj_nxt_p : S.Adj (pseg.getVert (idx - k)) (pseg.getVert (idx - k + 1)) :=
                  pseg.adj_getVert_succ (by omega)
                have hadj_prev_r : S.Adj (pseg.getVert (idx - k)) (r.getVert (j - k - 1)) := by
                  have := (r.adj_getVert_succ (i := j - k - 1) (by omega)).symm
                  rw [show j - k - 1 + 1 = j - k by omega, ← hcur] at this; exact this
                have hne_p : pseg.getVert (idx - k - 1) ≠ pseg.getVert (idx - k + 1) := by
                  have := hnb_s (idx - k - 1) (by omega)
                  rwa [show idx - k - 1 + 2 = idx - k + 1 by omega] at this
                have hne_r : r.getVert (j - k - 1) ≠ pseg.getVert (idx - k + 1) := by
                  rw [hnxt]
                  have := hr_nb (j - k - 1) (by omega)
                  rwa [show j - k - 1 + 2 = j - k + 1 by omega] at this
                have hprev_eq : pseg.getVert (idx - k - 1) = r.getVert (j - k - 1) := by
                  by_contra hne3
                  set w := pseg.getVert (idx - k)
                  let q1 := N.port w ⟨pseg.getVert (idx - k - 1), hadj_prev_p⟩
                  let q2 := N.port w ⟨pseg.getVert (idx - k + 1), hadj_nxt_p⟩
                  let q3 := N.port w ⟨r.getVert (j - k - 1), hadj_prev_r⟩
                  have h12 : q1.val ≠ q2.val := fun hv ↦
                    hne_p (congrArg Subtype.val ((N.port w).injective (Fin.ext hv)))
                  have h32 : q3.val ≠ q2.val := fun hv ↦
                    hne_r (congrArg Subtype.val ((N.port w).injective (Fin.ext hv)))
                  have h13 : q1.val ≠ q3.val := fun hv ↦
                    hne3 (congrArg Subtype.val ((N.port w).injective (Fin.ext hv)))
                  have := q1.isLt; have := q2.isLt; have := q3.isLt; have := hdeg w; omega
                refine ⟨by omega, ?_, ?_⟩
                · rw [show idx - (k + 1) = idx - k - 1 by omega,
                    show j - (k + 1) = j - k - 1 by omega]
                  exact hprev_eq
                · rw [show idx - (k + 1) + 1 = idx - k by omega,
                    show j - (k + 1) + 1 = j - k by omega]
                  exact hcur
            obtain ⟨hj_le, hv_eq, _⟩ := hstep_back j le_rfl
            rw [Nat.sub_self, SimpleGraph.Walk.getVert_zero] at hv_eq
            exact ⟨idx - j, by omega, hv_eq⟩
          obtain ⟨pos, hpos_le, hpos_v⟩ := hv_on_pseg
          have hother_kept : ∀ t (ht : t < pseg.length), t ≠ idx →
              keep (pseg.getVert t)
                (N.port (pseg.getVert t) ⟨pseg.getVert (t + 1), pseg.adj_getVert_succ ht⟩).val =
                true := by
            intro t ht hne_idx
            by_contra hnot
            have htf := Bool.eq_false_iff.2 hnot
            obtain ⟨a', b', p', ha', hb', hnb', hio', _, _, hmin', t', ht', htu, htv⟩ :=
              hdel_to_seg (pseg.getVert t)
                (N.port (pseg.getVert t) ⟨pseg.getVert (t + 1), pseg.adj_getVert_succ ht⟩) htf
            have htv' : p'.getVert (t' + 1) = pseg.getVert (t + 1) := by
              simpa [Equiv.symm_apply_apply] using htv
            obtain ⟨_, hlen_eq, hgv_eq⟩ := walk_seg_unique_of_edge N hdeg pseg p'
              ha hb hnb_s hio_s ha' hb' hnb' hio' ht ht' htu.symm htv'.symm
            have hsame_min := walkMinKey_eq_of_getVert N uid wt pseg p' hlen_eq hgv_eq
            rw [hmin_s, hmin'] at hsame_min
            have hends := edgeKeyOf_eq_iff_endpoints N huid_inj wt (Option.some.inj hsame_min)
            dsimp only at hends; simp only [Equiv.symm_apply_apply] at hends
            rw [← hsu, ← hsv'] at hends
            rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases lt_or_gt_of_ne hne_idx with hlt' | hgt'
              · exact walk_dir_distinct N hdeg pseg ha hb hnb_s hio_s t idx hlt' hidx
                  ⟨h1.symm, h2.symm⟩
              · exact walk_dir_distinct N hdeg pseg ha hb hnb_s hio_s idx t hgt' ht ⟨h1, h2⟩
            · rcases lt_or_gt_of_ne hne_idx with hlt' | hgt'
              · exact walk_no_opp_edge N hdeg pseg hnb_s t idx hlt' hidx ⟨h2.symm, h1.symm⟩
              · exact walk_no_opp_edge N hdeg pseg hnb_s idx t hgt' ht ⟨h1, h2⟩
          obtain ⟨qleft, qright, hql_len, hqr_len, hql_v, hqr_v⟩ := walk_split_at pseg pos hpos_le
          by_cases hle : pos ≤ idx
          · obtain ⟨qleft', hql'⟩ := hlift qleft fun t ht ↦ by
              have htk := hother_kept t (by omega) (by omega)
              have hgen : ∀ (x1 x2 y1 y2 : W) (hx : x1 = x2) (hy : y1 = y2)
                  (h1 : S.Adj x1 y1) (h2 : S.Adj x2 y2),
                  keep x2 (N.port x2 ⟨y2, h2⟩).val = true →
                  keep x1 (N.port x1 ⟨y1, h1⟩).val = true := by
                rintro _ _ _ _ rfl rfl _ _ hk; exact hk
              exact hgen _ _ _ _ (hql_v t (by omega)) (hql_v (t + 1) (by omega)) _ _ htk
            refine ⟨a, ha, hpos_v ▸ qleft'.reverse, ?_⟩
            have hgen : ∀ (z : W) (hz : z = v) (q' : (maskGraph N hsymm).Walk z a),
                q'.length < L → (hz ▸ q').length < L := by rintro _ rfl _ h; exact h
            exact hgen _ hpos_v qleft'.reverse
              (by rw [SimpleGraph.Walk.length_reverse, hql', hql_len]; omega)
          · obtain ⟨qright', hqr'⟩ := hlift qright fun t ht ↦ by
              have htk := hother_kept (pos + t) (by omega) (by omega)
              have hv1 : qright.getVert (t + 1) = pseg.getVert (pos + t + 1) := by
                rw [hqr_v (t + 1) (by omega), show pos + (t + 1) = pos + t + 1 by omega]
              have hgen : ∀ (x1 x2 y1 y2 : W) (hx : x1 = x2) (hy : y1 = y2)
                  (h1 : S.Adj x1 y1) (h2 : S.Adj x2 y2),
                  keep x2 (N.port x2 ⟨y2, h2⟩).val = true →
                  keep x1 (N.port x1 ⟨y1, h1⟩).val = true := by
                rintro _ _ _ _ rfl rfl _ _ hk; exact hk
              exact hgen _ _ _ _ (hqr_v t (by omega)) hv1 _ _ htk
            refine ⟨b, hb, hpos_v ▸ qright', ?_⟩
            have hgen : ∀ (z : W) (hz : z = v) (q' : (maskGraph N hsymm).Walk z b),
                q'.length < L → (hz ▸ q').length < L := by rintro _ rfl _ h; exact h
            exact hgen _ hpos_v qright' (by rw [hqr', hqr_len]; omega)
    intro u v hreach
    obtain ⟨au, hau, pu, hpu⟩ := hnear_A u
    obtain ⟨av, hav, pv, hpv⟩ := hnear_A v
    have hauv : au = av := by
      by_contra hne
      exact hno_two_A au av hne hau hav (pu.reverse.reachable.trans (hreach.trans pv.reachable))
    subst hauv
    exact ⟨pu.append pv.reverse, by
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega⟩
  -- PROOF OF (2): Weight loss bound `q * W(deleted) ≤ W(S)` via disjoint directed segments.
  have hwt_bound :
      q * (∑ u : W, ∑ p : Fin (S.degree u), if keep u p.val then 0 else wt u p.val) ≤
        ∑ u : W, ∑ p : Fin (S.degree u), wt u p.val := by
    let DirEdge := Σ u : W, Fin (S.degree u)
    let wtE : DirEdge → ℕ := fun e ↦ wt e.1 e.2.val
    let delSet : Finset DirEdge := Finset.univ.filter fun e ↦ keep e.1 e.2.val = false
    have hlhs : (∑ u : W, ∑ p : Fin (S.degree u), if keep u p.val then 0 else wt u p.val) =
        ∑ e ∈ delSet, wtE e := by
      rw [← Fintype.sum_sigma (fun e : DirEdge ↦ if keep e.1 e.2.val then 0 else wt e.1 e.2.val),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      cases keep e.1 e.2.val <;> simp [wtE]
    have hrhs : (∑ u : W, ∑ p : Fin (S.degree u), wt u p.val) = ∑ e : DirEdge, wtE e :=
      (Fintype.sum_sigma wtE).symm
    rw [hlhs, hrhs]
    let segOf : ∀ e : DirEdge, keep e.1 e.2.val = false →
        { s : Finset DirEdge // q ≤ s.card ∧ (∀ f ∈ s, wtE e ≤ wtE f) ∧
          ∃ (a b : W) (pseg : S.Walk a b),
            A a = true ∧ A b = true ∧ NoBacktrack pseg ∧ InternalOutside A pseg ∧
            walkMinKey N uid wt pseg = some (edgeKeyOf N uid wt e.1 e.2) ∧
            (∃ idx, idx < pseg.length ∧ pseg.getVert idx = e.1 ∧
              pseg.getVert (idx + 1) = ((N.port e.1).symm e.2).1) ∧
            ∀ f : DirEdge, f ∈ s ↔ ∃ i, i < pseg.length ∧
              f.1 = pseg.getVert i ∧ ((N.port f.1).symm f.2).1 = pseg.getVert (i + 1) } :=
      fun e he ↦ by
        have hspec := hdel_to_seg e.1 e.2 he
        let a := Classical.choose hspec
        let h1 := Classical.choose_spec hspec
        let b := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let pseg := Classical.choose h2
        have h3 := Classical.choose_spec h2
        have ha : A a = true := h3.1
        have hb : A b = true := h3.2.1
        have hnb : NoBacktrack pseg := h3.2.2.1
        have hio : InternalOutside A pseg := h3.2.2.2.1
        have hqlen : q ≤ pseg.length := h3.2.2.2.2.1
        have hmin : walkMinKey N uid wt pseg = some (edgeKeyOf N uid wt e.1 e.2) :=
          h3.2.2.2.2.2.2.1
        have hex_idx : ∃ idx, idx < pseg.length ∧ pseg.getVert idx = e.1 ∧
            pseg.getVert (idx + 1) = ((N.port e.1).symm e.2).1 := by
          obtain ⟨idx, hidx, heu, hev⟩ := h3.2.2.2.2.2.2.2
          exact ⟨idx, hidx, heu, hev⟩
        let g : Fin pseg.length → DirEdge := fun i ↦
          ⟨pseg.getVert i.val, N.port (pseg.getVert i.val)
            ⟨pseg.getVert (i.val + 1), pseg.adj_getVert_succ i.isLt⟩⟩
        have hg_inj : Function.Injective g := by
          intro i j hij
          have hv1 : pseg.getVert i.val = pseg.getVert j.val := congrArg Sigma.fst hij
          have hv2 : pseg.getVert (i.val + 1) = pseg.getVert (j.val + 1) := by
            have hnb_eq : ∀ e1 e2 : DirEdge, e1 = e2 →
                ((N.port e1.1).symm e1.2).1 = ((N.port e2.1).symm e2.2).1 := by
              rintro _ _ rfl; rfl
            simpa [g, Equiv.symm_apply_apply] using hnb_eq (g i) (g j) hij
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact walk_dir_distinct N hdeg pseg ha hb hnb hio i.val j.val hlt j.isLt ⟨hv1, hv2⟩
          · exact walk_dir_distinct N hdeg pseg ha hb hnb hio j.val i.val hgt i.isLt
              ⟨hv1.symm, hv2.symm⟩
        refine ⟨Finset.univ.image g, ?_, ?_, a, b, pseg, ha, hb, hnb, hio, hmin, hex_idx, ?_⟩
        · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]; exact hqlen
        · intro f hf
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hf
          obtain ⟨k', hk', hle_k, _⟩ := walkMinKey_eq_some_of_pos N uid wt pseg (by omega)
          rw [hmin] at hk'; obtain rfl := Option.some.inj hk'
          exact edgeKeyLe_wt (hle_k i.val i.isLt (pseg.adj_getVert_succ i.isLt))
        · intro f
          constructor
          · intro hf
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hf
            exact ⟨i.val, i.isLt, rfl, by simp [g, Equiv.symm_apply_apply]⟩
          · rintro ⟨i, hi, hf1, hf2⟩
            refine Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
            refine Sigma.ext hf1.symm ?_
            have hgen : ∀ (z : W) (hz : z = pseg.getVert i) (p' : Fin (S.degree z)),
                ((N.port z).symm p').1 = pseg.getVert (i + 1) →
                HEq (N.port (pseg.getVert i) ⟨pseg.getVert (i + 1), pseg.adj_getVert_succ hi⟩)
                  p' := by
              rintro _ rfl p' hp'
              apply heq_of_eq
              apply (N.port (pseg.getVert i)).symm.injective
              rw [Equiv.symm_apply_apply]
              exact Subtype.ext hp'.symm
            exact hgen f.1 hf1 f.2 hf2
    let S_seg : DirEdge → Finset DirEdge := fun e ↦
      if he : keep e.1 e.2.val = false then (segOf e he).1 else ∅
    have hdisj : Set.PairwiseDisjoint (delSet : Set DirEdge) S_seg := by
      intro e₁ he₁ e₂ he₂ hne
      rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      rw [Function.onFun, Finset.disjoint_left]
      intro f hf1 hf2
      dsimp only [S_seg] at hf1 hf2
      rw [dite_eq_left he₁.2] at hf1
      rw [dite_eq_left he₂.2] at hf2
      obtain ⟨_, _, a₁, b₁, p₁, ha₁, hb₁, hnb₁, hio₁, hmin₁, ⟨j₁, hj₁, he1u, he1v⟩, hmem₁⟩ :=
        (segOf e₁ he₁.2).2
      obtain ⟨_, _, a₂, b₂, p₂, ha₂, hb₂, hnb₂, hio₂, hmin₂, ⟨j₂, hj₂, he2u, he2v⟩, hmem₂⟩ :=
        (segOf e₂ he₂.2).2
      obtain ⟨i₁, hi₁, hf1a, hf1b⟩ := (hmem₁ f).1 hf1
      obtain ⟨i₂, hi₂, hf2a, hf2b⟩ := (hmem₂ f).1 hf2
      obtain ⟨_, hlen_eq, hgv_eq⟩ := walk_seg_unique_of_edge N hdeg p₁ p₂
        ha₁ hb₁ hnb₁ hio₁ ha₂ hb₂ hnb₂ hio₂ hi₁ hi₂ (hf1a.symm.trans hf2a) (hf1b.symm.trans hf2b)
      have hmin_eq := walkMinKey_eq_of_getVert N uid wt p₁ p₂ hlen_eq hgv_eq
      rw [hmin₁, hmin₂] at hmin_eq
      have hends := edgeKeyOf_eq_iff_endpoints N huid_inj wt (Option.some.inj hmin_eq)
      dsimp only at hends
      rcases hends with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · apply hne
        refine Sigma.ext hu ?_
        have hgen : ∀ (z : W) (hz : z = e₂.1) (p1 : Fin (S.degree z)),
            ((N.port z).symm p1).1 = ((N.port e₂.1).symm e₂.2).1 → HEq p1 e₂.2 := by
          rintro _ rfl p1 hp1
          exact heq_of_eq ((N.port e₂.1).symm.injective (Subtype.ext hp1))
        exact hgen e₁.1 hu e₁.2 hv
      · -- `e₂` is the reverse of `e₁`, and both `j₁` and `j₂` lie on `p₁`.
        have hj₂_lt : j₂ < p₁.length := hlen_eq ▸ hj₂
        have hp1_j2u : p₁.getVert j₂ = ((N.port e₁.1).symm e₁.2).1 :=
          (hgv_eq j₂ (by omega)).trans (he2u.trans hv.symm)
        have hp1_j2v : p₁.getVert (j₂ + 1) = e₁.1 :=
          (hgv_eq (j₂ + 1) (by omega)).trans (he2v.trans hu.symm)
        by_cases hjeq : j₁ = j₂
        · subst hjeq
          have hadj : S.Adj (p₁.getVert j₁) (p₁.getVert (j₁ + 1)) := p₁.adj_getVert_succ hj₁
          exact S.ne_of_adj hadj (he1u.trans hp1_j2v.symm)
        · rcases lt_or_gt_of_ne hjeq with hlt | hgt
          · exact walk_no_opp_edge N hdeg p₁ hnb₁ j₁ j₂ hlt hj₂_lt
              ⟨he1u.trans hp1_j2v.symm, he1v.trans hp1_j2u.symm⟩
          · exact walk_no_opp_edge N hdeg p₁ hnb₁ j₂ j₁ hgt hj₁
              ⟨hp1_j2u.trans he1v.symm, hp1_j2v.trans he1u.symm⟩
    calc q * ∑ e ∈ delSet, wtE e
        = ∑ e ∈ delSet, q * wtE e := Finset.mul_sum _ _ _
      _ ≤ ∑ e ∈ delSet, ∑ f ∈ S_seg e, wtE f := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          have hdel_e : keep e.1 e.2.val = false := (Finset.mem_filter.1 he).2
          dsimp only [S_seg]; rw [dite_eq_left hdel_e]
          calc q * wtE e ≤ (segOf e hdel_e).1.card * wtE e :=
                Nat.mul_le_mul_right _ (segOf e hdel_e).2.1
            _ = ∑ _f ∈ (segOf e hdel_e).1, wtE e := by simp
            _ ≤ ∑ f ∈ (segOf e hdel_e).1, wtE f :=
                Finset.sum_le_sum fun f hf ↦ (segOf e hdel_e).2.2.1 f hf
      _ = ∑ f ∈ delSet.biUnion S_seg, wtE f := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ f : DirEdge, wtE f := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  exact ⟨hsymm, hdiam, hwt_bound⟩

end Papers.arxiv_2011_10014
