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

public import Papers.arxiv_2011_10014.Deg2RoundingCore
public import Papers.arxiv_2011_10014.Deg2Ruling

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Deterministic Degree-2 Weighted Matching Rounding in `CONGEST`

Completes the three-stage deterministic degree-`≤ 2` bipartite weighted matching rounding protocol
`deg2RoundingProtocol B C q` (used for each dyadic bit-level of the deterministic maximal matching
subroutine in `MaximalMatchingDet.lean`):
1. `deg2BoundedMatching_spec`: proves that `deg2BoundedMatchingProtocol B D` computes a symmetric
   matching `M ⊆ S'` of total directed weight at least half the total directed weight of any
   bounded-diameter (`< D`) bipartite subgraph `S' = maskGraph N hsymm` of a degree-`≤ 2` graph.
2. `deg2RoundingProtocol B C q`: chains `deg2RulingProtocol` (Stage 1), `segCutProtocol` (Stage 2),
   and `deg2BoundedMatchingProtocol` (Stage 3) via `portSeqCarry`.
3. `deg2RoundingRounds_le` & `deg2Rounding_spec`: proves the explicit round complexity bound
   `deg2RoundingRounds C q ≤ 41 * q * (34 + Nat.logStar C)` and the weighted matching guarantee
   `(q - 1) * W(S) ≤ 2 * q * W(M)`.

## Main definitions

* `Papers.arxiv_2011_10014.Deg2RoundInput`: local input (`uid`, symmetric port weights `wt`).
* `Papers.arxiv_2011_10014.deg2RoundingRounds`: total `B`-bit round count of the 3-stage scheme.
* `Papers.arxiv_2011_10014.deg2RoundingProtocol`: 3-stage `B`-bit `CONGEST` matching rounding.

## Main results

* `Papers.arxiv_2011_10014.deg2BoundedMatching_spec`: factor-2 matching on bounded-diameter
  bipartite degree-`≤ 2` subgraphs.
* `Papers.arxiv_2011_10014.deg2RoundingRounds_le`: explicit round bound
  `deg2RoundingRounds C q ≤ 41 * q * (34 + Nat.logStar C)`.
* `Papers.arxiv_2011_10014.deg2Rounding_spec`: `(q - 1) * W(S) ≤ 2 * q * W(M)` for any
  bipartite degree-`≤ 2` graph.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph

private theorem xor_cancel_left {a b c : Bool} (h : xor a b = xor a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem xor_cancel_right {a b c : Bool} (h : xor a c = xor b c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem maskGraph_adj_of_port {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) {keep : W → ℕ → Bool} (hsymm : SymmEdgeMask N keep)
    (u : W) (p : Fin (S.degree u)) (hku : keep u p.val = true) :
    (maskGraph N hsymm).Adj u ((N.port u).symm p).1 :=
  ⟨((N.port u).symm p).2, by rw [(N.port u).apply_symm_apply]; exact hku⟩

private theorem sum_fin_deg_le_two {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (hdeg : ∀ w, S.degree w ≤ 2) (u : W) (f : Fin (S.degree u) → ℕ) :
    (if h0 : 0 < S.degree u then f ⟨0, h0⟩ else 0) +
    (if h1 : 1 < S.degree u then f ⟨1, h1⟩ else 0) = ∑ p : Fin (S.degree u), f p := by
  have hd := hdeg u
  rcases (show S.degree u = 0 ∨ S.degree u = 1 ∨ S.degree u = 2 by omega) with h0 | h1 | h2
  · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    symm; exact Finset.sum_eq_zero fun p _ ↦ by have := p.isLt; omega
  · rw [dite_eq_left (by omega : 0 < S.degree u), dite_eq_right (by omega), Nat.add_zero]
    have huniv : (Finset.univ : Finset (Fin (S.degree u))) = {⟨0, by omega⟩} := by
      ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.ext; have := p.isLt; omega
    rw [huniv, Finset.sum_singleton]
  · rw [dite_eq_left (by omega : 0 < S.degree u), dite_eq_left (by omega : 1 < S.degree u)]
    have huniv : (Finset.univ : Finset (Fin (S.degree u))) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have := p.isLt
      rcases (show p.val = 0 ∨ p.val = 1 by omega) with ha | hb
      · exact Or.inl (Fin.ext ha)
      · exact Or.inr (Fin.ext hb)
    rw [huniv, Finset.sum_pair (by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)]

/-! ### Stage-3 Sub-Phase B (2-Edge-Coloring & Weight Assignment) -/

private theorem deg2Match_col_phase {W : Type*} [Fintype W]
    {S : SimpleGraph W} [S.LocallyFinite] (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2)
    {B D : ℕ} (hB : 3 ≤ B) (hDB : D < 2 ^ B)
    {uid : W → ℕ} (huid_inj : Function.Injective uid) (huid_lt : ∀ w, uid w < 2 ^ B)
    (wt : W → ℕ → ℕ) {keep : W → ℕ → Bool} (hsymm : SymmEdgeMask N keep)
    (hbip : ∃ c : W → Bool, ∀ u v, (maskGraph N hsymm).Adj u v → c u ≠ c v)
    (hdiam : ∀ u v, (maskGraph N hsymm).Reachable u v →
      ∃ p : (maskGraph N hsymm).Walk u v, p.length < D) :
    let x : W → Deg2MatchInput := fun u ↦ { uid := uid u, wt := wt u, keep := keep u }
    let st := (deg2BoundedMatchingRaw B D).state N x
    let S' := maskGraph N hsymm
    (∀ (u : W) (p : Fin (S.degree u)), keep u p.val = true →
      let nb := (N.port u).symm p
      let q_p := N.port nb.1 ⟨u, nb.2.symm⟩
      (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ =
        (st (D + 1) nb.1).edgeCol ⟨q_p.val, lt_of_lt_of_le q_p.isLt (hdeg nb.1)⟩) ∧
    (∀ (u : W) (p₀ p₁ : Fin (S.degree u)),
      p₀ ≠ p₁ → keep u p₀.val = true → keep u p₁.val = true →
      (st (D + 1) u).edgeCol ⟨p₀.val, lt_of_lt_of_le p₀.isLt (hdeg u)⟩ ≠
        (st (D + 1) u).edgeCol ⟨p₁.val, lt_of_lt_of_le p₁.isLt (hdeg u)⟩) ∧
    (∀ u : W,
      (st (D + 1) u).ownFalse =
        (∑ p : Fin (S.degree u),
          if keep u p.val ∧ compDist S' uid ((N.port u).symm p).1 < compDist S' uid u ∧
              (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = false then
            wt u p.val else 0) ∧
      (st (D + 1) u).ownTrue =
        (∑ p : Fin (S.degree u),
          if keep u p.val ∧ compDist S' uid ((N.port u).symm p).1 < compDist S' uid u ∧
              (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = true then
            wt u p.val else 0)) := by
  classical
  intro x st S'
  have hkeep_eq : ∀ r u, (st r u).keep = keep u := fun r u ↦ (deg2Match_static N B D x r u).2.2
  have hwt_eq : ∀ r u, (st r u).wt = wt u := fun r u ↦ (deg2Match_static N B D x r u).2.1
  have hbfs : ∀ u : W,
      (st D u).rootUid = uid (compRoot S' uid u) ∧
      (st D u).dist = compDist S' uid u ∧
      (compDist S' uid u = 0 → (st D u).parentPort = none) ∧
      (0 < compDist S' uid u →
        ∃ (i : Fin 2) (hi : i.val < S.degree u),
          (st D u).parentPort = some i ∧ keep u i.val = true ∧
          let nb := (N.port u).symm ⟨i.val, hi⟩
          let q_p := N.port nb.1 ⟨u, nb.2.symm⟩
          compDist S' uid nb.1 + 1 = compDist S' uid u ∧
          (st D u).branch =
            (if compDist S' uid nb.1 = 0 then q_p.val == 1 else (st D nb.1).branch)) :=
    deg2Match_bfs_phase N hdeg hB hDB huid_inj huid_lt wt hsymm hdiam
  have hbranch_walk : ∀ d (u : W), compDist S' uid u = d → 1 ≤ d →
      ∃ (p : S'.Walk (compRoot S' uid u) u), p.length = d ∧
        ∃ h1 : S.Adj (compRoot S' uid u) (p.getVert 1),
          (st D u).branch = ((N.port (compRoot S' uid u) ⟨p.getVert 1, h1⟩).val == 1) := by
    intro d
    induction d with
    | zero => intro _ _ h1; omega
    | succ d ih =>
      intro u hdu _
      obtain ⟨i, hi, _, hku, hdn, hbr⟩ := (hbfs u).2.2.2 (by omega)
      set nb := (N.port u).symm ⟨i.val, hi⟩
      set q_p := N.port nb.1 ⟨u, nb.2.symm⟩
      have hadj : S'.Adj nb.1 u := ⟨nb.2.symm, hsymm u ⟨i.val, hi⟩ hku⟩
      have hreq : compRoot S' uid nb.1 = compRoot S' uid u :=
        compRoot_eq_of_reachable S' huid_inj hadj.reachable
      cases d with
      | zero =>
        have hnb0 : compDist S' uid nb.1 = 0 := by omega
        have hnb_root : nb.1 = compRoot S' uid u :=
          ((compDist_eq_zero_iff S' uid nb.1).1 hnb0).trans hreq
        have hgen : ∀ (r : W) (hr : r = nb.1) (h' : S'.Adj r u),
            ∃ (p : S'.Walk r u), p.length = 1 ∧
              ∃ h1 : S.Adj r (p.getVert 1),
                (if compDist S' uid nb.1 = 0 then q_p.val == 1 else (st D nb.1).branch) =
                  ((N.port r ⟨p.getVert 1, h1⟩).val == 1) := by
          rintro _ rfl h'
          refine ⟨.cons h' .nil, rfl, h'.1, ?_⟩
          rw [ite_eq_left hnb0]; rfl
        rw [hbr]; exact hgen (compRoot S' uid u) hnb_root.symm (hnb_root ▸ hadj)
      | succ d' =>
        have hnb_d : compDist S' uid nb.1 = d' + 1 := by omega
        obtain ⟨p0, hp0_len, h1, hbr_nb⟩ := ih nb.1 hnb_d (by omega)
        have hgen : ∀ (r : W) (hr : r = compRoot S' uid nb.1) (q : S'.Walk r nb.1),
            q.length = d' + 1 →
            (∃ h1' : S.Adj r (q.getVert 1),
              (st D nb.1).branch = ((N.port r ⟨q.getVert 1, h1'⟩).val == 1)) →
            ∃ (p : S'.Walk r u), p.length = d' + 1 + 1 ∧
              ∃ h1'' : S.Adj r (p.getVert 1),
                (if compDist S' uid nb.1 = 0 then q_p.val == 1 else (st D nb.1).branch) =
                  ((N.port r ⟨p.getVert 1, h1''⟩).val == 1) := by
          rintro _ rfl q hq ⟨h1', hbr'⟩
          have hv1 : (q.append (.cons hadj .nil)).getVert 1 = q.getVert 1 := by
            have haux : ∀ {a b c : W} (q' : S'.Walk a b) (h : S'.Adj b c), 1 ≤ q'.length →
                (q'.append (.cons h .nil)).getVert 1 = q'.getVert 1 := by
              rintro a b c (_ | ⟨_, _⟩) h hl
              · simp at hl
              · simp [SimpleGraph.Walk.getVert_cons_succ]
            exact haux q hadj (by omega)
          refine ⟨q.append (.cons hadj .nil), by simp [hq], ?_, ?_⟩
          · exact hv1.symm ▸ h1'
          · rw [ite_eq_right (by omega : compDist S' uid nb.1 ≠ 0), hbr']
            have hcongr : ∀ (z : W) (hz : z = q.getVert 1) (hz' : S.Adj (compRoot S' uid nb.1) z),
                ((N.port (compRoot S' uid nb.1) ⟨q.getVert 1, h1'⟩).val == 1) =
                  ((N.port (compRoot S' uid nb.1) ⟨z, hz'⟩).val == 1) := by
              rintro _ rfl _; rfl
            exact hcongr _ hv1 _
        have htr : ∀ (r : W) (hr : compRoot S' uid nb.1 = r)
            (q : S'.Walk (compRoot S' uid nb.1) nb.1),
            q.length = d' + 1 →
            (∃ h1' : S.Adj (compRoot S' uid nb.1) (q.getVert 1),
              (st D nb.1).branch = ((N.port (compRoot S' uid nb.1) ⟨q.getVert 1, h1'⟩).val == 1)) →
            ∃ q' : S'.Walk r nb.1, q'.length = d' + 1 ∧
              ∃ h1' : S.Adj r (q'.getVert 1),
                (st D nb.1).branch = ((N.port r ⟨q'.getVert 1, h1'⟩).val == 1) := by
          rintro _ rfl q hq h; exact ⟨q, hq, h⟩
        obtain ⟨q', hq', h1'⟩ := htr (compRoot S' uid u) hreq p0 hp0_len ⟨h1, hbr_nb⟩
        rw [hbr]
        exact hgen (compRoot S' uid u) hreq.symm q' hq' h1'
  have hcol_decode : ∀ u (p : Fin (S.degree u)), keep u p.val = true →
      let nb := (N.port u).symm p
      let q_p := N.port nb.1 ⟨u, nb.2.symm⟩
      decodeMatchMsg B (deg2MatchRawSend B D D (S.degree nb.1) (st D nb.1) q_p) =
        .colMsg (compDist S' uid nb.1) (st D nb.1).branch (q_p.val == 1) := by
    intro u p hku nb q_p
    have hkw : keep nb.1 q_p.val = true := hsymm u p hku
    have hd_lt : compDist S' uid nb.1 < 2 ^ B :=
      lt_trans (compDist_lt_of_diam S' uid hdiam nb.1) hDB
    rw [deg2MatchRawSend_eq, hkeep_eq D nb.1, ite_eq_left hkw, ite_eq_right (Nat.lt_irrefl D),
      ite_eq_left rfl, (hbfs nb.1).2.1, decodeMatchMsg_col hB hd_lt]
  have hcol_step : ∀ u (p : Fin (S.degree u)), keep u p.val = true →
      let i : Fin 2 := ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩
      let nb := (N.port u).symm p
      let q_p := N.port nb.1 ⟨u, nb.2.symm⟩
      (st (D + 1) u).edgeCol i =
        computeEdgeCol (compDist S' uid u) (st D u).branch (p.val == 1)
          (compDist S' uid nb.1) (st D nb.1).branch (q_p.val == 1) := by
    intro u p hku i nb q_p
    dsimp only [st]
    rw [PortProtocol.state_succ]
    have hrec : ∀ (s : Deg2MatchState) (f : Fin (S.degree u) → Fin (2 ^ (4 * B))),
        s.keep = keep u →
        ((deg2BoundedMatchingRaw B D).recv D (S.degree u) s f).edgeCol i =
          match (if h : i.val < S.degree u then
            if keep u i.val then
              match decodeMatchMsg B (f ⟨i.val, h⟩) with
              | .colMsg d b pb => some (d, b, pb) | _ => none
            else none
          else none) with
          | none => false
          | some (dn, bn, pn) =>
            computeEdgeCol s.dist s.branch (i.val == 1) dn bn pn := by
      intro s f hk
      rw [deg2BoundedMatchingRaw_recv_col, colUpdate_eq, hk]; rfl
    rw [hrec _ _ (hkeep_eq D u), dite_eq_left p.isLt, ite_eq_left hku]
    have heta : (⟨i.val, p.isLt⟩ : Fin (S.degree u)) = p := Fin.ext rfl
    change (match (match decodeMatchMsg B (deg2MatchRawSend B D D
        (S.degree ((N.port u).symm ⟨i.val, p.isLt⟩).1)
        (st D ((N.port u).symm ⟨i.val, p.isLt⟩).1)
        (N.port ((N.port u).symm ⟨i.val, p.isLt⟩).1
          ⟨u, ((N.port u).symm ⟨i.val, p.isLt⟩).2.symm⟩)) with
      | .colMsg d b pb => some (d, b, pb) | _ => none) with
      | none => false
      | some (dn, bn, pn) =>
        computeEdgeCol (st D u).dist (st D u).branch (i.val == 1) dn bn pn) = _
    rw [heta, hcol_decode u p hku, (hbfs u).2.1]
  have hcol_symm : ∀ (u : W) (p : Fin (S.degree u)), keep u p.val = true →
      let nb := (N.port u).symm p
      let q_p := N.port nb.1 ⟨u, nb.2.symm⟩
      (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ =
        (st (D + 1) nb.1).edgeCol ⟨q_p.val, lt_of_lt_of_le q_p.isLt (hdeg nb.1)⟩ := by
    intro u p hku nb q_p
    have hkw : keep nb.1 q_p.val = true := hsymm u p hku
    have hadj : S'.Adj u nb.1 := maskGraph_adj_of_port N hsymm u p hku
    have hd_ne : compDist S' uid u ≠ compDist S' uid nb.1 := by
      rcases compDist_adj_cases S' huid_inj hbip hadj with h | h <;> omega
    rw [hcol_step u p hku, hcol_step nb.1 q_p hkw]
    have hback : (N.port nb.1).symm q_p = ⟨u, nb.2.symm⟩ := (N.port nb.1).symm_apply_apply _
    have hgen : ∀ (z : S.neighborSet nb.1), z = ⟨u, nb.2.symm⟩ →
        computeEdgeCol (compDist S' uid nb.1) (st D nb.1).branch (q_p.val == 1)
          (compDist S' uid z.1) (st D z.1).branch ((N.port z.1 ⟨nb.1, z.2.symm⟩).val == 1) =
        computeEdgeCol (compDist S' uid nb.1) (st D nb.1).branch (q_p.val == 1)
          (compDist S' uid u) (st D u).branch (p.val == 1) := by
      rintro _ rfl; rw [(N.port u).apply_symm_apply p]
    rw [hgen _ hback]
    exact computeEdgeCol_symm hd_ne _ _ _ _
  have hcol_proper : ∀ (u : W) (p₀ p₁ : Fin (S.degree u)),
      p₀ ≠ p₁ → keep u p₀.val = true → keep u p₁.val = true →
      (st (D + 1) u).edgeCol ⟨p₀.val, lt_of_lt_of_le p₀.isLt (hdeg u)⟩ ≠
        (st (D + 1) u).edgeCol ⟨p₁.val, lt_of_lt_of_le p₁.isLt (hdeg u)⟩ := by
    intro u p₀ p₁ hne hk₀ hk₁
    set v₀ := (N.port u).symm p₀
    set v₁ := (N.port u).symm p₁
    have hv_ne : v₀.1 ≠ v₁.1 := fun heq ↦
      hne ((N.port u).symm.injective (Subtype.ext heq))
    have hadj₀ : S'.Adj u v₀.1 := maskGraph_adj_of_port N hsymm u p₀ hk₀
    have hadj₁ : S'.Adj u v₁.1 := maskGraph_adj_of_port N hsymm u p₁ hk₁
    rw [hcol_step u p₀ hk₀, hcol_step u p₁ hk₁]
    rcases compDist_adj_cases S' huid_inj hbip hadj₀ with h0 | h0 <;>
    rcases compDist_adj_cases S' huid_inj hbip hadj₁ with h1 | h1
    · have hu0 : compDist S' uid u = 0 := by
        by_contra hpos
        obtain ⟨ip, hip, _, _, hdnp, _⟩ := (hbfs u).2.2.2 (by omega)
        have hp_ne0 : (⟨ip.val, hip⟩ : Fin (S.degree u)) ≠ p₀ := fun heq ↦ by
          have : ((N.port u).symm ⟨ip.val, hip⟩).1 = v₀.1 :=
            congrArg (fun q ↦ ((N.port u).symm q).1) heq
          rw [this] at hdnp; omega
        have hp_ne1 : (⟨ip.val, hip⟩ : Fin (S.degree u)) ≠ p₁ := fun heq ↦ by
          have : ((N.port u).symm ⟨ip.val, hip⟩).1 = v₁.1 :=
            congrArg (fun q ↦ ((N.port u).symm q).1) heq
          rw [this] at hdnp; omega
        have h1' := p₀.isLt; have h2' := p₁.isLt; have h3' := hdeg u
        have hne01 : p₀.val ≠ p₁.val := Fin.val_ne_of_ne hne
        have hnep0 : ip.val ≠ p₀.val := fun hv ↦ hp_ne0 (Fin.ext hv)
        have hnep1 : ip.val ≠ p₁.val := fun hv ↦ hp_ne1 (Fin.ext hv)
        omega
      rw [computeEdgeCol_eq, computeEdgeCol_eq,
        ite_eq_left (by omega : compDist S' uid u < compDist S' uid v₀.1),
        ite_eq_left (by omega : compDist S' uid u < compDist S' uid v₁.1),
        ite_eq_left hu0, ite_eq_left hu0]
      have h1' := p₀.isLt; have h2' := p₁.isLt; have h3' := hdeg u
      have hne01 : p₀.val ≠ p₁.val := Fin.val_ne_of_ne hne
      have hp01 : (p₀.val == 1) ≠ (p₁.val == 1) := by
        have : (p₀.val = 0 ∧ p₁.val = 1) ∨ (p₀.val = 1 ∧ p₁.val = 0) := by omega
        rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
      exact fun heq ↦ hp01 (xor_cancel_left heq)
    · obtain ⟨ip, hip, _, _, hdnp, hbr_u⟩ := (hbfs u).2.2.2 (by omega)
      have hip_eq : (⟨ip.val, hip⟩ : Fin (S.degree u)) = p₁ := by
        by_contra hne1
        have hip_ne0 : (⟨ip.val, hip⟩ : Fin (S.degree u)) ≠ p₀ := fun heq ↦ by
          have : ((N.port u).symm ⟨ip.val, hip⟩).1 = v₀.1 :=
            congrArg (fun q ↦ ((N.port u).symm q).1) heq
          rw [this] at hdnp; omega
        have h1' := p₀.isLt; have h2' := p₁.isLt; have h3' := hdeg u
        have hne01 : p₀.val ≠ p₁.val := Fin.val_ne_of_ne hne
        have hnep0 : ip.val ≠ p₀.val := fun hv ↦ hip_ne0 (Fin.ext hv)
        have hnep1 : ip.val ≠ p₁.val := fun hv ↦ hne1 (Fin.ext hv)
        omega
      have hbr_v1 : (st D u).branch =
          if compDist S' uid v₁.1 = 0 then (N.port v₁.1 ⟨u, v₁.2.symm⟩).val == 1
          else (st D v₁.1).branch := by
        have hgen : ∀ (q : Fin (S.degree u)), q = p₁ →
            (if compDist S' uid ((N.port u).symm q).1 = 0 then
              (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val == 1
            else (st D ((N.port u).symm q).1).branch) =
            (if compDist S' uid v₁.1 = 0 then (N.port v₁.1 ⟨u, v₁.2.symm⟩).val == 1
            else (st D v₁.1).branch) := by rintro _ rfl; rfl
        exact hbr_u.trans (hgen _ hip_eq)
      rw [computeEdgeCol_eq, computeEdgeCol_eq,
        ite_eq_left (by omega : compDist S' uid u < compDist S' uid v₀.1),
        ite_eq_right (by omega : ¬ compDist S' uid u < compDist S' uid v₁.1),
        ite_eq_right (by omega : compDist S' uid u ≠ 0), hbr_v1]
      have hpar : decide (compDist S' uid u % 2 = 1) ≠ decide (compDist S' uid v₁.1 % 2 = 1) := by
        rw [← h1]
        rcases Nat.even_or_odd (compDist S' uid v₁.1) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have a : (compDist S' uid v₁.1 + 1) % 2 = 1 := by omega
          have b : compDist S' uid v₁.1 % 2 = 0 := by omega
          simp [a, b]
        · have a : (compDist S' uid v₁.1 + 1) % 2 = 0 := by omega
          have b : compDist S' uid v₁.1 % 2 = 1 := by omega
          simp [a, b]
      exact fun heq ↦ hpar (xor_cancel_right heq)
    · obtain ⟨ip, hip, _, _, hdnp, hbr_u⟩ := (hbfs u).2.2.2 (by omega)
      have hip_eq : (⟨ip.val, hip⟩ : Fin (S.degree u)) = p₀ := by
        by_contra hne0
        have hip_ne1 : (⟨ip.val, hip⟩ : Fin (S.degree u)) ≠ p₁ := fun heq ↦ by
          have : ((N.port u).symm ⟨ip.val, hip⟩).1 = v₁.1 :=
            congrArg (fun q ↦ ((N.port u).symm q).1) heq
          rw [this] at hdnp; omega
        have h1' := p₀.isLt; have h2' := p₁.isLt; have h3' := hdeg u
        have hne01 : p₀.val ≠ p₁.val := Fin.val_ne_of_ne hne
        have hnep0 : ip.val ≠ p₀.val := fun hv ↦ hne0 (Fin.ext hv)
        have hnep1 : ip.val ≠ p₁.val := fun hv ↦ hip_ne1 (Fin.ext hv)
        omega
      have hbr_v0 : (st D u).branch =
          if compDist S' uid v₀.1 = 0 then (N.port v₀.1 ⟨u, v₀.2.symm⟩).val == 1
          else (st D v₀.1).branch := by
        have hgen : ∀ (q : Fin (S.degree u)), q = p₀ →
            (if compDist S' uid ((N.port u).symm q).1 = 0 then
              (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val == 1
            else (st D ((N.port u).symm q).1).branch) =
            (if compDist S' uid v₀.1 = 0 then (N.port v₀.1 ⟨u, v₀.2.symm⟩).val == 1
            else (st D v₀.1).branch) := by rintro _ rfl; rfl
        exact hbr_u.trans (hgen _ hip_eq)
      rw [computeEdgeCol_eq, computeEdgeCol_eq,
        ite_eq_right (by omega : ¬ compDist S' uid u < compDist S' uid v₀.1),
        ite_eq_left (by omega : compDist S' uid u < compDist S' uid v₁.1),
        ite_eq_right (by omega : compDist S' uid u ≠ 0), hbr_v0]
      have hpar : decide (compDist S' uid v₀.1 % 2 = 1) ≠ decide (compDist S' uid u % 2 = 1) := by
        rw [← h0]
        rcases Nat.even_or_odd (compDist S' uid v₀.1) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have a : (compDist S' uid v₀.1 + 1) % 2 = 1 := by omega
          have b : compDist S' uid v₀.1 % 2 = 0 := by omega
          simp [a, b]
        · have a : (compDist S' uid v₀.1 + 1) % 2 = 0 := by omega
          have b : compDist S' uid v₀.1 % 2 = 1 := by omega
          simp [a, b]
      exact fun heq ↦ hpar (xor_cancel_right heq)
    · have hreq₀ : compRoot S' uid v₀.1 = compRoot S' uid u :=
        compRoot_eq_of_reachable S' huid_inj hadj₀.reachable.symm
      have hreq₁ : compRoot S' uid v₁.1 = compRoot S' uid u :=
        compRoot_eq_of_reachable S' huid_inj hadj₁.reachable.symm
      have hpos_v : 1 ≤ compDist S' uid v₀.1 := by
        by_contra h0v
        have h00 : compDist S' uid v₀.1 = 0 := by omega
        have h01 : compDist S' uid v₁.1 = 0 := by omega
        have e0 := ((compDist_eq_zero_iff S' uid v₀.1).1 h00).trans hreq₀
        have e1 := ((compDist_eq_zero_iff S' uid v₁.1).1 h01).trans hreq₁
        exact hv_ne (e0.trans e1.symm)
      have hbr_ne : (st D v₀.1).branch ≠ (st D v₁.1).branch := by
        intro hbeq
        obtain ⟨pw₀, hpw₀_len, h1₀, hbr₀⟩ := hbranch_walk (compDist S' uid v₀.1) v₀.1 rfl hpos_v
        obtain ⟨pw₁, hpw₁_len, h1₁, hbr₁⟩ :=
          hbranch_walk (compDist S' uid v₁.1) v₁.1 rfl (by omega)
        set r := compRoot S' uid u
        have htrans : ∀ (a : W) (ha : a = r) (w : W) (q : S'.Walk a w) (h1 : S.Adj a (q.getVert 1)),
            ∃ q' : S'.Walk r w, q'.length = q.length ∧
              ∃ h1' : S.Adj r (q'.getVert 1),
                ((N.port a ⟨q.getVert 1, h1⟩).val == 1) =
                  ((N.port r ⟨q'.getVert 1, h1'⟩).val == 1) := by
          rintro _ rfl _ q h1; exact ⟨q, rfl, h1, rfl⟩
        obtain ⟨q₀, hq₀_len, h1₀', heq₀⟩ := htrans _ hreq₀ v₀.1 pw₀ h1₀
        obtain ⟨q₁, hq₁_len, h1₁', heq₁⟩ := htrans _ hreq₁ v₁.1 pw₁ h1₁
        have hbit_eq : ((N.port r ⟨q₀.getVert 1, h1₀'⟩).val == 1) =
            ((N.port r ⟨q₁.getVert 1, h1₁'⟩).val == 1) :=
          heq₀.symm.trans (hbr₀.symm.trans (hbeq.trans (hbr₁.trans heq₁)))
        have hport_eq : N.port r ⟨q₀.getVert 1, h1₀'⟩ = N.port r ⟨q₁.getVert 1, h1₁'⟩ := by
          apply Fin.ext
          have a := (N.port r ⟨q₀.getVert 1, h1₀'⟩).isLt
          have b := (N.port r ⟨q₁.getVert 1, h1₁'⟩).isLt
          have c := hdeg r
          by_contra hne_val
          have : ((N.port r ⟨q₀.getVert 1, h1₀'⟩).val = 0 ∧
              (N.port r ⟨q₁.getVert 1, h1₁'⟩).val = 1) ∨
              ((N.port r ⟨q₀.getVert 1, h1₀'⟩).val = 1 ∧
              (N.port r ⟨q₁.getVert 1, h1₁'⟩).val = 0) := by omega
          rcases this with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> simp [x1, x2] at hbit_eq
        have hfirst : q₀.getVert 1 = q₁.getVert 1 :=
          congrArg Subtype.val ((N.port r).injective hport_eq)
        exact hv_ne (deg2_shortest_walks_same_first_eq N hdeg hsymm hreq₀ hreq₁ q₀ q₁
          (hq₀_len.trans hpw₀_len) (hq₁_len.trans hpw₁_len) (by omega) (by omega) hfirst)
      rw [computeEdgeCol_eq, computeEdgeCol_eq,
        ite_eq_right (by omega : ¬ compDist S' uid u < compDist S' uid v₀.1),
        ite_eq_right (by omega : ¬ compDist S' uid u < compDist S' uid v₁.1),
        ite_eq_right (by omega : compDist S' uid v₀.1 ≠ 0),
        ite_eq_right (by omega : compDist S' uid v₁.1 ≠ 0),
        show compDist S' uid v₀.1 = compDist S' uid v₁.1 by omega]
      exact fun heq ↦ hbr_ne (xor_cancel_left heq)
  have hown_eq : ∀ u : W,
      (st (D + 1) u).ownFalse =
        (∑ p : Fin (S.degree u),
          if keep u p.val ∧ compDist S' uid ((N.port u).symm p).1 < compDist S' uid u ∧
              (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = false then
            wt u p.val else 0) ∧
      (st (D + 1) u).ownTrue =
        (∑ p : Fin (S.degree u),
          if keep u p.val ∧ compDist S' uid ((N.port u).symm p).1 < compDist S' uid u ∧
              (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = true then
            wt u p.val else 0) := by
    intro u
    have hterm : ∀ (target : Bool) (i : Fin 2),
        (match (if h : i.val < S.degree u then
            if keep u i.val then
              let w := (N.port u).symm ⟨i.val, h⟩
              let q := N.port w.1 ⟨u, w.2.symm⟩
              match decodeMatchMsg B (deg2MatchRawSend B D D (S.degree w.1) (st D w.1) q) with
              | .colMsg d b pb => some (d, b, pb) | _ => none
            else none
          else none) with
        | none => 0
        | some (dn, bn, pn) =>
          if dn < (st D u).dist ∧
              computeEdgeCol (st D u).dist (st D u).branch (i.val == 1) dn bn pn = target then
            wt u i.val
          else 0) =
        if h : i.val < S.degree u then
          if keep u i.val ∧ compDist S' uid ((N.port u).symm ⟨i.val, h⟩).1 < compDist S' uid u ∧
              (st (D + 1) u).edgeCol i = target then
            wt u i.val
          else 0
        else 0 := by
      intro target i
      by_cases hi : i.val < S.degree u
      · rw [dite_eq_left hi, dite_eq_left hi]
        by_cases hk : keep u i.val = true
        · rw [ite_eq_left hk]
          dsimp only
          rw [hcol_decode u ⟨i.val, hi⟩ hk]
          dsimp only
          rw [(hbfs u).2.1, ← hcol_step u ⟨i.val, hi⟩ hk]
          simp [hk]
        · rw [ite_eq_right hk]; simp [hk]
      · rw [dite_eq_right hi, dite_eq_right hi]
    have hrec_own : ∀ (target : Bool),
        (if target then (st (D + 1) u).ownTrue else (st (D + 1) u).ownFalse) =
        ∑ p : Fin (S.degree u),
          if keep u p.val ∧ compDist S' uid ((N.port u).symm p).1 < compDist S' uid u ∧
              (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = target then
            wt u p.val else 0 := by
      intro target
      have hraw : (if target then (st (D + 1) u).ownTrue else (st (D + 1) u).ownFalse) =
          (match (if h : (0 : ℕ) < S.degree u then
              if keep u 0 then
                let w := (N.port u).symm ⟨0, h⟩
                let q := N.port w.1 ⟨u, w.2.symm⟩
                match decodeMatchMsg B (deg2MatchRawSend B D D (S.degree w.1) (st D w.1) q) with
                | .colMsg d b pb => some (d, b, pb) | _ => none
              else none
            else none) with
          | none => 0
          | some (dn, bn, pn) =>
            if dn < (st D u).dist ∧
                computeEdgeCol (st D u).dist (st D u).branch ((0 : ℕ) == 1) dn bn pn = target then
              wt u 0
            else 0) +
          (match (if h : (1 : ℕ) < S.degree u then
              if keep u 1 then
                let w := (N.port u).symm ⟨1, h⟩
                let q := N.port w.1 ⟨u, w.2.symm⟩
                match decodeMatchMsg B (deg2MatchRawSend B D D (S.degree w.1) (st D w.1) q) with
                | .colMsg d b pb => some (d, b, pb) | _ => none
              else none
            else none) with
          | none => 0
          | some (dn, bn, pn) =>
            if dn < (st D u).dist ∧
                computeEdgeCol (st D u).dist (st D u).branch ((1 : ℕ) == 1) dn bn pn = target then
              wt u 1
            else 0) := by
        dsimp only [st]
        rw [PortProtocol.state_succ]
        have hstep : ∀ (s : Deg2MatchState) (f : Fin (S.degree u) → Fin (2 ^ (4 * B))),
            s.keep = keep u → s.wt = wt u →
            (if target then ((deg2BoundedMatchingRaw B D).recv D (S.degree u) s f).ownTrue
             else ((deg2BoundedMatchingRaw B D).recv D (S.degree u) s f).ownFalse) =
            (match (if h : (0 : ℕ) < S.degree u then
                if keep u 0 then
                  match decodeMatchMsg B (f ⟨0, h⟩) with
                  | .colMsg d b pb => some (d, b, pb) | _ => none
                else none
              else none) with
            | none => 0
            | some (dn, bn, pn) =>
              if dn < s.dist ∧
                  computeEdgeCol s.dist s.branch ((0 : ℕ) == 1) dn bn pn = target then
                wt u 0
              else 0) +
            (match (if h : (1 : ℕ) < S.degree u then
                if keep u 1 then
                  match decodeMatchMsg B (f ⟨1, h⟩) with
                  | .colMsg d b pb => some (d, b, pb) | _ => none
                else none
              else none) with
            | none => 0
            | some (dn, bn, pn) =>
              if dn < s.dist ∧
                  computeEdgeCol s.dist s.branch ((1 : ℕ) == 1) dn bn pn = target then
                wt u 1
              else 0) := by
          intro s f hk hw
          rw [deg2BoundedMatchingRaw_recv_col, colUpdate_eq, hk, hw]
          cases target <;> rfl
        exact hstep _ _ (hkeep_eq D u) (hwt_eq D u)
      rw [hraw, hterm target ⟨0, by omega⟩, hterm target ⟨1, by omega⟩]
      exact sum_fin_deg_le_two hdeg u (fun p ↦
        if keep u p.val ∧ compDist S' uid ((N.port u).symm p).1 < compDist S' uid u ∧
            (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = target then
          wt u p.val else 0)
    exact ⟨hrec_own false, hrec_own true⟩
  exact ⟨hcol_symm, hcol_proper, hown_eq⟩

/-! ### Stage-3 Sub-Phases C & D (Tree Sum & Winning-Color Broadcast) -/

private def iterParent {W : Type*} (f : W → Option W) : ℕ → W → Option W
  | 0, v => some v
  | j + 1, v => (iterParent f j v).bind f

private theorem deg2Match_tree_bcast_phase {W : Type*} [Fintype W]
    {S : SimpleGraph W} [S.LocallyFinite] (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2)
    {B D : ℕ} (hB : 3 ≤ B) (hD_pos : 1 ≤ D) (hDB : D < 2 ^ B)
    {uid : W → ℕ} (huid_inj : Function.Injective uid) (huid_lt : ∀ w, uid w < 2 ^ B)
    (wt : W → ℕ → ℕ) {keep : W → ℕ → Bool} (hsymm : SymmEdgeMask N keep)
    (hdiam : ∀ u v, (maskGraph N hsymm).Reachable u v →
      ∃ p : (maskGraph N hsymm).Walk u v, p.length < D)
    (hown_total_lt :
      let x : W → Deg2MatchInput := fun u ↦ { uid := uid u, wt := wt u, keep := keep u }
      let st := (deg2BoundedMatchingRaw B D).state N x
      (∑ u : W, (st (D + 1) u).ownFalse) < 2 ^ B ∧
      (∑ u : W, (st (D + 1) u).ownTrue) < 2 ^ B)
    (compOf : W → Finset W)
    (hcompOf : ∀ r v, v ∈ compOf r ↔ compRoot (maskGraph N hsymm) uid v = r) :
    let x : W → Deg2MatchInput := fun u ↦ { uid := uid u, wt := wt u, keep := keep u }
    let st := (deg2BoundedMatchingRaw B D).state N x
    let S' := maskGraph N hsymm
    ∀ u : W,
      (st (3 * D + 1) u).bestCol =
        decide ((∑ v ∈ compOf (compRoot S' uid u), (st (D + 1) v).ownFalse) ≤
          ∑ v ∈ compOf (compRoot S' uid u), (st (D + 1) v).ownTrue) := by
  classical
  intro x st S'
  have hkeep_eq : ∀ r u, (st r u).keep = keep u := fun r u ↦ (deg2Match_static N B D x r u).2.2
  have hbfs : ∀ u : W,
      (st D u).rootUid = uid (compRoot S' uid u) ∧
      (st D u).dist = compDist S' uid u ∧
      (compDist S' uid u = 0 → (st D u).parentPort = none) ∧
      (0 < compDist S' uid u →
        ∃ (i : Fin 2) (hi : i.val < S.degree u),
          (st D u).parentPort = some i ∧ keep u i.val = true ∧
          let nb := (N.port u).symm ⟨i.val, hi⟩
          let q_p := N.port nb.1 ⟨u, nb.2.symm⟩
          compDist S' uid nb.1 + 1 = compDist S' uid u ∧
          (st D u).branch =
            (if compDist S' uid nb.1 = 0 then q_p.val == 1 else (st D nb.1).branch)) :=
    deg2Match_bfs_phase N hdeg hB hDB huid_inj huid_lt wt hsymm hdiam
  let parentOf (v : W) : Option W :=
    match (st D v).parentPort with
    | none => none
    | some i => if h : i.val < S.degree v then some ((N.port v).symm ⟨i.val, h⟩).1 else none
  have hpar_spec : ∀ v u, parentOf v = some u →
      compDist S' uid u + 1 = compDist S' uid v ∧ S'.Adj u v ∧
      ∃ (p : Fin (S.degree u)), keep u p.val = true ∧ ((N.port u).symm p).1 = v ∧
        ∀ h : S.Adj v u, (st D v).parentPort =
          some ⟨(N.port v ⟨u, h⟩).val, lt_of_lt_of_le (N.port v ⟨u, h⟩).isLt (hdeg v)⟩ := by
    intro v u hp
    by_cases hv0 : compDist S' uid v = 0
    · dsimp only [parentOf] at hp; rw [(hbfs v).2.2.1 hv0] at hp; cases hp
    · obtain ⟨i, hi, hip, hkv, hdn, _⟩ := (hbfs v).2.2.2 (by omega)
      dsimp only [parentOf] at hp; rw [hip] at hp; dsimp only at hp; rw [dite_eq_left hi] at hp
      obtain rfl := Option.some.inj hp
      set nb := (N.port v).symm ⟨i.val, hi⟩
      set pu := N.port nb.1 ⟨v, nb.2.symm⟩
      have hku : keep nb.1 pu.val = true := hsymm v ⟨i.val, hi⟩ hkv
      have hadj : S'.Adj nb.1 v := ⟨nb.2.symm, hku⟩
      refine ⟨hdn, hadj, pu, hku, by simp [pu, Equiv.symm_apply_apply], fun h ↦ ?_⟩
      rw [hip]; congr 1; apply Fin.ext
      have : N.port v ⟨nb.1, h⟩ = ⟨i.val, hi⟩ := (N.port v).apply_symm_apply _
      exact (congrArg Fin.val this).symm
  have hpar_child_iff : ∀ u (p : Fin (S.degree u)), keep u p.val = true →
      let w := (N.port u).symm p
      let q := N.port w.1 ⟨u, w.2.symm⟩
      (match (st D w.1).parentPort with | some i => i.val == q.val | none => false) = true ↔
        parentOf w.1 = some u := by
    intro u p hku w q
    constructor
    · intro htr
      cases hpp : (st D w.1).parentPort with
      | none => rw [hpp] at htr; cases htr
      | some i =>
        rw [hpp] at htr
        have hiq : i.val = q.val := eq_of_beq htr
        dsimp only [parentOf]; rw [hpp]; dsimp only; rw [dite_eq_left (hiq.symm ▸ q.isLt)]
        congr 1
        have hfin : (⟨i.val, hiq.symm ▸ q.isLt⟩ : Fin (S.degree w.1)) = q := Fin.ext hiq
        rw [hfin]; simp [q, Equiv.symm_apply_apply]
    · intro hp
      obtain ⟨_, _, _, _, _, hpp⟩ := hpar_spec w.1 u hp
      rw [hpp w.2.symm]; simp [q]
  have hparIter_dist : ∀ j v u, iterParent parentOf j v = some u →
      compDist S' uid u + j = compDist S' uid v ∧ compRoot S' uid v = compRoot S' uid u := by
    intro j
    induction j with
    | zero => intro v u h; obtain rfl := Option.some.inj h; exact ⟨rfl, rfl⟩
    | succ j ih =>
      intro v u h
      dsimp only [iterParent] at h
      cases hpj : iterParent parentOf j v with
      | none => rw [hpj] at h; cases h
      | some mid =>
        rw [hpj] at h
        obtain ⟨hd1, hr1⟩ := ih v mid hpj
        obtain ⟨hd2, hadj, _⟩ := hpar_spec mid u h
        exact ⟨by omega, hr1.trans (compRoot_eq_of_reachable S' huid_inj hadj.reachable.symm)⟩
  have hparIter_root : ∀ d v, compDist S' uid v = d →
      iterParent parentOf d v = some (compRoot S' uid v) := by
    intro d
    induction d with
    | zero =>
      intro v h0; exact congrArg some ((compDist_eq_zero_iff S' uid v).1 h0)
    | succ d ih =>
      intro v hd
      obtain ⟨i, hi, hip, hkv, hdn, _⟩ := (hbfs v).2.2.2 (by omega)
      set nb := (N.port v).symm ⟨i.val, hi⟩
      have hp_v : parentOf v = some nb.1 := by
        dsimp only [parentOf]; rw [hip]; dsimp only; rw [dite_eq_left hi]
      have hstep : ∀ k w,
          iterParent parentOf (k + 1) w = (parentOf w).bind (iterParent parentOf k) := by
        intro k
        induction k with
        | zero => intro w; cases h : parentOf w <;> simp [iterParent, h]
        | succ k ihk =>
          intro w
          change (iterParent parentOf (k + 1) w).bind parentOf = _
          rw [ihk w]
          cases parentOf w <;> rfl
      rw [hstep d v, hp_v]
      have hadj : S'.Adj v nb.1 := maskGraph_adj_of_port N hsymm v ⟨i.val, hi⟩ hkv
      have hreq : compRoot S' uid nb.1 = compRoot S' uid v :=
        compRoot_eq_of_reachable S' huid_inj hadj.reachable.symm
      simpa [hreq] using ih nb.1 (by omega)
  let subtreeAt (k : ℕ) (u : W) : Finset W :=
    Finset.univ.filter fun v ↦ ∃ j ≤ k, iterParent parentOf j v = some u
  have htree_inv : ∀ k ≤ D, ∀ u : W,
      (st (D + 1 + k) u).accFalse = ∑ v ∈ subtreeAt k u, (st (D + 1) v).ownFalse ∧
      (st (D + 1 + k) u).accTrue = ∑ v ∈ subtreeAt k u, (st (D + 1) v).ownTrue := by
    intro k
    induction k with
    | zero =>
      intro _ u
      have hsub0 : subtreeAt 0 u = {u} := by
        ext v; simp only [subtreeAt, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨j, hj, hp⟩; obtain rfl : j = 0 := by omega
          exact Option.some.inj hp
        · rintro rfl; exact ⟨0, le_rfl, rfl⟩
      have hinit_acc : (st (D + 1) u).accFalse = (st (D + 1) u).ownFalse ∧
          (st (D + 1) u).accTrue = (st (D + 1) u).ownTrue := by
        dsimp only [st]
        rw [PortProtocol.state_succ]
        have hstep : ∀ (s : Deg2MatchState) (f : Fin (S.degree u) → Fin (2 ^ (4 * B))),
            ((deg2BoundedMatchingRaw B D).recv D (S.degree u) s f).accFalse =
              ((deg2BoundedMatchingRaw B D).recv D (S.degree u) s f).ownFalse ∧
            ((deg2BoundedMatchingRaw B D).recv D (S.degree u) s f).accTrue =
              ((deg2BoundedMatchingRaw B D).recv D (S.degree u) s f).ownTrue := by
          intro s f
          rw [deg2BoundedMatchingRaw_recv_col, colUpdate_eq]; exact ⟨rfl, rfl⟩
        exact hstep _ _
      rw [Nat.add_zero, hsub0, Finset.sum_singleton, Finset.sum_singleton]
      exact hinit_acc
    | succ k ih =>
      intro hkD u
      have hih := ih (by omega)
      have hacc_lt : ∀ w, (st (D + 1 + k) w).accFalse < 2 ^ B ∧
          (st (D + 1 + k) w).accTrue < 2 ^ B := fun w ↦
        ⟨lt_of_le_of_lt ((hih w).1 ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
          hown_total_lt.1,
         lt_of_le_of_lt ((hih w).2 ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
          hown_total_lt.2⟩
      have htree_msg : ∀ (p : Fin (S.degree u)), keep u p.val = true →
          let w := (N.port u).symm p
          let q := N.port w.1 ⟨u, w.2.symm⟩
          (match decodeMatchMsg B (deg2MatchRawSend B D (D + 1 + k) (S.degree w.1)
              (st (D + 1 + k) w.1) q) with
            | .treeMsg true af at_ => (af, at_) | _ => (0, 0)) =
          if parentOf w.1 = some u then
            ((st (D + 1 + k) w.1).accFalse, (st (D + 1 + k) w.1).accTrue)
          else (0, 0) := by
        intro p hku w q
        have hkw : keep w.1 q.val = true := hsymm u p hku
        rw [deg2MatchRawSend_eq, hkeep_eq (D + 1 + k) w.1, ite_eq_left hkw,
          ite_eq_right (by omega : ¬ D + 1 + k < D), ite_eq_right (by omega : D + 1 + k ≠ D),
          ite_eq_left (by omega : D + 1 + k < 2 * D + 1),
          show D + 1 + k = D + (1 + k) by omega,
          (deg2Match_bfs_frozen_after N B D x (1 + k) w.1).2.2.2,
          show D + (1 + k) = D + 1 + k by omega,
          decodeMatchMsg_tree hB (hacc_lt w.1).1 (hacc_lt w.1).2]
        have hmatch_tree : ∀ (b : Bool) (a1 a2 : ℕ),
            (match MatchMsg.treeMsg b a1 a2 with
              | .treeMsg true af at_ => (af, at_) | _ => (0, 0)) =
            if b then (a1, a2) else (0, 0) := by
          intro b a1 a2; cases b <;> rfl
        rw [hmatch_tree]
        by_cases hp : parentOf w.1 = some u
        · rw [ite_eq_left hp]
          exact ite_eq_left ((hpar_child_iff u p hku).2 hp)
        · rw [ite_eq_right hp]
          exact ite_eq_right fun ht' ↦ hp ((hpar_child_iff u p hku).1 ht')
      have hsub_decomp : subtreeAt (k + 1) u = insert u
          ((Finset.univ.filter fun p : Fin (S.degree u) ↦
              keep u p.val = true ∧ parentOf ((N.port u).symm p).1 = some u).biUnion
            fun p ↦ subtreeAt k ((N.port u).symm p).1) := by
        ext v
        simp only [subtreeAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_biUnion]
        constructor
        · rintro ⟨j, hj, hp⟩
          cases j with
          | zero => exact Or.inl (Option.some.inj hp)
          | succ j' =>
            dsimp only [iterParent] at hp
            cases hmid : iterParent parentOf j' v with
            | none => rw [hmid] at hp; cases hp
            | some c =>
              rw [hmid] at hp
              obtain ⟨_, _, pu, hku, hpu_c, _⟩ := hpar_spec c u hp
              refine Or.inr ⟨pu, ⟨hku, by rw [hpu_c]; exact hp⟩, j', by omega,
                by rw [hpu_c]; exact hmid⟩
        · rintro (rfl | ⟨p, ⟨_, hpc⟩, j', hj', hmid⟩)
          · exact ⟨0, Nat.zero_le _, rfl⟩
          · refine ⟨j' + 1, by omega, ?_⟩
            dsimp only [iterParent]; rw [hmid]; exact hpc
      have hnot_mem : u ∉ ((Finset.univ.filter fun p : Fin (S.degree u) ↦
          keep u p.val = true ∧ parentOf ((N.port u).symm p).1 = some u).biUnion
          fun p ↦ subtreeAt k ((N.port u).symm p).1) := by
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, subtreeAt]
        rintro ⟨p, ⟨_, hpc⟩, j', _, hmid⟩
        have hd1 := (hpar_spec _ u hpc).1
        have hd2 := (hparIter_dist j' u _ hmid).1
        omega
      have hdisj : Set.PairwiseDisjoint
          ((Finset.univ.filter fun p : Fin (S.degree u) ↦
              keep u p.val = true ∧ parentOf ((N.port u).symm p).1 = some u) :
            Set (Fin (S.degree u)))
          (fun p ↦ subtreeAt k ((N.port u).symm p).1) := by
        intro p₁ hp₁ p₂ hp₂ hne
        rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv₁ hv₂
        simp only [subtreeAt, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        obtain ⟨j₁, _, hm₁⟩ := hv₁; obtain ⟨j₂, _, hm₂⟩ := hv₂
        have hd₁ := (hpar_spec _ u hp₁.2.2).1
        have hd₂ := (hpar_spec _ u hp₂.2.2).1
        have hi₁ := (hparIter_dist j₁ v _ hm₁).1
        have hi₂ := (hparIter_dist j₂ v _ hm₂).1
        have hjeq : j₁ = j₂ := by omega
        subst hjeq
        rw [hm₁] at hm₂
        exact hne ((N.port u).symm.injective (Subtype.ext (Option.some.inj hm₂)))
      have hsum_ch : ∀ (g : W → ℕ),
          (∑ v ∈ subtreeAt (k + 1) u, g v) =
            g u + ∑ p : Fin (S.degree u),
              if keep u p.val = true ∧ parentOf ((N.port u).symm p).1 = some u then
                ∑ v ∈ subtreeAt k ((N.port u).symm p).1, g v
              else 0 := by
        intro g
        rw [hsub_decomp, Finset.sum_insert hnot_mem, Finset.sum_biUnion hdisj, Finset.sum_filter]
      have hstep_acc :
          ((st (D + 1 + (k + 1)) u).accFalse = (st (D + 1) u).ownFalse +
            ∑ p : Fin (S.degree u),
              if keep u p.val = true ∧ parentOf ((N.port u).symm p).1 = some u then
                (st (D + 1 + k) ((N.port u).symm p).1).accFalse else 0) ∧
          ((st (D + 1 + (k + 1)) u).accTrue = (st (D + 1) u).ownTrue +
            ∑ p : Fin (S.degree u),
              if keep u p.val = true ∧ parentOf ((N.port u).symm p).1 = some u then
                (st (D + 1 + k) ((N.port u).symm p).1).accTrue else 0) := by
        dsimp only [st]
        rw [← Nat.add_assoc, PortProtocol.state_succ]
        have hstep : ∀ (s s0 : Deg2MatchState) (f : Fin (S.degree u) → Fin (2 ^ (4 * B))),
            s.keep = keep u → s.ownFalse = s0.ownFalse → s.ownTrue = s0.ownTrue →
            let gt (i : Fin 2) : ℕ × ℕ :=
              if h : i.val < S.degree u then
                if keep u i.val then
                  match decodeMatchMsg B (f ⟨i.val, h⟩) with
                  | .treeMsg true af at_ => (af, at_) | _ => (0, 0)
                else (0, 0)
              else (0, 0)
            ((deg2BoundedMatchingRaw B D).recv (D + 1 + k) (S.degree u) s f).accFalse =
              s0.ownFalse + (gt ⟨0, by omega⟩).1 + (gt ⟨1, by omega⟩).1 ∧
            ((deg2BoundedMatchingRaw B D).recv (D + 1 + k) (S.degree u) s f).accTrue =
              s0.ownTrue + (gt ⟨0, by omega⟩).2 + (gt ⟨1, by omega⟩).2 := by
          intro s s0 f hk hof hot
          rw [deg2BoundedMatchingRaw_recv_tree (by omega) (by omega), hk, hof, hot]
          exact ⟨rfl, rfl⟩
        obtain ⟨hf_eq, ht_eq⟩ := hstep _ _ _ (hkeep_eq (D + 1 + k) u)
          (deg2Match_col_frozen_after N B D x k u).2.1
          (deg2Match_col_frozen_after N B D x k u).2.2
        have hport_f : ∀ (f : Fin (S.degree u) → Fin (2 ^ (4 * B)))
            (_hf : ∀ p, keep u p.val = true →
              (match decodeMatchMsg B (f p) with
                | .treeMsg true af at_ => (af, at_) | _ => (0, 0)) =
              if parentOf ((N.port u).symm p).1 = some u then
                ((st (D + 1 + k) ((N.port u).symm p).1).accFalse,
                 (st (D + 1 + k) ((N.port u).symm p).1).accTrue)
              else (0, 0)) (i : Fin 2),
            (if h : i.val < S.degree u then
              if keep u i.val then
                match decodeMatchMsg B (f ⟨i.val, h⟩) with
                | .treeMsg true af at_ => (af, at_) | _ => (0, 0)
              else (0, 0)
            else (0, 0)).1 =
            if h : i.val < S.degree u then
              if keep u i.val = true ∧ parentOf ((N.port u).symm ⟨i.val, h⟩).1 = some u then
                (st (D + 1 + k) ((N.port u).symm ⟨i.val, h⟩).1).accFalse else 0
            else 0 := by
          intro f hf i
          by_cases hi : i.val < S.degree u
          · rw [dite_eq_left hi, dite_eq_left hi]
            by_cases hk : keep u i.val = true
            · rw [ite_eq_left hk, hf ⟨i.val, hi⟩ hk]
              by_cases hp : parentOf ((N.port u).symm ⟨i.val, hi⟩).1 = some u <;> simp [hk, hp]
            · rw [ite_eq_right hk]; simp [hk]
          · rw [dite_eq_right hi, dite_eq_right hi]
        have hport_t : ∀ (f : Fin (S.degree u) → Fin (2 ^ (4 * B)))
            (_hf : ∀ p, keep u p.val = true →
              (match decodeMatchMsg B (f p) with
                | .treeMsg true af at_ => (af, at_) | _ => (0, 0)) =
              if parentOf ((N.port u).symm p).1 = some u then
                ((st (D + 1 + k) ((N.port u).symm p).1).accFalse,
                 (st (D + 1 + k) ((N.port u).symm p).1).accTrue)
              else (0, 0)) (i : Fin 2),
            (if h : i.val < S.degree u then
              if keep u i.val then
                match decodeMatchMsg B (f ⟨i.val, h⟩) with
                | .treeMsg true af at_ => (af, at_) | _ => (0, 0)
              else (0, 0)
            else (0, 0)).2 =
            if h : i.val < S.degree u then
              if keep u i.val = true ∧ parentOf ((N.port u).symm ⟨i.val, h⟩).1 = some u then
                (st (D + 1 + k) ((N.port u).symm ⟨i.val, h⟩).1).accTrue else 0
            else 0 := by
          intro f hf i
          by_cases hi : i.val < S.degree u
          · rw [dite_eq_left hi, dite_eq_left hi]
            by_cases hk : keep u i.val = true
            · rw [ite_eq_left hk, hf ⟨i.val, hi⟩ hk]
              by_cases hp : parentOf ((N.port u).symm ⟨i.val, hi⟩).1 = some u <;> simp [hk, hp]
            · rw [ite_eq_right hk]; simp [hk]
          · rw [dite_eq_right hi, dite_eq_right hi]
        refine ⟨?_, ?_⟩
        · rw [hf_eq, Nat.add_assoc, ← sum_fin_deg_le_two hdeg u]
          exact congrArg _ (congrArg₂ (· + ·)
            (hport_f _ htree_msg ⟨0, by omega⟩) (hport_f _ htree_msg ⟨1, by omega⟩))
        · rw [ht_eq, Nat.add_assoc, ← sum_fin_deg_le_two hdeg u]
          exact congrArg _ (congrArg₂ (· + ·)
            (hport_t _ htree_msg ⟨0, by omega⟩) (hport_t _ htree_msg ⟨1, by omega⟩))
      refine ⟨?_, ?_⟩
      · rw [hstep_acc.1, hsum_ch]
        congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> [exact (hih _).1; rfl]
      · rw [hstep_acc.2, hsum_ch]
        congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> [exact (hih _).2; rfl]
  let winCol (r : W) : Bool :=
    decide ((∑ v ∈ compOf r, (st (D + 1) v).ownFalse) ≤ ∑ v ∈ compOf r, (st (D + 1) v).ownTrue)
  have hroot_best : ∀ r : W, compDist S' uid r = 0 →
      (st (2 * D + 1) r).bestCol = winCol r := by
    intro r hr0
    have hsub_eq : subtreeAt D r = compOf r := by
      ext v
      simp only [subtreeAt, Finset.mem_filter, Finset.mem_univ, true_and, hcompOf]
      constructor
      · rintro ⟨j, _, hp⟩
        exact (hparIter_dist j v r hp).2.trans ((compDist_eq_zero_iff S' uid r).1 hr0).symm
      · intro hcr
        exact ⟨compDist S' uid v, le_of_lt (compDist_lt_of_diam S' uid hdiam v),
          (hparIter_root (compDist S' uid v) v rfl).trans (congrArg some hcr)⟩
    have h2D_eq : 2 * D + 1 = (D + 1 + (D - 1)) + 1 := by omega
    rw [h2D_eq]
    dsimp only [st]
    rw [PortProtocol.state_succ]
    have hstep : ∀ (s : Deg2MatchState) (f : Fin (S.degree r) → Fin (2 ^ (4 * B))),
        s.dist = 0 →
        ((deg2BoundedMatchingRaw B D).recv (D + 1 + (D - 1)) (S.degree r) s f).bestCol =
        decide (((deg2BoundedMatchingRaw B D).recv (D + 1 + (D - 1)) (S.degree r) s f).accFalse ≤
          ((deg2BoundedMatchingRaw B D).recv (D + 1 + (D - 1)) (S.degree r) s f).accTrue) := by
      intro s f hsd
      rw [deg2BoundedMatchingRaw_recv_tree (by omega) (by omega)]
      simp only [hsd, ↓reduceIte]
    have hsd : (st (D + 1 + (D - 1)) r).dist = 0 := by
      have := (deg2Match_bfs_frozen_after N B D x (1 + (D - 1)) r).2.1
      rw [show D + (1 + (D - 1)) = D + 1 + (D - 1) by omega] at this
      exact this.trans ((hbfs r).2.1.trans hr0)
    rw [hstep _ _ hsd]
    have hst_eq : (deg2BoundedMatchingRaw B D).recv (D + 1 + (D - 1)) (S.degree r)
        (st (D + 1 + (D - 1)) r)
        (fun p ↦ (deg2BoundedMatchingRaw B D).send (D + 1 + (D - 1))
          (S.degree ((N.port r).symm p).1) (st (D + 1 + (D - 1)) ((N.port r).symm p).1)
          (N.port ((N.port r).symm p).1 ⟨r, ((N.port r).symm p).2.symm⟩)) =
        st (D + 1 + D) r := by
      rw [show D + 1 + D = (D + 1 + (D - 1)) + 1 by omega]
      exact (PortProtocol.state_succ _ _ _ _ _).symm
    rw [hst_eq, (htree_inv D le_rfl r).1, (htree_inv D le_rfl r).2, hsub_eq]
  have hbcast_inv : ∀ t ≤ D, ∀ u : W, compDist S' uid u ≤ t →
      (st (2 * D + 1 + t) u).bestCol = winCol (compRoot S' uid u) := by
    intro t
    induction t with
    | zero =>
      intro _ u h0
      have hd0 : compDist S' uid u = 0 := by omega
      have hru : u = compRoot S' uid u := (compDist_eq_zero_iff S' uid u).1 hd0
      rw [Nat.add_zero, hroot_best u hd0, ← hru]
    | succ t ih =>
      intro htD u hdu
      dsimp only [st]
      rw [← Nat.add_assoc, PortProtocol.state_succ]
      have hstep : ∀ (s sD : Deg2MatchState) (f : Fin (S.degree u) → Fin (2 ^ (4 * B))),
          s.parentPort = sD.parentPort → s.keep = keep u →
          ((deg2BoundedMatchingRaw B D).recv (2 * D + 1 + t) (S.degree u) s f).bestCol =
          match sD.parentPort with
          | none => s.bestCol
          | some i =>
            if h : i.val < S.degree u then
              if keep u i.val then
                match decodeMatchMsg B (f ⟨i.val, h⟩) with
                | .bcastMsg bc => bc | _ => s.bestCol
              else s.bestCol
            else s.bestCol := by
        intro s sD f hpp hk
        rw [deg2BoundedMatchingRaw_recv_bcast (by omega) (by omega), hpp, hk]
        cases sD.parentPort with
        | none => rfl
        | some i =>
          dsimp only
          by_cases hd : i.val < S.degree u
          · rw [dite_eq_left hd, dite_eq_left hd]
            by_cases hku : keep u i.val = true
            · rw [ite_eq_left hku, ite_eq_left hku]
              cases decodeMatchMsg B (f ⟨i.val, hd⟩) <;> rfl
            · rw [ite_eq_right hku, ite_eq_right hku]
          · rw [dite_eq_right hd, dite_eq_right hd]
      have hpp_eq : (st (2 * D + 1 + t) u).parentPort = (st D u).parentPort := by
        have := (deg2Match_bfs_frozen_after N B D x (D + 1 + t) u).2.2.2
        rwa [show D + (D + 1 + t) = 2 * D + 1 + t by omega] at this
      rw [hstep _ _ _ hpp_eq (hkeep_eq (2 * D + 1 + t) u)]
      by_cases hu0 : compDist S' uid u = 0
      · rw [(hbfs u).2.2.1 hu0]; exact ih (by omega) u (by omega)
      · obtain ⟨i, hi, hip, hku, hdn, _⟩ := (hbfs u).2.2.2 (by omega)
        rw [hip]; dsimp only; rw [dite_eq_left hi, ite_eq_left hku]
        set nb := (N.port u).symm ⟨i.val, hi⟩
        set q_p := N.port nb.1 ⟨u, nb.2.symm⟩
        have hkw : keep nb.1 q_p.val = true := hsymm u ⟨i.val, hi⟩ hku
        have hadj : S'.Adj u nb.1 := maskGraph_adj_of_port N hsymm u ⟨i.val, hi⟩ hku
        have hreq : compRoot S' uid nb.1 = compRoot S' uid u :=
          compRoot_eq_of_reachable S' huid_inj hadj.reachable.symm
        change (match decodeMatchMsg B (deg2MatchRawSend B D (2 * D + 1 + t) (S.degree nb.1)
            (st (2 * D + 1 + t) nb.1) q_p) with
          | .bcastMsg bc => bc | _ => _) = _
        rw [deg2MatchRawSend_eq, hkeep_eq (2 * D + 1 + t) nb.1, ite_eq_left hkw,
          ite_eq_right (by omega : ¬ 2 * D + 1 + t < D),
          ite_eq_right (by omega : 2 * D + 1 + t ≠ D),
          ite_eq_right (by omega : ¬ 2 * D + 1 + t < 2 * D + 1),
          ite_eq_left (by omega : 2 * D + 1 + t < 3 * D + 1),
          decodeMatchMsg_bcast hB, ih (by omega) nb.1 (by omega), hreq]
  intro u
  have := hbcast_inv D le_rfl u (le_of_lt (compDist_lt_of_diam S' uid hdiam u))
  rwa [show 2 * D + 1 + D = 3 * D + 1 by omega] at this

/-! ### Stage-3 Assembly (`deg2BoundedMatching_spec`) -/

/-- Full specification of Stage-3 bounded-diameter bipartite degree-`≤ 2` matching protocol
`deg2BoundedMatchingProtocol B D`: outputs a symmetric matching `M ⊆ keep` with directed weight
at least half of the directed weight of `keep`. -/
theorem deg2BoundedMatching_spec {W : Type*} [Fintype W]
    {S : SimpleGraph W} [S.LocallyFinite] (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2)
    {B D : ℕ} (hB : 3 ≤ B) (hD_pos : 1 ≤ D) (hDB : D < 2 ^ B)
    {uid : W → ℕ} (huid_inj : Function.Injective uid) (huid_lt : ∀ w, uid w < 2 ^ B)
    {wt : W → ℕ → ℕ} (hwt_symm : SymmPortWeight N wt)
    {keep : W → ℕ → Bool} (hsymm : SymmEdgeMask N keep)
    (hwt_sum : (∑ u : W, ∑ p : Fin (S.degree u), wt u p.val) < 2 ^ B)
    (hbip : ∃ c : W → Bool, ∀ u v, (maskGraph N hsymm).Adj u v → c u ≠ c v)
    (hdiam : ∀ u v, (maskGraph N hsymm).Reachable u v →
      ∃ p : (maskGraph N hsymm).Walk u v, p.length < D) :
    let x : W → Deg2MatchInput := fun u ↦ { uid := uid u, wt := wt u, keep := keep u }
    let out := (deg2BoundedMatchingProtocol B D).run N x (deg2BoundedMatchingRounds D)
    (∀ u (p : Fin (S.degree u)), out u p.val = true → keep u p.val = true) ∧
    SymmEdgeMask N out ∧
    (∀ u, (Finset.univ.filter fun p : Fin (S.degree u) ↦ out u p.val = true).card ≤ 1) ∧
    (∑ u : W, ∑ p : Fin (S.degree u), if keep u p.val then wt u p.val else 0) ≤
      2 * (∑ u : W, ∑ p : Fin (S.degree u), if out u p.val then wt u p.val else 0) := by
  classical
  intro x out
  let S' := maskGraph N hsymm
  let st := (deg2BoundedMatchingRaw B D).state N x
  have hout_eq : out = (deg2BoundedMatchingRaw B D).run N x (3 * D + 1) := by
    funext u
    dsimp only [out]
    rw [deg2BoundedMatchingProtocol_eq, deg2BoundedMatchingRounds_eq, Nat.mul_comm 4 _,
      chunkCongest_run N (by omega : 0 < 4)]
  have hkeep_eq : ∀ r u, (st r u).keep = keep u := fun r u ↦ (deg2Match_static N B D x r u).2.2
  obtain ⟨hcol_symm, hcol_proper, hown_eq⟩ :=
    deg2Match_col_phase N hdeg hB hDB huid_inj huid_lt wt hsymm hbip hdiam
  change ∀ (u : W) (p : Fin (S.degree u)), keep u p.val = true →
      let nb := (N.port u).symm p
      let q_p := N.port nb.1 ⟨u, nb.2.symm⟩
      (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ =
        (st (D + 1) nb.1).edgeCol ⟨q_p.val, lt_of_lt_of_le q_p.isLt (hdeg nb.1)⟩ at hcol_symm
  change ∀ (u : W) (p₀ p₁ : Fin (S.degree u)),
      p₀ ≠ p₁ → keep u p₀.val = true → keep u p₁.val = true →
      (st (D + 1) u).edgeCol ⟨p₀.val, lt_of_lt_of_le p₀.isLt (hdeg u)⟩ ≠
        (st (D + 1) u).edgeCol ⟨p₁.val, lt_of_lt_of_le p₁.isLt (hdeg u)⟩ at hcol_proper
  change ∀ u : W,
      (st (D + 1) u).ownFalse =
        (∑ p : Fin (S.degree u),
          if keep u p.val ∧ compDist S' uid ((N.port u).symm p).1 < compDist S' uid u ∧
              (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = false then
            wt u p.val else 0) ∧
      (st (D + 1) u).ownTrue =
        (∑ p : Fin (S.degree u),
          if keep u p.val ∧ compDist S' uid ((N.port u).symm p).1 < compDist S' uid u ∧
              (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = true then
            wt u p.val else 0) at hown_eq
  have hown_total_lt : (∑ u : W, (st (D + 1) u).ownFalse) < 2 ^ B ∧
      (∑ u : W, (st (D + 1) u).ownTrue) < 2 ^ B := by
    have hle_f : (∑ u : W, (st (D + 1) u).ownFalse) ≤
        ∑ u : W, ∑ p : Fin (S.degree u), wt u p.val := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [(hown_eq u).1]
      exact Finset.sum_le_sum fun p _ ↦ by split_ifs <;> omega
    have hle_t : (∑ u : W, (st (D + 1) u).ownTrue) ≤
        ∑ u : W, ∑ p : Fin (S.degree u), wt u p.val := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [(hown_eq u).2]
      exact Finset.sum_le_sum fun p _ ↦ by split_ifs <;> omega
    exact ⟨lt_of_le_of_lt hle_f hwt_sum, lt_of_le_of_lt hle_t hwt_sum⟩
  let compOf (r : W) : Finset W := Finset.univ.filter fun v ↦ compRoot S' uid v = r
  let winCol (r : W) : Bool :=
    decide ((∑ v ∈ compOf r, (st (D + 1) v).ownFalse) ≤ ∑ v ∈ compOf r, (st (D + 1) v).ownTrue)
  have hbcast : ∀ u : W, (st (3 * D + 1) u).bestCol = winCol (compRoot S' uid u) :=
    deg2Match_tree_bcast_phase N hdeg hB hD_pos hDB huid_inj huid_lt wt hsymm hdiam hown_total_lt
      compOf (fun r v ↦ by simp [compOf, S'])
  have hfinal_out : ∀ (u : W) (p : Fin (S.degree u)),
      out u p.val = (keep u p.val &&
        ((st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ ==
          winCol (compRoot S' uid u))) := by
    intro u p
    rw [hout_eq]
    have hpu : p.val < 2 := lt_of_lt_of_le p.isLt (hdeg u)
    change (if hp : p.val < 2 then (st (3 * D + 1) u).keep p.val &&
      ((st (3 * D + 1) u).edgeCol ⟨p.val, hp⟩ == (st (3 * D + 1) u).bestCol) else false) = _
    rw [dite_eq_left hpu, hkeep_eq (3 * D + 1) u, hbcast u,
      show 3 * D + 1 = D + 1 + 2 * D by omega,
      (deg2Match_col_frozen_after N B D x (2 * D) u).1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u p ho
    rw [hfinal_out u p, Bool.and_eq_true] at ho; exact ho.1
  · intro u p ho
    dsimp only
    set nb := (N.port u).symm p
    set q_p := N.port nb.1 ⟨u, nb.2.symm⟩
    rw [hfinal_out u p, Bool.and_eq_true, beq_iff_eq] at ho
    rw [hfinal_out nb.1 q_p, Bool.and_eq_true, beq_iff_eq]
    have hkw : keep nb.1 q_p.val = true := hsymm u p ho.1
    have hadj : S'.Adj u nb.1 := maskGraph_adj_of_port N hsymm u p ho.1
    have hreq : compRoot S' uid nb.1 = compRoot S' uid u :=
      compRoot_eq_of_reachable S' huid_inj hadj.reachable.symm
    exact ⟨hkw, (hcol_symm u p ho.1).symm.trans (ho.2.trans (congrArg winCol hreq.symm))⟩
  · intro u
    by_contra hgt
    have h1lt : 1 < (Finset.univ.filter fun p : Fin (S.degree u) ↦ out u p.val = true).card := by
      omega
    obtain ⟨p₀, hp₀, p₁, hp₁, hne⟩ := Finset.one_lt_card.1 h1lt
    rw [Finset.mem_filter] at hp₀ hp₁
    have h0 := hp₀.2; have h1 := hp₁.2
    rw [hfinal_out u p₀, Bool.and_eq_true, beq_iff_eq] at h0
    rw [hfinal_out u p₁, Bool.and_eq_true, beq_iff_eq] at h1
    exact hcol_proper u p₀ p₁ hne h0.1 h1.1 (h0.2.trans h1.2.symm)
  · have hcomp_col_eq : ∀ (r : W) (target : Bool),
        (∑ u ∈ compOf r, ∑ p : Fin (S.degree u),
          if keep u p.val ∧
              (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = target then
            wt u p.val else 0) =
        2 * (∑ u ∈ compOf r,
          if target then (st (D + 1) u).ownTrue else (st (D + 1) u).ownFalse) := by
      intro r target
      let DirEdge := Σ u : W, Fin (S.degree u)
      let hiSet : Finset DirEdge := Finset.univ.filter fun e ↦
        compRoot S' uid e.1 = r ∧ keep e.1 e.2.val = true ∧
          compDist S' uid ((N.port e.1).symm e.2).1 < compDist S' uid e.1 ∧
          (st (D + 1) e.1).edgeCol ⟨e.2.val, lt_of_lt_of_le e.2.isLt (hdeg e.1)⟩ = target
      let loSet : Finset DirEdge := Finset.univ.filter fun e ↦
        compRoot S' uid e.1 = r ∧ keep e.1 e.2.val = true ∧
          compDist S' uid e.1 < compDist S' uid ((N.port e.1).symm e.2).1 ∧
          (st (D + 1) e.1).edgeCol ⟨e.2.val, lt_of_lt_of_le e.2.isLt (hdeg e.1)⟩ = target
      let wtE : DirEdge → ℕ := fun e ↦ wt e.1 e.2.val
      have hhi_eq : (∑ e ∈ hiSet, wtE e) =
          ∑ u ∈ compOf r, if target then (st (D + 1) u).ownTrue else (st (D + 1) u).ownFalse := by
        rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hcr : compRoot S' uid u = r
        · rw [ite_eq_left hcr]
          cases target
          · rw [(hown_eq u).1]; exact Finset.sum_congr rfl fun p _ ↦ by simp [hcr, wtE]
          · rw [(hown_eq u).2]; exact Finset.sum_congr rfl fun p _ ↦ by simp [hcr, wtE]
        · rw [ite_eq_right hcr]
          exact Finset.sum_eq_zero fun p _ ↦ by simp [hcr]
      have hlo_eq : (∑ e ∈ loSet, wtE e) = ∑ e ∈ hiSet, wtE e := by
        refine Finset.sum_bij
          (fun e _ ↦ ⟨((N.port e.1).symm e.2).1,
            N.port ((N.port e.1).symm e.2).1 ⟨e.1, ((N.port e.1).symm e.2).2.symm⟩⟩)
          ?_ ?_ ?_ ?_
        · intro e he
          simp only [loSet, hiSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          set nb := (N.port e.1).symm e.2
          set q := N.port nb.1 ⟨e.1, nb.2.symm⟩
          have hkw : keep nb.1 q.val = true := hsymm e.1 e.2 he.2.1
          have hadj : S'.Adj e.1 nb.1 := maskGraph_adj_of_port N hsymm e.1 e.2 he.2.1
          have hback : ((N.port nb.1).symm q).1 = e.1 := by simp [q, Equiv.symm_apply_apply]
          refine ⟨(compRoot_eq_of_reachable S' huid_inj hadj.reachable.symm).trans he.1,
            hkw, by rw [hback]; exact he.2.2.1, (hcol_symm e.1 e.2 he.2.1).symm.trans he.2.2.2⟩
        · intro e₁ _ e₂ _ heq
          have hgen : ∀ (z₁ z₂ : DirEdge),
              (⟨((N.port z₁.1).symm z₁.2).1,
                N.port ((N.port z₁.1).symm z₁.2).1 ⟨z₁.1, ((N.port z₁.1).symm z₁.2).2.symm⟩⟩ :
                DirEdge) =
              ⟨((N.port z₂.1).symm z₂.2).1,
                N.port ((N.port z₂.1).symm z₂.2).1 ⟨z₂.1, ((N.port z₂.1).symm z₂.2).2.symm⟩⟩ →
              z₁ = z₂ := by
            intro z₁ z₂ hz
            have he1 : ((N.port ((N.port z₁.1).symm z₁.2).1).symm
                (N.port ((N.port z₁.1).symm z₁.2).1 ⟨z₁.1, ((N.port z₁.1).symm z₁.2).2.symm⟩)).1 =
                z₁.1 := by simp [Equiv.symm_apply_apply]
            have he2 : ((N.port ((N.port z₂.1).symm z₂.2).1).symm
                (N.port ((N.port z₂.1).symm z₂.2).1 ⟨z₂.1, ((N.port z₂.1).symm z₂.2).2.symm⟩)).1 =
                z₂.1 := by simp [Equiv.symm_apply_apply]
            have hfst : z₁.1 = z₂.1 := by
              have hfun : ∀ a b : DirEdge, a = b →
                  ((N.port a.1).symm a.2).1 = ((N.port b.1).symm b.2).1 := by
                rintro _ _ rfl; rfl
              exact he1.symm.trans ((hfun _ _ hz).trans he2)
            refine Sigma.ext hfst ?_
            have hnb : ((N.port z₁.1).symm z₁.2).1 = ((N.port z₂.1).symm z₂.2).1 :=
              congrArg Sigma.fst hz
            have hgen2 : ∀ (w : W) (hw : w = z₂.1) (p1 : Fin (S.degree w)),
                ((N.port w).symm p1).1 = ((N.port z₂.1).symm z₂.2).1 → HEq p1 z₂.2 := by
              rintro _ rfl p1 hp1
              exact heq_of_eq ((N.port z₂.1).symm.injective (Subtype.ext hp1))
            exact hgen2 z₁.1 hfst z₁.2 hnb
          exact hgen e₁ e₂ heq
        · intro e he
          simp only [hiSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
          set nb := (N.port e.1).symm e.2
          set q := N.port nb.1 ⟨e.1, nb.2.symm⟩
          have hkw : keep nb.1 q.val = true := hsymm e.1 e.2 he.2.1
          have hadj : S'.Adj e.1 nb.1 := maskGraph_adj_of_port N hsymm e.1 e.2 he.2.1
          have hback : ((N.port nb.1).symm q).1 = e.1 := by simp [q, Equiv.symm_apply_apply]
          refine ⟨⟨nb.1, q⟩, ?_, ?_⟩
          · simp only [loSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(compRoot_eq_of_reachable S' huid_inj hadj.reachable.symm).trans he.1,
              hkw, by rw [hback]; exact he.2.2.1, (hcol_symm e.1 e.2 he.2.1).symm.trans he.2.2.2⟩
          · refine Sigma.ext hback ?_
            have hgen : ∀ (z : S.neighborSet nb.1), z = ⟨e.1, nb.2.symm⟩ →
                HEq (N.port z.1 ⟨nb.1, z.2.symm⟩) e.2 := by
              rintro _ rfl; exact heq_of_eq ((N.port e.1).apply_symm_apply e.2)
            exact hgen ((N.port nb.1).symm q) ((N.port nb.1).symm_apply_apply _)
        · intro e _
          exact hwt_symm e.1 e.2
      have hdisj_hl : Disjoint hiSet loSet := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [hiSet, loSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hall_eq : (∑ u ∈ compOf r, ∑ p : Fin (S.degree u),
            if keep u p.val ∧
                (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = target then
              wt u p.val else 0) = ∑ e ∈ hiSet ∪ loSet, wtE e := by
        have hrhs : (∑ e ∈ hiSet ∪ loSet, wtE e) =
            ∑ u : W, ∑ p : Fin (S.degree u),
              if (⟨u, p⟩ : DirEdge) ∈ hiSet ∪ loSet then wt u p.val else 0 := by
          rw [← Fintype.sum_sigma (fun e : DirEdge ↦ if e ∈ hiSet ∪ loSet then wtE e else 0)]
          rw [← Finset.sum_filter]
          have hfilt :
              (Finset.univ.filter fun e : DirEdge ↦ e ∈ hiSet ∪ loSet) = hiSet ∪ loSet := by
            ext e; simp
          rw [hfilt]
        rw [Finset.sum_filter, hrhs]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hcr : compRoot S' uid u = r
        · rw [ite_eq_left hcr]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hcond : keep u p.val = true ∧
              (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = target
          · have hadj : S'.Adj u ((N.port u).symm p).1 :=
              maskGraph_adj_of_port N hsymm u p hcond.1
            have hne := compDist_adj_cases S' huid_inj hbip hadj
            have hmem : (⟨u, p⟩ : DirEdge) ∈ hiSet ∪ loSet := by
              rw [Finset.mem_union]
              rcases hne with h | h
              · exact Or.inr (Finset.mem_filter.2
                  ⟨Finset.mem_univ _, hcr, hcond.1, by dsimp only; omega, hcond.2⟩)
              · exact Or.inl (Finset.mem_filter.2
                  ⟨Finset.mem_univ _, hcr, hcond.1, by dsimp only; omega, hcond.2⟩)
            rw [ite_eq_left hcond, ite_eq_left hmem]
          · have hnmem : (⟨u, p⟩ : DirEdge) ∉ hiSet ∪ loSet := by
              simp only [Finset.mem_union, hiSet, loSet, Finset.mem_filter, Finset.mem_univ,
                true_and]
              rintro (h | h) <;> exact hcond ⟨h.2.1, h.2.2.2⟩
            rw [ite_eq_right hcond, ite_eq_right hnmem]
        · rw [ite_eq_right hcr]
          symm
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hnmem : (⟨u, p⟩ : DirEdge) ∉ hiSet ∪ loSet := by
            simp only [Finset.mem_union, hiSet, loSet, Finset.mem_filter, Finset.mem_univ, true_and]
            rintro (h | h) <;> exact hcr h.1
          rw [ite_eq_right hnmem]
      rw [hall_eq, Finset.sum_union hdisj_hl, hlo_eq, hhi_eq, Nat.two_mul]
    have hpart_keep :
        (∑ u : W, ∑ p : Fin (S.degree u), if keep u p.val then wt u p.val else 0) =
        ∑ r : W, ∑ u ∈ compOf r, ∑ p : Fin (S.degree u), if keep u p.val then wt u p.val else 0 :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    have hpart_out :
        (∑ u : W, ∑ p : Fin (S.degree u), if out u p.val then wt u p.val else 0) =
        ∑ r : W, ∑ u ∈ compOf r, ∑ p : Fin (S.degree u), if out u p.val then wt u p.val else 0 :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    rw [hpart_keep, hpart_out, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hsplit_r :
        (∑ u ∈ compOf r, ∑ p : Fin (S.degree u), if keep u p.val then wt u p.val else 0) =
        (∑ u ∈ compOf r, ∑ p : Fin (S.degree u),
          if keep u p.val ∧
              (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = false then
            wt u p.val else 0) +
        (∑ u ∈ compOf r, ∑ p : Fin (S.degree u),
          if keep u p.val ∧
              (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = true then
            wt u p.val else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      cases keep u p.val <;>
        cases (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ <;> simp
    have hout_r :
        (∑ u ∈ compOf r, ∑ p : Fin (S.degree u), if out u p.val then wt u p.val else 0) =
        (∑ u ∈ compOf r, ∑ p : Fin (S.degree u),
          if keep u p.val ∧
              (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ = winCol r then
            wt u p.val else 0) := by
      refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      have hcr : compRoot S' uid u = r := (Finset.mem_filter.1 hu).2
      rw [hfinal_out u p, hcr]
      cases keep u p.val <;>
        cases (st (D + 1) u).edgeCol ⟨p.val, lt_of_lt_of_le p.isLt (hdeg u)⟩ <;>
        cases winCol r <;> simp
    rw [hsplit_r, hout_r, hcomp_col_eq r false, hcomp_col_eq r true]
    by_cases hle :
        (∑ v ∈ compOf r, (st (D + 1) v).ownFalse) ≤ ∑ v ∈ compOf r, (st (D + 1) v).ownTrue
    · have hw : winCol r = true := decide_eq_true hle
      rw [hw, hcomp_col_eq r true]; simp only [↓reduceIte, Bool.false_eq_true]; omega
    · have hw : winCol r = false := decide_eq_false hle
      rw [hw, hcomp_col_eq r false]; simp only [↓reduceIte, Bool.false_eq_true]; omega

/-! ### Full Three-Stage Deterministic Degree-2 Weighted Matching Rounding -/

/-- Local input to `deg2RoundingProtocol`: unique ID and symmetric port weights. -/
structure Deg2RoundInput where
  /-- Unique vertex identifier (`< C ≤ 2 ^ B`). -/
  uid : ℕ
  /-- Symmetric weight function indexed by local port number. -/
  wt : ℕ → ℕ

/-- Total `B`-bit `CONGEST` round count for `deg2RoundingProtocol B C q`. -/
@[expose] def deg2RoundingRounds (C q : ℕ) : ℕ :=
  let m := Nat.clog 2 q
  let L := 2 ^ (m + 2)
  deg2RulingRounds C m + segCutRounds L + deg2BoundedMatchingRounds (2 * L)

/-- Explicit stage-sum formula for `deg2RoundingRounds`. -/
theorem deg2RoundingRounds_eq (C q : ℕ) :
    deg2RoundingRounds C q = deg2RulingRounds C (Nat.clog 2 q) +
      segCutRounds (2 ^ (Nat.clog 2 q + 2)) +
      deg2BoundedMatchingRounds (2 * 2 ^ (Nat.clog 2 q + 2)) :=
  rfl

/-- State type of the three-stage `B`-bit `CONGEST` degree-`≤ 2` matching rounding protocol. -/
abbrev Deg2RoundState (B : ℕ) :=
  CarrySeqState Deg2RoundInput
    (CarrySeqState Deg2RoundInput
      (ChunkState (RulingLevelState B))
      (ChunkState SegCutState))
    (ChunkState Deg2MatchState)

/-- Three-stage deterministic `B`-bit `CONGEST` rounding protocol on bipartite degree-`≤ 2` graphs:
1. Stage 1: `(2 ^ m, 2 ^ (m + 1) - 2)`-ruling set with `m = ⌈log₂ q⌉` (`deg2RulingProtocol`).
2. Stage 2: minimum-key segment edge deletion leaving components of diameter `< 2 * L`
   (`segCutProtocol`).
3. Stage 3: factor-2 weighted matching on each bounded-diameter bipartite component
   (`deg2BoundedMatchingProtocol`). -/
@[expose] def deg2RoundingProtocol (B C q : ℕ) :
    CongestProtocol B Deg2RoundInput (Deg2RoundState B) (ℕ → Bool) :=
  let m := Nat.clog 2 q
  let L := 2 ^ (m + 2)
  let t1 := deg2RulingRounds C m
  let t2 := segCutRounds L
  let P1 := portMapIn Deg2RoundInput.uid (deg2RulingProtocol B C m)
  let P2 := portMapIn
    (fun p : Deg2RoundInput × Bool ↦ SegCutInput.mk p.1.uid p.2 p.1.wt)
    (segCutProtocol B q L)
  let P12 := portSeqCarry t1 P1 P2
  let P3 := portMapIn
    (fun p : Deg2RoundInput × (ℕ → Bool) ↦ Deg2MatchInput.mk p.1.uid p.1.wt p.2)
    (deg2BoundedMatchingProtocol B (2 * L))
  portSeqCarry (t1 + t2) P12 P3

/-- Explicit upper bound on `deg2RoundingRounds C q` for `q ≥ 2`. -/
theorem deg2RoundingRounds_le (C : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    deg2RoundingRounds C q ≤ 41 * q * (34 + Nat.logStar C) := by
  dsimp only [deg2RoundingRounds]
  rw [segCutRounds_eq, deg2BoundedMatchingRounds_eq]
  set m := Nat.clog 2 q
  have hm_pos : 1 ≤ m := by
    have : 0 < Nat.clog 2 q := Nat.clog_pos (by omega) (by omega)
    omega
  have hpow_le : 2 ^ m ≤ 2 * q := by
    have hlt : 2 ^ (m - 1) < q := by
      have := Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < q)
      simpa [m, Nat.pred_eq_sub_one] using this
    have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm_pos, Nat.pow_succ, Nat.mul_comm]
    omega
  have hrul := deg2RulingRounds_le C m
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by
    rw [Nat.pow_succ, Nat.pow_succ]; ring
  rw [h4]
  have h1 : 16 * 2 ^ m * (34 + Nat.logStar C) ≤ 32 * q * (34 + Nat.logStar C) := by
    have := Nat.mul_le_mul_right (34 + Nat.logStar C) (show 16 * 2 ^ m ≤ 32 * q by omega)
    linarith
  have h2 : 5 * (1 + 2 * (4 * 2 ^ m)) + 4 * (3 * (2 * (4 * 2 ^ m)) + 1) ≤
      9 * q * (34 + Nat.logStar C) := by
    have hls : 0 ≤ Nat.logStar C := Nat.zero_le _
    nlinarith
  linarith

/-- Full specification of `deg2RoundingProtocol B C q`: on any bipartite degree-`≤ 2` graph
`(S, N)` with unique IDs below `C ≤ 2 ^ B`, symmetric edge weights summing to `< 2 ^ B`, and
`2 ≤ q` with `2 ^ (Nat.clog 2 q + 3) < 2 ^ B` (`3 ≤ B`), running `deg2RoundingProtocol B C q` for
`deg2RoundingRounds C q` `B`-bit `CONGEST` rounds outputs a symmetric matching `M` satisfying
`(q - 1) * W(S) ≤ 2 * q * W(M)`. -/
theorem deg2Rounding_spec {W : Type*} [Fintype W]
    {S : SimpleGraph W} [S.LocallyFinite] (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2)
    {B C q : ℕ} (hB : 3 ≤ B) (hCB : C ≤ 2 ^ B) (hq : 2 ≤ q)
    (hDB : 2 ^ (Nat.clog 2 q + 3) < 2 ^ B)
    {uid : W → ℕ} (huid_inj : Function.Injective uid) (huid_lt : ∀ w, uid w < C)
    {wt : W → ℕ → ℕ} (hwt_symm : SymmPortWeight N wt) (hwt_lt : ∀ w p, wt w p < 2 ^ B)
    (hwt_sum : (∑ u : W, ∑ p : Fin (S.degree u), wt u p.val) < 2 ^ B)
    (hbip : ∃ c : W → Bool, ∀ u v, S.Adj u v → c u ≠ c v) :
    let x : W → Deg2RoundInput := fun u ↦ { uid := uid u, wt := wt u }
    let out := (deg2RoundingProtocol B C q).run N x (deg2RoundingRounds C q)
    SymmEdgeMask N out ∧
    (∀ u, (Finset.univ.filter fun p : Fin (S.degree u) ↦ out u p.val = true).card ≤ 1) ∧
    (q - 1) * (∑ u : W, ∑ p : Fin (S.degree u), wt u p.val) ≤
      2 * q * (∑ u : W, ∑ p : Fin (S.degree u), if out u p.val then wt u p.val else 0) := by
  classical
  intro x out
  set m := Nat.clog 2 q
  set L := 2 ^ (m + 2)
  set D := 2 * L
  have hD_eq : D = 2 ^ (m + 3) := by
    dsimp only [D, L]
    conv_rhs => rw [show m + 3 = (m + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hDB' : D < 2 ^ B := hD_eq ▸ hDB
  have hLB : L < 2 ^ B := lt_of_le_of_lt (by dsimp only [D]; omega) hDB'
  have hD_pos : 1 ≤ D := by
    have : 1 ≤ 2 ^ (m + 2) := Nat.one_le_two_pow
    dsimp only [D, L]; omega
  have hqm : q ≤ 2 ^ m := Nat.le_pow_clog (by omega) q
  have huid_ltB : ∀ w, uid w < 2 ^ B := fun w ↦ lt_of_lt_of_le (huid_lt w) hCB
  let A : W → Bool := (deg2RulingProtocol B C m).run N uid (deg2RulingRounds C m)
  obtain ⟨hsep, hcov⟩ := deg2Ruling_spec N hdeg hB hCB huid_inj huid_lt m
  let xSeg : W → SegCutInput := fun u ↦ { uid := uid u, inA := A u, wt := wt u }
  let keep : W → ℕ → Bool := (segCutProtocol B q L).run N xSeg (segCutRounds L)
  obtain ⟨hsymm, hdiam, hdel_bound⟩ :=
    segCutProtocol_spec N hdeg hB hq hqm hLB huid_inj huid_ltB hwt_symm hwt_lt hsep hcov
  have hbip' : ∃ c : W → Bool, ∀ u v, (maskGraph N hsymm).Adj u v → c u ≠ c v := by
    obtain ⟨c, hc⟩ := hbip
    exact ⟨c, fun u v h ↦ hc u v h.1⟩
  let xMatch : W → Deg2MatchInput := fun u ↦ { uid := uid u, wt := wt u, keep := keep u }
  let out' : W → ℕ → Bool :=
    (deg2BoundedMatchingProtocol B D).run N xMatch (deg2BoundedMatchingRounds D)
  obtain ⟨_, hout'_symm, hout'_match, hout'_wt⟩ :=
    deg2BoundedMatching_spec N hdeg hB hD_pos hDB' huid_inj huid_ltB hwt_symm hsymm hwt_sum
      hbip' hdiam
  have hout_eq : out = out' := by
    funext u
    dsimp only [out, deg2RoundingProtocol, deg2RoundingRounds]
    rw [portSeqCarry_run, portMapIn_run]
    have h12 : (fun w ↦ Deg2MatchInput.mk (x w).uid (x w).wt
        ((portSeqCarry (deg2RulingRounds C m)
          (portMapIn Deg2RoundInput.uid (deg2RulingProtocol B C m))
          (portMapIn (fun p : Deg2RoundInput × Bool ↦ SegCutInput.mk p.1.uid p.2 p.1.wt)
            (segCutProtocol B q L))).run N x (deg2RulingRounds C m + segCutRounds L) w)) =
        xMatch := by
      funext w
      rw [portSeqCarry_run, portMapIn_run]
      have h1 : (fun z ↦ SegCutInput.mk (x z).uid
          ((portMapIn Deg2RoundInput.uid (deg2RulingProtocol B C m)).run N x
            (deg2RulingRounds C m) z) (x z).wt) = xSeg := by
        funext z
        rw [portMapIn_run]
      rw [h1]
    rw [h12]
  rw [hout_eq]
  refine ⟨hout'_symm, hout'_match, ?_⟩
  set Wtot := ∑ u : W, ∑ p : Fin (S.degree u), wt u p.val
  set Wdel := ∑ u : W, ∑ p : Fin (S.degree u), if keep u p.val then 0 else wt u p.val
  set Wkeep := ∑ u : W, ∑ p : Fin (S.degree u), if keep u p.val then wt u p.val else 0
  set Wout := ∑ u : W, ∑ p : Fin (S.degree u), if out' u p.val then wt u p.val else 0
  have hsplit : Wdel + Wkeep = Wtot := by
    dsimp only [Wdel, Wkeep, Wtot]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    cases keep u p.val <;> simp
  have hq_keep : (q - 1) * Wtot ≤ q * Wkeep := by
    have hmul : q * Wdel + q * Wkeep = q * Wtot := by rw [← Nat.mul_add, hsplit]
    have hsub : (q - 1) * Wtot + Wtot = q * Wtot := by
      have : (q - 1) + 1 = q := by omega
      calc (q - 1) * Wtot + Wtot = (q - 1) * Wtot + 1 * Wtot := by simp
        _ = ((q - 1) + 1) * Wtot := (Nat.add_mul _ _ _).symm
        _ = q * Wtot := by rw [this]
    omega
  have h2q : q * Wkeep ≤ 2 * q * Wout := by
    calc q * Wkeep ≤ q * (2 * Wout) := Nat.mul_le_mul_left q hout'_wt
      _ = 2 * q * Wout := by ring
  exact le_trans hq_keep h2q

end Papers.arxiv_2011_10014
