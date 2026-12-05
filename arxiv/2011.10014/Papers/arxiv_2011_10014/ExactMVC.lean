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
public import Papers.arxiv_2011_10014.ExactMVCDefs
public import Papers.arxiv_2011_10014.KonigBfs
public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.Primitives

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2011_10014.BfsAugmentDefs
import Papers.arxiv_2011_10014.MatchingHelpers

/-!
# Exact Bipartite Minimum Vertex Cover in `O(OPT · log OPT)` Deterministic CONGEST Rounds

Formalizes Theorem 1.1 (`thm:exact`) of Salwa Faour and Fabian Kuhn,
*Approximate Bipartite Vertex Cover in the CONGEST Model* (`arXiv:2011.10014`).

## Main definitions

* `Papers.arxiv_2011_10014.exactMVCProtocol`: uniform deterministic `O(log n)`-bit `CONGEST`
  protocol solving exact minimum vertex cover on arbitrary finite bipartite graphs without
  knowing `optMVC G` or a bipartition in advance.

## Main results

* `Papers.arxiv_2011_10014.thm_exact`: Theorem 1.1 (`thm:exact`) — `exactMVCProtocol` uses at
  most `(c_id + 4) * Nat.clog 2 (n + 2)`-bit messages and stabilizes at every vertex to an exact
  minimum vertex cover of `G` within `288 * (optMVC G * Nat.clog 2 (optMVC G + 2) + 1)` rounds.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Message-Bound Invariants for Faithful `O(log n)`-Bit Encoding -/

private theorem depthDBfsAugmentRaw_rootID_lt {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {d U : ℕ} {x : V → LocalBipartiteMatchingInput}
    (hx : ∀ u, (x u).uid < U) :
    ∀ r u, (∀ rid, ((depthDBfsAugmentRaw d).state N x r u).rootID = some rid → rid < U) ∧
      ((depthDBfsAugmentRaw d).state N x r u).uid < U := by
  intro r
  induction r with
  | zero =>
    intro u
    change (∀ rid, (augInit (x u)).rootID = some rid → rid < U) ∧ (augInit (x u)).uid < U
    rw [augInit_eq]
    refine ⟨fun rid h ↦ ?_, hx u⟩
    by_cases hcond : (!(x u).side && (x u).matchedPort.isNone) = true
    · simp only [hcond, ↓reduceIte] at h; exact Option.some.inj h ▸ hx u
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
  | succ r ih =>
    intro u
    rw [depthDBfsAugmentRaw_state_succ]
    rw [augRecv_eq]
    have hmsg_lt : ∀ (p : Fin (G.degree u)) (rid : ℕ),
        augSend d r (G.degree ((N.port u).symm p).1)
          ((depthDBfsAugmentRaw d).state N x r ((N.port u).symm p).1)
          (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩) = AugMsg.root rid →
        rid < U := by
      intro p rid hm
      rw [augSend_eq] at hm
      by_cases hlt : r < d
      · simp only [hlt, ↓reduceIte] at hm
        cases hrt : ((depthDBfsAugmentRaw d).state N x r ((N.port u).symm p).1).rootID with
        | none => rw [hrt] at hm; exact nomatch hm
        | some rid' =>
          rw [hrt] at hm; dsimp only at hm
          by_cases hd : ((depthDBfsAugmentRaw d).state N x r ((N.port u).symm p).1).dist = r
          · simp only [hd, ↓reduceIte] at hm
            by_cases hev : r % 2 = 0
            · simp only [hev, ↓reduceIte] at hm
              split_ifs at hm
              exact (ih ((N.port u).symm p).1).1 rid (by rw [hrt, AugMsg.root.inj hm])
            · simp only [hev, ↓reduceIte] at hm
              split_ifs at hm
              exact (ih ((N.port u).symm p).1).1 rid (by rw [hrt, AugMsg.root.inj hm])
          · simp only [hd, ↓reduceIte] at hm; exact nomatch hm
      · simp only [hlt, ↓reduceIte] at hm
        by_cases h2 : r < 2 * d
        · simp only [h2, ↓reduceIte] at hm; split_ifs at hm
        · simp only [h2, ↓reduceIte] at hm
          by_cases h3 : r < 3 * d
          · simp only [h3, ↓reduceIte] at hm; split_ifs at hm
          · simp only [h3, ↓reduceIte] at hm; exact nomatch hm
    by_cases hlt : r < d
    · simp only [hlt, ↓reduceIte]
      have hfinal : ∀ s' : AugState,
          ((∀ rid, s'.rootID = some rid → rid < U) ∧ s'.uid < U) →
          (∀ rid, (if r + 1 = d then { s' with
            hasPath := s'.side && s'.matchedPort.isNone && s'.rootID.isSome } else s').rootID =
              some rid → rid < U) ∧
          (if r + 1 = d then { s' with
            hasPath := s'.side && s'.matchedPort.isNone && s'.rootID.isSome } else s').uid < U := by
        intro s' hs'
        by_cases he : r + 1 = d <;> simp only [he, ↓reduceIte] <;> exact hs'
      apply hfinal
      by_cases hnone : ((depthDBfsAugmentRaw d).state N x r u).rootID.isNone = true
      · simp only [hnone, ↓reduceIte]
        by_cases hev : r % 2 = 0
        · simp only [hev, ↓reduceIte]
          by_cases hside : ((depthDBfsAugmentRaw d).state N x r u).side = true
          · simp only [hside, ↓reduceIte]
            cases hmin : minAugRoot (G.degree u) _ with
            | none => exact ih u
            | some rp =>
              obtain ⟨hp, hsend⟩ := (minAugRoot_spec (G.degree u) _).1 rp.1 rp.2 hmin
              exact ⟨fun rid h ↦ Option.some.inj h ▸ hmsg_lt ⟨rp.2, hp⟩ rp.1 hsend, (ih u).2⟩
          · simp only [hside, Bool.false_eq_true, ↓reduceIte]; exact ih u
        · simp only [hev, ↓reduceIte]
          by_cases hside : (!((depthDBfsAugmentRaw d).state N x r u).side) = true
          · simp only [hside, ↓reduceIte]
            cases hmin : minAugRoot (G.degree u) _ with
            | none => exact ih u
            | some rp =>
              obtain ⟨hp, hsend⟩ := (minAugRoot_spec (G.degree u) _).1 rp.1 rp.2 hmin
              exact ⟨fun rid h ↦ Option.some.inj h ▸ hmsg_lt ⟨rp.2, hp⟩ rp.1 hsend, (ih u).2⟩
          · simp only [hside, Bool.false_eq_true, ↓reduceIte]; exact ih u
      · simp only [hnone, Bool.false_eq_true, ↓reduceIte]; exact ih u
    · simp only [hlt, ↓reduceIte]
      by_cases h2 : r < 2 * d
      · simp only [h2, ↓reduceIte]
        have hfinalB : ∀ s' : AugState,
            ((∀ rid, s'.rootID = some rid → rid < U) ∧ s'.uid < U) →
            (∀ rid, (if r + 1 = 2 * d then
              { s' with onAugPath := (s'.dist == 0) && s'.hasPath } else s').rootID = some rid →
              rid < U) ∧
            (if r + 1 = 2 * d then
              { s' with onAugPath := (s'.dist == 0) && s'.hasPath } else s').uid < U := by
          intro s' hs'
          by_cases he : r + 1 = 2 * d <;> simp only [he, ↓reduceIte] <;> exact hs'
        apply hfinalB
        split_ifs
        · cases minFlagPort (G.degree u) _ <;> exact ih u
        · exact ih u
      · simp only [h2, ↓reduceIte]
        by_cases h3 : r < 3 * d
        · simp only [h3, ↓reduceIte]
          split_ifs
          · cases ((depthDBfsAugmentRaw d).state N x r u).parentPort with
            | none => exact ih u
            | some p =>
              by_cases hp : p < G.degree u
              · simp only [hp, ↓reduceDIte]
                split_ifs <;> exact ih u
              · simp only [hp, ↓reduceDIte]; exact ih u
          · exact ih u
        · simp only [h3, ↓reduceIte]; exact ih u

private theorem portRepeat_aug_send_valid {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {d U D : ℕ} (hd : 1 ≤ d) {y : V → LocalBipartiteMatchingInput}
    (hy : ∀ u, (y u).uid < U) :
    (∀ r u (p : Fin (G.degree u)),
      ValidExactMsg U D (augToExactMsg
        ((portRepeat (3 * d) (depthDBfsAugmentRaw d)).send r (G.degree u)
          ((portRepeat (3 * d) (depthDBfsAugmentRaw d)).state N y r u) p))) ∧
    (∀ r u, ((portRepeat (3 * d) (depthDBfsAugmentRaw d)).run N y r u).uid < U) := by
  have hblk : ∀ q,
      (∀ u, ((fun z ↦ (depthDBfsAugmentRaw d).run N z (3 * d))^[q] y u).uid < U) ∧
      (∀ rem < 3 * d, ∀ u,
        (portRepeat (3 * d) (depthDBfsAugmentRaw d)).state N y (q * (3 * d) + rem) u =
          (depthDBfsAugmentRaw d).state N
            ((fun z ↦ (depthDBfsAugmentRaw d).run N z (3 * d))^[q] y) rem u) := by
    intro q
    induction q with
    | zero =>
      refine ⟨hy, fun rem hrem u ↦ ?_⟩
      induction rem generalizing u with
      | zero => rw [Nat.zero_mul, Nat.zero_add]; rfl
      | succ k ihk =>
        rw [Nat.zero_mul, Nat.zero_add] at ihk ⊢
        rw [PortProtocol.state_succ, PortProtocol.state_succ]
        change (if (k + 1) % (3 * d) = 0 then _ else
          (depthDBfsAugmentRaw d).recv (k % (3 * d)) (G.degree u)
            ((portRepeat (3 * d) (depthDBfsAugmentRaw d)).state N y k u)
            (fun p ↦ (depthDBfsAugmentRaw d).send (k % (3 * d)) _ _ _)) = _
        simp only [Nat.mod_eq_of_lt (by omega : k < 3 * d),
          show (k + 1) % (3 * d) ≠ 0 by rw [Nat.mod_eq_of_lt hrem]; omega, ↓reduceIte]
        rw [ihk (by omega) u]
        congr 1; funext p; rw [ihk (by omega) ((N.port u).symm p).1]
    | succ q ihq =>
      obtain ⟨hyq, hstq⟩ := ihq
      set yq := (fun z ↦ (depthDBfsAugmentRaw d).run N z (3 * d))^[q] y
      have hyq1 : ∀ u, ((fun z ↦ (depthDBfsAugmentRaw d).run N z (3 * d))^[q + 1] y u).uid < U := by
        intro u; rw [Function.iterate_succ_apply']
        exact (depthDBfsAugmentRaw_rootID_lt N hyq (3 * d) u).2
      have hbase : ∀ u, (portRepeat (3 * d) (depthDBfsAugmentRaw d)).state N y
            ((q + 1) * (3 * d)) u =
          (depthDBfsAugmentRaw d).init (G.degree u)
            ((fun z ↦ (depthDBfsAugmentRaw d).run N z (3 * d))^[q + 1] y u) := by
        intro u
        have h1 : (q + 1) * (3 * d) = (q * (3 * d) + (3 * d - 1)) + 1 := by
          rw [Nat.add_mul, one_mul]; omega
        rw [h1, PortProtocol.state_succ]
        have hm1 : (q * (3 * d) + (3 * d - 1)) % (3 * d) = 3 * d - 1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hm2 : (q * (3 * d) + (3 * d - 1) + 1) % (3 * d) = 0 := by
          rw [show q * (3 * d) + (3 * d - 1) + 1 = (q + 1) * (3 * d) by omega, Nat.mul_mod_left]
        change (if (q * (3 * d) + (3 * d - 1) + 1) % (3 * d) = 0 then
          (depthDBfsAugmentRaw d).init (G.degree u)
            ((depthDBfsAugmentRaw d).output
              ((depthDBfsAugmentRaw d).recv ((q * (3 * d) + (3 * d - 1)) % (3 * d))
                (G.degree u) _ (fun p ↦ (depthDBfsAugmentRaw d).send _ _ _ _)))
          else _) = _
        simp only [hm1, hm2, ↓reduceIte]
        congr 1; rw [Function.iterate_succ_apply']
        change (depthDBfsAugmentRaw d).output _ = (depthDBfsAugmentRaw d).output
          ((depthDBfsAugmentRaw d).state N yq (3 * d) u)
        congr 1
        have ht1 : 3 * d = (3 * d - 1) + 1 := by omega
        conv_rhs => rw [ht1, PortProtocol.state_succ]
        rw [hstq (3 * d - 1) (by omega) u]
        congr 1; funext p; rw [hstq (3 * d - 1) (by omega) ((N.port u).symm p).1]
      refine ⟨hyq1, fun rem hrem u ↦ ?_⟩
      induction rem generalizing u with
      | zero => rw [Nat.add_zero, PortProtocol.state_zero]; exact hbase u
      | succ k ihk =>
        rw [← Nat.add_assoc, PortProtocol.state_succ, PortProtocol.state_succ]
        have hm1 : ((q + 1) * (3 * d) + k) % (3 * d) = k := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hm2 : ((q + 1) * (3 * d) + k + 1) % (3 * d) ≠ 0 := by
          rw [show (q + 1) * (3 * d) + k + 1 = (k + 1) + (q + 1) * (3 * d) by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]; omega
        change (if ((q + 1) * (3 * d) + k + 1) % (3 * d) = 0 then _ else
          (depthDBfsAugmentRaw d).recv (((q + 1) * (3 * d) + k) % (3 * d))
            (G.degree u) _ (fun p ↦ (depthDBfsAugmentRaw d).send _ _ _ _)) = _
        simp only [hm1, hm2, ↓reduceIte]
        rw [ihk (by omega) u]
        congr 1; funext p; rw [ihk (by omega) ((N.port u).symm p).1]
  have hst_inv : ∀ r u,
      (∀ rid, ((portRepeat (3 * d) (depthDBfsAugmentRaw d)).state N y r u).rootID = some rid →
        rid < U) ∧
      ((portRepeat (3 * d) (depthDBfsAugmentRaw d)).state N y r u).uid < U := by
    intro r u
    have hr_eq : r = r / (3 * d) * (3 * d) + r % (3 * d) := (Nat.div_add_mod' r (3 * d)).symm
    rw [hr_eq, (hblk (r / (3 * d))).2 (r % (3 * d)) (Nat.mod_lt r (by omega)) u]
    exact depthDBfsAugmentRaw_rootID_lt N (hblk (r / (3 * d))).1 (r % (3 * d)) u
  refine ⟨fun r u p ↦ ?_, fun r u ↦ (hst_inv r u).2⟩
  change ValidExactMsg U D (augToExactMsg (augSend d (r % (3 * d)) (G.degree u) _ p))
  rw [augSend_eq]
  by_cases h1 : r % (3 * d) < d
  · simp only [h1, ↓reduceIte]
    cases hrt : ((portRepeat (3 * d) (depthDBfsAugmentRaw d)).state N y r u).rootID with
    | none => trivial
    | some rid =>
      dsimp only
      by_cases hd1 : ((portRepeat (3 * d) (depthDBfsAugmentRaw d)).state N y r u).dist =
          r % (3 * d)
      · simp only [hd1, ↓reduceIte]
        split_ifs
        · exact (hst_inv r u).1 rid hrt
        · trivial
        · exact (hst_inv r u).1 rid hrt
        · trivial
      · simp only [hd1, ↓reduceIte]; trivial
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r % (3 * d) < 2 * d
    · simp only [h2, ↓reduceIte]; split_ifs <;> trivial
    · simp only [h2, ↓reduceIte]
      by_cases h3 : r % (3 * d) < 3 * d
      · simp only [h3, ↓reduceIte]; split_ifs <;> trivial
      · simp only [h3, ↓reduceIte]; trivial

private theorem augScheduleProto_output_eq (m e : ℕ) :
    (augScheduleProto m e).output = augFlipOutput := by
  induction e <;> rfl

private theorem augScheduleProto_send_valid {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {m e U D : ℕ} (hm : 0 < m) {x : V → LocalBipartiteMatchingInput}
    (hx : ∀ u, (x u).uid < U) :
    (∀ r u (p : Fin (G.degree u)),
      ValidExactMsg U D (augToExactMsg
        ((augScheduleProto m e).send r (G.degree u)
          ((augScheduleProto m e).state N x r u) p))) ∧
    (∀ r u, ((augScheduleProto m e).run N x r u).uid < U) := by
  induction e with
  | zero => exact portRepeat_aug_send_valid N (by decide) hx
  | succ e ihe =>
    have ht1 : 0 < augScheduleRounds m e := augScheduleRounds_pos m e hm
    have hd1 : 1 ≤ augPhaseDepth (e + 1) := one_le_augPhaseDepth (e + 1)
    have h2 := portRepeat_aug_send_valid (D := D) N hd1 (ihe.2 (augScheduleRounds m e))
    refine ⟨fun r u p ↦ ?_, fun r u ↦ ?_⟩
    · by_cases hr : r < augScheduleRounds m e
      · rw [augScheduleProto_succ, portAppend_state_lt N _ _ x hr u]
        change ValidExactMsg U D (augToExactMsg (if r < augScheduleRounds m e then _ else _))
        simp only [hr, ↓reduceIte]
        exact ihe.1 r u p
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (by omega : augScheduleRounds m e ≤ r)
        rw [augScheduleProto_succ, portAppend_state_ge_of_pos N _ ht1 _ x s u]
        change ValidExactMsg U D (augToExactMsg
          (if augScheduleRounds m e + s < augScheduleRounds m e then _ else _))
        simp only [show ¬ augScheduleRounds m e + s < augScheduleRounds m e by omega,
          ↓reduceIte, Nat.add_sub_cancel_left]
        exact h2.1 s u p
    · by_cases hr : r < augScheduleRounds m e
      · change (augFlipOutput ((augScheduleProto m (e + 1)).state N x r u)).uid < U
        rw [augScheduleProto_succ, portAppend_state_lt N _ _ x hr u]
        have hprev := ihe.2 r u
        rwa [PortProtocol.run, augScheduleProto_output_eq] at hprev
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (by omega : augScheduleRounds m e ≤ r)
        rw [augScheduleProto_succ, portAppend_run_of_pos N _ ht1 _ x s]
        exact h2.2 s u

private theorem bfsTreeRawProtocol_send_valid {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {U : ℕ} (huid : ∀ u, uid u < U)
    (r : ℕ) (u : V) :
    (bfsTreeRawProtocol.state N uid r u).bestID < U ∧
    (bfsTreeRawProtocol.state N uid r u).depth ≤ r := by
  induction r generalizing u with
  | zero => exact ⟨huid u, le_rfl⟩
  | succ r ih =>
    rw [PortProtocol.state_succ]
    change (bfsUpdate (bfsTreeRawProtocol.state N uid r u) (G.degree u) _).bestID < U ∧
      (bfsUpdate (bfsTreeRawProtocol.state N uid r u) (G.degree u) _).depth ≤ r + 1
    rw [bfsUpdate_eq_foldl]
    have hfold : ∀ (l : List (Fin (G.degree u))) (acc : BFSState),
        acc.bestID < U → acc.depth ≤ r + 1 →
        (l.foldl (fun a p ↦
          let m : BFSMsg := {
            bestID := (bfsTreeRawProtocol.state N uid r ((N.port u).symm p).1).bestID
            depth := (bfsTreeRawProtocol.state N uid r ((N.port u).symm p).1).depth }
          if bfsBetter m.bestID (m.depth + 1) a.bestID a.depth then
            { bestID := m.bestID, depth := m.depth + 1, parentPort := some p.val }
          else a) acc).bestID < U ∧
        (l.foldl (fun a p ↦
          let m : BFSMsg := {
            bestID := (bfsTreeRawProtocol.state N uid r ((N.port u).symm p).1).bestID
            depth := (bfsTreeRawProtocol.state N uid r ((N.port u).symm p).1).depth }
          if bfsBetter m.bestID (m.depth + 1) a.bestID a.depth then
            { bestID := m.bestID, depth := m.depth + 1, parentPort := some p.val }
          else a) acc).depth ≤ r + 1 := by
      intro l
      induction l with
      | nil => intro acc hb hd; exact ⟨hb, hd⟩
      | cons p ps ihp =>
        intro acc hb hd
        rw [List.foldl_cons]
        dsimp only
        obtain ⟨hnb1, hnb2⟩ := ih ((N.port u).symm p).1
        split_ifs
        · exact ihp _ hnb1 (Nat.succ_le_succ hnb2)
        · exact ihp _ hb hd
    obtain ⟨hu1, hu2⟩ := ih u
    exact hfold (List.finRange (G.degree u)) _ hu1 (by omega)

/-! ### Exact Single-Epoch and Multi-Epoch Specifications -/

private theorem exactStage7_output_latched (st : ExactState) {b : Bool}
    (hb : st.io.latched = some b) :
    (exactStage7.output st).latched = some b := by
  change (st.io.latched.orElse _) = some b
  rw [hb]; rfl

private theorem exactEpochRaw_output_eq (e : ℕ) :
    (exactEpochRaw e).output = exactStage7.output := rfl

private theorem exactScheduleRaw_output_eq (E : ℕ) :
    (exactScheduleRaw E).output = exactStage7.output := by
  induction E <;> rfl

private theorem exactEpochRaw_run_decomp {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (e : ℕ) (x : V → ExactIO) :
    let m := 2 ^ e
    let x1 := exactStage1.run N x (2 * m)
    let x2 := exactStage2.run N x1 1
    let x3 := exactStage3.run N x2 (4 * m)
    let x4 := (exactStage4 e).run N x3 (augScheduleRounds m e)
    let x5 := exactStage5.run N x4 (2 * m + 1)
    let x6 := exactStage6.run N x5 1
    (exactEpochRaw e).run N x (exactEpochLen e) = exactStage7.run N x6 (4 * m) := by
  have hm : 0 < 2 ^ e := pow_pos two_pos e
  have h4 : 0 < augScheduleRounds (2 ^ e) e := augScheduleRounds_pos (2 ^ e) e hm
  rw [exactEpochRaw_eq, exactEpochLen_eq]
  rw [portAppend_run_of_pos N _ (by omega),
    portAppend_run_of_pos N _ (by omega),
    portAppend_run_of_pos N _ (by omega),
    portAppend_run_of_pos N _ h4,
    portAppend_run_of_pos N _ (by omega),
    portAppend_run_of_pos N _ (by omega)]

private theorem exactStage1_state {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → ExactIO) (r : ℕ) (u : V) :
    exactStage1.state N x r u =
      { io := x u, sub := .bfs (bfsTreeRawProtocol.state N (fun v ↦ (x v).uid) r u) } :=
  portLift_state N _ _ _ (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) _ bfsTreeRawProtocol x r u

private theorem exactStage1_run {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → ExactIO) (r : ℕ) (u : V) :
    exactStage1.run N x r u =
      { (x u) with
        bfsBest := (bfsTreeRawProtocol.state N (fun v ↦ (x v).uid) r u).bestID
        bfsDepth := (bfsTreeRawProtocol.state N (fun v ↦ (x v).uid) r u).depth } :=
  portLift_run N _ _ _ (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) _ bfsTreeRawProtocol x r u

private theorem exactStage2_state {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → ExactIO) (r : ℕ) (u : V) :
    exactStage2.state N x r u =
      { io := x u
        sub := .idCheck (idCheckRaw.state N (fun v ↦ (x v).bfsBest) r u).1
          (idCheckRaw.state N (fun v ↦ (x v).bfsBest) r u).2 } :=
  portLift_state N _ _ _ (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) _ idCheckRaw x r u

private theorem exactStage2_run {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → ExactIO) (r : ℕ) (u : V) :
    exactStage2.run N x r u =
      { (x u) with bfsOk := idCheckRaw.run N (fun v ↦ (x v).bfsBest) r u } :=
  portLift_run N _ _ _ (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) _ idCheckRaw x r u

private theorem exactStage3_state {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → ExactIO) (r : ℕ) (u : V) :
    exactStage3.state N x r u =
      { io := x u, sub := .flood (orFloodProtocol.state N (fun v ↦ !(x v).bfsOk) r u) } :=
  portLift_state N _ _ _ (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) _ orFloodProtocol x r u

private theorem exactStage3_run {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → ExactIO) (r : ℕ) (u : V) :
    exactStage3.run N x r u =
      { (x u) with bfsOk := !orFloodProtocol.run N (fun v ↦ !(x v).bfsOk) r u } :=
  portLift_run N _ _ _ (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) _ orFloodProtocol x r u

private theorem exactStage4_state {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (e : ℕ) (x : V → ExactIO) (r : ℕ) (u : V) :
    (exactStage4 e).state N x r u =
      ⟨x u, .aug ((augScheduleProto (2 ^ e) e).state N
        (fun v ↦ LocalBipartiteMatchingInput.mk (x v).uid (decide ((x v).bfsDepth % 2 = 1)) none)
        r u)⟩ :=
  portLift_state N _ _ _ (fun _ ↦ rfl) augToExactMsg exactToAugMsg
    exactToAugMsg_augToExactMsg _ (augScheduleProto (2 ^ e) e) x r u

private theorem exactStage4_run {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (e : ℕ) (x : V → ExactIO) (r : ℕ) (u : V) :
    (exactStage4 e).run N x r u =
      { (x u) with
        matchedPort := ((augScheduleProto (2 ^ e) e).run N
          (fun v ↦ LocalBipartiteMatchingInput.mk (x v).uid (decide ((x v).bfsDepth % 2 = 1)) none)
          r u).matchedPort } :=
  portLift_run N _ _ _ (fun _ ↦ rfl) augToExactMsg exactToAugMsg
    exactToAugMsg_augToExactMsg _ (augScheduleProto (2 ^ e) e) x r u

private theorem exactStage5_state {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → ExactIO) (r : ℕ) (u : V) :
    exactStage5.state N x r u =
      let s := konigBfsRaw.state N (fun v ↦ (decide ((x v).bfsDepth % 2 = 1), (x v).matchedPort))
        r u
      ⟨x u, ExactSubState.konigBfs s.1 s.2.1 s.2.2⟩ :=
  portLift_state N _ _ _ (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) _ konigBfsRaw x r u

private theorem exactStage5_run {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → ExactIO) (r : ℕ) (u : V) :
    exactStage5.run N x r u =
      { (x u) with
        konigReached := konigBfsRaw.run N
          (fun v ↦ (decide ((x v).bfsDepth % 2 = 1), (x v).matchedPort)) r u } :=
  portLift_run N _ _ _ (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) _ konigBfsRaw x r u

private theorem exactStage6_state {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → ExactIO) (r : ℕ) (u : V) :
    exactStage6.state N x r u =
      let s := konigCheckRaw.state N
        (fun v ↦ (decide ((x v).bfsDepth % 2 = 1), (x v).matchedPort, (x v).konigReached)) r u
      ⟨x u, ExactSubState.konigCheck s.1 s.2.1 s.2.2.1 s.2.2.2⟩ :=
  portLift_state N _ _ _ (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) _ konigCheckRaw x r u

private theorem exactStage6_run {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → ExactIO) (r : ℕ) (u : V) :
    exactStage6.run N x r u =
      { (x u) with
        konigOk := konigCheckRaw.run N
          (fun v ↦ (decide ((x v).bfsDepth % 2 = 1), (x v).matchedPort,
            (x v).konigReached)) r u } :=
  portLift_run N _ _ _ (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) _ konigCheckRaw x r u

private theorem exactStage7_state {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → ExactIO) (r : ℕ) (u : V) :
    exactStage7.state N x r u =
      { io := x u, sub := .flood (orFloodProtocol.state N (fun v ↦ !(x v).konigOk) r u) } :=
  portLift_state N _ _ _ (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) _ orFloodProtocol x r u

private theorem exactStage7_run {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → ExactIO) (r : ℕ) (u : V) :
    exactStage7.run N x r u =
      let fl := orFloodProtocol.run N (fun v ↦ !(x v).konigOk) r u
      let ok := (x u).bfsOk && !fl
      let side := decide ((x u).bfsDepth % 2 = 1)
      let dec := if !side then !(x u).konigReached else (x u).konigReached
      { (x u) with
        konigOk := !fl
        latched := (x u).latched.orElse fun _ ↦ if ok then some dec else none } :=
  portLift_run N _ _ _ (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) _ orFloodProtocol x r u

private theorem portAppend_send_lt {I S M : Type*} (P₁ : PortProtocol I S M I) (t₁ : ℕ)
    (P₂ : PortProtocol I S M I) {r d : ℕ} (h : r < t₁) (s : S) (p : Fin d) :
    (portAppend P₁ t₁ P₂).send r d s p = P₁.send r d s p := by
  change (if r < t₁ then P₁.send r d s p else P₂.send (r - t₁) d s p) = P₁.send r d s p
  simp only [h, ↓reduceIte]

private theorem portAppend_send_add {I S M : Type*} (P₁ : PortProtocol I S M I) (t₁ : ℕ)
    (P₂ : PortProtocol I S M I) (s_r d : ℕ) (s : S) (p : Fin d) :
    (portAppend P₁ t₁ P₂).send (t₁ + s_r) d s p = P₂.send s_r d s p := by
  change (if t₁ + s_r < t₁ then _ else P₂.send (t₁ + s_r - t₁) d s p) = _
  simp only [show ¬ t₁ + s_r < t₁ by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem exactEpochRaw_invariants {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (e : ℕ) {U D : ℕ} (hD : 2 * 2 ^ e ≤ D) {x : V → ExactIO}
    (huid : ∀ u, (x u).uid < U) :
    (∀ r < exactEpochLen e, ∀ u (p : Fin (G.degree u)),
      ValidExactMsg U D
        ((exactEpochRaw e).send r (G.degree u) ((exactEpochRaw e).state N x r u) p)) ∧
    (∀ r u, ((exactEpochRaw e).state N x r u).io.uid = (x u).uid) ∧
    (∀ r u b, (x u).latched = some b →
      ((exactEpochRaw e).state N x r u).io.latched = some b ∧
      ((exactEpochRaw e).run N x r u).latched = some b) := by
  set m := 2 ^ e
  have hm : 0 < m := pow_pos two_pos e
  have ht4 : 0 < augScheduleRounds m e := augScheduleRounds_pos m e hm
  set x1 := exactStage1.run N x (2 * m)
  set x2 := exactStage2.run N x1 1
  set x3 := exactStage3.run N x2 (4 * m)
  set x4 := (exactStage4 e).run N x3 (augScheduleRounds m e)
  set x5 := exactStage5.run N x4 (2 * m + 1)
  set x6 := exactStage6.run N x5 1
  have h1_io : ∀ u, (x1 u).uid = (x u).uid ∧ (x1 u).latched = (x u).latched ∧
      (x1 u).bfsBest < U := fun u ↦ by
    dsimp only [x1]; rw [exactStage1_run]
    exact ⟨rfl, rfl, (bfsTreeRawProtocol_send_valid N (uid := fun v ↦ (x v).uid) huid (2 * m) u).1⟩
  have h2_io : ∀ u, (x2 u).uid = (x u).uid ∧ (x2 u).latched = (x u).latched := fun u ↦ by
    dsimp only [x2]; rw [exactStage2_run]; exact ⟨(h1_io u).1, (h1_io u).2.1⟩
  have h3_io : ∀ u, (x3 u).uid = (x u).uid ∧ (x3 u).latched = (x u).latched := fun u ↦ by
    dsimp only [x3]; rw [exactStage3_run]; exact ⟨(h2_io u).1, (h2_io u).2⟩
  have h4_io : ∀ u, (x4 u).uid = (x u).uid ∧ (x4 u).latched = (x u).latched := fun u ↦ by
    dsimp only [x4]; rw [exactStage4_run]; exact ⟨(h3_io u).1, (h3_io u).2⟩
  have h5_io : ∀ u, (x5 u).uid = (x u).uid ∧ (x5 u).latched = (x u).latched := fun u ↦ by
    dsimp only [x5]; rw [exactStage5_run]; exact ⟨(h4_io u).1, (h4_io u).2⟩
  have h6_io : ∀ u, (x6 u).uid = (x u).uid ∧ (x6 u).latched = (x u).latched := fun u ↦ by
    dsimp only [x6]; rw [exactStage6_run]; exact ⟨(h5_io u).1, (h5_io u).2⟩
  have hstage : ∀ r u,
      ((exactEpochRaw e).state N x r u).io.uid = (x u).uid ∧
      ((exactEpochRaw e).state N x r u).io.latched = (x u).latched ∧
      (r < exactEpochLen e → ∀ p : Fin (G.degree u),
        ValidExactMsg U D
          ((exactEpochRaw e).send r (G.degree u) ((exactEpochRaw e).state N x r u) p)) := by
    intro r u
    rw [exactEpochRaw_eq]
    have h2e : 2 ^ e = m := rfl
    simp only [h2e]
    by_cases h1 : r < 2 * m
    · rw [portAppend_state_lt N _ _ x h1 u]
      have hst := exactStage1_state N x r u
      refine ⟨by rw [hst], by rw [hst], fun _ p ↦ ?_⟩
      rw [portAppend_send_lt _ _ _ h1, hst]
      obtain ⟨hb1, hb2⟩ := bfsTreeRawProtocol_send_valid N (uid := fun v ↦ (x v).uid) huid r u
      exact ⟨hb1, le_trans hb2 (by omega)⟩
    · obtain ⟨r1, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 * m ≤ r)
      rw [portAppend_state_ge_of_pos N _ (by omega : 0 < 2 * m) _ x r1 u]
      by_cases h2 : r1 < 1
      · rw [portAppend_state_lt N _ _ x1 h2 u]
        have hst := exactStage2_state N x1 r1 u
        refine ⟨by rw [hst]; exact (h1_io u).1, by rw [hst]; exact (h1_io u).2.1, fun _ p ↦ ?_⟩
        rw [portAppend_send_add, portAppend_send_lt _ _ _ h2, hst]
        have hr0 : r1 = 0 := by omega
        subst hr0
        exact (h1_io u).2.2
      · obtain ⟨r2, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ r1)
        rw [portAppend_state_ge_of_pos N _ (by omega : 0 < 1) _ x1 r2 u]
        by_cases h3 : r2 < 4 * m
        · rw [portAppend_state_lt N _ _ x2 h3 u]
          have hst := exactStage3_state N x2 r2 u
          refine ⟨by rw [hst]; exact (h2_io u).1, by rw [hst]; exact (h2_io u).2, fun _ p ↦ ?_⟩
          rw [portAppend_send_add, portAppend_send_add, portAppend_send_lt _ _ _ h3]
          trivial
        · obtain ⟨r3, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 * m ≤ r2)
          rw [portAppend_state_ge_of_pos N _ (by omega : 0 < 4 * m) _ x2 r3 u]
          by_cases h4 : r3 < augScheduleRounds m e
          · rw [portAppend_state_lt N _ _ x3 h4 u]
            have hst := exactStage4_state N e x3 r3 u
            refine ⟨by rw [hst]; exact (h3_io u).1, by rw [hst]; exact (h3_io u).2, fun _ p ↦ ?_⟩
            rw [portAppend_send_add, portAppend_send_add, portAppend_send_add,
              portAppend_send_lt _ _ _ h4, hst]
            exact (augScheduleProto_send_valid N hm
              (fun v ↦ by simpa only [h3_io v] using huid v)).1 r3 u p
          · obtain ⟨r4, rfl⟩ := Nat.exists_eq_add_of_le (by omega : augScheduleRounds m e ≤ r3)
            rw [portAppend_state_ge_of_pos N _ ht4 _ x3 r4 u]
            by_cases h5 : r4 < 2 * m + 1
            · rw [portAppend_state_lt N _ _ x4 h5 u]
              have hst := exactStage5_state N x4 r4 u
              refine ⟨by rw [hst]; exact (h4_io u).1, by rw [hst]; exact (h4_io u).2, fun _ p ↦ ?_⟩
              rw [portAppend_send_add, portAppend_send_add, portAppend_send_add,
                portAppend_send_add, portAppend_send_lt _ _ _ h5]
              trivial
            · obtain ⟨r5, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 * m + 1 ≤ r4)
              rw [portAppend_state_ge_of_pos N _ (by omega : 0 < 2 * m + 1) _ x4 r5 u]
              by_cases h6 : r5 < 1
              · rw [portAppend_state_lt N _ _ x5 h6 u]
                have hst := exactStage6_state N x5 r5 u
                refine ⟨by rw [hst]; exact (h5_io u).1, by rw [hst]; exact (h5_io u).2,
                  fun _ p ↦ ?_⟩
                rw [portAppend_send_add, portAppend_send_add, portAppend_send_add,
                  portAppend_send_add, portAppend_send_add, portAppend_send_lt _ _ _ h6]
                trivial
              · obtain ⟨r6, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ r5)
                rw [portAppend_state_ge_of_pos N _ (by omega : 0 < 1) _ x5 r6 u]
                have hst := exactStage7_state N x6 r6 u
                refine ⟨by rw [hst]; exact (h6_io u).1, by rw [hst]; exact (h6_io u).2,
                  fun _ p ↦ ?_⟩
                rw [portAppend_send_add, portAppend_send_add, portAppend_send_add,
                  portAppend_send_add, portAppend_send_add, portAppend_send_add]
                trivial
  refine ⟨fun r hr u p ↦ (hstage r u).2.2 hr p, fun r u ↦ (hstage r u).1, fun r u b hb ↦ ?_⟩
  have hst_lat : ((exactEpochRaw e).state N x r u).io.latched = some b :=
    (hstage r u).2.1.trans hb
  refine ⟨hst_lat, ?_⟩
  rw [PortProtocol.run, exactEpochRaw_output_eq]
  exact exactStage7_output_latched _ hst_lat

private theorem exactEpochRaw_component_spec {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {uid : V → ℕ} (huid : Function.Injective uid)
    (hbip : G.IsBipartite) (e : ℕ) {x : V → ExactIO} (hx_uid : ∀ u, (x u).uid = uid u)
    (c : G.ConnectedComponent) (hx_none : ∀ v : c.supp, (x v.1).latched = none) :
    let x' := (exactEpochRaw e).run N x (exactEpochLen e)
    ((∀ v : c.supp, (x' v.1).latched = none) ∨
      ∃ dec : c.supp → Bool,
        (∀ v : c.supp, (x' v.1).latched = some (dec v)) ∧
        (G.induce c.supp).IsVertexCover {v : c.supp | dec v = true} ∧
        ({v : c.supp | dec v = true} : Set c.supp).ncard = optMVC (G.induce c.supp)) ∧
    (optMVC (G.induce c.supp) ≤ 2 ^ e → ∀ v : c.supp, ((x' v.1).latched).isSome = true) := by
  classical
  let _ := Fintype.ofFinite V
  set m := 2 ^ e
  set x1 := exactStage1.run N x (2 * m)
  set x2 := exactStage2.run N x1 1
  set x3 := exactStage3.run N x2 (4 * m)
  set x4 := (exactStage4 e).run N x3 (augScheduleRounds m e)
  set x5 := exactStage5.run N x4 (2 * m + 1)
  set x6 := exactStage6.run N x5 1
  set x7 := exactStage7.run N x6 (4 * m)
  have hrun_eq : (exactEpochRaw e).run N x (exactEpochLen e) = x7 :=
    exactEpochRaw_run_decomp N e x
  set sB := bfsTreeRawProtocol.state N uid (2 * m)
  have hx1 : ∀ u, x1 u = { (x u) with bfsBest := (sB u).bestID, bfsDepth := (sB u).depth } :=
    fun u ↦ by
      have hcomp : (fun v ↦ (x v).uid) = uid := funext hx_uid
      change exactStage1.run N x (2 * m) u = _
      rw [exactStage1_run, hcomp]
  set bfsBad := fun v ↦ !idCheckRaw.run N (fun z ↦ (sB z).bestID) 1 v
  have hx2 : ∀ u, x2 u = { (x1 u) with bfsOk := !bfsBad u } := fun u ↦ by
    have hcomp : (fun v ↦ (x1 v).bfsBest) = (fun v ↦ (sB v).bestID) := funext fun v ↦ by rw [hx1 v]
    change exactStage2.run N x1 1 u = _
    rw [exactStage2_run, hcomp]; simp only [bfsBad, Bool.not_not]
  have hx3 : ∀ u, x3 u = { (x2 u) with bfsOk := !orFloodProtocol.run N bfsBad (4 * m) u } :=
    fun u ↦ by
      have hcomp : (fun v ↦ !(x2 v).bfsOk) = bfsBad := funext fun v ↦ by rw [hx2 v]; simp
      change exactStage3.run N x2 (4 * m) u = _
      rw [exactStage3_run, hcomp]
  set side : V → Bool := fun u ↦ decide ((sB u).depth % 2 = 1)
  set xM_in : V → LocalBipartiteMatchingInput :=
    fun u ↦ { uid := uid u, side := side u, matchedPort := none }
  set xM_out := (augScheduleProto m e).run N xM_in (augScheduleRounds m e)
  have hx4 : ∀ u, x4 u = { (x3 u) with matchedPort := (xM_out u).matchedPort } := fun u ↦ by
    have hcomp : (fun v ↦ LocalBipartiteMatchingInput.mk (x3 v).uid
        (decide ((x3 v).bfsDepth % 2 = 1)) none) = xM_in :=
      funext fun v ↦ by rw [hx3 v, hx2 v, hx1 v, hx_uid v]
    change (exactStage4 e).run N x3 (augScheduleRounds m e) u = _
    rw [exactStage4_run, hcomp]
  set reached := konigBfsRaw.run N (fun w ↦ (side w, (xM_out w).matchedPort)) (2 * m + 1)
  have hx5 : ∀ u, x5 u = { (x4 u) with konigReached := reached u } := fun u ↦ by
    have hcomp : (fun v ↦ (decide ((x4 v).bfsDepth % 2 = 1), (x4 v).matchedPort)) =
        (fun w ↦ (side w, (xM_out w).matchedPort)) :=
      funext fun v ↦ by rw [hx4 v, hx3 v, hx2 v, hx1 v]
    change exactStage5.run N x4 (2 * m + 1) u = _
    rw [exactStage5_run, hcomp]
  set kBad := fun v ↦ !konigCheckRaw.run N
    (fun w ↦ (side w, (xM_out w).matchedPort, reached w)) 1 v
  have hx6 : ∀ u, x6 u = { (x5 u) with konigOk := !kBad u } := fun u ↦ by
    have hcomp : (fun v ↦ (decide ((x5 v).bfsDepth % 2 = 1), (x5 v).matchedPort,
        (x5 v).konigReached)) = (fun w ↦ (side w, (xM_out w).matchedPort, reached w)) :=
      funext fun v ↦ by rw [hx5 v, hx4 v, hx3 v, hx2 v, hx1 v]
    change exactStage6.run N x5 1 u = _
    rw [exactStage6_run, hcomp]; simp only [kBad, Bool.not_not]
  have hx7_lat : ∀ v : c.supp, (x7 v.1).latched =
      if !orFloodProtocol.run N bfsBad (4 * m) v.1 && !orFloodProtocol.run N kBad (4 * m) v.1 then
        some (if !side v.1 then !reached v.1 else reached v.1)
      else none := fun v ↦ by
    have hcomp : (fun w ↦ !(x6 w).konigOk) = kBad := funext fun w ↦ by rw [hx6 w]; simp
    change (exactStage7.run N x6 (4 * m) v.1).latched = _
    rw [exactStage7_run, hcomp]
    dsimp only
    rw [hx6 v.1, hx5 v.1, hx4 v.1, hx3 v.1, hx2 v.1, hx1 v.1, hx_none v]
    rfl
  dsimp only
  rw [hrun_eq]
  have hreach_c : ∀ v w : c.supp, G.Reachable v.1 w.1 := fun v w ↦ by
    rw [← ConnectedComponent.eq]
    exact ((ConnectedComponent.mem_supp_iff c v.1).1 v.2).trans
      ((ConnectedComponent.mem_supp_iff c w.1).1 w.2).symm
  have hcert : (∃ v0 : c.supp,
      orFloodProtocol.run N bfsBad (4 * m) v0.1 = false ∧
      orFloodProtocol.run N kBad (4 * m) v0.1 = false) →
      ∃ dec : c.supp → Bool,
        (∀ v : c.supp, (x7 v.1).latched = some (dec v)) ∧
        (G.induce c.supp).IsVertexCover {v : c.supp | dec v = true} ∧
        ({v : c.supp | dec v = true} : Set c.supp).ncard = optMVC (G.induce c.supp) := by
    rintro ⟨v0, hbfs0, hk0⟩
    obtain ⟨hbfs_all, hside_bip⟩ := bfsCheck_sound N huid hbip m v0.1 hbfs0
    have hbip_c : ∀ a b : c.supp, (G.induce c.supp).Adj a b → side a.1 ≠ side b.1 :=
      fun a b hab ↦ hside_bip a.1 b.1 (hreach_c v0 a) hab
    have hk_local : ∀ w : c.supp, kBad w.1 = false := by
      intro w
      have hdist : G.edist w.1 v0.1 ≤ 4 * m := by
        rw [SimpleGraph.edist_comm]; exact (hbfs_all w.1 (hreach_c v0 w)).1
      by_contra hne
      have hT : kBad w.1 = true := by cases h : kBad w.1 <;> [exact absurd h hne; rfl]
      have := (orFloodProtocol_run_eq_true_iff N kBad (4 * m) v0.1).2 ⟨w.1, hdist, hT⟩
      rw [this] at hk0; exact nomatch hk0
    have hk_all : ∀ w : c.supp, orFloodProtocol.run N kBad (4 * m) w.1 = false := by
      intro w
      by_contra hne
      have hT : orFloodProtocol.run N kBad (4 * m) w.1 = true := by
        cases h : orFloodProtocol.run N kBad (4 * m) w.1 <;> [exact absurd h hne; rfl]
      obtain ⟨z, hzw, hkz⟩ := (orFloodProtocol_run_eq_true_iff N kBad (4 * m) w.1).1 hT
      have hz_mem : z ∈ c.supp := by
        have hrz : G.Reachable z w.1 :=
          SimpleGraph.edist_ne_top_iff_reachable.1 fun ht ↦ by
            have hle : G.edist z w.1 ≤ ((4 * m : ℕ) : ℕ∞) := by simpa using hzw
            rw [ht] at hle; exact absurd hle (not_le.2 (ENat.natCast_lt_top (4 * m)))
        rw [ConnectedComponent.mem_supp_iff]
        exact (ConnectedComponent.eq.2 hrz).trans ((ConnectedComponent.mem_supp_iff c w.1).1 w.2)
      rw [hk_local ⟨z, hz_mem⟩] at hkz; exact nomatch hkz
    set Nc := componentPortNumbering N c
    have hxM_comp : ∀ v : c.supp,
        (augScheduleProto m e).run Nc (fun w : c.supp ↦ xM_in w.1) (augScheduleRounds m e) v =
          xM_out v.1 := fun v ↦ portProtocol_run_component N c _ xM_in (augScheduleRounds m e) v
    have hval_c := augScheduleProto_valid Nc (uid := fun v ↦ uid v.1) hbip_c m e
    have hval_c' : IsValidBipartiteMatchingInput Nc (fun v ↦ uid v.1) (fun v ↦ side v.1)
        (matchingOfPorts Nc (fun v ↦ (xM_out v.1).matchedPort)) (fun v ↦ xM_out v.1) := by
      have hfun : (augScheduleProto m e).run Nc (fun w : c.supp ↦ xM_in w.1)
          (augScheduleRounds m e) = fun v ↦ xM_out v.1 := funext hxM_comp
      simpa only [xM_in, hfun] using hval_c
    have hreach_comp : ∀ v : c.supp,
        konigBfsRaw.run Nc (fun w : c.supp ↦ (side w.1, (xM_out w.1).matchedPort)) (2 * m + 1) v =
          reached v.1 := fun v ↦
      portProtocol_run_component N c konigBfsRaw (fun w ↦ (side w, (xM_out w).matchedPort))
        (2 * m + 1) v
    have hkcheck_c : ∀ v : c.supp, konigCheckRaw.run Nc
        (fun w : c.supp ↦ (side w.1, (xM_out w.1).matchedPort,
          konigBfsRaw.run Nc (fun z : c.supp ↦ (side z.1, (xM_out z.1).matchedPort))
            (2 * m + 1) w)) 1 v = true := by
      intro v
      have hfun : (fun w : c.supp ↦ (side w.1, (xM_out w.1).matchedPort,
          konigBfsRaw.run Nc (fun z : c.supp ↦ (side z.1, (xM_out z.1).matchedPort))
            (2 * m + 1) w)) =
          (fun w : c.supp ↦ (side w.1, (xM_out w.1).matchedPort, reached w.1)) :=
        funext fun w ↦ by rw [hreach_comp w]
      rw [hfun, portProtocol_run_component N c konigCheckRaw
        (fun w ↦ (side w, (xM_out w).matchedPort, reached w)) 1 v]
      have hloc := hk_local v
      dsimp only [kBad] at hloc
      cases h : konigCheckRaw.run N (fun w ↦ (side w, (xM_out w).matchedPort, reached w)) 1 v.1
      · rw [h] at hloc; exact nomatch hloc
      · rfl
    have hksound := konigBfs_sound Nc hval_c' (2 * m + 1) hkcheck_c
    refine ⟨fun v ↦ if !side v.1 then !reached v.1 else reached v.1, fun v ↦ ?_, ?_⟩
    · rw [hx7_lat v, (hbfs_all v.1 (hreach_c v0 v)).2.2, hk_all v]; rfl
    · dsimp only at hksound
      obtain ⟨hvc_k, hcard_k⟩ := hksound
      rw [← Set.ncard_coe_finset] at hcard_k
      refine ⟨?_, ?_⟩
      · convert hvc_k using 1; ext v; simp [hreach_comp v]
      · convert hcard_k using 2; ext v; simp [hreach_comp v]
  constructor
  · by_cases hex : ∃ v0 : c.supp,
        orFloodProtocol.run N bfsBad (4 * m) v0.1 = false ∧
        orFloodProtocol.run N kBad (4 * m) v0.1 = false
    · exact Or.inr (hcert hex)
    · left
      intro v
      rw [hx7_lat v]
      cases hb : orFloodProtocol.run N bfsBad (4 * m) v.1 <;>
        cases hk : orFloodProtocol.run N kBad (4 * m) v.1
      · exact absurd ⟨v, hb, hk⟩ hex
      · rfl
      · rfl
      · rfl
  · intro hopt v
    have hbfs_v : orFloodProtocol.run N bfsBad (4 * m) v.1 = false :=
      bfsCheck_complete N huid c hopt v.1 v.2
    obtain ⟨-, hside_bip⟩ := bfsCheck_sound N huid hbip m v.1 hbfs_v
    have hbip_c : ∀ a b : c.supp, (G.induce c.supp).Adj a b → side a.1 ≠ side b.1 :=
      fun a b hab ↦ hside_bip a.1 b.1 (hreach_c v a) hab
    set Nc := componentPortNumbering N c
    have hxM_comp : ∀ w : c.supp,
        (augScheduleProto m e).run Nc (fun z : c.supp ↦ xM_in z.1) (augScheduleRounds m e) w =
          xM_out w.1 := fun w ↦ portProtocol_run_component N c _ xM_in (augScheduleRounds m e) w
    have hspec_c := augScheduleProto_spec Nc (uid := fun z ↦ uid z.1) hbip_c e hopt
    have hfun : (augScheduleProto m e).run Nc (fun z : c.supp ↦ xM_in z.1)
        (augScheduleRounds m e) = fun w ↦ xM_out w.1 := funext hxM_comp
    have hval_max : IsValidBipartiteMatchingInput Nc (fun w ↦ uid w.1) (fun w ↦ side w.1)
        (matchingOfPorts Nc (fun w ↦ (xM_out w.1).matchedPort)) (fun w ↦ xM_out w.1) ∧
        (matchingOfPorts Nc (fun w ↦ (xM_out w.1).matchedPort)).IsMaximumMatching := by
      simpa only [m, xM_in, hfun] using hspec_c
    have hkc := konigBfs_complete Nc hval_max.1 hval_max.2 hopt
    have hreach_comp : ∀ w : c.supp,
        konigBfsRaw.run Nc (fun z : c.supp ↦ (side z.1, (xM_out z.1).matchedPort)) (2 * m + 1) w =
          reached w.1 := fun w ↦
      portProtocol_run_component N c konigBfsRaw (fun z ↦ (side z, (xM_out z).matchedPort))
        (2 * m + 1) w
    have hk_local : ∀ w : c.supp, kBad w.1 = false := by
      intro w
      have h1 := hkc w
      have hf : (fun z : c.supp ↦ (side z.1, (xM_out z.1).matchedPort,
          konigBfsRaw.run Nc (fun a : c.supp ↦ (side a.1, (xM_out a.1).matchedPort))
            (2 * m + 1) z)) =
          (fun z : c.supp ↦ (side z.1, (xM_out z.1).matchedPort, reached z.1)) :=
        funext fun z ↦ by rw [hreach_comp z]
      rw [hf, portProtocol_run_component N c konigCheckRaw
        (fun z ↦ (side z, (xM_out z).matchedPort, reached z)) 1 w] at h1
      dsimp only [kBad]; rw [h1]; rfl
    have hk_v : orFloodProtocol.run N kBad (4 * m) v.1 = false := by
      by_contra hne
      have hT : orFloodProtocol.run N kBad (4 * m) v.1 = true := by
        cases h : orFloodProtocol.run N kBad (4 * m) v.1 <;> [exact absurd h hne; rfl]
      obtain ⟨z, hzv, hkz⟩ := (orFloodProtocol_run_eq_true_iff N kBad (4 * m) v.1).1 hT
      have hz_mem : z ∈ c.supp := by
        have hrz : G.Reachable z v.1 :=
          SimpleGraph.edist_ne_top_iff_reachable.1 fun ht ↦ by
            have hle : G.edist z v.1 ≤ ((4 * m : ℕ) : ℕ∞) := by simpa using hzv
            rw [ht] at hle; exact absurd hle (not_le.2 (ENat.natCast_lt_top (4 * m)))
        rw [ConnectedComponent.mem_supp_iff]
        exact (ConnectedComponent.eq.2 hrz).trans ((ConnectedComponent.mem_supp_iff c v.1).1 v.2)
      rw [hk_local ⟨z, hz_mem⟩] at hkz; exact nomatch hkz
    rw [hx7_lat v, hbfs_v, hk_v]; rfl

private theorem exactScheduleRaw_invariants {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (E : ℕ) {U D : ℕ} (hD : 2 * 2 ^ E ≤ D) {x : V → ExactIO}
    (huid : ∀ u, (x u).uid < U) :
    (∀ r < exactScheduleRounds E, ∀ u (p : Fin (G.degree u)),
      ValidExactMsg U D
        ((exactScheduleRaw E).send r (G.degree u) ((exactScheduleRaw E).state N x r u) p)) ∧
    (∀ r u, ((exactScheduleRaw E).state N x r u).io.uid = (x u).uid) ∧
    (∀ r u b, (x u).latched = some b →
      ((exactScheduleRaw E).state N x r u).io.latched = some b ∧
      ((exactScheduleRaw E).run N x r u).latched = some b) := by
  induction E with
  | zero => exact exactEpochRaw_invariants N 0 hD huid
  | succ E ih =>
    have hDE : 2 * 2 ^ E ≤ D := by
      have : 2 ^ E ≤ 2 ^ (E + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ E)
      omega
    obtain ⟨hmsgE, huidE, hlatE⟩ := ih hDE
    have ht1 : 0 < exactScheduleRounds E := exactScheduleRounds_pos E
    set xE := (exactScheduleRaw E).run N x (exactScheduleRounds E)
    have hxE_uid : ∀ u, (xE u).uid = (x u).uid := fun u ↦ by
      have hi := huidE (exactScheduleRounds E) u
      change ((exactScheduleRaw E).output
        ((exactScheduleRaw E).state N x (exactScheduleRounds E) u)).uid = (x u).uid
      rw [exactScheduleRaw_output_eq]
      exact hi
    obtain ⟨hmsg1, huid1, hlat1⟩ := exactEpochRaw_invariants N (E + 1) hD (fun u ↦ by
      rw [hxE_uid u]; exact huid u)
    refine ⟨fun r hr u p ↦ ?_, fun r u ↦ ?_, fun r u b hb ↦ ?_⟩
    · by_cases hlt : r < exactScheduleRounds E
      · rw [exactScheduleRaw_succ, portAppend_state_lt N _ _ x hlt u]
        change ValidExactMsg U D (if r < exactScheduleRounds E then _ else _)
        simp only [hlt, ↓reduceIte]
        exact hmsgE r hlt u p
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (by omega : exactScheduleRounds E ≤ r)
        rw [exactScheduleRaw_succ, portAppend_state_ge_of_pos N _ ht1 _ x s u]
        change ValidExactMsg U D
          (if exactScheduleRounds E + s < exactScheduleRounds E then _ else _)
        simp only [show ¬ exactScheduleRounds E + s < exactScheduleRounds E by omega,
          ↓reduceIte, Nat.add_sub_cancel_left]
        rw [exactScheduleRounds_succ] at hr
        exact hmsg1 s (by omega) u p
    · by_cases hlt : r < exactScheduleRounds E
      · rw [exactScheduleRaw_succ, portAppend_state_lt N _ _ x hlt u]; exact huidE r u
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (by omega : exactScheduleRounds E ≤ r)
        rw [exactScheduleRaw_succ, portAppend_state_ge_of_pos N _ ht1 _ x s u]
        exact (huid1 s u).trans (hxE_uid u)
    · by_cases hlt : r < exactScheduleRounds E
      · have hst := (hlatE r u b hb).1
        have hst' : ((exactScheduleRaw (E + 1)).state N x r u).io.latched = some b := by
          rw [exactScheduleRaw_succ, portAppend_state_lt N _ _ x hlt u]; exact hst
        refine ⟨hst', ?_⟩
        change (exactStage7.output ((exactScheduleRaw (E + 1)).state N x r u)).latched = some b
        exact exactStage7_output_latched _ hst'
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (by omega : exactScheduleRounds E ≤ r)
        have hst := (hlat1 s u b (hlatE (exactScheduleRounds E) u b hb).2).1
        have hst' :
            ((exactScheduleRaw (E + 1)).state N x (exactScheduleRounds E + s) u).io.latched =
              some b := by
          rw [exactScheduleRaw_succ, portAppend_state_ge_of_pos N _ ht1 _ x s u]; exact hst
        refine ⟨hst', ?_⟩
        change (exactStage7.output _).latched = some b
        exact exactStage7_output_latched _ hst'

private theorem exactScheduleRaw_spec {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} (huid : Function.Injective uid)
    (hbip : G.IsBipartite) (E : ℕ) (c : G.ConnectedComponent) :
    let x0 := fun u ↦ exactInitIO (uid u)
    let xE := (exactScheduleRaw E).run N x0 (exactScheduleRounds E)
    ((∀ v : c.supp, (xE v.1).latched = none) ∨
      ∃ dec : c.supp → Bool,
        (∀ v : c.supp, (xE v.1).latched = some (dec v)) ∧
        (G.induce c.supp).IsVertexCover {v : c.supp | dec v = true} ∧
        ({v : c.supp | dec v = true} : Set c.supp).ncard = optMVC (G.induce c.supp)) ∧
    (optMVC (G.induce c.supp) ≤ 2 ^ E → ∀ v : c.supp, ((xE v.1).latched).isSome = true) := by
  classical
  let _ := Fintype.ofFinite V
  set x0 := fun u ↦ exactInitIO (uid u)
  induction E with
  | zero =>
    exact exactEpochRaw_component_spec N huid hbip 0 (fun _ ↦ rfl) c (fun _ ↦ rfl)
  | succ E ih =>
    obtain ⟨hor_prev, _⟩ := ih
    set xprev := (exactScheduleRaw E).run N x0 (exactScheduleRounds E)
    have hrun : (exactScheduleRaw (E + 1)).run N x0 (exactScheduleRounds (E + 1)) =
        (exactEpochRaw (E + 1)).run N xprev (exactEpochLen (E + 1)) := by
      rw [exactScheduleRaw_succ, exactScheduleRounds_succ,
        portAppend_run_of_pos N _ (exactScheduleRounds_pos E)]
    have hxprev_uid : ∀ u, (xprev u).uid = uid u := fun u ↦ by
      have hU : ∃ U, ∀ w, (x0 w).uid < U :=
        ⟨(Finset.univ.sup uid) + 1, fun w ↦ Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ w))⟩
      obtain ⟨U, hU⟩ := hU
      have hi := (exactScheduleRaw_invariants N E le_rfl hU).2.1 (exactScheduleRounds E) u
      change ((exactScheduleRaw E).output
        ((exactScheduleRaw E).state N x0 (exactScheduleRounds E) u)).uid = uid u
      rw [exactScheduleRaw_output_eq]; exact hi
    dsimp only
    rw [hrun]
    rcases hor_prev with hnone | ⟨dec, hdec_lat, hdec_vc, hdec_card⟩
    · exact exactEpochRaw_component_spec N huid hbip (E + 1) hxprev_uid c hnone
    · have hU : ∃ U, ∀ w, (xprev w).uid < U :=
        ⟨(Finset.univ.sup uid) + 1, fun w ↦ by
          rw [hxprev_uid w]; exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ w))⟩
      obtain ⟨U, hU⟩ := hU
      have hpres := (exactEpochRaw_invariants N (E + 1) le_rfl hU).2.2 (exactEpochLen (E + 1))
      have hall : ∀ v : c.supp,
          ((exactEpochRaw (E + 1)).run N xprev (exactEpochLen (E + 1)) v.1).latched =
            some (dec v) := fun v ↦ (hpres v.1 (dec v) (hdec_lat v)).2
      exact ⟨Or.inr ⟨dec, hall, hdec_vc, hdec_card⟩, fun _ v ↦ by rw [hall v]; rfl⟩

private theorem exactScheduleRaw_latched_between {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {E₁ E₂ : ℕ} (hE : E₁ ≤ E₂) {x : V → ExactIO} {U : ℕ}
    (huid : ∀ u, (x u).uid < U) {r : ℕ} (hr1 : exactScheduleRounds E₁ ≤ r)
    (hr2 : r ≤ exactScheduleRounds E₂) (u : V) {b : Bool}
    (hb : ((exactScheduleRaw E₁).run N x (exactScheduleRounds E₁) u).latched = some b) :
    ((exactScheduleRaw E₂).run N x r u).latched = some b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hE
  clear hE
  induction k generalizing r with
  | zero =>
    rw [Nat.add_zero] at hr2 ⊢
    have hreq : r = exactScheduleRounds E₁ := by omega
    rw [hreq]; exact hb
  | succ k ihk =>
    have hmono : exactScheduleRounds E₁ ≤ exactScheduleRounds (E₁ + k) :=
      exactScheduleRounds_mono (Nat.le_add_right E₁ k)
    by_cases hlt : r < exactScheduleRounds (E₁ + k)
    · have hst := portAppend_state_lt N (exactScheduleRaw (E₁ + k))
        (exactEpochRaw (E₁ + k + 1)) x hlt u
      change ((exactScheduleRaw (E₁ + k + 1)).output
        ((exactScheduleRaw (E₁ + k + 1)).state N x r u)).latched = some b
      rw [exactScheduleRaw_output_eq, exactScheduleRaw_succ, hst]
      have hprev := ihk hr1 (by omega)
      change ((exactScheduleRaw (E₁ + k)).output
        ((exactScheduleRaw (E₁ + k)).state N x r u)).latched = some b at hprev
      rwa [exactScheduleRaw_output_eq] at hprev
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (by omega : exactScheduleRounds (E₁ + k) ≤ r)
      have hprev : ((exactScheduleRaw (E₁ + k)).run N x (exactScheduleRounds (E₁ + k)) u).latched =
          some b := ihk hmono le_rfl
      have hrun := portAppend_run_of_pos N (exactScheduleRaw (E₁ + k))
        (exactScheduleRounds_pos (E₁ + k)) (exactEpochRaw (E₁ + k + 1)) x s
      have hprev_uid : ∀ w,
          ((exactScheduleRaw (E₁ + k)).run N x (exactScheduleRounds (E₁ + k)) w).uid < U := by
        intro w
        have hi := (exactScheduleRaw_invariants N (E₁ + k) le_rfl huid).2.1
          (exactScheduleRounds (E₁ + k)) w
        change ((exactScheduleRaw (E₁ + k)).output
          ((exactScheduleRaw (E₁ + k)).state N x (exactScheduleRounds (E₁ + k)) w)).uid < U
        rw [exactScheduleRaw_output_eq]
        change ((exactScheduleRaw (E₁ + k)).state N x (exactScheduleRounds (E₁ + k)) w).io.uid < U
        rw [hi]; exact huid w
      have hpres := (exactEpochRaw_invariants N (E₁ + k + 1) le_rfl hprev_uid).2.2 s u b hprev
      have hrun_u := congrFun hrun u
      change ((portAppend (exactScheduleRaw (E₁ + k)) (exactScheduleRounds (E₁ + k))
        (exactEpochRaw (E₁ + k + 1))).run N x (exactScheduleRounds (E₁ + k) + s) u).latched = some b
      rw [hrun_u]
      exact hpres.2

/-! ### Uniform `O(log n)`-Bit Exact Bipartite MVC Protocol and Theorem 1.1 (`thm:exact`) -/

/-- Bandwidth parameter `(c_id + 4) * Nat.clog 2 (n + 2)` of `exactMVCProtocol`. -/
@[expose] def exactMVCBandwidth (n c_id : ℕ) : ℕ :=
  (c_id + 4) * Nat.clog 2 (n + 2)

/-- Maximum epoch index `Nat.clog 2 (n + 1)` of `exactMVCProtocol`. -/
@[expose] def exactMVCMaxEpoch (n : ℕ) : ℕ :=
  Nat.clog 2 (n + 1)

/-- Uniform deterministic `O(log n)`-bit `CONGEST` protocol solving exact minimum vertex cover on
any `n`-node bipartite graph with IDs `< (n + 2) ^ c_id`, independent of `G`, `optMVC G`, and any
bipartition. -/
def exactMVCProtocol (n c_id : ℕ) :
    CongestProtocol (exactMVCBandwidth n c_id) ℕ ExactState Bool :=
  let E := exactMVCMaxEpoch n
  let U := (n + 2) ^ c_id
  let D := 2 * 2 ^ E
  let B := exactMVCBandwidth n c_id
  let core : CongestProtocol B ExactIO ExactState ExactIO :=
    encodeMsg (encodeExactMsg U D B (exactMsg_fit n c_id)) (decodeExactMsg U D B)
      (exactScheduleRaw E)
  portMapOutput (fun io ↦ io.latched.getD false)
    (portComapInput exactInitIO (portFreeze core (exactScheduleRounds E)))

/-- **Theorem 1.1 (`thm:exact`)**: There is a deterministic `CONGEST` algorithm with `O(log n)`-bit
messages that solves the exact minimum vertex cover problem in any finite bipartite graph `G` in
time `O(OPT · log OPT)`, where `OPT = optMVC G`.

Concretely, the uniform protocol `exactMVCProtocol n c_id` uses `(c_id + 4) * Nat.clog 2 (n + 2)`
bits per message and stabilizes at every vertex to an exact minimum vertex cover of `G` within at
most `288 * (optMVC G * Nat.clog 2 (optMVC G + 2) + 1)` rounds (and remains permanently stabilized
at all subsequent rounds). -/
theorem thm_exact (n c_id : ℕ) :
    ∃ (B : ℕ) (S : Type) (P : CongestProtocol B ℕ S Bool),
      B ≤ (c_id + 4) * Nat.clog 2 (n + 2) ∧
      ∀ {V : Type*} [Fintype V] (_hcard : Fintype.card V = n)
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hbip : G.IsBipartite) (N : PortNumbering G)
        (uid : V → ℕ) (_huid : ValidIDs c_id uid),
        ∃ T ≤ 288 * (optMVC G * Nat.clog 2 (optMVC G + 2) + 1),
          ∀ r ≥ T,
            let C : Finset V := Finset.univ.filter fun u ↦ P.run N uid r u = true
            G.IsVertexCover (C : Set V) ∧ C.card = optMVC G := by
  refine ⟨exactMVCBandwidth n c_id, ExactState, exactMVCProtocol n c_id, le_rfl, ?_⟩
  intro V _ hcard G _ hbip N uid huid
  classical
  set E_max := exactMVCMaxEpoch n
  set E_opt := Nat.clog 2 (optMVC G + 1)
  have hopt_le_n : optMVC G ≤ n := by
    rw [← hcard]
    have hvc_univ : G.IsVertexCover ((Finset.univ : Finset V) : Set V) :=
      fun u _ _ ↦ Or.inl (Finset.mem_coe.2 (Finset.mem_univ u))
    exact optMVC_le_card_of_isVertexCover hvc_univ
  have hE_le : E_opt ≤ E_max := Nat.clog_mono_right 2 (by omega)
  have hT_le : exactScheduleRounds E_opt ≤ exactScheduleRounds E_max :=
    exactScheduleRounds_mono hE_le
  refine ⟨exactScheduleRounds E_opt, exactScheduleRounds_opt_bound (optMVC G), ?_⟩
  set U := (n + 2) ^ c_id
  set D := 2 * 2 ^ E_max
  set B := exactMVCBandwidth n c_id
  set x0 : V → ExactIO := exactInitIO ∘ uid
  have hx0_uid : ∀ u, (x0 u).uid < U := fun u ↦ by
    simpa only [x0, Function.comp_def, exactInitIO_uid, U, ← hcard] using huid.2 u
  have hcomp_cert : ∀ c : G.ConnectedComponent,
      ∃ dec : c.supp → Bool,
        (∀ v : c.supp,
          ((exactScheduleRaw E_opt).run N x0 (exactScheduleRounds E_opt) v.1).latched =
            some (dec v)) ∧
        (G.induce c.supp).IsVertexCover {v : c.supp | dec v = true} ∧
        ({v : c.supp | dec v = true} : Set c.supp).ncard = optMVC (G.induce c.supp) := by
    intro c
    have hopt_c : optMVC (G.induce c.supp) ≤ 2 ^ E_opt := by
      have h1 : optMVC (G.induce c.supp) ≤ optMVC G := optMVC_induce_le G c.supp
      have h2 : optMVC G + 1 ≤ 2 ^ E_opt := Nat.le_pow_clog (by decide : 1 < 2) (optMVC G + 1)
      omega
    obtain ⟨hor, hall_some⟩ := exactScheduleRaw_spec N huid.1 hbip E_opt c
    rcases hor with hnone | hdec
    · exfalso
      obtain ⟨u, hu⟩ := c.nonempty_supp
      have h1 := hall_some hopt_c ⟨u, hu⟩
      rw [hnone ⟨u, hu⟩] at h1
      exact nomatch h1
    · exact hdec
  choose dec hdec_lat hdec_vc hdec_card using hcomp_cert
  have hinv_msg : ∀ r < exactScheduleRounds E_max, ∀ u (p : Fin (G.degree u)),
      decodeExactMsg U D B (encodeExactMsg U D B (exactMsg_fit n c_id)
        ((exactScheduleRaw E_max).send r (G.degree u)
          ((exactScheduleRaw E_max).state N x0 r u) p)) =
        (exactScheduleRaw E_max).send r (G.degree u)
          ((exactScheduleRaw E_max).state N x0 r u) p := fun r hr u p ↦
    decodeExactMsg_encodeExactMsg U D B (exactMsg_fit n c_id)
      ((exactScheduleRaw_invariants N E_max le_rfl hx0_uid).1 r hr u p)
  intro r hr
  have hrun_eq : ∀ u, (exactMVCProtocol n c_id).run N uid r u =
      ((exactScheduleRaw E_max).run N x0 (min r (exactScheduleRounds E_max)) u).latched.getD
        false := by
    intro u
    rw [exactMVCProtocol, portMapOutput_run, portComapInput_run]
    set core := encodeMsg (encodeExactMsg U D B (exactMsg_fit n c_id)) (decodeExactMsg U D B)
      (exactScheduleRaw E_max)
    by_cases hle : r ≤ exactScheduleRounds E_max
    · rw [min_eq_left hle]
      have hfr :
          (portFreeze core (exactScheduleRounds E_max)).run N x0 r u = core.run N x0 r u := by
        change core.output ((portFreeze core (exactScheduleRounds E_max)).state N x0 r u) =
          core.output (core.state N x0 r u)
        congr 1
        clear hr hdec_lat hdec_vc hdec_card hinv_msg
        induction r generalizing u with
        | zero => rfl
        | succ k ihk =>
          rw [PortProtocol.state_succ, PortProtocol.state_succ]
          change (if k < exactScheduleRounds E_max then
              core.recv k (G.degree u)
                ((portFreeze core (exactScheduleRounds E_max)).state N x0 k u)
                (fun i ↦ core.send k (G.degree ((N.port u).symm i).1)
                  ((portFreeze core (exactScheduleRounds E_max)).state N x0 k ((N.port u).symm i).1)
                  (N.port ((N.port u).symm i).1 ⟨u, ((N.port u).symm i).2.symm⟩))
            else _) = _
          simp only [show k < exactScheduleRounds E_max by omega, ↓reduceIte, ihk u (by omega)]
          congr 1; funext i; rw [ihk ((N.port u).symm i).1 (by omega)]
      rw [hfr, PortProtocol.run, PortProtocol.run,
        encodeMsg_state_of_inv_lt N _ _ (exactScheduleRaw E_max) x0 hinv_msg hle u]
      rfl
    · rw [min_eq_right (by omega : exactScheduleRounds E_max ≤ r)]
      rw [portFreeze_run_ge N core (by omega : exactScheduleRounds E_max ≤ r) x0 u,
        PortProtocol.run, PortProtocol.run,
        encodeMsg_state_of_inv_lt N _ _ (exactScheduleRaw E_max) x0 hinv_msg le_rfl u]
      rfl
  set C : Finset V := Finset.univ.filter fun u ↦ (exactMVCProtocol n c_id).run N uid r u = true
  have hmem_C : ∀ (c : G.ConnectedComponent) (v : c.supp), v.1 ∈ C ↔ dec c v = true := by
    intro c v
    have hr1 : exactScheduleRounds E_opt ≤ min r (exactScheduleRounds E_max) := le_min hr hT_le
    have hr2 : min r (exactScheduleRounds E_max) ≤ exactScheduleRounds E_max := min_le_right _ _
    have hlat := exactScheduleRaw_latched_between N hE_le hx0_uid hr1 hr2 v.1 (hdec_lat c v)
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hrun_eq v.1, hlat,
      Option.getD_some]
  refine isVertexCover_and_card_eq_optMVC_of_components fun c ↦ ?_
  have hset : ({v : c.supp | v.1 ∈ C} : Set c.supp) = {v : c.supp | dec c v = true} := by
    ext v; simp [hmem_C c v]
  rw [hset]
  exact ⟨hdec_vc c, hdec_card c⟩

end Papers.arxiv_2011_10014
