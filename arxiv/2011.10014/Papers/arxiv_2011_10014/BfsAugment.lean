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

public import Papers.arxiv_2011_10014.BfsAugmentDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of `depthDBfsAugmentRaw` and Multi-Phase Exact Bipartite Maximum Matching

Proves the soundness, strict cardinality progress, and fixpoint specification of
`depthDBfsAugmentRaw d`, and builds the `O(m log m)`-round deterministic `CONGEST` exact
bipartite maximum matching schedule `augScheduleProto` for any bipartite graph with
`optMVC G ≤ m`.

## Main definitions

* `Papers.arxiv_2011_10014.augPhaseReps`, `augPhaseDepth`, `augPhaseRounds`,
  `augScheduleRounds`, `augScheduleProto`: multi-phase deterministic bipartite maximum matching
  schedule over depths `d_j = 2^(j+1) - 1`.

## Main results

* `Papers.arxiv_2011_10014.depthDBfsAugmentRaw_spec`: soundness, strict cardinality progress
  when an augmenting path of length `≤ d` exists, and identity fixpoint when none exists.
* `Papers.arxiv_2011_10014.augScheduleRounds_le`: round bound `(12 * e + 3) * 2 ^ e`.
* `Papers.arxiv_2011_10014.augScheduleProto_spec`: produces a maximum matching whenever
  `optMVC G ≤ 2 ^ e`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph

private theorem depthDBfsAugmentRaw_monoA_step {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LocalBipartiteMatchingInput) {d r : ℕ} (hr : r < d) (u : V)
    (hs : ((depthDBfsAugmentRaw d).state N x r u).rootID.isSome = true) :
    ((depthDBfsAugmentRaw d).state N x (r + 1) u).rootID =
      ((depthDBfsAugmentRaw d).state N x r u).rootID ∧
    ((depthDBfsAugmentRaw d).state N x (r + 1) u).dist =
      ((depthDBfsAugmentRaw d).state N x r u).dist := by
  rw [depthDBfsAugmentRaw_state_succ]
  rw [augRecv_eq]
  have hnone : ((depthDBfsAugmentRaw d).state N x r u).rootID.isNone = false := by
    cases h : ((depthDBfsAugmentRaw d).state N x r u).rootID <;> simp_all
  simp only [hr, hnone, Bool.false_eq_true, ↓reduceIte]
  by_cases he : r + 1 = d <;> simp [he]

private theorem depthDBfsAugmentRaw_monoA_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LocalBipartiteMatchingInput) {d r₁ r₂ : ℕ}
    (hle : r₁ ≤ r₂) (hr₂ : r₂ ≤ d) (u : V)
    (hs : ((depthDBfsAugmentRaw d).state N x r₁ u).rootID.isSome = true) :
    ((depthDBfsAugmentRaw d).state N x r₂ u).rootID =
      ((depthDBfsAugmentRaw d).state N x r₁ u).rootID ∧
    ((depthDBfsAugmentRaw d).state N x r₂ u).dist =
      ((depthDBfsAugmentRaw d).state N x r₁ u).dist := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    have h1 := ih (by omega)
    have h2 := depthDBfsAugmentRaw_monoA_step N x (by omega : r₁ + m < d) u (h1.1 ▸ hs)
    rw [← Nat.add_assoc]
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem depthDBfsAugmentRaw_first_reached {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LocalBipartiteMatchingInput) {d r : ℕ} (hr : r ≤ d) (u : V)
    (hs : ((depthDBfsAugmentRaw d).state N x r u).rootID.isSome = true) :
    let distu := ((depthDBfsAugmentRaw d).state N x r u).dist
    ((depthDBfsAugmentRaw d).state N x distu u).rootID.isSome = true ∧
    ((depthDBfsAugmentRaw d).state N x distu u).dist = distu := by
  induction r with
  | zero =>
    have hd0 : ((depthDBfsAugmentRaw d).state N x 0 u).dist = 0 := rfl
    dsimp only; rw [hd0]; exact ⟨hs, hd0⟩
  | succ r ih =>
    by_cases hprev : ((depthDBfsAugmentRaw d).state N x r u).rootID.isSome = true
    · have hst := depthDBfsAugmentRaw_monoA_step N x (by omega) u hprev
      simpa only [hst.2] using ih (by omega) hprev
    · have hnone : ((depthDBfsAugmentRaw d).state N x r u).rootID.isNone = true := by
        cases h : ((depthDBfsAugmentRaw d).state N x r u).rootID
        · rfl
        · rw [h] at hprev; exact absurd rfl hprev
      have hd_eq : ((depthDBfsAugmentRaw d).state N x (r + 1) u).dist = r + 1 := by
        rw [depthDBfsAugmentRaw_state_succ] at hs ⊢
        rw [augRecv_eq] at hs ⊢
        simp only [show r < d by omega, hnone, ↓reduceIte] at hs ⊢
        by_cases hev : r % 2 = 0
        · simp only [hev, ↓reduceIte] at hs ⊢
          cases hsu : ((depthDBfsAugmentRaw d).state N x r u).side
          · rw [hsu] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
            by_cases he : r + 1 = d <;> simp [he, hprev] at hs
          · rw [hsu] at hs; simp only [↓reduceIte] at hs ⊢
            cases hmin : minAugRoot (G.degree u) _ with
            | none =>
              rw [hmin] at hs; dsimp only at hs
              by_cases he : r + 1 = d <;> simp [he, hprev] at hs
            | some _ => by_cases he : r + 1 = d <;> simp [he]
        · simp only [hev, ↓reduceIte] at hs ⊢
          cases hsu : ((depthDBfsAugmentRaw d).state N x r u).side
          · rw [hsu] at hs; simp only [Bool.not_false, ↓reduceIte] at hs ⊢
            cases hmin : minAugRoot (G.degree u) _ with
            | none =>
              rw [hmin] at hs; dsimp only at hs
              by_cases he : r + 1 = d <;> simp [he, hprev] at hs
            | some _ => by_cases he : r + 1 = d <;> simp [he]
          · rw [hsu] at hs; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
            by_cases he : r + 1 = d <;> simp [he, hprev] at hs
      dsimp only; rw [hd_eq]; exact ⟨hs, hd_eq⟩

private theorem depthDBfsAugmentRaw_monoB_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LocalBipartiteMatchingInput) {d : ℕ} (m : ℕ) (hm : m ≤ d)
    (u : V) (hp : ((depthDBfsAugmentRaw d).state N x d u).hasPath = true) :
    ((depthDBfsAugmentRaw d).state N x (d + m) u).hasPath = true := by
  induction m with
  | zero => simpa using hp
  | succ m ih =>
    have hprev := ih (by omega)
    rw [← Nat.add_assoc, depthDBfsAugmentRaw_state_succ]
    rw [augRecv_eq]
    simp only [show ¬ d + m < d by omega, show d + m < 2 * d by omega, hprev,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    by_cases he : d + m + 1 = 2 * d <;> simp [he, hprev]

private theorem depthDBfsAugmentRaw_monoC_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LocalBipartiteMatchingInput) {d : ℕ} (m : ℕ) (hm : m ≤ d)
    (u : V) (ho : ((depthDBfsAugmentRaw d).state N x (2 * d) u).onAugPath = true) :
    ((depthDBfsAugmentRaw d).state N x (2 * d + m) u).onAugPath = true := by
  induction m with
  | zero => simpa using ho
  | succ m ih =>
    have hprev := ih (by omega)
    rw [← Nat.add_assoc, depthDBfsAugmentRaw_state_succ]
    rw [augRecv_eq]
    simp only [show ¬ 2 * d + m < d by omega, show ¬ 2 * d + m < 2 * d by omega,
      show 2 * d + m < 3 * d by omega, ↓reduceIte]
    cases (((depthDBfsAugmentRaw d).state N x (2 * d + m) u).rootID.isSome &&
      decide (((depthDBfsAugmentRaw d).state N x (2 * d + m) u).dist = 2 * d + m - 2 * d + 1))
    · simp [hprev]
    · simp only [↓reduceIte]
      cases ((depthDBfsAugmentRaw d).state N x (2 * d + m) u).parentPort with
      | none => exact hprev
      | some p =>
        by_cases hp : p < G.degree u
        · simp only [hp, ↓reduceDIte]
          split_ifs <;> [rfl; exact hprev]
        · simp [hp, hprev]

/-! ### Full Specification of `depthDBfsAugmentRaw d` -/

private theorem bool_eq_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem bool_eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

private theorem walk_getVert_concat_of_le {V : Type*} {G : SimpleGraph V} {u v w : V}
    (q : G.Walk u v) (h : G.Adj v w) {i : ℕ} (hi : i ≤ q.length) :
    (q.concat h).getVert i = q.getVert i := by
  induction q generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0; rfl
  | cons hadj tail ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [Walk.length_cons] at hi
      exact ih h (by omega)

private theorem walk_adj_toSubgraph_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    (q : G.Walk u v) (a b : V) :
    q.toSubgraph.Adj a b ↔
      ∃ i < q.length, (q.getVert i = a ∧ q.getVert (i + 1) = b) ∨
        (q.getVert i = b ∧ q.getVert (i + 1) = a) := by
  induction q with
  | nil => simp
  | @cons x y z hxy tail ih =>
    simp only [Walk.toSubgraph, Subgraph.sup_adj, ih, Walk.length_cons]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, Nat.succ_pos _, by simpa [Sym2.eq_iff] using h⟩
      · exact ⟨i + 1, Nat.succ_lt_succ hi, h⟩
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => exact Or.inl (by simpa [Sym2.eq_iff] using h)
      | succ i => exact Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, h⟩

private theorem depthDBfsAugmentRaw_valid_sub {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool} {M : G.Subgraph}
    {x : V → LocalBipartiteMatchingInput}
    (hx : IsValidBipartiteMatchingInput N uid side M x) {d : ℕ} (hd : 1 ≤ d) :
    let x' := (depthDBfsAugmentRaw d).run N x (3 * d)
    let M' := matchingOfPorts N (fun u ↦ (x' u).matchedPort)
    IsValidBipartiteMatchingInput N uid side M' x' ∧ M.verts ⊆ M'.verts := by
  have hstatic := depthDBfsAugmentRaw_static N hx d
  have hx_sym := isValidBipartiteMatchingInput_sym N hx
  have hStageA := fun r (hr : r ≤ d) ↦ depthDBfsAugmentRaw_stageA N hx hr
  have hStageB := fun r (hr : r ≤ d) ↦ depthDBfsAugmentRaw_stageB N hx hd hr
  have hStageC := fun r (hr : r ≤ d) ↦ depthDBfsAugmentRaw_stageC N hx hd hr
  have hfreezeA := fun r (hr : d ≤ r) ↦ depthDBfsAugmentRaw_freezeA N x r hr
  have hfreezeB := fun r (hr : 2 * d ≤ r) ↦ depthDBfsAugmentRaw_freezeB N x r hr
  rcases hx with ⟨hM, hbip, hx_meta, hx_mp⟩
  set P := depthDBfsAugmentRaw d
  set sF := P.state N x (3 * d)
  set x' := P.run N x (3 * d)
  have h3d : 2 * d + d = 3 * d := by omega
  have h2d : d + d = 2 * d := by omega
  have hhp_of_on : ∀ u, (sF u).onAugPath = true → (P.state N x (2 * d) u).hasPath = true := by
    intro u hon
    have h1 := ((hStageC d le_rfl u).1 (h3d.symm ▸ hon)).1
    rw [h3d, (hfreezeB (3 * d) (by omega) u).1] at h1
    exact h1
  have hrt_of_on : ∀ u, (sF u).onAugPath = true → (P.state N x d u).rootID.isSome = true := by
    intro u hon
    have h1 := ((hStageB d le_rfl u).1 (h2d.symm ▸ hhp_of_on u hon)).1
    rwa [h2d, (hfreezeA (2 * d) (by omega) u).1] at h1
  have hon_matched : ∀ u p, (x u).matchedPort = some p →
      ∃ hp : p < G.degree u,
        (sF u).onAugPath = (sF ((N.port u).symm ⟨p, hp⟩).1).onAugPath := by
    intro u p hmp
    obtain ⟨hp, hadj, hmp_v⟩ := hx_sym u p hmp
    refine ⟨hp, ?_⟩
    set v := ((N.port u).symm ⟨p, hp⟩).1
    have hside_ne : side u ≠ side v := hbip u v ((N.port u).symm ⟨p, hp⟩).2
    have hdir : ∀ a b (hab : G.Adj a b), side a = false → side b = true →
        (x a).matchedPort = some (N.port a ⟨b, hab⟩).val →
        (x b).matchedPort = some (N.port b ⟨a, hab.symm⟩).val →
        (sF a).onAugPath = (sF b).onAugPath := by
      intro a b hab hsa hsb hma hmb
      apply Bool.eq_iff_iff.2
      constructor
      · intro hoa
        have hoa' := (hStageC d le_rfl a).1 (h3d.symm ▸ hoa)
        have ha_rt := hrt_of_on a hoa
        have ha_dpos : 0 < (P.state N x d a).dist := by
          by_contra h0
          have h0' : (P.state N x d a).dist = 0 := by omega
          have hmp0 := ((hStageA d le_rfl a ha_rt).2.2.1 h0').2.1
          rw [(hstatic d a).2.2, hma] at hmp0
          exact nomatch hmp0
        obtain ⟨q, hq_par, -, -, hq_mp, -⟩ := (hStageA d le_rfl a ha_rt).2.2.2 ha_dpos
        have hq_eq : q = N.port a ⟨b, hab⟩ := by
          have h1 := hq_mp ((hstatic d a).2.1.trans hsa)
          rw [(hstatic d a).2.2, hma] at h1
          ext; exact (Option.some.inj h1).symm
        obtain ⟨q', hq'par, hq'on, -⟩ := hoa'.2.2 (by
          rw [h3d, (hfreezeA (3 * d) (by omega) a).2.1]; exact ha_dpos)
        have hpar_eq : (sF a).parentPort = some (N.port a ⟨b, hab⟩).val := by
          rw [(hfreezeA (3 * d) (by omega) a).2.2, hq_par, hq_eq]
        have hqq' : q' = N.port a ⟨b, hab⟩ := by
          ext; exact Option.some.inj (hq'par.symm.trans (h3d.symm ▸ hpar_eq))
        have hnb_b : ((N.port a).symm q').1 = b := by simp [hqq']
        rw [h3d, hnb_b] at hq'on
        exact hq'on
      · intro hob
        have hbB := (hStageB d le_rfl b).1 (h2d.symm ▸ hhp_of_on b hob)
        rcases hbB.2 with ⟨-, hnone, -⟩ | ⟨q, hq_ac, hch_hp, hch_dist, hch_par⟩
        · rw [(hstatic (d + d) b).2.2, hmb] at hnone; exact nomatch hnone
        · set ch := ((N.port b).symm q).1
          have hch_rt : (P.state N x d ch).rootID.isSome = true := by
            have h1 := ((hStageB d le_rfl ch).1 hch_hp).1
            rwa [h2d, (hfreezeA (2 * d) (by omega) ch).1] at h1
          have hch_dpos : 0 < (P.state N x d ch).dist := by
            rw [← (hfreezeA (d + d) (by omega) ch).2.1]; omega
          obtain ⟨p', hp'par, -, -, hp'f, -⟩ := (hStageA d le_rfl ch hch_rt).2.2.2 hch_dpos
          have hp'_eq : p' = N.port ch ⟨b, ((N.port b).symm q).2.symm⟩ := by
            rw [← (hfreezeA (d + d) (by omega) ch).2.2] at hp'par
            ext; exact Option.some.inj (hp'par.symm.trans hch_par)
          have hch_side : side ch = false := by
            have hne := hbip b ch ((N.port b).symm q).2
            rw [hsb] at hne
            exact bool_eq_false_of_ne_true (Ne.symm hne)
          have hch_mp : (x ch).matchedPort = some p'.val := by
            rw [← (hstatic d ch).2.2]
            exact hp'f ((hstatic d ch).2.1.trans hch_side)
          obtain ⟨hp'lt, hadj_ch, -⟩ := hx_sym ch p'.val hch_mp
          have hnb_ch : ((N.port ch).symm ⟨p'.val, hp'lt⟩).1 = b := by
            have : (⟨p'.val, hp'lt⟩ : Fin (G.degree ch)) = p' := rfl
            rw [this, hp'_eq]; simp
          have hch_eq_a : ch = a := by
            have h1 : M.Adj b ch := hnb_ch ▸ hadj_ch.symm
            have h2 : M.Adj b a := by
              have hmb' := hx_mp b
              rw [hmb] at hmb'
              obtain ⟨hq', hba'⟩ := hmb'
              simpa using hba'
            exact hM.eq_of_adj_left h1 h2
          have hb_dlt : (sF b).dist < d := by
            have hch_le := (hStageA d le_rfl ch hch_rt).1
            rw [(hfreezeA (3 * d) (by omega) b).2.1, ← (hfreezeA (d + d) (by omega) b).2.1]
            rw [(hfreezeA (d + d) (by omega) ch).2.1] at hch_dist
            omega
          have hon_ch := (hStageC d le_rfl b).2 (h3d.symm ▸ hb_dlt) (h3d.symm ▸ hob) q
            (by rw [h3d, (hfreezeB (3 * d) (by omega) b).2, ← h2d]; exact hq_ac)
          rw [h3d] at hon_ch
          simpa [ch, hch_eq_a] using hon_ch
    cases hsu : side u with
    | false =>
      have hsv : side v = true := by
        rw [hsu] at hside_ne; exact bool_eq_true_of_ne_false (Ne.symm hside_ne)
      have hmu : (x u).matchedPort = some (N.port u ⟨v, ((N.port u).symm ⟨p, hp⟩).2⟩).val := by
        have : N.port u ⟨v, ((N.port u).symm ⟨p, hp⟩).2⟩ = ⟨p, hp⟩ :=
          (N.port u).apply_symm_apply ⟨p, hp⟩
        rw [this]; exact hmp
      exact hdir u v ((N.port u).symm ⟨p, hp⟩).2 hsu hsv hmu hmp_v
    | true =>
      have hsv : side v = false := by
        rw [hsu] at hside_ne; exact bool_eq_false_of_ne_true (Ne.symm hside_ne)
      have hmu : (x u).matchedPort = some (N.port u ⟨v, ((N.port u).symm ⟨p, hp⟩).2⟩).val := by
        have : N.port u ⟨v, ((N.port u).symm ⟨p, hp⟩).2⟩ = ⟨p, hp⟩ :=
          (N.port u).apply_symm_apply ⟨p, hp⟩
        rw [this]; exact hmp
      exact (hdir v u ((N.port u).symm ⟨p, hp⟩).2.symm hsv hsu hmp_v hmu).symm
  have hx'_sym : ∀ u p, (x' u).matchedPort = some p → ∃ hp : p < G.degree u,
      let v := ((N.port u).symm ⟨p, hp⟩).1
      (x' v).matchedPort = some (N.port v ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩).val := by
    intro u p hmp
    change (if (sF u).onAugPath then
        if (sF u).side then (sF u).parentPort else (sF u).acceptedChild
      else (sF u).matchedPort) = some p at hmp
    by_cases hon : (sF u).onAugPath = true
    · simp only [hon, ↓reduceIte] at hmp
      cases hsu : (sF u).side with
      | true =>
        simp only [hsu, ↓reduceIte] at hmp
        have hdist_pos : 0 < (sF u).dist := by
          have hrt := hrt_of_on u hon
          have hpar := (hStageA d le_rfl u hrt).2.1
          rw [(hstatic d u).2.1, ← (hstatic (3 * d) u).2.1, hsu] at hpar
          rw [(hfreezeA (3 * d) (by omega) u).2.1]
          have : (P.state N x d u).dist % 2 = 1 := hpar.1 rfl
          omega
        obtain ⟨q, hq_par, hq_on, hq_ac⟩ :=
          ((hStageC d le_rfl u).1 (h3d.symm ▸ hon)).2.2 (h3d.symm ▸ hdist_pos)
        rw [h3d] at hq_par hq_on hq_ac
        have hq_val : q.val = p := Option.some.inj (hq_par.symm.trans hmp)
        refine ⟨hq_val ▸ q.isLt, ?_⟩
        set v := ((N.port u).symm ⟨p, hq_val ▸ q.isLt⟩).1
        have hq_fin : q = ⟨p, hq_val ▸ q.isLt⟩ := Fin.ext hq_val
        rw [hq_fin] at hq_on hq_ac
        have hsv : (sF v).side = false := by
          have hne := hbip u v ((N.port u).symm ⟨p, hq_val ▸ q.isLt⟩).2
          rw [(hstatic (3 * d) u).2.1] at hsu
          rw [(hstatic (3 * d) v).2.1]
          rw [hsu] at hne
          exact bool_eq_false_of_ne_true (Ne.symm hne)
        change (if (sF v).onAugPath then
            if (sF v).side then (sF v).parentPort else (sF v).acceptedChild
          else (sF v).matchedPort) = _
        have hq_on' : (sF v).onAugPath = true := hq_on
        simp only [hq_on', hsv, Bool.false_eq_true, ↓reduceIte]
        exact hq_ac
      | false =>
        simp only [hsu, Bool.false_eq_true, ↓reduceIte] at hmp
        have hb := (hStageB d le_rfl u).1 (h2d.symm ▸ hhp_of_on u hon)
        rcases hb.2 with ⟨hs', -, -⟩ | ⟨q, hq_ac, hch_hp, hch_dist, hch_par⟩
        · rw [(hstatic (d + d) u).2.1, ← (hstatic (3 * d) u).2.1, hsu] at hs'
          exact nomatch hs'
        · have hq_ac_3d : (sF u).acceptedChild = some q.val := by
            rw [(hfreezeB (3 * d) (by omega) u).2, ← h2d]; exact hq_ac
          have hq_val : q.val = p := Option.some.inj (hq_ac_3d.symm.trans hmp)
          refine ⟨hq_val ▸ q.isLt, ?_⟩
          set v := ((N.port u).symm ⟨p, hq_val ▸ q.isLt⟩).1
          have hq_fin : q = ⟨p, hq_val ▸ q.isLt⟩ := Fin.ext hq_val
          have hsv : (sF v).side = true := by
            have hne := hbip u v ((N.port u).symm ⟨p, hq_val ▸ q.isLt⟩).2
            rw [(hstatic (3 * d) u).2.1] at hsu
            rw [(hstatic (3 * d) v).2.1]
            rw [hsu] at hne
            exact bool_eq_true_of_ne_false (Ne.symm hne)
          have hch_rt : (P.state N x d ((N.port u).symm q).1).rootID.isSome = true := by
            have h1 := ((hStageB d le_rfl _).1 hch_hp).1
            rwa [h2d, (hfreezeA (2 * d) (by omega) _).1] at h1
          have hu_dlt : (sF u).dist < d := by
            have hch_le := (hStageA d le_rfl _ hch_rt).1
            rw [(hfreezeA (3 * d) (by omega) u).2.1, ← (hfreezeA (d + d) (by omega) u).2.1]
            rw [(hfreezeA (d + d) (by omega) _).2.1] at hch_dist
            omega
          have hv_on : (sF v).onAugPath = true := by
            have h1 := (hStageC d le_rfl u).2 (h3d.symm ▸ hu_dlt) (h3d.symm ▸ hon) q
              (h3d.symm ▸ hq_ac_3d)
            rw [h3d, hq_fin] at h1
            exact h1
          change (if (sF v).onAugPath then
              if (sF v).side then (sF v).parentPort else (sF v).acceptedChild
            else (sF v).matchedPort) = _
          simp only [hv_on, hsv, ↓reduceIte]
          have hpar_3d : (sF ((N.port u).symm q).1).parentPort =
              some (N.port ((N.port u).symm q).1 ⟨u, ((N.port u).symm q).2.symm⟩).val := by
            rw [(hfreezeA (3 * d) (by omega) _).2.2, ← (hfreezeA (d + d) (by omega) _).2.2]
            exact hch_par
          rw [hq_fin] at hpar_3d
          exact hpar_3d
    · have honF : (sF u).onAugPath = false := bool_eq_false_of_ne_true hon
      simp only [honF, Bool.false_eq_true, ↓reduceIte] at hmp
      have hmp' : (x u).matchedPort = some p := ((hstatic (3 * d) u).2.2).symm.trans hmp
      obtain ⟨hp, -, hmp_v⟩ := hx_sym u p hmp'
      obtain ⟨hp', heq_on⟩ := hon_matched u p hmp'
      have hv_off : (sF ((N.port u).symm ⟨p, hp⟩).1).onAugPath = false := by
        rw [← heq_on, honF]
      refine ⟨hp, ?_⟩
      change (if (sF ((N.port u).symm ⟨p, hp⟩).1).onAugPath then _
        else (sF ((N.port u).symm ⟨p, hp⟩).1).matchedPort) = _
      simp only [hv_off, Bool.false_eq_true, ↓reduceIte]
      exact ((hstatic (3 * d) _).2.2).trans hmp_v
  obtain ⟨hM'_match, hM'_mp⟩ := matchingOfPorts_isMatching N (fun u ↦ (x' u).matchedPort) hx'_sym
  set M' := matchingOfPorts N (fun u ↦ (x' u).matchedPort)
  have hsub : M.verts ⊆ M'.verts := by
    intro u hu
    by_contra hnu
    have hnone : (x' u).matchedPort = none := by
      cases h : (x' u).matchedPort with
      | none => rfl
      | some p =>
        have h1 := hM'_mp u; rw [h] at h1
        obtain ⟨hp, hadj⟩ := h1
        exact absurd (M'.edge_vert hadj) hnu
    have hmu : (x u).matchedPort.isSome = true := by
      cases h : (x u).matchedPort with
      | none =>
        have h1 := hx_mp u; rw [h] at h1; exact absurd hu h1
      | some _ => rfl
    change (if (sF u).onAugPath then
        if (sF u).side then (sF u).parentPort else (sF u).acceptedChild
      else (sF u).matchedPort) = none at hnone
    by_cases hon : (sF u).onAugPath = true
    · simp only [hon, ↓reduceIte] at hnone
      cases hsu : (sF u).side with
      | true =>
        simp only [hsu, ↓reduceIte] at hnone
        have hrt := hrt_of_on u hon
        have hpar := (hStageA d le_rfl u hrt).2.1
        rw [(hstatic d u).2.1, ← (hstatic (3 * d) u).2.1, hsu] at hpar
        have hpos : 0 < (P.state N x d u).dist := by have := hpar.1 rfl; omega
        obtain ⟨p, hp, -⟩ := (hStageA d le_rfl u hrt).2.2.2 hpos
        rw [(hfreezeA (3 * d) (by omega) u).2.2, hp] at hnone
        exact nomatch hnone
      | false =>
        simp only [hsu, Bool.false_eq_true, ↓reduceIte] at hnone
        rcases ((hStageB d le_rfl u).1 (h2d.symm ▸ hhp_of_on u hon)).2 with ⟨hs', -, -⟩ | ⟨p, hp, -⟩
        · rw [(hstatic (d + d) u).2.1, ← (hstatic (3 * d) u).2.1, hsu] at hs'
          exact nomatch hs'
        · rw [(hfreezeB (3 * d) (by omega) u).2, ← h2d, hp] at hnone
          exact nomatch hnone
    · have honF : (sF u).onAugPath = false := bool_eq_false_of_ne_true hon
      simp only [honF, Bool.false_eq_true, ↓reduceIte] at hnone
      have hnone' : (x u).matchedPort = none := ((hstatic (3 * d) u).2.2).symm.trans hnone
      rw [hnone'] at hmu; simp at hmu
  exact ⟨⟨hM'_match, hbip, fun u ↦ ⟨(hstatic (3 * d) u).1, (hstatic (3 * d) u).2.1⟩, hM'_mp⟩, hsub⟩

private theorem depthDBfsAugmentRaw_fix {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool} {M : G.Subgraph}
    {x : V → LocalBipartiteMatchingInput}
    (hx : IsValidBipartiteMatchingInput N uid side M x) {d : ℕ} (hd : 1 ≤ d)
    (hno : HasNoShortAugmentingPath M d) :
    (depthDBfsAugmentRaw d).run N x (3 * d) = x := by
  have hstatic := depthDBfsAugmentRaw_static N hx d
  have hStageA := fun r (hr : r ≤ d) ↦ depthDBfsAugmentRaw_stageA N hx hr
  have hStageB := fun r (hr : r ≤ d) ↦ depthDBfsAugmentRaw_stageB N hx hd hr
  have hStageC := fun r (hr : r ≤ d) ↦ depthDBfsAugmentRaw_stageC N hx hd hr
  have hfreezeA := fun r (hr : d ≤ r) ↦ depthDBfsAugmentRaw_freezeA N x r hr
  have hfreezeB := fun r (hr : 2 * d ≤ r) ↦ depthDBfsAugmentRaw_freezeB N x r hr
  rcases hx with ⟨hM, -, hx_meta, hx_mp⟩
  set P := depthDBfsAugmentRaw d
  set sF := P.state N x (3 * d)
  have h3d : 2 * d + d = 3 * d := by omega
  have h2d : d + d = 2 * d := by omega
  have hno_hp : ∀ v, (P.state N x (2 * d) v).hasPath = false := by
    intro v
    by_contra hne
    have hvp : (P.state N x (2 * d) v).hasPath = true := bool_eq_true_of_ne_false hne
    have hex_unm : ∃ v0 : V, (P.state N x d v0).rootID.isSome = true ∧
        (P.state N x d v0).side = true ∧ (P.state N x d v0).matchedPort = none := by
      suffices h : ∀ k w, d - (P.state N x (2 * d) w).dist ≤ k →
          (P.state N x (2 * d) w).hasPath = true →
          ∃ v0 : V, (P.state N x d v0).rootID.isSome = true ∧
            (P.state N x d v0).side = true ∧ (P.state N x d v0).matchedPort = none from
        h d v (Nat.sub_le d _) hvp
      intro k
      induction k with
      | zero =>
        intro w hw hwp
        have hb := (hStageB d le_rfl w).1 (h2d.symm ▸ hwp)
        have hrt : (P.state N x d w).rootID.isSome = true := by
          have := hb.1; rwa [h2d, (hfreezeA (2 * d) (by omega) w).1] at this
        rcases hb.2 with ⟨hs, hmp, -⟩ | ⟨p, -, hch_hp, hch_dist, -⟩
        · exact ⟨w, hrt,
            by rw [(hstatic d w).2.1, ← (hstatic (d + d) w).2.1]; exact hs,
            by rw [(hstatic d w).2.2, ← (hstatic (d + d) w).2.2]; exact hmp⟩
        · exfalso
          have hch_rt : (P.state N x d ((N.port w).symm p).1).rootID.isSome = true := by
            have := ((hStageB d le_rfl _).1 hch_hp).1
            rwa [h2d, (hfreezeA (2 * d) (by omega) _).1] at this
          have hle := (hStageA d le_rfl _ hch_rt).1
          rw [h2d, (hfreezeA (2 * d) (by omega) _).2.1] at hch_dist
          omega
      | succ k ihk =>
        intro w hw hwp
        have hb := (hStageB d le_rfl w).1 (h2d.symm ▸ hwp)
        have hrt : (P.state N x d w).rootID.isSome = true := by
          have := hb.1; rwa [h2d, (hfreezeA (2 * d) (by omega) w).1] at this
        rcases hb.2 with ⟨hs, hmp, -⟩ | ⟨p, -, hch_hp, hch_dist, -⟩
        · exact ⟨w, hrt,
            by rw [(hstatic d w).2.1, ← (hstatic (d + d) w).2.1]; exact hs,
            by rw [(hstatic d w).2.2, ← (hstatic (d + d) w).2.2]; exact hmp⟩
        · rw [h2d] at hch_hp hch_dist
          exact ihk ((N.port w).symm p).1 (by omega) hch_hp
    obtain ⟨v0, hv0_rt, hv0_side, hv0_mp⟩ := hex_unm
    have hwalk : ∀ k w, (P.state N x d w).rootID.isSome = true → (P.state N x d w).dist = k →
        ∃ (u0 : V) (q : G.Walk u0 w),
          q.length = k ∧ u0 ∉ M.verts ∧
          (∀ i ≤ k, (P.state N x d (q.getVert i)).dist = i) ∧
          (∀ i < k, M.Adj (q.getVert i) (q.getVert (i + 1)) ↔ i % 2 = 1) := by
      intro k
      induction k with
      | zero =>
        intro w hrt hd0
        have h0 := (hStageA d le_rfl w hrt).2.2.1 hd0
        have hnotM : w ∉ M.verts := by
          have h1 := hx_mp w
          rw [(hstatic d w).2.2] at h0
          rw [h0.2.1] at h1
          exact h1
        exact ⟨w, Walk.nil, rfl, hnotM, fun i hi ↦ by
          have hi0 : i = 0 := by omega
          subst hi0; simpa using hd0, fun i hi ↦ by omega⟩
      | succ k ihk =>
        intro w hrt hdk
        obtain ⟨p, hpp, hpar_rt, hpar_d, hsf, hst⟩ :=
          (hStageA d le_rfl w hrt).2.2.2 (by omega)
        set par := ((N.port w).symm p).1
        have hadj : G.Adj par w := ((N.port w).symm p).2.symm
        obtain ⟨u0, q, hq_len, hu0, hq_dist, hq_alt⟩ := ihk par hpar_rt (by omega)
        have hpar_M : M.Adj par w ↔ k % 2 = 1 := by
          have hsw := (hStageA d le_rfl w hrt).2.1
          rw [hdk] at hsw
          constructor
          · intro hMpw
            by_contra hk_ev
            have hswT : (P.state N x d w).side = true := hsw.2 (by omega)
            have hne_mp := hst hswT
            rw [(hstatic d w).2.2] at hne_mp
            cases hmw : (x w).matchedPort with
            | none =>
              have h1 := hx_mp w; rw [hmw] at h1
              exact h1 (M.edge_vert hMpw.symm)
            | some pval =>
              have h1 := hx_mp w; rw [hmw] at h1
              obtain ⟨hp', hMw'⟩ := h1
              have hpeq : ((N.port w).symm ⟨pval, hp'⟩).1 = par :=
                hM.eq_of_adj_left hMw' hMpw.symm
              have hfin : (⟨pval, hp'⟩ : Fin (G.degree w)) = p := by
                apply (N.port w).symm.injective; ext; exact hpeq
              exact hne_mp (by rw [hmw, ← congrArg Fin.val hfin])
          · intro hk_odd
            have hswF : (P.state N x d w).side = false := by
              cases h : (P.state N x d w).side
              · rfl
              · have := hsw.1 h; omega
            have hmp_w := hsf hswF
            rw [(hstatic d w).2.2] at hmp_w
            have h1 := hx_mp w; rw [hmp_w] at h1
            obtain ⟨hp', hMw'⟩ := h1
            exact hMw'.symm
        refine ⟨u0, q.concat hadj, by rw [Walk.length_concat, hq_len], hu0, ?_, ?_⟩
        · intro i hi
          by_cases hik : i ≤ k
          · rw [walk_getVert_concat_of_le q hadj (by omega)]; exact hq_dist i hik
          · have hi_eq : i = k + 1 := by omega
            subst hi_eq
            have hlen : (q.concat hadj).length = k + 1 := by rw [Walk.length_concat, hq_len]
            have hgv : (q.concat hadj).getVert (k + 1) = w := by
              rw [← hlen, Walk.getVert_length]
            rw [hgv]; exact hdk
        · intro i hi
          by_cases hik : i < k
          · rw [walk_getVert_concat_of_le q hadj (by omega),
              walk_getVert_concat_of_le q hadj (by omega)]
            exact hq_alt i hik
          · have hi_eq : i = k := by omega
            rw [hi_eq, walk_getVert_concat_of_le q hadj (by omega)]
            have hlen : (q.concat hadj).length = k + 1 := by rw [Walk.length_concat, hq_len]
            have hgv1 : (q.concat hadj).getVert (k + 1) = w := by
              rw [← hlen, Walk.getVert_length]
            have hgv0 : q.getVert k = par := by rw [← hq_len, Walk.getVert_length]
            rw [hgv1, hgv0]
            exact hpar_M
    obtain ⟨u0, q, hq_len, hu0, hq_dist, hq_alt⟩ := hwalk _ v0 hv0_rt rfl
    have hv0_d_le : (P.state N x d v0).dist ≤ d := (hStageA d le_rfl v0 hv0_rt).1
    have hv0_d_odd : (P.state N x d v0).dist % 2 = 1 :=
      (hStageA d le_rfl v0 hv0_rt).2.1.1 hv0_side
    have hv0_notM : v0 ∉ M.verts := by
      have h1 := hx_mp v0
      rw [(hstatic d v0).2.2] at hv0_mp
      rw [hv0_mp] at h1
      exact h1
    have hq_path : q.IsPath := by
      refine Walk.IsPath.mk' ?_
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      have hsup_len : q.support.length = q.length + 1 := Walk.length_support q
      have hi : i.val ≤ q.length := by have := i.isLt; omega
      have hj : j.val ≤ q.length := by have := j.isLt; omega
      have hgi : q.support[i.val] = q.getVert i.val := (Walk.getVert_eq_support_getElem q hi).symm
      have hgj : q.support[j.val] = q.getVert j.val := (Walk.getVert_eq_support_getElem q hj).symm
      dsimp only at hij
      rw [hgi, hgj] at hij
      have hd1 := hq_dist i.val (by omega)
      have hd2 := hq_dist j.val (by omega)
      rw [hij] at hd1
      ext; omega
    have hq_ne : u0 ≠ v0 := by
      intro heq
      have h0 := hq_dist 0 (Nat.zero_le _)
      rw [q.getVert_zero, heq] at h0
      omega
    have hq_alt_sg : q.toSubgraph.spanningCoe.IsAlternating M.spanningCoe := by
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
          obtain ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (walk_adj_toSubgraph_iff q u0 z).1 hz
          · have hj0 : j = 0 := hq_path.getVert_injOn (by simp; omega) (by simp)
              (h1.trans q.getVert_zero.symm)
            subst hj0; exact h2.symm
          · have hj1 : j + 1 = 0 := hq_path.getVert_injOn (by simp; omega) (by simp)
              (h2.trans q.getVert_zero.symm)
            omega
        exact hbc ((h1 b hab).trans (h1 c hac).symm)
      have hil : i < q.length := by
        rcases hi_le.lt_or_eq with h | h
        · exact h
        · subst h
          have ha_v0 : a = v0 := ha_eq.symm.trans q.getVert_length
          rw [ha_v0] at hab hac
          have h1 : ∀ z, q.toSubgraph.Adj v0 z → z = q.getVert (q.length - 1) := by
            intro z hz
            obtain ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (walk_adj_toSubgraph_iff q v0 z).1 hz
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
        have := hq_alt (i - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at this
      have hnext : M.Adj (q.getVert i) (q.getVert (i + 1)) ↔ i % 2 = 1 := hq_alt i (by omega)
      subst ha_eq
      rcases hbN with rfl | rfl <;> rcases hcN with rfl | rfl
      · exact absurd rfl hbc
      · constructor
        · intro h1 h2; have := hprev.1 h1.symm; have := hnext.1 h2; omega
        · intro h2
          have hne1 : i % 2 ≠ 1 := fun h ↦ h2 (hnext.2 h)
          exact (hprev.2 (by omega)).symm
      · constructor
        · intro h1 h2; have := hnext.1 h1; have := hprev.1 h2.symm; omega
        · intro h2; have hne1 : (i - 1) % 2 ≠ 1 := fun h ↦ h2 (hprev.2 h).symm
          exact hnext.2 (by omega)
      · exact absurd rfl hbc
    have haug : M.IsAugmentingPath q := ⟨hq_path, hq_ne, hu0, hv0_notM, hq_alt_sg⟩
    have hgt := hno u0 v0 q haug
    omega
  funext u
  have honF : (sF u).onAugPath = false := by
    by_contra hne
    have honT : (sF u).onAugPath = true := bool_eq_true_of_ne_false hne
    have hhp := ((hStageC d le_rfl u).1 (h3d.symm ▸ honT)).1
    rw [h3d, (hfreezeB (3 * d) (by omega) u).1] at hhp
    rw [hno_hp u] at hhp
    exact nomatch hhp
  change augFlipOutput (sF u) = x u
  rw [augFlipOutput_eq]
  rw [honF]
  dsimp only [sF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [(hstatic (3 * d) u).1, (hstatic (3 * d) u).2.1, (hstatic (3 * d) u).2.2]
  cases hxu : x u with
  | mk u0 s0 m0 =>
    have h1 := hx_meta u; rw [hxu] at h1
    dsimp only at h1
    rw [h1.1, h1.2]

private theorem depthDBfsAugmentRaw_prog {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool} {M : G.Subgraph}
    {x : V → LocalBipartiteMatchingInput}
    (hx : IsValidBipartiteMatchingInput N uid side M x) {d : ℕ} (hd : 1 ≤ d)
    (hval_sub :
      let x' := (depthDBfsAugmentRaw d).run N x (3 * d)
      let M' := matchingOfPorts N (fun u ↦ (x' u).matchedPort)
      IsValidBipartiteMatchingInput N uid side M' x' ∧ M.verts ⊆ M'.verts)
    (hex : ∃ (u v : V) (p : G.Walk u v), M.IsAugmentingPath p ∧ p.length ≤ d) :
    M.edgeSet.ncard + 1 ≤
      (matchingOfPorts N (fun u ↦
        ((depthDBfsAugmentRaw d).run N x (3 * d) u).matchedPort)).edgeSet.ncard := by
  have hstatic := depthDBfsAugmentRaw_static N hx d
  have hStageA := fun r (hr : r ≤ d) ↦ depthDBfsAugmentRaw_stageA N hx hr
  have hStageB := fun r (hr : r ≤ d) ↦ depthDBfsAugmentRaw_stageB N hx hd hr
  have hfreezeA := fun r (hr : d ≤ r) ↦ depthDBfsAugmentRaw_freezeA N x r hr
  have hfreezeB := fun r (hr : 2 * d ≤ r) ↦ depthDBfsAugmentRaw_freezeB N x r hr
  have hd_initB := depthDBfsAugmentRaw_initB N x hd
  have hd_initC := depthDBfsAugmentRaw_initC N x hd
  rcases hx with ⟨hM, hbip, hx_meta, hx_mp⟩
  rcases hval_sub with ⟨⟨hM'_match, -, -, hM'_mp⟩, hsub⟩
  set P := depthDBfsAugmentRaw d
  set sF := P.state N x (3 * d)
  set x' := P.run N x (3 * d)
  set M' := matchingOfPorts N (fun u ↦ (x' u).matchedPort)
  have h3d : 2 * d + d = 3 * d := by omega
  have h2d : d + d = 2 * d := by omega
  rcases hex with ⟨u0, v0, p, hp_aug, hp_len⟩
  have hodd_side : ∀ {a b : V} (w : G.Walk a b), (side a = side b ↔ w.length % 2 = 0) := by
    intro a b w
    induction w with
    | nil => simp
    | @cons a b c hab _ ih =>
      have hne := hbip a b hab
      rw [Walk.length_cons]
      cases hsa : side a <;> cases hsb : side b <;> cases hsc : side c
      · rw [hsa, hsb] at hne; exact absurd rfl hne
      · rw [hsa, hsb] at hne; exact absurd rfl hne
      · rw [hsb, hsc] at ih; simp only [reduceCtorEq, false_iff] at ih
        simp only [true_iff]; omega
      · rw [hsb, hsc] at ih; simp only [true_iff] at ih
        simp only [reduceCtorEq, false_iff]; omega
      · rw [hsb, hsc] at ih; simp only [true_iff] at ih
        simp only [reduceCtorEq, false_iff]; omega
      · rw [hsb, hsc] at ih; simp only [reduceCtorEq, false_iff] at ih
        simp only [true_iff]; omega
      · rw [hsa, hsb] at hne; exact absurd rfl hne
      · rw [hsa, hsb] at hne; exact absurd rfl hne
  have hlen_odd : p.length % 2 = 1 := by
    by_contra hev
    have hnot0 : p.length ≠ 0 := fun h ↦ hp_aug.ne (Walk.eq_of_length_eq_zero h)
    have halt : ∀ i < p.length, M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ i % 2 = 1 := by
      intro i
      induction i with
      | zero =>
        intro _
        simp only [Nat.zero_mod, zero_ne_one, iff_false]
        intro h
        exact hp_aug.start_notMem (p.getVert_zero ▸ M.edge_vert h)
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have ha1 : p.toSubgraph.Adj (p.getVert (i + 1)) (p.getVert i) :=
          (walk_adj_toSubgraph_iff p _ _).2 ⟨i, by omega, Or.inr ⟨rfl, rfl⟩⟩
        have ha2 : p.toSubgraph.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) :=
          (walk_adj_toSubgraph_iff p _ _).2 ⟨i + 1, hi, Or.inl ⟨rfl, rfl⟩⟩
        have hne : p.getVert i ≠ p.getVert (i + 2) := fun heq ↦ by
          have := hp_aug.isPath.getVert_injOn (by simp; omega) (by simp; omega) heq
          omega
        have halt_step := hp_aug.isAlternating hne ha1 ha2
        simp only [Subgraph.spanningCoe_adj] at halt_step
        constructor
        · intro hM2
          have hnot1 : ¬ M.Adj (p.getVert i) (p.getVert (i + 1)) := fun h ↦
            (halt_step.1 h.symm) hM2
          have : i % 2 ≠ 1 := fun h ↦ hnot1 (hprev.2 h)
          omega
        · intro hmod
          have hnot1 : ¬ M.Adj (p.getVert (i + 1)) (p.getVert i) := fun h ↦ by
            have := hprev.1 h.symm; omega
          by_contra hnot2
          exact hnot1 (halt_step.2 hnot2)
    have hlast : M.Adj (p.getVert (p.length - 1)) (p.getVert p.length) := by
      have := (halt (p.length - 1) (by omega)).2 (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    exact hp_aug.end_notMem (p.getVert_length ▸ M.edge_vert hlast.symm)
  obtain ⟨uU, vV, q, hq_aug, hq_len, hsuU, hsvV⟩ :
      ∃ (uU vV : V) (q : G.Walk uU vV),
        M.IsAugmentingPath q ∧ q.length ≤ d ∧ side uU = false ∧ side vV = true := by
    cases hsu : side u0 with
    | false =>
      have hsv : side v0 = true := by
        have hne : side u0 ≠ side v0 := fun h ↦ by have := (hodd_side p).1 h; omega
        rw [hsu] at hne; exact bool_eq_true_of_ne_false (Ne.symm hne)
      exact ⟨u0, v0, p, hp_aug, hp_len, hsu, hsv⟩
    | true =>
      have hsv : side v0 = false := by
        have hne : side u0 ≠ side v0 := fun h ↦ by have := (hodd_side p).1 h; omega
        rw [hsu] at hne; exact bool_eq_false_of_ne_true (Ne.symm hne)
      refine ⟨v0, u0, p.reverse, ?_, by rw [Walk.length_reverse]; exact hp_len, hsv, hsu⟩
      refine ⟨hp_aug.isPath.reverse, hp_aug.ne.symm, hp_aug.end_notMem, hp_aug.start_notMem, ?_⟩
      simpa only [Walk.toSubgraph_reverse] using hp_aug.isAlternating
  have hq_alt : ∀ i < q.length, M.Adj (q.getVert i) (q.getVert (i + 1)) ↔ i % 2 = 1 := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.zero_mod, zero_ne_one, iff_false]
      intro h
      exact hq_aug.start_notMem (q.getVert_zero ▸ M.edge_vert h)
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have ha1 : q.toSubgraph.Adj (q.getVert (i + 1)) (q.getVert i) :=
        (walk_adj_toSubgraph_iff q _ _).2 ⟨i, by omega, Or.inr ⟨rfl, rfl⟩⟩
      have ha2 : q.toSubgraph.Adj (q.getVert (i + 1)) (q.getVert (i + 2)) :=
        (walk_adj_toSubgraph_iff q _ _).2 ⟨i + 1, hi, Or.inl ⟨rfl, rfl⟩⟩
      have hne : q.getVert i ≠ q.getVert (i + 2) := fun heq ↦ by
        have := hq_aug.isPath.getVert_injOn (by simp; omega) (by simp; omega) heq
        omega
      have halt_step := hq_aug.isAlternating hne ha1 ha2
      simp only [Subgraph.spanningCoe_adj] at halt_step
      constructor
      · intro hM2
        have hnot1 : ¬ M.Adj (q.getVert i) (q.getVert (i + 1)) := fun h ↦ (halt_step.1 h.symm) hM2
        have : i % 2 ≠ 1 := fun h ↦ hnot1 (hprev.2 h)
        omega
      · intro hmod
        have hnot1 : ¬ M.Adj (q.getVert (i + 1)) (q.getVert i) := fun h ↦ by
          have := hprev.1 h.symm; omega
        by_contra hnot2
        exact hnot1 (halt_step.2 hnot2)
  have hq_side : ∀ i ≤ q.length, side (q.getVert i) = true ↔ i % 2 = 1 := by
    intro i
    induction i with
    | zero => intro _; rw [q.getVert_zero, hsuU]; simp
    | succ i ih =>
      intro hi
      have hadj : G.Adj (q.getVert i) (q.getVert (i + 1)) := q.adj_getVert_succ (by omega)
      have hne := hbip _ _ hadj
      have hprev := ih (by omega)
      cases h1 : side (q.getVert i) <;> cases h2 : side (q.getVert (i + 1))
      · rw [h1, h2] at hne; exact absurd rfl hne
      · rw [h1] at hprev; simp only [reduceCtorEq, false_iff] at hprev
        simp only [true_iff]; omega
      · rw [h1] at hprev; simp only [true_iff] at hprev
        simp only [reduceCtorEq, false_iff]; omega
      · rw [h1, h2] at hne; exact absurd rfl hne
  have hreach_at : ∀ i ≤ q.length,
      (P.state N x i (q.getVert i)).rootID.isSome = true ∧
      (P.state N x i (q.getVert i)).dist ≤ i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [q.getVert_zero]
      change (augInit (x uU)).rootID.isSome = true ∧ (augInit (x uU)).dist ≤ 0
      rw [augInit_eq]
      have hmp0 : (x uU).matchedPort = none := by
        cases h : (x uU).matchedPort with
        | none => rfl
        | some p =>
          have h1 := hx_mp uU; rw [h] at h1
          obtain ⟨hp, hadj⟩ := h1
          exact absurd (M.edge_vert hadj) hq_aug.start_notMem
      rw [(hx_meta uU).2, hsuU, hmp0]
      simp
    | succ i ih =>
      intro hi
      obtain ⟨hi_rt, hi_le⟩ := ih (by omega)
      set a := q.getVert i
      set b := q.getVert (i + 1)
      have hadj : G.Adj a b := q.adj_getVert_succ (by omega)
      set t := (P.state N x i a).dist
      have ha_rt_t : (P.state N x t a).rootID.isSome = true ∧ (P.state N x t a).dist = t :=
        depthDBfsAugmentRaw_first_reached N x (by omega : i ≤ d) a hi_rt
      have hb_rt_t1 : (P.state N x (t + 1) b).rootID.isSome = true ∧
          (P.state N x (t + 1) b).dist ≤ t + 1 := by
        by_cases hb_prev : (P.state N x t b).rootID.isSome = true
        · have hst : (P.state N x (t + 1) b).rootID = (P.state N x t b).rootID ∧
              (P.state N x (t + 1) b).dist = (P.state N x t b).dist :=
            depthDBfsAugmentRaw_monoA_step N x (by omega : t < d) b hb_prev
          have hd_le := (hStageA t (by omega) b hb_prev).1
          exact ⟨hst.1 ▸ hb_prev, by omega⟩
        · have hb_none : (P.state N x t b).rootID.isNone = true := by
            cases h : (P.state N x t b).rootID
            · rfl
            · rw [h] at hb_prev; exact absurd rfl hb_prev
          cases hrid : (P.state N x t a).rootID with
          | none => rw [hrid] at ha_rt_t; simp at ha_rt_t
          | some rid =>
            have ht_par : t % 2 = i % 2 := by
              have h1 := (hStageA t (by omega) a ha_rt_t.1).2.1
              rw [(hstatic t a).2.1, ha_rt_t.2] at h1
              have hiff : t % 2 = 1 ↔ i % 2 = 1 := h1.symm.trans (hq_side i (by omega))
              by_cases htm : t % 2 = 1
              · have := hiff.1 htm; omega
              · have : i % 2 ≠ 1 := fun h ↦ htm (hiff.2 h)
                omega
            let pb : Fin (G.degree b) := N.port b ⟨a, hadj.symm⟩
            have hpb_sub : (N.port b).symm pb = ⟨a, hadj.symm⟩ := (N.port b).symm_apply_apply _
            have hpa_send : augSend d t (G.degree a) (P.state N x t a)
                (N.port a ⟨b, hadj⟩) = AugMsg.root rid := by
              rw [augSend_eq]
              simp only [show t < d by omega, hrid, ha_rt_t.2, ↓reduceIte]
              by_cases hev : t % 2 = 0
              · simp only [hev, ↓reduceIte, (hstatic t a).2.1, (hstatic t a).2.2]
                have hsa : side a = false := by
                  have h1 := hq_side i (by omega)
                  exact bool_eq_false_of_ne_true (fun h ↦ by have := h1.1 h; omega)
                have hnotM : (x a).matchedPort ≠ some (N.port a ⟨b, hadj⟩).val := by
                  intro hmeq
                  have h1 := hx_mp a; rw [hmeq] at h1
                  obtain ⟨hp', hadjM⟩ := h1
                  have hMab : M.Adj a b := by
                    have hsub : (N.port a).symm ⟨(N.port a ⟨b, hadj⟩).val, hp'⟩ = ⟨b, hadj⟩ :=
                      (N.port a).symm_apply_apply _
                    rw [hsub] at hadjM; exact hadjM
                  have := (hq_alt i (by omega)).1 hMab
                  omega
                simp [hsa, hnotM]
              · simp only [hev, ↓reduceIte, (hstatic t a).2.1, (hstatic t a).2.2]
                have hsa : side a = true := (hq_side i (by omega)).2 (by omega)
                have hMab : M.Adj a b := (hq_alt i (by omega)).2 (by omega)
                have hmeq : (x a).matchedPort = some (N.port a ⟨b, hadj⟩).val := by
                  cases h : (x a).matchedPort with
                  | none =>
                    have h1 := hx_mp a; rw [h] at h1
                    exact absurd (M.edge_vert hMab) h1
                  | some pval =>
                    have h1 := hx_mp a; rw [h] at h1
                    obtain ⟨hp', hadjM⟩ := h1
                    have hbeq : ((N.port a).symm ⟨pval, hp'⟩).1 = b :=
                      hM.eq_of_adj_left hadjM hMab
                    have hpeq : (⟨pval, hp'⟩ : Fin (G.degree a)) = N.port a ⟨b, hadj⟩ := by
                      apply (N.port a).symm.injective; ext; simpa using hbeq
                    rw [← congrArg Fin.val hpeq]
                simp [hsa, hmeq]
            have hsend_pb : augSend d t (G.degree ((N.port b).symm pb).1)
                (P.state N x t ((N.port b).symm pb).1)
                (N.port ((N.port b).symm pb).1 ⟨b, ((N.port b).symm pb).2.symm⟩) =
                AugMsg.root rid := by
              rw [hpb_sub]; exact hpa_send
            have hmin_is : (minAugRoot (G.degree b) fun p ↦
                augSend d t (G.degree ((N.port b).symm p).1)
                  (P.state N x t ((N.port b).symm p).1)
                  (N.port ((N.port b).symm p).1 ⟨b, ((N.port b).symm p).2.symm⟩)).isSome :=
              (minAugRoot_spec (G.degree b) _).2 ⟨pb, rid, hsend_pb⟩
            have hb_side : ((depthDBfsAugmentRaw d).state N x t b).side = side b :=
              (hstatic t b).2.1
            have hb_none' : ((depthDBfsAugmentRaw d).state N x t b).rootID.isNone = true :=
              hb_none
            dsimp only [P]
            rw [depthDBfsAugmentRaw_state_succ]
            rw [augRecv_eq]
            simp only [show t < d by omega, hb_none', hb_side, ↓reduceIte]
            by_cases hev : t % 2 = 0
            · have hsb : side b = true := (hq_side (i + 1) hi).2 (by omega)
              simp only [hev, hsb, ↓reduceIte]
              cases hm : minAugRoot (G.degree b) _ with
              | none => rw [hm] at hmin_is; simp at hmin_is
              | some _ => by_cases he : t + 1 = d <;> simp [he]
            · have hsb : side b = false := by
                have h1 := hq_side (i + 1) hi
                exact bool_eq_false_of_ne_true (fun h ↦ by have := h1.1 h; omega)
              simp only [hev, hsb, Bool.not_false, ↓reduceIte]
              cases hm : minAugRoot (G.degree b) _ with
              | none => rw [hm] at hmin_is; simp at hmin_is
              | some _ => by_cases he : t + 1 = d <;> simp [he]
      have hprop : (P.state N x (i + 1) b).rootID = (P.state N x (t + 1) b).rootID ∧
          (P.state N x (i + 1) b).dist = (P.state N x (t + 1) b).dist :=
        depthDBfsAugmentRaw_monoA_le N x (by omega : t + 1 ≤ i + 1) (by omega) b hb_rt_t1.1
      exact ⟨hprop.1 ▸ hb_rt_t1.1, by omega⟩
  have hvV_rt : (P.state N x d vV).rootID.isSome = true := by
    obtain ⟨h1, -⟩ := hreach_at q.length le_rfl
    rw [q.getVert_length] at h1
    exact (depthDBfsAugmentRaw_monoA_le N x hq_len le_rfl vV h1).1 ▸ h1
  have hvV_mp : (x vV).matchedPort = none := by
    cases h : (x vV).matchedPort with
    | none => rfl
    | some p =>
      have h1 := hx_mp vV; rw [h] at h1
      obtain ⟨hp, hadj⟩ := h1
      exact absurd (M.edge_vert hadj) hq_aug.end_notMem
  have hvV_hp_d : (P.state N x d vV).hasPath = true := by
    rw [(hd_initB vV).1, (hstatic d vV).2.1, (hstatic d vV).2.2, hsvV, hvV_mp, hvV_rt]
    rfl
  have hvV_hp_2d : (P.state N x (2 * d) vV).hasPath = true := by
    have := depthDBfsAugmentRaw_monoB_le N x d le_rfl vV hvV_hp_d
    rwa [h2d] at this
  have hex_root : ∃ r0 : V,
      (P.state N x (2 * d) r0).dist = 0 ∧ (P.state N x (2 * d) r0).hasPath = true := by
    suffices h : ∀ k v, (P.state N x (2 * d) v).dist = k →
        (P.state N x (2 * d) v).hasPath = true →
        ∃ r0 : V, (P.state N x (2 * d) r0).dist = 0 ∧ (P.state N x (2 * d) r0).hasPath = true from
      h _ vV rfl hvV_hp_2d
    intro k
    induction k with
    | zero => intro v hv hp; exact ⟨v, hv, hp⟩
    | succ k ihk =>
      intro v hv hp
      have hv_rt_d : (P.state N x d v).rootID.isSome = true := by
        have h1 := ((hStageB d le_rfl v).1 (h2d.symm ▸ hp)).1
        rwa [h2d, (hfreezeA (2 * d) (by omega) v).1] at h1
      have hv_dpos : 0 < (P.state N x d v).dist := by
        rw [← (hfreezeA (2 * d) (by omega) v).2.1]; omega
      obtain ⟨p, hpp, -, hpar_dist, -, -⟩ := (hStageA d le_rfl v hv_rt_d).2.2.2 hv_dpos
      have hpp_2d : (P.state N x (2 * d) v).parentPort = some p.val :=
        (hfreezeA (2 * d) (by omega) v).2.2.trans hpp
      have hpar_hp : (P.state N x (2 * d) ((N.port v).symm p).1).hasPath = true := by
        have h1 := (hStageB d le_rfl v).2 (by rw [h2d]; omega) (h2d.symm ▸ hp) p (h2d.symm ▸ hpp_2d)
        rwa [h2d] at h1
      have hpar_k : (P.state N x (2 * d) ((N.port v).symm p).1).dist = k := by
        rw [(hfreezeA (2 * d) (by omega) _).2.1]
        rw [(hfreezeA (2 * d) (by omega) v).2.1] at hv
        omega
      exact ihk ((N.port v).symm p).1 hpar_k hpar_hp
  obtain ⟨r0, hr0_dist, hr0_hp⟩ := hex_root
  have hr0_on : (sF r0).onAugPath = true := by
    have h0 : (P.state N x (2 * d) r0).onAugPath = true := by
      rw [hd_initC r0, hr0_dist, hr0_hp]; rfl
    have := depthDBfsAugmentRaw_monoC_le N x d le_rfl r0 h0
    rwa [h3d] at this
  have hr0_rt_d : (P.state N x d r0).rootID.isSome = true := by
    have h1 := ((hStageB d le_rfl r0).1 (h2d.symm ▸ hr0_hp)).1
    rwa [h2d, (hfreezeA (2 * d) (by omega) r0).1] at h1
  have hr0_d0 : (P.state N x d r0).dist = 0 := by
    rw [← (hfreezeA (2 * d) (by omega) r0).2.1]; exact hr0_dist
  obtain ⟨hr0_side, hr0_mp, -⟩ := (hStageA d le_rfl r0 hr0_rt_d).2.2.1 hr0_d0
  have hr0_notM : r0 ∉ M.verts := by
    have h1 := hx_mp r0
    rw [(hstatic d r0).2.2] at hr0_mp
    rw [hr0_mp] at h1
    exact h1
  have hr0_inM' : r0 ∈ M'.verts := by
    rcases ((hStageB d le_rfl r0).1 (h2d.symm ▸ hr0_hp)).2 with ⟨hs', -, -⟩ | ⟨p, hp_ac, -⟩
    · rw [(hstatic (d + d) r0).2.1, ← (hstatic d r0).2.1, hr0_side] at hs'; exact nomatch hs'
    · have hmp' : (x' r0).matchedPort = some p.val := by
        change (if (sF r0).onAugPath then
            if (sF r0).side then (sF r0).parentPort else (sF r0).acceptedChild
          else (sF r0).matchedPort) = some p.val
        have hsF : (sF r0).side = false := by
          rw [(hstatic (3 * d) r0).2.1, ← (hstatic d r0).2.1]; exact hr0_side
        simp only [hr0_on, hsF, Bool.false_eq_true, ↓reduceIte]
        rw [(hfreezeB (3 * d) (by omega) r0).2, ← h2d]; exact hp_ac
      have h1 := hM'_mp r0; rw [hmp'] at h1
      obtain ⟨hp', hadj⟩ := h1
      exact M'.edge_vert hadj
  have hlt_verts : M.verts.ncard < M'.verts.ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ hr0_notM (heq ▸ hr0_inM')⟩)
  rw [hM.ncard_verts_eq_two_mul, hM'_match.ncard_verts_eq_two_mul] at hlt_verts
  omega

/-- Exact soundness, progress, and fixpoint specification of `depthDBfsAugmentRaw d` (`d ≥ 1`).
Running `depthDBfsAugmentRaw d` for `3 * d` rounds on a valid bipartite matching input `x` for `M`
always yields a valid bipartite matching input `x'` for a matching `M'` with `M.verts ⊆ M'.verts`;
moreover, if `M` admits an augmenting path of length at most `d`, then `|M| + 1 ≤ |M'|`, whereas
if `HasNoShortAugmentingPath M d`, then `x' = x`. -/
theorem depthDBfsAugmentRaw_spec {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool} {M : G.Subgraph}
    {x : V → LocalBipartiteMatchingInput}
    (hx : IsValidBipartiteMatchingInput N uid side M x) {d : ℕ} (hd : 1 ≤ d) :
    let x' := (depthDBfsAugmentRaw d).run N x (3 * d)
    let M' := matchingOfPorts N (fun u ↦ (x' u).matchedPort)
    IsValidBipartiteMatchingInput N uid side M' x' ∧
    M.verts ⊆ M'.verts ∧
    ((∃ (u v : V) (p : G.Walk u v), M.IsAugmentingPath p ∧ p.length ≤ d) →
      M.edgeSet.ncard + 1 ≤ M'.edgeSet.ncard) ∧
    (HasNoShortAugmentingPath M d → x' = x) := by
  have hvs := depthDBfsAugmentRaw_valid_sub N hx hd
  exact ⟨hvs.1, hvs.2, depthDBfsAugmentRaw_prog N hx hd hvs, depthDBfsAugmentRaw_fix N hx hd⟩

/-! ### Multi-Phase Exact Bipartite Maximum Matching Schedule -/

/-- Repetitions of `depthDBfsAugmentRaw` in phase `j` for budget `m = 2 ^ e`. -/
@[expose] def augPhaseReps (m j : ℕ) : ℕ :=
  if j = 0 then m else m / 2 ^ (j - 1)

/-- Augmenting-path depth bound `d_j = 2^(j+1) - 1` in phase `j`. -/
@[expose] def augPhaseDepth (j : ℕ) : ℕ :=
  2 ^ (j + 1) - 1

/-- `augPhaseDepth j` is always at least `1`. -/
theorem one_le_augPhaseDepth (j : ℕ) : 1 ≤ augPhaseDepth j := by
  have := Nat.one_le_pow (j + 1) 2 two_pos
  dsimp only [augPhaseDepth]; omega

/-- Round count of phase `j` for budget `m`. -/
@[expose] def augPhaseRounds (m j : ℕ) : ℕ :=
  augPhaseReps m j * (3 * augPhaseDepth j)

/-- Total round count of phases `0, ..., e` for budget `m`. -/
@[expose] def augScheduleRounds (m : ℕ) : ℕ → ℕ
  | 0 => augPhaseRounds m 0
  | e + 1 => augScheduleRounds m e + augPhaseRounds m (e + 1)

/-- Zero-phase equation for `augScheduleRounds`. -/
theorem augScheduleRounds_zero (m : ℕ) : augScheduleRounds m 0 = m * 3 := by
  simp [augScheduleRounds, augPhaseRounds, augPhaseReps, augPhaseDepth]

/-- Successor-phase equation for `augScheduleRounds`. -/
theorem augScheduleRounds_succ (m e : ℕ) :
    augScheduleRounds m (e + 1) = augScheduleRounds m e + augPhaseRounds m (e + 1) := rfl

/-- Multi-phase exact matching protocol for budget `m = 2 ^ e` over phases `0, ..., e`. -/
@[expose] def augScheduleProto (m : ℕ) :
    ℕ → PortProtocol LocalBipartiteMatchingInput AugState AugMsg LocalBipartiteMatchingInput
  | 0 => portRepeat (3 * augPhaseDepth 0) (depthDBfsAugmentRaw (augPhaseDepth 0))
  | e + 1 =>
    portAppend (augScheduleProto m e) (augScheduleRounds m e)
      (portRepeat (3 * augPhaseDepth (e + 1)) (depthDBfsAugmentRaw (augPhaseDepth (e + 1))))

/-- Successor-phase equation for `augScheduleProto`. -/
theorem augScheduleProto_succ (m e : ℕ) :
    augScheduleProto m (e + 1) =
      portAppend (augScheduleProto m e) (augScheduleRounds m e)
        (portRepeat (3 * augPhaseDepth (e + 1)) (depthDBfsAugmentRaw (augPhaseDepth (e + 1)))) :=
  rfl

private theorem augScheduleProto_init (m e deg : ℕ) (x : LocalBipartiteMatchingInput) :
    (augScheduleProto m e).init deg x = augInit x := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [augScheduleProto_succ, portAppend_init]
    split_ifs
    · rfl
    · exact ih

private theorem augScheduleProto_output (m e : ℕ) :
    (augScheduleProto m e).output = augFlipOutput := by
  induction e <;> rfl

private theorem augScheduleProto_output_init (m e deg : ℕ) (x : LocalBipartiteMatchingInput) :
    (augScheduleProto m e).output ((augScheduleProto m e).init deg x) = x := by
  rw [augScheduleProto_init, augScheduleProto_output]
  exact depthDBfsAugmentRaw_output_init 1 deg x

/-- Round complexity bound for `augScheduleRounds (2 ^ e) e`: at most `(12 * e + 3) * 2 ^ e`. -/
theorem augScheduleRounds_le (e : ℕ) :
    augScheduleRounds (2 ^ e) e ≤ (12 * e + 3) * 2 ^ e := by
  suffices h : ∀ j ≤ e, augScheduleRounds (2 ^ e) j ≤ (12 * j + 3) * 2 ^ e from h e le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simp [augScheduleRounds, augPhaseRounds, augPhaseReps, augPhaseDepth]
    omega
  | succ j ih =>
    intro hj
    rw [augScheduleRounds]
    have hprev := ih (by omega)
    have hdiv : 2 ^ e / 2 ^ j = 2 ^ (e - j) := by
      have h1 : 2 ^ e = 2 ^ (e - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [h1, Nat.mul_div_cancel _ (pow_pos two_pos j)]
    have hphase : augPhaseRounds (2 ^ e) (j + 1) ≤ 12 * 2 ^ e := by
      simp only [augPhaseRounds, augPhaseReps, augPhaseDepth, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, hdiv]
      calc 2 ^ (e - j) * (3 * (2 ^ (j + 1 + 1) - 1))
          ≤ 2 ^ (e - j) * (3 * 2 ^ (j + 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (Nat.sub_le _ 1))
        _ = 3 * 2 ^ 2 * (2 ^ (e - j) * 2 ^ j) := by
            rw [pow_add 2 j 2]; ring
        _ = 12 * 2 ^ e := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]; ring
    linarith

/-- Soundness of `augScheduleProto` on ANY bipartite graph (even if `optMVC G > 2 ^ e`): the output
is always a valid bipartite matching input. -/
theorem augScheduleProto_valid {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool}
    (hbip : ∀ u v, G.Adj u v → side u ≠ side v) (m e : ℕ) :
    let x0 : V → LocalBipartiteMatchingInput := fun u ↦
      { uid := uid u, side := side u, matchedPort := none }
    let xF := (augScheduleProto m e).run N x0 (augScheduleRounds m e)
    let MF := matchingOfPorts N (fun u ↦ (xF u).matchedPort)
    IsValidBipartiteMatchingInput N uid side MF xF := by
  have hrep_valid : ∀ (d r : ℕ) (_hd : 1 ≤ d) (x : V → LocalBipartiteMatchingInput)
      (M : G.Subgraph), IsValidBipartiteMatchingInput N uid side M x →
      let x' := (portRepeat (3 * d) (depthDBfsAugmentRaw d)).run N x (r * (3 * d))
      IsValidBipartiteMatchingInput N uid side
        (matchingOfPorts N (fun u ↦ (x' u).matchedPort)) x' := by
    intro d r hd
    induction r with
    | zero =>
      intro x M hx
      have hrun : (portRepeat (3 * d) (depthDBfsAugmentRaw d)).run N x (0 * (3 * d)) = x := by
        rw [portRepeat_run N (by omega) _ (depthDBfsAugmentRaw_output_init d)]; rfl
      simp only [hrun]
      obtain ⟨hM', hmp'⟩ := matchingOfPorts_isMatching N (fun u ↦ (x u).matchedPort)
        (fun u p hp ↦ by
          obtain ⟨hplt, -, hv⟩ := isValidBipartiteMatchingInput_sym N hx u p hp
          exact ⟨hplt, hv⟩)
      exact ⟨hM', hx.2.1, hx.2.2.1, hmp'⟩
    | succ r ihr =>
      intro x M hx
      have hrun : (portRepeat (3 * d) (depthDBfsAugmentRaw d)).run N x ((r + 1) * (3 * d)) =
          (depthDBfsAugmentRaw d).run N
            ((portRepeat (3 * d) (depthDBfsAugmentRaw d)).run N x (r * (3 * d))) (3 * d) := by
        rw [portRepeat_run N (by omega) _ (depthDBfsAugmentRaw_output_init d),
          portRepeat_run N (by omega) _ (depthDBfsAugmentRaw_output_init d),
          Function.iterate_succ_apply']
      rw [hrun]
      exact (depthDBfsAugmentRaw_spec N (ihr x M hx) hd).1
  set x0 : V → LocalBipartiteMatchingInput := fun u ↦
    { uid := uid u, side := side u, matchedPort := none }
  have hvalid0 : IsValidBipartiteMatchingInput N uid side ⊥ x0 :=
    ⟨(fun _ h ↦ nomatch h), hbip, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ Set.notMem_empty _⟩
  induction e with
  | zero =>
    exact hrep_valid (augPhaseDepth 0) (augPhaseReps m 0) (by decide) x0 ⊥ hvalid0
  | succ e ihe =>
    have hrun : (augScheduleProto m (e + 1)).run N x0 (augScheduleRounds m (e + 1)) =
        (portRepeat (3 * augPhaseDepth (e + 1))
          (depthDBfsAugmentRaw (augPhaseDepth (e + 1)))).run N
            ((augScheduleProto m e).run N x0 (augScheduleRounds m e))
            (augPhaseRounds m (e + 1)) := by
      rw [augScheduleProto, augScheduleRounds,
        portAppend_run N _ _ (augScheduleProto_output_init m e)]
    dsimp only
    rw [hrun]
    have hd_pos : 1 ≤ augPhaseDepth (e + 1) := by
      simp only [augPhaseDepth]
      have : 1 ≤ 2 ^ (e + 1 + 1) := Nat.one_le_pow _ _ two_pos
      omega
    exact hrep_valid (augPhaseDepth (e + 1)) (augPhaseReps m (e + 1)) hd_pos _ _ ihe

/-- Exactness of `augScheduleProto (2 ^ e) e`: on any finite bipartite graph `G` with
`optMVC G ≤ 2 ^ e`, running `augScheduleProto (2 ^ e) e` for `augScheduleRounds (2 ^ e) e` rounds
starting from the empty matching yields a valid maximum matching of `G`. -/
theorem augScheduleProto_spec {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool}
    (hbip : ∀ u v, G.Adj u v → side u ≠ side v) (e : ℕ)
    (hopt : optMVC G ≤ 2 ^ e) :
    let x0 : V → LocalBipartiteMatchingInput := fun u ↦
      { uid := uid u, side := side u, matchedPort := none }
    let xF := (augScheduleProto (2 ^ e) e).run N x0 (augScheduleRounds (2 ^ e) e)
    let MF := matchingOfPorts N (fun u ↦ (xF u).matchedPort)
    IsValidBipartiteMatchingInput N uid side MF xF ∧ MF.IsMaximumMatching := by
  classical
  let _ := Fintype.ofFinite V
  set m := 2 ^ e
  set x0 : V → LocalBipartiteMatchingInput := fun u ↦
    { uid := uid u, side := side u, matchedPort := none }
  have hvalid0 : IsValidBipartiteMatchingInput N uid side ⊥ x0 :=
    ⟨(fun _ h ↦ nomatch h), hbip, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ Set.notMem_empty _⟩
  obtain ⟨Mopt, hMopt_max⟩ := G.exists_isMaximumMatching
  have hMopt_le_m : Mopt.edgeSet.ncard ≤ m := by
    have h1 : Mopt.edgeSet.ncard = Mopt.edgeFinset.card :=
      SimpleGraph.Subgraph.ncard_edgeSet_eq_card_edgeFinset Mopt
    rw [h1]
    exact (card_matching_le_optMVC hMopt_max.isMatching).trans hopt
  have hrep_spec : ∀ (d r : ℕ) (hd : 1 ≤ d) (x : V → LocalBipartiteMatchingInput) (M : G.Subgraph),
      IsValidBipartiteMatchingInput N uid side M x →
      let x' := (portRepeat (3 * d) (depthDBfsAugmentRaw d)).run N x (r * (3 * d))
      let M' := matchingOfPorts N (fun u ↦ (x' u).matchedPort)
      IsValidBipartiteMatchingInput N uid side M' x' ∧
      (HasNoShortAugmentingPath M' d ∨ M.edgeSet.ncard + r ≤ M'.edgeSet.ncard) := by
    intro d r hd
    induction r with
    | zero =>
      intro x M hx
      have hrun : (portRepeat (3 * d) (depthDBfsAugmentRaw d)).run N x (0 * (3 * d)) = x := by
        rw [portRepeat_run N (by omega) _ (depthDBfsAugmentRaw_output_init d)]
        rfl
      simp only [hrun]
      have hMeq : matchingOfPorts N (fun u ↦ (x u).matchedPort) = M := by
        rcases hx with ⟨hM, -, -, hx_mp⟩
        ext u v
        · constructor
          · rintro ⟨p, hpu, -⟩
            dsimp only at hpu
            have h1 := hx_mp u; rw [hpu] at h1
            obtain ⟨hp, hadj⟩ := h1
            exact M.edge_vert hadj
          · intro hu
            cases h : (x u).matchedPort with
            | none => have h1 := hx_mp u; rw [h] at h1; exact absurd hu h1
            | some p =>
              have h1 := hx_mp u; rw [h] at h1
              obtain ⟨hp, hadj⟩ := h1
              set w := ((N.port u).symm ⟨p, hp⟩).1
              have h2 := hx_mp w
              cases hw : (x w).matchedPort with
              | none => rw [hw] at h2; exact absurd (M.edge_vert hadj.symm) h2
              | some q =>
                rw [hw] at h2
                obtain ⟨hq, hadjw⟩ := h2
                have hu_eq : ((N.port w).symm ⟨q, hq⟩).1 = u :=
                  hM.eq_of_adj_left hadjw hadj.symm
                have hq_eq : (⟨q, hq⟩ : Fin (G.degree w)) =
                    N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩ := by
                  apply (N.port w).symm.injective; ext; simpa using hu_eq
                exact ⟨⟨p, hp⟩, h, by dsimp only; rw [hw, ← congrArg Fin.val hq_eq]⟩
        · constructor
          · rintro ⟨hadj, hpu, -⟩
            dsimp only at hpu
            have h1 := hx_mp u; rw [hpu] at h1
            obtain ⟨hp, hMuv⟩ := h1
            have hsub : (N.port u).symm ⟨(N.port u ⟨v, hadj⟩).val, hp⟩ = ⟨v, hadj⟩ :=
              (N.port u).symm_apply_apply _
            rw [hsub] at hMuv; exact hMuv
          · intro hMuv
            have hu : u ∈ M.verts := M.edge_vert hMuv
            have hv : v ∈ M.verts := M.edge_vert hMuv.symm
            have hpu : (x u).matchedPort = some (N.port u ⟨v, M.adj_sub hMuv⟩).val := by
              cases h : (x u).matchedPort with
              | none => have h1 := hx_mp u; rw [h] at h1; exact absurd hu h1
              | some p =>
                have h1 := hx_mp u; rw [h] at h1
                obtain ⟨hp, hadj'⟩ := h1
                have hveq := hM.eq_of_adj_left hadj' hMuv
                have hpeq : (⟨p, hp⟩ : Fin (G.degree u)) = N.port u ⟨v, M.adj_sub hMuv⟩ := by
                  apply (N.port u).symm.injective; ext; simpa using hveq
                rw [← congrArg Fin.val hpeq]
            have hpv : (x v).matchedPort = some (N.port v ⟨u, (M.adj_sub hMuv).symm⟩).val := by
              cases h : (x v).matchedPort with
              | none => have h1 := hx_mp v; rw [h] at h1; exact absurd hv h1
              | some p =>
                have h1 := hx_mp v; rw [h] at h1
                obtain ⟨hp, hadj'⟩ := h1
                have hueq := hM.eq_of_adj_left hadj' hMuv.symm
                have hpeq : (⟨p, hp⟩ : Fin (G.degree v)) = N.port v ⟨u, (M.adj_sub hMuv).symm⟩ := by
                  apply (N.port v).symm.injective; ext; simpa using hueq
                rw [← congrArg Fin.val hpeq]
            exact ⟨M.adj_sub hMuv, hpu, hpv⟩
      rw [hMeq]
      exact ⟨hx, Or.inr le_rfl⟩
    | succ r ihr =>
      intro x M hx
      have hrun_eq : (portRepeat (3 * d) (depthDBfsAugmentRaw d)).run N x
            ((r + 1) * (3 * d)) =
          (depthDBfsAugmentRaw d).run N
            ((portRepeat (3 * d) (depthDBfsAugmentRaw d)).run N x (r * (3 * d))) (3 * d) := by
        rw [portRepeat_run N (by omega) _ (depthDBfsAugmentRaw_output_init d),
          portRepeat_run N (by omega) _ (depthDBfsAugmentRaw_output_init d),
          Function.iterate_succ_apply']
      obtain ⟨hx_mid, hmid_or⟩ := ihr x M hx
      set xmid := (portRepeat (3 * d) (depthDBfsAugmentRaw d)).run N x (r * (3 * d))
      set Mmid := matchingOfPorts N (fun u ↦ (xmid u).matchedPort)
      obtain ⟨hx_fin, hsub_fin, hprog_fin, hfix_fin⟩ := depthDBfsAugmentRaw_spec N hx_mid hd
      rw [hrun_eq]
      refine ⟨hx_fin, ?_⟩
      by_cases haug : ∃ (u v : V) (p : G.Walk u v), Mmid.IsAugmentingPath p ∧ p.length ≤ d
      · have hstep := hprog_fin haug
        rcases hmid_or with hno | hcard
        · exfalso
          obtain ⟨u, v, p, hp, hlen⟩ := haug
          exact absurd (hno u v p hp) (by omega)
        · exact Or.inr (by omega)
      · push Not at haug
        have hno_mid : HasNoShortAugmentingPath Mmid d := fun u v p hp ↦ haug u v p hp
        have hxeq : (depthDBfsAugmentRaw d).run N xmid (3 * d) = xmid := hfix_fin hno_mid
        left
        simpa only [hxeq] using hno_mid
  have hphase : ∀ j ≤ e,
      let xj := (augScheduleProto m j).run N x0 (augScheduleRounds m j)
      let Mj := matchingOfPorts N (fun u ↦ (xj u).matchedPort)
      IsValidBipartiteMatchingInput N uid side Mj xj ∧
      HasNoShortAugmentingPath Mj (augPhaseDepth j) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨hval, hor⟩ := hrep_spec (augPhaseDepth 0) (augPhaseReps m 0) (by decide) x0 ⊥ hvalid0
      refine ⟨hval, ?_⟩
      rcases hor with hno | hcard
      · exact hno
      · have hmax : (matchingOfPorts N fun u ↦
            ((augScheduleProto m 0).run N x0
              (augScheduleRounds m 0) u).matchedPort).IsMaximumMatching := by
          rw [SimpleGraph.Subgraph.isMaximumMatching_iff_ncard]
          refine ⟨hval.1, fun M' hM' ↦ ?_⟩
          have h1 : M'.edgeSet.ncard ≤ Mopt.edgeSet.ncard :=
            (SimpleGraph.Subgraph.isMaximumMatching_iff_ncard.1 hMopt_max).2 M' hM'
          have hcard' : (⊥ : G.Subgraph).edgeSet.ncard + m ≤ (matchingOfPorts N fun u ↦
              ((augScheduleProto m 0).run N x0
                (augScheduleRounds m 0) u).matchedPort).edgeSet.ncard := by
            simpa only [augScheduleProto, augScheduleRounds, augPhaseRounds, augPhaseReps,
              ↓reduceIte] using hcard
          omega
        intro u v p hp
        exact absurd hp ((hval.1.isMaximumMatching_iff_forall_not_isAugmentingPath.1 hmax) u v p)
    | succ j ihj =>
      intro hj
      obtain ⟨hval_prev, hno_prev⟩ := ihj (by omega)
      set xprev := (augScheduleProto m j).run N x0 (augScheduleRounds m j)
      set Mprev := matchingOfPorts N (fun u ↦ (xprev u).matchedPort)
      have hrun : (augScheduleProto m (j + 1)).run N x0 (augScheduleRounds m (j + 1)) =
          (portRepeat (3 * augPhaseDepth (j + 1))
            (depthDBfsAugmentRaw (augPhaseDepth (j + 1)))).run N xprev
              (augPhaseRounds m (j + 1)) := by
        rw [augScheduleProto, augScheduleRounds,
          portAppend_run N _ _ (augScheduleProto_output_init m j)]
      have hd_pos : 1 ≤ augPhaseDepth (j + 1) := by
        simp only [augPhaseDepth]
        have : 1 ≤ 2 ^ (j + 1 + 1) := Nat.one_le_pow _ _ two_pos
        omega
      obtain ⟨hval_cur, hor⟩ := hrep_spec (augPhaseDepth (j + 1)) (augPhaseReps m (j + 1)) hd_pos
        xprev Mprev hval_prev
      rw [hrun]
      refine ⟨hval_cur, ?_⟩
      rcases hor with hno | hcard
      · exact hno
      · have hgap := matching_gap_le_of_no_short_augmenting_path hval_prev.1 hMopt_max.isMatching
          (k := 2 ^ j) (Nat.one_le_pow j 2 two_pos) (by
            have : 2 * 2 ^ j - 1 = augPhaseDepth j := by
              simp only [augPhaseDepth, pow_succ]; omega
            rwa [this])
        have hreps : augPhaseReps m (j + 1) = 2 ^ (e - j) := by
          simp only [augPhaseReps, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, m]
          have h1 : 2 ^ e = 2 ^ (e - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, Nat.mul_div_cancel _ (pow_pos two_pos j)]
        have hmul : 2 ^ (e - j) * 2 ^ j = m := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hMopt_le_cur : Mopt.edgeSet.ncard ≤
            (matchingOfPorts N fun u ↦
              ((portRepeat (3 * augPhaseDepth (j + 1))
                (depthDBfsAugmentRaw (augPhaseDepth (j + 1)))).run N xprev
                (augPhaseRounds m (j + 1)) u).matchedPort).edgeSet.ncard := by
          rw [augPhaseRounds, hreps]
          rw [hreps] at hcard
          have hpos : 0 < 2 ^ j + 1 := Nat.succ_pos _
          have hprod : (2 ^ j + 1) * Mopt.edgeSet.ncard ≤
              (2 ^ j + 1) * (Mprev.edgeSet.ncard + 2 ^ (e - j)) := by
            calc (2 ^ j + 1) * Mopt.edgeSet.ncard
                = 2 ^ j * Mopt.edgeSet.ncard + Mopt.edgeSet.ncard := by ring
              _ ≤ (2 ^ j + 1) * Mprev.edgeSet.ncard + m := add_le_add hgap hMopt_le_m
              _ ≤ (2 ^ j + 1) * Mprev.edgeSet.ncard + (2 ^ j + 1) * 2 ^ (e - j) := by
                  nlinarith [hmul]
              _ = (2 ^ j + 1) * (Mprev.edgeSet.ncard + 2 ^ (e - j)) := by ring
          have hle : Mopt.edgeSet.ncard ≤ Mprev.edgeSet.ncard + 2 ^ (e - j) :=
            Nat.le_of_mul_le_mul_left hprod hpos
          exact hle.trans hcard
        have hmax : (matchingOfPorts N fun u ↦
            ((portRepeat (3 * augPhaseDepth (j + 1))
              (depthDBfsAugmentRaw (augPhaseDepth (j + 1)))).run N xprev
              (augPhaseRounds m (j + 1)) u).matchedPort).IsMaximumMatching := by
          rw [SimpleGraph.Subgraph.isMaximumMatching_iff_ncard]
          refine ⟨hval_cur.1, fun M' hM' ↦ ?_⟩
          have h1 : M'.edgeSet.ncard ≤ Mopt.edgeSet.ncard :=
            (SimpleGraph.Subgraph.isMaximumMatching_iff_ncard.1 hMopt_max).2 M' hM'
          exact h1.trans hMopt_le_cur
        intro u v p hp
        exact absurd hp
          ((hval_cur.1.isMaximumMatching_iff_forall_not_isAugmentingPath.1 hmax) u v p)
  obtain ⟨hvalF, hnoF⟩ := hphase e le_rfl
  refine ⟨hvalF, ?_⟩
  rw [SimpleGraph.Subgraph.isMaximumMatching_iff_ncard]
  refine ⟨hvalF.1, fun M' hM' ↦ ?_⟩
  have h1 : M'.edgeSet.ncard ≤ Mopt.edgeSet.ncard :=
    (SimpleGraph.Subgraph.isMaximumMatching_iff_ncard.1 hMopt_max).2 M' hM'
  have hgap := matching_gap_le_of_no_short_augmenting_path hvalF.1 hMopt_max.isMatching
    (k := m) (Nat.one_le_pow e 2 two_pos) (by
      have : 2 * m - 1 = augPhaseDepth e := by simp only [augPhaseDepth, m, pow_succ]; omega
      rwa [this])
  nlinarith

end Papers.arxiv_2011_10014
