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

public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.PathCounting
public import Papers.arxiv_2011_10014.PathCountingCore
public import Papers.arxiv_2011_10014.PathCoveringCore
public import Papers.arxiv_2011_10014.PathCoveringDefs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Short-Augmenting-Path Elimination Proofs (Lemmas 3.3 & 3.4)

Proves Lemmas 3.3 (`lemma:onephase`) and 3.4 (`lemma:S1bound`) of Faour–Kuhn (2020) for the
deterministic `CONGEST` protocols `oneStageProtocol` and `multiStageProtocol`:

- **Lemma 3.3 (`lemma_onephase`)**: In `stageRounds Δ d = O(d^4 log Δ)` `CONGEST` rounds,
  `oneStageProtocol` eliminates all augmenting paths of odd length `d` by removing a matching-closed
  set `S_H` of size at most `2 * (d + 3) * (1 + d * Real.log Δ) * δ * optMVC H.spanningCoe`.
- **Lemma 3.4 (`lemma_S1bound`)**: In `multiStageRounds Δ k = O(k^5 log Δ)` `CONGEST` rounds,
  `multiStageProtocol` eliminates all augmenting paths of length at most `2k - 1` by removing a
  matching-closed set `S_1` of size at most
  `4 * k * (k + 1) * (1 + 2 * k * Real.log Δ) * δ * optMVC H.spanningCoe`.
-/

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph

public section

/-! ### Auxiliary Lemmas for `oneStageProtocol_spec` -/

/-- Upper bound `augPathCount H side M d u ≤ Δ ^ d` under max degree `≤ Δ` and
`HasNoShorterAugPath H side M d`. -/
private theorem augPathCount_le_pow_deg {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    {M : H.spanningCoe.Subgraph} {Δ d : ℕ} (hd_odd : d % 2 = 1)
    (hΔ : ∀ w : V, (by classical exact (Finset.univ.filter fun u ↦ H.Adj w u).card) ≤ Δ)
    (hno : HasNoShorterAugPath H side M d) (u : V) :
    augPathCount H side M d u ≤ Δ ^ d := by
  classical
  have hmul := augPathCount_eq_mul hbip hd_odd hno
  by_cases hex : ∃ i ≤ d, altLayer H side M i u
  · obtain ⟨i, hi, hui⟩ := hex
    rw [hmul.1 i hi u hui]
    calc altPrefixCount H side M i u * altSuffixCount H side M d (d - i) u
        ≤ Δ ^ i * Δ ^ (d - i) :=
          Nat.mul_le_mul (altPrefixCount_le_pow hΔ i u) (altSuffixCount_le_pow hΔ (d - i) u)
      _ = Δ ^ (i + (d - i)) := (pow_add Δ i (d - i)).symm
      _ = Δ ^ d := by rw [Nat.add_sub_cancel' hi]
  · push Not at hex
    rw [hmul.2 u hex]
    exact Nat.zero_le _

/-- Remaining uncovered paths after list `L` equal paths avoiding `expandCoverReps M L`. -/
private theorem greedyRem_eq_avoid {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} {M : H.spanningCoe.Subgraph} (hM : M.IsMatching)
    {d : ℕ} (hd_odd : d % 2 = 1) (L : List V)
    [DecidableEq (Fin (d + 1) → V)]
    [DecidablePred (IsAugPathOfLen H side M d)]
    [∀ u, DecidablePred fun p : Fin (d + 1) → V ↦ IsAugPathOfLen H side M d p ∧ ∃ j, p j = u]
    [DecidablePred fun p : Fin (d + 1) → V ↦
      IsAugPathOfLen H side M d p ∧
        ∀ j : Fin (d + 1), p j ∉ expandCoverReps M {u | u ∈ L}] :
    let U : Finset (Fin (d + 1) → V) := Finset.univ.filter (IsAugPathOfLen H side M d)
    let F : V → Finset (Fin (d + 1) → V) :=
      fun u ↦ Finset.univ.filter fun p ↦ IsAugPathOfLen H side M d p ∧ ∃ j, p j = u
    greedyRem U F L L.length =
      Finset.univ.filter fun p : Fin (d + 1) → V ↦
        IsAugPathOfLen H side M d p ∧
          ∀ j : Fin (d + 1), p j ∉ expandCoverReps M {u | u ∈ L} := by
  intro U F
  classical
  have hgen : ∀ (k : ℕ) (hk : k ≤ L.length),
      greedyRem U F L k =
        Finset.univ.filter fun p : Fin (d + 1) → V ↦
          IsAugPathOfLen H side M d p ∧
            ∀ idx : Fin k, ∀ j : Fin (d + 1), p j ≠ L[idx.val]'(by omega) := by
    intro k
    induction k with
    | zero =>
      intro _
      ext p; simp [greedyRem_zero, U]
    | succ k ih =>
      intro hk
      rw [greedyRem_succ]
      rw [List.getElem?_eq_getElem (by omega : k < L.length), ih (by omega)]
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, F, not_and,
        not_exists]
      constructor
      · rintro ⟨⟨hp, hall⟩, hnot⟩
        refine ⟨hp, fun ⟨idx, hidx⟩ j ↦ ?_⟩
        by_cases hlt : idx < k
        · exact hall ⟨idx, hlt⟩ j
        · have heq : idx = k := by omega
          subst heq; exact hnot hp j
      · rintro ⟨hp, hall⟩
        refine ⟨⟨hp, fun idx j ↦ hall ⟨idx.val, by omega⟩ j⟩, fun _ j ↦ hall ⟨k, by omega⟩ j⟩
  rw [hgen L.length le_rfl]
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hp, hall⟩
    refine ⟨hp, (augPath_avoids_expandCoverReps_iff hM hd_odd hp _).2 fun u hu j ↦ ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
    exact hall ⟨idx, hidx⟩ j
  · rintro ⟨hp, havoid⟩
    refine ⟨hp, fun idx j ↦ ?_⟩
    exact (augPath_avoids_expandCoverReps_iff hM hd_odd hp _).1 havoid _ (List.getElem_mem _) j

/-- `greedyRem` at prefix `k` of `L₁ ++ L₂` agrees with `greedyRem` on `L₁` when `k ≤ L₁.length`. -/
private theorem greedyRem_append_left {α ι : Type*} [DecidableEq α]
    (U : Finset α) (F : ι → Finset α) (L₁ L₂ : List ι) :
    ∀ k ≤ L₁.length, greedyRem U F (L₁ ++ L₂) k = greedyRem U F L₁ k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [greedyRem_succ, greedyRem_succ]
    rw [List.getElem?_append_left (by omega), ih (by omega)]

/-- `greedyRem` at `L₁.length + r` of `L₁ ++ L₂` equals `greedyRem (rem L₁) F L₂ r`. -/
private theorem greedyRem_append_right {α ι : Type*} [DecidableEq α]
    (U : Finset α) (F : ι → Finset α) (L₁ L₂ : List ι) :
    ∀ r, greedyRem U F (L₁ ++ L₂) (L₁.length + r) =
      greedyRem (greedyRem U F L₁ L₁.length) F L₂ r := by
  intro r
  induction r with
  | zero => rw [Nat.add_zero]; exact greedyRem_append_left U F L₁ L₂ L₁.length le_rfl
  | succ r ih =>
    rw [← Nat.add_assoc, greedyRem_succ, greedyRem_succ]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ih]

/-! ### Generalized Single-Stage Analysis & Lemma 3.3 -/

/-- **Generalized Single-Stage Theorem**: given `(H, M)` with max degree `≤ Δ`, odd `d ≥ 1`,
`HasNoShorterAugPath H side M d`, and an upper bound `B_pack` on every pairwise vertex-disjoint
packing of length-`d` augmenting paths in `(H, M)`, `oneStageProtocol` deletes a matching-closed
vertex set `S_H ⊆ H.verts` in `stageRounds Δ d` rounds such that `H \ S_H` has no augmenting paths
of length `≤ d` and `(S_H.card : ℝ) ≤ 2 * (d + 3) * (1 + d * Real.log Δ) * B_pack`. -/
theorem oneStageProtocol_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {Δ d B : ℕ} (hd_odd : d % 2 = 1) (hfit : Δ + 2 ≤ 2 ^ B)
    (uid : V → ℕ) (H : G.Subgraph) (side : V → Bool)
    (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    (hΔ : ∀ w : V, (by classical exact (Finset.univ.filter fun u ↦ H.Adj w u).card) ≤ Δ)
    (matchedPort : V → Option ℕ) (hvalid : IsValidPortMatching N H matchedPort)
    (hno : HasNoShorterAugPath H side (portMatchingSubgraph N H matchedPort hvalid) d)
    {B_pack : ℝ}
    (hpack : ∀ P : Finset (Fin (d + 1) → V),
      (∀ p ∈ P, IsAugPathOfLen H side (portMatchingSubgraph N H matchedPort hvalid) d p) →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ i j : Fin (d + 1), p i ≠ q j) →
      (P.card : ℝ) ≤ B_pack) :
    let M := portMatchingSubgraph N H matchedPort hvalid
    let x : V → PathCountInput := mkPathCountInput N uid H side matchedPort
    let out := (oneStageProtocol Δ d B hfit).run N x (stageRounds Δ d)
    ∃ S_H : Finset V,
      (∀ u ∈ S_H, u ∈ H.verts) ∧
      IsMatchingClosed M (S_H : Set V) ∧
      (∀ u, out u = mkPathCountInput N uid (deleteVertsSubgraph H (S_H : Set V)) side
        (fun v ↦ by classical exact if v ∈ S_H then none else matchedPort v) u) ∧
      HasNoShorterAugPath (deleteVertsSubgraph H (S_H : Set V)) side
        (deleteVertsMatching H M (S_H : Set V)) (d + 2) ∧
      (S_H.card : ℝ) ≤
        2 * ((d + 3 : ℕ) : ℝ) * (1 + (d : ℝ) * Real.log (Δ : ℝ)) * B_pack := by
  classical
  intro M x out
  have hM : M.IsMatching := portMatchingSubgraph_isMatching N hvalid
  have hBpack_nn : 0 ≤ B_pack := by
    have := hpack ∅ (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    simpa using this
  -- Handle trivial `Δ = 0` separately (zero edges, zero rounds, `S_H = ∅`).
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    have hph0 : stagePhases 0 d = 0 := by
      rw [stagePhases_eq, zero_pow (show d ≠ 0 by omega)]; simp
    have hst0 : stageRounds 0 d = 0 := by rw [stageRounds_eq, stageSteps_eq, hph0]; simp
    refine ⟨∅, (fun _ h ↦ nomatch h), (fun _ _ _ ↦ by simp), ?_, ?_, ?_⟩
    · intro u
      have hout : out u = x u := by
        dsimp only [out]; rw [hst0]; rfl
      rw [hout, Finset.coe_empty, deleteVertsSubgraph_empty]
      simp [x]
    · intro d' hd' hodd ⟨p, hp⟩
      have hadj : H.Adj (p 0) (p ⟨1, by omega⟩) := (hp.2.1 ⟨0, by omega⟩).1
      have hcard := hΔ (p 0)
      have hmem : p ⟨1, by omega⟩ ∈ Finset.univ.filter (fun u ↦ H.Adj (p 0) u) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩
      have hpos : 0 < (Finset.univ.filter (fun u ↦ H.Adj (p 0) u)).card :=
        Finset.card_pos.2 ⟨_, hmem⟩
      omega
    · simp only [Finset.card_empty, Nat.cast_zero, Real.log_zero, mul_zero, add_zero, mul_one]
      positivity
  -- Main case `Δ ≥ 1`: `stagePhases Δ d ≥ 1`, `Δ ^ d < 2 ^ (stagePhases Δ d)`.
  have hΔ_pos : 1 ≤ Δ := by omega
  have hpow_pos : 1 ≤ Δ ^ d := Nat.one_le_pow d Δ hΔ_pos
  have hph_pos : 1 ≤ stagePhases Δ d := by
    rw [stagePhases_eq]
    exact Nat.clog_pos one_lt_two (by omega)
  have hpow_lt : Δ ^ d < 2 ^ stagePhases Δ d := by
    have hle : Δ ^ d + 1 ≤ 2 ^ stagePhases Δ d := Nat.le_pow_clog one_lt_two (Δ ^ d + 1)
    omega
  let U : Finset (Fin (d + 1) → V) := Finset.univ.filter (IsAugPathOfLen H side M d)
  let F : V → Finset (Fin (d + 1) → V) := fun u ↦
    Finset.univ.filter fun p ↦ IsAugPathOfLen H side M d p ∧ ∃ j, p j = u
  let T_lvl := 2 * d ^ 2 + d + 2
  let stepProto : ℕ → CongestProtocol B PathCountInput _ PathCountInput :=
    fun s ↦ oneLevelStep Δ d B hfit (levelOfStep d s) (threshOfStep Δ d s)
  have hout_eq : out = seqIdxRun N T_lvl stepProto x (stageSteps Δ d) :=
    portSeqIdx_run N (by omega) stepProto x (stageSteps Δ d)
  -- Track cumulative chosen representatives `L : List V` across steps `s = 0 .. stageSteps`.
  have htrace : ∀ s ≤ stageSteps Δ d,
      ∃ L : List V,
        let S_s : Set V := expandCoverReps M {u | u ∈ L}
        (∀ u ∈ L, IsCoverRep H side M u) ∧
        (∀ u, seqIdxRun N T_lvl stepProto x s u =
          mkPathCountInput N uid (deleteVertsSubgraph H S_s) side
            (fun v ↦ if v ∈ S_s then none else matchedPort v) u) ∧
        (∀ (r : Fin L.length),
          0 < (F (L[r.val]'r.isLt) ∩ greedyRem U F L r.val).card) ∧
        (∀ (r : Fin L.length) (y : V),
          (F y ∩ greedyRem U F L r.val).card ≤
            2 * (F (L[r.val]'r.isLt) ∩ greedyRem U F L r.val).card) ∧
        (∀ (i : ℕ), i * stageLevels d ≤ s → ∀ y : V,
          (F y ∩ greedyRem U F L L.length).card < 2 ^ (stagePhases Δ d - i)) ∧
        (∀ (i t : ℕ), t < stageLevels d → i * stageLevels d + t < s →
          ∀ y : V, IsCoverRep H side M y →
            altLayer (deleteVertsSubgraph H S_s) side (deleteVertsMatching H M S_s)
              (levelOfStep d t) y →
            (F y ∩ greedyRem U F L L.length).card < 2 ^ (stagePhases Δ d - 1 - i)) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨[], (fun _ h ↦ nomatch h), ?_, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, ?_, ?_⟩
      · intro u
        have hS0 : expandCoverReps M {v : V | v ∈ ([] : List V)} = ∅ := by
          ext w; simp [mem_expandCoverReps_iff]
        rw [seqIdxRun_zero, hS0, deleteVertsSubgraph_empty]
        simp [x]
      · intro i hi y
        have hi0 : i = 0 := by
          have hlv : 0 < stageLevels d := by rw [stageLevels_eq]; omega
          rcases Nat.eq_zero_or_pos i with rfl | hpos
          · rfl
          · have : 1 * stageLevels d ≤ i * stageLevels d := Nat.mul_le_mul_right _ hpos
            omega
        subst hi0
        rw [Nat.sub_zero]
        have hcard : (F y ∩ greedyRem U F [] 0).card = augPathCount H side M d y := by
          rw [augPathCount_eq_card, greedyRem_zero]
          congr 1; ext p
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, F, U]
          tauto
        rw [List.length_nil, hcard]
        exact lt_of_le_of_lt (augPathCount_le_pow_deg hbip hd_odd hΔ hno y) hpow_lt
      · intro _ _ _ hlt; omega
    | succ s ih =>
      obtain ⟨L, hLrep, hLout, hLpos, hL2, hLphase, hLlvl⟩ := ih (by omega)
      let S_s : Set V := expandCoverReps M {u | u ∈ L}
      have hcl_s : IsMatchingClosed M S_s := expandCoverReps_isMatchingClosed hM _
      let H_s := deleteVertsSubgraph H S_s
      let mp_s : V → Option ℕ := fun v ↦ if v ∈ S_s then none else matchedPort v
      have hval_s : IsValidPortMatching N H_s mp_s := isValidPortMatching_deleteVerts N hvalid hcl_s
      have hMs_eq : portMatchingSubgraph N H_s mp_s hval_s = deleteVertsMatching H M S_s :=
        portMatchingSubgraph_deleteVerts N hvalid hcl_s
      let M_s := deleteVertsMatching H M S_s
      have hno_s : HasNoShorterAugPath H_s side M_s d := hasNoShorterAugPath_deleteVerts S_s hno
      have hbip_s := deleteVertsSubgraph_bip hbip S_s
      have hΔ_s := deleteVertsSubgraph_deg_le hΔ S_s
      let i := s / stageLevels d
      let t := s % stageLevels d
      have hlv_pos : 0 < stageLevels d := by rw [stageLevels_eq]; omega
      have ht_lt : t < stageLevels d := Nat.mod_lt s hlv_pos
      have hs_eq : i * stageLevels d + t = s := by
        dsimp only [i, t]; rw [mul_comm, Nat.div_add_mod]
      have hi_lt : i < stagePhases Δ d := by
        have hsteps : stageSteps Δ d = stagePhases Δ d * stageLevels d := rfl
        have : i * stageLevels d < stagePhases Δ d * stageLevels d := by omega
        exact Nat.lt_of_mul_lt_mul_right this
      let ℓ := levelOfStep d s
      let τ := threshOfStep Δ d s
      have hτ_pos : 1 ≤ τ := Nat.one_le_two_pow
      have h2τ : 2 ^ (stagePhases Δ d - i) = 2 * τ := by
        dsimp only [τ]; rw [threshOfStep_eq]
        have heq : stagePhases Δ d - i = (stagePhases Δ d - 1 - i) + 1 := by omega
        rw [heq, pow_succ']
      let pcOut := (pathCountProtocol Δ d B hfit).run N (seqIdxRun N T_lvl stepProto x s)
        (2 * d ^ 2 + d)
      have hpc : ∀ u,
          ((∀ k ≤ d, (pcOut u).1 = some k ↔ altLayer H_s side M_s k u) ∧
           ((pcOut u).1 = none ↔ ∀ k ≤ d, ¬ altLayer H_s side M_s k u)) ∧
          (pcOut u).2 = augPathCount H_s side M_s d u := by
        have hTpc : 2 * d ^ 2 + d = d + d * d + d * d := by ring
        have hspec := pathCountProtocol_spec N hd_odd hfit uid H_s side hbip_s hΔ_s mp_s hval_s
          (hMs_eq.symm ▸ hno_s)
        intro u
        have hrun_eq : seqIdxRun N T_lvl stepProto x s =
            fun v ↦
              { sub := mkLocalSubgraphInput N uid H_s v,
                side := side v,
                matchedPort := mp_s v } :=
          funext fun v ↦ (hLout v).trans
            (PathCountInput.ext (mkPathCountInput_sub ..) (mkPathCountInput_side ..)
              (mkPathCountInput_matchedPort ..))
        dsimp only [pcOut]
        rw [hTpc, hrun_eq]
        simpa [hMs_eq, M_s] using hspec u
      let sel : V → Bool := fun u ↦ levelSelected ℓ τ (seqIdxRun N T_lvl stepProto x s u) (pcOut u)
      have hℓ_le : ℓ ≤ d := by
        change (if s % ((d + 3) / 2) = 0 then 0 else 2 * (s % ((d + 3) / 2)) - 1) ≤ d
        split_ifs with h0
        · exact Nat.zero_le d
        · have : s % ((d + 3) / 2) < (d + 3) / 2 := Nat.mod_lt s (by omega)
          omega
      have hsel_iff : ∀ u, sel u = true ↔
          u ∈ H_s.verts ∧ altLayer H_s side M_s ℓ u ∧ τ ≤ augPathCount H_s side M_s d u ∧
          IsCoverRep H side M u := by
        intro u
        dsimp only [sel]
        rw [levelSelected_eq, hLout u, mkPathCountInput_sub, mkPathCountInput_matchedPort,
          mkPathCountInput_side, mkLocalSubgraphInput_inV']
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
          Option.isNone_iff_eq_none, (hpc u).1.1 ℓ hℓ_le, (hpc u).2]
        constructor
        · rintro ⟨⟨⟨huH, huL⟩, huC⟩, huRep⟩
          refine ⟨huH, huL, huC, huH.1, ?_⟩
          rcases huRep with hnone | hside
          · simp only [huH.2, ↓reduceIte] at hnone
            exact Or.inl (by rw [mem_portMatchingSubgraph_verts]; simp [hnone])
          · exact Or.inr hside
        · rintro ⟨huH, huL, huC, _, huRep⟩
          refine ⟨⟨⟨huH, huL⟩, huC⟩, ?_⟩
          rcases huRep with hunm | hside
          · left
            change (if u ∈ S_s then none else matchedPort u) = none
            simp only [huH.2, ↓reduceIte]
            cases hm : matchedPort u with
            | none => rfl
            | some q =>
              exact absurd ((mem_portMatchingSubgraph_verts N hvalid u).2 (by simp [hm])) hunm
          · exact Or.inr hside
      let batch : Finset V := Finset.univ.filter fun u ↦ sel u = true
      let L' := L ++ batch.toList
      let Del_s : Set V := expandCoverReps M_s {u | sel u = true}
      have hDel_eq : expandCoverReps M {u | u ∈ L'} = S_s ∪ Del_s := by
        ext w
        simp only [mem_expandCoverReps_iff, L', List.mem_append, Finset.mem_toList, batch,
          Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union, Set.mem_ofPred_eq,
          S_s, Del_s]
        constructor
        · rintro ((hwL | hwsel) | ⟨u, huL | husel, hMuw⟩)
          · exact Or.inl (Or.inl hwL)
          · exact Or.inr (Or.inl hwsel)
          · exact Or.inl (Or.inr ⟨u, huL, hMuw⟩)
          · have huHs := ((hsel_iff u).1 husel).1
            have huNotS : u ∉ S_s := huHs.2
            have hwNotS : w ∉ S_s := fun hw ↦ huNotS ((hcl_s u w hMuw).2 hw)
            exact Or.inr (Or.inr ⟨u, husel, ⟨hMuw, huNotS, hwNotS⟩⟩)
        · rintro ((hwL | ⟨u, huL, hMuw⟩) | (hwsel | ⟨u, husel, hMuw⟩))
          · exact Or.inl (Or.inl hwL)
          · exact Or.inr ⟨u, Or.inl huL, hMuw⟩
          · exact Or.inl (Or.inr hwsel)
          · exact Or.inr ⟨u, Or.inr husel, hMuw.1⟩
      have hnext_out : ∀ u, seqIdxRun N T_lvl stepProto x (s + 1) u =
          mkPathCountInput N uid (deleteVertsSubgraph H (expandCoverReps M {v | v ∈ L'})) side
            (fun v ↦ if v ∈ expandCoverReps M {v | v ∈ L'} then none else matchedPort v) u := by
        intro u
        have h2B : 2 ≤ 2 ^ B := by omega
        have hstep_run : seqIdxRun N T_lvl stepProto x (s + 1) u =
            (deleteWithPartnerProtocol B h2B).run N
              (fun v ↦ (seqIdxRun N T_lvl stepProto x s v, sel v)) 2 u := by
          rw [seqIdxRun_succ]
          exact congrFun (oneLevelStep_run N Δ d B hfit ℓ τ (seqIdxRun N T_lvl stepProto x s)) u
        rw [hstep_run]
        have hdel_spec := deleteWithPartnerProtocol_spec N h2B uid H_s side mp_s hval_s sel u
        have hxin : (fun v ↦ (seqIdxRun N T_lvl stepProto x s v, sel v)) =
            (fun v ↦ (mkPathCountInput N uid H_s side mp_s v, sel v)) :=
          funext fun v ↦ Prod.ext (hLout v) rfl
        rw [hxin, hdel_spec]
        have hsub_eq : deleteVertsSubgraph H_s
              (expandCoverReps (portMatchingSubgraph N H_s mp_s hval_s) {v | sel v = true}) =
            deleteVertsSubgraph H (expandCoverReps M {v | v ∈ L'}) := by
          rw [hMs_eq, hDel_eq, deleteVertsSubgraph_deleteVertsSubgraph]
        have hmp_eq : (fun v ↦ if v ∈ expandCoverReps (portMatchingSubgraph N H_s mp_s hval_s)
              {v | sel v = true} then none else mp_s v) =
            (fun v ↦ if v ∈ expandCoverReps M {v | v ∈ L'} then none else matchedPort v) := by
          funext v
          rw [hMs_eq, hDel_eq]
          by_cases h1 : v ∈ S_s <;>
            by_cases h2 : v ∈ expandCoverReps (deleteVertsMatching H M S_s) {v | sel v = true} <;>
            simp [mp_s, Del_s, M_s, h1, h2]
        rw [hsub_eq, hmp_eq]
      have hF_rem_s : ∀ u, (F u ∩ greedyRem U F L L.length).card =
          augPathCount H_s side M_s d u := by
        intro u
        rw [greedyRem_eq_avoid hM hd_odd L, augPathCount_deleteVerts_eq S_s (by omega) u]
        congr 1; ext p
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, F, S_s]
        tauto
      have hbatch_disj : ∀ u₁ ∈ batch, ∀ u₂ ∈ batch, u₁ ≠ u₂ →
          Disjoint (F u₁ ∩ greedyRem U F L L.length) (F u₂ ∩ greedyRem U F L L.length) := by
        intro u₁ hu₁ u₂ hu₂ hne
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have hrem := (Finset.mem_inter.1 hp1).2
        rw [greedyRem_eq_avoid hM hd_odd L, Finset.mem_filter] at hrem
        have hp_s : IsAugPathOfLen H_s side M_s d p :=
          (isAugPathOfLen_deleteVerts_iff S_s (by omega) p).2 hrem.2
        have hlay := ((isAugPathOfLen_iff_layered hbip_s hd_odd hno_s p).1 hp_s).1
        obtain ⟨j₁, hj₁⟩ := (Finset.mem_filter.1 (Finset.mem_inter.1 hp1).1).2.2
        obtain ⟨j₂, hj₂⟩ := (Finset.mem_filter.1 (Finset.mem_inter.1 hp2).1).2.2
        have hl1 : altLayer H_s side M_s ℓ u₁ := ((hsel_iff u₁).1 (Finset.mem_filter.1 hu₁).2).2.1
        have hl2 : altLayer H_s side M_s ℓ u₂ := ((hsel_iff u₂).1 (Finset.mem_filter.1 hu₂).2).2.1
        have hj1_eq : j₁.val = ℓ := by
          by_contra h; exact altLayer_disjoint h (hj₁ ▸ hlay j₁) hl1
        have hj2_eq : j₂.val = ℓ := by
          by_contra h; exact altLayer_disjoint h (hj₂ ▸ hlay j₂) hl2
        exact hne (hj₁.symm.trans ((congrArg p (Fin.ext (hj1_eq.trans hj2_eq.symm))).trans hj₂))
      have hbatch_unchanged : ∀ (k : Fin batch.toList.length),
          F (batch.toList[k.val]'k.isLt) ∩ greedyRem U F L' (L.length + k.val) =
            F (batch.toList[k.val]'k.isLt) ∩ greedyRem U F L L.length := by
        intro k
        let u := batch.toList[k.val]'k.isLt
        have hu_mem : u ∈ batch := Finset.mem_toList.1 (List.getElem_mem k.isLt)
        rw [greedyRem_append_right]
        ext p
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hpu, hprem⟩
          exact ⟨hpu, greedyRem_subset_U _ F batch.toList k.val hprem⟩
        · rintro ⟨hpu, hprem⟩
          refine ⟨hpu, ?_⟩
          have hsub : ∀ m ≤ k.val, p ∈ greedyRem (greedyRem U F L L.length) F batch.toList m := by
            intro m hm
            induction m with
            | zero => exact hprem
            | succ m ihm =>
              rw [greedyRem_succ]
              have hmlt : m < batch.toList.length := by omega
              rw [List.getElem?_eq_getElem hmlt, Finset.mem_sdiff]
              refine ⟨ihm (by omega), fun hpv ↦ ?_⟩
              let v := batch.toList[m]'hmlt
              have hv_mem : v ∈ batch := Finset.mem_toList.1 (List.getElem_mem hmlt)
              have hne : v ≠ u := by
                have hnd := Finset.nodup_toList batch
                rw [List.nodup_iff_injective_getElem] at hnd
                intro heq
                have := congrArg Fin.val (hnd (a₁ := ⟨m, hmlt⟩) (a₂ := ⟨k.val, k.isLt⟩) heq)
                dsimp only at this
                omega
              exact Finset.disjoint_left.1 (hbatch_disj v hv_mem u hu_mem hne)
                (Finset.mem_inter.2 ⟨hpv, hprem⟩) (Finset.mem_inter.2 ⟨hpu, hprem⟩)
          exact hsub k.val le_rfl
      refine ⟨L', ?_, hnext_out, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.1 hu with huL | huB
        · exact hLrep u huL
        · exact ((hsel_iff u).1 (Finset.mem_filter.1 (Finset.mem_toList.1 huB)).2).2.2.2
      · intro r
        by_cases hr : r.val < L.length
        · have hget : L'[r.val]'r.isLt = L[r.val]'hr := List.getElem_append_left hr
          rw [hget, greedyRem_append_left U F L batch.toList r.val (by omega)]
          exact hLpos ⟨r.val, hr⟩
        · have hklt : r.val - L.length < batch.toList.length := by
            have := r.isLt; simp only [L', List.length_append] at this; omega
          have hget : L'[r.val]'r.isLt = batch.toList[r.val - L.length]'hklt :=
            List.getElem_append_right (by omega)
          have hrem_eq : greedyRem U F L' r.val =
              greedyRem U F L' (L.length + (r.val - L.length)) :=
            congrArg (greedyRem U F L') (by omega)
          rw [hget, hrem_eq, hbatch_unchanged ⟨r.val - L.length, hklt⟩, hF_rem_s]
          dsimp only
          have hsel_u := (Finset.mem_filter.1 (Finset.mem_toList.1 (List.getElem_mem hklt))).2
          have hge := ((hsel_iff _).1 hsel_u).2.2.1
          omega
      · intro r y
        by_cases hr : r.val < L.length
        · have hget : L'[r.val]'r.isLt = L[r.val]'hr := List.getElem_append_left hr
          rw [hget, greedyRem_append_left U F L batch.toList r.val (by omega)]
          exact hL2 ⟨r.val, hr⟩ y
        · have hklt : r.val - L.length < batch.toList.length := by
            have := r.isLt; simp only [L', List.length_append] at this; omega
          have hget : L'[r.val]'r.isLt = batch.toList[r.val - L.length]'hklt :=
            List.getElem_append_right (by omega)
          have hrem_eq : greedyRem U F L' r.val =
              greedyRem U F L' (L.length + (r.val - L.length)) :=
            congrArg (greedyRem U F L') (by omega)
          rw [hget, hrem_eq, hbatch_unchanged ⟨r.val - L.length, hklt⟩, hF_rem_s]
          dsimp only
          have hsel_u := (Finset.mem_filter.1 (Finset.mem_toList.1 (List.getElem_mem hklt))).2
          have hge : τ ≤ augPathCount H_s side M_s d (batch.toList[r.val - L.length]'hklt) :=
            ((hsel_iff _).1 hsel_u).2.2.1
          have hsub_rem : greedyRem U F L' (L.length + (r.val - L.length)) ⊆
              greedyRem U F L L.length := by
            rw [greedyRem_append_right]
            exact greedyRem_subset_U _ F batch.toList _
          have hy_le : (F y ∩ greedyRem U F L' (L.length + (r.val - L.length))).card ≤
              (F y ∩ greedyRem U F L L.length).card :=
            Finset.card_le_card (Finset.inter_subset_inter_left hsub_rem)
          have hy_lt : (F y ∩ greedyRem U F L L.length).card < 2 ^ (stagePhases Δ d - i) :=
            hLphase i (by omega) y
          rw [h2τ] at hy_lt
          omega
      · intro i' hi' y
        have hrem_sub : greedyRem U F L' L'.length ⊆ greedyRem U F L L.length := by
          rw [show L'.length = L.length + batch.toList.length by simp [L'], greedyRem_append_right]
          exact greedyRem_subset_U _ F batch.toList _
        by_cases hle_s : i' * stageLevels d ≤ s
        · exact lt_of_le_of_lt
            (Finset.card_le_card (Finset.inter_subset_inter_left hrem_sub))
            (hLphase i' hle_s y)
        · have hi'_eq : i' = i + 1 := by
            have h1 : i' * stageLevels d = s + 1 := by omega
            have h2 : i * stageLevels d < i' * stageLevels d := by omega
            have h3 : i < i' := Nat.lt_of_mul_lt_mul_right h2
            have h4 : i' * stageLevels d ≤ (i + 1) * stageLevels d := by
              rw [Nat.add_mul, one_mul]; omega
            have h5 : i' ≤ i + 1 := Nat.le_of_mul_le_mul_right h4 hlv_pos
            omega
          subst hi'_eq
          have hsub_eq : stagePhases Δ d - (i + 1) = stagePhases Δ d - 1 - i := by omega
          rw [hsub_eq]
          by_contra hnot
          push Not at hnot
          have hpos_y : 0 < (F y ∩ greedyRem U F L' L'.length).card := by
            have : 1 ≤ 2 ^ (stagePhases Δ d - 1 - i) := Nat.one_le_two_pow; omega
          obtain ⟨p, hp⟩ := Finset.card_pos.1 hpos_y
          have hp_F := (Finset.mem_inter.1 hp).1
          have hp_rem := (Finset.mem_inter.1 hp).2
          rw [greedyRem_eq_avoid hM hd_odd L', Finset.mem_filter] at hp_rem
          let S' : Set V := expandCoverReps M {v | v ∈ L'}
          have hp_del : IsAugPathOfLen (deleteVertsSubgraph H S') side
              (deleteVertsMatching H M S') d p :=
            (isAugPathOfLen_deleteVerts_iff S' (by omega) p).2 hp_rem.2
          obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hp_F).2.2
          have hex_rep : ∃ y' : V, IsCoverRep H side M y' ∧ F y' = F y ∧
              ∃ j' : Fin (d + 1), p j' = y' := by
            by_cases hyr : IsCoverRep H side M y
            · exact ⟨y, hyr, rfl, j, hj⟩
            · have hyV : y ∈ H.verts := by
                have hjlt : j.val < d + 1 := j.isLt
                by_cases hj0 : j.val = 0
                · have h0 : (⟨0, by omega⟩ : Fin d).castSucc = j := Fin.ext hj0.symm
                  rw [← hj, ← h0]; exact H.edge_vert (hp_rem.2.1.2.1 ⟨0, by omega⟩)
                · have h1 : (⟨j.val - 1, by omega⟩ : Fin d).succ = j := Fin.ext (by dsimp; omega)
                  rw [← hj, ← h1]; exact H.edge_vert (hp_rem.2.1.2.1 ⟨j.val - 1, by omega⟩).symm
              have hyM : y ∈ M.verts := by
                by_contra hnotM; exact hyr ⟨hyV, Or.inl hnotM⟩
              have hsy : side y = false := by
                cases h : side y
                · rfl
                · exact absurd ⟨hyV, Or.inr h⟩ hyr
              obtain ⟨y', hyy', _⟩ := hM hyM
              have hsy' : side y' = true := by
                have hne := hbip y y' (M.adj_sub hyy')
                cases h : side y' <;> simp_all
              have hFy' : F y' = F y := by
                ext q
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, F]
                constructor
                · rintro ⟨hq, hexq⟩
                  exact ⟨hq, (augPath_matched_edge_iff_direct hM hd_odd hq hyy').2 hexq⟩
                · rintro ⟨hq, hexq⟩
                  exact ⟨hq, (augPath_matched_edge_iff_direct hM hd_odd hq hyy').1 hexq⟩
              obtain ⟨j', hj'⟩ :=
                (augPath_matched_edge_iff_direct hM hd_odd hp_rem.2.1 hyy').1 ⟨j, hj⟩
              exact ⟨y', ⟨H.edge_vert (M.adj_sub hyy').symm, Or.inr hsy'⟩, hFy', j', hj'⟩
          obtain ⟨y', hy'rep, hFy', j', hj'⟩ := hex_rep
          rw [← hFy'] at hnot
          have hlay' := ((isAugPathOfLen_iff_layered (deleteVertsSubgraph_bip hbip S') hd_odd
            (hasNoShorterAugPath_deleteVerts S' hno) p).1 hp_del).1 j'
          rw [hj'] at hlay'
          have ht'_ex : ∃ t' < stageLevels d, levelOfStep d t' = j'.val := by
            have hj'lt : j'.val < d + 1 := j'.isLt
            have hside_j' := altLayer_side (deleteVertsSubgraph_bip hbip S') j'.val y' hlay'
            rcases Nat.mod_two_eq_zero_or_one j'.val with h2 | h2
            · have hsy' : side y' = false := by simpa [h2] using hside_j'
              have hy'unm : y' ∉ M.verts := by
                rcases hy'rep.2 with h | h
                · exact h
                · simp [hsy'] at h
              have hj'0 : j'.val = 0 := by
                by_contra hne0
                have hstep := hp_rem.2.1.2.2.2.2.2.2.2 ⟨j'.val - 1, by omega⟩ (by dsimp; omega)
                have hsucc : (⟨j'.val - 1, by omega⟩ : Fin d).succ = j' := Fin.ext (by dsimp; omega)
                rw [hsucc, hj'] at hstep
                exact hy'unm (M.edge_vert hstep.symm)
              exact ⟨0, hlv_pos, by simp [levelOfStep_eq, hj'0]⟩
            · refine ⟨(j'.val + 1) / 2, by rw [stageLevels_eq]; omega, ?_⟩
              rw [levelOfStep_eq]
              have hmod : (j'.val + 1) / 2 % stageLevels d = (j'.val + 1) / 2 :=
                Nat.mod_eq_of_lt (by rw [stageLevels_eq]; omega)
              rw [hmod]
              split_ifs with h0
              · omega
              · omega
          obtain ⟨t', ht'_lt, hlev_eq⟩ := ht'_ex
          have hpos_del : 0 < augPathCount (deleteVertsSubgraph H S') side
              (deleteVertsMatching H M S') d y' := by
            rw [augPathCount_deleteVerts_eq S' (by omega) y']
            exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2
              ⟨Finset.mem_univ _, hp_rem.2.1, hp_rem.2.2, j', hj'⟩⟩
          have ht_last : t = stageLevels d - 1 := by
            have h1 : (i + 1) * stageLevels d = s + 1 := by omega
            rw [Nat.add_mul, one_mul] at h1; omega
          by_cases hlt_t : t' < t
          · have hpos_s : 0 < augPathCount H_s side M_s d y' := by
              rw [← hF_rem_s y']
              have h1 : 1 ≤ 2 ^ (stagePhases Δ d - 1 - i) := Nat.one_le_two_pow
              exact lt_of_lt_of_le (by omega)
                (hnot.trans (Finset.card_le_card (Finset.inter_subset_inter_left hrem_sub)))
            have hlay_orig : altLayer H side M j'.val y' :=
              (altLayer_deleteVerts_iff_of_augPathCount_pos hbip S' hd_odd hno hpos_del).1 hlay'
            have hlay_s : altLayer H_s side M_s (levelOfStep d t') y' := by
              rw [hlev_eq]
              exact (altLayer_deleteVerts_iff_of_augPathCount_pos hbip S_s hd_odd hno hpos_s).2
                hlay_orig
            have hlt_prev := hLlvl i t' ht'_lt (by omega) y' hy'rep hlay_s
            have hle_prev : (F y' ∩ greedyRem U F L' L'.length).card ≤
                (F y' ∩ greedyRem U F L L.length).card :=
              Finset.card_le_card (Finset.inter_subset_inter_left hrem_sub)
            omega
          · have ht'_eq : t' = t := by omega
            have hlev_s : ℓ = j'.val := by
              dsimp only [ℓ]; rw [levelOfStep_eq]
              rw [show s % stageLevels d = t from rfl, ← ht'_eq]
              simpa [levelOfStep_eq, Nat.mod_eq_of_lt ht'_lt] using hlev_eq
            have hge_s : τ ≤ augPathCount H_s side M_s d y' := by
              rw [← hF_rem_s y']
              have hτ_eq : τ = 2 ^ (stagePhases Δ d - 1 - i) := rfl
              rw [hτ_eq]
              exact hnot.trans (Finset.card_le_card (Finset.inter_subset_inter_left hrem_sub))
            have hpos_s : 0 < augPathCount H_s side M_s d y' := by omega
            have hlay_s : altLayer H_s side M_s ℓ y' := by
              rw [hlev_s]
              exact (altLayer_deleteVerts_iff_of_augPathCount_pos hbip S_s hd_odd hno hpos_s).2
                ((altLayer_deleteVerts_iff_of_augPathCount_pos hbip S' hd_odd hno hpos_del).1 hlay')
            have hy'Hs : y' ∈ H_s.verts := altLayer_subset_verts hlay_s
            have hsel_y' : sel y' = true := (hsel_iff y').2 ⟨hy'Hs, hlay_s, hge_s, hy'rep⟩
            have hy'S' : y' ∈ S' := Or.inl (List.mem_append.2
              (Or.inr (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsel_y'⟩))))
            exact hp_rem.2.2 j' (hj'.symm ▸ hy'S')
      · intro i' t' ht'_lt hstep_lt y hy_rep hlay_y
        have hrem_sub : greedyRem U F L' L'.length ⊆ greedyRem U F L L.length := by
          rw [show L'.length = L.length + batch.toList.length by simp [L'], greedyRem_append_right]
          exact greedyRem_subset_U _ F batch.toList _
        let S' : Set V := expandCoverReps M {v | v ∈ L'}
        by_contra hnot
        push Not at hnot
        have hpos_y : 0 < (F y ∩ greedyRem U F L' L'.length).card := by
          have : 1 ≤ 2 ^ (stagePhases Δ d - 1 - i') := Nat.one_le_two_pow; omega
        have hpos_del : 0 < augPathCount (deleteVertsSubgraph H S') side
            (deleteVertsMatching H M S') d y := by
          rw [augPathCount_deleteVerts_eq S' (by omega) y]
          rw [greedyRem_eq_avoid hM hd_odd L'] at hpos_y
          convert hpos_y using 2
          ext p; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, F, S']
          tauto
        have hpos_s : 0 < augPathCount H_s side M_s d y := by
          rw [← hF_rem_s y]
          exact lt_of_lt_of_le hpos_y
            (Finset.card_le_card (Finset.inter_subset_inter_left hrem_sub))
        have hlay_s : altLayer H_s side M_s (levelOfStep d t') y :=
          (altLayer_deleteVerts_iff_of_augPathCount_pos hbip S_s hd_odd hno hpos_s).2
            ((altLayer_deleteVerts_iff_of_augPathCount_pos hbip S' hd_odd hno hpos_del).1 hlay_y)
        by_cases hlt_s : i' * stageLevels d + t' < s
        · have hprev := hLlvl i' t' ht'_lt hlt_s y hy_rep hlay_s
          have hle : (F y ∩ greedyRem U F L' L'.length).card ≤
              (F y ∩ greedyRem U F L L.length).card :=
            Finset.card_le_card (Finset.inter_subset_inter_left hrem_sub)
          omega
        · have heq_s : i' * stageLevels d + t' = s := by omega
          have hi'_eq : i' = i := by
            dsimp only [i]
            rw [← heq_s, Nat.add_comm, Nat.add_mul_div_right _ _ hlv_pos,
              Nat.div_eq_of_lt ht'_lt, zero_add]
          have ht'_eq : t' = t := by
            dsimp only [t]
            rw [← heq_s, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht'_lt]
          have hlev_s : ℓ = levelOfStep d t' := by
            dsimp only [ℓ]; rw [levelOfStep_eq, levelOfStep_eq]
            rw [show s % stageLevels d = t from rfl, ← ht'_eq, Nat.mod_eq_of_lt ht'_lt]
          have hge_s : τ ≤ augPathCount H_s side M_s d y := by
            rw [← hF_rem_s y]
            have hτ_eq : τ = 2 ^ (stagePhases Δ d - 1 - i') := by rw [hi'_eq]; rfl
            rw [hτ_eq]
            exact hnot.trans (Finset.card_le_card (Finset.inter_subset_inter_left hrem_sub))
          have hyHs : y ∈ H_s.verts := altLayer_subset_verts hlay_s
          have hsel_y : sel y = true :=
            (hsel_iff y).2 ⟨hyHs, hlev_s.symm ▸ hlay_s, hge_s, hy_rep⟩
          have hyS' : y ∈ S' := Or.inl (List.mem_append.2
            (Or.inr (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsel_y⟩))))
          obtain ⟨p, hp⟩ := Finset.card_pos.1 hpos_y
          have hp_rem := (Finset.mem_inter.1 hp).2
          rw [greedyRem_eq_avoid hM hd_odd L', Finset.mem_filter] at hp_rem
          obtain ⟨j, hj⟩ := (Finset.mem_filter.1 (Finset.mem_inter.1 hp).1).2.2
          exact hp_rem.2.2 j (hj.symm ▸ hyS')
  obtain ⟨L, hLrep, hLout, hLpos, hL2, hLphase, _⟩ := htrace (stageSteps Δ d) le_rfl
  let S_H : Finset V := Finset.univ.filter fun w ↦ w ∈ expandCoverReps M {u | u ∈ L}
  have hSH_coe : (S_H : Set V) = expandCoverReps M {u | u ∈ L} := by
    ext w; simp [S_H]
  refine ⟨S_H, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [← Finset.mem_coe, hSH_coe] at hw
    rcases hw with hwL | ⟨u, huL, hMuw⟩
    · exact (hLrep w hwL).1
    · exact H.edge_vert (M.adj_sub hMuw).symm
  · rw [hSH_coe]; exact expandCoverReps_isMatchingClosed hM _
  · intro u
    rw [hout_eq, hLout u]
    have hif : (fun v ↦ if v ∈ expandCoverReps M {u | u ∈ L} then none else matchedPort v) =
        (fun v ↦ if v ∈ S_H then none else matchedPort v) := by
      funext v; simp [S_H]
    rw [hSH_coe, hif]
  · intro d' hd' hodd' ⟨p, hp⟩
    have h1 : 1 ≤ d' := by omega
    by_cases hlt : d' < d
    · exact hno d' hlt hodd' ⟨p, ((isAugPathOfLen_deleteVerts_iff (S_H : Set V) h1 p).1 hp).1⟩
    · have hdeq : d' = d := by omega
      subst d'
      have hrem_p : p ∈ F (p 0) ∩ greedyRem U F L L.length := by
        rw [greedyRem_eq_avoid hM hd_odd L]
        have hp' := (isAugPathOfLen_deleteVerts_iff (S_H : Set V) h1 p).1 hp
        rw [hSH_coe] at hp'
        exact Finset.mem_inter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'.1, 0, rfl⟩,
           Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'.1, hp'.2⟩⟩
      have hpos : 0 < (F (p 0) ∩ greedyRem U F L L.length).card := Finset.card_pos.2 ⟨p, hrem_p⟩
      have hlt1 := hLphase (stagePhases Δ d) le_rfl (p 0)
      rw [Nat.sub_self, pow_zero] at hlt1
      omega
  · obtain ⟨S', -, hS'hit, hS'card⟩ :=
      exists_coverReps_hitting_all_augPaths_of_pack_bound hbip hM hd_odd hpack
    have hopt : U ⊆ S'.biUnion F := by
      intro p hp
      obtain ⟨v, hvS', j, hj⟩ := hS'hit p (Finset.mem_filter.1 hp).2
      exact Finset.mem_biUnion.2 ⟨v, hvS', Finset.mem_filter.2
        ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2, j, hj⟩⟩
    have hF_le : ∀ u : V, (F u).card ≤ Δ ^ d := fun u ↦ by
      have : (F u).card = augPathCount H side M d u := rfl
      rw [this]; exact augPathCount_le_pow_deg hbip hd_odd hΔ hno u
    have hL_le : (L.length : ℝ) ≤ 2 * (1 + Real.log ((Δ ^ d : ℕ) : ℝ)) * (S'.card : ℝ) :=
      two_relaxed_greedy_card_le U F (Δ ^ d) hF_le S' hopt L hLpos hL2
    have hSH_le_L : S_H.card ≤ 2 * L.length := by
      have h1 : S_H = Finset.univ.filter (fun w ↦ w ∈ expandCoverReps M (L.toFinset : Set V)) := by
        ext w
        simp only [S_H, Finset.mem_filter, Finset.mem_univ, true_and]
        have hset : ({u : V | u ∈ L} : Set V) = (L.toFinset : Set V) := by
          ext u; simp
        rw [hset]
      rw [h1]
      exact (card_expandCoverReps_le hM L.toFinset).trans
        (Nat.mul_le_mul_left 2 L.toFinset_card_le)
    have hlog : Real.log ((Δ ^ d : ℕ) : ℝ) = (d : ℝ) * Real.log (Δ : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have h2div : (4 : ℝ) * (((d + 3) / 2 : ℕ) : ℝ) = 2 * ((d + 3 : ℕ) : ℝ) := by
      exact_mod_cast (show 4 * ((d + 3) / 2) = 2 * (d + 3) by omega)
    have hlog_nn : 0 ≤ 1 + (d : ℝ) * Real.log (Δ : ℝ) := by
      have : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast hΔ_pos)
      positivity
    calc (S_H.card : ℝ) ≤ 2 * (L.length : ℝ) := by exact_mod_cast hSH_le_L
      _ ≤ 2 * (2 * (1 + Real.log ((Δ ^ d : ℕ) : ℝ)) * (S'.card : ℝ)) := by linarith
      _ = 4 * (1 + (d : ℝ) * Real.log (Δ : ℝ)) * (S'.card : ℝ) := by rw [hlog]; ring
      _ ≤ 4 * (1 + (d : ℝ) * Real.log (Δ : ℝ)) * ((((d + 3) / 2 : ℕ) : ℝ) * B_pack) :=
          mul_le_mul_of_nonneg_left hS'card (by positivity)
      _ = (4 * (((d + 3) / 2 : ℕ) : ℝ)) * (1 + (d : ℝ) * Real.log (Δ : ℝ)) * B_pack := by ring
      _ = 2 * ((d + 3 : ℕ) : ℝ) * (1 + (d : ℝ) * Real.log (Δ : ℝ)) * B_pack := by rw [h2div]

/-- **Lemma 3.3 (`lemma:onephase`)** (Faour–Kuhn 2020):
Let `δ ∈ (0, 1)`, let `H` be a bipartite subgraph of maximum degree at most `Δ`, and let `M_H` be
a `(1 - δ)`-approximate matching of `H` with no augmenting path shorter than odd `d ≥ 1`. Then
`oneStageProtocol` computes in `stageRounds Δ d = O(d^4 log Δ)` `CONGEST` rounds (bandwidth
`⌈log₂ (Δ + 2)⌉` bits) a matching-closed set `S_H ⊆ H.verts` of size at most
`2 * (d + 3) * (1 + d * Real.log Δ) * δ * optMVC H.spanningCoe` such that `H \ S_H` has no
augmenting path of length at most `d` with respect to `M_H \ S_H`. -/
theorem lemma_onephase {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {Δ d : ℕ} (hd_odd : d % 2 = 1)
    (uid : V → ℕ) (H : G.Subgraph) (side : V → Bool)
    (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    (hΔ : ∀ w : V, (by classical exact (Finset.univ.filter fun u ↦ H.Adj w u).card) ≤ Δ)
    (matchedPort : V → Option ℕ) (hvalid : IsValidPortMatching N H matchedPort)
    {δ : ℝ} (happrox : IsApproxMatching H.spanningCoe (1 - δ)
      (portMatchingSubgraph N H matchedPort hvalid))
    (hno : HasNoShorterAugPath H side (portMatchingSubgraph N H matchedPort hvalid) d) :
    let B := Nat.clog 2 (Δ + 2)
    let hfit : Δ + 2 ≤ 2 ^ B := Nat.le_pow_clog one_lt_two (Δ + 2)
    let M := portMatchingSubgraph N H matchedPort hvalid
    let x : V → PathCountInput := mkPathCountInput N uid H side matchedPort
    let out := (oneStageProtocol Δ d B hfit).run N x (stageRounds Δ d)
    ∃ S_H : Finset V,
      (∀ u ∈ S_H, u ∈ H.verts) ∧
      IsMatchingClosed M (S_H : Set V) ∧
      (∀ u, out u = mkPathCountInput N uid (deleteVertsSubgraph H (S_H : Set V)) side
        (fun v ↦ by classical exact if v ∈ S_H then none else matchedPort v) u) ∧
      HasNoShorterAugPath (deleteVertsSubgraph H (S_H : Set V)) side
        (deleteVertsMatching H M (S_H : Set V)) (d + 2) ∧
      (S_H.card : ℝ) ≤
        2 * ((d + 3 : ℕ) : ℝ) * (1 + (d : ℝ) * Real.log (Δ : ℝ)) * δ *
          (optMVC H.spanningCoe : ℝ) ∧
      stageRounds Δ d ≤
        (d * Nat.clog 2 (Δ + 1) + 1) * ((d + 3) / 2) * (2 * d ^ 2 + d + 2) := by
  intro B hfit M x out
  obtain ⟨S_H, h1, h2, h3, h4, h5⟩ := oneStageProtocol_spec N hd_odd hfit uid H side hbip hΔ
    matchedPort hvalid hno
    (fun P hPa hPd ↦ card_disjoint_augPaths_le_of_approx hbip happrox hd_odd P hPa hPd)
  exact ⟨S_H, h1, h2, h3, h4, by linarith, stageRounds_le Δ d⟩

/-! ### Multi-Stage Protocol Analysis (Lemma 3.4) -/

/-- **Lemma 3.4 (`lemma:S1bound`)** (Faour–Kuhn 2020):
Given a bipartite graph `H` of maximum degree at most `Δ`, an integer parameter `k ≥ 1`, a
`(1 - δ)`-approximate matching `M` of `H`, and the bipartition `side`, `multiStageProtocol` computes
in `multiStageRounds Δ k = O(k^5 log Δ)` `CONGEST` rounds (bandwidth `⌈log₂ (Δ + 2)⌉` bits) a
matching-closed vertex set `S_1 ⊆ H.verts` of size at most
`4 * k * (k + 1) * (1 + 2 * k * Real.log Δ) * δ * optMVC H.spanningCoe` such that in `H \ S_1`,
there is no augmenting path of length at most `2 * k - 1` with respect to the induced matching
`M \ S_1`. -/
theorem lemma_S1bound {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {Δ k : ℕ} (hk : 1 ≤ k)
    (uid : V → ℕ) (H : G.Subgraph) (side : V → Bool)
    (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    (hΔ : ∀ w : V, (by classical exact (Finset.univ.filter fun u ↦ H.Adj w u).card) ≤ Δ)
    (matchedPort : V → Option ℕ) (hvalid : IsValidPortMatching N H matchedPort)
    {δ : ℝ} (happrox : IsApproxMatching H.spanningCoe (1 - δ)
      (portMatchingSubgraph N H matchedPort hvalid)) :
    let B := Nat.clog 2 (Δ + 2)
    let hfit : Δ + 2 ≤ 2 ^ B := Nat.le_pow_clog one_lt_two (Δ + 2)
    let M := portMatchingSubgraph N H matchedPort hvalid
    let x : V → PathCountInput := mkPathCountInput N uid H side matchedPort
    let out := (multiStageProtocol Δ k B hfit).run N x (multiStageRounds Δ k)
    ∃ S_1 : Finset V,
      (∀ u ∈ S_1, u ∈ H.verts) ∧
      IsMatchingClosed M (S_1 : Set V) ∧
      (∀ u, out u = mkPathCountInput N uid (deleteVertsSubgraph H (S_1 : Set V)) side
        (fun v ↦ by classical exact if v ∈ S_1 then none else matchedPort v) u) ∧
      HasNoShortAugmentingPath (deleteVertsMatching H M (S_1 : Set V)) (2 * k - 1) ∧
      (S_1.card : ℝ) ≤
        4 * (k : ℝ) * ((k : ℝ) + 1) * (1 + 2 * (k : ℝ) * Real.log (Δ : ℝ)) * δ *
          (optMVC H.spanningCoe : ℝ) ∧
      multiStageRounds Δ k ≤
        k * ((2 * k * Nat.clog 2 (Δ + 1) + 1) * (k + 1) * (8 * k ^ 2 + 2 * k + 2) + 1) := by
  classical
  intro B hfit M x out
  let T_max := stageRounds Δ (2 * k - 1) + 1
  let stageProto : ℕ → CongestProtocol B PathCountInput _ PathCountInput :=
    fun j ↦ portPad (stageRounds Δ (2 * j + 1)) (oneStageProtocol Δ (2 * j + 1) B hfit)
  have hout_eq : out = seqIdxRun N T_max stageProto x k :=
    portSeqIdx_run N (by omega) stageProto x k
  have hstages : ∀ j ≤ k,
      ∃ S_j : Finset V,
        (∀ u ∈ S_j, u ∈ H.verts) ∧
        IsMatchingClosed M (S_j : Set V) ∧
        (∀ u, seqIdxRun N T_max stageProto x j u =
          mkPathCountInput N uid (deleteVertsSubgraph H (S_j : Set V)) side
            (fun v ↦ if v ∈ S_j then none else matchedPort v) u) ∧
        HasNoShorterAugPath (deleteVertsSubgraph H (S_j : Set V)) side
          (deleteVertsMatching H M (S_j : Set V)) (2 * j + 1) ∧
        (S_j.card : ℝ) ≤
          (∑ i ∈ Finset.range j,
            (2 : ℝ) * ((2 * i + 1 + 3 : ℕ) : ℝ) *
              (1 + ((2 * i + 1 : ℕ) : ℝ) * Real.log (Δ : ℝ))) *
            (δ * (optMVC H.spanningCoe : ℝ)) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨∅, (fun _ h ↦ nomatch h), (fun _ _ _ ↦ by simp), ?_, ?_, by simp⟩
      · intro u
        rw [seqIdxRun_zero, Finset.coe_empty, deleteVertsSubgraph_empty]
        simp [x]
      · intro d' hd' hodd'; omega
    | succ j ih =>
      obtain ⟨S_j, hSjV, hcl_j, hSjOut, hno_j, hSjCard⟩ := ih (by omega)
      let H_j := deleteVertsSubgraph H (S_j : Set V)
      let mp_j : V → Option ℕ := fun v ↦ if v ∈ S_j then none else matchedPort v
      have hval_j : IsValidPortMatching N H_j mp_j :=
        isValidPortMatching_deleteVerts N hvalid hcl_j
      have hMj_eq : portMatchingSubgraph N H_j mp_j hval_j =
          deleteVertsMatching H M (S_j : Set V) :=
        portMatchingSubgraph_deleteVerts N hvalid hcl_j
      let d := 2 * j + 1
      have hd_odd : d % 2 = 1 := by omega
      have hd_le : d ≤ 2 * k - 1 := by omega
      have hpack_j : ∀ P : Finset (Fin (d + 1) → V),
          (∀ p ∈ P, IsAugPathOfLen H_j side (portMatchingSubgraph N H_j mp_j hval_j) d p) →
          (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ a b : Fin (d + 1), p a ≠ q b) →
          (P.card : ℝ) ≤ δ * (optMVC H.spanningCoe : ℝ) := by
        intro P hPa hPd
        refine card_disjoint_augPaths_le_of_approx hbip happrox hd_odd P (fun p hp ↦ ?_) hPd
        have h1 := hPa p hp
        rw [hMj_eq] at h1
        exact ((isAugPathOfLen_deleteVerts_iff (S_j : Set V) (by omega) p).1 h1).1
      obtain ⟨F_j, hFjV, hFjCl, hFjOut, hFjNo, hFjCard⟩ :=
        oneStageProtocol_spec N hd_odd hfit uid H_j side
          (deleteVertsSubgraph_bip hbip _) (deleteVertsSubgraph_deg_le hΔ _)
          mp_j hval_j (hMj_eq.symm ▸ hno_j) hpack_j
      have hT_le : stageRounds Δ d ≤ T_max :=
        Nat.le_succ_of_le (stageRounds_mono Δ (by omega) hd_le)
      have hpad_eq : seqIdxRun N T_max stageProto x (j + 1) =
          (oneStageProtocol Δ d B hfit).run N (mkPathCountInput N uid H_j side mp_j)
            (stageRounds Δ d) := by
        rw [seqIdxRun_succ]; dsimp only [stageProto]
        rw [portPad_run N hT_le]
        congr 1
        funext v; exact hSjOut v
      let S_next := S_j ∪ F_j
      have hsub_eq : deleteVertsSubgraph H_j (F_j : Set V) =
          deleteVertsSubgraph H (S_next : Set V) := by
        rw [deleteVertsSubgraph_deleteVertsSubgraph, Finset.coe_union]
      refine ⟨S_next, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_union.1 hu with h | h
        · exact hSjV u h
        · exact (hFjV u h).1
      · intro u v huv
        simp only [S_next, Finset.coe_union, Set.mem_union]
        by_cases huS : u ∈ S_j
        · have hvS : v ∈ S_j := (hcl_j u v huv).1 huS
          simp [huS, hvS]
        · have hvS : v ∉ S_j := fun hv ↦ huS ((hcl_j u v huv).2 hv)
          have hMj : (portMatchingSubgraph N H_j mp_j hval_j).Adj u v := by
            rw [hMj_eq]; exact ⟨huv, huS, hvS⟩
          have hiff := hFjCl u v hMj
          simp [huS, hvS, hiff]
      · intro u
        rw [hpad_eq, hFjOut u, hsub_eq]
        have hmp_eq : (fun v ↦ if v ∈ F_j then none else mp_j v) =
            (fun v ↦ if v ∈ S_next then none else matchedPort v) := by
          funext v; dsimp only [mp_j, S_next]
          by_cases h1 : v ∈ S_j <;> by_cases h2 : v ∈ F_j <;> simp [h1, h2]
        rw [hmp_eq]
      · have hno' : HasNoShorterAugPath (deleteVertsSubgraph H_j (F_j : Set V)) side
            (deleteVertsMatching H_j (deleteVertsMatching H M (S_j : Set V)) (F_j : Set V))
            (2 * (j + 1) + 1) := by
          rw [show 2 * (j + 1) + 1 = d + 2 by omega]
          simpa [hMj_eq] using hFjNo
        intro d' hd' hodd' ⟨p, hp⟩
        have h1 : 1 ≤ d' := by omega
        obtain ⟨hp_orig, havoid_next⟩ :=
          (isAugPathOfLen_deleteVerts_iff (S_next : Set V) h1 p).1 hp
        have hp_j : IsAugPathOfLen H_j side (deleteVertsMatching H M (S_j : Set V)) d' p :=
          (isAugPathOfLen_deleteVerts_iff (S_j : Set V) h1 p).2
            ⟨hp_orig, fun t ht ↦ havoid_next t (Finset.mem_union_left F_j ht)⟩
        have hp_jf : IsAugPathOfLen (deleteVertsSubgraph H_j (F_j : Set V)) side
            (deleteVertsMatching H_j (deleteVertsMatching H M (S_j : Set V)) (F_j : Set V)) d' p :=
          (isAugPathOfLen_deleteVerts_iff (F_j : Set V) h1 p).2
            ⟨hp_j, fun t ht ↦ havoid_next t (Finset.mem_union_right S_j ht)⟩
        exact hno' d' hd' hodd' ⟨p, hp_jf⟩
      · have hun : (S_next.card : ℝ) ≤ (S_j.card : ℝ) + (F_j.card : ℝ) := by
          exact_mod_cast Finset.card_union_le S_j F_j
        rw [Finset.sum_range_succ, add_mul]
        linarith
  obtain ⟨S_1, hS1V, hS1Cl, hS1Out, hS1No, hS1Card⟩ := hstages k le_rfl
  refine ⟨S_1, hS1V, hS1Cl, fun u ↦ hout_eq ▸ hS1Out u,
    hasNoShortAugmentingPath_of_hasNoShorterAugPath (deleteVertsSubgraph_bip hbip _) hS1No, ?_, ?_⟩
  · have hδopt_nn : 0 ≤ δ * (optMVC H.spanningCoe : ℝ) := by
      have := card_disjoint_augPaths_le_of_approx hbip happrox (d := 1) (by omega) ∅
        (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
      simpa using this
    calc (S_1.card : ℝ)
        ≤ (∑ i ∈ Finset.range k,
            (2 : ℝ) * ((2 * i + 1 + 3 : ℕ) : ℝ) *
              (1 + ((2 * i + 1 : ℕ) : ℝ) * Real.log (Δ : ℝ))) *
            (δ * (optMVC H.spanningCoe : ℝ)) := hS1Card
      _ ≤ (4 * (k : ℝ) * ((k : ℝ) + 1) * (1 + 2 * (k : ℝ) * Real.log (Δ : ℝ))) *
            (δ * (optMVC H.spanningCoe : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_alpha_odd_le k Δ) hδopt_nn
      _ = 4 * (k : ℝ) * ((k : ℝ) + 1) * (1 + 2 * (k : ℝ) * Real.log (Δ : ℝ)) * δ *
            (optMVC H.spanningCoe : ℝ) := by ring
  · rw [multiStageRounds_eq]
    refine Nat.mul_le_mul_left k (Nat.add_le_add_right ?_ 1)
    have h1 := stageRounds_le Δ (2 * k - 1)
    have ha : (2 * k - 1) * Nat.clog 2 (Δ + 1) + 1 ≤ 2 * k * Nat.clog 2 (Δ + 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1
    have hb : (2 * k - 1 + 3) / 2 ≤ k + 1 := by omega
    have hc : 2 * (2 * k - 1) ^ 2 + (2 * k - 1) + 2 ≤ 8 * k ^ 2 + 2 * k + 2 := by
      have hsq : (2 * k - 1) ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2k : 2 * (2 * k) ^ 2 = 8 * k ^ 2 := by ring
      omega
    exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc)

end

end Papers.arxiv_2011_10014
