module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noriki Fujisato, Yuto Nakashima, Shunsuke
   Inenaga, Hideo Bannai, Masayuki Takeda, "The Parameterized Suffix Tray", arXiv:2012.10092,
   https://arxiv.org/abs/2012.10092. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10092.PNodeBuild
import Mathlib.Tactic.Ring

/-!
# Section 5 Stages 4 & 5: Amortized P-Function Computation (Lemmas 7 & 8)

This module formalizes Stages 4 & 5 of the linear-time construction algorithm of `PSTray(T)` from
`PSTree(T)` (`arXiv:2012.10092`, Section 5, `main.tex:580-620`):

* Right-to-left f-array sweep (`sweepFPosLoopM`) using Lemma 8
  (`firstPos_cons_self` / `firstPos_cons_ne`) emitting at most `B * π ≤ 2n` triples
  `(branchId, relPos, paramRank)`.
* Linear-time two-pass radix sort (`pairSortM`) and linear scan (`fillPFuncsLoopM`) computing
  `f_{v_b, spe(v_b)}` and `distinctParamCount v_b` for every branching p-node `b < B` in `O(n)`
  total deterministic RAM time (repaired scope of Lemma 7 from all p-nodes to branching p-nodes).

## Main definitions

* `Papers.arxiv_2012_10092.PFuncTable`: `B × π` p-function rank table and `distCount` array.
* `Papers.arxiv_2012_10092.computePFuncsM`: deterministic `O(n)` RAM procedure for Stages 4–5.

## Main results

* `Papers.arxiv_2012_10092.lemma7_compute_pfunc_amortized`: Lemma 7 (`main.tex:580-608`, repaired
  to branching p-nodes) in `≤ 58 * n + 25` deterministic RAM steps.
-/

public section

namespace Papers.arxiv_2012_10092

/-! ## Stages 4 & 5: Lemmas 7 & 8 — Computing `f_{v, spe(v)}` in `O(n)` Total Time -/

section Stage4And5Lemma7

/-- Bucket branching p-node IDs `0 .. B - 1` by `maxLeafPos < n` (reverse scan preserves
increasing order of IDs inside each bucket). -/
def bucketBranchLoopM (brInfo : Array BranchNodeInfo) :
    ℕ → Array (List ℕ) → CostM (Array (List ℕ))
  | 0, buckets => tick 1 >>= fun _ => pure buckets
  | rem + 1, buckets => do
    if h : rem < brInfo.size then
      let pos := brInfo[rem].maxLeafPos
      let cur ← arrRead buckets pos
      let buckets' ← arrWrite buckets pos (rem :: cur)
      bucketBranchLoopM brInfo rem buckets'
    else
      tick 1 >>= fun _ => pure buckets

/-- Build position-indexed buckets of branching p-nodes in `O(n + B)` RAM steps. -/
def bucketBranchNodesM (brInfo : Array BranchNodeInfo) (n : ℕ) : CostM (Array (List ℕ)) := do
  let buckets ← arrReplicate n ([] : List ℕ)
  bucketBranchLoopM brInfo brInfo.size buckets

/-- Emit triples `(b, lastPos[r] - i, r)` for a single branching p-node `b` at position `i`
with depth `d` over all `r ∈ [0, piVal)` with `lastPos[r] < i + d`. -/
def emitNodeTriplesLoopM (lastPos : Array ℕ) (b i d : ℕ) :
    ℕ → ℕ → Array (ℕ × ℕ × ℕ) → CostM (Array (ℕ × ℕ × ℕ))
  | _, 0, acc => tick 1 >>= fun _ => pure acc
  | r, rem + 1, acc => do
    let lp ← arrRead lastPos r
    let acc' ← if lp < i + d then arrPush acc (b, lp - i, r) else tick 1 >>= fun _ => pure acc
    emitNodeTriplesLoopM lastPos b i d (r + 1) rem acc'

/-- Emit triples for every branching p-node bucketed at position `i`. -/
def emitBucketTriplesM (brInfo : Array BranchNodeInfo) (lastPos : Array ℕ) (piVal i : ℕ) :
    List ℕ → Array (ℕ × ℕ × ℕ) → CostM (Array (ℕ × ℕ × ℕ))
  | [], acc => tick 1 >>= fun _ => pure acc
  | b :: rest, acc => do
    tick 1
    let d := if h : b < brInfo.size then brInfo[b].depth else 0
    let acc1 ← emitNodeTriplesLoopM lastPos b i d 0 piVal acc
    emitBucketTriplesM brInfo lastPos piVal i rest acc1

/-- Right-to-left sweep over `i = n - 1 .. 0` maintaining `lastPos` via Lemma 8 and emitting
`(branchId, relPos, paramRank)` triples for all branching p-nodes (`main.tex:596-620`). -/
def sweepFPosLoopM {K U : ℕ} (T : Array (PSym (Fin K) (Fin U))) (paramRanks : Array ℕ)
    (brInfo : Array BranchNodeInfo) (buckets : Array (List ℕ)) (piVal : ℕ) :
    ℕ → Array ℕ → Array (ℕ × ℕ × ℕ) → CostM (Array (ℕ × ℕ × ℕ))
  | 0, _, acc => tick 1 >>= fun _ => pure acc
  | i + 1, lastPos, acc => do
    tick 1
    let lastPos' ←
      if h : i < T.size then
        match T[i] with
        | .param _ =>
          let r ← arrRead paramRanks i
          arrWrite lastPos r i
        | .static _ => tick 1 >>= fun _ => pure lastPos
      else tick 1 >>= fun _ => pure lastPos
    let bList ← arrRead buckets i
    let acc' ← emitBucketTriplesM brInfo lastPos' piVal i bList acc
    sweepFPosLoopM T paramRanks brInfo buckets piVal i lastPos' acc'

/-- Allocate a `B × piVal` 2D array of zeros in `O(B * piVal + B)` RAM steps. -/
def allocZeroGridLoopM (piVal : ℕ) : ℕ → Array (Array ℕ) → CostM (Array (Array ℕ))
  | 0, acc => tick 1 >>= fun _ => pure acc
  | rem + 1, acc => do
    let row ← arrReplicate piVal 0
    let acc' ← arrPush acc row
    allocZeroGridLoopM piVal rem acc'

/-- Single linear scan over sorted triples `(b, relPos, r)` assigning `pFuncArr[b][r] := rank`
and `distCount[b] := distinctParamCount v_b`. -/
def fillPFuncsLoopM (triples : Array (ℕ × ℕ × ℕ)) :
    ℕ → ℕ → Array (Array ℕ) → Array ℕ → CostM (Array (Array ℕ) × Array ℕ)
  | _, 0, pFuncArr, distCount => tick 1 >>= fun _ => pure (pFuncArr, distCount)
  | idx, rem + 1, pFuncArr, distCount => do
    if h : idx < triples.size then
      let (b, _, r) := triples[idx]
      let cnt ← arrRead distCount b
      let row ← arrRead pFuncArr b
      let row' ← arrWrite row r cnt
      let pFuncArr' ← arrWrite pFuncArr b row'
      let distCount' ← arrWrite distCount b (cnt + 1)
      fillPFuncsLoopM triples (idx + 1) rem pFuncArr' distCount'
    else
      tick 1 >>= fun _ => pure (pFuncArr, distCount)

/-- Output of Stages 4–5 (Lemma 7): for every branching p-node `b < B`, `pFuncArr[b][r]` gives
the 0-based `spe`-rank of the `r`-th parameter of `Π_T` (whenever it occurs in `v_b`), and
`distCount[b]` gives the number of distinct parameterized characters occurring in `v_b`. -/
structure PFuncTable where
  /-- `B × π` table mapping `(b, rankInPiT T x)` to `(distinctParamsInOrder v_b).idxOf x`. -/
  pFuncArr : Array (Array ℕ)
  /-- Length-`B` array storing `distinctParamCount v_b` for each branching p-node `b`. -/
  distCount : Array ℕ

/-- **Stages 4 & 5 (`Lemma 7` & `Lemma 8`, `main.tex:580-620`)**: compute `f_{v_b, spe(v_b)}` and
`distinctParamCount v_b` for all branching p-nodes `b < B` in `O(n + B * π)` RAM steps. -/
def computePFuncsM {K U : ℕ} (T : Array (PSym (Fin K) (Fin U))) (paramRanks : Array ℕ)
    (brInfo : Array BranchNodeInfo) (piVal : ℕ) : CostM PFuncTable := do
  let n := T.size
  let B := brInfo.size
  let buckets ← bucketBranchNodesM brInfo n
  let initLastPos ← arrReplicate piVal n
  let triples ← sweepFPosLoopM T paramRanks brInfo buckets piVal n initLastPos #[]
  let sortedTriples ← pairSortM triples (fun t => t.1) (fun t => t.2.1) (B + 1) (n + 1)
  let initGrid ← allocZeroGridLoopM piVal B #[]
  let initCnt ← arrReplicate B 0
  let (pFuncArr, distCount) ← fillPFuncsLoopM sortedTriples 0 sortedTriples.size initGrid initCnt
  pure { pFuncArr, distCount }

/-! ### Correctness and Complexity Proofs for Stages 4 & 5 -/

private theorem bucketBranchLoopM_spec (brInfo : Array BranchNodeInfo) (n : ℕ)
    (hbound : ∀ b (hb : b < brInfo.size), brInfo[b].maxLeafPos < n) :
    ∀ (rem : ℕ) (buckets : Array (List ℕ)),
      rem ≤ brInfo.size →
      buckets.size = n →
      (∀ i, i < n → buckets[i]! =
        ((List.range' rem (brInfo.size - rem)).filter fun b =>
          decide (brInfo[b]!.maxLeafPos = i))) →
      let res := bucketBranchLoopM brInfo rem buckets
      res.val.size = n ∧
      (∀ i, i < n → res.val[i]! =
        ((List.range brInfo.size).filter fun b => decide (brInfo[b]!.maxLeafPos = i))) ∧
      res.cost ≤ 2 * rem + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro buckets _ hsz hbk
    simp only [bucketBranchLoopM, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
      CostM.cost_pure]
    have hrg : List.range' 0 (brInfo.size - 0) = List.range brInfo.size := by
      rw [Nat.sub_zero]; apply List.ext_getElem <;> simp
    refine ⟨hsz, fun i hi => by rw [hbk i hi, hrg], by omega⟩
  | succ rem' ih =>
    intro buckets hle hsz hbk
    have hlt : rem' < brInfo.size := by omega
    have hpos_lt : brInfo[rem'].maxLeafPos < n := hbound rem' hlt
    rw [bucketBranchLoopM, dite_eq_left_of_eq_true (eq_true hlt)]
    simp only [CostM.val_bind, CostM.cost_bind, val_arrRead, cost_arrRead, val_arrWrite,
      cost_arrWrite]
    have hbk' : ∀ i, i < n →
        (buckets.setIfInBounds brInfo[rem'].maxLeafPos
          (rem' :: buckets[brInfo[rem'].maxLeafPos]!))[i]! =
        ((List.range' rem' (brInfo.size - rem')).filter fun b =>
          decide (brInfo[b]!.maxLeafPos = i)) := by
      intro i hi
      have hrg : List.range' rem' (brInfo.size - rem') =
          rem' :: List.range' (rem' + 1) (brInfo.size - (rem' + 1)) := by
        have hsub : brInfo.size - rem' = (brInfo.size - (rem' + 1)) + 1 := by omega
        rw [hsub, List.range'_succ]
      rw [hrg, List.filter_cons, getElem!_pos brInfo rem' hlt]
      rw [getElem!_pos _ i (by simp [hsz, hi])]
      by_cases heq : brInfo[rem'].maxLeafPos = i
      · subst heq
        rw [Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega)]
        simp only [decide_true, ↓reduceIte, hbk brInfo[rem'].maxLeafPos hpos_lt]
      · rw [Array.getElem_setIfInBounds_ne (by omega) heq]
        have hdec : decide (brInfo[rem'].maxLeafPos = i) = false := decide_eq_false heq
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, ← getElem!_pos buckets i (by omega)]
        exact hbk i hi
    have hrec := ih _ (by omega) (by simp [hsz]) hbk'
    exact ⟨hrec.1, hrec.2.1, by have := hrec.2.2; omega⟩

private theorem bucketBranchNodesM_spec (brInfo : Array BranchNodeInfo) (n : ℕ)
    (hbound : ∀ b (hb : b < brInfo.size), brInfo[b].maxLeafPos < n) :
    let res := bucketBranchNodesM brInfo n
    res.val.size = n ∧
    (∀ i, i < n → res.val[i]! =
      (List.range brInfo.size).filter (fun b => decide (brInfo[b]!.maxLeafPos = i))) ∧
    res.cost ≤ 2 * brInfo.size + n + 2 := by
  have hrep_bk : ∀ i, i < n → (arrReplicate n ([] : List ℕ)).val[i]! =
      (List.range' brInfo.size (brInfo.size - brInfo.size)).filter
        (fun b => decide (brInfo[b]!.maxLeafPos = i)) := by
    intro i hi
    simp only [Nat.sub_self, List.range'_zero, List.filter_nil, val_arrReplicate]
    rw [getElem!_pos _ i (by simp [hi])]; simp
  have h := bucketBranchLoopM_spec brInfo n hbound brInfo.size (arrReplicate n ([] : List ℕ)).val
    (le_refl _) (by simp only [val_arrReplicate, Array.size_replicate]) hrep_bk
  simp only [bucketBranchNodesM, CostM.val_bind, CostM.cost_bind, cost_arrReplicate]
  exact ⟨h.1, h.2.1, by have := h.2.2; omega⟩

private theorem idxOf_append_left {γ : Type*} [BEq γ] [LawfulBEq γ] :
    ∀ {l₁ l₂ : List γ} {a : γ}, a ∈ l₁ → (l₁ ++ l₂).idxOf a = l₁.idxOf a
  | [], _, _, h => by cases h
  | x :: xs, l₂, a, h => by
    by_cases hxa : (x == a) = true
    · simp [List.idxOf_cons, hxa]
    · have hne : x ≠ a := fun heq => hxa (beq_iff_eq.mpr heq)
      have hmem : a ∈ xs := by
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl hne
        · exact h'
      have hbf : (x == a) = false := Bool.eq_false_iff.mpr hxa
      simp only [List.cons_append, List.idxOf_cons, hbf]
      exact congrArg Nat.succ (idxOf_append_left hmem)

private theorem emitNodeTriplesLoopM_spec {K U : ℕ} (T : List (PSym (Fin K) (Fin U)))
    (lastPos : Array ℕ) (b i d : ℕ)
    (hid : i + d ≤ T.length)
    (hlp_spec : ∀ r (hr : r < pi T),
      lastPos[r]! = i + (T.drop i).idxOf (.param ((sortedParams T)[r]'(by
        rw [length_sortedParams]; exact hr)))) :
    ∀ (rem r : ℕ) (acc : Array (ℕ × ℕ × ℕ)),
      r + rem = pi T →
      acc.toList.Nodup →
      (∀ t ∈ acc.toList, t.1 = b → t.2.2 < r) →
      let res := emitNodeTriplesLoopM lastPos b i d r rem acc
      res.val.size ≤ acc.size + rem ∧
      res.val.toList.Nodup ∧
      (∀ t, t ∈ res.val.toList ↔
        t ∈ acc.toList ∨
        ∃ (r' : ℕ) (_ : r ≤ r') (hlt' : r' < pi T),
          let x := (sortedParams T)[r']'(by rw [length_sortedParams]; exact hlt')
          PSym.param x ∈ (T.drop i).take d ∧
          t = (b, ((T.drop i).take d).idxOf (.param x), r')) ∧
      res.cost ≤ 2 * rem + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro r acc hlen hnd _
    simp only [emitNodeTriplesLoopM, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
      CostM.cost_pure]
    refine ⟨by omega, hnd, fun t => ⟨fun h => Or.inl h, fun h => ?_⟩, by omega⟩
    rcases h with h1 | ⟨r', h1, h2, _⟩
    · exact h1
    · omega
  | succ rem' ih =>
    intro r acc hlen hnd hdisj
    have hr_lt : r < pi T := by omega
    have hr_sp : r < (sortedParams T).length := by rw [length_sortedParams]; exact hr_lt
    set x := (sortedParams T)[r]'hr_sp
    have hlp_r : lastPos[r]! = i + (T.drop i).idxOf (.param x) := hlp_spec r hr_lt
    have hd_drop : d ≤ (T.drop i).length := by rw [List.length_drop]; omega
    have hmem_iff : lastPos[r]! < i + d ↔ PSym.param x ∈ (T.drop i).take d := by
      rw [hlp_r, ← firstPos_le_take_iff hd_drop, firstPos_eq_idxOf_add_one]; omega
    have hidx_take : PSym.param x ∈ (T.drop i).take d →
        ((T.drop i).take d).idxOf (.param x) = (T.drop i).idxOf (.param x) := by
      intro hmem
      have hsp := List.take_append_drop d (T.drop i)
      conv_rhs => rw [← hsp]
      exact (idxOf_append_left hmem).symm
    simp only [emitNodeTriplesLoopM, CostM.val_bind, CostM.cost_bind, val_arrRead, cost_arrRead]
    by_cases hlt : lastPos[r]! < i + d
    · have hx_in : PSym.param x ∈ (T.drop i).take d := hmem_iff.mp hlt
      have hrel_eq : lastPos[r]! - i = ((T.drop i).take d).idxOf (.param x) := by
        rw [hlp_r, Nat.add_sub_cancel_left, hidx_take hx_in]
      simp only [hlt, ↓reduceIte, CostM.val_bind, CostM.cost_bind, val_arrPush, cost_arrPush]
      have hnd' : (acc.push (b, lastPos[r]! - i, r)).toList.Nodup := by
        rw [Array.toList_push, List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, fun t ht s hs heq => ?_⟩
        rw [List.mem_singleton.mp hs] at heq
        subst heq
        have := hdisj _ ht rfl; dsimp only at this; omega
      have hdisj' : ∀ t ∈ (acc.push (b, lastPos[r]! - i, r)).toList, t.1 = b → t.2.2 < r + 1 := by
        intro t ht htb
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
        rcases ht with h1 | rfl
        · exact Nat.lt_succ_of_lt (hdisj t h1 htb)
        · exact Nat.lt_succ_self _
      have hrec := ih (r + 1) (acc.push (b, lastPos[r]! - i, r)) (by omega) hnd' hdisj'
      refine ⟨by have := hrec.1; simp at this; omega, hrec.2.1, fun t => ?_,
        by have := hrec.2.2.2; omega⟩
      rw [hrec.2.2.1, Array.toList_push, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((hacc | rfl) | ⟨r', h1, h2, h3, h4⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨r, le_refl _, hr_lt, hx_in, by rw [hrel_eq]⟩
        · exact Or.inr ⟨r', by omega, h2, h3, h4⟩
      · rintro (hacc | ⟨r', h1, h2, h3, h4⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases h1.eq_or_lt with rfl | hgt
          · exact Or.inl (Or.inr (by rw [h4, hrel_eq]))
          · exact Or.inr ⟨r', by omega, h2, h3, h4⟩
    · have hx_notin : PSym.param x ∉ (T.drop i).take d := fun hm => hlt (hmem_iff.mpr hm)
      simp only [hlt, ↓reduceIte, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
        CostM.cost_pure]
      have hrec := ih (r +
        1) acc (by omega) hnd (fun t ht htb => Nat.lt_succ_of_lt (hdisj t ht htb))
      refine ⟨by have := hrec.1; omega, hrec.2.1, fun t => ?_, by have := hrec.2.2.2; omega⟩
      rw [hrec.2.2.1]
      constructor
      · rintro (hacc | ⟨r', h1, h2, h3, h4⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨r', by omega, h2, h3, h4⟩
      · rintro (hacc | ⟨r', h1, h2, h3, h4⟩)
        · exact Or.inl hacc
        · rcases h1.eq_or_lt with rfl | hgt
          · exact absurd h3 hx_notin
          · exact Or.inr ⟨r', by omega, h2, h3, h4⟩

private theorem emitBucketTriplesM_spec {K U : ℕ} (T : List (PSym (Fin K) (Fin U)))
    (brInfo : Array BranchNodeInfo) (lastPos : Array ℕ) (i : ℕ)
    (hbr_valid : ∀ b (hb : b < brInfo.size),
      brInfo[b].maxLeafPos = i → i + brInfo[b].depth ≤ T.length)
    (hlp_spec : ∀ r (hr : r < pi T),
      lastPos[r]! = i + (T.drop i).idxOf (.param ((sortedParams T)[r]'(by
        rw [length_sortedParams]; exact hr)))) :
    ∀ (bList : List ℕ) (acc : Array (ℕ × ℕ × ℕ)),
      bList.Nodup →
      (∀ b ∈ bList, ∃ hb : b < brInfo.size, brInfo[b].maxLeafPos = i) →
      acc.toList.Nodup →
      (∀ b ∈ bList, ∀ t ∈ acc.toList, t.1 ≠ b) →
      let res := emitBucketTriplesM brInfo lastPos (pi T) i bList acc
      res.val.size ≤ acc.size + bList.length * pi T ∧
      res.val.toList.Nodup ∧
      (∀ t, t ∈ res.val.toList ↔
        t ∈ acc.toList ∨
        ∃ b ∈ bList, ∃ (r : ℕ) (hr : r < pi T),
          let x := (sortedParams T)[r]'(by rw [length_sortedParams]; exact hr)
          let d := brInfo[b]!.depth
          PSym.param x ∈ (T.drop i).take d ∧
          t = (b, ((T.drop i).take d).idxOf (.param x), r)) ∧
      res.cost ≤ bList.length * (2 * pi T + 2) + 1 := by
  intro bList
  induction bList with
  | nil =>
    intro acc _ _ hnd _
    simp only [emitBucketTriplesM, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
      CostM.cost_pure, List.length_nil, Nat.zero_mul]
    exact ⟨by omega, hnd, fun t => by simp, by omega⟩
  | cons b rest ih =>
    intro acc hbl_nd hbl hnd hdisj
    obtain ⟨hb_notin, hrest_nd⟩ := List.nodup_cons.mp hbl_nd
    obtain ⟨hb_lt, hb_pos⟩ := hbl b List.mem_cons_self
    have hbd : i + brInfo[b].depth ≤ T.length := hbr_valid b hb_lt hb_pos
    have hnode := emitNodeTriplesLoopM_spec T lastPos b i brInfo[b].depth hbd hlp_spec
      (pi T) 0 acc (Nat.zero_add _) hnd
      (fun t ht htb => absurd htb (hdisj b List.mem_cons_self t ht))
    have hdisj_rest : ∀ b' ∈ rest,
        ∀ t ∈ (emitNodeTriplesLoopM lastPos b i brInfo[b].depth 0 (pi T) acc).val.toList,
          t.1 ≠ b' := by
      intro b' hb' t ht
      rw [hnode.2.2.1] at ht
      rcases ht with hacc | ⟨r, _, _, _, rfl⟩
      · exact hdisj b' (List.mem_cons_of_mem _ hb') t hacc
      · intro heq; rw [← heq] at hb'; exact hb_notin hb'
    have hrec := ih (emitNodeTriplesLoopM lastPos b i brInfo[b].depth 0 (pi T) acc).val
      hrest_nd (fun b' hb' => hbl b' (List.mem_cons_of_mem _ hb')) hnode.2.1 hdisj_rest
    simp only [emitBucketTriplesM, dite_eq_left_of_eq_true (eq_true hb_lt),
      CostM.val_bind, CostM.cost_bind, cost_tick, List.length_cons]
    refine ⟨?_, hrec.2.1, fun t => ?_, ?_⟩
    · have h1 := hnode.1; have h2 := hrec.1
      have : (rest.length + 1) * pi T = rest.length * pi T + pi T := by ring
      omega
    · rw [hrec.2.2.1, hnode.2.2.1]
      have hbr_get : brInfo[b]! = brInfo[b] := getElem!_pos brInfo b hb_lt
      constructor
      · rintro ((hacc | ⟨r, _, hr, hmem, hteq⟩) | ⟨b', hb', r, hr, hmem, hteq⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨b, List.mem_cons_self, r, hr, hbr_get ▸ hmem, hbr_get ▸ hteq⟩
        · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', r, hr, hmem, hteq⟩
      · rintro (hacc | ⟨b', hb', r, hr, hmem, hteq⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases List.mem_cons.mp hb' with rfl | hrest
          · exact Or.inl (Or.inr ⟨r, Nat.zero_le _, hr, hbr_get ▸ hmem, hbr_get ▸ hteq⟩)
          · exact Or.inr ⟨b', hrest, r, hr, hmem, hteq⟩
    · have h1 := hnode.2.2.2; have h2 := hrec.2.2.2
      have : (rest.length + 1) * (2 * pi T + 2) = rest.length * (2 * pi T + 2) + (2 * pi T + 2) :=
        by ring
      omega

private theorem sweepFPosLoopM_spec {K U : ℕ} (T : Array (PSym (Fin K) (Fin U)))
    (paramRanks : Array ℕ) (brInfo : Array BranchNodeInfo) (buckets : Array (List ℕ))
    (hpr_spec : ∀ (i : ℕ) (hi : i < T.size) (x : Fin K),
      T[i] = .param x → paramRanks[i]! = rankInPiT T.toList x)
    (hbr_valid : ∀ b (hb : b < brInfo.size),
      brInfo[b].maxLeafPos < T.size ∧ brInfo[b].maxLeafPos + brInfo[b].depth ≤ T.size)
    (hbk_spec : ∀ i, i < T.size → buckets[i]! =
      (List.range brInfo.size).filter (fun b => decide (brInfo[b]!.maxLeafPos = i))) :
    ∀ (k : ℕ) (lastPos : Array ℕ) (acc : Array (ℕ × ℕ × ℕ)),
      k ≤ T.size →
      lastPos.size = pi T.toList →
      (∀ r (hr : r < pi T.toList),
        lastPos[r]! = k + (T.toList.drop k).idxOf (.param ((sortedParams T.toList)[r]'(by
          rw [length_sortedParams]; exact hr)))) →
      acc.toList.Nodup →
      (∀ t ∈ acc.toList, ∃ hb : t.1 < brInfo.size, k ≤ brInfo[t.1].maxLeafPos) →
      let res := sweepFPosLoopM T paramRanks brInfo buckets (pi T.toList) k lastPos acc
      let sumLen := ((List.range k).map fun i => buckets[i]!.length).sum
      res.val.size ≤ acc.size + sumLen * pi T.toList ∧
      res.val.toList.Nodup ∧
      (∀ t, t ∈ res.val.toList ↔
        t ∈ acc.toList ∨
        ∃ (b : ℕ) (hb : b < brInfo.size) (r : ℕ) (hr : r < pi T.toList),
          brInfo[b].maxLeafPos < k ∧
          let x := (sortedParams T.toList)[r]'(by rw [length_sortedParams]; exact hr)
          let v := (T.toList.drop brInfo[b].maxLeafPos).take brInfo[b].depth
          PSym.param x ∈ v ∧ t = (b, v.idxOf (.param x), r)) ∧
      res.cost ≤ 5 * k + sumLen * (2 * pi T.toList + 2) + 1 := by
  intro k
  induction k with
  | zero =>
    intro lastPos acc _ _ _ hnd _
    simp only [sweepFPosLoopM, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
      CostM.cost_pure, List.range_zero, List.map_nil, List.sum_nil, Nat.zero_mul]
    refine ⟨by omega, hnd, fun t => ⟨fun h => Or.inl h, fun h => ?_⟩, by omega⟩
    rcases h with h1 | ⟨_, _, _, _, hlt, _⟩
    · exact h1
    · omega
  | succ i ih =>
    intro lastPos acc hle hlp_sz hlp_spec hnd hdisj
    have hi_lt : i < T.size := by omega
    have hi_list : i < T.toList.length := by simpa using hi_lt
    have hdrop_cons : T.toList.drop i = T[i] :: T.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons hi_list
    set updM : CostM (Array ℕ) :=
      match T[i] with
      | .param _ => arrRead paramRanks i >>= fun r => arrWrite lastPos r i
      | .static _ => tick 1 >>= fun _ => pure lastPos
    have hupd : updM.val.size = pi T.toList ∧
        (∀ r (hr : r < pi T.toList),
          updM.val[r]! = i + (T.toList.drop i).idxOf (.param ((sortedParams T.toList)[r]'(by
            rw [length_sortedParams]; exact hr)))) ∧
        updM.cost ≤ 2 := by
      dsimp only [updM]
      cases hTi : T[i] with
      | static c =>
        simp only [CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure, CostM.cost_pure]
        refine ⟨hlp_sz, fun r hr => ?_, by omega⟩
        rw [hlp_spec r hr, hdrop_cons, hTi]
        have hne : (PSym.static c : PSym (Fin K) (Fin U)) ≠
            .param ((sortedParams T.toList)[r]'(by rw [length_sortedParams]; exact hr)) := by
          intro h; cases h
        have hfp := firstPos_cons_ne hne (T.toList.drop (i + 1))
        simp only [firstPos_eq_idxOf_add_one] at hfp
        omega
      | param y =>
        simp only [CostM.val_bind, CostM.cost_bind, val_arrRead, cost_arrRead, val_arrWrite,
          cost_arrWrite]
        have hr_y : paramRanks[i]! = rankInPiT T.toList y := hpr_spec i hi_lt y hTi
        have hy_mem : y ∈ sortedParams T.toList := by
          rw [mem_sortedParams_iff, mem_paramChars_iff]
          exact List.mem_iff_getElem.mpr ⟨i, hi_list, hTi⟩
        have hr_lt : rankInPiT T.toList y < pi T.toList := by
          rw [rankInPiT_eq, ← length_sortedParams]
          exact List.idxOf_lt_length_of_mem hy_mem
        refine ⟨by simp [hlp_sz], fun r hr => ?_, by omega⟩
        rw [hr_y, getElem!_pos _ r (by simp [hlp_sz, hr]), hdrop_cons, hTi]
        by_cases heq : rankInPiT T.toList y = r
        · subst heq
          rw [Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega)]
          have hget : (sortedParams T.toList)[rankInPiT T.toList y]'(by
              rw [length_sortedParams]; exact hr) = y := by
            simp only [rankInPiT_eq]; exact List.getElem_idxOf _
          rw [hget]
          have hfp := firstPos_cons_self (PSym.param y : PSym (Fin K) (Fin U))
            (T.toList.drop (i + 1))
          simp only [firstPos_eq_idxOf_add_one] at hfp
          omega
        · rw [Array.getElem_setIfInBounds_ne (by omega) heq,
            ← getElem!_pos lastPos r (by omega), hlp_spec r hr]
          have hne_y : y ≠ (sortedParams T.toList)[r]'(by rw [length_sortedParams]; exact hr) := by
            intro h
            have hnd_sp := nodup_sortedParams T.toList
            have hidx_eq := hnd_sp.idxOf_getElem (i := r) (by rw [length_sortedParams]; exact hr)
            rw [← h, ← rankInPiT_eq] at hidx_eq
            exact heq hidx_eq
          have hne_s : (PSym.param y : PSym (Fin K) (Fin U)) ≠
              .param ((sortedParams T.toList)[r]'(by rw [length_sortedParams]; exact hr)) :=
            fun h => hne_y (PSym.param.inj h)
          have hfp := firstPos_cons_ne hne_s (T.toList.drop (i + 1))
          simp only [firstPos_eq_idxOf_add_one] at hfp
          omega
    have hbl_nd : buckets[i]!.Nodup := by
      rw [hbk_spec i hi_lt]; exact List.nodup_range.filter _
    have hbl_mem : ∀ b ∈ buckets[i]!, ∃ hb : b < brInfo.size, brInfo[b].maxLeafPos = i := by
      intro b hb
      rw [hbk_spec i hi_lt, List.mem_filter, List.mem_range] at hb
      refine ⟨hb.1, ?_⟩
      have heq := of_decide_eq_true hb.2
      rwa [getElem!_pos brInfo b hb.1] at heq
    have hb_in_iff : ∀ b, b ∈ buckets[i]! ↔ ∃ hb : b < brInfo.size, brInfo[b].maxLeafPos = i := by
      intro b
      refine ⟨hbl_mem b, fun ⟨hb, hpos⟩ => ?_⟩
      rw [hbk_spec i hi_lt, List.mem_filter, List.mem_range]
      exact ⟨hb, decide_eq_true (by rw [getElem!_pos brInfo b hb]; exact hpos)⟩
    have hdisj_b : ∀ b ∈ buckets[i]!, ∀ t ∈ acc.toList, t.1 ≠ b := by
      intro b hb t ht htb
      obtain ⟨_, hpos⟩ := hbl_mem b hb
      obtain ⟨_, hge⟩ := hdisj t ht
      subst htb; omega
    have hem := emitBucketTriplesM_spec T.toList brInfo updM.val i
      (fun b hb hpos => by have := (hbr_valid b hb).2; simpa [hpos] using this)
      hupd.2.1 buckets[i]! acc hbl_nd hbl_mem hnd hdisj_b
    have hdisj' :
        ∀ t ∈ (emitBucketTriplesM brInfo updM.val (pi T.toList) i buckets[i]! acc).val.toList,
          ∃ hb : t.1 < brInfo.size, i ≤ brInfo[t.1].maxLeafPos := by
      intro t ht
      rw [hem.2.2.1] at ht
      rcases ht with hacc | ⟨b, hb_in, _, _, _, rfl⟩
      · obtain ⟨hb, hge⟩ := hdisj t hacc; exact ⟨hb, by omega⟩
      · obtain ⟨hb, hpos⟩ := hbl_mem b hb_in; exact ⟨hb, le_of_eq hpos.symm⟩
    have hrec := ih updM.val
      (emitBucketTriplesM brInfo updM.val (pi T.toList) i buckets[i]! acc).val
      (by omega) hupd.1 hupd.2.1 hem.2.1 hdisj'
    have hsw_eq : sweepFPosLoopM T paramRanks brInfo buckets (pi T.toList) (i + 1) lastPos acc =
        (do
          tick 1
          let lp' ← updM
          let bList ← arrRead buckets i
          let acc' ← emitBucketTriplesM brInfo lp' (pi T.toList) i bList acc
          sweepFPosLoopM T paramRanks brInfo buckets (pi T.toList) i lp' acc') := by
      rw [sweepFPosLoopM, dite_eq_left_of_eq_true (eq_true hi_lt)]
      apply CostM.ext
      · cases hTi : T[i] <;> simp only [updM, hTi, CostM.val_bind, val_arrRead, val_arrWrite,
          CostM.val_pure]
      · cases hTi : T[i] with
        | param _ =>
          simp only [updM, hTi, CostM.cost_bind, CostM.val_bind, cost_tick, val_arrRead,
            cost_arrRead, val_arrWrite, cost_arrWrite]
          omega
        | static _ =>
          simp only [updM, hTi, CostM.cost_bind, CostM.val_bind, cost_tick, val_arrRead,
            cost_arrRead, CostM.cost_pure, CostM.val_pure]
    rw [hsw_eq]
    simp only [CostM.val_bind, CostM.cost_bind, cost_tick, val_arrRead, cost_arrRead]
    have hsum_succ : ((List.range (i + 1)).map fun j => buckets[j]!.length).sum =
        ((List.range i).map fun j => buckets[j]!.length).sum + buckets[i]!.length := by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    refine ⟨?_, hrec.2.1, fun t => ?_, ?_⟩
    · have h1 := hem.1; have h2 := hrec.1
      rw [hsum_succ]
      have : (((List.range i).map fun j => buckets[j]!.length).sum + buckets[i]!.length) *
          pi T.toList =
          ((List.range i).map fun j => buckets[j]!.length).sum * pi T.toList +
            buckets[i]!.length * pi T.toList := by ring
      omega
    · rw [hrec.2.2.1, hem.2.2.1]
      constructor
      · rintro ((hacc | ⟨b, hb_in, r, hr, hmem, hteq⟩) | ⟨b, hb, r, hr, hlt, hmem, hteq⟩)
        · exact Or.inl hacc
        · obtain ⟨hb, hpos⟩ := (hb_in_iff b).mp hb_in
          have hbr_g : brInfo[b]! = brInfo[b] := getElem!_pos brInfo b hb
          rw [hbr_g, ← hpos] at hmem hteq
          exact Or.inr ⟨b, hb, r, hr, by omega, hmem, hteq⟩
        · exact Or.inr ⟨b, hb, r, hr, by omega, hmem, hteq⟩
      · rintro (hacc | ⟨b, hb, r, hr, hlt, hmem, hteq⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt_i | heq_i
          · exact Or.inr ⟨b, hb, r, hr, hlt_i, hmem, hteq⟩
          · have hb_in : b ∈ buckets[i]! := (hb_in_iff b).mpr ⟨hb, heq_i⟩
            have hbr_g : brInfo[b]! = brInfo[b] := getElem!_pos brInfo b hb
            exact Or.inl (Or.inr ⟨b, hb_in, r, hr, by simpa [hbr_g, heq_i] using hmem,
              by simpa [hbr_g, heq_i] using hteq⟩)
    · have hc_u := hupd.2.2; have hc_e := hem.2.2.2; have hc_r := hrec.2.2.2
      rw [hsum_succ]
      have : (((List.range i).map fun j => buckets[j]!.length).sum + buckets[i]!.length) *
          (2 * pi T.toList + 2) =
          ((List.range i).map fun j => buckets[j]!.length).sum * (2 * pi T.toList + 2) +
            buckets[i]!.length * (2 * pi T.toList + 2) := by ring
      omega

private theorem sum_bucket_lengths_eq (brInfo : Array BranchNodeInfo) (n : ℕ)
    (hbound : ∀ b (hb : b < brInfo.size), brInfo[b].maxLeafPos < n)
    (buckets : Array (List ℕ))
    (hbk : ∀ i, i < n → buckets[i]! =
      (List.range brInfo.size).filter (fun b => decide (brInfo[b]!.maxLeafPos = i))) :
    ((List.range n).map fun i => buckets[i]!.length).sum = brInfo.size := by
  have hlen_flat : ((List.range n).flatMap fun i => buckets[i]!).length =
      ((List.range n).map fun i => buckets[i]!.length).sum := by
    rw [List.length_flatMap]
  rw [← hlen_flat]
  have hcongr : (List.range n).flatMap (fun i => buckets[i]!) =
      (List.range n).flatMap (fun i =>
        (List.range brInfo.size).filter (fun b => decide (brInfo[b]!.maxLeafPos = i))) :=
    List.flatMap_congr fun i hi => hbk i (List.mem_range.mp hi)
  rw [hcongr]
  have hcs := countingSortM_spec (Array.ofFn (fun b : Fin brInfo.size => b.val))
    (fun b => brInfo[b]!.maxLeafPos) n (by
      intro b hb
      simp only [Array.toList_ofFn, List.mem_ofFn] at hb
      obtain ⟨j, rfl⟩ := hb
      rw [getElem!_pos brInfo j.val j.isLt]
      exact hbound j.val j.isLt)
  have hfn_eq : (Array.ofFn (fun b : Fin brInfo.size => b.val)).toList =
    List.range brInfo.size := by
    apply List.ext_getElem <;> simp
  have hperm := hcs.2.1
  rw [hcs.1, hfn_eq] at hperm
  rw [hperm.length_eq, List.length_range]

private theorem allocZeroGridLoopM_spec (piVal : ℕ) :
    ∀ (rem : ℕ) (acc : Array (Array ℕ)),
      (∀ j (hj : j < acc.size), acc[j].size = piVal) →
      let res := allocZeroGridLoopM piVal rem acc
      res.val.size = acc.size + rem ∧
      (∀ j (hj : j < res.val.size), res.val[j].size = piVal) ∧
      res.cost ≤ rem * (piVal + 2) + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro acc hrow
    simp only [allocZeroGridLoopM, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
      CostM.cost_pure, Nat.add_zero, Nat.zero_mul]
    exact ⟨trivial, hrow, by omega⟩
  | succ rem' ih =>
    intro acc hrow
    simp only [allocZeroGridLoopM, CostM.val_bind, CostM.cost_bind, val_arrReplicate,
      cost_arrReplicate, val_arrPush, cost_arrPush]
    have hrow' : ∀ j (hj : j < (acc.push (Array.replicate piVal 0)).size),
        (acc.push (Array.replicate piVal 0))[j].size = piVal := by
      intro j hj
      simp only [Array.size_push] at hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · rw [Array.getElem_push_lt hlt]; exact hrow j hlt
      · rw [Array.getElem_push_eq]; simp
    have hrec := ih (acc.push (Array.replicate piVal 0)) hrow'
    refine ⟨by have := hrec.1; simp at this; omega, hrec.2.1, ?_⟩
    have hc := hrec.2.2
    have : (rem' + 1) * (piVal + 2) = rem' * (piVal + 2) + (piVal + 2) := by ring
    omega

private theorem fillPFuncsLoopM_spec (triples : Array (ℕ × ℕ × ℕ)) (B piVal : ℕ)
    (hbound : ∀ t ∈ triples.toList, t.1 < B ∧ t.2.2 < piVal)
    (hpw : triples.toList.Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1)))
    (hinj : ∀ t₁ ∈ triples.toList, ∀ t₂ ∈ triples.toList,
      t₁.1 = t₂.1 → t₁.2.2 = t₂.2.2 → t₁.2.1 = t₂.2.1) :
    ∀ (rem idx : ℕ) (pFuncArr : Array (Array ℕ)) (distCount : Array ℕ),
      (hlen : idx + rem = triples.size) →
      (hpf_sz : pFuncArr.size = B) →
      (hrow_sz : ∀ b (hb : b < B), (pFuncArr[b]'(by omega)).size = piVal) →
      (hdc_sz : distCount.size = B) →
      (hdc_eq : ∀ b, b < B →
        distCount[b]! = ((triples.toList.take idx).filter (fun t => decide (t.1 = b))).length) →
      (hpf_eq : ∀ b, b < B → ∀ (k : ℕ)
        (hk : k < ((triples.toList.take idx).filter (fun t => decide (t.1 = b))).length),
        let r := ((triples.toList.take idx).filter (fun t => decide (t.1 = b)))[k].2.2
        pFuncArr[b]![r]! = k) →
      let res := fillPFuncsLoopM triples idx rem pFuncArr distCount
      res.val.1.size = B ∧
      (∀ b (hb : b < res.val.1.size), res.val.1[b].size = piVal) ∧
      res.val.2.size = B ∧
      (∀ b, b < B →
        res.val.2[b]! = (triples.toList.filter (fun t => decide (t.1 = b))).length) ∧
      (∀ b, b < B → ∀ (k : ℕ)
        (hk : k < (triples.toList.filter (fun t => decide (t.1 = b))).length),
        let r := (triples.toList.filter (fun t => decide (t.1 = b)))[k].2.2
        res.val.1[b]![r]! = k) ∧
      res.cost ≤ 5 * rem + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro idx pFuncArr distCount hlen hpf_sz hrow_sz hdc_sz hdc_eq hpf_eq
    have hidx : idx = triples.size := by omega
    subst hidx
    simp only [fillPFuncsLoopM, CostM.val_bind, CostM.cost_bind, cost_tick, CostM.val_pure,
      CostM.cost_pure]
    have htake : triples.toList.take triples.size = triples.toList := by simp
    rw [htake] at hdc_eq hpf_eq
    exact ⟨hpf_sz, fun b hb => hrow_sz b (hpf_sz ▸ hb), hdc_sz, hdc_eq, hpf_eq, by omega⟩
  | succ rem' ih =>
    intro idx pFuncArr distCount hlen hpf_sz hrow_sz hdc_sz hdc_eq hpf_eq
    have hidx_lt : idx < triples.size := by omega
    set t := triples[idx]
    obtain ⟨hb_lt, hr_lt⟩ := hbound t (Array.getElem_mem_toList hidx_lt)
    have htake_succ : triples.toList.take (idx + 1) = triples.toList.take idx ++ [t] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hidx_lt)]; rfl
    -- Distinctness of `r` among entries with the same `b` in `triples.toList.take idx`.
    have hr_ne_prev : ∀ t' ∈ (triples.toList.take idx).filter (fun s => decide (s.1 = t.1)),
        t'.2.2 ≠ t.2.2 := by
      intro t' ht' heq_r
      rw [List.mem_filter] at ht'
      obtain ⟨j, hj_len, hjeq⟩ := List.mem_iff_getElem.mp ht'.1
      rw [List.length_take] at hj_len
      have hj : j < idx := lt_of_lt_of_le hj_len (min_le_left _ _)
      rw [List.getElem_take] at hjeq
      have ht'_mem : t' ∈ triples.toList := by rw [← hjeq]; exact List.getElem_mem _
      have hb_eq : t'.1 = t.1 := of_decide_eq_true ht'.2
      have hrel_eq : t'.2.1 = t.2.1 :=
        hinj t' ht'_mem t (Array.getElem_mem_toList hidx_lt) hb_eq heq_r
      have hpw_j := List.pairwise_iff_getElem.mp hpw j idx (by simp; omega) (by simp; omega) hj
      rw [hjeq] at hpw_j
      change t'.1 < t.1 ∨ (t'.1 = t.1 ∧ t'.2.1 < t.2.1) at hpw_j
      omega
    rw [fillPFuncsLoopM, dite_eq_left_of_eq_true (eq_true hidx_lt)]
    simp only [CostM.val_bind, CostM.cost_bind, val_arrRead, cost_arrRead, val_arrWrite,
      cost_arrWrite]
    set cnt := distCount[t.1]!
    set row := pFuncArr[t.1]!
    set row' := row.setIfInBounds t.2.2 cnt
    set pFuncArr' := pFuncArr.setIfInBounds t.1 row'
    set distCount' := distCount.setIfInBounds t.1 (cnt + 1)
    have hrow_t_sz : row.size = piVal := by
      dsimp only [row]; rw [getElem!_pos pFuncArr t.1 (by omega)]; exact hrow_sz t.1 hb_lt
    have hpf'_sz : pFuncArr'.size = B := by simp [pFuncArr', hpf_sz]
    have hrow'_sz : ∀ b (hb : b < B), (pFuncArr'[b]'(by omega)).size = piVal := by
      intro b hb
      by_cases hbt : t.1 = b
      · subst hbt
        dsimp only [pFuncArr']
        rw [Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega)]
        simp [row', hrow_t_sz]
      · dsimp only [pFuncArr']
        rw [Array.getElem_setIfInBounds_ne (by omega) hbt]
        exact hrow_sz b hb
    have hdc'_sz : distCount'.size = B := by simp [distCount', hdc_sz]
    have hdc'_eq : ∀ b, b < B →
        distCount'[b]! = ((triples.toList.take (idx + 1)).filter (fun s => decide (s.1 =
          b))).length := by
      intro b hb
      rw [htake_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      rw [getElem!_pos distCount' b (by omega)]
      by_cases hbt : t.1 = b
      · subst hbt
        dsimp only [distCount']
        rw [Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega)]
        simp only [decide_true, ↓reduceIte, List.length_singleton, cnt, hdc_eq t.1 hb_lt]
      · dsimp only [distCount']
        rw [Array.getElem_setIfInBounds_ne (by omega) hbt,
          ← getElem!_pos distCount b (by omega), hdc_eq b hb]
        have hf : decide (t.1 = b) = false := decide_eq_false hbt
        simp [hf]
    have hpf'_eq : ∀ b, b < B → ∀ (k : ℕ)
        (hk : k < ((triples.toList.take (idx + 1)).filter (fun s => decide (s.1 = b))).length),
        let r := ((triples.toList.take (idx + 1)).filter (fun s => decide (s.1 = b)))[k].2.2
        pFuncArr'[b]![r]! = k := by
      intro b hb k hk
      set preB := (triples.toList.take idx).filter (fun s => decide (s.1 = b))
      have hfilt_eq : (triples.toList.take (idx + 1)).filter (fun s => decide (s.1 = b)) =
          preB ++ (if t.1 = b then [t] else []) := by
        rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil]
        by_cases h : t.1 = b <;> simp [h, preB]
      by_cases hbt : t.1 = b
      · subst hbt
        have hfilt_b : (triples.toList.take (idx + 1)).filter (fun s => decide (s.1 = t.1)) =
            preB ++ [t] := by simpa using hfilt_eq
        have hrow_get : pFuncArr'[t.1]! = row' := by
          rw [getElem!_pos pFuncArr' t.1 (by omega)]
          exact Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega)
        have hlen_b : k < preB.length + 1 := by simpa [hfilt_b] using hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlen_b) with hk_lt | rfl
        · have hget_r : ((triples.toList.take (idx + 1)).filter
              (fun s => decide (s.1 = t.1)))[k]'hk = preB[k]'hk_lt := by
            have := congrArg (fun l => l[k]?) hfilt_b
            rw [List.getElem?_eq_getElem hk, List.getElem?_append_left hk_lt,
              List.getElem?_eq_getElem hk_lt] at this
            exact Option.some.inj this
          have hr_ne : t.2.2 ≠ (preB[k]'hk_lt).2.2 := (hr_ne_prev _ (List.getElem_mem hk_lt)).symm
          have hr_pre_lt : (preB[k]'hk_lt).2.2 < piVal := by
            have hmem_t' := (List.mem_filter.mp (List.getElem_mem hk_lt)).1
            exact (hbound _ (List.mem_of_mem_take hmem_t')).2
          simp only [hget_r, hrow_get]
          rw [getElem!_pos row' _ (by simp [row', hrow_t_sz, hr_pre_lt]),
            Array.getElem_setIfInBounds_ne (by omega) hr_ne,
            ← getElem!_pos row _ (by omega)]
          exact hpf_eq t.1 hb_lt k hk_lt
        · have hget_r : ((triples.toList.take (idx + 1)).filter
              (fun s => decide (s.1 = t.1)))[preB.length]'hk = t := by
            have := congrArg (fun l => l[preB.length]?) hfilt_b
            rw [List.getElem?_eq_getElem hk, List.getElem?_append_right (le_refl _),
              Nat.sub_self, List.getElem?_cons_zero] at this
            exact Option.some.inj this
          simp only [hget_r, hrow_get]
          rw [getElem!_pos row' _ (by simp [row', hrow_t_sz, hr_lt]),
            Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; omega)]
          exact hdc_eq t.1 hb_lt
      · have hfilt_b : (triples.toList.take (idx + 1)).filter (fun s => decide (s.1 = b)) =
            preB := by simp [hfilt_eq, hbt]
        have hrow_get : pFuncArr'[b]! = pFuncArr[b]! := by
          rw [getElem!_pos pFuncArr' b (by omega),
            Array.getElem_setIfInBounds_ne (by omega) hbt,
            ← getElem!_pos pFuncArr b (by omega)]
        have hk' : k < preB.length := by simpa [hfilt_b] using hk
        have hget_r : ((triples.toList.take (idx + 1)).filter (fun s => decide (s.1 = b)))[k]'hk =
            preB[k]'hk' := by
          have := congrArg (fun l => l[k]?) hfilt_b
          rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at this
          exact Option.some.inj this
        simp only [hget_r, hrow_get]
        exact hpf_eq b hb k hk'
    have hrec := ih (idx + 1) pFuncArr' distCount' (by omega) hpf'_sz hrow'_sz hdc'_sz
      hdc'_eq hpf'_eq
    have hcost : 1 + (1 + (1 + (1 + (1 +
        (fillPFuncsLoopM triples (idx + 1) rem' pFuncArr' distCount').cost)))) ≤
        5 * (rem' + 1) + 1 := by
      have := hrec.2.2.2.2.2; omega
    exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hcost⟩

/-- Two lists strictly ordered by a function `f : γ → ℕ` that is injective on their common
membership set are equal. -/
private theorem eq_of_pairwise_map_lt_of_mem_iff {γ : Type*} (f : γ → ℕ) :
    ∀ {l₁ l₂ : List γ},
      l₁.Pairwise (fun a b => f a < f b) →
      l₂.Pairwise (fun a b => f a < f b) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      (∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y) →
      l₁ = l₂
  | [], [], _, _, _, _ => rfl
  | [], b :: _, _, _, hmem, _ => absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | a :: _, [], _, _, hmem, _ => absurd ((hmem a).mp List.mem_cons_self) (by simp)
  | a :: as, b :: bs, h1, h2, hmem, hinj => by
    obtain ⟨ha_lt, has_pw⟩ := List.pairwise_cons.mp h1
    obtain ⟨hb_lt, hbs_pw⟩ := List.pairwise_cons.mp h2
    have hab : a = b := by
      have ha_in : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
      have hb_in : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
      rcases List.mem_cons.mp ha_in with rfl | ha_bs
      · rfl
      · rcases List.mem_cons.mp hb_in with rfl | hb_as
        · rfl
        · exfalso; exact lt_asymm (ha_lt b hb_as) (hb_lt a ha_bs)
    subst hab
    congr 1
    refine eq_of_pairwise_map_lt_of_mem_iff f has_pw hbs_pw (fun x => ?_)
      (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
    have hax : x ≠ a → (x ∈ as ↔ x ∈ bs) := fun hne => by
      have := hmem x
      simpa [List.mem_cons, hne] using this
    by_cases hxa : x = a
    · subst hxa
      have hna1 : x ∉ as := fun h => lt_irrefl _ (ha_lt x h)
      have hna2 : x ∉ bs := fun h => lt_irrefl _ (hb_lt x h)
      simp [hna1, hna2]
    · exact hax hxa

/-- **Lemma 7 (`\label{pitime}`, `main.tex:580-608`, repaired to branching p-nodes) + Lemma 8
(`\label{newfpos}`, `main.tex:611-620`)**:
Given `paramRanks` (from Stage 1) and the `B` branching p-node records `brInfo` (from Stage 3,
Lemma 4) satisfying `B ≤ n` and `B * π ≤ 2n` (from Lemma 1), `computePFuncsM` computes
`f_{v_b, spe(v_b)}` and `distinctParamCount v_b` for every branching p-node `b < B` in
`O(n)` total deterministic RAM time (`≤ 58 * n + 25` steps, amortized `O(π)` per branching p-node).
-/
theorem lemma7_compute_pfunc_amortized {K U : ℕ} (T : Array (PSym (Fin K) (Fin U)))
    (paramRanks : Array ℕ) (brInfo : Array BranchNodeInfo)
    (hpr_spec : ∀ (i : ℕ) (hi : i < T.size) (x : Fin K),
      T[i] = .param x → paramRanks[i]! = rankInPiT T.toList x)
    (hbr_valid : ∀ b (hb : b < brInfo.size),
      brInfo[b].maxLeafPos < T.size ∧ brInfo[b].maxLeafPos + brInfo[b].depth ≤ T.size)
    (hB_le : brInfo.size ≤ T.size)
    (hBpi_le : brInfo.size * pi T.toList ≤ 2 * T.size) :
    let res := computePFuncsM T paramRanks brInfo (pi T.toList)
    res.val.pFuncArr.size = brInfo.size ∧
    (∀ b (hb : b < res.val.pFuncArr.size), res.val.pFuncArr[b].size = pi T.toList) ∧
    res.val.distCount.size = brInfo.size ∧
    (∀ b (hb : b < brInfo.size),
      let v := (T.toList.drop brInfo[b].maxLeafPos).take brInfo[b].depth
      res.val.distCount[b]! = distinctParamCount v ∧
      ∀ (x : Fin K), PSym.param x ∈ v →
        res.val.pFuncArr[b]![rankInPiT T.toList x]! = (distinctParamsInOrder v).idxOf x ∧
        ∃ hcard : res.val.pFuncArr[b]![rankInPiT T.toList x]! < Fintype.card (Fin K),
          pFuncToSpe v (.param x) =
            .param (nthParam res.val.pFuncArr[b]![rankInPiT T.toList x]! hcard)) ∧
    res.cost ≤ 58 * T.size + 25 := by
  set n := T.size
  set B := brInfo.size
  set π := pi T.toList
  have hbk := bucketBranchNodesM_spec brInfo n (fun b hb => (hbr_valid b hb).1)
  set buckets := (bucketBranchNodesM brInfo n).val
  have hsum_bk : ((List.range n).map fun i => buckets[i]!.length).sum = B :=
    sum_bucket_lengths_eq brInfo n (fun b hb => (hbr_valid b hb).1) buckets hbk.2.1
  have hinit_lp : ∀ r (hr : r < π),
      (arrReplicate π n).val[r]! =
        n + (T.toList.drop n).idxOf (.param ((sortedParams T.toList)[r]'(by
          rw [length_sortedParams]; exact hr))) := by
    intro r hr
    have hdrop : T.toList.drop n = [] := by simp [n]
    rw [hdrop, List.idxOf_nil, Nat.add_zero, val_arrReplicate, getElem!_pos _ r (by simp [hr])]
    simp
  have hsw := sweepFPosLoopM_spec T paramRanks brInfo buckets hpr_spec hbr_valid hbk.2.1
    n (arrReplicate π n).val #[] (le_refl _)
    (by simp only [val_arrReplicate, Array.size_replicate, π]) hinit_lp
    List.nodup_nil (fun _ h => by cases h)
  set triples := (sweepFPosLoopM T paramRanks brInfo buckets π n (arrReplicate π n).val #[]).val
  have htr_sz : triples.size ≤ B * π := by
    have := hsw.1; rw [hsum_bk, Array.size_empty, Nat.zero_add] at this; exact this
  have htr_mem : ∀ t, t ∈ triples.toList ↔
      ∃ (b : ℕ) (hb : b < B) (r : ℕ) (hr : r < π),
        let x := (sortedParams T.toList)[r]'(by rw [length_sortedParams]; exact hr)
        let v := (T.toList.drop brInfo[b].maxLeafPos).take brInfo[b].depth
        PSym.param x ∈ v ∧ t = (b, v.idxOf (.param x), r) := by
    intro t
    rw [hsw.2.2.1 t]
    simp only [List.not_mem_nil, false_or]
    constructor
    · rintro ⟨b, hb, r, hr, _, hmem, hteq⟩; exact ⟨b, hb, r, hr, hmem, hteq⟩
    · rintro ⟨b, hb, r, hr, hmem, hteq⟩; exact ⟨b, hb, r, hr, (hbr_valid b hb).1, hmem, hteq⟩
  have htr_bound1 : ∀ t ∈ triples.toList, t.1 < B + 1 := by
    intro t ht; obtain ⟨b, hb, _, _, _, rfl⟩ := (htr_mem t).mp ht; omega
  have htr_bound2 : ∀ t ∈ triples.toList, t.2.1 < n + 1 := by
    intro t ht
    obtain ⟨b, hb, r, hr, hmem, rfl⟩ := (htr_mem t).mp ht
    have hlt := List.idxOf_lt_length_of_mem hmem
    have hlen : ((T.toList.drop brInfo[b].maxLeafPos).take brInfo[b].depth).length ≤ n := by
      rw [List.length_take, List.length_drop, Array.length_toList]; omega
    dsimp only at hlt ⊢; omega
  have hps := pairSortM_spec triples (fun t => t.1) (fun t => t.2.1) (B + 1) (n + 1)
    htr_bound1 htr_bound2
  set sortedTriples := (pairSortM triples (fun t => t.1) (fun t => t.2.1) (B + 1) (n + 1)).val
  have hst_sz : sortedTriples.size = triples.size := by
    rw [← Array.length_toList, ← Array.length_toList]; exact hps.1.length_eq
  have hst_nd : sortedTriples.toList.Nodup := hps.1.nodup_iff.mpr hsw.2.1
  have hst_mem : ∀ t, t ∈ sortedTriples.toList ↔
      ∃ (b : ℕ) (hb : b < B) (r : ℕ) (hr : r < π),
        let x := (sortedParams T.toList)[r]'(by rw [length_sortedParams]; exact hr)
        let v := (T.toList.drop brInfo[b].maxLeafPos).take brInfo[b].depth
        PSym.param x ∈ v ∧ t = (b, v.idxOf (.param x), r) :=
    fun t => (hps.1.mem_iff).trans (htr_mem t)
  have hst_bound : ∀ t ∈ sortedTriples.toList, t.1 < B ∧ t.2.2 < π := by
    intro t ht; obtain ⟨b, hb, r, hr, _, rfl⟩ := (hst_mem t).mp ht; exact ⟨hb, hr⟩
  have hst_inj : ∀ t₁ ∈ sortedTriples.toList, ∀ t₂ ∈ sortedTriples.toList,
      t₁.1 = t₂.1 → t₁.2.2 = t₂.2.2 → t₁.2.1 = t₂.2.1 := by
    intro t₁ ht₁ t₂ ht₂ hb_eq hr_eq
    obtain ⟨b₁, hb₁, r₁, hr₁, _, rfl⟩ := (hst_mem t₁).mp ht₁
    obtain ⟨b₂, hb₂, r₂, hr₂, _, rfl⟩ := (hst_mem t₂).mp ht₂
    dsimp only at hb_eq hr_eq; subst hb_eq; subst hr_eq; rfl
  have hst_rel_inj : ∀ t₁ ∈ sortedTriples.toList, ∀ t₂ ∈ sortedTriples.toList,
      t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hb_eq hrel_eq
    obtain ⟨b₁, hb₁, r₁, hr₁, hmem₁, rfl⟩ := (hst_mem t₁).mp ht₁
    obtain ⟨b₂, hb₂, r₂, hr₂, hmem₂, rfl⟩ := (hst_mem t₂).mp ht₂
    dsimp only at hb_eq hrel_eq; subst hb_eq
    set v := (T.toList.drop brInfo[b₁].maxLeafPos).take brInfo[b₁].depth
    have hlt₁ := List.idxOf_lt_length_of_mem hmem₁
    have hlt₂ := List.idxOf_lt_length_of_mem hmem₂
    have hget₁ : v[v.idxOf (.param ((sortedParams T.toList)[r₁]'(by
        rw [length_sortedParams]; exact hr₁)))]'hlt₁ =
        .param ((sortedParams T.toList)[r₁]'(by rw [length_sortedParams]; exact hr₁)) :=
      List.getElem_idxOf hlt₁
    have hget₂ : v[v.idxOf (.param ((sortedParams T.toList)[r₂]'(by
        rw [length_sortedParams]; exact hr₂)))]'hlt₂ =
        .param ((sortedParams T.toList)[r₂]'(by rw [length_sortedParams]; exact hr₂)) :=
      List.getElem_idxOf hlt₂
    have hsym_eq : (sortedParams T.toList)[r₁]'(by rw [length_sortedParams]; exact hr₁) =
        (sortedParams T.toList)[r₂]'(by rw [length_sortedParams]; exact hr₂) := by
      have hopt := congrArg (fun k => v[k]?) hrel_eq
      rw [List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂, hget₁, hget₂] at hopt
      exact PSym.param.inj (Option.some.inj hopt)
    have hr_eq : r₁ = r₂ := (nodup_sortedParams T.toList).getElem_inj_iff.mp hsym_eq
    subst hr_eq; rfl
  have hst_pw : sortedTriples.toList.Pairwise
      (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1)) := by
    refine (hps.2.1.and hst_nd).imp_of_mem fun {a b} ha hb ⟨hle, hne⟩ => ?_
    rcases hle with hlt1 | ⟨heq1, hle2⟩
    · exact Or.inl hlt1
    · rcases hle2.eq_or_lt with heq2 | hlt2
      · exact absurd (hst_rel_inj a ha b hb heq1 heq2) hne
      · exact Or.inr ⟨heq1, hlt2⟩
  have hgrid := allocZeroGridLoopM_spec π B #[] (fun _ h => by simp at h)
  set initGrid := (allocZeroGridLoopM π B #[]).val
  have hfill := fillPFuncsLoopM_spec sortedTriples B π hst_bound hst_pw hst_inj
    sortedTriples.size 0 initGrid (arrReplicate B 0).val (Nat.zero_add _)
    (by simpa only [Array.size_empty, Nat.zero_add] using hgrid.1)
    (fun b hb => hgrid.2.1 b (by
      have hgs := hgrid.1
      simp only [Array.size_empty, Nat.zero_add] at hgs
      omega))
    (by simp only [val_arrReplicate, Array.size_replicate])
    (fun b hb => by rw [val_arrReplicate, getElem!_pos _ b (by simp [hb])]; simp)
    (fun b hb k hk => by simp at hk)
  -- Key theorem: for each `b < B`, the sorted triples for `b` enumerate `distinctParamsInOrder v_b`
  -- via their `rankInPiT` indices (avoiding any `Inhabited (Fin K)` requirement).
  have hforB_eq : ∀ (b : ℕ) (hb : b < B),
      let v := (T.toList.drop brInfo[b].maxLeafPos).take brInfo[b].depth
      let forB := sortedTriples.toList.filter (fun t => decide (t.1 = b))
      forB.map (fun t => t.2.2) = (distinctParamsInOrder v).map (rankInPiT T.toList) := by
    intro b hb
    set v := (T.toList.drop brInfo[b].maxLeafPos).take brInfo[b].depth
    set forB := sortedTriples.toList.filter (fun t => decide (t.1 = b))
    let fPos : ℕ → ℕ := fun r =>
      match (sortedParams T.toList)[r]? with
      | some x => firstPos v (.param x)
      | none => 0
    have hfPos_eq : ∀ (r : ℕ) (hr : r < π),
        fPos r = firstPos v (.param ((sortedParams T.toList)[r]'(by
          rw [length_sortedParams]; exact hr))) := by
      intro r hr
      have hr_len : r < (sortedParams T.toList).length := by rw [length_sortedParams]; exact hr
      simp only [fPos, List.getElem?_eq_getElem hr_len]
    have hforB_mem : ∀ t, t ∈ forB →
        ∃ (hr : t.2.2 < π),
          let x := (sortedParams T.toList)[t.2.2]'(by rw [length_sortedParams]; exact hr)
          PSym.param x ∈ v ∧ t = (b, v.idxOf (.param x), t.2.2) := by
      intro t ht
      rw [List.mem_filter] at ht
      obtain ⟨b', hb', r, hr, hmem, rfl⟩ := (hst_mem t).mp ht.1
      have hbb' : b' = b := of_decide_eq_true ht.2
      subst hbb'
      exact ⟨hr, hmem, rfl⟩
    have hmap_pw : (forB.map fun t => t.2.2).Pairwise (fun r₁ r₂ => fPos r₁ < fPos r₂) := by
      rw [List.pairwise_map]
      refine (hst_pw.filter _).imp_of_mem fun {t₁ t₂} ht₁ ht₂ hord => ?_
      obtain ⟨hr₁, _, heq₁⟩ := hforB_mem t₁ ht₁
      obtain ⟨hr₂, _, heq₂⟩ := hforB_mem t₂ ht₂
      have ht1_1 : t₁.1 = b := by rw [heq₁]
      have ht2_1 : t₂.1 = b := by rw [heq₂]
      have ht1_2 : t₁.2.1 = v.idxOf (.param ((sortedParams T.toList)[t₁.2.2]'(by
          rw [length_sortedParams]; exact hr₁))) := congrArg (fun p => p.2.1) heq₁
      have ht2_2 : t₂.2.1 = v.idxOf (.param ((sortedParams T.toList)[t₂.2.2]'(by
          rw [length_sortedParams]; exact hr₂))) := congrArg (fun p => p.2.1) heq₂
      have hlt : t₁.2.1 < t₂.2.1 := by rcases hord with h1 | ⟨_, h2⟩ <;> omega
      rw [hfPos_eq t₁.2.2 hr₁, hfPos_eq t₂.2.2 hr₂, firstPos_eq_idxOf_add_one,
        firstPos_eq_idxOf_add_one]
      omega
    have hdp_pw : ((distinctParamsInOrder v).map (rankInPiT T.toList)).Pairwise
        (fun r₁ r₂ => fPos r₁ < fPos r₂) := by
      rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hnd := nodup_distinctParamsInOrder v
      have hxi : PSym.param (distinctParamsInOrder v)[i] ∈ v :=
        mem_distinctParamsInOrder_iff.mp (List.getElem_mem hi)
      have hxj : PSym.param (distinctParamsInOrder v)[j] ∈ v :=
        mem_distinctParamsInOrder_iff.mp (List.getElem_mem hj)
      have hxi_sp : (distinctParamsInOrder v)[i] ∈ sortedParams T.toList := by
        rw [mem_sortedParams_iff, mem_paramChars_iff]
        exact List.mem_of_mem_drop (List.mem_of_mem_take hxi)
      have hxj_sp : (distinctParamsInOrder v)[j] ∈ sortedParams T.toList := by
        rw [mem_sortedParams_iff, mem_paramChars_iff]
        exact List.mem_of_mem_drop (List.mem_of_mem_take hxj)
      have hri : rankInPiT T.toList (distinctParamsInOrder v)[i] < π := by
        dsimp only [π]; rw [rankInPiT_eq, ← length_sortedParams]
        exact List.idxOf_lt_length_of_mem hxi_sp
      have hrj : rankInPiT T.toList (distinctParamsInOrder v)[j] < π := by
        dsimp only [π]; rw [rankInPiT_eq, ← length_sortedParams]
        exact List.idxOf_lt_length_of_mem hxj_sp
      have hgi : (sortedParams T.toList)[rankInPiT T.toList (distinctParamsInOrder v)[i]]'(by
          rw [length_sortedParams]; exact hri) = (distinctParamsInOrder v)[i] := by
        simp only [rankInPiT_eq]; exact List.getElem_idxOf _
      have hgj : (sortedParams T.toList)[rankInPiT T.toList (distinctParamsInOrder v)[j]]'(by
          rw [length_sortedParams]; exact hrj) = (distinctParamsInOrder v)[j] := by
        simp only [rankInPiT_eq]; exact List.getElem_idxOf _
      rw [hfPos_eq _ hri, hfPos_eq _ hrj, hgi, hgj,
        ← idxOf_distinctParamsInOrder_lt_iff_firstPos_lt hxi hxj,
        hnd.idxOf_getElem i hi, hnd.idxOf_getElem j hj]
      exact hij
    have hmem_iff : ∀ r, r ∈ forB.map (fun t => t.2.2) ↔
        r ∈ (distinctParamsInOrder v).map (rankInPiT T.toList) := by
      intro r
      simp only [List.mem_map, mem_distinctParamsInOrder_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨hr, hmem, _⟩ := hforB_mem t ht
        refine ⟨(sortedParams T.toList)[t.2.2]'(by rw [length_sortedParams]; exact hr), hmem, ?_⟩
        rw [rankInPiT_eq]
        exact (nodup_sortedParams T.toList).idxOf_getElem _ (by rw [length_sortedParams]; exact hr)
      · rintro ⟨x, hxv, rfl⟩
        have hxT : PSym.param x ∈ T.toList := List.mem_of_mem_drop (List.mem_of_mem_take hxv)
        have hx_sp : x ∈ sortedParams T.toList := by
          rw [mem_sortedParams_iff, mem_paramChars_iff]; exact hxT
        have hr_sp : rankInPiT T.toList x < (sortedParams T.toList).length := by
          rw [rankInPiT_eq]; exact List.idxOf_lt_length_of_mem hx_sp
        have hr : rankInPiT T.toList x < π := by rwa [length_sortedParams] at hr_sp
        have hget_x : (sortedParams T.toList)[rankInPiT T.toList x]'hr_sp = x := by
          simp only [rankInPiT_eq]; exact List.getElem_idxOf _
        refine ⟨(b, v.idxOf (.param x), rankInPiT T.toList x),
          List.mem_filter.mpr ⟨?_, decide_eq_true rfl⟩, rfl⟩
        exact (hst_mem _).mpr ⟨b, hb, rankInPiT T.toList x, hr,
          by simpa only [hget_x] using hxv, by dsimp only [v]; simp only [hget_x]⟩
    have hinj_fp : ∀ r₁ ∈ forB.map (fun t => t.2.2), ∀ r₂ ∈ forB.map (fun t => t.2.2),
        fPos r₁ = fPos r₂ → r₁ = r₂ := by
      intro r₁ hr₁_m r₂ hr₂_m hfp
      obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hr₁_m
      obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hr₂_m
      obtain ⟨hr₁, hmem₁, _⟩ := hforB_mem t₁ ht₁
      obtain ⟨hr₂, hmem₂, _⟩ := hforB_mem t₂ ht₂
      rw [hfPos_eq t₁.2.2 hr₁, hfPos_eq t₂.2.2 hr₂, firstPos_eq_idxOf_add_one,
        firstPos_eq_idxOf_add_one] at hfp
      have hidx : v.idxOf (.param ((sortedParams T.toList)[t₁.2.2]'(by
          rw [length_sortedParams]; exact hr₁))) =
          v.idxOf (.param ((sortedParams T.toList)[t₂.2.2]'(by
          rw [length_sortedParams]; exact hr₂))) := Nat.succ.inj hfp
      have hlt₁ := List.idxOf_lt_length_of_mem hmem₁
      have hlt₂ := List.idxOf_lt_length_of_mem hmem₂
      have hopt := congrArg (fun k => v[k]?) hidx
      rw [List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂,
        List.getElem_idxOf hlt₁, List.getElem_idxOf hlt₂] at hopt
      have hx_eq := PSym.param.inj (Option.some.inj hopt)
      exact (nodup_sortedParams T.toList).getElem_inj_iff.mp hx_eq
    exact eq_of_pairwise_map_lt_of_mem_iff fPos hmap_pw hdp_pw hmem_iff hinj_fp
  simp only [computePFuncsM, CostM.val_bind, CostM.cost_bind, CostM.val_pure, CostM.cost_pure]
  refine ⟨hfill.1, hfill.2.1, hfill.2.2.1, ?_, ?_⟩
  · intro b hb
    set v := (T.toList.drop brInfo[b].maxLeafPos).take brInfo[b].depth
    set forB := sortedTriples.toList.filter (fun t => decide (t.1 = b))
    have hmap := hforB_eq b hb
    have hlen_forB : forB.length = distinctParamCount v := by
      have h := congrArg List.length hmap
      simp only [List.length_map] at h
      exact h
    refine ⟨?_, ?_⟩
    · rw [hfill.2.2.2.1 b hb, hlen_forB]
    · intro x hxv
      have hx_dp : x ∈ distinctParamsInOrder v := mem_distinctParamsInOrder_iff.mpr hxv
      have hk_lt : (distinctParamsInOrder v).idxOf x < (distinctParamsInOrder v).length :=
        List.idxOf_lt_length_of_mem hx_dp
      have hk_forB : (distinctParamsInOrder v).idxOf x < forB.length := by
        rw [hlen_forB, ← length_distinctParamsInOrder]; exact hk_lt
      have hget_map := congrArg (fun l => l[(distinctParamsInOrder v).idxOf x]?) hmap
      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hk_forB),
        List.getElem_map, List.getElem?_eq_getElem (by rw [List.length_map]; exact hk_lt),
        List.getElem_map, List.getElem_idxOf hk_lt] at hget_map
      have hr_eq : (forB[(distinctParamsInOrder v).idxOf x]'hk_forB).2.2 =
          rankInPiT T.toList x := Option.some.inj hget_map
      have hpf_val := hfill.2.2.2.2.1 b hb ((distinctParamsInOrder v).idxOf x) hk_forB
      rw [hr_eq] at hpf_val
      refine ⟨hpf_val, ?_⟩
      obtain ⟨hcard, hpfs⟩ := pFuncToSpe_param hxv
      refine ⟨hpf_val ▸ hcard, ?_⟩
      rw [hpfs, nthParam_fin, nthParam_fin]
      congr 1; exact Fin.ext hpf_val.symm
  · have hpi_le_n : π ≤ n := by
      have hcard : (paramChars T.toList).card ≤ T.toList.toFinset.card := by
        rw [← Finset.card_image_of_injective (paramChars T.toList)
          (f := (PSym.param : Fin K → PSym (Fin K) (Fin U))) (fun _ _ h => PSym.param.inj h)]
        exact Finset.card_le_card fun s hs => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
          exact List.mem_toFinset.mpr (mem_paramChars_iff.mp hx)
      exact le_trans hcard (le_trans (List.toFinset_card_le _) (le_of_eq Array.length_toList))
    have hc_bk : (bucketBranchNodesM brInfo n).cost ≤ 2 * B + n + 2 := hbk.2.2
    have hc_lp : (arrReplicate π n).cost = π + 1 := rfl
    have hc_sw : (sweepFPosLoopM T paramRanks brInfo buckets π n (arrReplicate π n).val #[]).cost ≤
        5 * n + B * (2 * π + 2) + 1 := by
      have := hsw.2.2.2; rwa [hsum_bk] at this
    have hc_ps : (pairSortM triples (fun t => t.1) (fun t => t.2.1) (B + 1) (n + 1)).cost ≤
        10 * triples.size + 4 * (B + 1) + 4 * (n + 1) + 10 := hps.2.2
    have hc_gr : (allocZeroGridLoopM π B #[]).cost ≤ B * (π + 2) + 1 := hgrid.2.2
    have hc_cnt : (arrReplicate B 0).cost = B + 1 := rfl
    have hc_fl : (fillPFuncsLoopM sortedTriples 0 sortedTriples.size initGrid
        (arrReplicate B 0).val).cost ≤ 5 * triples.size + 1 := by
      have := hfill.2.2.2.2.2; omega
    have hstep := Nat.add_le_add hc_bk (Nat.add_le_add (le_of_eq hc_lp)
      (Nat.add_le_add hc_sw (Nat.add_le_add hc_ps
        (Nat.add_le_add hc_gr (Nat.add_le_add (le_of_eq hc_cnt)
          (Nat.add_le_add hc_fl (le_refl 0)))))))
    have hmul1 : B * (2 * π + 2) = 2 * (B * π) + 2 * B := by ring
    have hmul2 : B * (π + 2) = B * π + 2 * B := by ring
    exact le_trans hstep (by omega)

end Stage4And5Lemma7

end Papers.arxiv_2012_10092
