module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDiagramProj
public import Papers.arxiv_2007_08123.ChewHull
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Maximal-Chain Scan & Lemma 7 (`lem_linmax`, `main.tex:183-186`)

Implements the linear-time stack algorithm extracting the maximal points of an `x`-sorted sequence
of `(orig, rank)` pairs, combines it with Chew's randomized incremental hull (`chewMaxDualTriM`)
and the linear-time projective Kirkpatrick DAG (`buildMaxRigidFromTriM`), and proves **Lemma 7**
(`lem_linmax`, `main.tex:183-186`): expected `O(m)` construction time and deterministic `O(log m)`
worst-case query time maximizing `rankProduct` over any rigid subset `S`.

## Main definitions
* `maximalPairPopM`, `maximalPairScanAuxM`, `listToArraysLoopM`, `maximalPairScanM`: linear-time
  maximal point stack extraction producing parallel `(R, orig)` arrays.
* `buildMaxRigidRandM`: randomized `O(m)`-expected-time builder for `MaxRigidStruct`.

## Main results
* `maximalPairScanM_spec`: exact correctness (`IsMaximalChain R.toList`, domination of all input
  pairs) and deterministic `≤ 4 * pairs.length` tick bound.
* `buildMaxRigidRandM_spec`: expected `O(pairs.length)` build ticks and unconditional `O(log m)`
  worst-case query correctness for every permutation `π`.
* `lem_linmax`: **Lemma 7** (`main.tex:183-186`).
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Linear-time stack scan for maximal points -/

/-- Pop all stack entries dominated in `y` by the incoming pair `pr` (which has strictly larger `x`
than everything on the stack), then push `pr`. -/
noncomputable def maximalPairPopM (pr : Point2D × Point2D) :
    List (Point2D × Point2D) → TimeM ℕ (List (Point2D × Point2D))
  | [] => do
    TimeM.tick 1
    pure [pr]
  | top :: rest => do
    TimeM.tick 1
    if top.2.2 ≤ pr.2.2 then
      maximalPairPopM pr rest
    else
      pure (pr :: top :: rest)

/-- Left-to-right stack scan over strictly `x`-increasing pairs, maintaining the maximal chain in
reverse `x`-order on the stack. -/
noncomputable def maximalPairScanAuxM :
    List (Point2D × Point2D) → List (Point2D × Point2D) → TimeM ℕ (List (Point2D × Point2D))
  | [], stk => pure stk
  | pr :: rest, stk => do
    let stk' ← maximalPairPopM pr stk
    maximalPairScanAuxM rest stk'

/-- Reverse a list into parallel `(R, orig)` arrays in linear time (`1` tick per element). -/
def listToArraysLoopM :
    List (Point2D × Point2D) → Array Point2D → Array Point2D →
    TimeM ℕ (Array Point2D × Array Point2D)
  | [], rAcc, oAcc => pure (rAcc, oAcc)
  | (p, r) :: rest, rAcc, oAcc => do
    TimeM.tick 1
    listToArraysLoopM rest (rAcc.push r) (oAcc.push p)

/-- Timed list reversal charging `1` tick per element. -/
def reverseListAuxM {α : Type*} : List α → List α → TimeM ℕ (List α)
  | [], acc => pure acc
  | x :: xs, acc => do
    TimeM.tick 1
    reverseListAuxM xs (x :: acc)

/-- Extract the maximal chain `(R, orig)` from a strictly `x`-sorted list of `(orig, rank)` pairs
in deterministic `O(pairs.length)` ticks. -/
noncomputable def maximalPairScanM (pairs : List (Point2D × Point2D)) :
    TimeM ℕ (Array Point2D × Array Point2D) := do
  let stk ← maximalPairScanAuxM pairs []
  let ordered ← reverseListAuxM stk []
  listToArraysLoopM ordered #[] #[]

private theorem maximalPairPopM_spec (pr : Point2D × Point2D) :
    ∀ stk : List (Point2D × Point2D),
      stk.Pairwise (fun u v ↦ v.2.1 < u.2.1 ∧ u.2.2 < v.2.2) →
      (∀ u ∈ stk, u.2.1 < pr.2.1) →
      let res := maximalPairPopM pr stk
      res.time + res.ret.length ≤ stk.length + 2 ∧
      res.ret ≠ [] ∧
      res.ret.Pairwise (fun u v ↦ v.2.1 < u.2.1 ∧ u.2.2 < v.2.2) ∧
      (∀ u ∈ res.ret, u = pr ∨ u ∈ stk) ∧
      pr ∈ res.ret ∧
      (∀ u ∈ stk, ∃ v ∈ res.ret, u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2) := by
  intro stk; induction stk with
  | nil =>
    intro _ _
    simp only [maximalPairPopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, TimeM.time_pure,
      TimeM.ret_pure, add_zero, List.length_singleton, List.length_nil]
    exact ⟨by omega, List.cons_ne_nil _ _, List.pairwise_singleton _ _,
      fun u hu ↦ Or.inl (List.mem_singleton.mp hu), List.mem_singleton_self _,
      fun _ h ↦ nomatch h⟩
  | cons top rest ih =>
    intro hpw hlt
    have hpw_cons := List.pairwise_cons.mp hpw
    have hlt_top : top.2.1 < pr.2.1 := hlt top List.mem_cons_self
    have hlt_rest : ∀ u ∈ rest, u.2.1 < pr.2.1 := fun u hu ↦ hlt u (List.mem_cons_of_mem _ hu)
    simp only [maximalPairPopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    by_cases hdom : top.2.2 ≤ pr.2.2
    · simp only [hdom, ↓reduceIte]
      have hrec := ih hpw_cons.2 hlt_rest
      refine ⟨by have := hrec.1; simp only [List.length_cons]; omega,
        hrec.2.1, hrec.2.2.1, fun u hu ↦ ?_, hrec.2.2.2.2.1, fun u hu ↦ ?_⟩
      · rcases hrec.2.2.2.1 u hu with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hrest)
      · rcases List.mem_cons.mp hu with rfl | hrest
        · exact ⟨pr, hrec.2.2.2.2.1, hlt_top.le, hdom⟩
        · exact hrec.2.2.2.2.2 u hrest
    · simp only [hdom, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure, add_zero]
      have hgt : pr.2.2 < top.2.2 := lt_of_not_ge hdom
      refine ⟨by simp only [List.length_cons]; omega, List.cons_ne_nil _ _, ?_, ?_,
        List.mem_cons_self, fun u hu ↦ ⟨u, List.mem_cons_of_mem _ hu, le_rfl, le_rfl⟩⟩
      · refine List.pairwise_cons.mpr ⟨fun u hu ↦ ?_, hpw⟩
        rcases List.mem_cons.mp hu with rfl | hrest
        · exact ⟨hlt_top, hgt⟩
        · have h1 := hpw_cons.1 u hrest
          exact ⟨lt_trans h1.1 hlt_top, lt_trans hgt h1.2⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr hrest

private theorem maximalPairScanAuxM_spec :
    ∀ (rem stk : List (Point2D × Point2D)),
      rem.Pairwise (fun u v ↦ u.2.1 < v.2.1) →
      stk.Pairwise (fun u v ↦ v.2.1 < u.2.1 ∧ u.2.2 < v.2.2) →
      (∀ u ∈ stk, ∀ v ∈ rem, u.2.1 < v.2.1) →
      let res := maximalPairScanAuxM rem stk
      res.time + res.ret.length ≤ stk.length + 2 * rem.length ∧
      res.ret.Pairwise (fun u v ↦ v.2.1 < u.2.1 ∧ u.2.2 < v.2.2) ∧
      (∀ u ∈ res.ret, u ∈ stk ∨ u ∈ rem) ∧
      (∀ u ∈ stk, ∃ v ∈ res.ret, u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2) ∧
      (∀ u ∈ rem, ∃ v ∈ res.ret, u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2) := by
  intro rem; induction rem with
  | nil =>
    intro stk _ hstk _
    simp only [maximalPairScanAuxM, TimeM.time_pure, TimeM.ret_pure, List.length_nil, mul_zero,
      add_zero, zero_add, List.not_mem_nil, or_false, false_implies, implies_true, and_true]
    exact ⟨le_rfl, hstk, fun _ h ↦ h, fun u hu ↦ ⟨u, hu, le_rfl, le_rfl⟩⟩
  | cons pr rest ih =>
    intro stk hrem hstk hsep
    have hrem_cons := List.pairwise_cons.mp hrem
    have hpop := maximalPairPopM_spec pr stk hstk (fun u hu ↦ hsep u hu pr List.mem_cons_self)
    dsimp only at hpop
    obtain ⟨stk1, hstk1_eq⟩ : ∃ x, (maximalPairPopM pr stk).ret = x := ⟨_, rfl⟩
    rw [hstk1_eq] at hpop
    have hsep1 : ∀ u ∈ stk1, ∀ v ∈ rest, u.2.1 < v.2.1 := fun u hu v hv ↦ by
      rcases hpop.2.2.2.1 u hu with rfl | hustk
      · exact hrem_cons.1 v hv
      · exact hsep u hustk v (List.mem_cons_of_mem _ hv)
    have hrec := ih stk1 hrem_cons.2 hpop.2.2.1 hsep1
    dsimp only at hrec
    unfold maximalPairScanAuxM
    dsimp only
    rw [TimeM.time_bind, TimeM.ret_bind, hstk1_eq]
    refine ⟨?_, hrec.2.1, ?_, ?_, ?_⟩
    · have h1 := hpop.1; have h2 := hrec.1; simp only [List.length_cons]; omega
    · intro u hu
      rcases hrec.2.2.1 u hu with h1 | h2
      · rcases hpop.2.2.2.1 u h1 with rfl | h3
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h3
      · exact Or.inr (List.mem_cons_of_mem _ h2)
    · intro u hu
      obtain ⟨v1, hv1, hx1, hy1⟩ := hpop.2.2.2.2.2 u hu
      obtain ⟨v2, hv2, hx2, hy2⟩ := hrec.2.2.2.1 v1 hv1
      exact ⟨v2, hv2, le_trans hx1 hx2, le_trans hy1 hy2⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hrest
      · exact hrec.2.2.2.1 u hpop.2.2.2.2.1
      · exact hrec.2.2.2.2 u hrest

private theorem reverseListAuxM_spec {α : Type*} :
    ∀ (l acc : List α),
      (reverseListAuxM l acc).time = l.length ∧
      (reverseListAuxM l acc).ret = l.reverse ++ acc := by
  intro l; induction l with
  | nil => intro acc; simp [reverseListAuxM, TimeM.time_pure, TimeM.ret_pure]
  | cons x xs ih =>
    intro acc
    have hrec := ih (x :: acc)
    simp only [reverseListAuxM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
      List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ⟨by rw [hrec.1]; omega, hrec.2⟩

private theorem listToArraysLoopM_spec :
    ∀ (l : List (Point2D × Point2D)) (rAcc oAcc : Array Point2D),
      (listToArraysLoopM l rAcc oAcc).time = l.length ∧
      (listToArraysLoopM l rAcc oAcc).ret.1.toList = rAcc.toList ++ l.map Prod.snd ∧
      (listToArraysLoopM l rAcc oAcc).ret.2.toList = oAcc.toList ++ l.map Prod.fst := by
  intro l; induction l with
  | nil => intro rAcc oAcc; simp [listToArraysLoopM, TimeM.time_pure, TimeM.ret_pure]
  | cons pr rest ih =>
    intro rAcc oAcc
    have hrec := ih (rAcc.push pr.2) (oAcc.push pr.1)
    simp only [listToArraysLoopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
      List.length_cons, List.map_cons]
    refine ⟨by rw [hrec.1]; omega, ?_, ?_⟩
    · rw [hrec.2.1, Array.toList_push, List.append_assoc, List.singleton_append]
    · rw [hrec.2.2, Array.toList_push, List.append_assoc, List.singleton_append]

/-- **Complete specification of `maximalPairScanM`**:
Given a nonempty strictly `x`-sorted list `pairs` of `(orig, rank)` pairs, `maximalPairScanM pairs`
runs in `≤ 4 * pairs.length` ticks and returns parallel arrays `(R, orig)` with:
1. `0 < R.size`, `R.size ≤ pairs.length`, `orig.size = R.size`,
2. `IsMaximalChain R.toList`,
3. every `(orig[i]!, R[i]!) ∈ pairs`, and
4. every `pr ∈ pairs` is dominated by some `R[i]!` (`pr.2.1 ≤ R[i]!.1 ∧ pr.2.2 ≤ R[i]!.2`). -/
theorem maximalPairScanM_spec {pairs : List (Point2D × Point2D)} (hne : pairs ≠ [])
    (hpw : pairs.Pairwise (fun u v ↦ u.2.1 < v.2.1)) :
    let res := maximalPairScanM pairs
    let R := res.ret.1
    let orig := res.ret.2
    res.time ≤ 4 * pairs.length ∧
    0 < R.size ∧
    R.size ≤ pairs.length ∧
    orig.size = R.size ∧
    IsMaximalChain R.toList ∧
    (∀ i < R.size, (orig[i]!, R[i]!) ∈ pairs) ∧
    (∀ pr ∈ pairs, ∃ i < R.size, pr.2.1 ≤ R[i]!.1 ∧ pr.2.2 ≤ R[i]!.2) := by
  have haux := maximalPairScanAuxM_spec pairs [] hpw List.Pairwise.nil (by simp)
  dsimp only at haux
  obtain ⟨stk, hstk_eq⟩ : ∃ x, (maximalPairScanAuxM pairs []).ret = x := ⟨_, rfl⟩
  rw [hstk_eq] at haux
  have hrev := reverseListAuxM_spec stk []
  simp only [List.append_nil] at hrev
  have harr := listToArraysLoopM_spec stk.reverse #[] #[]
  simp only [List.nil_append, List.length_reverse] at harr
  obtain ⟨R, orig, hRO_eq⟩ : ∃ a b, (listToArraysLoopM stk.reverse #[] #[]).ret = (a, b) :=
    ⟨_, _, rfl⟩
  rw [hRO_eq] at harr
  dsimp only at harr ⊢
  unfold maximalPairScanM
  rw [TimeM.time_bind, TimeM.ret_bind, hstk_eq, TimeM.time_bind, TimeM.ret_bind, hrev.2, hRO_eq]
  dsimp only
  have hR_toList : R.toList = stk.reverse.map Prod.snd := harr.2.1
  have hO_toList : orig.toList = stk.reverse.map Prod.fst := harr.2.2
  have hR_sz : R.size = stk.length := by
    have := congrArg List.length hR_toList
    simp only [Array.length_toList, List.length_map, List.length_reverse] at this
    exact this
  have hO_sz : orig.size = stk.length := by
    have := congrArg List.length hO_toList
    simp only [Array.length_toList, List.length_map, List.length_reverse] at this
    exact this
  have hstk_len_le : stk.length ≤ pairs.length := by
    have hsub : ∀ u ∈ stk, u ∈ pairs := fun u hu ↦ (haux.2.2.1 u hu).resolve_left (by simp)
    have hnd : stk.Nodup := haux.2.1.imp (fun {u v} h heq ↦ by rw [heq] at h; exact lt_irrefl _ h.1)
    have hcard : stk.toFinset.card ≤ pairs.toFinset.card :=
      Finset.card_le_card (fun u hu ↦ List.mem_toFinset.mpr (hsub u (List.mem_toFinset.mp hu)))
    rw [List.toFinset_card_of_nodup hnd] at hcard
    exact le_trans hcard (List.toFinset_card_le pairs)
  have hstk_ne : 0 < stk.length := by
    obtain ⟨pr0, hpr0⟩ := List.exists_mem_of_ne_nil pairs hne
    obtain ⟨v, hv, _, _⟩ := haux.2.2.2.2 pr0 hpr0
    exact List.length_pos_of_mem hv
  have hpw_rev : stk.reverse.Pairwise (fun u v ↦ u.2.1 < v.2.1 ∧ v.2.2 < u.2.2) := by
    rw [List.pairwise_reverse]
    exact haux.2.1
  refine ⟨?_, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have h1 := haux.1; have h2 := hrev.1; have h3 := harr.1; simp only [List.length_nil] at h1
    omega
  · intro i j hi hj hij
    have hi' : i < stk.reverse.length := by rw [hR_toList, List.length_map] at hi; exact hi
    have hj' : j < stk.reverse.length := by rw [hR_toList, List.length_map] at hj; exact hj
    have hget : ∀ k (hk : k < stk.reverse.length),
        R.toList[k]'(by rw [hR_toList, List.length_map]; exact hk) = (stk.reverse[k]).2 := by
      intro k hk
      simp only [hR_toList, List.getElem_map]
    rw [hget i hi', hget j hj']
    exact List.pairwise_iff_getElem.mp hpw_rev i j hi' hj' hij
  · intro i hi
    have hi' : i < stk.reverse.length := by rw [List.length_reverse]; omega
    have hRi : R[i]! = (stk.reverse[i]).2 := by
      rw [getElem!_pos R i hi]
      change R.toList[i]'(by simpa using hi) = _
      simp only [hR_toList, List.getElem_map]
    have hOi : orig[i]! = (stk.reverse[i]).1 := by
      rw [getElem!_pos orig i (by omega)]
      change orig.toList[i]'(by simp; omega) = _
      simp only [hO_toList, List.getElem_map]
    rw [hRi, hOi]
    have hmem : stk.reverse[i] ∈ stk := List.mem_reverse.mp (List.getElem_mem hi')
    exact (haux.2.2.1 _ hmem).resolve_left (by simp)
  · intro pr hpr
    obtain ⟨v, hv, hx, hy⟩ := haux.2.2.2.2 pr hpr
    obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hv)
    have hiR : i < R.size := by rw [List.length_reverse] at hi; omega
    refine ⟨i, hiR, ?_⟩
    have hRi : R[i]! = v.2 := by
      rw [getElem!_pos R i hiR]
      change R.toList[i]'(by simpa using hiR) = _
      simp only [hR_toList, List.getElem_map, hvi]
    rw [hRi]; exact ⟨hx, hy⟩

/-! ### Section 2: Randomized `O(m)` builder & Lemma 7 (`lem_linmax`) -/

/-- Build `MaxRigidStruct` from an `x`-sorted list of `(orig, rank)` pairs using a permutation `π`
of the extracted maximal chain: runs `maximalPairScanM`, then `chewMaxDualTriM`, then
`buildMaxRigidFromTriM`. -/
noncomputable def buildMaxRigidRandM (pairs : List (Point2D × Point2D))
    (π : Equiv.Perm (Fin (maximalPairScanM pairs).ret.1.size)) : TimeM ℕ MaxRigidStruct := do
  let (R, orig) ← maximalPairScanM pairs
  let tris ←
    if h : R.size = (maximalPairScanM pairs).ret.1.size then
      chewMaxDualTriM R (h ▸ π)
    else
      pure #[]
  buildMaxRigidFromTriM R orig tris

/-- **Specification of `buildMaxRigidRandM`**:
1. Over a uniform random permutation `π : Equiv.Perm (Fin k)` where
   `k = (maximalPairScanM pairs).ret.1.size ≤ pairs.length`, the exact sum of build ticks satisfies
   `≤ (50200 * pairs.length + 50100) * k!`.
2. For EVERY permutation `π` and every `(a, b)` dominating all pairs from below,
   `queryMaxRigidM ds a b` takes deterministic `≤ 350 * Nat.log 2 pairs.length + 1500` ticks and
   returns an original point maximizing `shiftedProduct a b` over all `pairs`. -/
theorem buildMaxRigidRandM_spec {pairs : List (Point2D × Point2D)} (hne : pairs ≠ [])
    (hpw : pairs.Pairwise (fun u v ↦ u.2.1 < v.2.1)) :
    let k := (maximalPairScanM pairs).ret.1.size
    (∑ π : Equiv.Perm (Fin k), (buildMaxRigidRandM pairs π).time) ≤
      (50200 * pairs.length + 50100) * Fintype.card (Equiv.Perm (Fin k)) ∧
    ∀ (π : Equiv.Perm (Fin k)),
      let ds := (buildMaxRigidRandM pairs π).ret
      ∀ a b : ℝ, (∀ pr ∈ pairs, a ≤ pr.2.1 ∧ b ≤ pr.2.2) →
        let pStar := (queryMaxRigidM ds a b).ret
        (queryMaxRigidM ds a b).time ≤ 350 * Nat.log 2 pairs.length + 1500 ∧
        ∃ rStar : Point2D, (pStar, rStar) ∈ pairs ∧
          ∀ pr ∈ pairs, shiftedProduct a b pr.2 ≤ shiftedProduct a b rStar := by
  have hscan := maximalPairScanM_spec hne hpw
  dsimp only at hscan
  set R := (maximalPairScanM pairs).ret.1 with hR_def
  set orig := (maximalPairScanM pairs).ret.2 with hO_def
  have hunfold : ∀ π : Equiv.Perm (Fin R.size),
      (buildMaxRigidRandM pairs π).time =
        (maximalPairScanM pairs).time + (chewMaxDualTriM R π).time +
          (buildMaxRigidFromTriM R orig (chewMaxDualTriM R π).ret).time ∧
      (buildMaxRigidRandM pairs π).ret =
        (buildMaxRigidFromTriM R orig (chewMaxDualTriM R π).ret).ret := fun π ↦ by
    dsimp only [R, orig]
    simp only [buildMaxRigidRandM, TimeM.time_bind, TimeM.ret_bind, ↓reduceDIte]
    exact ⟨by omega, trivial⟩
  have hper_hull : ∀ π : Equiv.Perm (Fin R.size), 3 ≤ R.size →
      IsPerturbedLowerHull R (chewMaxDualTriM R π).ret := fun π h3 ↦
    (chewMaxDualTriM_spec hscan.2.2.2.2.1 h3).1 π
  have hchew_avg : (∑ π : Equiv.Perm (Fin R.size), (chewMaxDualTriM R π).time) ≤
      (120 * R.size + 30) * Fintype.card (Equiv.Perm (Fin R.size)) := by
    by_cases h3 : 3 ≤ R.size
    · exact (chewMaxDualTriM_spec hscan.2.2.2.2.1 h3).2
    · have h0 : ∀ π : Equiv.Perm (Fin R.size), (chewMaxDualTriM R π).time = 0 :=
        fun π ↦ chewMaxDualTriM_time_of_lt h3 π
      simp [h0]
  have hproj_each : ∀ π : Equiv.Perm (Fin R.size),
      (buildMaxRigidFromTriM R orig (chewMaxDualTriM R π).ret).time ≤
        50000 * R.size + 50000 ∧
      ∀ a b : ℝ, (∀ m < R.size, a ≤ R[m]!.1 ∧ b ≤ R[m]!.2) →
        (queryMaxRigidM (buildMaxRigidFromTriM R orig (chewMaxDualTriM R π).ret).ret a b).time ≤
          350 * Nat.log 2 R.size + 1500 ∧
        ∃ iStar < R.size,
          (queryMaxRigidM (buildMaxRigidFromTriM R orig (chewMaxDualTriM R π).ret).ret a b).ret =
            orig[iStar]! ∧
          ∀ m < R.size, shiftedProduct a b R[m]! ≤ shiftedProduct a b R[iStar]! := fun π ↦
    buildMaxRigidFromTriM_spec hscan.2.1 hscan.2.2.2.1 hscan.2.2.2.2.1 (hper_hull π)
  constructor
  · calc ∑ π : Equiv.Perm (Fin R.size), (buildMaxRigidRandM pairs π).time
        = ∑ π : Equiv.Perm (Fin R.size),
            ((maximalPairScanM pairs).time + (chewMaxDualTriM R π).time +
              (buildMaxRigidFromTriM R orig (chewMaxDualTriM R π).ret).time) :=
          Finset.sum_congr rfl fun π _ ↦ (hunfold π).1
      _ ≤ ∑ π : Equiv.Perm (Fin R.size),
            (4 * pairs.length + (chewMaxDualTriM R π).time + (50000 * R.size + 50000)) :=
          Finset.sum_le_sum fun π _ ↦ by
            have h1 := hscan.1; have h2 := (hproj_each π).1; omega
      _ = (4 * pairs.length + (50000 * R.size + 50000)) *
            Fintype.card (Equiv.Perm (Fin R.size)) +
            ∑ π : Equiv.Perm (Fin R.size), (chewMaxDualTriM R π).time := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
          ring
      _ ≤ (4 * pairs.length + (50000 * R.size + 50000)) *
            Fintype.card (Equiv.Perm (Fin R.size)) +
            (120 * R.size + 30) * Fintype.card (Equiv.Perm (Fin R.size)) :=
          Nat.add_le_add_left hchew_avg _
      _ ≤ (50200 * pairs.length + 50100) * Fintype.card (Equiv.Perm (Fin R.size)) := by
          have hle := hscan.2.2.1
          have hcoef : 4 * pairs.length + (50000 * R.size + 50000) + (120 * R.size + 30) ≤
              50200 * pairs.length + 50100 := by omega
          calc _ = (4 * pairs.length + (50000 * R.size + 50000) + (120 * R.size + 30)) *
                  Fintype.card (Equiv.Perm (Fin R.size)) := by ring
            _ ≤ (50200 * pairs.length + 50100) * Fintype.card (Equiv.Perm (Fin R.size)) :=
                Nat.mul_le_mul_right _ hcoef
  · intro π
    dsimp only
    intro a b hbd
    rw [(hunfold π).2]
    have hq := (hproj_each π).2 a b (fun m hm ↦ hbd _ (hscan.2.2.2.2.2.1 m hm))
    have hlog : Nat.log 2 R.size ≤ Nat.log 2 pairs.length := Nat.log_mono_right hscan.2.2.1
    obtain ⟨iStar, hiStar, hret_eq, hmax_R⟩ := hq.2
    refine ⟨by have hq1 := hq.1; omega, R[iStar]!,
      by rw [hret_eq]; exact hscan.2.2.2.2.2.1 iStar hiStar, fun pr hpr ↦ ?_⟩
    obtain ⟨j, hj, hxj, hyj⟩ := hscan.2.2.2.2.2.2 pr hpr
    have hdom_prod : shiftedProduct a b pr.2 ≤ shiftedProduct a b R[j]! := by
      have hpr_bd := hbd pr hpr
      simp only [shiftedProduct_eq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    exact le_trans hdom_prod (hmax_R j hj)

/-- **Lemma 7 (`lem:linmax`, `main.tex:183-186`)**:
Let `S ⊆ P` be a nonempty subset of size `m = S.card` given in strictly `x`-sorted order `xs`.
Then in randomized expected time `O(m)` (exact expectation `≤ 50200 * m + 50100` ticks over a
uniform random permutation `π` of the maximal chain of `S`) we build `MaxRigidStruct` `ds` such
that, for EVERY permutation `π` and throughout ANY update sequence `ops` for which `S` is rigid,
querying `ds` with the rank offsets `(a, b)` takes deterministic `O(log m)` worst-case time
(`≤ 350 * Nat.log 2 m + 1500` ticks) and returns an element `pStar ∈ S` maximizing the updated
product of ranks `rankProduct (applyUpdates P ops)` over all `q ∈ S`. -/
theorem lem_linmax {P S : Finset Point2D} (hSP : S ⊆ P) (hSne : S.Nonempty)
    (xs : List Point2D) (hxs_set : ∀ p, p ∈ xs ↔ p ∈ S)
    (hxs_sort : xs.Pairwise (fun u v ↦ u.1 < v.1)) :
    let pairs := xs.map (fun p ↦ (p, rankPair P p))
    let k := (maximalPairScanM pairs).ret.1.size
    (∑ π : Equiv.Perm (Fin k), (buildMaxRigidRandM pairs π).time) ≤
      (50200 * S.card + 50100) * Fintype.card (Equiv.Perm (Fin k)) ∧
    ∀ (π : Equiv.Perm (Fin k)),
      let ds := (buildMaxRigidRandM pairs π).ret
      ∀ (ops : List UpdateOp), IsRigidSeq S ops →
        let P' := applyUpdates P ops
        S ⊆ P' ∧
        ∃ a b : ℝ,
          (queryMaxRigidM ds a b).time ≤ 350 * Nat.log 2 S.card + 1500 ∧
          (queryMaxRigidM ds a b).ret ∈ S ∧
          ∀ q ∈ S, rankProduct P' q ≤ rankProduct P' (queryMaxRigidM ds a b).ret := by
  dsimp only
  have hnd : xs.Nodup := hxs_sort.imp (fun {u v} h heq ↦ by rw [heq] at h; exact lt_irrefl _ h)
  have hlen : xs.length = S.card := by
    classical
    have hto : xs.toFinset = S := by ext p; simp [hxs_set]
    rw [← hto, List.toFinset_card_of_nodup hnd]
  have hne : xs.map (fun p ↦ (p, rankPair P p)) ≠ [] := by
    obtain ⟨p, hp⟩ := hSne
    intro hnil
    have hxs_nil : xs = [] := List.map_eq_nil_iff.mp hnil
    have := (hxs_set p).mpr hp
    simp [hxs_nil] at this
  have hpw : (xs.map (fun p ↦ (p, rankPair P p))).Pairwise (fun u v ↦ u.2.1 < v.2.1) := by
    rw [List.pairwise_map]
    refine hxs_sort.imp_of_mem fun {u v} _ hv huv ↦ ?_
    exact rankPair_fst_lt_of_fst_lt (hSP ((hxs_set v).mp hv)) huv
  have hspec := buildMaxRigidRandM_spec hne hpw
  dsimp only at hspec
  simp only [List.length_map, hlen] at hspec
  refine ⟨hspec.1, fun π ops hrig ↦ ?_⟩
  obtain ⟨hsubP', a, b, hlt_ab, hprod_eq⟩ := rigidSeq_rank_shift hSP hrig
  refine ⟨hsubP', a, b, ?_⟩
  have hq := hspec.2 π a b (fun pr hpr ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr
    have hpS := (hxs_set p).mp hp
    exact ⟨(hlt_ab p hpS).1.le, (hlt_ab p hpS).2.le⟩)
  obtain ⟨rStar, hr_mem, hr_max⟩ := hq.2
  obtain ⟨p0, hp0, hpair_eq⟩ := List.mem_map.mp hr_mem
  simp only [Prod.mk.injEq] at hpair_eq
  rcases hpair_eq with ⟨hp0_eq, hr0_eq⟩
  have hpStar_mem : (queryMaxRigidM
      (buildMaxRigidRandM (xs.map (fun p ↦ (p, rankPair P p))) π).ret a b).ret ∈ S :=
    hp0_eq ▸ (hxs_set p0).mp hp0
  refine ⟨hq.1, hpStar_mem, fun q hqS ↦ ?_⟩
  have hle_real : (rankProduct (applyUpdates P ops) q : ℝ) ≤
      (rankProduct (applyUpdates P ops)
        (queryMaxRigidM
          (buildMaxRigidRandM (xs.map (fun p ↦ (p, rankPair P p))) π).ret a b).ret : ℝ) := by
    rw [hprod_eq _ hpStar_mem, hprod_eq q hqS, ← hp0_eq, hr0_eq]
    exact hr_max (q, rankPair P q) (List.mem_map.mpr ⟨q, (hxs_set q).mpr hqS, rfl⟩)
  exact_mod_cast hle_real

end

end Papers.arxiv_2007_08123
