module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxHullDCMerge
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chan's (2003) Deterministic `O(k log k)` 3D Lower Convex Hull

Assembles Chan's (2003) deterministic divide-and-conquer 3D lower convex hull algorithm
(`buildMaxHullDCM`) on any maximal chain `R : Array Point2D` (`3 ≤ R.size`) from the kinetic
2D lower-hull movie merge engine (`MaxHullDCMerge.lean`):

1. `mergeMoviesM`: merges two exact kinetic movies on `[lo, mid)` and `[mid, hi)` in deterministic
   `≤ 14 * (hi - lo)` ticks via `initChainLinksAuxM`, `findInitBridgeLoopM`, `takeUntilM`,
   `dropUntilM`, `appendListM`, `mergeMoviesLoopM`, and `reverseListAccM`.
2. `chanRecAuxM`: top-down binary divide-and-conquer over `[lo, hi)` in deterministic
   `≤ 14 * (hi - lo) * depth` ticks.
3. `movieToTrisLoopM` and `buildMaxHullDCM`: converts the chronological event movie into a
   CCW-oriented `IsPerturbedLowerHull R tris` array in deterministic `O(R.size * log R.size)` ticks
   (`≤ 19 * R.size * (Nat.log 2 R.size + 1)` ticks).

## Main definitions
* `mergeMoviesM`, `chanRecAuxM`, `mkNoneArrLoopM`, `movieToTrisLoopM`, `buildMaxHullDCM`

## Main results
* `mergeMoviesM_spec`, `chanRecAuxM_spec`, `buildMaxHullDCM_spec`
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Single-level movie merge (`mergeMoviesM`) -/

/-- Merge two exact kinetic lower-hull movies `(initL, mL)` on `[lo, mid)` and `(initR, mR)` on
`[mid, hi)` into an exact kinetic movie `(initU, movie)` on `[lo, hi)`, reusing the shared
`(prev, next)` linked-list arrays outside `[lo, hi)`. -/
noncomputable def mergeMoviesM (R : Array Point2D) (lo mid hi : ℕ)
    (initL : List ℕ) (mL : List HullMovieEvent)
    (initR : List ℕ) (mR : List HullMovieEvent)
    (prev next : Array (Option ℕ)) :
    TimeM ℕ (List ℕ × List HullMovieEvent × Array (Option ℕ) × Array (Option ℕ)) := do
  let (p1, n1) ← initChainLinksAuxM none initL prev next
  let (p2, n2) ← initChainLinksAuxM none initR p1 n1
  let (uB, vB) ← findInitBridgeLoopM R p2 n2 (hi - lo) (initL.getLast!) (initR.head!)
  let pref ← takeUntilM uB n2 (mid - lo) (initL.head!)
  let suf ← dropUntilM n2 (hi - mid) vB
  let initU ← appendListM pref suf
  let (accRev, p3, n3) ← mergeMoviesLoopM R (9 * (hi - lo) + 1) p2 n2 uB vB mL mR []
  let movie ← reverseListAccM accRev []
  pure (initU, movie, p3, n3)

private theorem list_head!_eq_head {l : List ℕ} (h : l ≠ []) : l.head! = l.head h := by
  cases l with
  | nil => exact (h rfl).elim
  | cons x xs => rfl

private theorem list_getLast!_eq_getLast {l : List ℕ} (h : l ≠ []) : l.getLast! = l.getLast h := by
  rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_some_getLast h]; rfl

private theorem list_nodup_length_le_Ico {lo hi : ℕ} {H : List ℕ}
    (hpw : H.Pairwise (· < ·)) (hsub : ∀ x ∈ H, x ∈ Finset.Ico lo hi) :
    H.length ≤ hi - lo := by
  classical
  have hnd : H.Nodup := hpw.imp (fun h ↦ ne_of_lt h)
  have hle : H.toFinset.card ≤ (Finset.Ico lo hi).card :=
    Finset.card_le_card (fun x hx ↦ hsub x (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup hnd, Nat.card_Ico] at hle
  exact hle

/-- Exact specification of `mergeMoviesM`: runs in deterministic `≤ 14 * (hi - lo)` ticks,
leaves `(prev, next)` untouched outside `[lo, hi)`, and produces an `IsExactMovie` on
`Finset.Ico lo hi`. -/
theorem mergeMoviesM_spec {ε₁ ε₂ : ℝ} {R : Array Point2D} {lo mid hi : ℕ}
    (hchain : IsMaximalChain R.toList) (hlo : lo < mid) (hmid : mid < hi) (hhi : hi ≤ R.size)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    (hTime : ∀ a b c d e f, a < R.size → b < R.size → c < R.size → d < R.size → e < R.size →
      f < R.size → a ≠ b → b ≠ c → c ≠ a → d ≠ e → e ≠ f → f ≠ d →
      (time3LtBool R a b c d e f = true ↔
        time3 ε₁ ε₂ R[a]! R[b]! R[c]! < time3 ε₁ ε₂ R[d]! R[e]! R[f]!))
    {initL initR : List ℕ} {mL mR : List HullMovieEvent}
    (hmL : IsExactMovie ε₁ ε₂ R (Finset.Ico lo mid) initL mL)
    (hmR : IsExactMovie ε₁ ε₂ R (Finset.Ico mid hi) initR mR)
    {prev next : Array (Option ℕ)} (hp : prev.size = R.size) (hn : next.size = R.size) :
    let res := mergeMoviesM R lo mid hi initL mL initR mR prev next
    res.time ≤ 14 * (hi - lo) ∧
    res.ret.2.2.1.size = R.size ∧ res.ret.2.2.2.size = R.size ∧
    (∀ x < lo, res.ret.2.2.1[x]! = prev[x]! ∧ res.ret.2.2.2[x]! = next[x]!) ∧
    (∀ x ≥ hi, res.ret.2.2.1[x]! = prev[x]! ∧ res.ret.2.2.2[x]! = next[x]!) ∧
    IsExactMovie ε₁ ε₂ R (Finset.Ico lo hi) res.ret.1 res.ret.2.1 := by
  classical
  set L := Finset.Ico lo mid
  set S_R := Finset.Ico mid hi
  set U := Finset.Ico lo hi
  have hU_eq : L ∪ S_R = U := Finset.Ico_union_Ico_eq_Ico hlo.le hmid.le
  have hL_bd : ∀ m ∈ L, lo ≤ m ∧ m < mid := fun m hm ↦ Finset.mem_Ico.mp hm
  have hR_bd : ∀ m ∈ S_R, mid ≤ m ∧ m < hi := fun m hm ↦ Finset.mem_Ico.mp hm
  have hL_lt : ∀ m ∈ L, m < R.size := fun m hm ↦ by have := hL_bd m hm; omega
  have hR_lt : ∀ m ∈ S_R, m < R.size := fun m hm ↦ by have := hR_bd m hm; omega
  have hU_lt : ∀ m ∈ U, m < R.size := fun m hm ↦ by have := Finset.mem_Ico.mp hm; omega
  have hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b := fun a ha b hb ↦ by
    have := hL_bd a ha; have := hR_bd b hb; omega
  have hlenL : initL.length ≤ mid - lo := list_nodup_length_le_Ico hmL.1.1 hmL.1.2.2.1
  have hlenR : initR.length ≤ hi - mid := list_nodup_length_le_Ico hmR.1.1 hmR.1.2.2.1
  have hmL_len : mL.length ≤ 3 * (mid - lo) := by
    have := isExactMovie_length_le hchain hL_lt hmL; rwa [Nat.card_Ico] at this
  have hmR_len : mR.length ≤ 3 * (hi - mid) := by
    have := isExactMovie_length_le hchain hR_lt hmR; rwa [Nat.card_Ico] at this
  -- Step 1: Initialize linked lists on `initL` and `initR`:
  have hinitL := initChainLinksAuxM_spec hp hn (by omega) hmL.1.1 hmL.1.2.1
    (fun v hv ↦ hL_bd v (hmL.1.2.2.1 v hv))
  set p1 := (initChainLinksAuxM none initL prev next).ret.1
  set n1 := (initChainLinksAuxM none initL prev next).ret.2
  have hinitR := initChainLinksAuxM_spec hinitL.2.1 hinitL.2.2.1 hhi hmR.1.1 hmR.1.2.1
    (fun v hv ↦ hR_bd v (hmR.1.2.2.1 v hv))
  set p2 := (initChainLinksAuxM none initR p1 n1).ret.1
  set n2 := (initChainLinksAuxM none initR p1 n1).ret.2
  have hLL2 : IsLinkedList p2 n2 lo mid initL := by
    refine ⟨hinitL.2.2.2.1.1, hinitL.2.2.2.1.2.1, hinitL.2.2.2.1.2.2.1, fun i hi' ↦ ?_,
      fun i hi' ↦ ?_⟩
    · have hb := hinitL.2.2.2.1.2.2.1 initL[i] (List.getElem_mem hi')
      rw [(hinitR.2.2.2.2.1 initL[i] hb.2).1]; exact hinitL.2.2.2.1.2.2.2.1 i hi'
    · have hb := hinitL.2.2.2.1.2.2.1 initL[i] (List.getElem_mem hi')
      rw [(hinitR.2.2.2.2.1 initL[i] hb.2).2]; exact hinitL.2.2.2.1.2.2.2.2 i hi'
  have hLR2 : IsLinkedList p2 n2 mid hi initR := hinitR.2.2.2.1
  -- Step 2: Find initial lower bridge `(uB, vB) = (initL[iu], initR[iv])` at `t → -∞`:
  have hbr0 := findInitBridgeLoopM_spec hchain hhi h2D hLL2 hLR2 (fuel := hi - lo) (by omega)
  rw [← list_getLast!_eq_getLast hLL2.2.1, ← list_head!_eq_head hLR2.2.1] at hbr0
  obtain ⟨hbr_t, iu, iv, hiu, hiv, hbr_ret, hbr1, hbr2, hbr3, hbr4⟩ := hbr0
  set uB := (findInitBridgeLoopM R p2 n2 (hi - lo) initL.getLast! initR.head!).ret.1
  set vB := (findInitBridgeLoopM R p2 n2 (hi - lo) initL.getLast! initR.head!).ret.2
  have huB : uB = initL[iu] := congrArg Prod.fst hbr_ret
  have hvB : vB = initR[iv] := congrArg Prod.snd hbr_ret
  -- Step 3: Build `initU = initL.take (iu + 1) ++ initR.drop iv`:
  have hLpos : 0 < initL.length := List.length_pos_iff.mpr hLL2.2.1
  have hhdL : initL.head! = initL[0]'hLpos := by
    rw [list_head!_eq_head hLL2.2.1, List.head_eq_getElem]
  have htake := takeUntilM_spec hLL2 hiu (mid - lo) 0 (Nat.zero_le _) (by omega)
  rw [← huB, ← hhdL] at htake
  set pref := (takeUntilM uB n2 (mid - lo) initL.head!).ret
  have hpref_eq : pref = initL.take (iu + 1) := by simpa using htake.2
  have hdrop := dropUntilM_spec hLR2 (hi - mid) iv hiv (by omega)
  rw [← hvB] at hdrop
  set suf := (dropUntilM n2 (hi - mid) vB).ret
  have hsuf_eq : suf = initR.drop iv := hdrop.2
  have happ := appendListM_spec pref suf
  set initU := (appendListM pref suf).ret
  have hinitU_eq : initU = initL.take (iu + 1) ++ initR.drop iv := by
    rw [happ.2, hpref_eq, hsuf_eq]
  have hinitU_hull : IsLowerHullList (fun i ↦ (R[i]!.1, -R[i]!.2 + ε₁ * R[i]!.1 ^ 2)) U initU := by
    rw [hinitU_eq, ← hU_eq]
    have hx_inf : ∀ i ∈ L ∪ S_R, ∀ j ∈ L ∪ S_R, i < j →
        (R[i]!.1, -R[i]!.2 + ε₁ * R[i]!.1 ^ 2).1 < (R[j]!.1, -R[j]!.2 + ε₁ * R[j]!.1 ^ 2).1 :=
      fun i hi' j hj' hij ↦ by
        dsimp only
        rw [getElem!_pos R i (hU_lt i (hU_eq ▸ hi')), getElem!_pos R j (hU_lt j (hU_eq ▸ hj'))]
        exact (hchain i j (by simpa using hU_lt i (hU_eq ▸ hi'))
          (by simpa using hU_lt j (hU_eq ▸ hj')) hij).1
    exact isLowerHullList_bridge_merge hsep hx_inf hmL.1 hmR.1 hiu hiv hbr1 hbr2 hbr3 hbr4
  -- Step 4: Pick `T0` strictly before all triple event times and invoke `mergeMoviesLoopM_spec`:
  obtain ⟨T0, hT0⟩ := exists_neg_inf_time ε₁ ε₂ R
  have hBr_neg : ∀ t : ℝ, (∀ i < R.size, ∀ j < R.size, ∀ k < R.size, i < j → j < k →
      t < time3 ε₁ ε₂ R[i]! R[j]! R[k]!) → ActiveBridgeAt ε₁ ε₂ R initL initR iu iv t :=
    activeBridgeAt_neg_inf hmL.1.1 hmR.1.1
      (fun x hx ↦ hL_lt x (hmL.1.2.2.1 x hx)) (fun x hx ↦ hR_lt x (hmR.1.2.2.1 x hx))
      (fun a ha b hb ↦ hsep a (hmL.1.2.2.1 a ha) b (hmR.1.2.2.1 b hb)) h2D hiu hiv
      (fun h0 ↦ by rw [← cross2D_pInf_eq_dual2DEps]; exact hbr1 h0)
      (fun h1 ↦ by rw [← cross2D_pInf_eq_dual2DEps]; exact hbr2 h1)
      (fun h0 ↦ by rw [← cross2D_pInf_eq_dual2DEps]; exact hbr3 h0)
      (fun h1 ↦ by rw [← cross2D_pInf_eq_dual2DEps]; exact hbr4 h1)
  have hloop := mergeMoviesLoopM_spec hchain hlo hmid hhi h2D h3D hTime hmL hmR hinitU_hull
    (mL.length + mR.length + (3 * (hi - lo) - 0)) (9 * (hi - lo) + 1) p2 n2 initL initR iu iv
    [] mL [] mR [] T0 rfl (by omega) hinitR.2.1 hinitR.2.2.1 hLL2 hLR2
    hmL.1.2.2.1 hmR.1.2.2.1 (hBr_neg T0 hT0)
    (fun a ha b hb c hc hab hbc heq ↦
      ne_of_gt (hT0 a ha b hb c hc hab hbc) heq)
    rfl (fun _ h ↦ by simp at h)
    (fun e he ↦ by
      have hv := (hmL.2.2.2.1 e he).1
      exact hT0 e.a (hL_lt _ hv.1) e.b (hL_lt _ hv.2.1) e.c (hL_lt _ hv.2.2.1)
        hv.2.2.2.1 hv.2.2.2.2.1)
    rfl rfl (fun _ h ↦ by simp at h)
    (fun e he ↦ by
      have hv := (hmR.2.2.2.1 e he).1
      exact hT0 e.a (hR_lt _ hv.1) e.b (hR_lt _ hv.2.1) e.c (hR_lt _ hv.2.2.1)
        hv.2.2.2.1 hv.2.2.2.2.1)
    rfl (by simp) (by simp) (fun _ h ↦ by simp at h) hinitU_eq.symm
    (fun s hsT hs_non ↦ by
      have hs_lt : ∀ i < R.size, ∀ j < R.size, ∀ k < R.size, i < j → j < k →
          s < time3 ε₁ ε₂ R[i]! R[j]! R[k]! := fun i hi' j hj' k hk' hij hjk ↦
        lt_trans hsT (hT0 i hi' j hj' k hk' hij hjk)
      have hBs := hBr_neg s hs_lt
      have hHL_s : IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) L initL := by
        have h1 := hmL.2.2.2.2 s (fun a ha b hb c hc hab hbc ↦
          hs_non a (Finset.Ico_union_Ico_eq_Ico hlo.le hmid.le ▸ Finset.mem_union_left _ ha)
            b (Finset.Ico_union_Ico_eq_Ico hlo.le hmid.le ▸ Finset.mem_union_left _ hb)
            c (Finset.Ico_union_Ico_eq_Ico hlo.le hmid.le ▸ Finset.mem_union_left _ hc) hab hbc)
        have hfn : mL.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) = [] :=
          List.filter_eq_nil_iff.mpr fun e he ↦ by
            have hv := (hmL.2.2.2.1 e he).1
            simp only [decide_eq_true_eq]
            exact not_le.mpr (hs_lt e.a (hL_lt _ hv.1) e.b (hL_lt _ hv.2.1) e.c (hL_lt _ hv.2.2.1)
              hv.2.2.2.1 hv.2.2.2.2.1)
        rwa [hfn, List.foldl_nil] at h1
      have hHR_s : IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) S_R initR := by
        have h1 := hmR.2.2.2.2 s (fun a ha b hb c hc hab hbc ↦
          hs_non a (Finset.Ico_union_Ico_eq_Ico hlo.le hmid.le ▸ Finset.mem_union_right _ ha)
            b (Finset.Ico_union_Ico_eq_Ico hlo.le hmid.le ▸ Finset.mem_union_right _ hb)
            c (Finset.Ico_union_Ico_eq_Ico hlo.le hmid.le ▸ Finset.mem_union_right _ hc) hab hbc)
        have hfn : mR.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ s)) = [] :=
          List.filter_eq_nil_iff.mpr fun e he ↦ by
            have hv := (hmR.2.2.2.1 e he).1
            simp only [decide_eq_true_eq]
            exact not_le.mpr (hs_lt e.a (hR_lt _ hv.1) e.b (hR_lt _ hv.2.1) e.c (hR_lt _ hv.2.2.1)
              hv.2.2.2.1 hv.2.2.2.2.1)
        rwa [hfn, List.foldl_nil] at h1
      have hx_s : ∀ i ∈ L ∪ S_R, ∀ j ∈ L ∪ S_R, i < j →
          (projT ε₁ ε₂ R[i]! s).1 < (projT ε₁ ε₂ R[j]! s).1 := fun i hi' j hj' hij ↦ by
        change R[i]!.1 < R[j]!.1
        rw [getElem!_pos R i (hU_lt i (hU_eq ▸ hi')), getElem!_pos R j (hU_lt j (hU_eq ▸ hj'))]
        exact (hchain i j (by simpa using hU_lt i (hU_eq ▸ hi'))
          (by simpa using hU_lt j (hU_eq ▸ hj')) hij).1
      simp only [List.reverse_nil, List.filter_nil, List.foldl_nil, hinitU_eq]
      rw [← Finset.Ico_union_Ico_eq_Ico hlo.le hmid.le]
      exact isLowerHullList_bridge_merge hsep hx_s hHL_s hHR_s hiu hiv
        hBs.2.2.1 hBs.2.2.2.1 hBs.2.2.2.2.1 hBs.2.2.2.2.2)
  rw [← huB, ← hvB] at hloop
  set accRev := (mergeMoviesLoopM R (9 * (hi - lo) + 1) p2 n2 uB vB mL mR []).ret.1
  have hrev := reverseListAccM_spec accRev []
  have hacc_len : accRev.length ≤ 3 * (hi - lo) := by
    have h1 := isExactMovie_length_le hchain hU_lt hloop.2.2.2.2.2
    rw [List.length_reverse, Nat.card_Ico] at h1; exact h1
  -- Assemble return value and time bound:
  simp only [mergeMoviesM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
    add_zero]
  refine ⟨?_, hloop.2.1, hloop.2.2.1, ?_, ?_, ?_⟩
  · have ht1 : (initChainLinksAuxM none initL prev next).time = initL.length := hinitL.1
    have ht2 : (initChainLinksAuxM none initR p1 n1).time = initR.length := hinitR.1
    have ht3 : (findInitBridgeLoopM R p2 n2 (hi - lo) initL.getLast! initR.head!).time ≤
        initL.length + initR.length := hbr_t
    have ht4 : (takeUntilM uB n2 (mid - lo) initL.head!).time = iu - 0 + 1 := htake.1
    have ht5 : (dropUntilM n2 (hi - mid) vB).time = initR.length - iv := hdrop.1
    have ht6 : (appendListM pref suf).time = pref.length := happ.1
    have hp_len : pref.length = iu + 1 := by rw [hpref_eq, List.length_take_of_le (by omega)]
    have ht7 : (mergeMoviesLoopM R (9 * (hi - lo) + 1) p2 n2 uB vB mL mR []).time ≤
        mL.length + mR.length + (3 * (hi - lo) - 0) + 1 := hloop.1
    have ht8 : (reverseListAccM accRev []).time = accRev.length := hrev.1
    calc _ ≤ initL.length + (initR.length + ((initL.length + initR.length) + ((iu - 0 + 1) +
            ((initR.length - iv) + (pref.length + ((mL.length + mR.length + (3 * (hi - lo) - 0) + 1)
              + accRev.length)))))) :=
          Nat.add_le_add ht1.le (Nat.add_le_add ht2.le (Nat.add_le_add ht3 (Nat.add_le_add ht4.le
            (Nat.add_le_add ht5.le (Nat.add_le_add ht6.le (Nat.add_le_add ht7 ht8.le))))))
      _ ≤ 14 * (hi - lo) := by omega
  · intro x hx
    have h3 := hloop.2.2.2.1 x hx
    have h2 := hinitR.2.2.2.2.1 x (by omega)
    have h1 := hinitL.2.2.2.2.1 x hx
    exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
  · intro x hx
    have h3 := hloop.2.2.2.2.1 x hx
    have h2 := hinitR.2.2.2.2.2 x hx
    have h1 := hinitL.2.2.2.2.2 x (by omega)
    exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
  · have hmv : (reverseListAccM accRev []).ret = accRev.reverse := by
      rw [hrev.2, List.append_nil]
    rw [hmv]; exact hloop.2.2.2.2.2

/-! ### Section 2: Binary divide-and-conquer recursion (`chanRecAuxM`) -/

/-- Top-down binary divide-and-conquer constructing the exact kinetic lower-hull movie on
`Finset.Ico lo hi` in deterministic `O((hi - lo) * depth)` ticks. -/
noncomputable def chanRecAuxM (R : Array Point2D) :
    ℕ → ℕ → ℕ → Array (Option ℕ) → Array (Option ℕ) →
    TimeM ℕ (List ℕ × List HullMovieEvent × Array (Option ℕ) × Array (Option ℕ))
  | 0, lo, _, prev, next => pure ([lo], [], prev, next)
  | depth + 1, lo, hi, prev, next =>
    if hi ≤ lo + 1 then
      pure ([lo], [], prev, next)
    else do
      let mid := (lo + hi) / 2
      let (initL, mL, p1, n1) ← chanRecAuxM R depth lo mid prev next
      let (initR, mR, p2, n2) ← chanRecAuxM R depth mid hi p1 n1
      mergeMoviesM R lo mid hi initL mL initR mR p2 n2

private theorem isExactMovie_singleton (ε₁ ε₂ : ℝ) (R : Array Point2D) (lo : ℕ) :
    IsExactMovie ε₁ ε₂ R (Finset.Ico lo (lo + 1)) [lo] [] := by
  have hico : Finset.Ico lo (lo + 1) = {lo} := Nat.Ico_succ_singleton lo
  rw [hico]
  have hsing : ∀ (P : ℕ → Point2D), IsLowerHullList P {lo} [lo] := fun P ↦
    ⟨List.pairwise_singleton _ _, List.cons_ne_nil _ _,
      fun x hx ↦ by
        simp only [List.mem_singleton] at hx; subst hx; exact Finset.mem_singleton_self _,
      fun x hx ↦ by simp only [Finset.mem_singleton] at hx; subst hx; simp,
      fun i hi ↦ by simp at hi,
      fun i hi _ _ _ _ ↦ by simp at hi⟩
  refine ⟨hsing _, List.Pairwise.nil, List.nodup_nil, fun _ h ↦ by simp at h, fun t _ ↦ ?_⟩
  simp only [List.filter_nil, List.foldl_nil]
  exact hsing _

/-- Exact specification of `chanRecAuxM`: runs in deterministic `≤ 14 * (hi - lo) * depth` ticks
and produces `IsExactMovie ε₁ ε₂ R (Finset.Ico lo hi) initH movie` whenever `lo < hi ≤ R.size` and
`hi - lo ≤ 2 ^ depth`. -/
theorem chanRecAuxM_spec {ε₁ ε₂ : ℝ} {R : Array Point2D}
    (hchain : IsMaximalChain R.toList)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    (hTime : ∀ a b c d e f, a < R.size → b < R.size → c < R.size → d < R.size → e < R.size →
      f < R.size → a ≠ b → b ≠ c → c ≠ a → d ≠ e → e ≠ f → f ≠ d →
      (time3LtBool R a b c d e f = true ↔
        time3 ε₁ ε₂ R[a]! R[b]! R[c]! < time3 ε₁ ε₂ R[d]! R[e]! R[f]!)) :
    ∀ (depth lo hi : ℕ) (prev next : Array (Option ℕ)),
      lo < hi → hi ≤ R.size → hi - lo ≤ 2 ^ depth →
      prev.size = R.size → next.size = R.size →
      let res := chanRecAuxM R depth lo hi prev next
      res.time ≤ 14 * (hi - lo) * depth ∧
      res.ret.2.2.1.size = R.size ∧ res.ret.2.2.2.size = R.size ∧
      IsExactMovie ε₁ ε₂ R (Finset.Ico lo hi) res.ret.1 res.ret.2.1 := by
  intro depth; induction depth with
  | zero =>
    intro lo hi prev next hlo _ hpow hp hn
    have heq : hi = lo + 1 := by simp only [pow_zero] at hpow; omega
    subst heq
    simp only [chanRecAuxM, TimeM.time_pure, TimeM.ret_pure, mul_zero, le_refl, true_and]
    exact ⟨hp, hn, isExactMovie_singleton ε₁ ε₂ R lo⟩
  | succ d ih =>
    intro lo hi prev next hlo hhi hpow hp hn
    simp only [chanRecAuxM]
    by_cases hbase : hi ≤ lo + 1
    · have heq : hi = lo + 1 := by omega
      subst heq
      simp only [le_refl, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
      exact ⟨Nat.zero_le _, hp, hn, isExactMovie_singleton ε₁ ε₂ R lo⟩
    · simp only [hbase, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind]
      set mid := (lo + hi) / 2
      have hlo_m : lo < mid := by omega
      have hm_hi : mid < hi := by omega
      have hpow2 : hi - lo ≤ 2 * 2 ^ d := by rwa [pow_succ'] at hpow
      have hrecL := ih lo mid prev next hlo_m (by omega) (by omega) hp hn
      set rL := (chanRecAuxM R d lo mid prev next).ret
      have hrecR := ih mid hi rL.2.2.1 rL.2.2.2 hm_hi hhi (by omega) hrecL.2.1 hrecL.2.2.1
      set rR := (chanRecAuxM R d mid hi rL.2.2.1 rL.2.2.2).ret
      have hmg := mergeMoviesM_spec hchain hlo_m hm_hi hhi h2D h3D hTime
        hrecL.2.2.2 hrecR.2.2.2 hrecR.2.1 hrecR.2.2.1
      refine ⟨?_, hmg.2.1, hmg.2.2.1, hmg.2.2.2.2.2⟩
      have htL : (chanRecAuxM R d lo mid prev next).time ≤ 14 * (mid - lo) * d := hrecL.1
      have htR : (chanRecAuxM R d mid hi rL.2.2.1 rL.2.2.2).time ≤ 14 * (hi - mid) * d := hrecR.1
      have htM : (mergeMoviesM R lo mid hi rL.1 rL.2.1 rR.1 rR.2.1 rR.2.2.1 rR.2.2.2).time ≤
          14 * (hi - lo) := hmg.1
      have hsum : 14 * (mid - lo) * d + 14 * (hi - mid) * d + 14 * (hi - lo) =
          14 * (hi - lo) * (d + 1) := by
        have hadd : (mid - lo) + (hi - mid) = hi - lo := by omega
        calc 14 * (mid - lo) * d + 14 * (hi - mid) * d + 14 * (hi - lo)
            = 14 * ((mid - lo) + (hi - mid)) * d + 14 * (hi - lo) := by ring
          _ = 14 * (hi - lo) * d + 14 * (hi - lo) := by rw [hadd]
          _ = 14 * (hi - lo) * (d + 1) := by ring
      calc _ ≤ 14 * (mid - lo) * d + (14 * (hi - mid) * d + 14 * (hi - lo)) :=
            Nat.add_le_add htL (Nat.add_le_add htR htM)
        _ = 14 * (hi - lo) * (d + 1) := by rw [← hsum]; omega

/-! ### Section 3: Top-level deterministic `O(k log k)` hull builder (`buildMaxHullDCM`) -/

/-- Convert a kinetic hull event list into an array of CCW-oriented lower-hull triangles in
`movie.length` ticks. -/
noncomputable def movieToTrisLoopM (R : Array Point2D) :
    List HullMovieEvent → Array (ℕ × ℕ × ℕ) → TimeM ℕ (Array (ℕ × ℕ × ℕ))
  | [], acc => pure acc
  | ev :: rest, acc => do
    TimeM.tick 1
    let tri := if lexPos2Bool (cross2DMax R[ev.a]! R[ev.b]! R[ev.c]!)
      then (ev.a, ev.b, ev.c) else (ev.a, ev.c, ev.b)
    movieToTrisLoopM R rest (acc.push tri)

private theorem movieToTrisLoopM_spec (R : Array Point2D) :
    ∀ (movie : List HullMovieEvent) (acc : Array (ℕ × ℕ × ℕ)),
      (movieToTrisLoopM R movie acc).time = movie.length ∧
      (movieToTrisLoopM R movie acc).ret.toList =
        acc.toList ++ movie.map (fun ev ↦
          if lexPos2Bool (cross2DMax R[ev.a]! R[ev.b]! R[ev.c]!)
          then (ev.a, ev.b, ev.c) else (ev.a, ev.c, ev.b)) := by
  intro movie; induction movie with
  | nil => intro acc; simp [movieToTrisLoopM]
  | cons ev rest ih =>
    intro acc
    have h := ih (acc.push (if lexPos2Bool (cross2DMax R[ev.a]! R[ev.b]! R[ev.c]!)
      then (ev.a, ev.b, ev.c) else (ev.a, ev.c, ev.b)))
    simp only [movieToTrisLoopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons,
      List.map_cons]
    refine ⟨by omega, ?_⟩
    rw [h.2, Array.toList_push, List.append_assoc, List.singleton_append]

/-- Chan's (2003) deterministic `O(R.size * log R.size)` 3D perturbed lower convex hull builder
for any maximal chain `R : Array Point2D`. -/
noncomputable def buildMaxHullDCM (R : Array Point2D) : TimeM ℕ (Array (ℕ × ℕ × ℕ)) :=
  if 3 ≤ R.size then do
    let prev0 ← mkNoneArrLoopM R.size #[]
    let next0 ← mkNoneArrLoopM R.size #[]
    let (_, movie, _, _) ← chanRecAuxM R (Nat.log 2 R.size + 1) 0 R.size prev0 next0
    movieToTrisLoopM R movie #[]
  else
    pure #[]

/-- Exact deterministic `O(R.size * log R.size)` specification of `buildMaxHullDCM`:
for every maximal chain `R` with `3 ≤ R.size`, `buildMaxHullDCM R` runs in
`≤ 19 * R.size * (Nat.log 2 R.size + 1)` ticks and returns a valid `IsPerturbedLowerHull R`
triangulation. -/
theorem buildMaxHullDCM_spec {R : Array Point2D} (hchain : IsMaximalChain R.toList)
    (h3 : 3 ≤ R.size) :
    (buildMaxHullDCM R).time ≤ 19 * R.size * (Nat.log 2 R.size + 1) ∧
    IsPerturbedLowerHull R (buildMaxHullDCM R).ret := by
  obtain ⟨ε₁, ε₂, _, _, h2D, h3D, hTime0⟩ := exists_eps_realizing_lex_and_time R
    (fun i j hi hj hne ↦ maximalChain_x_inj hchain hi hj hne)
  have hTime : ∀ a b c d e f, a < R.size → b < R.size → c < R.size → d < R.size → e < R.size →
      f < R.size → a ≠ b → b ≠ c → c ≠ a → d ≠ e → e ≠ f → f ≠ d →
      (time3LtBool R a b c d e f = true ↔
        time3 ε₁ ε₂ R[a]! R[b]! R[c]! < time3 ε₁ ε₂ R[d]! R[e]! R[f]!) :=
    fun a b c d e f ha hb hc hd he hf hab hbc hca hde hef hfd ↦
      (hTime0 a b c d e f ha hb hc hd he hf hab hbc hca hde hef hfd).symm
  have hpow : R.size - 0 ≤ 2 ^ (Nat.log 2 R.size + 1) := by
    rw [Nat.sub_zero]; exact (Nat.lt_pow_succ_log_self (by omega : 1 < 2) R.size).le
  have hp0 := mkNoneArrLoopM_spec R.size #[] (fun _ h ↦ by simp at h)
  have hn0 := mkNoneArrLoopM_spec R.size #[] (fun _ h ↦ by simp at h)
  set prev0 := (mkNoneArrLoopM R.size #[]).ret
  set next0 := (mkNoneArrLoopM R.size #[]).ret
  have hrec := chanRecAuxM_spec hchain h2D h3D hTime (Nat.log 2 R.size + 1) 0 R.size prev0 next0
    (by omega) le_rfl hpow (by simpa [prev0] using hp0.2.1) (by simpa [next0] using hn0.2.1)
  set movie := (chanRecAuxM R (Nat.log 2 R.size + 1) 0 R.size prev0 next0).ret.2.1
  have hM : IsExactMovie ε₁ ε₂ R (Finset.Ico 0 R.size)
      (chanRecAuxM R (Nat.log 2 R.size + 1) 0 R.size prev0 next0).ret.1 movie := hrec.2.2.2
  have hIco : Finset.Ico 0 R.size = Finset.range R.size := Nat.Ico_zero_eq_range R.size
  rw [hIco] at hM
  have hS_lt : ∀ m ∈ Finset.range R.size, m < R.size := fun m hm ↦ Finset.mem_range.mp hm
  have hm_len : movie.length ≤ 3 * R.size := by
    have := isExactMovie_length_le hchain hS_lt hM; rwa [Finset.card_range] at this
  have hconv := movieToTrisLoopM_spec R movie #[]
  set tris := (movieToTrisLoopM R movie #[]).ret
  have htris_list : tris.toList = movie.map (fun ev ↦
      if lexPos2Bool (cross2DMax R[ev.a]! R[ev.b]! R[ev.c]!)
      then (ev.a, ev.b, ev.c) else (ev.a, ev.c, ev.b)) := by
    simpa using hconv.2
  simp only [buildMaxHullDCM, h3, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind]
  refine ⟨?_, ?_⟩
  · have ht1 : (mkNoneArrLoopM R.size #[]).time = R.size := hp0.1
    have ht2 : (chanRecAuxM R (Nat.log 2 R.size + 1) 0 R.size prev0 next0).time ≤
        14 * R.size * (Nat.log 2 R.size + 1) := by simpa [Nat.sub_zero] using hrec.1
    have ht3 : (movieToTrisLoopM R movie #[]).time = movie.length := hconv.1
    have hlog1 : 1 ≤ Nat.log 2 R.size + 1 := by omega
    have hmul : 5 * R.size ≤ 5 * R.size * (Nat.log 2 R.size + 1) :=
      Nat.le_mul_of_pos_right _ hlog1
    have h19 : 14 * R.size * (Nat.log 2 R.size + 1) + 5 * R.size * (Nat.log 2 R.size + 1) =
        19 * R.size * (Nat.log 2 R.size + 1) := by ring
    calc _ ≤ R.size + (R.size + (14 * R.size * (Nat.log 2 R.size + 1) + movie.length)) :=
          Nat.add_le_add ht1.le (Nat.add_le_add ht1.le (Nat.add_le_add ht2 ht3.le))
      _ ≤ 19 * R.size * (Nat.log 2 R.size + 1) := by omega
  · -- Verify all 3 hypotheses of `isPerturbedLowerHull_of_valid_complete`:
    apply isPerturbedLowerHull_of_valid_complete hchain h3
    · -- `hnodup`: distinct `(a, b, c)` triples (`a < b < c`) cannot be cyclically equivalent!
      intro i hi j hj hij hcyc
      change i < tris.size at hi
      change j < tris.size at hj
      have hsz : tris.size = movie.length := by
        rw [← Array.length_toList, htris_list, List.length_map]
      have hget : ∀ k (hk : k < tris.size),
          tris[k]! = if lexPos2Bool (cross2DMax R[movie[k]'(by omega) |>.a]!
              R[movie[k]'(by omega) |>.b]! R[movie[k]'(by omega) |>.c]!)
            then (movie[k]'(by omega) |>.a, movie[k]'(by omega) |>.b, movie[k]'(by omega) |>.c)
            else (movie[k]'(by omega) |>.a, movie[k]'(by omega) |>.c,
              movie[k]'(by omega) |>.b) := by
        intro k hk
        rw [getElem!_pos tris k hk, ← Array.getElem_toList (h := hk)]
        simp only [htris_list, List.getElem_map]
      have hi_m : i < movie.length := by omega
      have hj_m : j < movie.length := by omega
      set e₁ := movie[i]'hi_m
      set e₂ := movie[j]'hj_m
      have hv1 := (hM.2.2.2.1 e₁ (List.getElem_mem hi_m)).1
      have hv2 := (hM.2.2.2.1 e₂ (List.getElem_mem hj_m)).1
      have hlt1 : e₁.a < e₁.b ∧ e₁.b < e₁.c := ⟨hv1.2.2.2.1, hv1.2.2.2.2.1⟩
      have hlt2 : e₂.a < e₂.b ∧ e₂.b < e₂.c := ⟨hv2.2.2.2.1, hv2.2.2.2.2.1⟩
      change triCycEq tris[i]! tris[j]! at hcyc
      rw [hget i hi, hget j hj] at hcyc
      have heq_trip : (e₁.a, e₁.b, e₁.c) = (e₂.a, e₂.b, e₂.c) := by
        simp only [triCycEq_iff] at hcyc
        dsimp only [e₁, e₂] at hlt1 hlt2 ⊢
        split_ifs at hcyc <;> rcases hcyc with h | h | h <;>
          simp only [Prod.mk.injEq] at h <;> rcases h with ⟨h1, h2, h3'⟩ <;> try omega
        · exact Prod.ext h1 (Prod.ext h2 h3')
        · exact Prod.ext h1 (Prod.ext h3' h2)
      have hnd := hM.2.2.1
      rw [List.nodup_iff_injective_getElem] at hnd
      have hidx_eq : (⟨i, by simpa using hi_m⟩ : Fin (movie.map (fun e ↦ (e.a, e.b, e.c))).length) =
          ⟨j, by simpa using hj_m⟩ := hnd (by simpa [e₁, e₂] using heq_trip)
      exact hij (congrArg Fin.val hidx_eq)
    · -- `hvalid`: every oriented triangle in `tris` is a valid CCW lower-hull face!
      intro t ht
      change t ∈ tris.toList at ht
      rw [htris_list] at ht
      obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp ht
      have hv := (hM.2.2.2.1 ev hev).1
      have ha : ev.a < R.size := Finset.mem_range.mp hv.1
      have hb : ev.b < R.size := Finset.mem_range.mp hv.2.1
      have hc : ev.c < R.size := Finset.mem_range.mp hv.2.2.1
      have hab : ev.a < ev.b := hv.2.2.2.1
      have hbc : ev.b < ev.c := hv.2.2.2.2.1
      by_cases hpos : lexPos2Bool (cross2DMax R[ev.a]! R[ev.b]! R[ev.c]!) = true
      · simp only [hpos, ↓reduceIte]
        have hlp : lexPos2 (cross2DMax R[ev.a]! R[ev.b]! R[ev.c]!) :=
          (lexPos2Bool_eq_true _).mp hpos
        exact ⟨ha, hb, hc, by omega, by omega, by omega, hlp,
          fun m hm hm1 hm2 hm3 ↦ hv.2.2.2.2.2.1 hlp m (Finset.mem_range.mpr hm) hm1 hm2 hm3⟩
      · have hpos' : lexPos2Bool (cross2DMax R[ev.a]! R[ev.b]! R[ev.c]!) = false :=
          Bool.eq_false_iff.mpr hpos
        simp only [hpos', Bool.false_eq_true, ↓reduceIte]
        have hnlp : ¬lexPos2 (cross2DMax R[ev.a]! R[ev.b]! R[ev.c]!) := fun h ↦
          hpos ((lexPos2Bool_eq_true _).mpr h)
        have hlp_acb : lexPos2 (cross2DMax R[ev.a]! R[ev.c]! R[ev.b]!) := by
          have h1 := h2D ev.a ev.b ev.c ha hb hc (by omega) (by omega) (by omega)
          have hneg : cross2D (dual2DEps ε₁ R[ev.a]!) (dual2DEps ε₁ R[ev.b]!)
              (dual2DEps ε₁ R[ev.c]!) < 0 :=
            lt_of_le_of_ne (not_lt.mp (mt h1.2.mp hnlp)) h1.1
          have hanti : cross2D (dual2DEps ε₁ R[ev.a]!) (dual2DEps ε₁ R[ev.c]!)
              (dual2DEps ε₁ R[ev.b]!) =
              -cross2D (dual2DEps ε₁ R[ev.a]!) (dual2DEps ε₁ R[ev.b]!)
                (dual2DEps ε₁ R[ev.c]!) := by simp only [cross2D_eq]; ring
          exact (h2D ev.a ev.c ev.b ha hc hb (by omega) (by omega) (by omega)).2.mp (by linarith)
        exact ⟨ha, hc, hb, by omega, by omega, by omega, hlp_acb,
          fun m hm hm1 hm2 hm3 ↦ hv.2.2.2.2.2.2 hnlp m (Finset.mem_range.mpr hm) hm1 hm3 hm2⟩
    · -- `hcomp`: completeness directly from `isExactMovie_complete`!
      intro a b c hv
      obtain ⟨ev, hev, rfl, rfl, rfl⟩ := isExactMovie_complete hchain hS_lt h2D h3D hM hv
      refine ⟨if lexPos2Bool (cross2DMax R[ev.a]! R[ev.b]! R[ev.c]!)
          then (ev.a, ev.b, ev.c) else (ev.a, ev.c, ev.b), ?_, Or.inl rfl⟩
      rw [htris_list]
      exact List.mem_map.mpr ⟨ev, hev, rfl⟩

/-- When `R.size < 3`, `buildMaxHullDCM R` terminates immediately in `0` ticks. -/
theorem buildMaxHullDCM_time_of_lt {R : Array Point2D} (h : ¬3 ≤ R.size) :
    (buildMaxHullDCM R).time = 0 := by
  simp [buildMaxHullDCM, h]

end

end Papers.arxiv_2007_08123
