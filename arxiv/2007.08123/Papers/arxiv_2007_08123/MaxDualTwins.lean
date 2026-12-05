module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDualTri
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic `O(k)` Half-Edge Twin Matching for Type F+ Dual Triangulations

Given the Type F+ triangulation `fplus` extracted from `IsPerturbedLowerHull R tris`
(`MaxDualTri.lean`), this module provides the deterministic `O(k)` 2-pass bucket-sort matcher
`buildHalfEdgeTwinsM` that pairs every internal directed half-edge `(u, v)` of `fplus` with its
unique opposite `(v, u)`, leaving precisely the unperturbed 2D convex-hull edges unmatched.

## Main definitions
* `buildHalfEdgeTwinsM`: deterministic `O(k)` 2-pass bucket-sort half-edge twin matcher.

## Main results
* `buildHalfEdgeTwinsM_spec`: exact twin bijection and `≤ 4 * k + 12 * fplus.size` tick bound.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 4: Deterministic `O(k)` 2-pass bucket-sort half-edge twin builder -/

/-- Initialize an array of size `n` filled with `v` in `n` ticks. -/
private def mkFillArrM {α : Type*} (n : ℕ) (v : α) : TimeM ℕ (Array α) :=
  let rec loop : ℕ → Array α → TimeM ℕ (Array α)
    | 0, acc => pure acc
    | k + 1, acc => do TimeM.tick 1; loop k (acc.push v)
  loop n #[]

private theorem mkFillArrM_spec {α : Type*} [Inhabited α] (n : ℕ) (v : α) :
    (mkFillArrM n v).time = n ∧
    (mkFillArrM n v).ret.size = n ∧
    ∀ i < n, (mkFillArrM n v).ret[i]! = v := by
  have hloop : ∀ (k : ℕ) (acc : Array α),
      (∀ i < acc.size, acc[i]! = v) →
      (mkFillArrM.loop v k acc).time = k ∧
      (mkFillArrM.loop v k acc).ret.size = acc.size + k ∧
      ∀ i < acc.size + k, (mkFillArrM.loop v k acc).ret[i]! = v := by
    intro k; induction k with
    | zero =>
      intro acc hacc
      simp only [mkFillArrM.loop, TimeM.time_pure, TimeM.ret_pure, add_zero]
      exact ⟨trivial, trivial, hacc⟩
    | succ k ih =>
      intro acc hacc
      simp only [mkFillArrM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      have hpush : ∀ i < (acc.push v).size, (acc.push v)[i]! = v := by
        intro i hi
        rw [getElem!_pos (acc.push v) i hi]
        rw [Array.size_push] at hi
        by_cases hlt : i < acc.size
        · rw [Array.getElem_push_lt hlt, ← getElem!_pos acc i hlt]; exact hacc i hlt
        · have heq : i = acc.size := by omega
          subst heq; exact Array.getElem_push_eq
      have hrec := ih (acc.push v) hpush
      rw [Array.size_push] at hrec
      exact ⟨by omega, by omega, fun i hi ↦ hrec.2.2 i (by omega)⟩
  have h0 := hloop n #[] (fun _ h ↦ by simp at h)
  simpa [mkFillArrM] using h0

/-- Push all `3 * fplus.size` half-edges `(f, e)` into `b1[max u v]` as `(f, e, min u v)`. -/
private def pushHalfEdgesM (fplus : Array (ℕ × ℕ × ℕ)) (b1 : Array (List (ℕ × ℕ × ℕ))) :
    TimeM ℕ (Array (List (ℕ × ℕ × ℕ))) :=
  let rec loop : ℕ → Array (List (ℕ × ℕ × ℕ)) → TimeM ℕ (Array (List (ℕ × ℕ × ℕ)))
    | 0, acc => pure acc
    | r + 1, acc => do
      TimeM.tick 3
      let f := fplus.size - 1 - r
      let t := fplus[f]!
      let e0 := triEdge t 0; let lo0 := min e0.1 e0.2; let hi0 := max e0.1 e0.2
      let acc1 := acc.set! hi0 ((f, 0, lo0) :: acc[hi0]!)
      let e1 := triEdge t 1; let lo1 := min e1.1 e1.2; let hi1 := max e1.1 e1.2
      let acc2 := acc1.set! hi1 ((f, 1, lo1) :: acc1[hi1]!)
      let e2 := triEdge t 2; let lo2 := min e2.1 e2.2; let hi2 := max e2.1 e2.2
      let acc3 := acc2.set! hi2 ((f, 2, lo2) :: acc2[hi2]!)
      loop r acc3
  loop fplus.size b1

/-- Move all entries from `b1[0..k-1]` into `b2[lo]` as `(f, e, hi)` so each `b2[lo]` is sorted
non-increasing in `hi`. -/
private def moveListToB2M (hi : ℕ) :
    List (ℕ × ℕ × ℕ) → Array (List (ℕ × ℕ × ℕ)) → TimeM ℕ (Array (List (ℕ × ℕ × ℕ)))
  | [], b2 => pure b2
  | (f, e, lo) :: rest, b2 => do
    TimeM.tick 1
    let b2' := b2.set! lo ((f, e, hi) :: b2[lo]!)
    moveListToB2M hi rest b2'

private def moveAllToB2M (k : ℕ) (b1 : Array (List (ℕ × ℕ × ℕ)))
    (b2 : Array (List (ℕ × ℕ × ℕ))) : TimeM ℕ (Array (List (ℕ × ℕ × ℕ))) :=
  let rec loop : ℕ → Array (List (ℕ × ℕ × ℕ)) → TimeM ℕ (Array (List (ℕ × ℕ × ℕ)))
    | 0, acc => pure acc
    | r + 1, acc => do
      TimeM.tick 1
      let hi := k - 1 - r
      let acc' ← moveListToB2M hi b1[hi]! acc
      loop r acc'
  loop k b2

/-- Pair adjacent equal-`hi` half-edges in a sorted bucket `b2[lo]`. -/
private def pairSortedListM (twins : Array (Option (ℕ × ℕ))) :
    List (ℕ × ℕ × ℕ) → TimeM ℕ (Array (Option (ℕ × ℕ)))
  | [] => pure twins
  | [_] => do TimeM.tick 1; pure twins
  | (f1, e1, h1) :: (f2, e2, h2) :: rest => do
    TimeM.tick 1
    if h1 = h2 then
      let twins1 := twins.set! (3 * f1 + e1) (some (f2, e2))
      let twins2 := twins1.set! (3 * f2 + e2) (some (f1, e1))
      pairSortedListM twins2 rest
    else
      pairSortedListM twins ((f2, e2, h2) :: rest)

private def pairAllBucketsM (k : ℕ) (b2 : Array (List (ℕ × ℕ × ℕ)))
    (twins : Array (Option (ℕ × ℕ))) : TimeM ℕ (Array (Option (ℕ × ℕ))) :=
  let rec loop : ℕ → Array (Option (ℕ × ℕ)) → TimeM ℕ (Array (Option (ℕ × ℕ)))
    | 0, acc => pure acc
    | r + 1, acc => do
      TimeM.tick 1
      let lo := k - 1 - r
      let acc' ← pairSortedListM acc b2[lo]!
      loop r acc'
  loop k twins

/-- Deterministic `O(k + fplus.size)` 2-pass bucket-sort half-edge twin matcher. For every half-edge
`he = 3 * f + e` (`f < fplus.size, e < 3`), sets `twins[he] = some (f', e')` iff `(f', e')` is the
unique opposite directed half-edge `(v, u)`, and `none` otherwise. -/
def buildHalfEdgeTwinsM (k : ℕ) (fplus : Array (ℕ × ℕ × ℕ)) :
    TimeM ℕ (Array (Option (ℕ × ℕ))) := do
  let b1_0 ← mkFillArrM k []
  let b1 ← pushHalfEdgesM fplus b1_0
  let b2_0 ← mkFillArrM k []
  let b2 ← moveAllToB2M k b1 b2_0
  let tw0 ← mkFillArrM (3 * fplus.size) none
  pairAllBucketsM k b2 tw0

private theorem array_set!_get! {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (hj : j < a.size) :
    (a.set! i v)[j]! = if i = j then v else a[j]! := by
  have hsz : (a.set! i v).size = a.size := by simp [Array.set!]
  rw [getElem!_pos (a.set! i v) j (by omega)]
  simp only [Array.set!, Array.getElem_setIfInBounds (hj := hj)]
  by_cases heq : i = j
  · simp [heq]
  · simp only [heq, ↓reduceIte, getElem!_pos a j hj]

private theorem sum_bucket_set! {α : Type*} (a : Array (List α)) (idx : ℕ) (x : α)
    (hidx : idx < a.size) :
    ((a.set! idx (x :: a[idx]!)).toList.map List.length).sum =
      (a.toList.map List.length).sum + 1 := by
  have hsum : ∀ (L : List (List α)) (i : ℕ) (hi : i < L.length),
      ((L.set i (x :: L[i])).map List.length).sum = (L.map List.length).sum + 1 := by
    intro L; induction L with
    | nil => intro i hi; simp at hi
    | cons hd tl ih =>
      intro i hi
      cases i with
      | zero => simp [List.set]; omega
      | succ i' =>
        simp only [List.set, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        have h := ih i' (by simpa using hi)
        omega
  have h1 : (a.set! idx (x :: a[idx]!)).toList =
      a.toList.set idx (x :: a.toList[idx]'(by simpa using hidx)) := by
    rw [Array.set!, Array.toList_setIfInBounds, getElem!_pos a idx hidx]; rfl
  rw [h1]
  exact hsum a.toList idx (by simpa using hidx)

/-- **Specification of `buildHalfEdgeTwinsM`**: runs in `≤ 4 * k + 12 * fplus.size` ticks and
matches every half-edge `(f, e)` with its exact opposite half-edge `(f', e')` whenever one exists
in `fplus`. -/
theorem buildHalfEdgeTwinsM_spec (k : ℕ) (fplus : Array (ℕ × ℕ × ℕ))
    (hbnd : ∀ f < fplus.size, fplus[f]!.1 < k ∧ fplus[f]!.2.1 < k ∧ fplus[f]!.2.2 < k ∧
      fplus[f]!.1 ≠ fplus[f]!.2.1 ∧ fplus[f]!.2.1 ≠ fplus[f]!.2.2 ∧
      fplus[f]!.2.2 ≠ fplus[f]!.1)
    (huniq : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, ∀ e₁ < 3, ∀ e₂ < 3,
      triEdge fplus[f₁]! e₁ = triEdge fplus[f₂]! e₂ → f₁ = f₂ ∧ e₁ = e₂) :
    let tw := (buildHalfEdgeTwinsM k fplus).ret
    (buildHalfEdgeTwinsM k fplus).time ≤ 4 * k + 12 * fplus.size ∧
    tw.size = 3 * fplus.size ∧
    ∀ f < fplus.size, ∀ e < 3,
      (∀ f' e', tw[3 * f + e]! = some (f', e') ↔
        f' < fplus.size ∧ e' < 3 ∧
        triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
      (tw[3 * f + e]! = none ↔
        ∀ f' < fplus.size, ∀ e' < 3,
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) := by
  have hkey_lt : ∀ f < fplus.size, ∀ e < 3,
      min (triEdge fplus[f]! e).1 (triEdge fplus[f]! e).2 < k ∧
      max (triEdge fplus[f]! e).1 (triEdge fplus[f]! e).2 < k ∧
      (triEdge fplus[f]! e).1 ≠ (triEdge fplus[f]! e).2 := by
    intro f hf e he
    have hb := hbnd f hf
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
      simp only [triEdge_eq] <;> omega
  have hpush_step : ∀ (acc : Array (List (ℕ × ℕ × ℕ))) (f e : ℕ),
      acc.size = k → f < fplus.size → e < 3 →
      let ed := triEdge fplus[f]! e; let lo := min ed.1 ed.2; let hi := max ed.1 ed.2
      let acc' := acc.set! hi ((f, e, lo) :: acc[hi]!)
      acc'.size = k ∧
      (acc'.toList.map List.length).sum = (acc.toList.map List.length).sum + 1 ∧
      ∀ h < k, ∀ x, x ∈ acc'[h]! ↔
        (h = hi ∧ x = (f, e, lo)) ∨ x ∈ acc[h]! := by
    intro acc f e hsz hf he
    dsimp only
    have hhi : max (triEdge fplus[f]! e).1 (triEdge fplus[f]! e).2 < acc.size := by
      rw [hsz]; exact (hkey_lt f hf e he).2.1
    refine ⟨by simp [Array.set!, hsz], sum_bucket_set! acc _ _ hhi, fun h hh x ↦ ?_⟩
    rw [array_set!_get! acc _ h _ (by omega)]
    split_ifs with heq
    · subst heq; simp [List.mem_cons]
    · constructor
      · exact Or.inr
      · rintro (⟨h0, _⟩ | hx)
        · exact (heq h0.symm).elim
        · exact hx
  have hpush_loop : ∀ (r : ℕ) (hr : r ≤ fplus.size) (acc : Array (List (ℕ × ℕ × ℕ))),
      acc.size = k →
      (acc.toList.map List.length).sum = 3 * (fplus.size - r) →
      (∀ hi < k, ∀ x, x ∈ acc[hi]! ↔
        x.1 < fplus.size - r ∧ x.2.1 < 3 ∧
        x.2.2 = min (triEdge fplus[x.1]! x.2.1).1 (triEdge fplus[x.1]! x.2.1).2 ∧
        hi = max (triEdge fplus[x.1]! x.2.1).1 (triEdge fplus[x.1]! x.2.1).2) →
      (∀ hi < k, acc[hi]!.Nodup) →
      let res := (pushHalfEdgesM.loop fplus r acc).ret
      (pushHalfEdgesM.loop fplus r acc).time = 3 * r ∧
      res.size = k ∧
      (res.toList.map List.length).sum = 3 * fplus.size ∧
      (∀ hi < k, ∀ x, x ∈ res[hi]! ↔
        x.1 < fplus.size ∧ x.2.1 < 3 ∧
        x.2.2 = min (triEdge fplus[x.1]! x.2.1).1 (triEdge fplus[x.1]! x.2.1).2 ∧
        hi = max (triEdge fplus[x.1]! x.2.1).1 (triEdge fplus[x.1]! x.2.1).2) ∧
      (∀ hi < k, res[hi]!.Nodup) := by
    intro r; induction r with
    | zero =>
      intro _ acc hsz hsum hmem hnd
      simp only [pushHalfEdgesM.loop, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero, mul_zero] at *
      exact ⟨trivial, hsz, hsum, hmem, hnd⟩
    | succ r ih =>
      intro hr acc hsz hsum hmem hnd
      set f := fplus.size - 1 - r
      have hf : f < fplus.size := by omega
      have h0 := hpush_step acc f 0 hsz hf (by omega)
      set acc1 := acc.set! (max (triEdge fplus[f]! 0).1 (triEdge fplus[f]! 0).2)
        ((f, 0, min (triEdge fplus[f]! 0).1 (triEdge fplus[f]! 0).2) ::
          acc[max (triEdge fplus[f]! 0).1 (triEdge fplus[f]! 0).2]!)
      have h1 := hpush_step acc1 f 1 h0.1 hf (by omega)
      set acc2 := acc1.set! (max (triEdge fplus[f]! 1).1 (triEdge fplus[f]! 1).2)
        ((f, 1, min (triEdge fplus[f]! 1).1 (triEdge fplus[f]! 1).2) ::
          acc1[max (triEdge fplus[f]! 1).1 (triEdge fplus[f]! 1).2]!)
      have h2 := hpush_step acc2 f 2 h1.1 hf (by omega)
      set acc3 := acc2.set! (max (triEdge fplus[f]! 2).1 (triEdge fplus[f]! 2).2)
        ((f, 2, min (triEdge fplus[f]! 2).1 (triEdge fplus[f]! 2).2) ::
          acc2[max (triEdge fplus[f]! 2).1 (triEdge fplus[f]! 2).2]!)
      have hmem3 : ∀ hi < k, ∀ x, x ∈ acc3[hi]! ↔
          x.1 < fplus.size - r ∧ x.2.1 < 3 ∧
          x.2.2 = min (triEdge fplus[x.1]! x.2.1).1 (triEdge fplus[x.1]! x.2.1).2 ∧
          hi = max (triEdge fplus[x.1]! x.2.1).1 (triEdge fplus[x.1]! x.2.1).2 := by
        intro hi hhi x
        rw [h2.2.2 hi hhi x, h1.2.2 hi hhi x, h0.2.2 hi hhi x, hmem hi hhi x]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1', h2', h3', h4'⟩)
          · exact ⟨by dsimp only [f]; omega, by change 2 < 3; omega, rfl, rfl⟩
          · exact ⟨by dsimp only [f]; omega, by change 1 < 3; omega, rfl, rfl⟩
          · exact ⟨by dsimp only [f]; omega, by change 0 < 3; omega, rfl, rfl⟩
          · exact ⟨by omega, h2', h3', h4'⟩
        · rintro ⟨hx1, hx2, hx3, hx4⟩
          by_cases hxf : x.1 = f
          · rcases x with ⟨xf, xe, xlo⟩
            dsimp only at hxf hx2 hx3 hx4
            subst hxf
            rcases (show xe = 0 ∨ xe = 1 ∨ xe = 2 by omega) with rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inl ⟨hx4, by simp [hx3]⟩))
            · exact Or.inr (Or.inl ⟨hx4, by simp [hx3]⟩)
            · exact Or.inl ⟨hx4, by simp [hx3]⟩
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, hx2, hx3, hx4⟩))
      have hnd3 : ∀ hi < k, acc3[hi]!.Nodup := by
        have hnd_step : ∀ (a : Array (List (ℕ × ℕ × ℕ))) (idx : ℕ) (x : ℕ × ℕ × ℕ),
            a.size = k → idx < k → (∀ hi < k, a[hi]!.Nodup) → x ∉ a[idx]! →
            ∀ hi < k, (a.set! idx (x :: a[idx]!))[hi]!.Nodup := by
          intro a idx x hasz hidx ha hx hi hhi
          rw [array_set!_get! a idx hi _ (by omega)]
          split_ifs with heq
          · subst heq; exact List.nodup_cons.mpr ⟨hx, ha idx hidx⟩
          · exact ha hi hhi
        have hnd1 : ∀ hi < k, acc1[hi]!.Nodup := hnd_step acc _ _ hsz
          (hkey_lt f hf 0 (by omega)).2.1 hnd (fun hm ↦ by
            have := (hmem _ (hkey_lt f hf 0 (by omega)).2.1 _).mp hm; omega)
        have hnd2 : ∀ hi < k, acc2[hi]!.Nodup := hnd_step acc1 _ _ h0.1
          (hkey_lt f hf 1 (by omega)).2.1 hnd1 (fun hm ↦ by
            rw [h0.2.2 _ (hkey_lt f hf 1 (by omega)).2.1 _] at hm
            rcases hm with ⟨_, hEq⟩ | hm
            · simp at hEq
            · have := (hmem _ (hkey_lt f hf 1 (by omega)).2.1 _).mp hm; omega)
        exact hnd_step acc2 _ _ h1.1 (hkey_lt f hf 2 (by omega)).2.1 hnd2 (fun hm ↦ by
          rw [h1.2.2 _ (hkey_lt f hf 2 (by omega)).2.1 _,
              h0.2.2 _ (hkey_lt f hf 2 (by omega)).2.1 _] at hm
          rcases hm with ⟨_, hEq⟩ | ⟨_, hEq⟩ | hm
          · simp at hEq
          · simp at hEq
          · have := (hmem _ (hkey_lt f hf 2 (by omega)).2.1 _).mp hm; omega)
      simp only [pushHalfEdgesM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      have hsum3 : (acc3.toList.map List.length).sum = 3 * (fplus.size - r) := by
        have hs0 := h0.2.1; have hs1 := h1.2.1; have hs2 := h2.2.1
        dsimp only [acc1, acc2, acc3] at hs0 hs1 hs2 ⊢; omega
      have hrec := ih (by omega) acc3 h2.1 hsum3 hmem3 hnd3
      exact ⟨by have := hrec.1; dsimp only [f, acc1, acc2, acc3] at this ⊢; omega, hrec.2⟩
  have hmove_list : ∀ (hi : ℕ) (L : List (ℕ × ℕ × ℕ)) (b2 : Array (List (ℕ × ℕ × ℕ))),
      b2.size = k → (∀ x ∈ L, x.2.2 < k) → L.Nodup →
      (∀ lo < k, b2[lo]!.Nodup) →
      (∀ lo < k, ∀ y ∈ b2[lo]!, y.2.2 ≤ hi ∧ (y.2.2 = hi → (y.1, y.2.1, lo) ∉ L)) →
      (∀ lo < k, b2[lo]!.Pairwise (fun a b ↦ b.2.2 ≤ a.2.2)) →
      let res := (moveListToB2M hi L b2).ret
      (moveListToB2M hi L b2).time = L.length ∧
      res.size = k ∧
      (res.toList.map List.length).sum = (b2.toList.map List.length).sum + L.length ∧
      (∀ lo < k, ∀ y, y ∈ res[lo]! ↔
        ((y.1, y.2.1, lo) ∈ L ∧ y.2.2 = hi) ∨ y ∈ b2[lo]!) ∧
      (∀ lo < k, res[lo]!.Nodup) ∧
      (∀ lo < k, ∀ y ∈ res[lo]!, y.2.2 ≤ hi) ∧
      (∀ lo < k, res[lo]!.Pairwise (fun a b ↦ b.2.2 ≤ a.2.2)) := by
    intro hi L; induction L with
    | nil =>
      intro b2 hsz _ _ hnd hlt hpw
      simp only [moveListToB2M, TimeM.time_pure, TimeM.ret_pure, List.length_nil, add_zero]
      exact ⟨trivial, hsz, trivial, fun _ _ _ ↦ by simp, hnd,
        fun lo hlo y hy ↦ (hlt lo hlo y hy).1, hpw⟩
    | cons hd tl ih =>
      intro b2 hsz hlo_lt hLnd hnd hlt hpw
      rcases hd with ⟨f, e, lo0⟩
      have hlo0 : lo0 < k := hlo_lt (f, e, lo0) (List.mem_cons_self ..)
      have hLnd_c := List.nodup_cons.mp hLnd
      set b2' := b2.set! lo0 ((f, e, hi) :: b2[lo0]!)
      have hb2'_sz : b2'.size = k := by simp [b2', hsz]
      have hb2'_sum : (b2'.toList.map List.length).sum = (b2.toList.map List.length).sum + 1 :=
        sum_bucket_set! b2 lo0 (f, e, hi) (by omega)
      have hb2'_mem : ∀ lo < k, ∀ y, y ∈ b2'[lo]! ↔
          (lo = lo0 ∧ y = (f, e, hi)) ∨ y ∈ b2[lo]! := by
        intro lo hlo y
        rw [array_set!_get! b2 lo0 lo _ (by omega)]
        split_ifs with heq
        · subst heq; simp [List.mem_cons]
        · constructor
          · exact Or.inr
          · rintro (⟨h0, _⟩ | hy)
            · exact (heq h0.symm).elim
            · exact hy
      have hb2'_nd : ∀ lo < k, b2'[lo]!.Nodup := by
        intro lo hlo
        rw [array_set!_get! b2 lo0 lo _ (by omega)]
        split_ifs with heq
        · subst heq
          refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, hnd lo0 hlo0⟩
          exact (hlt lo0 hlo0 (f, e, hi) hm).2 rfl (List.mem_cons_self ..)
        · exact hnd lo hlo
      have hb2'_lt : ∀ lo < k, ∀ y ∈ b2'[lo]!,
          y.2.2 ≤ hi ∧ (y.2.2 = hi → (y.1, y.2.1, lo) ∉ tl) := by
        intro lo hlo y hy
        rw [hb2'_mem lo hlo y] at hy
        rcases hy with ⟨rfl, rfl⟩ | hy
        · exact ⟨le_rfl, fun _ ↦ hLnd_c.1⟩
        · have h := hlt lo hlo y hy
          exact ⟨h.1, fun heq hm ↦ h.2 heq (List.mem_cons_of_mem _ hm)⟩
      have hb2'_pw : ∀ lo < k, b2'[lo]!.Pairwise (fun a b ↦ b.2.2 ≤ a.2.2) := by
        intro lo hlo
        rw [array_set!_get! b2 lo0 lo _ (by omega)]
        split_ifs with heq
        · subst heq
          exact List.pairwise_cons.mpr ⟨fun y hy ↦ (hlt lo0 hlo0 y hy).1, hpw lo0 hlo0⟩
        · exact hpw lo hlo
      simp only [moveListToB2M, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons]
      have hrec := ih b2' hb2'_sz (fun x hx ↦ hlo_lt x (List.mem_cons_of_mem _ hx))
        hLnd_c.2 hb2'_nd hb2'_lt hb2'_pw
      refine ⟨by have := hrec.1; dsimp only [b2'] at this ⊢; omega, hrec.2.1,
        by have := hrec.2.2.1; have hs := hb2'_sum; dsimp only [b2'] at this hs ⊢; omega,
        fun lo hlo y ↦ ?_, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2⟩
      rw [hrec.2.2.2.1 lo hlo y, hb2'_mem lo hlo y, List.mem_cons]
      constructor
      · rintro (⟨htl, rfl⟩ | ⟨rfl, rfl⟩ | hold)
        · exact Or.inl ⟨Or.inr htl, rfl⟩
        · exact Or.inl ⟨Or.inl rfl, rfl⟩
        · exact Or.inr hold
      · rintro (⟨hEq | htl, hy⟩ | hold)
        · rcases y with ⟨yf, ye, yh⟩
          simp only [Prod.mk.injEq] at hEq hy
          rcases hEq with ⟨rfl, rfl, rfl⟩; subst hy
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl ⟨htl, hy⟩
        · exact Or.inr (Or.inr hold)
  have hmove_all : ∀ (b1 : Array (List (ℕ × ℕ × ℕ))) (hb1_sz : b1.size = k)
      (hb1_mem : ∀ hi < k, ∀ x, x ∈ b1[hi]! ↔
        x.1 < fplus.size ∧ x.2.1 < 3 ∧
        x.2.2 = min (triEdge fplus[x.1]! x.2.1).1 (triEdge fplus[x.1]! x.2.1).2 ∧
        hi = max (triEdge fplus[x.1]! x.2.1).1 (triEdge fplus[x.1]! x.2.1).2)
      (hb1_nd : ∀ hi < k, b1[hi]!.Nodup)
      (r : ℕ) (hr : r ≤ k) (b2 : Array (List (ℕ × ℕ × ℕ))),
      b2.size = k →
      (∀ lo < k, ∀ y, y ∈ b2[lo]! ↔
        y.1 < fplus.size ∧ y.2.1 < 3 ∧ y.2.2 < k - r ∧
        lo = min (triEdge fplus[y.1]! y.2.1).1 (triEdge fplus[y.1]! y.2.1).2 ∧
        y.2.2 = max (triEdge fplus[y.1]! y.2.1).1 (triEdge fplus[y.1]! y.2.1).2) →
      (∀ lo < k, b2[lo]!.Nodup) →
      (∀ lo < k, b2[lo]!.Pairwise (fun a b ↦ b.2.2 ≤ a.2.2)) →
      let res := (moveAllToB2M.loop k b1 r b2).ret
      (moveAllToB2M.loop k b1 r b2).time = r + ((b1.toList.drop (k - r)).map List.length).sum ∧
      res.size = k ∧
      (res.toList.map List.length).sum =
        (b2.toList.map List.length).sum + ((b1.toList.drop (k - r)).map List.length).sum ∧
      (∀ lo < k, ∀ y, y ∈ res[lo]! ↔
        y.1 < fplus.size ∧ y.2.1 < 3 ∧
        lo = min (triEdge fplus[y.1]! y.2.1).1 (triEdge fplus[y.1]! y.2.1).2 ∧
        y.2.2 = max (triEdge fplus[y.1]! y.2.1).1 (triEdge fplus[y.1]! y.2.1).2) ∧
      (∀ lo < k, res[lo]!.Nodup) ∧
      (∀ lo < k, res[lo]!.Pairwise (fun a b ↦ b.2.2 ≤ a.2.2)) := by
    intro b1 hb1_sz hb1_mem hb1_nd r; induction r with
    | zero =>
      intro _ b2 hsz hmem hnd hpw
      have hdrop : b1.toList.drop (k - 0) = [] := by
        rw [Nat.sub_zero]; exact List.drop_of_length_le (by simpa using hb1_sz.le)
      simp only [moveAllToB2M.loop, TimeM.time_pure, TimeM.ret_pure, hdrop, List.map_nil,
        List.sum_nil, add_zero]
      refine ⟨trivial, hsz, trivial, fun lo hlo y ↦ ?_, hnd, hpw⟩
      rw [hmem lo hlo y]
      constructor
      · rintro ⟨h1, h2, _, h4, h5⟩; exact ⟨h1, h2, h4, h5⟩
      · rintro ⟨h1, h2, h4, h5⟩
        refine ⟨h1, h2, ?_, h4, h5⟩
        rw [Nat.sub_zero, h5]; exact (hkey_lt y.1 h1 y.2.1 h2).2.1
    | succ r ih =>
      intro hr b2 hsz hmem hnd hpw
      set hi0 := k - 1 - r
      have hhi0 : hi0 < k := by omega
      have hlo_lt : ∀ x ∈ b1[hi0]!, x.2.2 < k := by
        intro x hx
        have h := (hb1_mem hi0 hhi0 x).mp hx
        rw [h.2.2.1]; exact (hkey_lt x.1 h.1 x.2.1 h.2.1).1
      have hlt_hi0 : ∀ lo < k, ∀ y ∈ b2[lo]!,
          y.2.2 ≤ hi0 ∧ (y.2.2 = hi0 → (y.1, y.2.1, lo) ∉ b1[hi0]!) := by
        intro lo hlo y hy
        have h := (hmem lo hlo y).mp hy
        exact ⟨by omega, fun heq _ ↦ by omega⟩
      have hm := hmove_list hi0 b1[hi0]! b2 hsz hlo_lt (hb1_nd hi0 hhi0) hnd hlt_hi0 hpw
      set b2' := (moveListToB2M hi0 b1[hi0]! b2).ret
      have hb2'_mem : ∀ lo < k, ∀ y, y ∈ b2'[lo]! ↔
          y.1 < fplus.size ∧ y.2.1 < 3 ∧ y.2.2 < k - r ∧
          lo = min (triEdge fplus[y.1]! y.2.1).1 (triEdge fplus[y.1]! y.2.1).2 ∧
          y.2.2 = max (triEdge fplus[y.1]! y.2.1).1 (triEdge fplus[y.1]! y.2.1).2 := by
        intro lo hlo y
        rw [hm.2.2.2.1 lo hlo y, hb1_mem hi0 hhi0 (y.1, y.2.1, lo), hmem lo hlo y]
        constructor
        · rintro (⟨⟨h1, h2, h3, h4⟩, hy⟩ | ⟨h1, h2, h3, h4, h5⟩)
          · exact ⟨h1, h2, by omega, h3, by rw [hy]; exact h4⟩
          · exact ⟨h1, h2, by omega, h4, h5⟩
        · rintro ⟨h1, h2, h3, h4, h5⟩
          by_cases heq : y.2.2 = hi0
          · exact Or.inl ⟨⟨h1, h2, h4, by rw [← heq]; exact h5⟩, heq⟩
          · exact Or.inr ⟨h1, h2, by omega, h4, h5⟩
      have hrec := ih (by omega) b2' hm.2.1 hb2'_mem hm.2.2.2.2.1 hm.2.2.2.2.2.2
      have hdrop_eq : b1.toList.drop (k - (r + 1)) = b1[hi0]! :: b1.toList.drop (k - r) := by
        have hidx : k - (r + 1) = hi0 := by omega
        have hidx1 : hi0 + 1 = k - r := by omega
        rw [hidx, ← hidx1]
        have hlt_len : hi0 < b1.toList.length := by simpa [hb1_sz] using hhi0
        rw [List.drop_eq_getElem_cons hlt_len, getElem!_pos b1 hi0 (by omega)]; rfl
      simp only [moveAllToB2M.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      rw [hdrop_eq, List.map_cons, List.sum_cons]
      have h1 := hm.1; have h2 := hrec.1; have h3 := hm.2.2.1; have h4 := hrec.2.2.1
      dsimp only [hi0, b2'] at h1 h2 h3 h4 ⊢
      exact ⟨by omega, hrec.2.1, by omega, hrec.2.2.2⟩
  have hpair_list : ∀ (n : ℕ) (L : List (ℕ × ℕ × ℕ)), L.length ≤ n →
      ∀ (tw : Array (Option (ℕ × ℕ))),
      tw.size = 3 * fplus.size →
      L.Nodup →
      L.Pairwise (fun a b ↦ b.2.2 ≤ a.2.2) →
      (∀ x ∈ L, x.1 < fplus.size ∧ x.2.1 < 3) →
      (∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x.2.1 = y.2.1 → x = y) →
      (∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, x.2.2 = y.2.2 → y.2.2 = z.2.2 → x = y ∨ y = z ∨ x = z) →
      let res := (pairSortedListM tw L).ret
      (pairSortedListM tw L).time ≤ L.length ∧
      res.size = 3 * fplus.size ∧
      (∀ idx < 3 * fplus.size, (∀ x ∈ L, 3 * x.1 + x.2.1 ≠ idx) → res[idx]! = tw[idx]!) ∧
      (∀ x ∈ L,
        (∀ y ∈ L, y ≠ x → y.2.2 = x.2.2 → res[3 * x.1 + x.2.1]! = some (y.1, y.2.1)) ∧
        ((∀ y ∈ L, y ≠ x → y.2.2 ≠ x.2.2) → res[3 * x.1 + x.2.1]! = tw[3 * x.1 + x.2.1]!)) := by
    intro n; induction n with
    | zero =>
      intro L hL tw hsz _ _ _ _ _
      cases L with
      | nil =>
        simp only [pairSortedListM, TimeM.time_pure, TimeM.ret_pure, List.length_nil]
        exact ⟨le_rfl, hsz, fun _ _ _ ↦ trivial, fun _ h ↦ by simp at h⟩
      | cons _ _ => simp at hL
    | succ n ih =>
      intro L hL tw hsz hnd hpw hbd hfe h2max
      match L with
      | [] =>
        simp only [pairSortedListM, TimeM.time_pure, TimeM.ret_pure, List.length_nil]
        exact ⟨le_rfl, hsz, fun _ _ _ ↦ trivial, fun _ h ↦ by simp at h⟩
      | [x] =>
        simp only [pairSortedListM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
          TimeM.time_pure, TimeM.ret_pure, List.length_singleton]
        refine ⟨by omega, hsz, fun _ _ _ ↦ trivial, fun a ha ↦ ?_⟩
        rw [List.mem_singleton] at ha; subst ha
        exact ⟨fun y hy hne _ ↦ (hne (List.mem_singleton.mp hy)).elim, fun _ ↦ trivial⟩
      | (f1, e1, h1) :: (f2, e2, h2) :: rest =>
        simp only [pairSortedListM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
          List.length_cons] at hL ⊢
        have hx1 : (f1, e1, h1) ∈ (f1, e1, h1) :: (f2, e2, h2) :: rest := List.mem_cons_self ..
        have hx2 : (f2, e2, h2) ∈ (f1, e1, h1) :: (f2, e2, h2) :: rest :=
          List.mem_cons_of_mem _ (List.mem_cons_self ..)
        have hbd1 := hbd _ hx1; have hbd2 := hbd _ hx2
        dsimp only at hbd1 hbd2
        have hnd1 := List.nodup_cons.mp hnd
        have hnd2 := List.nodup_cons.mp hnd1.2
        have hpw1 := List.pairwise_cons.mp hpw
        have hpw2 := List.pairwise_cons.mp hpw1.2
        have hne12 : (f1, e1, h1) ≠ (f2, e2, h2) :=
          fun h ↦ hnd1.1 (by rw [h]; exact List.mem_cons_self ..)
        have hidx12 : 3 * f1 + e1 ≠ 3 * f2 + e2 := by
          intro h
          have hf_eq : f1 = f2 := by omega
          have he_eq : e1 = e2 := by omega
          exact hne12 (hfe _ hx1 _ hx2 hf_eq he_eq)
        by_cases hh : h1 = h2
        · subst hh
          simp only [↓reduceIte]
          set tw1 := tw.set! (3 * f1 + e1) (some (f2, e2))
          set tw2 := tw1.set! (3 * f2 + e2) (some (f1, e1))
          have htw1_sz : tw1.size = 3 * fplus.size := by simp [tw1, hsz]
          have htw2_sz : tw2.size = 3 * fplus.size := by simp [tw2, htw1_sz]
          have hrest_sub : ∀ z ∈ rest, z ∈ (f1, e1, h1) :: (f2, e2, h1) :: rest :=
            fun z hz ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
          have hrec := ih rest (by omega) tw2 htw2_sz hnd2.2 hpw2.2
            (fun z hz ↦ hbd z (hrest_sub z hz))
            (fun x hx y hy ↦ hfe x (hrest_sub x hx) y (hrest_sub y hy))
            (fun x hx y hy z hz ↦ h2max x (hrest_sub x hx) y (hrest_sub y hy) z (hrest_sub z hz))
          have hno_h1_rest : ∀ z ∈ rest, z.2.2 ≠ h1 := by
            intro z hz heq
            rcases h2max (f1, e1, h1) hx1 (f2, e2, h1) hx2 z (hrest_sub z hz) rfl
              (by dsimp only; omega) with h | h | h
            · exact hne12 h
            · exact hnd2.1 (by rw [h]; exact hz)
            · exact hnd1.1 (List.mem_cons_of_mem _ (by rw [h]; exact hz))
          have hno_idx_rest : ∀ z ∈ rest,
              3 * z.1 + z.2.1 ≠ 3 * f1 + e1 ∧ 3 * z.1 + z.2.1 ≠ 3 * f2 + e2 := by
            intro z hz
            have hbz := hbd z (hrest_sub z hz)
            constructor <;> intro heq
            · have := hfe z (hrest_sub z hz) _ hx1 (by dsimp only; omega) (by dsimp only; omega)
              exact hnd1.1 (List.mem_cons_of_mem _ (by rw [← this]; exact hz))
            · have := hfe z (hrest_sub z hz) _ hx2 (by dsimp only; omega) (by dsimp only; omega)
              exact hnd2.1 (by rw [← this]; exact hz)
          have htw2_get : ∀ idx < 3 * fplus.size,
              tw2[idx]! = if idx = 3 * f2 + e2 then some (f1, e1)
                else if idx = 3 * f1 + e1 then some (f2, e2) else tw[idx]! := by
            intro idx hidx
            rw [array_set!_get! tw1 (3 * f2 + e2) idx _ (by omega)]
            by_cases h2' : idx = 3 * f2 + e2
            · simp [h2']
            · simp only [h2', Ne.symm h2', ↓reduceIte]
              rw [array_set!_get! tw (3 * f1 + e1) idx _ (by omega)]
              by_cases h1' : idx = 3 * f1 + e1 <;> simp [h1', Ne.symm]
          refine ⟨by have := hrec.1; dsimp only [tw1, tw2] at this ⊢; omega, hrec.2.1, ?_, ?_⟩
          · intro idx hidx hnone
            have hstep := hrec.2.2.1 idx hidx (fun z hz ↦ hnone z (hrest_sub z hz))
            dsimp only [tw1, tw2] at hstep ⊢
            rw [hstep, htw2_get idx hidx]
            have h1' : idx ≠ 3 * f1 + e1 := (hnone _ hx1).symm
            have h2' : idx ≠ 3 * f2 + e2 := (hnone _ hx2).symm
            simp [h1', h2']
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · constructor
              · intro y hy hne hyh
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact (hne rfl).elim
                · rcases List.mem_cons.mp hy' with rfl | hyr
                  · have hstep := hrec.2.2.1 (3 * f1 + e1) (by omega)
                      (fun z hz ↦ (hno_idx_rest z hz).1)
                    dsimp only [tw1, tw2] at hstep ⊢
                    rw [hstep, htw2_get (3 * f1 + e1) (by omega)]
                    simp [hidx12]
                  · exact (hno_h1_rest y hyr hyh).elim
              · intro hnone
                have := hnone (f2, e2, h1) hx2 hne12.symm
                exact (this rfl).elim
            · rcases List.mem_cons.mp hx' with rfl | hxr
              · constructor
                · intro y hy hne hyh
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · have hstep := hrec.2.2.1 (3 * f2 + e2) (by omega)
                      (fun z hz ↦ (hno_idx_rest z hz).2)
                    dsimp only [tw1, tw2] at hstep ⊢
                    rw [hstep, htw2_get (3 * f2 + e2) (by omega)]
                    simp
                  · rcases List.mem_cons.mp hy' with rfl | hyr
                    · exact (hne rfl).elim
                    · exact (hno_h1_rest y hyr (by dsimp only at hyh; omega)).elim
                · intro hnone
                  have := hnone (f1, e1, h1) hx1 hne12
                  exact (this rfl).elim
              · constructor
                · intro y hy hne hyh
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact (hno_h1_rest x hxr hyh.symm).elim
                  · rcases List.mem_cons.mp hy' with rfl | hyr
                    · exact (hno_h1_rest x hxr (by dsimp only at hyh; omega)).elim
                    · exact (hrec.2.2.2 x hxr).1 y hyr hne hyh
                · intro hnone
                  have hstep := (hrec.2.2.2 x hxr).2
                    (fun y hyr hne ↦ hnone y (hrest_sub y hyr) hne)
                  dsimp only [tw1, tw2] at hstep ⊢
                  rw [hstep,
                    htw2_get (3 * x.1 + x.2.1) (by have := hbd x (hrest_sub x hxr); omega)]
                  have hno := hno_idx_rest x hxr
                  simp [hno.1, hno.2]
        · simp only [hh, ↓reduceIte]
          set L' := (f2, e2, h2) :: rest
          have hsub' : ∀ z ∈ L', z ∈ (f1, e1, h1) :: L' := fun z hz ↦ List.mem_cons_of_mem _ hz
          have hrec := ih L' (by simp [L']; omega) tw hsz hnd1.2 hpw1.2
            (fun z hz ↦ hbd z (hsub' z hz))
            (fun x hx y hy ↦ hfe x (hsub' x hx) y (hsub' y hy))
            (fun x hx y hy z hz ↦ h2max x (hsub' x hx) y (hsub' y hy) z (hsub' z hz))
          have hno_h1 : ∀ z ∈ L', z.2.2 ≠ h1 := by
            intro z hz heq
            rcases List.mem_cons.mp hz with rfl | hzr
            · exact hh heq.symm
            · have hle1 := hpw1.1 (f2, e2, h2) (List.mem_cons_self ..)
              have hle2 := hpw2.1 z hzr
              dsimp only at hle1 hle2; omega
          have hno_idx1 : ∀ z ∈ L', 3 * z.1 + z.2.1 ≠ 3 * f1 + e1 := by
            intro z hz heq
            have hbz := hbd z (hsub' z hz)
            have := hfe z (hsub' z hz) _ hx1 (by dsimp only; omega) (by dsimp only; omega)
            exact hnd1.1 (by rw [← this]; exact hz)
          have ht_step : 1 + (pairSortedListM tw L').time ≤ rest.length + 1 + 1 := by
            have := hrec.1
            dsimp only [L'] at this ⊢
            simp only [List.length_cons] at this
            omega
          refine ⟨ht_step, hrec.2.1,
            fun idx hidx hnone ↦ hrec.2.2.1 idx hidx (fun z hz ↦ hnone z (hsub' z hz)),
            fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨fun y hy hne hyh ↦ by
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact (hne rfl).elim
              · exact (hno_h1 y hy' hyh).elim,
              fun _ ↦ hrec.2.2.1 (3 * f1 + e1) (by omega) hno_idx1⟩
          · constructor
            · intro y hy hne hyh
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact (hno_h1 x hx' hyh.symm).elim
              · exact (hrec.2.2.2 x hx').1 y hy' hne hyh
            · intro hnone
              exact (hrec.2.2.2 x hx').2 (fun y hy' hne ↦ hnone y (hsub' y hy') hne)
  have hsum_nil : ∀ (L : List (List (ℕ × ℕ × ℕ))),
      (∀ l ∈ L, l = []) → (L.map List.length).sum = 0 := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro hnil
      rw [List.map_cons, List.sum_cons, hnil hd (List.mem_cons_self ..), List.length_nil, zero_add]
      exact ih (fun l hl ↦ hnil l (List.mem_cons_of_mem _ hl))
  simp only [buildHalfEdgeTwinsM, TimeM.time_bind, TimeM.ret_bind]
  have hm1 := mkFillArrM_spec k ([] : List (ℕ × ℕ × ℕ))
  set b1_0 := (mkFillArrM k ([] : List (ℕ × ℕ × ℕ))).ret
  have hb1_0_sum : (b1_0.toList.map List.length).sum = 0 := by
    apply hsum_nil
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi' : i < k := by simpa [hm1.2.1] using hi
    have := hm1.2.2 i hi'
    rw [getElem!_pos b1_0 i (by omega)] at this; exact this
  have hp1 := hpush_loop fplus.size le_rfl b1_0 hm1.2.1 (by simp [hb1_0_sum])
    (fun hi hhi x ↦ by rw [hm1.2.2 hi hhi]; simp)
    (fun hi hhi ↦ by rw [hm1.2.2 hi hhi]; simp)
  set b1 := (pushHalfEdgesM fplus b1_0).ret
  have hb1_sz : b1.size = k := hp1.2.1
  have hb1_sum : (b1.toList.map List.length).sum = 3 * fplus.size := hp1.2.2.1
  have hmv := hmove_all b1 hb1_sz hp1.2.2.2.1 hp1.2.2.2.2 k le_rfl b1_0 hm1.2.1
    (fun lo hlo y ↦ by rw [hm1.2.2 lo hlo]; simp)
    (fun lo hlo ↦ by rw [hm1.2.2 lo hlo]; simp)
    (fun lo hlo ↦ by rw [hm1.2.2 lo hlo]; simp)
  set b2 := (moveAllToB2M k b1 b1_0).ret
  have hb2_sz : b2.size = k := hmv.2.1
  have hb1_drop0 : b1.toList.drop (k - k) = b1.toList := by simp
  have hb2_sum : (b2.toList.map List.length).sum = 3 * fplus.size := by
    have h1 : (b2.toList.map List.length).sum =
        (b1_0.toList.map List.length).sum + ((b1.toList.drop (k - k)).map List.length).sum :=
      hmv.2.2.1
    rw [hb1_0_sum, hb1_drop0, zero_add, hb1_sum] at h1; exact h1
  have hm3 := mkFillArrM_spec (3 * fplus.size) (none : Option (ℕ × ℕ))
  set tw0 := (mkFillArrM (3 * fplus.size) (none : Option (ℕ × ℕ))).ret
  have hb2_props : ∀ lo < k,
      (∀ x ∈ b2[lo]!, x.1 < fplus.size ∧ x.2.1 < 3) ∧
      (∀ x ∈ b2[lo]!, ∀ y ∈ b2[lo]!, x.1 = y.1 → x.2.1 = y.2.1 → x = y) ∧
      (∀ x ∈ b2[lo]!, ∀ y ∈ b2[lo]!, ∀ z ∈ b2[lo]!,
        x.2.2 = y.2.2 → y.2.2 = z.2.2 → x = y ∨ y = z ∨ x = z) := by
    intro lo hlo
    refine ⟨fun x hx ↦ ?_, fun x hx y hy h1 h2 ↦ ?_, fun x hx y hy z hz hxy hyz ↦ ?_⟩
    · have h := (hmv.2.2.2.1 lo hlo x).mp hx; exact ⟨h.1, h.2.1⟩
    · have hxm := (hmv.2.2.2.1 lo hlo x).mp hx
      have hym := (hmv.2.2.2.1 lo hlo y).mp hy
      rcases x with ⟨xf, xe, xh⟩; rcases y with ⟨yf, ye, yh⟩
      dsimp only at h1 h2 hxm hym; subst h1; subst h2
      have : xh = yh := by rw [hxm.2.2.2, hym.2.2.2]
      subst this; rfl
    · have hxm := (hmv.2.2.2.1 lo hlo x).mp hx
      have hym := (hmv.2.2.2.1 lo hlo y).mp hy
      have hzm := (hmv.2.2.2.1 lo hlo z).mp hz
      have hpair : ∀ a, a ∈ b2[lo]! →
          triEdge fplus[a.1]! a.2.1 = (lo, a.2.2) ∨ triEdge fplus[a.1]! a.2.1 = (a.2.2, lo) := by
        intro a ha
        have ham := (hmv.2.2.2.1 lo hlo a).mp ha
        rcases le_total (triEdge fplus[a.1]! a.2.1).1 (triEdge fplus[a.1]! a.2.1).2 with hle | hle
        · left; apply Prod.ext
          · rw [ham.2.2.1, min_eq_left hle]
          · rw [ham.2.2.2, max_eq_right hle]
        · right; apply Prod.ext
          · rw [ham.2.2.2, max_eq_left hle]
          · rw [ham.2.2.1, min_eq_right hle]
      have hpair_eq : ∀ a b : ℕ × ℕ × ℕ, a.1 = b.1 ∧ a.2.1 = b.2.1 → a.2.2 = b.2.2 → a = b := by
        rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨h1, h2⟩ h3
        simp only [Prod.mk.injEq]; exact ⟨h1, h2, h3⟩
      rcases hpair x hx with hx' | hx' <;> rcases hpair y hy with hy' | hy' <;>
        rcases hpair z hz with hz' | hz'
      · exact Or.inl (hpair_eq x y (huniq x.1 hxm.1 y.1 hym.1 x.2.1 hxm.2.1 y.2.1 hym.2.1
          (by rw [hx', hy', hxy])) hxy)
      · exact Or.inl (hpair_eq x y (huniq x.1 hxm.1 y.1 hym.1 x.2.1 hxm.2.1 y.2.1 hym.2.1
          (by rw [hx', hy', hxy])) hxy)
      · exact Or.inr (Or.inr (hpair_eq x z (huniq x.1 hxm.1 z.1 hzm.1 x.2.1 hxm.2.1 z.2.1 hzm.2.1
          (by rw [hx', hz', hxy, hyz])) (by omega)))
      · exact Or.inr (Or.inl (hpair_eq y z (huniq y.1 hym.1 z.1 hzm.1 y.2.1 hym.2.1 z.2.1 hzm.2.1
          (by rw [hy', hz', hyz])) hyz))
      · exact Or.inr (Or.inl (hpair_eq y z (huniq y.1 hym.1 z.1 hzm.1 y.2.1 hym.2.1 z.2.1 hzm.2.1
          (by rw [hy', hz', hyz])) hyz))
      · exact Or.inr (Or.inr (hpair_eq x z (huniq x.1 hxm.1 z.1 hzm.1 x.2.1 hxm.2.1 z.2.1 hzm.2.1
          (by rw [hx', hz', hxy, hyz])) (by omega)))
      · exact Or.inl (hpair_eq x y (huniq x.1 hxm.1 y.1 hym.1 x.2.1 hxm.2.1 y.2.1 hym.2.1
          (by rw [hx', hy', hxy])) hxy)
      · exact Or.inl (hpair_eq x y (huniq x.1 hxm.1 y.1 hym.1 x.2.1 hxm.2.1 y.2.1 hym.2.1
          (by rw [hx', hy', hxy])) hxy)
  have hpair_all : ∀ (r : ℕ) (hr : r ≤ k) (tw : Array (Option (ℕ × ℕ))),
      tw.size = 3 * fplus.size →
      (∀ f < fplus.size, ∀ e < 3,
        let lo := min (triEdge fplus[f]! e).1 (triEdge fplus[f]! e).2
        if lo < k - r then
          (∀ f' e', tw[3 * f + e]! = some (f', e') ↔
            f' < fplus.size ∧ e' < 3 ∧
            triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
          (tw[3 * f + e]! = none ↔
            ∀ f' < fplus.size, ∀ e' < 3,
              triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
        else tw[3 * f + e]! = none) →
      let res := (pairAllBucketsM.loop k b2 r tw).ret
      (pairAllBucketsM.loop k b2 r tw).time ≤ r + ((b2.toList.drop (k - r)).map List.length).sum ∧
      res.size = 3 * fplus.size ∧
      ∀ f < fplus.size, ∀ e < 3,
        (∀ f' e', res[3 * f + e]! = some (f', e') ↔
          f' < fplus.size ∧ e' < 3 ∧
          triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
        (res[3 * f + e]! = none ↔
          ∀ f' < fplus.size, ∀ e' < 3,
            triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) := by
    intro r; induction r with
    | zero =>
      intro _ tw hsz hinv
      have hdrop : b2.toList.drop (k - 0) = [] := by
        rw [Nat.sub_zero]; exact List.drop_of_length_le (by simp [hb2_sz])
      simp only [pairAllBucketsM.loop, TimeM.time_pure, TimeM.ret_pure, hdrop, List.map_nil,
        List.sum_nil, add_zero]
      refine ⟨le_rfl, hsz, fun f hf e he ↦ ?_⟩
      have h := hinv f hf e he
      have hlo : min (triEdge fplus[f]! e).1 (triEdge fplus[f]! e).2 < k - 0 := by
        rw [Nat.sub_zero]; exact (hkey_lt f hf e he).1
      dsimp only at h
      simp only [hlo, ↓reduceIte] at h
      exact h
    | succ r ih =>
      intro hr tw hsz hinv
      set lo0 := k - 1 - r
      have hlo0 : lo0 < k := by omega
      have hp := hpair_list b2[lo0]!.length b2[lo0]! le_rfl tw hsz (hmv.2.2.2.2.1 lo0 hlo0)
        (hmv.2.2.2.2.2 lo0 hlo0) (hb2_props lo0 hlo0).1 (hb2_props lo0 hlo0).2.1
        (hb2_props lo0 hlo0).2.2
      set tw' := (pairSortedListM tw b2[lo0]!).ret
      have hinv' : ∀ f < fplus.size, ∀ e < 3,
          let lo := min (triEdge fplus[f]! e).1 (triEdge fplus[f]! e).2
          if lo < k - r then
            (∀ f' e', tw'[3 * f + e]! = some (f', e') ↔
              f' < fplus.size ∧ e' < 3 ∧
              triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
            (tw'[3 * f + e]! = none ↔
              ∀ f' < fplus.size, ∀ e' < 3,
                triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
          else tw'[3 * f + e]! = none := by
        intro f hf e he
        dsimp only
        set lo := min (triEdge fplus[f]! e).1 (triEdge fplus[f]! e).2
        set hi := max (triEdge fplus[f]! e).1 (triEdge fplus[f]! e).2
        by_cases hlo_eq : lo = lo0
        · have hlt_kr : lo < k - r := by omega
          simp only [hlt_kr, ↓reduceIte]
          have hx_mem : (f, e, hi) ∈ b2[lo0]! :=
            (hmv.2.2.2.1 lo0 hlo0 (f, e, hi)).mpr ⟨hf, he, hlo_eq.symm, rfl⟩
          have htw_none : tw[3 * f + e]! = none := by
            have h := hinv f hf e he
            have hnot : ¬(lo < k - (r + 1)) := by omega
            simpa [lo, hnot] using h
          have hopp_iff : ∀ f' e',
              (f' < fplus.size ∧ e' < 3 ∧
                triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ↔
              ((f', e', hi) ∈ b2[lo0]! ∧ (f', e', hi) ≠ (f, e, hi)) := by
            intro f' e'
            constructor
            · rintro ⟨hf', he', hed⟩
              have hlo' : lo0 = min (triEdge fplus[f']! e').1 (triEdge fplus[f']! e').2 := by
                rw [hed, min_comm, ← hlo_eq]
              have hhi' : hi = max (triEdge fplus[f']! e').1 (triEdge fplus[f']! e').2 := by
                rw [hed, max_comm]
              refine ⟨(hmv.2.2.2.1 lo0 hlo0 (f', e', hi)).mpr ⟨hf', he', hlo', hhi'⟩, ?_⟩
              intro hEq
              have h1 : f' = f := congrArg Prod.fst hEq
              have h2 : e' = e := congrArg (fun p ↦ p.2.1) hEq
              rw [h1, h2] at hed
              have hneq := (hkey_lt f hf e he).2.2
              have : (triEdge fplus[f]! e).1 = (triEdge fplus[f]! e).2 := congrArg Prod.fst hed
              exact hneq this
            · rintro ⟨hm', hne'⟩
              have h := (hmv.2.2.2.1 lo0 hlo0 (f', e', hi)).mp hm'
              dsimp only at h
              refine ⟨h.1, h.2.1, ?_⟩
              have hfe_ne : ¬(f' = f ∧ e' = e) := by
                rintro ⟨rfl, rfl⟩; exact hne' rfl
              have hdir_ne : triEdge fplus[f']! e' ≠ triEdge fplus[f]! e :=
                fun heq ↦ hfe_ne (huniq f' h.1 f hf e' h.2.1 e he heq)
              have hmin_eq : min (triEdge fplus[f']! e').1 (triEdge fplus[f']! e').2 =
                  min (triEdge fplus[f]! e).1 (triEdge fplus[f]! e).2 := by
                rw [← h.2.2.1, ← hlo_eq]
              have hmax_eq : max (triEdge fplus[f']! e').1 (triEdge fplus[f']! e').2 =
                  max (triEdge fplus[f]! e).1 (triEdge fplus[f]! e).2 := by
                rw [← h.2.2.2]
              rcases le_total (triEdge fplus[f]! e).1 (triEdge fplus[f]! e).2 with hle | hle <;>
                rcases le_total (triEdge fplus[f']! e').1 (triEdge fplus[f']! e').2 with hle' | hle'
              · exfalso; apply hdir_ne
                rw [min_eq_left hle, min_eq_left hle'] at hmin_eq
                rw [max_eq_right hle, max_eq_right hle'] at hmax_eq
                exact Prod.ext hmin_eq hmax_eq
              · rw [min_eq_left hle, min_eq_right hle'] at hmin_eq
                rw [max_eq_right hle, max_eq_left hle'] at hmax_eq
                exact Prod.ext hmax_eq hmin_eq
              · rw [min_eq_right hle, min_eq_left hle'] at hmin_eq
                rw [max_eq_left hle, max_eq_right hle'] at hmax_eq
                exact Prod.ext hmin_eq hmax_eq
              · exfalso; apply hdir_ne
                rw [min_eq_right hle, min_eq_right hle'] at hmin_eq
                rw [max_eq_left hle, max_eq_left hle'] at hmax_eq
                exact Prod.ext hmax_eq hmin_eq
          by_cases hex : ∃ f' e', (f', e', hi) ∈ b2[lo0]! ∧ (f', e', hi) ≠ (f, e, hi)
          · obtain ⟨f0, e0, hm0, hne0⟩ := hex
            have htw'_eq : tw'[3 * f + e]! = some (f0, e0) :=
              (hp.2.2.2 (f, e, hi) hx_mem).1 (f0, e0, hi) hm0 hne0 rfl
            constructor
            · intro f' e'
              rw [htw'_eq, Option.some.injEq, Prod.mk.injEq, hopp_iff]
              constructor
              · rintro ⟨rfl, rfl⟩; exact ⟨hm0, hne0⟩
              · rintro ⟨hm', hne'⟩
                rcases (hb2_props lo0 hlo0).2.2 (f, e, hi) hx_mem (f0, e0, hi) hm0
                  (f', e', hi) hm' rfl rfl with h | h | h
                · exact (hne0 h.symm).elim
                · simp only [Prod.mk.injEq] at h; exact ⟨h.1, h.2.1⟩
                · exact (hne' h.symm).elim
            · rw [htw'_eq]
              constructor
              · intro h; simp at h
              · intro hall
                have := (hopp_iff f0 e0).mpr ⟨hm0, hne0⟩
                exact (hall f0 this.1 e0 this.2.1 this.2.2).elim
          · push Not at hex
            have hno_partner : ∀ y ∈ b2[lo0]!, y ≠ (f, e, hi) → y.2.2 ≠ hi := by
              intro y hy hne hyh
              rcases y with ⟨yf, ye, yh⟩; dsimp only at hyh; subst hyh
              exact hne (hex yf ye hy)
            have htw'_eq : tw'[3 * f + e]! = none := by
              rw [(hp.2.2.2 (f, e, hi) hx_mem).2 hno_partner, htw_none]
            constructor
            · intro f' e'
              rw [htw'_eq, hopp_iff]
              exact ⟨fun h ↦ by simp at h, fun ⟨hm', hne'⟩ ↦ (hne' (hex f' e' hm')).elim⟩
            · rw [htw'_eq]
              exact ⟨fun _ f' hf' e' he' hed ↦ by
                have := (hopp_iff f' e').mp ⟨hf', he', hed⟩
                exact this.2 (hex f' e' this.1), fun _ ↦ rfl⟩
        · have hunch : tw'[3 * f + e]! = tw[3 * f + e]! := by
            apply hp.2.2.1 (3 * f + e) (by omega)
            intro x hx heq
            have hxm := (hmv.2.2.2.1 lo0 hlo0 x).mp hx
            have hf_eq : x.1 = f := by omega
            have he_eq : x.2.1 = e := by omega
            rw [hf_eq, he_eq] at hxm
            exact hlo_eq hxm.2.2.1.symm
          have h := hinv f hf e he
          dsimp only at h
          rw [hunch]
          by_cases hlt : lo < k - r
          · have hlt' : lo < k - (r + 1) := by omega
            simpa [lo, hlt, hlt'] using h
          · have hlt' : ¬(lo < k - (r + 1)) := by omega
            simpa [lo, hlt, hlt'] using h
      have hrec := ih (by omega) tw' hp.2.1 hinv'
      have hdrop_eq : b2.toList.drop (k - (r + 1)) = b2[lo0]! :: b2.toList.drop (k - r) := by
        have hidx : k - (r + 1) = lo0 := by omega
        have hidx1 : lo0 + 1 = k - r := by omega
        rw [hidx, ← hidx1]
        have hlt_len : lo0 < b2.toList.length := by simpa [hb2_sz] using hlo0
        rw [List.drop_eq_getElem_cons hlt_len, getElem!_pos b2 lo0 (by omega)]; rfl
      simp only [pairAllBucketsM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      rw [hdrop_eq, List.map_cons, List.sum_cons]
      have h1 := hp.1; have h2 := hrec.1
      dsimp only [lo0, tw'] at h1 h2 ⊢
      exact ⟨by omega, hrec.2⟩
  have hpa := hpair_all k le_rfl tw0 hm3.2.1 (fun f hf e he ↦ by
    simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceIte]
    exact hm3.2.2 (3 * f + e) (by omega))
  have hb2_drop0 : b2.toList.drop (k - k) = b2.toList := by simp
  refine ⟨?_, hpa.2.1, hpa.2.2⟩
  have ht1 : (mkFillArrM k ([] : List (ℕ × ℕ × ℕ))).time = k := hm1.1
  have ht2 : (pushHalfEdgesM fplus b1_0).time = 3 * fplus.size := hp1.1
  have ht4 : (moveAllToB2M k b1 b1_0).time = k + 3 * fplus.size := by
    have h := hmv.1; rw [hb1_drop0, hb1_sum] at h; exact h
  have ht5 : (mkFillArrM (3 * fplus.size) (none : Option (ℕ × ℕ))).time = 3 * fplus.size := hm3.1
  have ht6 : (pairAllBucketsM k b2 tw0).time ≤ k + 3 * fplus.size := by
    have h := hpa.1; rw [hb2_drop0, hb2_sum] at h; exact h
  omega

end

end Papers.arxiv_2007_08123
