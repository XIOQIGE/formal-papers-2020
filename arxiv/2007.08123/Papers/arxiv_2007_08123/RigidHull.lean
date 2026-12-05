module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMin
public import Papers.arxiv_2007_08123.LinearMax
public import Papers.arxiv_2007_08123.MaxHullDC
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic `O(m log m)` Rigid-Subset Lifted-Hull Structure (Lemma 1 / `lem:rigid`)

Formalizes **Lemma 1 (`lem:rigid`, `main.tex:67-70`)** of David Eppstein's
*Dynamic Products of Ranks* (`arXiv:2007.08123`): given any subset `S ⊆ P` of size `m = S.card`
in arbitrary (unsorted) order, we sort `S` by `x`-rank via deterministic `O(m log m)` merge sort
(`mergeSortPairsM`), build the deterministic minimum-product structure (`buildMinRigidM`), build
the deterministic Chan (2003) 3D lower convex hull (`buildMaxHullDCM`) and projective Kirkpatrick
point-location DAG (`buildMaxRigidFromTriM`) for the maximum-product structure, and obtain
deterministic `O(log m)` worst-case minimum and maximum product-of-ranks queries throughout any
update sequence for which `S` is rigid.

## Main definitions
* `mergeSortPairsM`: deterministic `O(m log m)` merge sort on `(origPt, rankPt)` pairs by
  `rankPt.1`.
* `RigidStruct`: combined deterministic rigid-subset structure holding `minDS` and `maxDS`.
* `buildRigidM`, `queryMinRigidStructM`, `queryMaxRigidStructM`: deterministic `O(m log m)` builder
  and `O(log m)` worst-case minimum/maximum query routines.

## Main results
* `mergeSortPairsM_spec`: exact permutation, strict `x`-sorting, and `O(m log m)` time bound.
* `buildRigidM_spec`: deterministic `O(m log m)` build time and `O(log m)` worst-case min/max
  query guarantees over `shiftedProduct a b`.
* `lem_rigid`: **Lemma 1 (`lem:rigid`, `main.tex:67-70`)**.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Deterministic `O(m log m)` merge sort (`mergeSortPairsM`) -/

/-- Split a list into two balanced halves by alternating elements (`1` tick per element). -/
def splitAltAuxM {α : Type*} :
    List α → List α → List α → TimeM ℕ (List α × List α)
  | [], a, b => pure (a, b)
  | [x], a, b => do
    TimeM.tick 1
    pure (x :: a, b)
  | x :: y :: rest, a, b => do
    TimeM.tick 2
    splitAltAuxM rest (x :: a) (y :: b)

private theorem splitAltAuxM_spec {α : Type*} :
    ∀ (l a b : List α),
      let res := splitAltAuxM l a b
      res.time = l.length ∧
      res.ret.1.length = a.length + (l.length + 1) / 2 ∧
      res.ret.2.length = b.length + l.length / 2 ∧
      (res.ret.1 ++ res.ret.2).Perm (l ++ a ++ b) := by
  intro l
  induction l using List.twoStepInduction with
  | nil =>
    intro a b
    simp [splitAltAuxM]
  | singleton x =>
    intro a b
    simp [splitAltAuxM]
  | cons_cons x y rest ih =>
    intro a b
    have hrec := ih (x :: a) (y :: b)
    dsimp only at hrec
    simp only [splitAltAuxM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons]
    refine ⟨by omega, by simp only [List.length_cons] at hrec; omega,
      by simp only [List.length_cons] at hrec; omega, ?_⟩
    refine hrec.2.2.2.trans ?_
    have h1 : (rest ++ (x :: a)) ++ (y :: b) = rest ++ (x :: (a ++ (y :: b))) := by
      simp [List.append_assoc]
    rw [h1]
    have h2 : (x :: y :: rest) ++ a ++ b = x :: (y :: (rest ++ (a ++ b))) := by
      simp [List.append_assoc]
    rw [h2]
    have h3 : (rest ++ (x :: (a ++ (y :: b)))).Perm (x :: (rest ++ (a ++ (y :: b)))) :=
      List.perm_middle
    refine h3.trans (List.Perm.cons x ?_)
    have h4 : (rest ++ (a ++ (y :: b))).Perm (y :: (rest ++ (a ++ b))) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_middle
    exact h4

/-- Merge two strictly `x`-sorted lists of `(origPt, rankPt)` pairs in linear time. -/
noncomputable def mergePairsM :
    List (Point2D × Point2D) → List (Point2D × Point2D) → TimeM ℕ (List (Point2D × Point2D))
  | [], ys => pure ys
  | xs, [] => pure xs
  | x :: xs, y :: ys => do
    TimeM.tick 1
    if x.2.1 ≤ y.2.1 then
      let r ← mergePairsM xs (y :: ys)
      pure (x :: r)
    else
      let r ← mergePairsM (x :: xs) ys
      pure (y :: r)

private theorem mergePairsM_spec :
    ∀ (xs ys : List (Point2D × Point2D)),
      xs.Pairwise (fun u v ↦ u.2.1 < v.2.1) →
      ys.Pairwise (fun u v ↦ u.2.1 < v.2.1) →
      (∀ u ∈ xs, ∀ v ∈ ys, u.2.1 ≠ v.2.1) →
      let res := mergePairsM xs ys
      res.time ≤ xs.length + ys.length ∧
      res.ret.Perm (xs ++ ys) ∧
      res.ret.Pairwise (fun u v ↦ u.2.1 < v.2.1) := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ hy _
    simp [mergePairsM, hy]
  | cons x xs ihx =>
    intro ys
    induction ys with
    | nil =>
      intro hx _ _
      simp [mergePairsM, hx]
    | cons y ys ihy =>
      intro hx hy hdisj
      have hxc := List.pairwise_cons.mp hx
      have hyc := List.pairwise_cons.mp hy
      have hne_xy : x.2.1 ≠ y.2.1 := hdisj x List.mem_cons_self y List.mem_cons_self
      simp only [mergePairsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      by_cases hle : x.2.1 ≤ y.2.1
      · simp only [hle, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
          TimeM.ret_pure, add_zero]
        have hlt_xy : x.2.1 < y.2.1 := lt_of_le_of_ne hle hne_xy
        have hrec := ihx (y :: ys) hxc.2 hy
          (fun u hu v hv ↦ hdisj u (List.mem_cons_of_mem _ hu) v hv)
        dsimp only at hrec
        refine ⟨by simp only [List.length_cons] at hrec ⊢; omega,
          hrec.2.1.cons x, List.pairwise_cons.mpr ⟨?_, hrec.2.2⟩⟩
        intro z hz
        rcases List.mem_append.mp (hrec.2.1.subset hz) with hz1 | hz2
        · exact hxc.1 z hz1
        · rcases List.mem_cons.mp hz2 with rfl | hz2'
          · exact hlt_xy
          · exact lt_trans hlt_xy (hyc.1 z hz2')
      · simp only [hle, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
          TimeM.ret_pure, add_zero]
        have hlt_yx : y.2.1 < x.2.1 := not_le.mp hle
        have hrec := ihy hx hyc.2
          (fun u hu v hv ↦ hdisj u hu v (List.mem_cons_of_mem _ hv))
        dsimp only at hrec
        refine ⟨by simp only [List.length_cons] at hrec ⊢; omega, ?_,
          List.pairwise_cons.mpr ⟨?_, hrec.2.2⟩⟩
        · exact (hrec.2.1.cons y).trans List.perm_middle.symm
        · intro z hz
          rcases List.mem_append.mp (hrec.2.1.subset hz) with hz1 | hz2
          · rcases List.mem_cons.mp hz1 with rfl | hz1'
            · exact hlt_yx
            · exact lt_trans hlt_yx (hxc.1 z hz1')
          · exact hyc.1 z hz2

/-- Fuel-indexed top-down deterministic merge sort on `(origPt, rankPt)` pairs by `rankPt.1`. -/
noncomputable def mergeSortAuxM :
    ℕ → List (Point2D × Point2D) → TimeM ℕ (List (Point2D × Point2D))
  | 0, xs => pure xs
  | d + 1, xs =>
    if xs.length ≤ 1 then
      pure xs
    else do
      let (l, r) ← splitAltAuxM xs [] []
      let sl ← mergeSortAuxM d l
      let sr ← mergeSortAuxM d r
      mergePairsM sl sr

private theorem pairwise_ne_of_perm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {l₁ l₂ : List α} (hp : l₁.Perm l₂) (h : l₂.Pairwise r) :
    l₁.Pairwise r := by
  induction hp with
  | nil => exact List.Pairwise.nil
  | cons x _ ih =>
    have hc := List.pairwise_cons.mp h
    exact List.pairwise_cons.mpr ⟨fun y hy ↦ hc.1 y (by exact ‹List.Perm _ _›.subset hy), ih hc.2⟩
  | swap x y l =>
    have h1 := List.pairwise_cons.mp h
    have h2 := List.pairwise_cons.mp h1.2
    refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, h2.2⟩⟩
    · rcases List.mem_cons.mp hz with hz_eq | hz'
      · rw [hz_eq]; exact hsym _ _ (h1.1 y List.mem_cons_self)
      · exact h2.1 z hz'
    · exact h1.1 z (List.mem_cons_of_mem _ hz)
  | trans _ _ ih1 ih2 => exact ih1 (ih2 h)

private theorem mergeSortAuxM_spec :
    ∀ (d : ℕ) (xs : List (Point2D × Point2D)),
      xs.length ≤ 2 ^ d →
      xs.Pairwise (fun u v ↦ u.2.1 ≠ v.2.1) →
      let res := mergeSortAuxM d xs
      res.time ≤ 2 * xs.length * d ∧
      res.ret.Perm xs ∧
      res.ret.Pairwise (fun u v ↦ u.2.1 < v.2.1) := by
  intro d; induction d with
  | zero =>
    intro xs hlen _
    simp only [mergeSortAuxM, TimeM.time_pure, TimeM.ret_pure, mul_zero, le_refl, true_and]
    refine ⟨List.Perm.refl _, ?_⟩
    cases xs with
    | nil => exact List.Pairwise.nil
    | cons x rest =>
      cases rest with
      | nil => exact List.pairwise_singleton _ _
      | cons _ _ => simp only [pow_zero, List.length_cons] at hlen; omega
  | succ k ih =>
    intro xs hlen hpw
    simp only [mergeSortAuxM]
    by_cases h1 : xs.length ≤ 1
    · simp only [h1, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
      refine ⟨Nat.zero_le _, List.Perm.refl _, ?_⟩
      cases xs with
      | nil => exact List.Pairwise.nil
      | cons x rest =>
        cases rest with
        | nil => exact List.pairwise_singleton _ _
        | cons _ _ => simp only [List.length_cons] at h1; omega
    · simp only [h1, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind]
      have hsp := splitAltAuxM_spec xs [] []
      dsimp only at hsp
      set l := (splitAltAuxM xs [] []).ret.1
      set r := (splitAltAuxM xs [] []).ret.2
      have hpow2 : xs.length ≤ 2 * 2 ^ k := by rwa [pow_succ'] at hlen
      have hll : l.length ≤ 2 ^ k := by simp only [List.length_nil, zero_add] at hsp; omega
      have hrl : r.length ≤ 2 ^ k := by simp only [List.length_nil, zero_add] at hsp; omega
      have hsum_lr : l.length + r.length = xs.length := by
        simp only [List.length_nil, zero_add] at hsp; omega
      have hperm_lr : (l ++ r).Perm xs := by simpa using hsp.2.2.2
      have hpw_lr : (l ++ r).Pairwise (fun u v ↦ u.2.1 ≠ v.2.1) :=
        pairwise_ne_of_perm (fun _ _ h ↦ h.symm) hperm_lr hpw
      rw [List.pairwise_append] at hpw_lr
      have hrecL := ih l hll hpw_lr.1
      have hrecR := ih r hrl hpw_lr.2.1
      dsimp only at hrecL hrecR
      set sl := (mergeSortAuxM k l).ret
      set sr := (mergeSortAuxM k r).ret
      have hdisj : ∀ u ∈ sl, ∀ v ∈ sr, u.2.1 ≠ v.2.1 := fun u hu v hv ↦
        hpw_lr.2.2 u (hrecL.2.1.subset hu) v (hrecR.2.1.subset hv)
      have hmg := mergePairsM_spec sl sr hrecL.2.2 hrecR.2.2 hdisj
      dsimp only at hmg
      refine ⟨?_, (hmg.2.1.trans (hrecL.2.1.append hrecR.2.1)).trans hperm_lr, hmg.2.2⟩
      have hsl_len : sl.length = l.length := hrecL.2.1.length_eq
      have hsr_len : sr.length = r.length := hrecR.2.1.length_eq
      have ht_sum : 2 * l.length * k + 2 * r.length * k + 2 * xs.length =
          2 * xs.length * (k + 1) := by
        calc 2 * l.length * k + 2 * r.length * k + 2 * xs.length
            = 2 * (l.length + r.length) * k + 2 * xs.length := by ring
          _ = 2 * xs.length * k + 2 * xs.length := by rw [hsum_lr]
          _ = 2 * xs.length * (k + 1) := by ring
      omega

/-- Deterministic `O(m log m)` merge sort on `(origPt, rankPt)` pairs by `rankPt.1`. -/
noncomputable def mergeSortPairsM (xs : List (Point2D × Point2D)) :
    TimeM ℕ (List (Point2D × Point2D)) :=
  mergeSortAuxM (Nat.log 2 xs.length + 1) xs

/-- Exact specification of `mergeSortPairsM`: runs in deterministic
`≤ 2 * xs.length * (Nat.log 2 xs.length + 1)` ticks and returns a strictly `x`-sorted permutation
whenever input pairs have pairwise distinct `x`-ranks. -/
theorem mergeSortPairsM_spec {xs : List (Point2D × Point2D)}
    (hpw : xs.Pairwise (fun u v ↦ u.2.1 ≠ v.2.1)) :
    (mergeSortPairsM xs).time ≤ 2 * xs.length * (Nat.log 2 xs.length + 1) ∧
    (mergeSortPairsM xs).ret.Perm xs ∧
    (mergeSortPairsM xs).ret.Pairwise (fun u v ↦ u.2.1 < v.2.1) :=
  mergeSortAuxM_spec (Nat.log 2 xs.length + 1) xs
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) xs.length).le hpw

/-! ### Section 2: Deterministic `O(m log m)` Rigid-Subset Structure & Lemma 1 (`lem_rigid`) -/

/-- Combined deterministic rigid-subset data structure answering both minimum and maximum
product-of-ranks queries in worst-case `O(log m)` time throughout any rigid update sequence. -/
structure RigidStruct where
  /-- Deterministic minimum-product lifted-hull query structure. -/
  minDS : MinRigidStruct
  /-- Deterministic maximum-product projective-diagram query structure. -/
  maxDS : MaxRigidStruct

/-- Build `RigidStruct` from an arbitrary (unsorted) list of `(origPt, rankPt)` pairs in
deterministic `O(m log m)` worst-case ticks via merge sort (`mergeSortPairsM`), linear-time
minimum hull (`buildMinRigidM`), maximal-chain scan (`maximalPairScanM`), Chan's (2003)
deterministic `O(k log k)` 3D lower hull (`buildMaxHullDCM`), and projective Kirkpatrick DAG
(`buildMaxRigidFromTriM`). -/
noncomputable def buildRigidM (pairs : List (Point2D × Point2D)) : TimeM ℕ RigidStruct := do
  let sorted ← mergeSortPairsM pairs
  let minDS ← buildMinRigidM sorted
  let (R, orig) ← maximalPairScanM sorted
  let tris ← buildMaxHullDCM R
  let maxDS ← buildMaxRigidFromTriM R orig tris
  pure { minDS, maxDS }

/-- Deterministic `O(log m)` minimum product-of-ranks query on `RigidStruct`. -/
noncomputable def queryMinRigidStructM (ds : RigidStruct) (a b : ℝ) : TimeM ℕ Point2D :=
  queryMinRigidM ds.minDS a b

/-- Deterministic `O(log m)` maximum product-of-ranks query on `RigidStruct`. -/
noncomputable def queryMaxRigidStructM (ds : RigidStruct) (a b : ℝ) : TimeM ℕ Point2D :=
  queryMaxRigidM ds.maxDS a b

/-- Complete deterministic specification of `buildRigidM`, `queryMinRigidStructM`, and
`queryMaxRigidStructM` on any nonempty list `pairs` with pairwise distinct `x`-ranks. -/
theorem buildRigidM_spec {pairs : List (Point2D × Point2D)} (hne : pairs ≠ [])
    (hpw : pairs.Pairwise (fun u v ↦ u.2.1 ≠ v.2.1)) :
    let ds := (buildRigidM pairs).ret
    (buildRigidM pairs).time ≤
      2050050 * pairs.length * (Nat.log 2 pairs.length + 1) + 50010 ∧
    ∀ a b : ℝ, (∀ pr ∈ pairs, a ≤ pr.2.1 ∧ b ≤ pr.2.2) →
      (queryMinRigidStructM ds a b).time ≤ 12 * Nat.log 2 pairs.length + 12 ∧
      (∃ rMin : Point2D, ((queryMinRigidStructM ds a b).ret, rMin) ∈ pairs ∧
        ∀ pr ∈ pairs, shiftedProduct a b rMin ≤ shiftedProduct a b pr.2) ∧
      (queryMaxRigidStructM ds a b).time ≤ 350 * Nat.log 2 pairs.length + 1500 ∧
      (∃ rMax : Point2D, ((queryMaxRigidStructM ds a b).ret, rMax) ∈ pairs ∧
        ∀ pr ∈ pairs, shiftedProduct a b pr.2 ≤ shiftedProduct a b rMax) := by
  have hsort := mergeSortPairsM_spec hpw
  set sorted := (mergeSortPairsM pairs).ret
  have hlen : sorted.length = pairs.length := hsort.2.1.length_eq
  have hne_s : sorted ≠ [] := fun h0 ↦ hne (List.Perm.nil_eq (h0 ▸ hsort.2.1)).symm
  have hmin := buildMinRigidM_spec sorted hne_s hsort.2.2
  dsimp only at hmin
  have hscan := maximalPairScanM_spec hne_s hsort.2.2
  dsimp only at hscan
  set R := (maximalPairScanM sorted).ret.1
  set orig := (maximalPairScanM sorted).ret.2
  have hR_le : R.size ≤ pairs.length := by omega
  have hlogR : Nat.log 2 R.size ≤ Nat.log 2 pairs.length := Nat.log_mono_right hR_le
  have hchan_time : (buildMaxHullDCM R).time ≤
    19 * pairs.length * (Nat.log 2 pairs.length + 1) := by
    by_cases h3 : 3 ≤ R.size
    · have hc := (buildMaxHullDCM_spec hscan.2.2.2.2.1 h3).1
      have hmul : 19 * R.size * (Nat.log 2 R.size + 1) ≤
          19 * pairs.length * (Nat.log 2 pairs.length + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 19 hR_le) (Nat.add_le_add_right hlogR 1)
      exact le_trans hc hmul
    · rw [buildMaxHullDCM_time_of_lt h3]; exact Nat.zero_le _
  have hchan_hull : 3 ≤ R.size → IsPerturbedLowerHull R (buildMaxHullDCM R).ret :=
    fun h3 ↦ (buildMaxHullDCM_spec hscan.2.2.2.2.1 h3).2
  have hmax := buildMaxRigidFromTriM_spec hscan.2.1 hscan.2.2.2.1 hscan.2.2.2.2.1 hchan_hull
  simp only [buildRigidM, queryMinRigidStructM, queryMaxRigidStructM, TimeM.time_bind,
    TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure, add_zero]
  refine ⟨?_, fun a b hbd ↦ ?_⟩
  · have ht1 : (mergeSortPairsM pairs).time ≤ 2 * pairs.length * (Nat.log 2 pairs.length + 1) :=
      hsort.1
    have ht2 : (buildMinRigidM sorted).time ≤ 2000020 * pairs.length + 5 := by
      rw [← hlen]; exact hmin.1
    have ht3 : (maximalPairScanM sorted).time ≤ 4 * pairs.length := by
      rw [← hlen]; exact hscan.1
    have ht4 : (buildMaxHullDCM R).time ≤ 19 * pairs.length * (Nat.log 2 pairs.length + 1) :=
      hchan_time
    have ht5 : (buildMaxRigidFromTriM R orig (buildMaxHullDCM R).ret).time ≤
        50000 * pairs.length + 50000 := by
      have := hmax.1; omega
    have hlog1 : 1 ≤ Nat.log 2 pairs.length + 1 := by omega
    have hlin : 2050024 * pairs.length ≤ 2050024 * pairs.length * (Nat.log 2 pairs.length + 1) :=
      Nat.le_mul_of_pos_right _ hlog1
    have hcomb : 2 * pairs.length * (Nat.log 2 pairs.length + 1) +
        19 * pairs.length * (Nat.log 2 pairs.length + 1) +
        2050024 * pairs.length * (Nat.log 2 pairs.length + 1) ≤
        2050050 * pairs.length * (Nat.log 2 pairs.length + 1) := by
      have : (2 + 19 + 2050024) * pairs.length * (Nat.log 2 pairs.length + 1) ≤
          2050050 * pairs.length * (Nat.log 2 pairs.length + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      linarith
    calc _ ≤ 2 * pairs.length * (Nat.log 2 pairs.length + 1) +
            ((2000020 * pairs.length + 5) + (4 * pairs.length +
              (19 * pairs.length * (Nat.log 2 pairs.length + 1) +
                (50000 * pairs.length + 50000)))) :=
          Nat.add_le_add ht1 (Nat.add_le_add ht2 (Nat.add_le_add ht3 (Nat.add_le_add ht4 ht5)))
      _ ≤ 2050050 * pairs.length * (Nat.log 2 pairs.length + 1) + 50010 := by omega
  · have hbd_s : ∀ pr ∈ sorted, a ≤ pr.2.1 ∧ b ≤ pr.2.2 := fun pr hpr ↦
      hbd pr (hsort.2.1.subset hpr)
    have hqm := hmin.2 a b hbd_s
    obtain ⟨rMin, hrMin_s, hrMin_le⟩ := hqm.2
    have hqM := hmax.2 a b (fun m hm ↦ hbd_s _ (hscan.2.2.2.2.2.1 m hm))
    obtain ⟨iStar, hiStar, hretM, hmax_R⟩ := hqM.2
    refine ⟨by rw [← hlen]; exact hqm.1,
      ⟨rMin, hsort.2.1.subset hrMin_s, fun pr hpr ↦ hrMin_le pr (hsort.2.1.symm.subset hpr)⟩,
      le_trans hqM.1 (by omega),
      ⟨R[iStar]!, hsort.2.1.subset (by rw [hretM]; exact hscan.2.2.2.2.2.1 iStar hiStar),
        fun pr hpr ↦ ?_⟩⟩
    obtain ⟨j, hj, hxj, hyj⟩ := hscan.2.2.2.2.2.2 pr (hsort.2.1.symm.subset hpr)
    have hpr_bd := hbd pr hpr
    have hdom_prod : shiftedProduct a b pr.2 ≤ shiftedProduct a b R[j]! :=
      shiftedProduct_mono hpr_bd.1 hpr_bd.2 hxj hyj
    exact le_trans hdom_prod (hmax_R j hj)

/-- **Lemma 1 (`lem:rigid`, `main.tex:67-70`)**:
Let `S ⊆ P` be any nonempty subset of size `m = S.card` in the product-of-ranks problem
(given in arbitrary unsorted order `xs` without duplicates). Then in deterministic `O(m log m)`
worst-case time (`≤ 2050050 * m * (Nat.log 2 m + 1) + 50010` ticks) we can build a data structure
`ds : RigidStruct` for `S` such that, throughout ANY update sequence `ops` for which `S` is rigid,
we can compute BOTH the element of `S` with the minimum product of ranks and the element of `S`
with the maximum product of ranks in deterministic `O(log m)` worst-case time per update. -/
theorem lem_rigid {P S : Finset Point2D} (hdist : HasDistinctCoords (P : Set Point2D))
    (hSP : S ⊆ P) (hSne : S.Nonempty)
    (xs : List Point2D) (hxs_nd : xs.Nodup) (hxs_set : ∀ p, p ∈ xs ↔ p ∈ S) :
    let pairs := xs.map (fun p ↦ (p, rankPair P p))
    let ds := (buildRigidM pairs).ret
    (buildRigidM pairs).time ≤
      2050050 * S.card * (Nat.log 2 S.card + 1) + 50010 ∧
    ∀ (ops : List UpdateOp), IsRigidSeq S ops →
      let P' := applyUpdates P ops
      S ⊆ P' ∧
      ∃ a b : ℝ,
        (queryMinRigidStructM ds a b).time ≤ 12 * Nat.log 2 S.card + 12 ∧
        (queryMinRigidStructM ds a b).ret ∈ S ∧
        (∀ q ∈ S, rankProduct P' (queryMinRigidStructM ds a b).ret ≤ rankProduct P' q) ∧
        (queryMaxRigidStructM ds a b).time ≤ 350 * Nat.log 2 S.card + 1500 ∧
        (queryMaxRigidStructM ds a b).ret ∈ S ∧
        (∀ q ∈ S, rankProduct P' q ≤ rankProduct P' (queryMaxRigidStructM ds a b).ret) := by
  dsimp only
  have hlen : xs.length = S.card := by
    classical
    have hto : xs.toFinset = S := by ext p; simp [hxs_set]
    rw [← hto, List.toFinset_card_of_nodup hxs_nd]
  have hne : xs.map (fun p ↦ (p, rankPair P p)) ≠ [] := by
    obtain ⟨p, hp⟩ := hSne
    intro hnil
    have hxs_nil : xs = [] := List.map_eq_nil_iff.mp hnil
    have := (hxs_set p).mpr hp
    simp [hxs_nil] at this
  have hpw : (xs.map (fun p ↦ (p, rankPair P p))).Pairwise (fun u v ↦ u.2.1 ≠ v.2.1) := by
    rw [List.pairwise_map]
    refine hxs_nd.imp_of_mem fun {u v} hu hv huv heq ↦ ?_
    have huP : u ∈ P := hSP ((hxs_set u).mp hu)
    have hvP : v ∈ P := hSP ((hxs_set v).mp hv)
    have hne1 : u.1 ≠ v.1 := fun h1 ↦ huv (hdist.1 huP hvP h1)
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact ne_of_lt (rankPair_fst_lt_of_fst_lt hvP hlt) heq
    · exact ne_of_gt (rankPair_fst_lt_of_fst_lt huP hgt) heq
  have hspec := buildRigidM_spec hne hpw
  dsimp only at hspec
  simp only [List.length_map, hlen] at hspec
  refine ⟨hspec.1, fun ops hrig ↦ ?_⟩
  obtain ⟨hsubP', a, b, hlt_ab, hprod_eq⟩ := rigidSeq_rank_shift hSP hrig
  refine ⟨hsubP', a, b, ?_⟩
  have hq := hspec.2 a b (fun pr hpr ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr
    have hpS := (hxs_set p).mp hp
    exact ⟨(hlt_ab p hpS).1.le, (hlt_ab p hpS).2.le⟩)
  obtain ⟨rMin, hrMin_mem, hrMin_opt⟩ := hq.2.1
  obtain ⟨pMin, hpMin_xs, hpMin_eq⟩ := List.mem_map.mp hrMin_mem
  simp only [Prod.mk.injEq] at hpMin_eq
  rcases hpMin_eq with ⟨hpMin_ret, hrMin_val⟩
  have hpMin_S : (queryMinRigidStructM
      (buildRigidM (xs.map (fun p ↦ (p, rankPair P p)))).ret a b).ret ∈ S :=
    hpMin_ret ▸ (hxs_set pMin).mp hpMin_xs
  obtain ⟨rMax, hrMax_mem, hrMax_opt⟩ := hq.2.2.2
  obtain ⟨pMax, hpMax_xs, hpMax_eq⟩ := List.mem_map.mp hrMax_mem
  simp only [Prod.mk.injEq] at hpMax_eq
  rcases hpMax_eq with ⟨hpMax_ret, hrMax_val⟩
  have hpMax_S : (queryMaxRigidStructM
      (buildRigidM (xs.map (fun p ↦ (p, rankPair P p)))).ret a b).ret ∈ S :=
    hpMax_ret ▸ (hxs_set pMax).mp hpMax_xs
  refine ⟨hq.1, hpMin_S, fun q hqS ↦ ?_, hq.2.2.1, hpMax_S, fun q hqS ↦ ?_⟩
  · have hle_real : (rankProduct (applyUpdates P ops)
        (queryMinRigidStructM
          (buildRigidM (xs.map (fun p ↦ (p, rankPair P p)))).ret a b).ret : ℝ) ≤
        (rankProduct (applyUpdates P ops) q : ℝ) := by
      rw [hprod_eq _ hpMin_S, hprod_eq q hqS, ← hpMin_ret, hrMin_val]
      exact hrMin_opt (q, rankPair P q) (List.mem_map.mpr ⟨q, (hxs_set q).mpr hqS, rfl⟩)
    exact_mod_cast hle_real
  · have hle_real : (rankProduct (applyUpdates P ops) q : ℝ) ≤
        (rankProduct (applyUpdates P ops)
          (queryMaxRigidStructM
            (buildRigidM (xs.map (fun p ↦ (p, rankPair P p)))).ret a b).ret : ℝ) := by
      rw [hprod_eq _ hpMax_S, hprod_eq q hqS, ← hpMax_ret, hrMax_val]
      exact hrMax_opt (q, rankPair P q) (List.mem_map.mpr ⟨q, (hxs_set q).mpr hqS, rfl⟩)
    exact_mod_cast hle_real

end

end Papers.arxiv_2007_08123
