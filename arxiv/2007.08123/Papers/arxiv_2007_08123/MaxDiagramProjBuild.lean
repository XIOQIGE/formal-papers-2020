module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxProjCell
public import Papers.arxiv_2007_08123.MaxProjAnnulus
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective Vertex Array, Boundary Tables & Cell-Polygon Emission for Max Power Diagrams

Constructs the projective vertex array `verts` (`6 + p + q' + C ≤ 4 * k + 4` vertices), the
per-site outgoing/incoming boundary tables (`outBdy`, `inBdyVert`), and the `k` convex CCW cell
polygons (`buildAllCellPolysM`) in deterministic `O(k)` time from `(R, fplus, twins, cc, hc)`.

Verifies coordinate injectivity (`verts[u]! = verts[v]! → u = v`), per-cell strict fan positivity
(`cellPoly_fanTris_pos`), exact `OpenTri` disjointness across all cell fan triangles, exact
coverage of `OpenTri Δ₁`, and exact net directed-edge cancellation of all interior bisectors and
boundary rays across the `k` cells, leaving precisely the CCW boundary `∂Δ₁` matching
`outerAnnulusTris`.

## Main definitions
* `computeBTopM`, `computeUpperHitsM`, `computeATopM`: bounding box `(A_top, B_top)`.
* `dedupLowerHypM`: deduplicated lower-hull hypotenuse vertices `H'_0..H'_{q'-1}` and index map.
* `assembleVertsM`: projective vertex array `Ω₀..Ω₂, V₀..V₂, B_0..B_{p-1}, H'_0..H'_{q'-1}, P_c`.
* `buildBdyTablesM`: `O(k)` outgoing/incoming hull-edge lookup tables per site.
* `buildCellPolyM`, `buildAllCellPolysM`: `O(k)` per-site CCW cell polygon construction.

## Main results
* `dedupLowerHypM_spec`, `assembleVertsM_spec`, `buildBdyTablesM_spec`.
* `buildAllCellPolysM_spec`: `O(k)` runtime, strict fan positivity, cell-vertex `ellMax`
  optimality, exact `OpenTri` disjointness, `OpenTri Δ₁` coverage, and exact `∂Δ₁` edge balance.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Bounding box, lower-hypotenuse deduplication, vertices & boundary tables -/

/-- Compute `B_top = max(R[0].2, max_c compVerts[c].2) + 1` in `compVerts.size + 1` ticks. -/
noncomputable def computeBTopM (R compVerts : Array Point2D) : TimeM ℕ ℝ :=
  let rec loop : ℕ → ℝ → TimeM ℕ ℝ
    | 0, acc => pure (acc + 1)
    | r + 1, acc => do
      TimeM.tick 1
      let c := compVerts.size - 1 - r
      loop r (max acc compVerts[c]!.2)
  do TimeM.tick 1; loop compVerts.size R[0]!.2

/-- Exact specification of `computeBTopM`. -/
theorem computeBTopM_spec (R compVerts : Array Point2D) :
    (computeBTopM R compVerts).time = compVerts.size + 1 ∧
    R[0]!.2 < (computeBTopM R compVerts).ret + 1 ∧
    ∀ c < compVerts.size, compVerts[c]!.2 < (computeBTopM R compVerts).ret + 1 := by
  have hloop : ∀ (r : ℕ) (hr : r ≤ compVerts.size) (acc : ℝ),
      (computeBTopM.loop compVerts r acc).time = r ∧
      acc + 1 ≤ (computeBTopM.loop compVerts r acc).ret ∧
      ∀ c, compVerts.size - r ≤ c → c < compVerts.size →
        compVerts[c]!.2 + 1 ≤ (computeBTopM.loop compVerts r acc).ret := by
    intro r; induction r with
    | zero =>
      intro _ acc
      simp only [computeBTopM.loop, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero]
      exact ⟨trivial, le_rfl, fun _ h1 h2 ↦ by omega⟩
    | succ r ih =>
      intro hr acc
      set c0 := compVerts.size - 1 - r
      have hrec := ih (by omega) (max acc compVerts[c0]!.2)
      simp only [computeBTopM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      refine ⟨by have := hrec.1; dsimp only [c0] at this; omega, ?_, fun c hc1 hc2 ↦ ?_⟩
      · have h1 := hrec.2.1; have := le_max_left acc compVerts[c0]!.2
        dsimp only [c0] at h1 this ⊢; linarith
      · by_cases heq : c = c0
        · rw [heq]
          have h1 := hrec.2.1; have := le_max_right acc compVerts[c0]!.2
          dsimp only [c0] at h1 this ⊢; linarith
        · exact hrec.2.2 c (by omega) hc2
  have h0 := hloop compVerts.size le_rfl R[0]!.2
  simp only [computeBTopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, Nat.sub_self,
    Nat.zero_le, true_imp_iff] at h0 ⊢
  exact ⟨by omega, by linarith [h0.2.1], fun c hc ↦ by linarith [h0.2.2 c hc]⟩

/-- Compute `hits[j] = upperHitA R[upper[j].u] R[upper[j].v] B_top` in `upper.size` ticks. -/
noncomputable def computeUpperHitsM (R : Array Point2D) (upper : Array HullEdge) (B_top : ℝ) :
    TimeM ℕ (Array ℝ) :=
  let rec loop : ℕ → Array ℝ → TimeM ℕ (Array ℝ)
    | 0, acc => pure acc
    | r + 1, acc => do
      TimeM.tick 1
      let j := upper.size - 1 - r
      let e := upper[j]!
      loop r (acc.push (upperHitA R[e.u]! R[e.v]! B_top))
  loop upper.size #[]

/-- Exact specification of `computeUpperHitsM`. -/
theorem computeUpperHitsM_spec (R : Array Point2D) (upper : Array HullEdge) (B_top : ℝ) :
    let hits := (computeUpperHitsM R upper B_top).ret
    (computeUpperHitsM R upper B_top).time = upper.size ∧
    hits.size = upper.size ∧
    ∀ j < upper.size, hits[j]! = upperHitA R[upper[j]!.u]! R[upper[j]!.v]! B_top := by
  have hloop : ∀ (r : ℕ) (hr : r ≤ upper.size) (acc : Array ℝ),
      acc.size = upper.size - r →
      (∀ j < acc.size, acc[j]! = upperHitA R[upper[j]!.u]! R[upper[j]!.v]! B_top) →
      let res := computeUpperHitsM.loop R upper B_top r acc
      res.time = r ∧ res.ret.size = upper.size ∧
      ∀ j < upper.size, res.ret[j]! = upperHitA R[upper[j]!.u]! R[upper[j]!.v]! B_top := by
    intro r; induction r with
    | zero =>
      intro _ acc hsz hacc
      simp only [computeUpperHitsM.loop, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero] at hsz ⊢
      exact ⟨trivial, hsz, fun j hj ↦ hacc j (by omega)⟩
    | succ r ih =>
      intro hr acc hsz hacc
      set j0 := upper.size - 1 - r
      set v := upperHitA R[upper[j0]!.u]! R[upper[j0]!.v]! B_top
      have hacc' : ∀ j < (acc.push v).size,
          (acc.push v)[j]! = upperHitA R[upper[j]!.u]! R[upper[j]!.v]! B_top := by
        intro j hj
        rw [getElem!_pos (acc.push v) j hj]; rw [Array.size_push] at hj
        by_cases hlt : j < acc.size
        · rw [Array.getElem_push_lt hlt, ← getElem!_pos acc j hlt]; exact hacc j hlt
        · have heq : j = acc.size := by omega
          subst heq; rw [Array.getElem_push_eq]
          have hj0 : acc.size = j0 := by omega
          rw [hj0]
      have hrec := ih (by omega) (acc.push v) (by simp [hsz]; omega) hacc'
      simp only [computeUpperHitsM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      refine ⟨by have := hrec.1; dsimp only [j0, v] at this; omega, hrec.2.1, hrec.2.2⟩
  exact hloop upper.size le_rfl #[] (by simp) (fun _ h ↦ by simp at h)

/-- Compute `A_top = max(R[k-1].1, max_c compVerts[c].1, max_j hits[j]) + 1` in
`compVerts.size + hits.size + 1` ticks. -/
noncomputable def computeATopM (R compVerts : Array Point2D) (hits : Array ℝ) : TimeM ℕ ℝ :=
  let rec loopC : ℕ → ℝ → TimeM ℕ ℝ
    | 0, acc => pure acc
    | r + 1, acc => do
      TimeM.tick 1
      let c := compVerts.size - 1 - r
      loopC r (max acc compVerts[c]!.1)
  let rec loopH : ℕ → ℝ → TimeM ℕ ℝ
    | 0, acc => pure (acc + 1)
    | r + 1, acc => do
      TimeM.tick 1
      let j := hits.size - 1 - r
      loopH r (max acc hits[j]!)
  do
    TimeM.tick 1
    let a1 ← loopC compVerts.size R[R.size - 1]!.1
    loopH hits.size a1

/-- Exact specification of `computeATopM`. -/
theorem computeATopM_spec (R compVerts : Array Point2D) (hits : Array ℝ) :
    let A := (computeATopM R compVerts hits).ret
    (computeATopM R compVerts hits).time = compVerts.size + hits.size + 1 ∧
    R[R.size - 1]!.1 < A + 1 ∧
    (∀ c < compVerts.size, compVerts[c]!.1 < A + 1) ∧
    (∀ j < hits.size, hits[j]! < A + 1) := by
  have hC : ∀ (r : ℕ) (hr : r ≤ compVerts.size) (acc : ℝ),
      (computeATopM.loopC compVerts r acc).time = r ∧
      acc ≤ (computeATopM.loopC compVerts r acc).ret ∧
      ∀ c, compVerts.size - r ≤ c → c < compVerts.size →
        compVerts[c]!.1 ≤ (computeATopM.loopC compVerts r acc).ret := by
    intro r; induction r with
    | zero =>
      intro _ acc
      simp only [computeATopM.loopC, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero]
      exact ⟨trivial, le_rfl, fun _ h1 h2 ↦ by omega⟩
    | succ r ih =>
      intro hr acc
      set c0 := compVerts.size - 1 - r
      have hrec := ih (by omega) (max acc compVerts[c0]!.1)
      simp only [computeATopM.loopC, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      refine ⟨by have := hrec.1; dsimp only [c0] at this; omega, ?_, fun c hc1 hc2 ↦ ?_⟩
      · exact le_trans (le_max_left _ _) hrec.2.1
      · by_cases heq : c = c0
        · rw [heq]; exact le_trans (le_max_right _ _) hrec.2.1
        · exact hrec.2.2 c (by omega) hc2
  have hH : ∀ (r : ℕ) (hr : r ≤ hits.size) (acc : ℝ),
      (computeATopM.loopH hits r acc).time = r ∧
      acc + 1 ≤ (computeATopM.loopH hits r acc).ret ∧
      ∀ j, hits.size - r ≤ j → j < hits.size →
        hits[j]! + 1 ≤ (computeATopM.loopH hits r acc).ret := by
    intro r; induction r with
    | zero =>
      intro _ acc
      simp only [computeATopM.loopH, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero]
      exact ⟨trivial, le_rfl, fun _ h1 h2 ↦ by omega⟩
    | succ r ih =>
      intro hr acc
      set j0 := hits.size - 1 - r
      have hrec := ih (by omega) (max acc hits[j0]!)
      simp only [computeATopM.loopH, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      refine ⟨by have := hrec.1; dsimp only [j0] at this; omega, ?_, fun j hj1 hj2 ↦ ?_⟩
      · have := hrec.2.1; have := le_max_left acc hits[j0]!
        dsimp only [j0] at *; linarith
      · by_cases heq : j = j0
        · rw [heq]; have := hrec.2.1; have := le_max_right acc hits[j0]!
          dsimp only [j0] at *; linarith
        · exact hrec.2.2 j (by omega) hj2
  have h1 := hC compVerts.size le_rfl R[R.size - 1]!.1
  have h2 := hH hits.size le_rfl (computeATopM.loopC compVerts compVerts.size R[R.size - 1]!.1).ret
  simp only [computeATopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, Nat.sub_self,
    Nat.zero_le, true_imp_iff] at h1 h2 ⊢
  refine ⟨by omega, by linarith [h1.2.1, h2.2.1],
    fun c hc ↦ by linarith [h1.2.2 c hc, h2.2.1],
    fun j hj ↦ by linarith [h2.2.2 j hj]⟩

/-- Deduplicate adjacent equal `lowerHypPt` along `lower` in `lower.size` ticks, returning
`(hypPts, lowerHypIdx)`. -/
noncomputable def dedupLowerHypM (R : Array Point2D) (lower : Array HullEdge) :
    TimeM ℕ (Array Point2D × Array ℕ) :=
  let rec loop : ℕ → Array Point2D → Array ℕ → TimeM ℕ (Array Point2D × Array ℕ)
    | 0, pts, idxs => pure (pts, idxs)
    | r + 1, pts, idxs => do
      TimeM.tick 1
      let j := lower.size - 1 - r
      let e := lower[j]!
      let H := lowerHypPt R[e.u]! R[e.v]!
      if 0 < pts.size && decide (pts[pts.size - 1]! = H) then
        loop r pts (idxs.push (pts.size - 1))
      else
        loop r (pts.push H) (idxs.push pts.size)
  loop lower.size #[] #[]

private theorem array_get!_push {α : Type*} [Inhabited α] (a : Array α) (v : α) (i : ℕ)
    (hi : i < (a.push v).size) :
    (a.push v)[i]! = if i < a.size then a[i]! else v := by
  rw [getElem!_pos (a.push v) i hi]
  rw [Array.size_push] at hi
  split_ifs with hlt
  · rw [Array.getElem_push_lt hlt, ← getElem!_pos a i hlt]
  · have heq : i = a.size := by omega
    subst heq; exact Array.getElem_push_eq

/-- Exact specification of `dedupLowerHypM` on a monotone lower-hull chain `lower`. -/
theorem dedupLowerHypM_spec {R : Array Point2D} {lower : Array HullEdge}
    (hchain : IsMaximalChain R.toList) (hpos : 0 < lower.size)
    (hord : ∀ j < lower.size, lower[j]!.u < lower[j]!.v ∧ lower[j]!.v < R.size)
    (hanti : ∀ j, j + 1 < lower.size →
      (lowerHypPt R[lower[j + 1]!.u]! R[lower[j + 1]!.v]!).1 ≤
        (lowerHypPt R[lower[j]!.u]! R[lower[j]!.v]!).1 ∧
      ((lowerHypPt R[lower[j + 1]!.u]! R[lower[j + 1]!.v]!).1 =
        (lowerHypPt R[lower[j]!.u]! R[lower[j]!.v]!).1 →
        lowerHypPt R[lower[j + 1]!.u]! R[lower[j + 1]!.v]! =
          lowerHypPt R[lower[j]!.u]! R[lower[j]!.v]!)) :
    let res := (dedupLowerHypM R lower).ret
    let hypPts := res.1
    let idx := res.2
    (dedupLowerHypM R lower).time = lower.size ∧
    idx.size = lower.size ∧
    0 < hypPts.size ∧ hypPts.size ≤ lower.size ∧
    (∀ j < lower.size, idx[j]! < hypPts.size ∧
      hypPts[idx[j]!]! = lowerHypPt R[lower[j]!.u]! R[lower[j]!.v]!) ∧
    idx[0]! = 0 ∧ idx[lower.size - 1]! = hypPts.size - 1 ∧
    (∀ j, j + 1 < lower.size →
      (idx[j + 1]! = idx[j]! ∧
        lowerHypPt R[lower[j + 1]!.u]! R[lower[j + 1]!.v]! =
          lowerHypPt R[lower[j]!.u]! R[lower[j]!.v]!) ∨
      (idx[j + 1]! = idx[j]! + 1 ∧
        (lowerHypPt R[lower[j + 1]!.u]! R[lower[j + 1]!.v]!).1 <
          (lowerHypPt R[lower[j]!.u]! R[lower[j]!.v]!).1)) ∧
    (∀ m < hypPts.size, ∃ j < lower.size, idx[j]! = m) ∧
    (∀ m, m + 1 < hypPts.size → (hypPts[m + 1]!).1 < (hypPts[m]!).1) ∧
    (∀ m < hypPts.size, 0 < (hypPts[m]!).1 ∧ (hypPts[m]!).1 < 1 ∧
      (hypPts[m]!).1 + (hypPts[m]!).2 = 1) := by
  have hH_props : ∀ j < lower.size,
      let H := lowerHypPt R[lower[j]!.u]! R[lower[j]!.v]!
      0 < H.1 ∧ H.1 < 1 ∧ H.1 + H.2 = 1 := by
    intro j hj
    have ho := hord j hj
    have hmc := hchain lower[j]!.u lower[j]!.v (by simpa using (by omega : lower[j]!.u < R.size))
      (by simpa using ho.2) ho.1
    simp only [Array.getElem_toList] at hmc
    rw [← getElem!_pos R lower[j]!.u (by omega), ← getElem!_pos R lower[j]!.v ho.2] at hmc
    have hdx : 0 < R[lower[j]!.v]!.1 - R[lower[j]!.u]!.1 := by linarith [hmc.1]
    have hdy : 0 < R[lower[j]!.u]!.2 - R[lower[j]!.v]!.2 := by linarith [hmc.2]
    have hS : 0 < (R[lower[j]!.v]!.1 - R[lower[j]!.u]!.1) +
        (R[lower[j]!.u]!.2 - R[lower[j]!.v]!.2) := by linarith
    refine ⟨div_pos hdx hS, ?_, ?_⟩
    · simp only [lowerHypPt_eq]; rw [div_lt_one hS]; linarith
    · simp only [lowerHypPt_eq]; rw [← add_div, div_self hS.ne']
  -- Main loop invariant:
  have hloop : ∀ (r : ℕ) (hr : r ≤ lower.size) (pts : Array Point2D) (idxs : Array ℕ),
      idxs.size = lower.size - r →
      pts.size ≤ idxs.size →
      (0 < idxs.size → 0 < pts.size ∧ idxs[0]! = 0 ∧ idxs[idxs.size - 1]! = pts.size - 1) →
      (∀ j < idxs.size, idxs[j]! < pts.size ∧
        pts[idxs[j]!]! = lowerHypPt R[lower[j]!.u]! R[lower[j]!.v]!) →
      (∀ j, j + 1 < idxs.size →
        (idxs[j + 1]! = idxs[j]! ∧
          lowerHypPt R[lower[j + 1]!.u]! R[lower[j + 1]!.v]! =
            lowerHypPt R[lower[j]!.u]! R[lower[j]!.v]!) ∨
        (idxs[j + 1]! = idxs[j]! + 1 ∧
          (lowerHypPt R[lower[j + 1]!.u]! R[lower[j + 1]!.v]!).1 <
            (lowerHypPt R[lower[j]!.u]! R[lower[j]!.v]!).1)) →
      (∀ m < pts.size, ∃ j < idxs.size, idxs[j]! = m) →
      (∀ m, m + 1 < pts.size → (pts[m + 1]!).1 < (pts[m]!).1) →
      let res := dedupLowerHypM.loop R lower r pts idxs
      res.time = r ∧ res.ret.2.size = lower.size ∧
      0 < res.ret.1.size ∧ res.ret.1.size ≤ lower.size ∧
      (∀ j < lower.size, res.ret.2[j]! < res.ret.1.size ∧
        res.ret.1[res.ret.2[j]!]! = lowerHypPt R[lower[j]!.u]! R[lower[j]!.v]!) ∧
      res.ret.2[0]! = 0 ∧ res.ret.2[lower.size - 1]! = res.ret.1.size - 1 ∧
      (∀ j, j + 1 < lower.size →
        (res.ret.2[j + 1]! = res.ret.2[j]! ∧
          lowerHypPt R[lower[j + 1]!.u]! R[lower[j + 1]!.v]! =
            lowerHypPt R[lower[j]!.u]! R[lower[j]!.v]!) ∨
        (res.ret.2[j + 1]! = res.ret.2[j]! + 1 ∧
          (lowerHypPt R[lower[j + 1]!.u]! R[lower[j + 1]!.v]!).1 <
            (lowerHypPt R[lower[j]!.u]! R[lower[j]!.v]!).1)) ∧
      (∀ m < res.ret.1.size, ∃ j < lower.size, res.ret.2[j]! = m) ∧
      (∀ m, m + 1 < res.ret.1.size → (res.ret.1[m + 1]!).1 < (res.ret.1[m]!).1) := by
    intro r; induction r with
    | zero =>
      intro _ pts idxs hsz hle hne hget hadj hsurj hdec
      simp only [dedupLowerHypM.loop, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero] at hsz ⊢
      have hne' := hne (by omega)
      refine ⟨trivial, hsz, hne'.1, by omega, fun j hj ↦ hget j (by omega),
        hne'.2.1, by rw [← hsz]; exact hne'.2.2, fun j hj ↦ hadj j (by omega),
        fun m hm ↦ by obtain ⟨j, hj, rfl⟩ := hsurj m hm; exact ⟨j, by omega, rfl⟩, hdec⟩
    | succ r ih =>
      intro hr pts idxs hsz hle hne hget hadj hsurj hdec
      set j0 := lower.size - 1 - r
      have hj0_eq : j0 = idxs.size := by omega
      set H := lowerHypPt R[lower[j0]!.u]! R[lower[j0]!.v]!
      simp only [dedupLowerHypM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      split_ifs with hif
      · have hsame : 0 < pts.size ∧ pts[pts.size - 1]! = H := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hif
          exact ⟨hif.1, hif.2⟩
        have hsz' : (idxs.push (pts.size - 1)).size = lower.size - r := by simp [hsz]; omega
        have hidx_pos : 0 < idxs.size := by omega
        have hne0 := hne hidx_pos
        have hrec := ih (by omega) pts (idxs.push (pts.size - 1)) hsz' (by simp; omega)
          (fun _ ↦ ⟨hsame.1,
            by
              rw [array_get!_push idxs _ 0 (by simp)]
              simp only [hidx_pos, ↓reduceIte, hne0.2.1],
            by
              rw [array_get!_push idxs _ _ (by simp)]
              simp only [Array.size_push, Nat.add_sub_cancel, lt_self_iff_false, ↓reduceIte]⟩)
          (fun j hj ↦ by
            rw [array_get!_push idxs _ j hj]; rw [Array.size_push] at hj
            split_ifs with hlt
            · exact hget j hlt
            · have heq : j = j0 := by omega
              subst heq; exact ⟨by omega, hsame.2⟩)
          (fun j hj ↦ by
            rw [Array.size_push] at hj
            by_cases hlt : j + 1 < idxs.size
            · rw [array_get!_push idxs _ (j + 1) (by simp; omega),
                array_get!_push idxs _ j (by simp; omega)]
              simp only [hlt, show j < idxs.size by omega, ↓reduceIte]
              exact hadj j hlt
            · have hj_eq : j = idxs.size - 1 := by omega
              have hj1_eq : j + 1 = j0 := by omega
              rw [array_get!_push idxs _ (j + 1) (by simp; omega),
                array_get!_push idxs _ j (by simp; omega)]
              simp only [hlt, show j < idxs.size by omega, ↓reduceIte]
              rw [hj_eq, hne0.2.2]
              refine Or.inl ⟨rfl, ?_⟩
              have hp := (hget (idxs.size - 1) (by omega)).2
              rw [hne0.2.2, hsame.2] at hp
              have hidx_succ : idxs.size - 1 + 1 = j0 := by omega
              rw [hidx_succ]; exact hp)
          (fun m hm ↦ by
            obtain ⟨j, hj, rfl⟩ := hsurj m hm
            exact ⟨j, by simp; omega,
              by rw [array_get!_push idxs _ j (by simp; omega)]; simp only [hj, ↓reduceIte]⟩)
          hdec
        exact ⟨by have := hrec.1; omega, hrec.2⟩
      · have hsame : ¬(0 < pts.size ∧ pts[pts.size - 1]! = H) := by
          intro h; apply hif
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨h.1, h.2⟩
        have hsz' : (idxs.push pts.size).size = lower.size - r := by simp [hsz]; omega
        have hdec' : ∀ m, m + 1 < (pts.push H).size →
            ((pts.push H)[m + 1]!).1 < ((pts.push H)[m]!).1 := by
          intro m hm; rw [Array.size_push] at hm
          rw [array_get!_push pts H (m + 1) (by simp; omega),
            array_get!_push pts H m (by simp; omega)]
          by_cases hlt : m + 1 < pts.size
          · simp only [hlt, show m < pts.size by omega, ↓reduceIte]; exact hdec m hlt
          · have hm_eq : m = pts.size - 1 := by omega
            have hpts_pos : 0 < pts.size := by omega
            have hidx_pos : 0 < idxs.size := by omega
            have hne0 := hne hidx_pos
            have hprev := (hget (idxs.size - 1) (by omega)).2
            rw [hne0.2.2] at hprev
            have ha := hanti (idxs.size - 1) (by omega)
            have hidx_succ : idxs.size - 1 + 1 = j0 := by omega
            rw [hidx_succ] at ha
            have hneq : pts[pts.size - 1]! ≠ H := fun he ↦ hsame ⟨hpts_pos, he⟩
            have hlt_x : H.1 < (pts[pts.size - 1]!).1 := by
              rw [hprev] at hneq ⊢
              rcases lt_or_eq_of_le ha.1 with hlt1 | heq1
              · exact hlt1
              · exact (hneq (ha.2 heq1).symm).elim
            simp only [hlt, show m < pts.size by omega, ↓reduceIte]
            rw [hm_eq]; exact hlt_x
        have hrec := ih (by omega) (pts.push H) (idxs.push pts.size) hsz' (by simp; omega)
          (fun _ ↦ ⟨by simp,
            by
              rw [array_get!_push idxs _ 0 (by simp)]
              by_cases h0 : 0 < idxs.size
              · simp only [h0, ↓reduceIte, (hne h0).2.1]
              · have hp0 : pts.size = 0 := by omega
                simp only [h0, ↓reduceIte, hp0],
            by
              rw [array_get!_push idxs _ _ (by simp)]
              simp only [Array.size_push, Nat.add_sub_cancel, lt_self_iff_false, ↓reduceIte]⟩)
          (fun j hj ↦ by
            rw [array_get!_push idxs _ j hj]; rw [Array.size_push] at hj
            split_ifs with hlt
            · have hg := hget j hlt
              refine ⟨by simp; omega, ?_⟩
              rw [array_get!_push pts H idxs[j]! (by simp; omega)]
              simp only [hg.1, ↓reduceIte, hg.2]
            · have heq : j = j0 := by omega
              subst heq
              refine ⟨by simp, ?_⟩
              rw [array_get!_push pts H pts.size (by simp)]
              simp only [lt_self_iff_false, ↓reduceIte]; rfl)
          (fun j hj ↦ by
            rw [Array.size_push] at hj
            by_cases hlt : j + 1 < idxs.size
            · rw [array_get!_push idxs _ (j + 1) (by simp; omega),
                array_get!_push idxs _ j (by simp; omega)]
              simp only [hlt, show j < idxs.size by omega, ↓reduceIte]
              exact hadj j hlt
            · have hj_eq : j = idxs.size - 1 := by omega
              have hj1_eq : j + 1 = j0 := by omega
              have hidx_pos : 0 < idxs.size := by omega
              have hne0 := hne hidx_pos
              rw [array_get!_push idxs _ (j + 1) (by simp; omega),
                array_get!_push idxs _ j (by simp; omega)]
              simp only [hlt, show j < idxs.size by omega, ↓reduceIte]
              rw [hj_eq, hne0.2.2]
              have hprev := (hget (idxs.size - 1) (by omega)).2
              rw [hne0.2.2] at hprev
              have ha := hanti (idxs.size - 1) (by omega)
              have hidx_succ : idxs.size - 1 + 1 = j0 := by omega
              rw [hidx_succ] at ha
              have hneq : pts[pts.size - 1]! ≠ H := fun he ↦ hsame ⟨hne0.1, he⟩
              rw [hprev] at hneq
              have hlt_x : H.1 < (lowerHypPt R[lower[idxs.size - 1]!.u]!
                  R[lower[idxs.size - 1]!.v]!).1 := by
                rcases lt_or_eq_of_le ha.1 with hlt1 | heq1
                · exact hlt1
                · exact (hneq (ha.2 heq1).symm).elim
              refine Or.inr ⟨by have := hne0.1; omega, ?_⟩
              rw [hidx_succ]; exact hlt_x)
          (fun m hm ↦ by
            rw [Array.size_push] at hm
            by_cases hlt : m < pts.size
            · obtain ⟨j, hj, rfl⟩ := hsurj m hlt
              exact ⟨j, by simp; omega,
                by rw [array_get!_push idxs _ j (by simp; omega)]; simp [hj]⟩
            · have heq : m = pts.size := by omega
              subst heq
              exact ⟨idxs.size, by simp,
                by rw [array_get!_push idxs _ idxs.size (by simp)]; simp⟩)
          hdec'
        exact ⟨by have := hrec.1; dsimp only [j0, H] at this; omega, hrec.2⟩
  have h0 := hloop lower.size le_rfl #[] #[] (by simp) (by simp) (fun h ↦ by simp at h)
    (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)
    (fun _ h ↦ by simp at h)
  dsimp only [dedupLowerHypM]
  refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
    h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.2,
    fun m hm ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := h0.2.2.2.2.2.2.2.2.1 m hm
  rw [(h0.2.2.2.2.1 j hj).2]
  exact hH_props j hj

/-- Assemble projective vertex array `#[Ω₀, Ω₁, Ω₂, V₀, V₁, V₂] ++ B ++ H' ++ P` in linear time. -/
noncomputable def assembleVertsM (A_top B_top : ℝ) (R : Array Point2D) (upper : Array HullEdge)
    (hypPts compVerts : Array Point2D) : TimeM ℕ (Array Point2D) :=
  let rec pushU : ℕ → Array Point2D → TimeM ℕ (Array Point2D)
    | 0, acc => pure acc
    | r + 1, acc => do
      TimeM.tick 1
      let j := upper.size - 1 - r
      let e := upper[j]!
      pushU r (acc.push (upperBdyPt A_top B_top R[e.u]! R[e.v]!))
  let rec pushH : ℕ → Array Point2D → TimeM ℕ (Array Point2D)
    | 0, acc => pure acc
    | r + 1, acc => do
      TimeM.tick 1
      let m := hypPts.size - 1 - r
      pushH r (acc.push hypPts[m]!)
  let rec pushP : ℕ → Array Point2D → TimeM ℕ (Array Point2D)
    | 0, acc => pure acc
    | r + 1, acc => do
      TimeM.tick 1
      let c := compVerts.size - 1 - r
      pushP r (acc.push (projQ A_top B_top compVerts[c]!))
  do
    TimeM.tick 6
    let v0 : Array Point2D := #[(-1, -1), (3, -1), (-1, 3), (0, 0), (1, 0), (0, 1)]
    let v1 ← pushU upper.size v0
    let v2 ← pushH hypPts.size v1
    pushP compVerts.size v2

/-- Exact specification of `assembleVertsM`: runtime, size, and exact coordinates across all 4
vertex bands. -/
theorem assembleVertsM_spec (A_top B_top : ℝ) (R : Array Point2D) (upper : Array HullEdge)
    (hypPts compVerts : Array Point2D) :
    let V := (assembleVertsM A_top B_top R upper hypPts compVerts).ret
    (assembleVertsM A_top B_top R upper hypPts compVerts).time =
      6 + upper.size + hypPts.size + compVerts.size ∧
    V.size = 6 + upper.size + hypPts.size + compVerts.size ∧
    V[0]! = (-1, -1) ∧ V[1]! = (3, -1) ∧ V[2]! = (-1, 3) ∧
    V[3]! = (0, 0) ∧ V[4]! = (1, 0) ∧ V[5]! = (0, 1) ∧
    (∀ j < upper.size,
      V[6 + j]! = upperBdyPt A_top B_top R[upper[j]!.u]! R[upper[j]!.v]!) ∧
    (∀ m < hypPts.size, V[6 + upper.size + m]! = hypPts[m]!) ∧
    (∀ c < compVerts.size,
      V[6 + upper.size + hypPts.size + c]! = projQ A_top B_top compVerts[c]!) := by
  have hU : ∀ (r : ℕ) (hr : r ≤ upper.size) (acc : Array Point2D),
      acc.size = 6 + (upper.size - r) →
      (let res := assembleVertsM.pushU A_top B_top R upper r acc
       res.time = r ∧ res.ret.size = 6 + upper.size ∧
       (∀ i < acc.size, res.ret[i]! = acc[i]!) ∧
       (∀ j, upper.size - r ≤ j → j < upper.size →
         res.ret[6 + j]! = upperBdyPt A_top B_top R[upper[j]!.u]! R[upper[j]!.v]!)) := by
    intro r; induction r with
    | zero =>
      intro _ acc hsz
      simp only [assembleVertsM.pushU, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero] at hsz ⊢
      exact ⟨trivial, hsz, fun _ _ ↦ trivial, fun _ h1 h2 ↦ by omega⟩
    | succ r ih =>
      intro hr acc hsz
      set j0 := upper.size - 1 - r
      set pt := upperBdyPt A_top B_top R[upper[j0]!.u]! R[upper[j0]!.v]!
      have hrec := ih (by omega) (acc.push pt) (by simp [hsz]; omega)
      simp only [assembleVertsM.pushU, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      refine ⟨by have := hrec.1; dsimp only [j0, pt] at this; omega, hrec.2.1,
        fun i hi ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
      · rw [hrec.2.2.1 i (by simp; omega), array_get!_push acc pt i (by simp; omega)]; simp [hi]
      · by_cases heq : j = j0
        · rw [heq]
          have h1 := hrec.2.2.1 acc.size (by simp)
          rw [array_get!_push acc pt acc.size (by simp)] at h1; simp only [lt_self_iff_false,
            ↓reduceIte] at h1
          have hidx : 6 + j0 = acc.size := by omega
          rw [hidx]; exact h1
        · exact hrec.2.2.2 j (by omega) hj2
  have hH : ∀ (r : ℕ) (hr : r ≤ hypPts.size) (acc : Array Point2D),
      acc.size = 6 + upper.size + (hypPts.size - r) →
      (let res := assembleVertsM.pushH hypPts r acc
       res.time = r ∧ res.ret.size = 6 + upper.size + hypPts.size ∧
       (∀ i < acc.size, res.ret[i]! = acc[i]!) ∧
       (∀ m, hypPts.size - r ≤ m → m < hypPts.size →
         res.ret[6 + upper.size + m]! = hypPts[m]!)) := by
    intro r; induction r with
    | zero =>
      intro _ acc hsz
      simp only [assembleVertsM.pushH, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero] at hsz ⊢
      exact ⟨trivial, hsz, fun _ _ ↦ trivial, fun _ h1 h2 ↦ by omega⟩
    | succ r ih =>
      intro hr acc hsz
      set m0 := hypPts.size - 1 - r
      have hrec := ih (by omega) (acc.push hypPts[m0]!) (by simp [hsz]; omega)
      simp only [assembleVertsM.pushH, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      refine ⟨by have := hrec.1; dsimp only [m0] at this; omega, hrec.2.1,
        fun i hi ↦ ?_, fun m hm1 hm2 ↦ ?_⟩
      · rw [hrec.2.2.1 i (by simp; omega), array_get!_push acc _ i (by simp; omega)]; simp [hi]
      · by_cases heq : m = m0
        · rw [heq]
          have h1 := hrec.2.2.1 acc.size (by simp)
          rw [array_get!_push acc _ acc.size (by simp)] at h1
          simp only [lt_self_iff_false, ↓reduceIte] at h1
          have hidx : 6 + upper.size + m0 = acc.size := by omega
          rw [hidx]; exact h1
        · exact hrec.2.2.2 m (by omega) hm2
  have hP : ∀ (r : ℕ) (hr : r ≤ compVerts.size) (acc : Array Point2D),
      acc.size = 6 + upper.size + hypPts.size + (compVerts.size - r) →
      (let res := assembleVertsM.pushP A_top B_top compVerts r acc
       res.time = r ∧ res.ret.size = 6 + upper.size + hypPts.size + compVerts.size ∧
       (∀ i < acc.size, res.ret[i]! = acc[i]!) ∧
       (∀ c, compVerts.size - r ≤ c → c < compVerts.size →
         res.ret[6 + upper.size + hypPts.size + c]! = projQ A_top B_top compVerts[c]!)) := by
    intro r; induction r with
    | zero =>
      intro _ acc hsz
      simp only [assembleVertsM.pushP, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero] at hsz ⊢
      exact ⟨trivial, hsz, fun _ _ ↦ trivial, fun _ h1 h2 ↦ by omega⟩
    | succ r ih =>
      intro hr acc hsz
      set c0 := compVerts.size - 1 - r
      have hrec := ih (by omega) (acc.push (projQ A_top B_top compVerts[c0]!))
        (by simp [hsz]; omega)
      simp only [assembleVertsM.pushP, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      refine ⟨by have := hrec.1; dsimp only [c0] at this; omega, hrec.2.1,
        fun i hi ↦ ?_, fun c hc1 hc2 ↦ ?_⟩
      · rw [hrec.2.2.1 i (by simp; omega), array_get!_push acc _ i (by simp; omega)]; simp [hi]
      · by_cases heq : c = c0
        · rw [heq]
          have h1 := hrec.2.2.1 acc.size (by simp)
          rw [array_get!_push acc _ acc.size (by simp)] at h1
          simp only [lt_self_iff_false, ↓reduceIte] at h1
          have hidx : 6 + upper.size + hypPts.size + c0 = acc.size := by omega
          rw [hidx]; exact h1
        · exact hrec.2.2.2 c (by omega) hc2
  set v0 : Array Point2D := #[(-1, -1), (3, -1), (-1, 3), (0, 0), (1, 0), (0, 1)]
  have s1 := hU upper.size le_rfl v0 (by simp [v0])
  set v1 := (assembleVertsM.pushU A_top B_top R upper upper.size v0).ret
  have s2 := hH hypPts.size le_rfl v1 (by simpa using s1.2.1)
  set v2 := (assembleVertsM.pushH hypPts hypPts.size v1).ret
  have s3 := hP compVerts.size le_rfl v2 (by simpa using s2.2.1)
  simp only [assembleVertsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, Nat.sub_self,
    Nat.zero_le, true_imp_iff] at s1 s2 s3 ⊢
  have hv0 : ∀ i < 6, (assembleVertsM.pushP A_top B_top compVerts compVerts.size v2).ret[i]! =
      v0[i]! := fun i hi ↦ by
    rw [s3.2.2.1 i (by rw [s2.2.1]; omega), s2.2.2.1 i (by rw [s1.2.1]; omega),
      s1.2.2.1 i (by simp [v0]; omega)]
  refine ⟨by
      have t1 := s1.1; have t2 := s2.1; have t3 := s3.1
      dsimp only [v0, v1, v2] at t1 t2 t3; omega,
    s3.2.1,
    by rw [hv0 0 (by omega)]; rfl, by rw [hv0 1 (by omega)]; rfl,
    by rw [hv0 2 (by omega)]; rfl, by rw [hv0 3 (by omega)]; rfl,
    by rw [hv0 4 (by omega)]; rfl, by rw [hv0 5 (by omega)]; rfl,
    fun j hj ↦ ?_, fun m hm ↦ ?_, fun c hc ↦ s3.2.2.2 c hc⟩
  · rw [s3.2.2.1 (6 + j) (by rw [s2.2.1]; omega), s2.2.2.1 (6 + j) (by rw [s1.2.1]; omega)]
    exact s1.2.2.2 j hj
  · rw [s3.2.2.1 (6 + upper.size + m) (by rw [s2.2.1]; omega)]
    exact s2.2.2.2 m hm

/-- Build `O(k)` per-site boundary lookup tables `(outBdy, inBdyVert)`:
- `outBdy[i] = some (f_out, e_out, v_out)` for boundary sites `i` (outgoing unmatched edge and its
  projective boundary vertex index); `none` for interior sites.
- `inBdyVert[i] = some v_in` for boundary sites `i` (incoming unmatched edge's boundary vertex
  index); `none` for interior sites. -/
def buildBdyTablesM (k : ℕ) (upper lower : Array HullEdge) (lowerHypIdx : Array ℕ) :
    TimeM ℕ (Array (Option (ℕ × ℕ × ℕ)) × Array (Option ℕ)) :=
  let rec mkOut : ℕ → Array (Option (ℕ × ℕ × ℕ)) → TimeM ℕ (Array (Option (ℕ × ℕ × ℕ)))
    | 0, acc => pure acc
    | r + 1, acc => do TimeM.tick 1; mkOut r (acc.push none)
  let rec mkIn : ℕ → Array (Option ℕ) → TimeM ℕ (Array (Option ℕ))
    | 0, acc => pure acc
    | r + 1, acc => do TimeM.tick 1; mkIn r (acc.push none)
  let rec scanU : ℕ → Array (Option (ℕ × ℕ × ℕ)) → Array (Option ℕ) →
      TimeM ℕ (Array (Option (ℕ × ℕ × ℕ)) × Array (Option ℕ))
    | 0, ob, ib => pure (ob, ib)
    | r + 1, ob, ib => do
      TimeM.tick 2
      let j := upper.size - 1 - r
      let e := upper[j]!
      let vtx := 6 + j
      scanU r (ob.set! e.u (some (e.face, e.edge, vtx))) (ib.set! e.v (some vtx))
  let rec scanL : ℕ → Array (Option (ℕ × ℕ × ℕ)) → Array (Option ℕ) →
      TimeM ℕ (Array (Option (ℕ × ℕ × ℕ)) × Array (Option ℕ))
    | 0, ob, ib => pure (ob, ib)
    | r + 1, ob, ib => do
      TimeM.tick 2
      let j := lower.size - 1 - r
      let e := lower[j]!
      let vtx := 6 + upper.size + lowerHypIdx[j]!
      scanL r (ob.set! e.u (some (e.face, e.edge, vtx))) (ib.set! e.v (some vtx))
  do
    let ob0 ← mkOut k #[]
    let ib0 ← mkIn k #[]
    let (ob1, ib1) ← scanU upper.size ob0 ib0
    scanL lower.size ob1 ib1

private theorem array_set!_get!_p {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (hj : j < a.size) : (a.set! i v)[j]! = if i = j then v else a[j]! := by
  have hsz : (a.set! i v).size = a.size := by simp [Array.set!]
  rw [getElem!_pos (a.set! i v) j (by omega)]
  simp only [Array.set!, Array.getElem_setIfInBounds (hj := hj)]
  by_cases heq : i = j
  · simp [heq]
  · simp only [heq, ↓reduceIte, getElem!_pos a j hj]

/-- Exact specification of `buildBdyTablesM`: when `upper` and `lower` have disjoint vertex sets
except at `0` and `k - 1`, `outBdy` and `inBdyVert` record the exact unique outgoing and incoming
boundary edge for every boundary site `i < k`, and `none` for every interior site. -/
theorem buildBdyTablesM_spec {k : ℕ} {upper lower : Array HullEdge} {lowerHypIdx : Array ℕ}
    (hu_in : ∀ j < upper.size, upper[j]!.u < k ∧ upper[j]!.v < k)
    (hl_in : ∀ j < lower.size, lower[j]!.u < k ∧ lower[j]!.v < k)
    (hu_u_inj : ∀ j₁ < upper.size, ∀ j₂ < upper.size, upper[j₁]!.u = upper[j₂]!.u → j₁ = j₂)
    (hu_v_inj : ∀ j₁ < upper.size, ∀ j₂ < upper.size, upper[j₁]!.v = upper[j₂]!.v → j₁ = j₂)
    (hl_u_inj : ∀ j₁ < lower.size, ∀ j₂ < lower.size, lower[j₁]!.u = lower[j₂]!.u → j₁ = j₂)
    (hl_v_inj : ∀ j₁ < lower.size, ∀ j₂ < lower.size, lower[j₁]!.v = lower[j₂]!.v → j₁ = j₂)
    (hdisj_u : ∀ j₁ < upper.size, ∀ j₂ < lower.size, upper[j₁]!.u ≠ lower[j₂]!.u)
    (hdisj_v : ∀ j₁ < upper.size, ∀ j₂ < lower.size, upper[j₁]!.v ≠ lower[j₂]!.v) :
    let res := (buildBdyTablesM k upper lower lowerHypIdx).ret
    (buildBdyTablesM k upper lower lowerHypIdx).time =
      2 * k + 2 * upper.size + 2 * lower.size ∧
    res.1.size = k ∧ res.2.size = k ∧
    (∀ j < upper.size,
      res.1[upper[j]!.u]! = some (upper[j]!.face, upper[j]!.edge, 6 + j) ∧
      res.2[upper[j]!.v]! = some (6 + j)) ∧
    (∀ j < lower.size,
      res.1[lower[j]!.u]! =
        some (lower[j]!.face, lower[j]!.edge, 6 + upper.size + lowerHypIdx[j]!) ∧
      res.2[lower[j]!.v]! = some (6 + upper.size + lowerHypIdx[j]!)) ∧
    (∀ i < k,
      (∀ j < upper.size, upper[j]!.u ≠ i) → (∀ j < lower.size, lower[j]!.u ≠ i) →
      res.1[i]! = none) ∧
    (∀ i < k,
      (∀ j < upper.size, upper[j]!.v ≠ i) → (∀ j < lower.size, lower[j]!.v ≠ i) →
      res.2[i]! = none) := by
  have hmkO : ∀ (r : ℕ) (acc : Array (Option (ℕ × ℕ × ℕ))),
      (∀ i < acc.size, acc[i]! = none) →
      (buildBdyTablesM.mkOut r acc).time = r ∧
      (buildBdyTablesM.mkOut r acc).ret.size = acc.size + r ∧
      ∀ i < acc.size + r, (buildBdyTablesM.mkOut r acc).ret[i]! = none := by
    intro r; induction r with
    | zero =>
      intro acc h
      simp only [buildBdyTablesM.mkOut, TimeM.time_pure, TimeM.ret_pure, add_zero]
      exact ⟨trivial, trivial, h⟩
    | succ r ih =>
      intro acc h
      have hp : ∀ i < (acc.push none).size, (acc.push none)[i]! = none := fun i hi ↦ by
        rw [array_get!_push acc none i hi]; split_ifs with hlt
        · exact h i hlt
        · rfl
      have hrec := ih (acc.push none) hp
      simp only [buildBdyTablesM.mkOut, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
        Array.size_push] at hrec ⊢
      exact ⟨by omega, by omega, fun i hi ↦ hrec.2.2 i (by omega)⟩
  have hmkI : ∀ (r : ℕ) (acc : Array (Option ℕ)),
      (∀ i < acc.size, acc[i]! = none) →
      (buildBdyTablesM.mkIn r acc).time = r ∧
      (buildBdyTablesM.mkIn r acc).ret.size = acc.size + r ∧
      ∀ i < acc.size + r, (buildBdyTablesM.mkIn r acc).ret[i]! = none := by
    intro r; induction r with
    | zero =>
      intro acc h
      simp only [buildBdyTablesM.mkIn, TimeM.time_pure, TimeM.ret_pure, add_zero]
      exact ⟨trivial, trivial, h⟩
    | succ r ih =>
      intro acc h
      have hp : ∀ i < (acc.push none).size, (acc.push none)[i]! = none := fun i hi ↦ by
        rw [array_get!_push acc none i hi]; split_ifs with hlt
        · exact h i hlt
        · rfl
      have hrec := ih (acc.push none) hp
      simp only [buildBdyTablesM.mkIn, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
        Array.size_push] at hrec ⊢
      exact ⟨by omega, by omega, fun i hi ↦ hrec.2.2 i (by omega)⟩
  have hscU : ∀ (r : ℕ) (hr : r ≤ upper.size)
      (ob : Array (Option (ℕ × ℕ × ℕ))) (ib : Array (Option ℕ)),
      ob.size = k → ib.size = k →
      (∀ j < upper.size - r,
        ob[upper[j]!.u]! = some (upper[j]!.face, upper[j]!.edge, 6 + j) ∧
        ib[upper[j]!.v]! = some (6 + j)) →
      (∀ i < k, (∀ j < upper.size - r, upper[j]!.u ≠ i) → ob[i]! = none) →
      (∀ i < k, (∀ j < upper.size - r, upper[j]!.v ≠ i) → ib[i]! = none) →
      let res := buildBdyTablesM.scanU upper r ob ib
      res.time = 2 * r ∧ res.ret.1.size = k ∧ res.ret.2.size = k ∧
      (∀ j < upper.size,
        res.ret.1[upper[j]!.u]! = some (upper[j]!.face, upper[j]!.edge, 6 + j) ∧
        res.ret.2[upper[j]!.v]! = some (6 + j)) ∧
      (∀ i < k, (∀ j < upper.size, upper[j]!.u ≠ i) → res.ret.1[i]! = none) ∧
      (∀ i < k, (∀ j < upper.size, upper[j]!.v ≠ i) → res.ret.2[i]! = none) := by
    intro r; induction r with
    | zero =>
      intro _ ob ib ho hi h1 h2 h3
      simp only [buildBdyTablesM.scanU, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero] at h1 h2 h3 ⊢
      exact ⟨rfl, ho, hi, h1, h2, h3⟩
    | succ r ih =>
      intro hr ob ib ho hi h1 h2 h3
      set j0 := upper.size - 1 - r
      set ob' := ob.set! upper[j0]!.u (some (upper[j0]!.face, upper[j0]!.edge, 6 + j0))
      set ib' := ib.set! upper[j0]!.v (some (6 + j0))
      have hrec := ih (by omega) ob' ib' (by simp [ob', ho]) (by simp [ib', hi])
        (fun j hj ↦ by
          have hin := hu_in j (by omega)
          constructor
          · rw [array_set!_get!_p ob _ _ _ (by omega)]
            by_cases heq : j = j0
            · subst heq; simp
            · have hne : upper[j0]!.u ≠ upper[j]!.u := fun h ↦ heq (hu_u_inj j0 (by omega) j
                (by omega) h).symm
              simp [hne, (h1 j (by omega)).1]
          · rw [array_set!_get!_p ib _ _ _ (by omega)]
            by_cases heq : j = j0
            · subst heq; simp
            · have hne : upper[j0]!.v ≠ upper[j]!.v := fun h ↦ heq (hu_v_inj j0 (by omega) j
                (by omega) h).symm
              simp [hne, (h1 j (by omega)).2])
        (fun i hik hne ↦ by
          rw [array_set!_get!_p ob _ _ _ (by omega)]
          have h0 := hne j0 (by omega)
          simp [h0, h2 i hik (fun j hj ↦ hne j (by omega))])
        (fun i hik hne ↦ by
          rw [array_set!_get!_p ib _ _ _ (by omega)]
          have h0 := hne j0 (by omega)
          simp [h0, h3 i hik (fun j hj ↦ hne j (by omega))])
      simp only [buildBdyTablesM.scanU, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      exact ⟨by have := hrec.1; dsimp only [j0, ob', ib'] at this; omega, hrec.2⟩
  have hscL : ∀ (r : ℕ) (hr : r ≤ lower.size)
      (ob : Array (Option (ℕ × ℕ × ℕ))) (ib : Array (Option ℕ)),
      ob.size = k → ib.size = k →
      (∀ j < upper.size,
        ob[upper[j]!.u]! = some (upper[j]!.face, upper[j]!.edge, 6 + j) ∧
        ib[upper[j]!.v]! = some (6 + j)) →
      (∀ j < lower.size - r,
        ob[lower[j]!.u]! =
          some (lower[j]!.face, lower[j]!.edge, 6 + upper.size + lowerHypIdx[j]!) ∧
        ib[lower[j]!.v]! = some (6 + upper.size + lowerHypIdx[j]!)) →
      (∀ i < k, (∀ j < upper.size, upper[j]!.u ≠ i) →
        (∀ j < lower.size - r, lower[j]!.u ≠ i) → ob[i]! = none) →
      (∀ i < k, (∀ j < upper.size, upper[j]!.v ≠ i) →
        (∀ j < lower.size - r, lower[j]!.v ≠ i) → ib[i]! = none) →
      let res := buildBdyTablesM.scanL upper lower lowerHypIdx r ob ib
      res.time = 2 * r ∧ res.ret.1.size = k ∧ res.ret.2.size = k ∧
      (∀ j < upper.size,
        res.ret.1[upper[j]!.u]! = some (upper[j]!.face, upper[j]!.edge, 6 + j) ∧
        res.ret.2[upper[j]!.v]! = some (6 + j)) ∧
      (∀ j < lower.size,
        res.ret.1[lower[j]!.u]! =
          some (lower[j]!.face, lower[j]!.edge, 6 + upper.size + lowerHypIdx[j]!) ∧
        res.ret.2[lower[j]!.v]! = some (6 + upper.size + lowerHypIdx[j]!)) ∧
      (∀ i < k, (∀ j < upper.size, upper[j]!.u ≠ i) →
        (∀ j < lower.size, lower[j]!.u ≠ i) → res.ret.1[i]! = none) ∧
      (∀ i < k, (∀ j < upper.size, upper[j]!.v ≠ i) →
        (∀ j < lower.size, lower[j]!.v ≠ i) → res.ret.2[i]! = none) := by
    intro r; induction r with
    | zero =>
      intro _ ob ib ho hi hU hL hN1 hN2
      simp only [buildBdyTablesM.scanL, TimeM.time_pure, TimeM.ret_pure,
        Nat.sub_zero] at hL hN1 hN2 ⊢
      exact ⟨rfl, ho, hi, hU, hL, hN1, hN2⟩
    | succ r ih =>
      intro hr ob ib ho hi hU hL hN1 hN2
      set j0 := lower.size - 1 - r
      set ob' := ob.set! lower[j0]!.u
        (some (lower[j0]!.face, lower[j0]!.edge, 6 + upper.size + lowerHypIdx[j0]!))
      set ib' := ib.set! lower[j0]!.v (some (6 + upper.size + lowerHypIdx[j0]!))
      have hrec := ih (by omega) ob' ib' (by simp [ob', ho]) (by simp [ib', hi])
        (fun j hj ↦ by
          have hin := hu_in j hj
          constructor
          · rw [array_set!_get!_p ob _ _ _ (by omega)]
            have hne := (hdisj_u j hj j0 (by omega)).symm
            simp [hne, (hU j hj).1]
          · rw [array_set!_get!_p ib _ _ _ (by omega)]
            have hne := (hdisj_v j hj j0 (by omega)).symm
            simp [hne, (hU j hj).2])
        (fun j hj ↦ by
          have hin := hl_in j (by omega)
          constructor
          · rw [array_set!_get!_p ob _ _ _ (by omega)]
            by_cases heq : j = j0
            · subst heq; simp
            · have hne : lower[j0]!.u ≠ lower[j]!.u := fun h ↦ heq (hl_u_inj j0 (by omega) j
                (by omega) h).symm
              simp [hne, (hL j (by omega)).1]
          · rw [array_set!_get!_p ib _ _ _ (by omega)]
            by_cases heq : j = j0
            · subst heq; simp
            · have hne : lower[j0]!.v ≠ lower[j]!.v := fun h ↦ heq (hl_v_inj j0 (by omega) j
                (by omega) h).symm
              simp [hne, (hL j (by omega)).2])
        (fun i hik hnu hnl ↦ by
          rw [array_set!_get!_p ob _ _ _ (by omega)]
          simp [hnl j0 (by omega), hN1 i hik hnu (fun j hj ↦ hnl j (by omega))])
        (fun i hik hnu hnl ↦ by
          rw [array_set!_get!_p ib _ _ _ (by omega)]
          simp [hnl j0 (by omega), hN2 i hik hnu (fun j hj ↦ hnl j (by omega))])
      simp only [buildBdyTablesM.scanL, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      exact ⟨by have := hrec.1; dsimp only [j0, ob', ib'] at this; omega, hrec.2⟩
  have sO := hmkO k #[] (fun _ h ↦ by simp at h)
  have sI := hmkI k #[] (fun _ h ↦ by simp at h)
  set ob0 := (buildBdyTablesM.mkOut k #[]).ret
  set ib0 := (buildBdyTablesM.mkIn k #[]).ret
  have sU := hscU upper.size le_rfl ob0 ib0 (by simpa using sO.2.1) (by simpa using sI.2.1)
    (fun _ h ↦ by simp at h)
    (fun i hi _ ↦ sO.2.2 i (by simpa using hi))
    (fun i hi _ ↦ sI.2.2 i (by simpa using hi))
  set p1 := (buildBdyTablesM.scanU upper upper.size ob0 ib0).ret
  have sL := hscL lower.size le_rfl p1.1 p1.2 sU.2.1 sU.2.2.1 sU.2.2.2.1
    (fun _ h ↦ by simp at h)
    (fun i hi hnu _ ↦ sU.2.2.2.2.1 i hi hnu)
    (fun i hi hnv _ ↦ sU.2.2.2.2.2 i hi hnv)
  simp only [buildBdyTablesM, TimeM.time_bind, TimeM.ret_bind]
  exact ⟨by have t1 := sO.1; have t2 := sI.1; have t3 := sU.1; have t4 := sL.1
            dsimp only [ob0, ib0, p1] at t3 t4; omega, sL.2⟩

/-! ### Section 2: Per-site cell polygon construction `buildCellPolyM` & `buildAllCellPolysM` -/

/-- Shift every component ID `c` in `cs` to its vertex index `compOff + c` in `cs.size` ticks. -/
def shiftCompsM (compOff : ℕ) (cs : Array ℕ) : TimeM ℕ (List ℕ) :=
  let rec loop : ℕ → List ℕ → TimeM ℕ (List ℕ)
    | 0, acc => pure acc
    | r + 1, acc => do
      TimeM.tick 1
      loop r ((compOff + cs[r]!) :: acc)
  loop cs.size []

/-- Exact specification of `shiftCompsM`. -/
theorem shiftCompsM_spec (compOff : ℕ) (cs : Array ℕ) :
    (shiftCompsM compOff cs).time = cs.size ∧
    (shiftCompsM compOff cs).ret = cs.toList.map (fun c ↦ compOff + c) := by
  have hloop : ∀ (r : ℕ) (hr : r ≤ cs.size) (acc : List ℕ),
      (shiftCompsM.loop compOff cs r acc).time = r ∧
      (shiftCompsM.loop compOff cs r acc).ret =
        (cs.toList.take r).map (fun c ↦ compOff + c) ++ acc := by
    intro r; induction r with
    | zero => intro _ acc; simp [shiftCompsM.loop]
    | succ r ih =>
      intro hr acc
      have hrec := ih (by omega) ((compOff + cs[r]!) :: acc)
      simp only [shiftCompsM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      refine ⟨by have := hrec.1; omega, ?_⟩
      rw [hrec.2, List.take_succ_eq_append_getElem (by simpa using hr)]
      simp only [List.map_append, List.map_singleton, List.append_assoc, List.singleton_append,
        Array.getElem_toList, getElem!_pos cs r hr]
  have h0 := hloop cs.size le_rfl []
  rw [List.take_of_length_le (by simp)] at h0
  simpa [shiftCompsM] using h0

/-- Build the CCW projective cell polygon `poly_i` for site `i < k` in `O(|S_i|)` ticks. -/
def buildCellPolyM (k fplusSize compOff : ℕ) (twins : Array (Option (ℕ × ℕ)))
    (compId : Array ℕ) (anyFace : Array (ℕ × ℕ))
    (outBdy : Array (Option (ℕ × ℕ × ℕ))) (inBdyVert : Array (Option ℕ))
    (i : ℕ) : TimeM ℕ (List ℕ) := do
  TimeM.tick 4
  match outBdy[i]! with
  | none =>
    let (sf, se) := anyFace[i]!
    let cs ← walkCellCompsM twins compId false sf se fplusSize
    shiftCompsM compOff cs
  | some (sf, se, v_out) =>
    let cs ← walkCellCompsM twins compId true sf se fplusSize
    let ps ← shiftCompsM compOff cs
    let v_in := (inBdyVert[i]!).getD 0
    if i = 0 then
      pure (ps ++ [v_in, 4, v_out])
    else if i = k - 1 then
      pure (ps ++ [v_in, 5, 3, v_out])
    else if v_in = v_out then
      pure (ps ++ [v_in])
    else
      pure (ps ++ [v_in, v_out])

/-- Exact evaluation of `buildCellPolyM` on an interior site (`outBdy[i]! = none`). -/
theorem buildCellPolyM_none (k fplusSize compOff : ℕ) (twins : Array (Option (ℕ × ℕ)))
    (compId : Array ℕ) (anyFace : Array (ℕ × ℕ))
    (outBdy : Array (Option (ℕ × ℕ × ℕ))) (inBdyVert : Array (Option ℕ))
    {i : ℕ} (h : outBdy[i]! = none) :
    let wc := walkCellCompsM twins compId false (anyFace[i]!).1 (anyFace[i]!).2 fplusSize
    let sh := shiftCompsM compOff wc.ret
    (buildCellPolyM k fplusSize compOff twins compId anyFace outBdy inBdyVert i).time =
      4 + wc.time + sh.time ∧
    (buildCellPolyM k fplusSize compOff twins compId anyFace outBdy inBdyVert i).ret = sh.ret := by
  simp only [buildCellPolyM, h, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
  exact ⟨by omega, trivial⟩

/-- Exact evaluation of `buildCellPolyM` on a boundary site
(`outBdy[i]! = some (sf, se, v_out)`). -/
theorem buildCellPolyM_some (k fplusSize compOff : ℕ) (twins : Array (Option (ℕ × ℕ)))
    (compId : Array ℕ) (anyFace : Array (ℕ × ℕ))
    (outBdy : Array (Option (ℕ × ℕ × ℕ))) (inBdyVert : Array (Option ℕ))
    {i sf se v_out v_in : ℕ} (h : outBdy[i]! = some (sf, se, v_out))
    (hin : inBdyVert[i]! = some v_in) :
    let wc := walkCellCompsM twins compId true sf se fplusSize
    let sh := shiftCompsM compOff wc.ret
    (buildCellPolyM k fplusSize compOff twins compId anyFace outBdy inBdyVert i).time =
      4 + wc.time + sh.time ∧
    (buildCellPolyM k fplusSize compOff twins compId anyFace outBdy inBdyVert i).ret =
      if i = 0 then sh.ret ++ [v_in, 4, v_out]
      else if i = k - 1 then sh.ret ++ [v_in, 5, 3, v_out]
      else if v_in = v_out then sh.ret ++ [v_in]
      else sh.ret ++ [v_in, v_out] := by
  simp only [buildCellPolyM, h, hin, Option.getD_some, TimeM.time_bind, TimeM.ret_bind,
    TimeM.time_tick]
  constructor
  · split_ifs <;> simp only [TimeM.time_pure] <;> omega
  · split_ifs <;> rfl

/-- Build all `k` cell polygons `polys : Array (List ℕ)` in `O(k + fplus.size)` total ticks. -/
def buildAllCellPolysM (k fplusSize compOff : ℕ) (twins : Array (Option (ℕ × ℕ)))
    (compId : Array ℕ) (anyFace : Array (ℕ × ℕ))
    (outBdy : Array (Option (ℕ × ℕ × ℕ))) (inBdyVert : Array (Option ℕ)) :
    TimeM ℕ (Array (List ℕ)) :=
  let rec loop : ℕ → Array (List ℕ) → TimeM ℕ (Array (List ℕ))
    | 0, acc => pure acc
    | r + 1, acc => do
      let i := k - 1 - r
      let poly ← buildCellPolyM k fplusSize compOff twins compId anyFace outBdy inBdyVert i
      loop r (acc.push poly)
  loop k #[]

/-- Exact structural characterization of `buildAllCellPolysM`: size `k`, exact entry `polys[i] =
(buildCellPolyM ... i).ret`, and exact sum of per-site runtimes. -/
theorem buildAllCellPolysM_time_ret (k fplusSize compOff : ℕ) (twins : Array (Option (ℕ × ℕ)))
    (compId : Array ℕ) (anyFace : Array (ℕ × ℕ))
    (outBdy : Array (Option (ℕ × ℕ × ℕ))) (inBdyVert : Array (Option ℕ)) :
    let res := buildAllCellPolysM k fplusSize compOff twins compId anyFace outBdy inBdyVert
    res.time = ((List.range k).map fun i ↦
      (buildCellPolyM k fplusSize compOff twins compId anyFace outBdy inBdyVert i).time).sum ∧
    res.ret.size = k ∧
    ∀ i < k, res.ret[i]! =
      (buildCellPolyM k fplusSize compOff twins compId anyFace outBdy inBdyVert i).ret := by
  have hloop : ∀ (r : ℕ) (hr : r ≤ k) (acc : Array (List ℕ)),
      acc.size = k - r →
      (∀ i < acc.size, acc[i]! =
        (buildCellPolyM k fplusSize compOff twins compId anyFace outBdy inBdyVert i).ret) →
      let res := buildAllCellPolysM.loop k fplusSize compOff twins compId anyFace outBdy inBdyVert
        r acc
      res.time = (((List.range k).drop (k - r)).map fun i ↦
        (buildCellPolyM k fplusSize compOff twins compId anyFace outBdy inBdyVert i).time).sum ∧
      res.ret.size = k ∧
      ∀ i < k, res.ret[i]! =
        (buildCellPolyM k fplusSize compOff twins compId anyFace outBdy inBdyVert i).ret := by
    intro r; induction r with
    | zero =>
      intro _ acc hsz hacc
      simp only [buildAllCellPolysM.loop, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero] at hsz ⊢
      refine ⟨by rw [List.drop_of_length_le (by simp)]; rfl, hsz, fun i hi ↦ hacc i (by omega)⟩
    | succ r ih =>
      intro hr acc hsz hacc
      set i0 := k - 1 - r
      set p0 := buildCellPolyM k fplusSize compOff twins compId anyFace outBdy inBdyVert i0
      have hacc' : ∀ i < (acc.push p0.ret).size, (acc.push p0.ret)[i]! =
          (buildCellPolyM k fplusSize compOff twins compId anyFace outBdy inBdyVert i).ret := by
        intro i hi
        rw [array_get!_push acc p0.ret i hi]
        split_ifs with hlt
        · exact hacc i hlt
        · rw [Array.size_push] at hi
          have heq : i = i0 := by omega
          rw [heq]
      have hrec := ih (by omega) (acc.push p0.ret) (by simp [hsz]; omega) hacc'
      simp only [buildAllCellPolysM.loop, TimeM.time_bind, TimeM.ret_bind]
      refine ⟨?_, hrec.2.1, hrec.2.2⟩
      have hdrop : (List.range k).drop (k - (r + 1)) = i0 :: (List.range k).drop (k - r) := by
        have h1 : k - (r + 1) < (List.range k).length := by simp; omega
        rw [List.drop_eq_getElem_cons h1]
        congr 1
        · simp [i0]; omega
        · congr 1; omega
      rw [hdrop, List.map_cons, List.sum_cons]
      have ht := hrec.1; dsimp only [i0, p0] at ht ⊢; omega
  have h0 := hloop k le_rfl #[] (by simp) (fun _ h ↦ by simp at h)
  simpa [buildAllCellPolysM] using h0

/-- Total sum of `starSlots` cardinalities across all `i < k` equals `3 * fplus.size`. -/
theorem sum_starSlots_card (k : ℕ) (fplus : Array (ℕ × ℕ × ℕ))
    (hbnd : ∀ f < fplus.size, fplus[f]!.1 < k ∧ fplus[f]!.2.1 < k ∧ fplus[f]!.2.2 < k) :
    ((List.range k).map fun i ↦ (starSlots fplus i).card).sum = 3 * fplus.size := by
  have hsum_fin : ∑ i ∈ Finset.range k, (starSlots fplus i).card = 3 * fplus.size := by
    have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ) (fun i ↦ starSlots fplus i) := by
      intro i₁ _ i₂ _ hne
      change Disjoint (starSlots fplus i₁) (starSlots fplus i₂)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [starSlots_eq, Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
    rw [← Finset.card_biUnion hdisj]
    have huniv : (Finset.range k).biUnion (fun i ↦ starSlots fplus i) = Finset.univ := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_range, starSlots_eq, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      refine ⟨(triEdge fplus[p.1.1]! p.2.1).1, ?_, rfl⟩
      have hb := hbnd p.1.1 p.1.2
      rw [getElem!_pos fplus p.1.1 p.1.2] at hb
      rcases (show p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.1 = 2 by omega) with h | h | h <;>
        rw [h] <;> simp [triEdge_eq] <;> omega
    rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  rw [← hsum_fin, ← List.sum_toFinset _ List.nodup_range]
  congr 1; ext x; simp

/-- **Collinear Lower-Hull Dual-Vertex Separation**: if consecutive lower-hull edges
`(l_prev → i)` on face `f_in` and `(i → l_next)` on face `f_out` are collinear (`lowerHypPt`s
equal), then `f_in` and `f_out` CANNOT share the same dual vertex (`compId[f_in] ≠ compId[f_out]`).
Hence `2 ≤ Cs.size` for site `i`, ensuring `[P_0, ..., P_{L-1}, v_in]` always has `≥ 3` vertices. -/
theorem lower_collinear_dualVert_ne {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    {f_in e_in f_out e_out u i w : ℕ}
    (hfi : f_in < fplus.size) (hei : e_in < 3)
    (hfo : f_out < fplus.size) (heo : e_out < 3)
    (hui : u < i) (hiw : i < w) (hw : w < R.size)
    (hed_in : triEdge fplus[f_in]! e_in = (u, i))
    (hed_out : triEdge fplus[f_out]! e_out = (i, w))
    (heq_hyp : lowerHypPt R[u]! R[i]! = lowerHypPt R[i]! R[w]!) :
    triDualVert R fplus[f_in]! ≠ triDualVert R fplus[f_out]! := by
  intro heq_q
  have hmc1 := hHull.2.1 u i (by simpa using (by omega : u < R.size))
    (by simpa using (by omega : i < R.size)) hui
  have hmc2 := hHull.2.1 i w (by simpa using (by omega : i < R.size))
    (by simpa using hw) hiw
  simp only [Array.getElem_toList] at hmc1 hmc2
  rw [← getElem!_pos R u (by omega), ← getElem!_pos R i (by omega)] at hmc1
  rw [← getElem!_pos R i (by omega), ← getElem!_pos R w hw] at hmc2
  have hS1 : 0 < (R[i]!.1 - R[u]!.1) + (R[u]!.2 - R[i]!.2) := by linarith [hmc1.1, hmc1.2]
  have hS2 : 0 < (R[w]!.1 - R[i]!.1) + (R[i]!.2 - R[w]!.2) := by linarith [hmc2.1, hmc2.2]
  have hx_eq := congrArg Prod.fst heq_hyp
  simp only [lowerHypPt_eq] at hx_eq
  rw [div_eq_div_iff hS1.ne' hS2.ne'] at hx_eq
  have hcol : cross2D (dual2D R[u]!) (dual2D R[i]!) (dual2D R[w]!) = 0 := by
    simp only [cross2D_eq, dual2D_eq]; linarith
  -- At `q = triDualVert R fplus[f_in]! = triDualVert R fplus[f_out]!`, `u, i, w` all tie:
  set q := triDualVert R fplus[f_in]!
  have htie_edge : ∀ f e a b, f < fplus.size → e < 3 → triEdge fplus[f]! e = (a, b) →
      diagramFn R[a]! (triDualVert R fplus[f]!) = diagramFn R[b]! (triDualVert R fplus[f]!) := by
    intro f e a b hf he hed
    have heq := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos f hf))
    change diagramFn R[fplus[f]!.2.1]! (triDualVert R fplus[f]!) =
      diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) ∧
      diagramFn R[fplus[f]!.2.2]! (triDualVert R fplus[f]!) =
      diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) at heq
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
      simp only [triEdge_eq, Prod.mk.injEq] at hed
    · rw [← hed.1, ← hed.2]; exact heq.1.symm
    · rw [← hed.1, ← hed.2]; linarith
    · rw [← hed.1, ← hed.2]; exact heq.2
  have ht1 : diagramFn R[u]! q = diagramFn R[i]! q := htie_edge f_in e_in u i hfi hei hed_in
  have ht2 : diagramFn R[i]! q = diagramFn R[w]! q := by
    rw [heq_q]; exact htie_edge f_out e_out i w hfo heo hed_out
  have hgt := collinear_diagramFn_strict_gt hmc1.1 hmc2.1 hmc2.2 hmc1.2 hcol q
  rw [ht1, ← ht2] at hgt
  linarith

/-- **Uniqueness of Directed Bisector Edge Owner**: for any non-collinear maximal chain `R` and any
distinct pair of coplanar components `c₁ ≠ c₂`, AT MOST ONE site `i < R.size` can have a
`starStep` transition from `c₁` to `c₂`. Moreover, if site `i` has a `starStep` transition from
`c₁` to `c₂`, then the unique partner site `b ≠ i` across that twin edge has a `starStep`
transition from `c₂` to `c₁`. -/
theorem bisector_edge_unique_and_paired {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_mem : ∀ t ∈ tris.toList,
      0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) →
      ∃ f < fplus.size, fplus[f]! = t)
    (hf_nodup : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, f₁ ≠ f₂ → ¬triCycEq fplus[f₁]! fplus[f₂]!)
    (htw : ∀ f < fplus.size, ∀ e < 3,
      (∀ f' e', twins[3 * f + e]! = some (f', e') ↔
        f' < fplus.size ∧ e' < 3 ∧
        triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
      (twins[3 * f + e]! = none ↔
        ∀ f' < fplus.size, ∀ e' < 3,
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))) :
    let cc := (buildCoplanarCompsM R fplus twins).ret
    ∀ c₁ c₂, c₁ ≠ c₂ →
      -- 1. At most one site `i` steps `c₁ → c₂`:
      (∀ i₁ i₂ f₁ e₁ f₁' e₁' f₂ e₂ f₂' e₂',
        i₁ < R.size → i₂ < R.size →
        f₁ < fplus.size → e₁ < 3 → (triEdge fplus[f₁]! e₁).1 = i₁ →
        starStep twins f₁ e₁ = some (f₁', e₁') →
        cc.compId[f₁]! = c₁ → cc.compId[f₁']! = c₂ →
        f₂ < fplus.size → e₂ < 3 → (triEdge fplus[f₂]! e₂).1 = i₂ →
        starStep twins f₂ e₂ = some (f₂', e₂') →
        cc.compId[f₂]! = c₁ → cc.compId[f₂']! = c₂ →
        i₁ = i₂) ∧
      -- 2. Every `c₁ → c₂` step at site `i` has a matching `c₂ → c₁` step at partner site `b`:
      (∀ i f e f' e', i < R.size → f < fplus.size → e < 3 → (triEdge fplus[f]! e).1 = i →
        starStep twins f e = some (f', e') →
        cc.compId[f]! = c₁ → cc.compId[f']! = c₂ →
        ∃ b < R.size, ∃ g eg g' eg',
          g < fplus.size ∧ eg < 3 ∧ (triEdge fplus[g]! eg).1 = b ∧
          starStep twins g eg = some (g', eg') ∧
          cc.compId[g]! = c₂ ∧ cc.compId[g']! = c₁) := by
  have htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he f' e' h ↦ (htw f hf e he).1 f' e' |>.mp h
  have htw_symm : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      twins[3 * f' + e']! = some (f, e) := by
    intro f hf e he f' e' h
    have h1 := htw_fwd f hf e he f' e' h
    exact (htw f' h1.1 e' h1.2.1).1 f e |>.mpr ⟨hf, he, by rw [h1.2.2]⟩
  have hcc := buildCoplanarCompsM_spec R fplus twins hf_pos htw_fwd htw_symm
  have hinj := compVerts_injective hHull hf_in hf_pos hf_mem hf_nodup htw
  set cc := (buildCoplanarCompsM R fplus twins).ret
  dsimp only
  intro c₁ c₂ hne
  constructor
  · -- Part 1: uniqueness of site `i` stepping `c₁ → c₂`:
    intro i₁ i₂ f₁ e₁ f₁' e₁' f₂ e₂ f₂' e₂' hi₁ hi₂ hf₁ he₁ h1i hst1 hc1a hc1b
      hf₂ he₂ h2i hst2 hc2a hc2b
    have h1' := htw_fwd f₁ hf₁ ((e₁ + 2) % 3) (by omega) f₁' e₁' hst1
    have h2' := htw_fwd f₂ hf₂ ((e₂ + 2) % 3) (by omega) f₂' e₂' hst2
    have hq_ne : cc.compVerts[c₁]! ≠ cc.compVerts[c₂]! := by
      intro heq
      have h1lt := (hcc.2.2.2.1 f₁ hf₁).1; rw [hc1a] at h1lt
      have h2lt := (hcc.2.2.2.1 f₁' h1'.1).1; rw [hc1b] at h2lt
      exact hne (hinj c₁ h1lt c₂ h2lt heq)
    have hq1_eq : triDualVert R fplus[f₁]! = cc.compVerts[c₁]! := by
      have := (hcc.2.2.2.1 f₁ hf₁).2; rw [hc1a] at this; exact this.symm
    have hq1'_eq : triDualVert R fplus[f₁']! = cc.compVerts[c₂]! := by
      have := (hcc.2.2.2.1 f₁' h1'.1).2; rw [hc1b] at this; exact this.symm
    have hq2_eq : triDualVert R fplus[f₂]! = cc.compVerts[c₁]! := by
      have := (hcc.2.2.2.1 f₂ hf₂).2; rw [hc2a] at this; exact this.symm
    have hq2'_eq : triDualVert R fplus[f₂']! = cc.compVerts[c₂]! := by
      have := (hcc.2.2.2.1 f₂' h2'.1).2; rw [hc2b] at this; exact this.symm
    have hb1 := bisector_step_nonpos hHull hf_in hf_pos htw_fwd hf₁ he₁ h1i hst1
    have hb2 := bisector_step_nonpos hHull hf_in hf_pos htw_fwd hf₂ he₂ h2i hst2
    obtain ⟨hb1_lt, hb1_ne, htie1, lam1, _, hq1_step, hlam1_neg⟩ := hb1
    obtain ⟨hb2_lt, hb2_ne, htie2, lam2, _, hq2_step, hlam2_neg⟩ := hb2
    set b₁ := (triEdge fplus[f₁]! ((e₁ + 2) % 3)).1
    set b₂ := (triEdge fplus[f₂]! ((e₂ + 2) % 3)).1
    have hlam1 : lam1 < 0 := hlam1_neg (by rw [hq1'_eq, hq1_eq]; exact hq_ne.symm)
    have hlam2 : lam2 < 0 := hlam2_neg (by rw [hq2'_eq, hq2_eq]; exact hq_ne.symm)
    set q₁ := cc.compVerts[c₁]!
    set q₂ := cc.compVerts[c₂]!
    -- Helper: any 3 distinct sites cannot all tie at both `q₁` and `q₂` (`q₁ ≠ q₂`):
    have hno3 : ∀ a b c : ℕ, a < R.size → b < R.size → c < R.size →
        a ≠ b → b ≠ c → a ≠ c →
        diagramFn R[a]! q₁ = diagramFn R[b]! q₁ → diagramFn R[a]! q₁ = diagramFn R[c]! q₁ →
        diagramFn R[a]! q₂ = diagramFn R[b]! q₂ → diagramFn R[a]! q₂ = diagramFn R[c]! q₂ →
        False := by
      intro a b c ha hb hc hab hbc hac h1ab h1ac h2ab h2ac
      by_cases hD : cross2D (dual2D R[a]!) (dual2D R[b]!) (dual2D R[c]!) = 0
      · -- Three collinear sites cannot all tie at `q₁` by `collinear_diagramFn_strict_gt`!
        have hsort : ∀ x y z : ℕ, x < y → y < z → z < R.size →
            cross2D (dual2D R[x]!) (dual2D R[y]!) (dual2D R[z]!) = 0 →
            diagramFn R[x]! q₁ = diagramFn R[y]! q₁ →
            diagramFn R[x]! q₁ = diagramFn R[z]! q₁ → False := by
          intro x y z hxy hyz hz hcol hxy_t hxz_t
          have hmc1 := hHull.2.1 x y (by simpa using (by omega : x < R.size))
            (by simpa using (by omega : y < R.size)) hxy
          have hmc2 := hHull.2.1 y z (by simpa using (by omega : y < R.size))
            (by simpa using hz) hyz
          simp only [Array.getElem_toList] at hmc1 hmc2
          rw [← getElem!_pos R x (by omega), ← getElem!_pos R y (by omega)] at hmc1
          rw [← getElem!_pos R y (by omega), ← getElem!_pos R z hz] at hmc2
          have hgt := collinear_diagramFn_strict_gt hmc1.1 hmc2.1 hmc2.2 hmc1.2 hcol q₁
          rw [← hxy_t, ← hxz_t] at hgt
          linarith
        have hcol_perm : ∀ p q r : Point2D, cross2D p q r = 0 →
            cross2D p r q = 0 ∧ cross2D q p r = 0 ∧ cross2D q r p = 0 ∧
            cross2D r p q = 0 ∧ cross2D r q p = 0 := by
          intro p q r h; simp only [cross2D_eq] at h ⊢; exact ⟨by linarith, by linarith,
            by linarith, by linarith, by linarith⟩
        have hp := hcol_perm _ _ _ hD
        rcases lt_or_gt_of_ne hab with h1 | h1 <;>
          rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
          rcases lt_or_gt_of_ne hac with h3 | h3
        · exact hsort a b c h1 h2 hc hD h1ab h1ac
        · omega
        · exact hsort a c b h3 h2 hb hp.1 h1ac h1ab
        · exact hsort c a b h3 h1 hb hp.2.2.2.1 h1ac.symm (by linarith)
        · exact hsort b a c h1 h3 hc hp.2.1 h1ab.symm (by linarith)
        · exact hsort b c a h2 h3 ha hp.2.2.1 (by linarith) h1ab.symm
        · omega
        · exact hsort c b a h2 h1 ha hp.2.2.2.2 (by linarith) h1ac.symm
      · have hq1 := eq_dualVert_of_diagramFn_eq hD h1ab h1ac
        have hq2 := eq_dualVert_of_diagramFn_eq hD h2ab h2ac
        exact hq_ne (hq1.trans hq2.symm)
    -- Show every vertex of `f₁, f₁', f₂, f₂'` attains the global maximum at `q₁`/`q₂`:
    have hmax_at : ∀ f e, f < fplus.size → e < 3 →
        ∀ v, (v = (triEdge fplus[f]! e).1 ∨ v = (triEdge fplus[f]! e).2) →
        ∀ m < R.size, diagramFn R[m]! (triDualVert R fplus[f]!) ≤
          diagramFn R[v]! (triDualVert R fplus[f]!) := by
      intro f e hf he v hv m hm
      have hdm := dualVert_global_max hHull (hf_in f hf) (hf_pos f hf) m hm
      have heq := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos f hf))
      change diagramFn R[fplus[f]!.2.1]! (triDualVert R fplus[f]!) =
        diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) ∧
        diagramFn R[fplus[f]!.2.2]! (triDualVert R fplus[f]!) =
        diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) at heq
      have hveq : diagramFn R[v]! (triDualVert R fplus[f]!) =
          diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) := by
        rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
          simp only [triEdge_eq] at hv <;> rcases hv with rfl | rfl
        · rfl
        · exact heq.1
        · exact heq.1
        · exact heq.2
        · exact heq.2
        · rfl
      rw [hveq]; exact hdm
    -- All four sites `i₁, b₁, i₂, b₂` tie at BOTH `q₁` and `q₂`:
    have hties : ∀ s ∈ [i₁, b₁, i₂, b₂],
        diagramFn R[s]! q₁ = diagramFn R[i₁]! q₁ ∧ diagramFn R[s]! q₂ = diagramFn R[i₁]! q₂ := by
      have h1in : triEdge fplus[f₁]! ((e₁ + 2) % 3) = (b₁, i₁) := by
        have := (starTri_geom R fplus f₁ he₁).2.2.1; simp only [starTri_eq, h1i] at this; exact this
      have h1'ed : triEdge fplus[f₁']! e₁' = (i₁, b₁) := by rw [h1'.2.2, h1in]
      have h2in : triEdge fplus[f₂]! ((e₂ + 2) % 3) = (b₂, i₂) := by
        have := (starTri_geom R fplus f₂ he₂).2.2.1; simp only [starTri_eq, h2i] at this; exact this
      have h2'ed : triEdge fplus[f₂']! e₂' = (i₂, b₂) := by rw [h2'.2.2, h2in]
      have hq1_i1 : ∀ m < R.size, diagramFn R[m]! q₁ ≤ diagramFn R[i₁]! q₁ := by
        rw [← hq1_eq]; exact hmax_at f₁ ((e₁ + 2) % 3) hf₁ (by omega) i₁ (by rw [h1in]; right; rfl)
      have hq1_b1 : ∀ m < R.size, diagramFn R[m]! q₁ ≤ diagramFn R[b₁]! q₁ := by
        rw [← hq1_eq]; exact hmax_at f₁ ((e₁ + 2) % 3) hf₁ (by omega) b₁ (by rw [h1in]; left; rfl)
      have hq1_i2 : ∀ m < R.size, diagramFn R[m]! q₁ ≤ diagramFn R[i₂]! q₁ := by
        rw [← hq2_eq]; exact hmax_at f₂ ((e₂ + 2) % 3) hf₂ (by omega) i₂ (by rw [h2in]; right; rfl)
      have hq1_b2 : ∀ m < R.size, diagramFn R[m]! q₁ ≤ diagramFn R[b₂]! q₁ := by
        rw [← hq2_eq]; exact hmax_at f₂ ((e₂ + 2) % 3) hf₂ (by omega) b₂ (by rw [h2in]; left; rfl)
      have hq2_i1 : ∀ m < R.size, diagramFn R[m]! q₂ ≤ diagramFn R[i₁]! q₂ := by
        rw [← hq1'_eq]; exact hmax_at f₁' e₁' h1'.1 h1'.2.1 i₁ (by rw [h1'ed]; left; rfl)
      have hq2_b1 : ∀ m < R.size, diagramFn R[m]! q₂ ≤ diagramFn R[b₁]! q₂ := by
        rw [← hq1'_eq]; exact hmax_at f₁' e₁' h1'.1 h1'.2.1 b₁ (by rw [h1'ed]; right; rfl)
      have hq2_i2 : ∀ m < R.size, diagramFn R[m]! q₂ ≤ diagramFn R[i₂]! q₂ := by
        rw [← hq2'_eq]; exact hmax_at f₂' e₂' h2'.1 h2'.2.1 i₂ (by rw [h2'ed]; left; rfl)
      have hq2_b2 : ∀ m < R.size, diagramFn R[m]! q₂ ≤ diagramFn R[b₂]! q₂ := by
        rw [← hq2'_eq]; exact hmax_at f₂' e₂' h2'.1 h2'.2.1 b₂ (by rw [h2'ed]; right; rfl)
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨le_antisymm (hq1_i1 b₁ hb1_lt) (hq1_b1 i₁ hi₁),
          le_antisymm (hq2_i1 b₁ hb1_lt) (hq2_b1 i₁ hi₁)⟩
      · exact ⟨le_antisymm (hq1_i1 s hi₂) (hq1_i2 i₁ hi₁),
          le_antisymm (hq2_i1 s hi₂) (hq2_i2 i₁ hi₁)⟩
      · exact ⟨le_antisymm (hq1_i1 b₂ hb2_lt) (hq1_b2 i₁ hi₁),
          le_antisymm (hq2_i1 b₂ hb2_lt) (hq2_b2 i₁ hi₁)⟩
    have hb1_t := hties b₁ (by simp)
    have hi2_t := hties i₂ (by simp)
    have hb2_t := hties b₂ (by simp)
    -- Therefore `{i₂, b₂} = {i₁, b₁}`:
    have hi2_mem : i₂ = i₁ ∨ i₂ = b₁ := by
      by_contra h; push Not at h
      exact hno3 i₁ b₁ i₂ hi₁ hb1_lt hi₂ hb1_ne.symm h.2.symm h.1.symm
        hb1_t.1.symm hi2_t.1.symm hb1_t.2.symm hi2_t.2.symm
    have hb2_mem : b₂ = i₁ ∨ b₂ = b₁ := by
      by_contra h; push Not at h
      exact hno3 i₁ b₁ b₂ hi₁ hb1_lt hb2_lt hb1_ne.symm h.2.symm h.1.symm
        hb1_t.1.symm hb2_t.1.symm hb1_t.2.symm hb2_t.2.symm
    rcases hi2_mem with rfl | rfl
    · rfl
    · -- Rule out `i₂ = b₁`, `b₂ = i₁` using the sign of `lam1 < 0` vs `lam2 < 0`!
      have hb2_eq : b₂ = i₁ := hb2_mem.resolve_right hb2_ne
      rw [hb2_eq] at hq2_step
      rw [hq1_eq, hq1'_eq] at hq1_step
      rw [hq2_eq, hq2'_eq] at hq2_step
      -- `q₂ - q₁ = lam1 * (R[i₁].1 - R[b₁].1, R[b₁].2 - R[i₁].2)`
      --         `= lam2 * (R[b₁].1 - R[i₁].1, R[i₁].2 - R[b₁].2)`
      -- Since `lam1 < 0` and `lam2 < 0`, `lam1 + lam2 < 0`, forcing `R[i₁] = R[b₁]`!
      have hx_eq : lam1 * (R[i₁]!.1 - R[b₁]!.1) = lam2 * (R[b₁]!.1 - R[i₁]!.1) := by
        have h1 := congrArg Prod.fst hq1_step
        have h2 := congrArg Prod.fst hq2_step
        dsimp only at h1 h2; linarith
      have hfac : (lam1 + lam2) * (R[i₁]!.1 - R[b₁]!.1) = 0 := by linarith
      have hrx : R[i₁]!.1 = R[b₁]!.1 := by
        have := (mul_eq_zero.mp hfac).resolve_left (by linarith)
        linarith
      exact (isMaximalChain_hx_inj hHull.2.1 b₁ i₁ hb1_lt hi₁ hb1_ne hrx.symm).elim
  · -- Part 2: partner site `b` across twin edge steps `c₂ → c₁`:
    intro i f e f' e' _ hf he hi hst hc1 hc2
    have h1' := htw_fwd f hf ((e + 2) % 3) (by omega) f' e' hst
    have hsym := htw_symm f hf ((e + 2) % 3) (by omega) f' e' hst
    set b := (triEdge fplus[f]! ((e + 2) % 3)).1
    have hb_lt : b < R.size := by
      have htf := hHull.2.2.2.2.2.1 fplus[f]! (hf_in f hf)
      have hm : (e + 2) % 3 = 0 ∨ (e + 2) % 3 = 1 ∨ (e + 2) % 3 = 2 := by omega
      rcases hm with h | h | h <;> dsimp only [b] <;> rw [h] <;> simp [triEdge_eq] <;> omega
    have hin : triEdge fplus[f]! ((e + 2) % 3) = (b, i) := by
      have := (starTri_geom R fplus f he).2.2.1; simp only [starTri_eq, hi] at this; exact this
    have hf'e' : triEdge fplus[f']! e' = (i, b) := by rw [h1'.2.2, hin]
    have heg_lt : (e' + 1) % 3 < 3 := by omega
    have heg_src : (triEdge fplus[f']! ((e' + 1) % 3)).1 = b := by
      have h2 := (starTri_geom R fplus f' heg_lt).2.2.1
      have hmod : ((e' + 1) % 3 + 2) % 3 = e' := by omega
      rw [hmod, hf'e'] at h2
      exact (Prod.mk.inj h2).2.symm
    have hst_rev : starStep twins f' ((e' + 1) % 3) = some (f, (e + 2) % 3) := by
      simp only [starStep_eq, show ((e' + 1) % 3 + 2) % 3 = e' by omega]
      exact hsym
    exact ⟨b, hb_lt, f', (e' + 1) % 3, f, (e + 2) % 3,
      h1'.1, heg_lt, heg_src, hst_rev, hc2, hc1⟩

end

end Papers.arxiv_2007_08123
