module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.Defs
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Linear-Time 2D Lower-Left Convex Hull, Maximal-Point Stack Scan, and Merge Sort

This module provides the `O(m)` preprocessing subroutines used in Section 2 of David Eppstein's
*Dynamic Products of Ranks* (`arXiv:2007.08123`), together with `O(m log m)` merge sort by
`x`-coordinate:

* `cross2D`: signed twice-area / orientation determinant of three planar points.
* `grahamLowerHullM`: linear-time Graham scan (`main.tex:113`) reducing an `x`-sorted point list
  to its strictly convex lower-left hull chain in `≤ 4 * m + 3` ticks while preserving the exact
  minimum of `(x - a)(y - b)` for all `a ≤ x_i`, `b ≤ y_i`.
* `maximalScanM`: linear-time stack algorithm (`main.tex:189`) extracting all Pareto-maximal
  points from an `x`-sorted point list in `≤ 3 * m + 2` ticks while preserving the exact maximum
  of `(x - a)(y - b)` for all `a ≤ x_i`, `b ≤ y_i`.
* `mergeSortXM`: deterministic `O(m log m)` merge sort by `x`-coordinate.

## Main definitions

* `cross2D`, `IsLowerLeftConvexChain`, `DominatedByChain`
* `grahamLowerHullM`, `maximalScanM`, `mergeSortXM`

## Main results

* `grahamLowerHullM_spec`: linear time `≤ 4 * m + 3`, strictly convex lower-left hull chain, and
  exact preservation of `min (x - a)(y - b)` for `a ≤ x, b ≤ y`.
* `maximalScanM_spec`: linear time `≤ 3 * m + 2`, exact extraction of maximal points in sorted
  order, and exact preservation of `max (x - a)(y - b)` for `a ≤ x, b ≤ y`.
* `mergeSortXM_spec`: `O(m log m)` time, permutation, and sortedness by `x`-coordinate.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

/-- Signed 2D orientation determinant `(q - p) × (r - p)`. Positive iff `(p, q, r)` makes a
strict left (counterclockwise) turn. -/
@[expose] def cross2D (p q r : Point2D) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Coordinate determinant formula for `cross2D p q r`. -/
theorem cross2D_eq (p q r : Point2D) :
    cross2D p q r = (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) := rfl

/-- A point list `H` is a strictly convex lower-left hull chain: strictly increasing in `x`,
strictly decreasing in `y`, and strictly turning left at every consecutive triple. -/
@[expose] def IsLowerLeftConvexChain (H : List Point2D) : Prop :=
  H.Pairwise (fun p q ↦ p.1 < q.1) ∧
  H.Pairwise (fun p q ↦ q.2 < p.2) ∧
  ∀ i : ℕ, (hi : i + 2 < H.length) →
    0 < cross2D H[i] H[i + 1] H[i + 2]

/-- A point `q` is lower-left dominated by a chain `H` if some convex combination of two points
`u, v ∈ H` (with `u.1 ≤ v.1` and `v.2 ≤ u.2`) lies componentwise below-left of `q`. -/
@[expose] def DominatedByChain (H : List Point2D) (q : Point2D) : Prop :=
  ∃ u ∈ H, ∃ v ∈ H, u.1 ≤ v.1 ∧ v.2 ≤ u.2 ∧
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (1 - t) * u.1 + t * v.1 ≤ q.1 ∧ (1 - t) * u.2 + t * v.2 ≤ q.2

/-- Any point `p ∈ H` is trivially dominated by `H` (take `u = v = p`, `t = 0`). -/
theorem dominatedByChain_of_mem {H : List Point2D} {p : Point2D} (hp : p ∈ H) :
    DominatedByChain H p :=
  ⟨p, hp, p, hp, le_rfl, le_rfl, 0, le_rfl, zero_le_one, by simp, by simp⟩

/-- Along a segment between two points `u, v` with `u.1 ≤ v.1` and `v.2 ≤ u.2`, the shifted
product `(x - a)(y - b)` is concave in `t`, hence attains its minimum at an endpoint. -/
theorem min_shiftedProduct_le_of_dominated {H : List Point2D} {a b : ℝ} {q : Point2D}
    (hH : ∀ p ∈ H, a ≤ p.1 ∧ b ≤ p.2) (hdom : DominatedByChain H q) :
    ∃ p ∈ H, shiftedProduct a b p ≤ shiftedProduct a b q := by
  obtain ⟨u, hu, v, hv, hux, hvy, t, ht0, ht1, hqx, hqy⟩ := hdom
  set x' := (1 - t) * u.1 + t * v.1
  set y' := (1 - t) * u.2 + t * v.2
  have hax' : a ≤ x' := by nlinarith [(hH u hu).1, (hH v hv).1]
  have hby' : b ≤ y' := by nlinarith [(hH u hu).2, (hH v hv).2]
  have hprod_le : (x' - a) * (y' - b) ≤ shiftedProduct a b q := by
    simp only [shiftedProduct_eq]
    nlinarith
  have hconc : (1 - t) * shiftedProduct a b u + t * shiftedProduct a b v ≤
      (x' - a) * (y' - b) := by
    have hid : (x' - a) * (y' - b) -
        ((1 - t) * shiftedProduct a b u + t * shiftedProduct a b v) =
        t * (1 - t) * ((v.1 - u.1) * (u.2 - v.2)) := by
      simp only [x', y', shiftedProduct_eq]
      ring
    have hnonneg : 0 ≤ t * (1 - t) * ((v.1 - u.1) * (u.2 - v.2)) :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1))
        (mul_nonneg (sub_nonneg.mpr hux) (sub_nonneg.mpr hvy))
    linarith
  by_cases huv : shiftedProduct a b u ≤ shiftedProduct a b v
  · refine ⟨u, hu, ?_⟩
    nlinarith
  · refine ⟨v, hv, ?_⟩
    nlinarith

/-! ### Step 1 of Graham Scan: Linear-time minimal-point filter on `x`-sorted input -/

/-- Left-to-right filter keeping points whose `y`-coordinate strictly improves upon the running
minimum. Accumulates kept points in reverse order (`acc.head?` is the running minimum `y`). -/
noncomputable def minimalFilterAux : List Point2D → List Point2D → TimeM ℕ (List Point2D)
  | [], acc => do
    TimeM.tick 1
    pure acc.reverse
  | p :: rest, [] => do
    TimeM.tick 1
    minimalFilterAux rest [p]
  | p :: rest, top :: stk => do
    TimeM.tick 1
    if p.2 < top.2 then
      minimalFilterAux rest (p :: top :: stk)
    else
      minimalFilterAux rest (top :: stk)

/-- Linear-time extraction of minimal points from a list strictly sorted by `x`-coordinate. -/
noncomputable def minimalFilterM (pts : List Point2D) : TimeM ℕ (List Point2D) :=
  minimalFilterAux pts []

private theorem minimalFilterAux_time (pts acc : List Point2D) :
    (minimalFilterAux pts acc).time = pts.length + 1 := by
  induction pts generalizing acc with
  | nil => simp [minimalFilterAux]
  | cons p rest ih =>
    cases acc with
    | nil =>
      simp only [minimalFilterAux, TimeM.time_bind, TimeM.time_tick, ih,
        List.length_cons]
      omega
    | cons top stk =>
      unfold minimalFilterAux
      split_ifs <;> simp only [TimeM.time_bind, TimeM.time_tick, ih,
        List.length_cons] <;> omega

private theorem minimalFilterAux_spec (pts acc : List Point2D)
    (hpts : pts.Pairwise (fun p q ↦ p.1 < q.1))
    (hacc_x : acc.Pairwise (fun p q ↦ q.1 < p.1))
    (hacc_y : acc.Pairwise (fun p q ↦ p.2 < q.2))
    (hsep : ∀ a ∈ acc, ∀ p ∈ pts, a.1 < p.1) :
    let res := (minimalFilterAux pts acc).ret
    (∀ p ∈ res, p ∈ acc ∨ p ∈ pts) ∧
    res.length ≤ acc.length + pts.length ∧
    res.Pairwise (fun p q ↦ p.1 < q.1) ∧
    res.Pairwise (fun p q ↦ q.2 < p.2) ∧
    (∀ p ∈ acc, p ∈ res) ∧
    (∀ p ∈ pts, ∃ q ∈ res, q.1 ≤ p.1 ∧ q.2 ≤ p.2) := by
  induction pts generalizing acc with
  | nil =>
    simp only [minimalFilterAux, TimeM.ret_bind, TimeM.ret_pure, List.length_nil,
      add_zero, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨fun p hp ↦ Or.inl (List.mem_reverse.mp hp), by simp, ?_, ?_,
      fun p hp ↦ List.mem_reverse.mpr hp⟩
    · rw [List.pairwise_reverse]; exact hacc_x
    · rw [List.pairwise_reverse]; exact hacc_y
  | cons p rest ih =>
    have hrest : rest.Pairwise (fun a b ↦ a.1 < b.1) := (List.pairwise_cons.mp hpts).2
    have hp_lt : ∀ r ∈ rest, p.1 < r.1 := (List.pairwise_cons.mp hpts).1
    cases acc with
    | nil =>
      have hsub := ih [p] hrest (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
        (fun a ha r hr ↦ by rw [List.mem_singleton.mp ha]; exact hp_lt r hr)
      simp only [minimalFilterAux, TimeM.ret_bind, List.length_nil, zero_add,
        List.length_cons] at hsub ⊢
      refine ⟨?_, by omega, hsub.2.2.1, hsub.2.2.2.1, (fun _ h ↦ nomatch h), ?_⟩
      · intro q hq
        rcases hsub.1 q hq with hmem | hmem
        · rw [List.mem_singleton.mp hmem]
          exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem p hmem)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqrest
        · exact ⟨q, hsub.2.2.2.2.1 q List.mem_cons_self, le_rfl, le_rfl⟩
        · exact hsub.2.2.2.2.2 q hqrest
    | cons top stk =>
      unfold minimalFilterAux
      split_ifs with hlt
      · have hacc_x' : (p :: top :: stk).Pairwise (fun a b ↦ b.1 < a.1) :=
          List.pairwise_cons.mpr ⟨fun a ha ↦ hsep a ha p List.mem_cons_self, hacc_x⟩
        have hacc_y' : (p :: top :: stk).Pairwise (fun a b ↦ a.2 < b.2) := by
          refine List.pairwise_cons.mpr ⟨?_, hacc_y⟩
          intro a ha
          rcases List.mem_cons.mp ha with rfl | hastk
          · exact hlt
          · exact hlt.trans ((List.pairwise_cons.mp hacc_y).1 a hastk)
        have hsep' : ∀ a ∈ p :: top :: stk, ∀ r ∈ rest, a.1 < r.1 := by
          intro a ha r hr
          rcases List.mem_cons.mp ha with rfl | haold
          · exact hp_lt r hr
          · exact hsep a haold r (List.mem_cons_of_mem p hr)
        have hsub := ih (p :: top :: stk) hrest hacc_x' hacc_y' hsep'
        simp only [TimeM.ret_bind, List.length_cons] at hsub ⊢
        refine ⟨?_, by omega, hsub.2.2.1, hsub.2.2.2.1, ?_, ?_⟩
        · intro q hq
          rcases hsub.1 q hq with hmem | hmem
          · rcases List.mem_cons.mp hmem with rfl | hold
            · exact Or.inr List.mem_cons_self
            · exact Or.inl hold
          · exact Or.inr (List.mem_cons_of_mem p hmem)
        · intro q hq
          exact hsub.2.2.2.2.1 q (List.mem_cons_of_mem p hq)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqrest
          · exact ⟨q, hsub.2.2.2.2.1 q List.mem_cons_self, le_rfl, le_rfl⟩
          · exact hsub.2.2.2.2.2 q hqrest
      · have hsep' : ∀ a ∈ top :: stk, ∀ r ∈ rest, a.1 < r.1 :=
          fun a ha r hr ↦ hsep a ha r (List.mem_cons_of_mem p hr)
        have hsub := ih (top :: stk) hrest hacc_x hacc_y hsep'
        simp only [TimeM.ret_bind, List.length_cons] at hsub ⊢
        refine ⟨?_, by omega, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, ?_⟩
        · intro q hq
          rcases hsub.1 q hq with hmem | hmem
          · exact Or.inl hmem
          · exact Or.inr (List.mem_cons_of_mem p hmem)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqrest
          · exact ⟨top, hsub.2.2.2.2.1 top List.mem_cons_self,
              (hsep top List.mem_cons_self q List.mem_cons_self).le, not_lt.mp hlt⟩
          · exact hsub.2.2.2.2.2 q hqrest

/-! ### Step 2 of Graham Scan: Linear-time lower-hull stack scan -/

/-- Pop points from the lower-hull stack (stored with rightmost vertex at the head) while the
last turn `(a, b, p)` is non-left (`cross2D a b p ≤ 0`). -/
noncomputable def grahamPopM (p : Point2D) : List Point2D → TimeM ℕ (List Point2D)
  | b :: a :: stk => do
    TimeM.tick 1
    if cross2D a b p ≤ 0 then
      grahamPopM p (a :: stk)
    else
      pure (p :: b :: a :: stk)
  | stk => do
    TimeM.tick 1
    pure (p :: stk)

/-- Amortized potential bound on `grahamPopM`: `time + output.length ≤ input.length + 2`. -/
private theorem grahamPopM_time_add_length (p : Point2D) (stk : List Point2D) :
    (grahamPopM p stk).time + (grahamPopM p stk).ret.length = stk.length + 2 := by
  induction stk with
  | nil => simp [grahamPopM]
  | cons b rest ih =>
    cases rest with
    | nil => simp [grahamPopM]
    | cons a stk' =>
      unfold grahamPopM
      split_ifs with h
      · have hrec := ih
        simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
          List.length_cons] at hrec ⊢
        omega
      · simp [List.length_cons]
        omega

/-- Transitivity of `DominatedByChain` when every element of `H₁` is dominated by `H₂` and
`H₂` is strictly monotone in `x` and anti-monotone in `y`. -/
private theorem dominatedByChain_trans {H₁ H₂ : List Point2D} {q : Point2D}
    (h1 : DominatedByChain H₁ q) (h12 : ∀ u ∈ H₁, DominatedByChain H₂ u)
    (hH2x : H₂.Pairwise (fun u v ↦ u.1 < v.1))
    (hH2y : H₂.Pairwise (fun u v ↦ v.2 < u.2)) :
    DominatedByChain H₂ q := by
  have pair_of_three : ∀ {p₁ p₂ p₃ : Point2D}, p₁ ∈ H₂ → p₂ ∈ H₂ → p₃ ∈ H₂ →
      p₁.1 ≤ p₂.1 → p₂.1 ≤ p₃.1 → p₃.2 ≤ p₂.2 → p₂.2 ≤ p₁.2 →
      ∀ {w₁ w₂ w₃ : ℝ}, 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
        DominatedByChain H₂ (w₁ * p₁.1 + w₂ * p₂.1 + w₃ * p₃.1,
          w₁ * p₁.2 + w₂ * p₂.2 + w₃ * p₃.2) := by
    intro p₁ p₂ p₃ h1m h2m h3m h12x h23x h32y h21y w₁ w₂ w₃ hw1 hw2 hw3 hsum
    set xbar := w₁ * p₁.1 + w₂ * p₂.1 + w₃ * p₃.1 with hxbar_def
    set ybar := w₁ * p₁.2 + w₂ * p₂.2 + w₃ * p₃.2 with hybar_def
    have hxbar_ge1 : p₁.1 ≤ xbar := by
      rw [hxbar_def]
      have : 0 ≤ w₂ * (p₂.1 - p₁.1) := mul_nonneg hw2 (by linarith)
      have : 0 ≤ w₃ * (p₃.1 - p₁.1) := mul_nonneg hw3 (by linarith)
      have : w₁ * p₁.1 + w₂ * p₁.1 + w₃ * p₁.1 = p₁.1 := by
        calc w₁ * p₁.1 + w₂ * p₁.1 + w₃ * p₁.1 = (w₁ + w₂ + w₃) * p₁.1 := by ring
          _ = p₁.1 := by rw [hsum, one_mul]
      linarith
    have hxbar_le3 : xbar ≤ p₃.1 := by
      rw [hxbar_def]
      have : 0 ≤ w₁ * (p₃.1 - p₁.1) := mul_nonneg hw1 (by linarith)
      have : 0 ≤ w₂ * (p₃.1 - p₂.1) := mul_nonneg hw2 (by linarith)
      have : w₁ * p₃.1 + w₂ * p₃.1 + w₃ * p₃.1 = p₃.1 := by
        calc w₁ * p₃.1 + w₂ * p₃.1 + w₃ * p₃.1 = (w₁ + w₂ + w₃) * p₃.1 := by ring
          _ = p₃.1 := by rw [hsum, one_mul]
      linarith
    have hybar_ge3 : p₃.2 ≤ ybar := by
      rw [hybar_def]
      have : 0 ≤ w₁ * (p₁.2 - p₃.2) := mul_nonneg hw1 (by linarith)
      have : 0 ≤ w₂ * (p₂.2 - p₃.2) := mul_nonneg hw2 (by linarith)
      have : w₁ * p₃.2 + w₂ * p₃.2 + w₃ * p₃.2 = p₃.2 := by
        calc w₁ * p₃.2 + w₂ * p₃.2 + w₃ * p₃.2 = (w₁ + w₂ + w₃) * p₃.2 := by ring
          _ = p₃.2 := by rw [hsum, one_mul]
      linarith
    by_cases h13 : p₁.1 = p₃.1
    · refine ⟨p₃, h3m, p₃, h3m, le_rfl, le_rfl, 0, le_rfl, zero_le_one, ?_, ?_⟩
      · dsimp only; linarith
      · dsimp only; linarith
    · have h13lt : p₁.1 < p₃.1 := lt_of_le_of_ne (h12x.trans h23x) h13
      by_cases hturn : cross2D p₁ p₂ p₃ ≤ 0
      · have hpos : 0 < p₃.1 - p₁.1 := sub_pos.mpr h13lt
        set t := (xbar - p₁.1) / (p₃.1 - p₁.1)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxbar_ge1) hpos.le
        have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
        refine ⟨p₁, h1m, p₃, h3m, h13lt.le, h32y.trans h21y, t, ht0, ht1, ?_, ?_⟩
        · dsimp only
          have : (1 - t) * p₁.1 + t * p₃.1 = xbar := by
            simp only [t]; field_simp [hpos.ne']; ring
          linarith
        · dsimp only
          have hmul : (p₃.1 - p₁.1) * ((1 - t) * p₁.2 + t * p₃.2) ≤ (p₃.1 - p₁.1) * ybar := by
            have hid1 : (p₃.1 - p₁.1) * ((1 - t) * p₁.2 + t * p₃.2) =
                (p₃.1 - p₁.1) * p₁.2 + (xbar - p₁.1) * (p₃.2 - p₁.2) := by
              simp only [t]; field_simp [hpos.ne']; ring
            have hid2 : (p₃.1 - p₁.1) * ybar -
                ((p₃.1 - p₁.1) * p₁.2 + (xbar - p₁.1) * (p₃.2 - p₁.2)) =
                w₂ * (-cross2D p₁ p₂ p₃) := by
              simp only [hxbar_def, hybar_def, cross2D]
              have hw1_eq : w₁ = 1 - w₂ - w₃ := by linarith
              rw [hw1_eq]; ring
            have : 0 ≤ w₂ * (-cross2D p₁ p₂ p₃) := mul_nonneg hw2 (by linarith)
            linarith
          nlinarith
      · have hcpos : 0 < cross2D p₁ p₂ p₃ := lt_of_not_ge hturn
        by_cases hle2 : xbar ≤ p₂.1
        · by_cases h12eq : p₁.1 = p₂.1
          · refine ⟨p₂, h2m, p₂, h2m, le_rfl, le_rfl, 0, le_rfl, zero_le_one, ?_, ?_⟩
            · dsimp only; linarith
            · dsimp only
              have hw30 : w₃ = 0 := by
                have hge : p₂.1 + w₃ * (p₃.1 - p₂.1) = xbar := by
                  rw [hxbar_def, h12eq]
                  have hw12 : w₁ + w₂ = 1 - w₃ := by linarith
                  calc p₂.1 + w₃ * (p₃.1 - p₂.1) = (1 - w₃) * p₂.1 + w₃ * p₃.1 := by ring
                    _ = (w₁ + w₂) * p₂.1 + w₃ * p₃.1 := by rw [hw12]
                    _ = w₁ * p₂.1 + w₂ * p₂.1 + w₃ * p₃.1 := by ring
                have h23lt : 0 < p₃.1 - p₂.1 := by linarith
                nlinarith
              have hy_eq : ybar = w₁ * p₁.2 + w₂ * p₂.2 := by
                rw [hybar_def, hw30]; ring
              have : 0 ≤ w₁ * (p₁.2 - p₂.2) := mul_nonneg hw1 (by linarith)
              have : (w₁ + w₂) * p₂.2 = p₂.2 := by
                have : w₁ + w₂ = 1 := by linarith
                rw [this, one_mul]
              linarith
          · have h12lt : p₁.1 < p₂.1 := lt_of_le_of_ne h12x h12eq
            have hpos : 0 < p₂.1 - p₁.1 := sub_pos.mpr h12lt
            set t := (xbar - p₁.1) / (p₂.1 - p₁.1)
            have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxbar_ge1) hpos.le
            have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
            refine ⟨p₁, h1m, p₂, h2m, h12x, h21y, t, ht0, ht1, ?_, ?_⟩
            · dsimp only
              have : (1 - t) * p₁.1 + t * p₂.1 = xbar := by
                simp only [t]; field_simp [hpos.ne']; ring
              linarith
            · dsimp only
              have hmul : (p₂.1 - p₁.1) * ((1 - t) * p₁.2 + t * p₂.2) ≤
                  (p₂.1 - p₁.1) * ybar := by
                have hid1 : (p₂.1 - p₁.1) * ((1 - t) * p₁.2 + t * p₂.2) =
                    (p₂.1 - p₁.1) * p₁.2 + (xbar - p₁.1) * (p₂.2 - p₁.2) := by
                  simp only [t]; field_simp [hpos.ne']; ring
                have hid2 : (p₂.1 - p₁.1) * ybar -
                    ((p₂.1 - p₁.1) * p₁.2 + (xbar - p₁.1) * (p₂.2 - p₁.2)) =
                    w₃ * cross2D p₁ p₂ p₃ := by
                  simp only [hxbar_def, hybar_def, cross2D]
                  have hw1_eq : w₁ = 1 - w₂ - w₃ := by linarith
                  rw [hw1_eq]; ring
                have : 0 ≤ w₃ * cross2D p₁ p₂ p₃ := mul_nonneg hw3 hcpos.le
                linarith
              nlinarith
        · have hxgt : p₂.1 < xbar := not_le.mp hle2
          have h23lt : p₂.1 < p₃.1 := lt_of_lt_of_le hxgt hxbar_le3
          have hpos : 0 < p₃.1 - p₂.1 := sub_pos.mpr h23lt
          set t := (xbar - p₂.1) / (p₃.1 - p₂.1)
          have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxgt.le) hpos.le
          have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
          refine ⟨p₂, h2m, p₃, h3m, h23x, h32y, t, ht0, ht1, ?_, ?_⟩
          · dsimp only
            have : (1 - t) * p₂.1 + t * p₃.1 = xbar := by
              simp only [t]; field_simp [hpos.ne']; ring
            linarith
          · dsimp only
            have hmul : (p₃.1 - p₂.1) * ((1 - t) * p₂.2 + t * p₃.2) ≤
                (p₃.1 - p₂.1) * ybar := by
              have hid1 : (p₃.1 - p₂.1) * ((1 - t) * p₂.2 + t * p₃.2) =
                  (p₃.1 - p₂.1) * p₂.2 + (xbar - p₂.1) * (p₃.2 - p₂.2) := by
                simp only [t]; field_simp [hpos.ne']; ring
              have hid2 : (p₃.1 - p₂.1) * ybar -
                  ((p₃.1 - p₂.1) * p₂.2 + (xbar - p₂.1) * (p₃.2 - p₂.2)) =
                  w₁ * cross2D p₁ p₂ p₃ := by
                simp only [hxbar_def, hybar_def, cross2D]
                have hw2_eq : w₂ = 1 - w₁ - w₃ := by linarith
                rw [hw2_eq]; ring
              have : 0 ≤ w₁ * cross2D p₁ p₂ p₃ := mul_nonneg hw1 hcpos.le
              linarith
            nlinarith
  have hord : ∀ {a b : Point2D}, a ∈ H₂ → b ∈ H₂ → a.1 ≤ b.1 → b.2 ≤ a.2 := by
    intro a b ha hb hle
    rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (List.pairwise_iff_getElem.mp hH2y i j hi hj hij).le
    · exact le_rfl
    · have := List.pairwise_iff_getElem.mp hH2x j i hj hi hji
      linarith
  have dom_mono : ∀ {r s : Point2D}, DominatedByChain H₂ r → r.1 ≤ s.1 → r.2 ≤ s.2 →
      DominatedByChain H₂ s := by
    rintro r s ⟨u, hu, v, hv, hux, hvy, t, ht0, ht1, hrx, hry⟩ hsx hsy
    exact ⟨u, hu, v, hv, hux, hvy, t, ht0, ht1, hrx.trans hsx, hry.trans hsy⟩
  have pair_of_three_any : ∀ {a b c : Point2D}, a ∈ H₂ → b ∈ H₂ → c ∈ H₂ →
      ∀ {wa wb wc : ℝ}, 0 ≤ wa → 0 ≤ wb → 0 ≤ wc → wa + wb + wc = 1 →
        DominatedByChain H₂ (wa * a.1 + wb * b.1 + wc * c.1,
          wa * a.2 + wb * b.2 + wc * c.2) := by
    intro a b c ha hb hc wa wb wc hwa hwb hwc hsum
    have go : ∀ {p₁ p₂ p₃ : Point2D} {w₁ w₂ w₃ : ℝ},
        p₁ ∈ H₂ → p₂ ∈ H₂ → p₃ ∈ H₂ → p₁.1 ≤ p₂.1 → p₂.1 ≤ p₃.1 →
        0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
        DominatedByChain H₂ (w₁ * p₁.1 + w₂ * p₂.1 + w₃ * p₃.1,
          w₁ * p₁.2 + w₂ * p₂.2 + w₃ * p₃.2) :=
      fun h1m h2m h3m h12 h23 hw1 hw2 hw3 hs ↦
        pair_of_three h1m h2m h3m h12 h23 (hord h2m h3m h23) (hord h1m h2m h12) hw1 hw2 hw3 hs
    rcases le_total a.1 b.1 with hab | hba
    · rcases le_total b.1 c.1 with hbc | hcb
      · exact go ha hb hc hab hbc hwa hwb hwc hsum
      · rcases le_total a.1 c.1 with hac | hca
        · convert go ha hc hb hac hcb hwa hwc hwb (by linarith) using 1; ext <;> ring
        · convert go hc ha hb hca hab hwc hwa hwb (by linarith) using 1; ext <;> ring
    · rcases le_total a.1 c.1 with hac | hca
      · convert go hb ha hc hba hac hwb hwa hwc (by linarith) using 1; ext <;> ring
      · rcases le_total b.1 c.1 with hbc | hcb
        · convert go hb hc ha hbc hca hwb hwc hwa (by linarith) using 1; ext <;> ring
        · convert go hc hb ha hcb hba hwc hwb hwa (by linarith) using 1; ext <;> ring
  obtain ⟨u, hu, v, hv, _, _, t, ht0, ht1, hqx, hqy⟩ := h1
  obtain ⟨u₁, hu₁, u₂, hu₂, _, _, s₁, hs10, hs11, hux, huy⟩ := h12 u hu
  obtain ⟨v₁, hv₁, v₂, hv₂, _, _, s₂, hs20, hs21, hvx, hvy⟩ := h12 v hv
  set a₁ := (1 - t) * (1 - s₁)
  set a₂ := (1 - t) * s₁
  set a₃ := t * (1 - s₂)
  set a₄ := t * s₂
  have ha1 : 0 ≤ a₁ := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hs11)
  have ha2 : 0 ≤ a₂ := mul_nonneg (sub_nonneg.mpr ht1) hs10
  have ha3 : 0 ≤ a₃ := mul_nonneg ht0 (sub_nonneg.mpr hs21)
  have ha4 : 0 ≤ a₄ := mul_nonneg ht0 hs20
  have hsum4 : a₁ + a₂ + a₃ + a₄ = 1 := by simp only [a₁, a₂, a₃, a₄]; ring
  have hq4x : a₁ * u₁.1 + a₂ * u₂.1 + a₃ * v₁.1 + a₄ * v₂.1 ≤ q.1 := by
    have : (1 - t) * ((1 - s₁) * u₁.1 + s₁ * u₂.1) + t * ((1 - s₂) * v₁.1 + s₂ * v₂.1) ≤ q.1 := by
      nlinarith
    have hid : a₁ * u₁.1 + a₂ * u₂.1 + a₃ * v₁.1 + a₄ * v₂.1 =
        (1 - t) * ((1 - s₁) * u₁.1 + s₁ * u₂.1) + t * ((1 - s₂) * v₁.1 + s₂ * v₂.1) := by
      simp only [a₁, a₂, a₃, a₄]; ring
    linarith
  have hq4y : a₁ * u₁.2 + a₂ * u₂.2 + a₃ * v₁.2 + a₄ * v₂.2 ≤ q.2 := by
    have : (1 - t) * ((1 - s₁) * u₁.2 + s₁ * u₂.2) + t * ((1 - s₂) * v₁.2 + s₂ * v₂.2) ≤ q.2 := by
      nlinarith
    have hid : a₁ * u₁.2 + a₂ * u₂.2 + a₃ * v₁.2 + a₄ * v₂.2 =
        (1 - t) * ((1 - s₁) * u₁.2 + s₁ * u₂.2) + t * ((1 - s₂) * v₁.2 + s₂ * v₂.2) := by
      simp only [a₁, a₂, a₃, a₄]; ring
    linarith
  by_cases hs123 : a₁ + a₂ + a₃ = 0
  · have ha4_eq : a₄ = 1 := by linarith
    have ha10 : a₁ = 0 := by linarith
    have ha20 : a₂ = 0 := by linarith
    have ha30 : a₃ = 0 := by linarith
    refine ⟨v₂, hv₂, v₂, hv₂, le_rfl, le_rfl, 0, le_rfl, zero_le_one, ?_, ?_⟩
    · simp only [sub_zero, one_mul, zero_mul, add_zero]
      rw [ha10, ha20, ha30, ha4_eq] at hq4x; linarith
    · simp only [sub_zero, one_mul, zero_mul, add_zero]
      rw [ha10, ha20, ha30, ha4_eq] at hq4y; linarith
  · have hpos : 0 < a₁ + a₂ + a₃ := lt_of_le_of_ne (by linarith) (Ne.symm hs123)
    set S := a₁ + a₂ + a₃
    have hdom3 := pair_of_three_any hu₁ hu₂ hv₁
      (div_nonneg ha1 hpos.le) (div_nonneg ha2 hpos.le) (div_nonneg ha3 hpos.le)
      (by field_simp [hpos.ne']; ring)
    obtain ⟨w₁, hw₁, w₂, hw₂, _, _, r, hr0, hr1, hwx, hwy⟩ := hdom3
    have hdom_final := pair_of_three_any hw₁ hw₂ hv₂
      (mul_nonneg hpos.le (sub_nonneg.mpr hr1)) (mul_nonneg hpos.le hr0) ha4
      (by simp only [S]; linarith)
    refine dom_mono hdom_final ?_ ?_
    · dsimp only
      have h1 : S * ((1 - r) * w₁.1 + r * w₂.1) ≤ a₁ * u₁.1 + a₂ * u₂.1 + a₃ * v₁.1 :=
        calc S * ((1 - r) * w₁.1 + r * w₂.1)
            ≤ S * ((a₁ / S) * u₁.1 + (a₂ / S) * u₂.1 + (a₃ / S) * v₁.1) :=
              mul_le_mul_of_nonneg_left hwx hpos.le
          _ = a₁ * u₁.1 + a₂ * u₂.1 + a₃ * v₁.1 := by field_simp [hpos.ne']
      linarith
    · dsimp only
      have h1 : S * ((1 - r) * w₁.2 + r * w₂.2) ≤ a₁ * u₁.2 + a₂ * u₂.2 + a₃ * v₁.2 :=
        calc S * ((1 - r) * w₁.2 + r * w₂.2)
            ≤ S * ((a₁ / S) * u₁.2 + (a₂ / S) * u₂.2 + (a₃ / S) * v₁.2) :=
              mul_le_mul_of_nonneg_left hwy hpos.le
          _ = a₁ * u₁.2 + a₂ * u₂.2 + a₃ * v₁.2 := by field_simp [hpos.ne']
      linarith

/-- Every point on the input stack either survives in `(grahamPopM p stk).ret` or is dominated
by `(grahamPopM p stk).ret`. Also preserves stack invariants. -/
private theorem grahamPopM_spec (p : Point2D) (stk : List Point2D)
    (hx : stk.Pairwise (fun u v ↦ v.1 < u.1))
    (hy : stk.Pairwise (fun u v ↦ u.2 < v.2))
    (hturn : ∀ i : ℕ, (hi : i + 2 < stk.length) →
      0 < cross2D stk[i + 2] stk[i + 1] stk[i])
    (hpx : ∀ u ∈ stk, u.1 < p.1)
    (hpy : ∀ u ∈ stk, p.2 < u.2) :
    let res := (grahamPopM p stk).ret
    (∀ u ∈ res, u = p ∨ u ∈ stk) ∧
    p ∈ res ∧
    res.Pairwise (fun u v ↦ v.1 < u.1) ∧
    res.Pairwise (fun u v ↦ u.2 < v.2) ∧
    (∀ i : ℕ, (hi : i + 2 < res.length) →
      0 < cross2D res[i + 2] res[i + 1] res[i]) ∧
    (∀ u ∈ stk, DominatedByChain res u) := by
  induction stk with
  | nil =>
    simp only [grahamPopM, TimeM.ret_bind, TimeM.ret_pure, List.mem_singleton,
      List.pairwise_singleton, List.length_singleton, List.not_mem_nil, false_implies,
      implies_true, and_true, true_and]
    refine ⟨fun u hu ↦ Or.inl hu, fun i hi ↦ by omega⟩
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp only [grahamPopM, TimeM.ret_bind, TimeM.ret_pure, List.mem_cons,
        List.not_mem_nil, or_false, List.length_cons, List.length_nil]
      refine ⟨fun u hu ↦ hu, Or.inl trivial, ?_, ?_, fun i hi ↦ by omega, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
        intro u hu
        rw [List.mem_singleton.mp hu]
        exact hpx b List.mem_cons_self
      · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
        intro u hu
        rw [List.mem_singleton.mp hu]
        exact hpy b List.mem_cons_self
      · intro u hu
        rw [hu]
        exact dominatedByChain_of_mem (by simp)
    | cons a stk' =>
      dsimp only
      unfold grahamPopM
      split_ifs with hcross
      · have hx' : (a :: stk').Pairwise (fun u v ↦ v.1 < u.1) := (List.pairwise_cons.mp hx).2
        have hy' : (a :: stk').Pairwise (fun u v ↦ u.2 < v.2) := (List.pairwise_cons.mp hy).2
        have hturn' : ∀ i : ℕ, (hi : i + 2 < (a :: stk').length) →
            0 < cross2D (a :: stk')[i + 2] (a :: stk')[i + 1] (a :: stk')[i] := by
          intro i hi
          have := hturn (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
          simpa using this
        have hpx' : ∀ u ∈ a :: stk', u.1 < p.1 := fun u hu ↦ hpx u (List.mem_cons_of_mem b hu)
        have hpy' : ∀ u ∈ a :: stk', p.2 < u.2 := fun u hu ↦ hpy u (List.mem_cons_of_mem b hu)
        have hsub := ih hx' hy' hturn' hpx' hpy'
        simp only [TimeM.ret_bind] at hsub ⊢
        refine ⟨?_, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, ?_⟩
        · intro u hu
          rcases hsub.1 u hu with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem b hmem)
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hmem
          · have habx : a.1 < u.1 := (List.pairwise_cons.mp hx).1 a List.mem_cons_self
            have hbp : u.1 < p.1 := hpx u List.mem_cons_self
            have hap : a.1 < p.1 := habx.trans hbp
            have hapy : p.2 < a.2 := hpy' a List.mem_cons_self
            have hpa_pos : 0 < p.1 - a.1 := sub_pos.mpr hap
            set lam := (u.1 - a.1) / (p.1 - a.1)
            have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr habx.le) hpa_pos.le
            have hlam1 : lam ≤ 1 := (div_le_one hpa_pos).mpr (by linarith)
            have hux_eq : (1 - lam) * a.1 + lam * p.1 = u.1 := by
              simp only [lam]; field_simp [hpa_pos.ne']; ring
            have huy_le : (1 - lam) * a.2 + lam * p.2 ≤ u.2 := by
              have hc : (u.1 - a.1) * (p.2 - a.2) ≤ (u.2 - a.2) * (p.1 - a.1) := by
                simp only [cross2D] at hcross; linarith
              have hmul : (p.1 - a.1) * ((1 - lam) * a.2 + lam * p.2) ≤ (p.1 - a.1) * u.2 := by
                have hid : (p.1 - a.1) * ((1 - lam) * a.2 + lam * p.2) =
                    (p.1 - a.1) * a.2 + (u.1 - a.1) * (p.2 - a.2) := by
                  simp only [lam]; field_simp [hpa_pos.ne']; ring
                linarith
              nlinarith
            have hdom_ap : DominatedByChain [a, p] u :=
              ⟨a, List.mem_cons_self, p, List.mem_cons_of_mem a List.mem_cons_self,
                hap.le, hapy.le, lam, hlam0, hlam1, hux_eq.le, huy_le⟩
            have hrev_dom : ∀ q, DominatedByChain (grahamPopM p (a :: stk')).ret q →
                DominatedByChain (grahamPopM p (a :: stk')).ret.reverse q := by
              rintro q ⟨w₁, hw₁, w₂, hw₂, h12x, h12y, t, ht0, ht1, hxle, hyle⟩
              exact ⟨w₁, List.mem_reverse.mpr hw₁, w₂, List.mem_reverse.mpr hw₂, h12x, h12y,
                t, ht0, ht1, hxle, hyle⟩
            have h12 : ∀ v ∈ [a, p], DominatedByChain (grahamPopM p (a :: stk')).ret.reverse v := by
              intro v hv
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact hrev_dom v (hsub.2.2.2.2.2 v List.mem_cons_self)
              · rw [List.mem_singleton.mp hv']
                exact hrev_dom p (dominatedByChain_of_mem hsub.2.1)
            have hres_rev := dominatedByChain_trans hdom_ap h12
              (by rw [List.pairwise_reverse]; exact hsub.2.2.1)
              (by rw [List.pairwise_reverse]; exact hsub.2.2.2.1)
            obtain ⟨w₁, hw₁, w₂, hw₂, h12x, h12y, t, ht0, ht1, hxle, hyle⟩ := hres_rev
            exact ⟨w₁, List.mem_reverse.mp hw₁, w₂, List.mem_reverse.mp hw₂, h12x, h12y,
              t, ht0, ht1, hxle, hyle⟩
          · exact hsub.2.2.2.2.2 u hmem
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        have hcross_pos : 0 < cross2D a b p := not_le.mp hcross
        refine ⟨fun u hu ↦ List.mem_cons.mp hu, List.mem_cons_self,
          List.pairwise_cons.mpr ⟨hpx, hx⟩, List.pairwise_cons.mpr ⟨hpy, hy⟩, ?_,
          fun u hu ↦ dominatedByChain_of_mem (List.mem_cons_of_mem p hu)⟩
        intro i hi
        cases i with
        | zero => simpa using hcross_pos
        | succ k =>
          have := hturn k (by simp only [List.length_cons] at hi ⊢; omega)
          simpa using this

/-- Main loop of Graham scan on an `x`-increasing, `y`-decreasing list of minimal points. -/
noncomputable def grahamLoopM : List Point2D → List Point2D → TimeM ℕ (List Point2D)
  | [], stk => do
    TimeM.tick 1
    pure stk.reverse
  | p :: rest, stk => do
    let stk' ← grahamPopM p stk
    grahamLoopM rest stk'

/-- Linear-time Graham scan (`main.tex:113`) reducing an `x`-sorted point list to its strictly
convex lower-left hull chain. -/
noncomputable def grahamLowerHullM (pts : List Point2D) : TimeM ℕ (List Point2D) := do
  let mins ← minimalFilterM pts
  grahamLoopM mins []

private theorem grahamLoopM_time (pts stk : List Point2D) :
    (grahamLoopM pts stk).time + (grahamLoopM pts stk).ret.length =
      stk.length + 2 * pts.length + 1 := by
  induction pts generalizing stk with
  | nil => simp [grahamLoopM]; omega
  | cons p rest ih =>
    simp only [grahamLoopM, TimeM.time_bind, TimeM.ret_bind, List.length_cons]
    have h1 := grahamPopM_time_add_length p stk
    have h2 := ih (grahamPopM p stk).ret
    omega

private theorem grahamLoopM_spec (pts stk : List Point2D)
    (hpts_x : pts.Pairwise (fun u v ↦ u.1 < v.1))
    (hpts_y : pts.Pairwise (fun u v ↦ v.2 < u.2))
    (hstk_x : stk.Pairwise (fun u v ↦ v.1 < u.1))
    (hstk_y : stk.Pairwise (fun u v ↦ u.2 < v.2))
    (hturn : ∀ i : ℕ, (hi : i + 2 < stk.length) →
      0 < cross2D stk[i + 2] stk[i + 1] stk[i])
    (hsep_x : ∀ a ∈ stk, ∀ p ∈ pts, a.1 < p.1)
    (hsep_y : ∀ a ∈ stk, ∀ p ∈ pts, p.2 < a.2) :
    let res := (grahamLoopM pts stk).ret
    (∀ u ∈ res, u ∈ stk ∨ u ∈ pts) ∧
    IsLowerLeftConvexChain res ∧
    (∀ u ∈ stk, DominatedByChain res u) ∧
    (∀ u ∈ pts, DominatedByChain res u) := by
  induction pts generalizing stk with
  | nil =>
    simp only [grahamLoopM, TimeM.ret_bind, TimeM.ret_pure, List.not_mem_nil,
      or_false, false_implies, implies_true, and_true]
    refine ⟨fun u hu ↦ List.mem_reverse.mp hu, ?_,
      fun u hu ↦ dominatedByChain_of_mem (List.mem_reverse.mpr hu)⟩
    refine ⟨by rw [List.pairwise_reverse]; exact hstk_x,
            by rw [List.pairwise_reverse]; exact hstk_y, ?_⟩
    intro i hi
    have hlen : stk.reverse.length = stk.length := List.length_reverse
    set j := stk.length - 1 - (i + 2)
    have hj : j + 2 < stk.length := by omega
    have h0 : stk.reverse[i] = stk[j + 2] := by
      rw [List.getElem_reverse]
      congr 1; omega
    have h1 : stk.reverse[i + 1] = stk[j + 1] := by
      rw [List.getElem_reverse]
      congr 1; omega
    have h2 : stk.reverse[i + 2] = stk[j] := by
      rw [List.getElem_reverse]
    rw [h0, h1, h2]
    exact hturn j hj
  | cons p rest ih =>
    have hrest_x := (List.pairwise_cons.mp hpts_x).2
    have hrest_y := (List.pairwise_cons.mp hpts_y).2
    have hp_lt_x := (List.pairwise_cons.mp hpts_x).1
    have hp_gt_y := (List.pairwise_cons.mp hpts_y).1
    have hpop := grahamPopM_spec p stk hstk_x hstk_y hturn
      (fun a ha ↦ hsep_x a ha p List.mem_cons_self)
      (fun a ha ↦ hsep_y a ha p List.mem_cons_self)
    set stk' := (grahamPopM p stk).ret
    have hsep_x' : ∀ a ∈ stk', ∀ r ∈ rest, a.1 < r.1 := by
      intro a ha r hr
      rcases hpop.1 a ha with rfl | hold
      · exact hp_lt_x r hr
      · exact hsep_x a hold r (List.mem_cons_of_mem p hr)
    have hsep_y' : ∀ a ∈ stk', ∀ r ∈ rest, r.2 < a.2 := by
      intro a ha r hr
      rcases hpop.1 a ha with rfl | hold
      · exact hp_gt_y r hr
      · exact hsep_y a hold r (List.mem_cons_of_mem p hr)
    have hsub := ih stk' hrest_x hrest_y hpop.2.2.1 hpop.2.2.2.1 hpop.2.2.2.2.1 hsep_x' hsep_y'
    simp only [grahamLoopM, TimeM.ret_bind]
    refine ⟨?_, hsub.2.1, ?_, ?_⟩
    · intro u hu
      rcases hsub.1 u hu with hmem | hmem
      · rcases hpop.1 u hmem with rfl | hold
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hold
      · exact Or.inr (List.mem_cons_of_mem p hmem)
    · intro u hu
      exact dominatedByChain_trans (hpop.2.2.2.2.2 u hu) hsub.2.2.1 hsub.2.1.1 hsub.2.1.2.1
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hrest
      · exact hsub.2.2.1 u hpop.2.1
      · exact hsub.2.2.2 u hrest

/-- **Graham Scan Specification (`main.tex:113`)**:
For any list `pts` of `m` planar points strictly sorted by `x`-coordinate, `grahamLowerHullM pts`
runs in `≤ 3 * m + 2` ticks (`O(m)` time), returns a sublist `H` forming a strictly convex
lower-left hull chain (`IsLowerLeftConvexChain H`), and for every `(a, b)` with `a ≤ p.1` and
`b ≤ p.2` on `pts`, the minimum of `(p.1 - a)(p.2 - b)` over `pts` is attained on `H`. -/
theorem grahamLowerHullM_spec (pts : List Point2D) (hpts : pts.Pairwise (fun p q ↦ p.1 < q.1)) :
    let H := (grahamLowerHullM pts).ret
    (grahamLowerHullM pts).time ≤ 3 * pts.length + 2 ∧
    (∀ p ∈ H, p ∈ pts) ∧
    H.length ≤ pts.length ∧
    IsLowerLeftConvexChain H ∧
    (∀ a b : ℝ, (∀ p ∈ pts, a ≤ p.1 ∧ b ≤ p.2) →
      ∀ q ∈ pts, ∃ p ∈ H, shiftedProduct a b p ≤ shiftedProduct a b q) := by
  have hmin_time := minimalFilterAux_time pts []
  have hmin_spec := minimalFilterAux_spec pts [] hpts List.Pairwise.nil List.Pairwise.nil
    (fun _ h ↦ nomatch h)
  set mins := (minimalFilterM pts).ret
  have hloop_time := grahamLoopM_time mins []
  have hloop_spec := grahamLoopM_spec mins [] hmin_spec.2.2.1 hmin_spec.2.2.2.1
    List.Pairwise.nil List.Pairwise.nil (fun i hi ↦ by simp at hi)
    (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
  have htime : (grahamLowerHullM pts).time ≤ 3 * pts.length + 2 := by
    have hlen : mins.length ≤ pts.length := by simpa [mins, minimalFilterM] using hmin_spec.2.1
    have hgt : (grahamLowerHullM pts).time =
        (minimalFilterAux pts []).time + (grahamLoopM mins []).time := by
      simp [grahamLowerHullM, minimalFilterM, mins]
    simp only [List.length_nil, zero_add] at hloop_time
    omega
  have hsub : ∀ p ∈ (grahamLowerHullM pts).ret, p ∈ pts := by
    intro p hp
    rcases hloop_spec.1 p hp with hnil | hmins
    · exact nomatch hnil
    · rcases hmin_spec.1 p hmins with hnil | hmem
      · exact nomatch hnil
      · exact hmem
  have hlen_le : (grahamLowerHullM pts).ret.length ≤ pts.length := by
    classical
    have hnd_H : (grahamLowerHullM pts).ret.Nodup :=
      hloop_spec.2.1.1.imp (fun {u v} huv heq ↦ by rw [heq] at huv; exact lt_irrefl _ huv)
    have hnd_pts : pts.Nodup :=
      hpts.imp (fun {u v} huv heq ↦ by rw [heq] at huv; exact lt_irrefl _ huv)
    calc (grahamLowerHullM pts).ret.length
        = (grahamLowerHullM pts).ret.toFinset.card := (List.toFinset_card_of_nodup hnd_H).symm
      _ ≤ pts.toFinset.card := Finset.card_le_card (fun p hp ↦
          List.mem_toFinset.mpr (hsub p (List.mem_toFinset.mp hp)))
      _ = pts.length := List.toFinset_card_of_nodup hnd_pts
  refine ⟨htime, hsub, hlen_le, hloop_spec.2.1, ?_⟩
  intro a b hbounds q hq
  obtain ⟨r, hr_mins, hrx, hry⟩ := hmin_spec.2.2.2.2.2 q hq
  have hdom_r : DominatedByChain (grahamLowerHullM pts).ret r := hloop_spec.2.2.2 r hr_mins
  have hdom_q : DominatedByChain (grahamLowerHullM pts).ret q := by
    obtain ⟨u, hu, v, hv, hux, hvy, t, ht0, ht1, h1, h2⟩ := hdom_r
    exact ⟨u, hu, v, hv, hux, hvy, t, ht0, ht1, h1.trans hrx, h2.trans hry⟩
  exact min_shiftedProduct_le_of_dominated (fun p hp ↦ hbounds p (hsub p hp)) hdom_q

/-! ### Stack Algorithm for Maximal Points (`main.tex:189`) -/

/-- Pop elements from the maximal-point stack (stored rightmost-first) whose `y`-coordinate is
`≤ p.2`. -/
noncomputable def maximalPopM (p : Point2D) : List Point2D → TimeM ℕ (List Point2D)
  | [] => do
    TimeM.tick 1
    pure [p]
  | top :: stk => do
    TimeM.tick 1
    if top.2 ≤ p.2 then
      maximalPopM p stk
    else
      pure (p :: top :: stk)

private theorem maximalPopM_time_add_length (p : Point2D) (stk : List Point2D) :
    (maximalPopM p stk).time + (maximalPopM p stk).ret.length = stk.length + 2 := by
  induction stk with
  | nil => simp [maximalPopM]
  | cons top stk' ih =>
    unfold maximalPopM
    split_ifs with h
    · simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
        List.length_cons] at ih ⊢
      omega
    · simp [List.length_cons]
      omega

private theorem maximalPopM_spec (p : Point2D) (stk : List Point2D)
    (hx : stk.Pairwise (fun u v ↦ v.1 < u.1))
    (hy : stk.Pairwise (fun u v ↦ u.2 < v.2))
    (hpx : ∀ u ∈ stk, u.1 < p.1) :
    let res := (maximalPopM p stk).ret
    (∀ u ∈ res, u = p ∨ u ∈ stk) ∧
    p ∈ res ∧
    res.Pairwise (fun u v ↦ v.1 < u.1) ∧
    res.Pairwise (fun u v ↦ u.2 < v.2) ∧
    (∀ u ∈ stk, u ∈ res ∨ (u.1 ≤ p.1 ∧ u.2 ≤ p.2)) := by
  induction stk with
  | nil =>
    simp [maximalPopM]
  | cons top stk' ih =>
    dsimp only
    unfold maximalPopM
    split_ifs with hle
    · have hsub := ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2
        (fun u hu ↦ hpx u (List.mem_cons_of_mem top hu))
      simp only [TimeM.ret_bind] at hsub ⊢
      refine ⟨?_, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, ?_⟩
      · intro u hu
        rcases hsub.1 u hu with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem top hmem)
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact Or.inr ⟨(hpx u List.mem_cons_self).le, hle⟩
        · exact hsub.2.2.2.2 u hmem
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      have hgt : p.2 < top.2 := not_le.mp hle
      have hpy : ∀ u ∈ top :: stk', p.2 < u.2 := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact hgt
        · exact hgt.trans ((List.pairwise_cons.mp hy).1 u hmem)
      refine ⟨fun u hu ↦ List.mem_cons.mp hu, List.mem_cons_self,
        List.pairwise_cons.mpr ⟨hpx, hx⟩, List.pairwise_cons.mpr ⟨hpy, hy⟩,
        fun u hu ↦ Or.inl (List.mem_cons_of_mem p hu)⟩

/-- Main loop of the stack algorithm extracting all Pareto-maximal points from `x`-sorted input. -/
noncomputable def maximalLoopM : List Point2D → List Point2D → TimeM ℕ (List Point2D)
  | [], stk => do
    TimeM.tick 1
    pure stk.reverse
  | p :: rest, stk => do
    let stk' ← maximalPopM p stk
    maximalLoopM rest stk'

/-- Linear-time stack algorithm (`main.tex:189`) extracting all maximal points from an `x`-sorted
point list. -/
noncomputable def maximalScanM (pts : List Point2D) : TimeM ℕ (List Point2D) :=
  maximalLoopM pts []

private theorem maximalLoopM_time (pts stk : List Point2D) :
    (maximalLoopM pts stk).time + (maximalLoopM pts stk).ret.length =
      stk.length + 2 * pts.length + 1 := by
  induction pts generalizing stk with
  | nil => simp [maximalLoopM]; omega
  | cons p rest ih =>
    simp only [maximalLoopM, TimeM.time_bind, TimeM.ret_bind, List.length_cons]
    have h1 := maximalPopM_time_add_length p stk
    have h2 := ih (maximalPopM p stk).ret
    omega

private theorem maximalLoopM_spec (pts stk : List Point2D)
    (hpts : pts.Pairwise (fun u v ↦ u.1 < v.1))
    (hstk_x : stk.Pairwise (fun u v ↦ v.1 < u.1))
    (hstk_y : stk.Pairwise (fun u v ↦ u.2 < v.2))
    (hsep : ∀ a ∈ stk, ∀ p ∈ pts, a.1 < p.1) :
    let res := (maximalLoopM pts stk).ret
    (∀ u ∈ res, u ∈ stk ∨ u ∈ pts) ∧
    res.Pairwise (fun u v ↦ u.1 < v.1) ∧
    res.Pairwise (fun u v ↦ v.2 < u.2) ∧
    (∀ u ∈ stk, ∃ v ∈ res, u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∧
    (∀ u ∈ pts, ∃ v ∈ res, u.1 ≤ v.1 ∧ u.2 ≤ v.2) := by
  induction pts generalizing stk with
  | nil =>
    simp only [maximalLoopM, TimeM.ret_bind, TimeM.ret_pure, List.not_mem_nil,
      or_false, false_implies, implies_true, and_true]
    refine ⟨fun u hu ↦ List.mem_reverse.mp hu,
      by rw [List.pairwise_reverse]; exact hstk_x,
      by rw [List.pairwise_reverse]; exact hstk_y,
      fun u hu ↦ ⟨u, List.mem_reverse.mpr hu, le_rfl, le_rfl⟩⟩
  | cons p rest ih =>
    have hrest := (List.pairwise_cons.mp hpts).2
    have hp_lt := (List.pairwise_cons.mp hpts).1
    have hpop := maximalPopM_spec p stk hstk_x hstk_y
      (fun a ha ↦ hsep a ha p List.mem_cons_self)
    set stk' := (maximalPopM p stk).ret
    have hsep' : ∀ a ∈ stk', ∀ r ∈ rest, a.1 < r.1 := by
      intro a ha r hr
      rcases hpop.1 a ha with rfl | hold
      · exact hp_lt r hr
      · exact hsep a hold r (List.mem_cons_of_mem p hr)
    have hsub := ih stk' hrest hpop.2.2.1 hpop.2.2.2.1 hsep'
    simp only [maximalLoopM, TimeM.ret_bind]
    refine ⟨?_, hsub.2.1, hsub.2.2.1, ?_, ?_⟩
    · intro u hu
      rcases hsub.1 u hu with hmem | hmem
      · rcases hpop.1 u hmem with rfl | hold
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hold
      · exact Or.inr (List.mem_cons_of_mem p hmem)
    · intro u hu
      rcases hpop.2.2.2.2 u hu with hmem | ⟨hux, huy⟩
      · exact hsub.2.2.2.1 u hmem
      · obtain ⟨v, hv, hvx, hvy⟩ := hsub.2.2.2.1 p hpop.2.1
        exact ⟨v, hv, hux.trans hvx, huy.trans hvy⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact hsub.2.2.2.1 u hpop.2.1
      · exact hsub.2.2.2.2 u hmem

/-- **Maximal-Point Stack Scan Specification (`main.tex:189`)**:
For any list `pts` of `m` planar points strictly sorted by `x`-coordinate, `maximalScanM pts`
runs in `≤ 2 * m + 1` ticks (`O(m)` time), returns the exact list of Pareto-maximal points of
`pts` in strictly increasing `x`-order and strictly decreasing `y`-order, and preserves the exact
maximum of `(p.1 - a)(p.2 - b)` for all `a ≤ p.1`, `b ≤ p.2`. -/
theorem maximalScanM_spec (pts : List Point2D) (hpts : pts.Pairwise (fun p q ↦ p.1 < q.1)) :
    let M := (maximalScanM pts).ret
    (maximalScanM pts).time ≤ 2 * pts.length + 1 ∧
    (∀ p, p ∈ M ↔ IsMaximal {q | q ∈ pts} p) ∧
    M.length ≤ pts.length ∧
    M.Pairwise (fun u v ↦ u.1 < v.1) ∧
    M.Pairwise (fun u v ↦ v.2 < u.2) ∧
    (∀ a b : ℝ, (∀ p ∈ pts, a ≤ p.1 ∧ b ≤ p.2) →
      ∀ q ∈ pts, ∃ p ∈ M, shiftedProduct a b q ≤ shiftedProduct a b p) := by
  have htime := maximalLoopM_time pts []
  have hspec := maximalLoopM_spec pts [] hpts List.Pairwise.nil List.Pairwise.nil
    (fun _ h ↦ nomatch h)
  have hsub : ∀ p ∈ (maximalScanM pts).ret, p ∈ pts := by
    intro p hp
    rcases hspec.1 p hp with hnil | hmem
    · exact nomatch hnil
    · exact hmem
  have hiff : ∀ p, p ∈ (maximalScanM pts).ret ↔ IsMaximal {q | q ∈ pts} p := by
    intro p
    constructor
    · intro hpM
      refine ⟨hsub p hpM, fun q hq hpx hpy ↦ ?_⟩
      obtain ⟨v, hvM, hqx, hqy⟩ := hspec.2.2.2.2 q hq
      have hpv : p = v := by
        simp only [maximalScanM] at hpM
        rcases List.getElem_of_mem hpM with ⟨i, hi, rfl⟩
        rcases List.getElem_of_mem hvM with ⟨j, hj, rfl⟩
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hy := List.pairwise_iff_getElem.mp hspec.2.2.1 i j hi hj hij
          linarith
        · rfl
        · have hx := List.pairwise_iff_getElem.mp hspec.2.1 j i hj hi hji
          linarith
      subst hpv
      ext <;> linarith
    · rintro ⟨hp, hmax⟩
      obtain ⟨v, hvM, hpx, hpy⟩ := hspec.2.2.2.2 p hp
      have hvp : v = p := hmax v (hsub v hvM) hpx hpy
      exact hvp ▸ hvM
  have hlen : (maximalScanM pts).ret.length ≤ pts.length := by
    classical
    have hnd_M : (maximalScanM pts).ret.Nodup :=
      hspec.2.1.imp (fun {u v} huv heq ↦ by rw [heq] at huv; exact lt_irrefl _ huv)
    have hnd_pts : pts.Nodup :=
      hpts.imp (fun {u v} huv heq ↦ by rw [heq] at huv; exact lt_irrefl _ huv)
    calc (maximalScanM pts).ret.length
        = (maximalScanM pts).ret.toFinset.card := (List.toFinset_card_of_nodup hnd_M).symm
      _ ≤ pts.toFinset.card := Finset.card_le_card (fun p hp ↦
          List.mem_toFinset.mpr (hsub p (List.mem_toFinset.mp hp)))
      _ = pts.length := List.toFinset_card_of_nodup hnd_pts
  have htime' : (maximalScanM pts).time ≤ 2 * pts.length + 1 := by
    simp only [maximalScanM, List.length_nil, zero_add] at htime ⊢
    omega
  refine ⟨htime', hiff, hlen, hspec.2.1, hspec.2.2.1, ?_⟩
  intro a b hbounds q hq
  obtain ⟨p, hpM, hqx, hqy⟩ := hspec.2.2.2.2 q hq
  refine ⟨p, hpM, ?_⟩
  have hqa : 0 ≤ q.1 - a := sub_nonneg.mpr (hbounds q hq).1
  have hqb : 0 ≤ q.2 - b := sub_nonneg.mpr (hbounds q hq).2
  simp only [shiftedProduct_eq]
  nlinarith

/-! ### Deterministic `O(m log m)` Merge Sort by `x`-Coordinate -/

/-- Split a list into two halves of lengths differing by at most `1` in linear time. -/
def splitListM : List Point2D → TimeM ℕ (List Point2D × List Point2D)
  | [] => do TimeM.tick 1; pure ([], [])
  | [x] => do TimeM.tick 1; pure ([x], [])
  | x :: y :: rest => do
    TimeM.tick 1
    let (l, r) ← splitListM rest
    pure (x :: l, y :: r)

/-- Merge two `x`-sorted lists in linear time. -/
noncomputable def mergeXM : List Point2D → List Point2D → TimeM ℕ (List Point2D)
  | [], ys => do TimeM.tick 1; pure ys
  | xs, [] => do TimeM.tick 1; pure xs
  | x :: xs, y :: ys => do
    TimeM.tick 1
    if x.1 ≤ y.1 then
      let rest ← mergeXM xs (y :: ys)
      pure (x :: rest)
    else
      let rest ← mergeXM (x :: xs) ys
      pure (y :: rest)

private theorem splitListM_spec (xs : List Point2D) :
    let (l, r) := (splitListM xs).ret
    (splitListM xs).time ≤ xs.length + 1 ∧
    l.length = (xs.length + 1) / 2 ∧
    r.length = xs.length / 2 ∧
    (l ++ r).Perm xs := by
  match xs with
  | [] => simp [splitListM]
  | [x] => simp [splitListM]
  | x :: y :: rest =>
    have ⟨ht, hl, hr, hp⟩ := splitListM_spec rest
    have hl' : (splitListM rest).ret.1.length = (rest.length + 1) / 2 := hl
    have hr' : (splitListM rest).ret.2.length = rest.length / 2 := hr
    simp only [splitListM, TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
      TimeM.time_tick, List.length_cons, add_zero]
    refine ⟨by omega, by omega, by omega, ?_⟩
    have h1 : ((x :: (splitListM rest).ret.1) ++ (y :: (splitListM rest).ret.2)).Perm
        (x :: y :: ((splitListM rest).ret.1 ++ (splitListM rest).ret.2)) := by
      simp only [List.cons_append]
      exact List.Perm.cons x List.perm_middle
    exact h1.trans (List.Perm.cons x (List.Perm.cons y hp))

private theorem mergeXM_spec (xs ys : List Point2D)
    (hxs : xs.Pairwise (fun u v ↦ u.1 ≤ v.1))
    (hys : ys.Pairwise (fun u v ↦ u.1 ≤ v.1)) :
    (mergeXM xs ys).time ≤ xs.length + ys.length + 1 ∧
    (mergeXM xs ys).ret.Perm (xs ++ ys) ∧
    (mergeXM xs ys).ret.Pairwise (fun u v ↦ u.1 ≤ v.1) := by
  match xs, ys with
  | [], ys => simp [mergeXM, hys]
  | x :: xs, [] => simp [mergeXM, hxs]
  | x :: xs, y :: ys =>
    unfold mergeXM
    split_ifs with hle
    · have hrec := mergeXM_spec xs (y :: ys) (List.pairwise_cons.mp hxs).2 hys
      simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
        TimeM.time_tick, List.length_cons, add_zero] at hrec ⊢
      refine ⟨by omega, List.Perm.cons x hrec.2.1, ?_⟩
      refine List.pairwise_cons.mpr ⟨?_, hrec.2.2⟩
      intro z hz
      have hz' := hrec.2.1.mem_iff.mp hz
      rcases List.mem_append.mp hz' with hzx | hzy
      · exact (List.pairwise_cons.mp hxs).1 z hzx
      · rcases List.mem_cons.mp hzy with rfl | hzy'
        · exact hle
        · exact hle.trans ((List.pairwise_cons.mp hys).1 z hzy')
    · have hrec := mergeXM_spec (x :: xs) ys hxs (List.pairwise_cons.mp hys).2
      simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
        TimeM.time_tick, List.length_cons, add_zero] at hrec ⊢
      have hylt : y.1 ≤ x.1 := le_of_lt (not_le.mp hle)
      refine ⟨by omega, ?_, ?_⟩
      · exact (List.Perm.cons y hrec.2.1).trans List.perm_middle.symm
      · refine List.pairwise_cons.mpr ⟨?_, hrec.2.2⟩
        intro z hz
        have hz' := hrec.2.1.mem_iff.mp hz
        rcases List.mem_append.mp hz' with hzx | hzy
        · rcases List.mem_cons.mp hzx with rfl | hzx'
          · exact hylt
          · exact hylt.trans ((List.pairwise_cons.mp hxs).1 z hzx')
        · exact (List.pairwise_cons.mp hys).1 z hzy

/-- Top-down deterministic merge sort by `x`-coordinate, with explicit recursion fuel
`n ≥ xs.length` so termination and `O(m log m)` step bounds are immediate. -/
noncomputable def mergeSortXAux : ℕ → List Point2D → TimeM ℕ (List Point2D)
  | 0, xs => do TimeM.tick 1; pure xs
  | _ + 1, [] => do TimeM.tick 1; pure []
  | _ + 1, [x] => do TimeM.tick 1; pure [x]
  | fuel + 1, xs => do
    let (l, r) ← splitListM xs
    let sl ← mergeSortXAux fuel l
    let sr ← mergeSortXAux fuel r
    mergeXM sl sr

/-- Deterministic `O(m log m)` merge sort by `x`-coordinate. -/
noncomputable def mergeSortXM (xs : List Point2D) : TimeM ℕ (List Point2D) :=
  mergeSortXAux xs.length xs

private theorem mergeSortXAux_spec : ∀ (fuel : ℕ) (xs : List Point2D),
    xs.length ≤ fuel →
    (mergeSortXAux fuel xs).ret.Perm xs ∧
    (mergeSortXAux fuel xs).ret.Pairwise (fun u v ↦ u.1 ≤ v.1) ∧
    (mergeSortXAux fuel xs).time ≤ 4 * xs.length * Nat.clog 2 xs.length + 2 * xs.length + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hle
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    subst hnil
    simp [mergeSortXAux]
  | succ fuel ih =>
    intro xs hle
    match xs with
    | [] => simp [mergeSortXAux]
    | [x] => simp [mergeSortXAux]
    | x :: y :: rest =>
      have hsp := splitListM_spec (x :: y :: rest)
      set l := (splitListM (x :: y :: rest)).ret.1 with hl_def
      set r := (splitListM (x :: y :: rest)).ret.2 with hr_def
      have hlen_xs : (x :: y :: rest).length = rest.length + 2 := by simp
      have hl_len : l.length = (rest.length + 3) / 2 := by
        simpa [hl_def, hlen_xs] using hsp.2.1
      have hr_len : r.length = (rest.length + 2) / 2 := by
        simpa [hr_def, hlen_xs] using hsp.2.2.1
      have hl_le : l.length ≤ fuel := by omega
      have hr_le : r.length ≤ fuel := by omega
      have ihl := ih l hl_le
      have ihr := ih r hr_le
      have hmg := mergeXM_spec (mergeSortXAux fuel l).ret (mergeSortXAux fuel r).ret
        ihl.2.1 ihr.2.1
      simp only [mergeSortXAux, TimeM.ret_bind, TimeM.time_bind]
      refine ⟨?_, hmg.2.2, ?_⟩
      · exact hmg.2.1.trans ((ihl.1.append ihr.1).trans hsp.2.2.2)
      · have hsl : (mergeSortXAux fuel l).ret.length = l.length := ihl.1.length_eq
        have hsr : (mergeSortXAux fuel r).ret.length = r.length := ihr.1.length_eq
        have hclog_l : Nat.clog 2 l.length + 1 ≤ Nat.clog 2 (x :: y :: rest).length := by
          have hpos : 0 < Nat.clog 2 (x :: y :: rest).length :=
            Nat.clog_pos (by omega) (by omega)
          have hpow : (x :: y :: rest).length ≤ 2 ^ Nat.clog 2 (x :: y :: rest).length :=
            Nat.le_pow_clog (by omega) _
          have hl_pow : l.length ≤ 2 ^ (Nat.clog 2 (x :: y :: rest).length - 1) := by
            have heq : 2 ^ Nat.clog 2 (x :: y :: rest).length =
                2 * 2 ^ (Nat.clog 2 (x :: y :: rest).length - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
            omega
          have := Nat.clog_le_of_le_pow hl_pow
          omega
        have hclog_r : Nat.clog 2 r.length + 1 ≤ Nat.clog 2 (x :: y :: rest).length := by
          have hrl : r.length ≤ l.length := by omega
          exact le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 hrl) 1) hclog_l
        set c := Nat.clog 2 (x :: y :: rest).length
        have h1 : 4 * l.length * Nat.clog 2 l.length + 4 * l.length ≤ 4 * l.length * c := by
          have := Nat.mul_le_mul_left (4 * l.length) hclog_l
          linarith
        have h2 : 4 * r.length * Nat.clog 2 r.length + 4 * r.length ≤ 4 * r.length * c := by
          have := Nat.mul_le_mul_left (4 * r.length) hclog_r
          linarith
        have hsum_lr : l.length + r.length = (x :: y :: rest).length := by omega
        have h3 : 4 * l.length * c + 4 * r.length * c = 4 * (x :: y :: rest).length * c := by
          rw [← add_mul, ← mul_add, hsum_lr]
        have hsp_t : (splitListM (x :: y :: rest)).time ≤ (x :: y :: rest).length + 1 := hsp.1
        have hmg_t : (mergeXM (mergeSortXAux fuel l).ret (mergeSortXAux fuel r).ret).time ≤
            l.length + r.length + 1 := by
          simpa [hsl, hsr] using hmg.1
        have hihl_t := ihl.2.2
        have hihr_t := ihr.2.2
        change (splitListM (x :: y :: rest)).time +
            ((mergeSortXAux fuel l).time +
              ((mergeSortXAux fuel r).time +
                (mergeXM (mergeSortXAux fuel l).ret (mergeSortXAux fuel r).ret).time)) ≤
          4 * (x :: y :: rest).length * c + 2 * (x :: y :: rest).length + 1
        omega

/-- **Merge Sort Specification**: `mergeSortXM xs` returns a permutation of `xs` sorted by
`x`-coordinate in `≤ 4 * m * (Nat.log 2 m + 1) + 2 * m + 1` ticks (`O(m log m)` time). -/
theorem mergeSortXM_spec (xs : List Point2D) :
    (mergeSortXM xs).ret.Perm xs ∧
    (mergeSortXM xs).ret.Pairwise (fun u v ↦ u.1 ≤ v.1) ∧
    (mergeSortXM xs).time ≤ 4 * xs.length * (Nat.log 2 xs.length + 1) + 2 * xs.length + 1 := by
  have h := mergeSortXAux_spec xs.length xs le_rfl
  refine ⟨h.1, h.2.1, ?_⟩
  have hclog : Nat.clog 2 xs.length ≤ Nat.log 2 xs.length + 1 := by
    by_cases h0 : xs.length = 0
    · simp [h0]
    · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by omega) xs.length).le
  have hmul : 4 * xs.length * Nat.clog 2 xs.length ≤
      4 * xs.length * (Nat.log 2 xs.length + 1) :=
    Nat.mul_le_mul_left (4 * xs.length) hclog
  exact le_trans h.2.2 (by omega)

/-- When the input list has pairwise distinct `x`-coordinates, `mergeSortXM xs` produces a list
strictly sorted by `x`-coordinate. -/
theorem mergeSortXM_strict_of_distinct (xs : List Point2D) (hnd : xs.Nodup)
    (hdist : HasDistinctCoords {p | p ∈ xs}) :
    (mergeSortXM xs).ret.Pairwise (fun u v ↦ u.1 < v.1) := by
  have hspec := mergeSortXM_spec xs
  have hnd' : (mergeSortXM xs).ret.Nodup := (hspec.1.nodup_iff).mpr hnd
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hle : (mergeSortXM xs).ret[i].1 ≤ (mergeSortXM xs).ret[j].1 :=
    List.pairwise_iff_getElem.mp hspec.2.1 i j hi hj hij
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hmi : (mergeSortXM xs).ret[i] ∈ xs := hspec.1.mem_iff.mp (List.getElem_mem hi)
  have hmj : (mergeSortXM xs).ret[j] ∈ xs := hspec.1.mem_iff.mp (List.getElem_mem hj)
  have hpeq : (mergeSortXM xs).ret[i] = (mergeSortXM xs).ret[j] := hdist.1 hmi hmj heq
  have hne : (mergeSortXM xs).ret[i] ≠ (mergeSortXM xs).ret[j] :=
    List.pairwise_iff_getElem.mp hnd' i j hi hj hij
  exact hne hpeq

end Papers.arxiv_2007_08123
