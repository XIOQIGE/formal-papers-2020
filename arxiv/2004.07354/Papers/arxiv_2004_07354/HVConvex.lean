module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Crombez, Guilherme D. da Fonseca, Yan
   Gerard, "Efficient Algorithms for Battleship", arXiv:2004.07354,
   https://arxiv.org/abs/2004.07354. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07354.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# HV-Convex Polyominoes and the `O(log n)` Staircase Shooting Algorithm (Section 3)

This module formalizes Section 3 of *Efficient Algorithms for Battleship* (`arXiv:2004.07354`):

* **Lemma 1 (`l:hv_stair`, `main.tex:242-244`)**: `hv_stair_step` — if `(x, y)` and `(x', y')` are
  distinct points of an HV-convex polyomino `S` with `x ≤ x'` and `y ≤ y'`, then `(x + 1, y) ∈ S`
  or `(x, y + 1) ∈ S`.
* **Lemma 2 (`l:hv_monotonic`, `main.tex:254-256`)**: `hv_rightEndpoints_monotonic` — for any
  HV-convex polyomino `S` and fixed row length `ℓ ≥ 1`, the `x`-coordinates of the right endpoints
  of rows of length `ℓ`, ordered by increasing `y`-coordinate, form a monotonic sequence.
* **Claim 1 (`c:topmost`, `main.tex:326-329`)**: `staircase_topmost_unique_double_miss` — every
  non-topmost candidate position `p_i` hits at least one of `s + (1, 0)` or `s + (0, 1)`.
* **Claim 2 (`c:bound`, `main.tex:341-344`)**: `staircase_best_shot_miss_bound` — when `|P| ≥ 3`,
  choosing the shot among `s + (1, 0)` and `s + (0, 1)` maximizing hits leaves at most `(2/3)|P|`
  positions missing.
* **Theorem 2 (`t:HV`, `main.tex:281-283`)**: `battleshipComplexity_le_hvConvex` and
  `hvConvex_battleshipComplexity_bigO` — for every HV-convex polyomino `S` of `n` points,
  `c(S) = O(log n)`.
-/

public section

namespace Papers.arxiv_2004_07354

open Cslib

/-! ### Horizontal reflection symmetry -/

/-- Horizontal reflection `(x, y) ↦ (-x, y)` on `ℤ × ℤ`. -/
@[expose] def reflectXPt (p : ℤ × ℤ) : ℤ × ℤ :=
  (-p.1, p.2)

/-- Horizontal reflection of a finite lattice set `S`. -/
def reflectX (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.image reflectXPt

@[simp] theorem reflectXPt_reflectXPt (p : ℤ × ℤ) : reflectXPt (reflectXPt p) = p := by
  ext <;> simp [reflectXPt]

theorem reflectXPt_involutive : Function.Involutive reflectXPt :=
  reflectXPt_reflectXPt

theorem mem_reflectX {S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ reflectX S ↔ reflectXPt p ∈ S := by
  simp only [reflectX, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [reflectXPt_reflectXPt] using hq
  · intro h
    exact ⟨reflectXPt p, h, reflectXPt_reflectXPt p⟩

theorem card_reflectX (S : Finset (ℤ × ℤ)) : (reflectX S).card = S.card :=
  Finset.card_image_of_injective S reflectXPt_involutive.injective

theorem isHVConvexPolyomino_reflectX {S : Finset (ℤ × ℤ)} (hS : IsHVConvexPolyomino S) :
    IsHVConvexPolyomino (reflectX S) := by
  rw [isHVConvexPolyomino_iff, isPolyomino_iff, isHVConvex_iff]
  refine ⟨⟨hS.nonempty.image _, isFourConnected_iff.mpr ?_⟩,
    isHConvex_iff.mpr ?_, isVConvex_iff.mpr ?_⟩
  · intro a b
    have ha : reflectXPt a.1 ∈ S := mem_reflectX.mp a.2
    have hb : reflectXPt b.1 ∈ S := mem_reflectX.mp b.2
    obtain ⟨w⟩ := hS.fourConnected.reachable ha hb
    let φ : grid4Graph.induce (S : Set (ℤ × ℤ)) →g
        grid4Graph.induce (reflectX S : Set (ℤ × ℤ)) :=
      { toFun := fun v ↦ ⟨reflectXPt v.1, by
          rw [Finset.mem_coe, mem_reflectX, reflectXPt_reflectXPt]; exact v.2⟩
        map_rel' := by
          intro u v huv
          change grid4Graph.Adj (reflectXPt u.1) (reflectXPt v.1)
          change grid4Graph.Adj u.1 v.1 at huv
          rw [grid4Graph_adj_iff] at huv ⊢
          simp only [reflectXPt]
          have h1 : (-u.1.1 - -v.1.1).natAbs = (u.1.1 - v.1.1).natAbs := by
            have : -u.1.1 - -v.1.1 = -(u.1.1 - v.1.1) := by ring
            rw [this, Int.natAbs_neg]
          rw [h1]
          exact huv }
    have ha' : φ ⟨reflectXPt a.1, ha⟩ = a := Subtype.ext (reflectXPt_reflectXPt a.1)
    have hb' : φ ⟨reflectXPt b.1, hb⟩ = b := Subtype.ext (reflectXPt_reflectXPt b.1)
    rw [← ha', ← hb']
    exact ⟨w.map φ⟩
  · intro y x₁ x x₂ h1 h2 hl hr
    rw [mem_reflectX] at h1 h2 ⊢
    exact hS.hConvex.mem_between h2 h1 (by omega) (by omega)
  · intro x y₁ y y₂ h1 h2 hl hr
    rw [mem_reflectX] at h1 h2 ⊢
    exact hS.vConvex.mem_between h1 h2 hl hr

theorem battleshipComplexity_reflectX (S : Finset (ℤ × ℤ)) :
    battleshipComplexity (reflectX S) = battleshipComplexity S := by
  suffices hle : ∀ A : Finset (ℤ × ℤ), battleshipComplexity (reflectX A) ≤ battleshipComplexity A by
    refine le_antisymm (hle S) ?_
    have hinv : reflectX (reflectX S) = S := by
      ext p
      simp [mem_reflectX]
    simpa only [hinv] using hle (reflectX S)
  intro A
  obtain ⟨T, hdet, hcomp⟩ := exists_optimal_tree A
  let T' : DecisionTree (ℤ × ℤ) (ℤ × ℤ) := (T.mapQueries reflectXPt).map reflectXPt
  have horacle : ∀ p x : ℤ × ℤ,
      hitOracle (reflectX A) p (reflectXPt x) = hitOracle A (reflectXPt p) x := by
    intro p x
    simp only [hitOracle_apply, mem_reflectX]
    congr 1
    have : reflectXPt (p + reflectXPt x) = reflectXPt p + x := by
      ext
      · simp [reflectXPt]; ring
      · simp [reflectXPt]
    rw [this]
  have hmisses : ∀ (t : DecisionTree (ℤ × ℤ) (ℤ × ℤ)) (p : ℤ × ℤ),
      misses ((t.mapQueries reflectXPt).map reflectXPt) (hitOracle (reflectX A) p) =
        misses t (hitOracle A (reflectXPt p)) := by
    intro t p
    induction t with
    | leaf b => rfl
    | node x l r ihl ihr =>
      simp only [DecisionTree.mapQueries, DecisionTree.map, misses_node, horacle p x]
      cases hitOracle A (reflectXPt p) x <;> simp [ihl, ihr]
  have hdet' : Determines (reflectX A) T' := (determines_iff _ _).mpr fun p hp ↦ by
    have hpA : reflectXPt p ∈ A := mem_reflectX.mp hp
    have hfun : hitOracle (reflectX A) p ∘ reflectXPt = hitOracle A (reflectXPt p) := by
      funext x
      exact horacle p x
    simp only [T', DecisionTree.eval_map, DecisionTree.eval_mapQueries, hfun, hdet.eval hpA,
      reflectXPt_reflectXPt]
  have hcomp' : treeComplexity (reflectX A) T' ≤ battleshipComplexity A := by
    rw [treeComplexity_le_iff]
    intro p hp
    rw [hmisses T p, ← hcomp]
    exact misses_le_treeComplexity (mem_reflectX.mp hp)
  exact battleshipComplexity_le_of_determines hdet' hcomp'

/-! ### Walk-barrier helper for 4-connected sets -/

/-- If a walk in `grid4Graph.induce S` starts inside a region `Q` and ends outside `Q`, then there
is an adjacent step `(u, v)` along the walk with `u ∈ S`, `v ∈ S`, `u ∈ Q`, `v ∉ Q`. -/
private theorem exists_exit_step_of_walk {S : Finset (ℤ × ℤ)} {Q : ℤ × ℤ → Prop}
    {a b : (S : Set (ℤ × ℤ))} (w : (grid4Graph.induce (S : Set (ℤ × ℤ))).Walk a b)
    (ha : Q a.1) (hb : ¬Q b.1) :
    ∃ u ∈ S, ∃ v ∈ S, grid4Graph.Adj u v ∧ Q u ∧ ¬Q v := by
  induction w with
  | nil => exact absurd ha hb
  | @cons x y z hxy w' ih =>
    by_cases hy : Q y.1
    · exact ih hy hb
    · exact ⟨x.1, x.2, y.1, y.2, hxy, ha, hy⟩

/-! ### Lemma 1 (`l:hv_stair`, `main.tex:242-244`) -/

/-- **Lemma 1 (`l:hv_stair`, `main.tex:242-244`)**: Let `S` be an HV-convex polyomino. If `(x, y)`
and `(x', y')` are distinct points of `S` with `x ≤ x'` and `y ≤ y'`, then either `(x + 1, y) ∈ S`
or `(x, y + 1) ∈ S`. -/
theorem hv_stair_step {S : Finset (ℤ × ℤ)} (hS : IsHVConvexPolyomino S)
    {x y x' y' : ℤ} (hp : (x, y) ∈ S) (hq : (x', y') ∈ S) (hne : (x, y) ≠ (x', y'))
    (hx : x ≤ x') (hy : y ≤ y') :
    (x + 1, y) ∈ S ∨ (x, y + 1) ∈ S := by
  by_cases hxeq : x = x'
  · right
    subst hxeq
    have hylt : y < y' := by
      rcases lt_or_eq_of_le hy with h | h
      · exact h
      · exact absurd (congrArg (Prod.mk x) h) hne
    exact hS.vConvex.mem_between hp hq (by omega) (by omega)
  · by_cases hyeq : y = y'
    · left
      subst hyeq
      have hxlt : x < x' := lt_of_le_of_ne hx hxeq
      exact hS.hConvex.mem_between hp hq (by omega) (by omega)
    · have hxlt : x < x' := lt_of_le_of_ne hx hxeq
      have hylt : y < y' := lt_of_le_of_ne hy hyeq
      by_contra hneither
      push Not at hneither
      obtain ⟨hnoR, hnoU⟩ := hneither
      obtain ⟨w⟩ := hS.fourConnected.reachable hq hp
      let Q : ℤ × ℤ → Prop := fun p ↦ x < p.1 ∧ y < p.2
      have hqQ : Q (⟨(x', y'), hq⟩ : (S : Set (ℤ × ℤ))).1 := ⟨hxlt, hylt⟩
      have hpQ : ¬Q (⟨(x, y), hp⟩ : (S : Set (ℤ × ℤ))).1 := fun h ↦ by
        change x < x ∧ y < y at h
        omega
      obtain ⟨u, huS, v, hvS, hadj, huQ, hvQ⟩ :=
        exists_exit_step_of_walk (Q := Q) w hqQ hpQ
      rw [grid4Graph_adj_iff] at hadj
      have hcases : (v.1 = u.1 - 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 + 1 ∧ v.2 = u.2) ∨
          (v.1 = u.1 ∧ v.2 = u.2 - 1) ∨ (v.1 = u.1 ∧ v.2 = u.2 + 1) := by
        omega
      rcases hcases with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
      · have hvx : v.1 = x := by
          by_contra hne'
          exact hvQ ⟨by omega, by omega⟩
        have hv_eq : v = (x, v.2) := Prod.ext hvx rfl
        rw [hv_eq] at hvS
        exact hnoU (hS.vConvex.mem_between hp hvS (by omega) (by omega))
      · exact hvQ ⟨by omega, by omega⟩
      · have hvy : v.2 = y := by
          by_contra hne'
          exact hvQ ⟨by omega, by omega⟩
        have hv_eq : v = (v.1, y) := Prod.ext rfl hvy
        rw [hv_eq] at hvS
        exact hnoR (hS.hConvex.mem_between hp hvS (by omega) (by omega))
      · exact hvQ ⟨by omega, by omega⟩

/-! ### Lemma 2 (`l:hv_monotonic`, `main.tex:254-256`) -/

/-- The `x`-coordinate of the right endpoint of row `y` in `S` (or `0` if the row is empty). -/
def rightEndpointX (S : Finset (ℤ × ℤ)) (y : ℤ) : ℤ :=
  if h : (rowFinset S y).Nonempty then (rowFinset S y).max' h else 0

theorem rightEndpointX_mem_row {S : Finset (ℤ × ℤ)} {y : ℤ} (h : (rowFinset S y).Nonempty) :
    (rightEndpointX S y, y) ∈ S := by
  simp only [rightEndpointX, h, ↓reduceDIte]
  exact mem_rowFinset.mp (Finset.max'_mem (rowFinset S y) h)

theorem le_rightEndpointX {S : Finset (ℤ × ℤ)} {x y : ℤ} (h : (x, y) ∈ S) :
    x ≤ rightEndpointX S y := by
  have hne : (rowFinset S y).Nonempty := ⟨x, mem_rowFinset.mpr h⟩
  simp only [rightEndpointX, hne, ↓reduceDIte]
  exact Finset.le_max' (rowFinset S y) x (mem_rowFinset.mpr h)

/-- For a horizontally convex set `S`, a row `y` of length `ℓ ≥ 1` consists of the `ℓ` consecutive
points ending at `rightEndpointX S y`. -/
theorem rowFinset_eq_Icc_of_isHConvex {S : Finset (ℤ × ℤ)} (hH : IsHConvex S) {y : ℤ} {ℓ : ℕ}
    (hcard : (rowFinset S y).card = ℓ) (hℓ : 0 < ℓ) :
    rowFinset S y = Finset.Icc (rightEndpointX S y - (ℓ : ℤ) + 1) (rightEndpointX S y) := by
  have hne : (rowFinset S y).Nonempty := Finset.card_pos.mp (hcard ▸ hℓ)
  let r := rightEndpointX S y
  let l := (rowFinset S y).min' hne
  have hsub : rowFinset S y = Finset.Icc l r := by
    ext x
    simp only [Finset.mem_Icc]
    constructor
    · intro hx
      exact ⟨Finset.min'_le _ _ hx, le_rightEndpointX (mem_rowFinset.mp hx)⟩
    · rintro ⟨hlx, hxr⟩
      exact mem_rowFinset.mpr (hH.mem_between
        (mem_rowFinset.mp (Finset.min'_mem _ hne)) (rightEndpointX_mem_row hne) hlx hxr)
  have hlr : l ≤ r := Finset.min'_le _ _ (mem_rowFinset.mpr (rightEndpointX_mem_row hne))
  have hcard_eq : (Finset.Icc l r).card = ℓ := hsub ▸ hcard
  rw [Int.card_Icc] at hcard_eq
  have hl_eq : l = r - (ℓ : ℤ) + 1 := by omega
  rw [hsub, hl_eq]

/-- Right-side dip impossibility in an HV-convex polyomino: if `y₁ < y₂ < y₃` are nonempty rows,
then `rightEndpointX S y₂` cannot be strictly smaller than both `rightEndpointX S y₁` and
`rightEndpointX S y₃`. -/
private theorem not_rightEndpointX_valley {S : Finset (ℤ × ℤ)} (hS : IsHVConvexPolyomino S)
    {y₁ y₂ y₃ : ℤ} (h₁ : (rowFinset S y₁).Nonempty) (h₂ : (rowFinset S y₂).Nonempty)
    (h₃ : (rowFinset S y₃).Nonempty) (hy12 : y₁ < y₂) (hy23 : y₂ < y₃)
    (hx1 : rightEndpointX S y₂ < rightEndpointX S y₁)
    (hx3 : rightEndpointX S y₂ < rightEndpointX S y₃) : False := by
  let x₂ := rightEndpointX S y₂
  have hr1 : (rightEndpointX S y₁, y₁) ∈ S := rightEndpointX_mem_row h₁
  have hr2 : (x₂, y₂) ∈ S := rightEndpointX_mem_row h₂
  have hr3 : (rightEndpointX S y₃, y₃) ∈ S := rightEndpointX_mem_row h₃
  -- Path from `r₁` to `r₂` must exit `Q_SE = { (u, v) | x₂ + 1 ≤ u ∧ v < y₂ }`.
  obtain ⟨w1⟩ := hS.fourConnected.reachable hr1 hr2
  let QSE : ℤ × ℤ → Prop := fun p ↦ x₂ + 1 ≤ p.1 ∧ p.2 < y₂
  have h1Q : QSE (⟨(rightEndpointX S y₁, y₁), hr1⟩ : (S : Set (ℤ × ℤ))).1 := by
    change x₂ + 1 ≤ rightEndpointX S y₁ ∧ y₁ < y₂
    exact ⟨by omega, hy12⟩
  have h2Q : ¬QSE (⟨(x₂, y₂), hr2⟩ : (S : Set (ℤ × ℤ))).1 := by
    intro h
    change x₂ + 1 ≤ x₂ ∧ y₂ < y₂ at h
    omega
  obtain ⟨u1, hu1S, v1, hv1S, hadj1, hu1Q, hv1Q⟩ :=
    exists_exit_step_of_walk (Q := QSE) w1 h1Q h2Q
  rw [grid4Graph_adj_iff] at hadj1
  have hu1_x : u1.1 = x₂ + 1 := by
    by_contra hne
    have hcases : (v1.1 = u1.1 - 1 ∧ v1.2 = u1.2) ∨ (v1.1 = u1.1 + 1 ∧ v1.2 = u1.2) ∨
        (v1.1 = u1.1 ∧ v1.2 = u1.2 - 1) ∨ (v1.1 = u1.1 ∧ v1.2 = u1.2 + 1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hv1Q ⟨by omega, by omega⟩
    · exact hv1Q ⟨by omega, by omega⟩
    · exact hv1Q ⟨by omega, by omega⟩
    · have hvy : v1.2 = y₂ := by
        by_contra hne'
        exact hv1Q ⟨by omega, by omega⟩
      have hv_le : v1.1 ≤ x₂ := le_rightEndpointX (by rwa [← hvy])
      omega
  -- Path from `r₃` to `r₂` must exit `Q_NE = { (u, v) | x₂ + 1 ≤ u ∧ y₂ < v }`.
  obtain ⟨w3⟩ := hS.fourConnected.reachable hr3 hr2
  let QNE : ℤ × ℤ → Prop := fun p ↦ x₂ + 1 ≤ p.1 ∧ y₂ < p.2
  have h3Q : QNE (⟨(rightEndpointX S y₃, y₃), hr3⟩ : (S : Set (ℤ × ℤ))).1 := by
    change x₂ + 1 ≤ rightEndpointX S y₃ ∧ y₂ < y₃
    exact ⟨by omega, hy23⟩
  have h2Q' : ¬QNE (⟨(x₂, y₂), hr2⟩ : (S : Set (ℤ × ℤ))).1 := by
    intro h
    change x₂ + 1 ≤ x₂ ∧ y₂ < y₂ at h
    omega
  obtain ⟨u3, hu3S, v3, hv3S, hadj3, hu3Q, hv3Q⟩ :=
    exists_exit_step_of_walk (Q := QNE) w3 h3Q h2Q'
  rw [grid4Graph_adj_iff] at hadj3
  have hu3_x : u3.1 = x₂ + 1 := by
    by_contra hne
    have hcases : (v3.1 = u3.1 - 1 ∧ v3.2 = u3.2) ∨ (v3.1 = u3.1 + 1 ∧ v3.2 = u3.2) ∨
        (v3.1 = u3.1 ∧ v3.2 = u3.2 - 1) ∨ (v3.1 = u3.1 ∧ v3.2 = u3.2 + 1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hv3Q ⟨by omega, by omega⟩
    · exact hv3Q ⟨by omega, by omega⟩
    · have hvy : v3.2 = y₂ := by
        by_contra hne'
        exact hv3Q ⟨by omega, by omega⟩
      have hv_le : v3.1 ≤ x₂ := le_rightEndpointX (by rwa [← hvy])
      omega
    · exact hv3Q ⟨by omega, by omega⟩
  -- Both `(x₂ + 1, u1.2)` (below `y₂`) and `(x₂ + 1, u3.2)` (above `y₂`) lie in `S`.
  have hp1 : (x₂ + 1, u1.2) ∈ S := by rwa [← hu1_x]
  have hp3 : (x₂ + 1, u3.2) ∈ S := by rwa [← hu3_x]
  have hp2 : (x₂ + 1, y₂) ∈ S := hS.vConvex.mem_between hp1 hp3 (by omega) (by omega)
  have hle : x₂ + 1 ≤ x₂ := le_rightEndpointX hp2
  omega

/-- Pure finite-sequence helper: if a sequence `f : Fin L → ℤ` has neither a strict valley
(`i < j < k` with `f j < f i` and `f j < f k`) nor a strict peak (`i < j < k` with `f i < f j`
and `f k < f j`), then `f` is either `Monotone` or `Antitone`. -/
private theorem monotone_or_antitone_of_no_peak_valley {L : ℕ} (f : Fin L → ℤ)
    (hno_valley : ∀ i j k : Fin L, i < j → j < k → ¬(f j < f i ∧ f j < f k))
    (hno_peak : ∀ i j k : Fin L, i < j → j < k → ¬(f i < f j ∧ f k < f j)) :
    Monotone f ∨ Antitone f := by
  by_contra h
  push Not at h
  obtain ⟨hnotMono, hnotAnti⟩ := h
  rw [Monotone] at hnotMono
  rw [Antitone] at hnotAnti
  push Not at hnotMono hnotAnti
  obtain ⟨a, b, hab, hfab⟩ := hnotMono
  obtain ⟨c, d, hcd, hfcd⟩ := hnotAnti
  have hdec : ∃ p : ℕ, ∃ hp : p + 1 < L, f ⟨p + 1, hp⟩ < f ⟨p, by omega⟩ := by
    by_contra hnd
    push Not at hnd
    have hle : ∀ j i : ℕ, (hij : i ≤ j) → (hj : j < L) →
        f ⟨i, lt_of_le_of_lt hij hj⟩ ≤ f ⟨j, hj⟩ := by
      intro j
      induction j with
      | zero =>
        intro i hij hj
        have hi0 : i = 0 := by omega
        subst hi0
        exact le_rfl
      | succ j ih =>
        intro i hij hj
        by_cases heq : i = j + 1
        · subst heq
          exact le_rfl
        · exact (ih i (by omega) (by omega)).trans (hnd j hj)
    have hle_ab := hle b.1 a.1 (Fin.le_iff_val_le_val.mp hab) b.2
    have ha_eq : (⟨a.1, lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hab) b.2⟩ : Fin L) = a :=
      Fin.ext rfl
    have hb_eq : (⟨b.1, b.2⟩ : Fin L) = b := Fin.ext rfl
    rw [ha_eq, hb_eq] at hle_ab
    omega
  have hinc : ∃ q : ℕ, ∃ hq : q + 1 < L, f ⟨q, by omega⟩ < f ⟨q + 1, hq⟩ := by
    by_contra hni
    push Not at hni
    have hle : ∀ j i : ℕ, (hij : i ≤ j) → (hj : j < L) →
        f ⟨j, hj⟩ ≤ f ⟨i, lt_of_le_of_lt hij hj⟩ := by
      intro j
      induction j with
      | zero =>
        intro i hij hj
        have hi0 : i = 0 := by omega
        subst hi0
        exact le_rfl
      | succ j ih =>
        intro i hij hj
        by_cases heq : i = j + 1
        · subst heq
          exact le_rfl
        · exact (hni j hj).trans (ih i (by omega) (by omega))
    have hle_cd := hle d.1 c.1 (Fin.le_iff_val_le_val.mp hcd) d.2
    have hc_eq : (⟨c.1, lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hcd) d.2⟩ : Fin L) = c :=
      Fin.ext rfl
    have hd_eq : (⟨d.1, d.2⟩ : Fin L) = d := Fin.ext rfl
    rw [hc_eq, hd_eq] at hle_cd
    omega
  obtain ⟨p, hp, hfp⟩ := hdec
  obtain ⟨q, hq, hfq⟩ := hinc
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · -- Take the smallest `q' > p` with `f q' < f (q' + 1)`.
    have hex : ∃ q' : ℕ, p < q' ∧ ∃ hq' : q' + 1 < L, f ⟨q', by omega⟩ < f ⟨q' + 1, hq'⟩ :=
      ⟨q, hpq, hq, hfq⟩
    let q₀ := Nat.find hex
    have hq₀ : p < q₀ ∧ ∃ hq' : q₀ + 1 < L, f ⟨q₀, by omega⟩ < f ⟨q₀ + 1, hq'⟩ :=
      Nat.find_spec hex
    obtain ⟨hq₀_gt, hq₀_lt, hfq₀⟩ := hq₀
    have hle_pq₀ : f ⟨q₀, by omega⟩ ≤ f ⟨p + 1, hp⟩ := by
      have hstep : ∀ m : ℕ, p + 1 ≤ m → (hm2 : m ≤ q₀) →
          f ⟨m, by omega⟩ ≤ f ⟨p + 1, hp⟩ := by
        intro m
        induction m with
        | zero => intro hm1 _; omega
        | succ m ih =>
          intro hm1 hm2
          by_cases hmeq : m + 1 = p + 1
          · simp [hmeq]
          · have hnot : ¬(f ⟨m, by omega⟩ < f ⟨m + 1, by omega⟩) := by
              intro hlt
              exact Nat.find_min hex (by omega : m < q₀) ⟨by omega, by omega, hlt⟩
            have h1 : f ⟨m + 1, by omega⟩ ≤ f ⟨m, by omega⟩ := by omega
            exact h1.trans (ih (by omega) (by omega))
      exact hstep q₀ (by omega) le_rfl
    exact hno_valley ⟨p, by omega⟩ ⟨q₀, by omega⟩ ⟨q₀ + 1, hq₀_lt⟩
      (Fin.mk_lt_mk.mpr hq₀_gt) (Fin.mk_lt_mk.mpr (by omega)) ⟨by omega, hfq₀⟩
  · omega
  · -- Symmetric: take the smallest `p' > q` with `f (p' + 1) < f p'`.
    have hex : ∃ p' : ℕ, q < p' ∧ ∃ hp' : p' + 1 < L, f ⟨p' + 1, hp'⟩ < f ⟨p', by omega⟩ :=
      ⟨p, hqp, hp, hfp⟩
    let p₀ := Nat.find hex
    have hp₀ : q < p₀ ∧ ∃ hp' : p₀ + 1 < L, f ⟨p₀ + 1, hp'⟩ < f ⟨p₀, by omega⟩ :=
      Nat.find_spec hex
    obtain ⟨hp₀_gt, hp₀_lt, hfp₀⟩ := hp₀
    have hge_qp₀ : f ⟨q + 1, hq⟩ ≤ f ⟨p₀, by omega⟩ := by
      have hstep : ∀ m : ℕ, q + 1 ≤ m → (hm2 : m ≤ p₀) →
          f ⟨q + 1, hq⟩ ≤ f ⟨m, by omega⟩ := by
        intro m
        induction m with
        | zero => intro hm1 _; omega
        | succ m ih =>
          intro hm1 hm2
          by_cases hmeq : m + 1 = q + 1
          · simp [hmeq]
          · have hnot : ¬(f ⟨m + 1, by omega⟩ < f ⟨m, by omega⟩) := by
              intro hlt
              exact Nat.find_min hex (by omega : m < p₀) ⟨by omega, by omega, hlt⟩
            have h1 : f ⟨m, by omega⟩ ≤ f ⟨m + 1, by omega⟩ := by omega
            exact (ih (by omega) (by omega)).trans h1
      exact hstep p₀ (by omega) le_rfl
    exact hno_peak ⟨q, by omega⟩ ⟨p₀, by omega⟩ ⟨p₀ + 1, hp₀_lt⟩
      (Fin.mk_lt_mk.mpr hp₀_gt) (Fin.mk_lt_mk.mpr (by omega)) ⟨by omega, hfp₀⟩

/-- **Lemma 2 (`l:hv_monotonic`, `main.tex:254-256`)** (pairwise form):
for an HV-convex polyomino `S` and fixed row length `ℓ ≥ 1`, the right-endpoint `x`-coordinates of
rows of length `ℓ` are either nondecreasing or nonincreasing with respect to `y`. -/
theorem hv_rightEndpoints_monotonic_pairwise {S : Finset (ℤ × ℤ)} (hS : IsHVConvexPolyomino S)
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (∀ y₁ ∈ rowsOfLength S ℓ, ∀ y₂ ∈ rowsOfLength S ℓ, y₁ ≤ y₂ →
      rightEndpointX S y₁ ≤ rightEndpointX S y₂) ∨
    (∀ y₁ ∈ rowsOfLength S ℓ, ∀ y₂ ∈ rowsOfLength S ℓ, y₁ ≤ y₂ →
      rightEndpointX S y₂ ≤ rightEndpointX S y₁) := by
  let R := rowsOfLength S ℓ
  let e : Fin R.card ↪o ℤ := R.orderEmbOfFin rfl
  let f : Fin R.card → ℤ := fun i ↦ rightEndpointX S (e i)
  have hno_valley : ∀ i j k : Fin R.card, i < j → j < k → ¬(f j < f i ∧ f j < f k) := by
    intro i j k hij hjk ⟨h1, h2⟩
    have hi : (rowFinset S (e i)).Nonempty :=
      Finset.card_pos.mp (((mem_rowsOfLength hℓ).mp (Finset.orderEmbOfFin_mem R rfl i)) ▸ hℓ)
    have hj : (rowFinset S (e j)).Nonempty :=
      Finset.card_pos.mp (((mem_rowsOfLength hℓ).mp (Finset.orderEmbOfFin_mem R rfl j)) ▸ hℓ)
    have hk : (rowFinset S (e k)).Nonempty :=
      Finset.card_pos.mp (((mem_rowsOfLength hℓ).mp (Finset.orderEmbOfFin_mem R rfl k)) ▸ hℓ)
    exact not_rightEndpointX_valley hS hi hj hk (e.strictMono hij) (e.strictMono hjk) h1 h2
  have hno_peak : ∀ i j k : Fin R.card, i < j → j < k → ¬(f i < f j ∧ f k < f j) := by
    intro i j k hij hjk ⟨h1, h2⟩
    -- Reflect `S` horizontally: rows of length `ℓ` keep the same `y`, and their right endpoints in
    -- `reflectX S` are `-(rightEndpointX S y - ℓ + 1)`, turning a peak into a valley!
    have hRrefl : ∀ y : ℤ, (rowFinset S y).card = ℓ →
        (rowFinset (reflectX S) y).Nonempty ∧
          rightEndpointX (reflectX S) y = -(rightEndpointX S y - (ℓ : ℤ) + 1) := by
      intro y hy
      have hIcc := rowFinset_eq_Icc_of_isHConvex hS.hConvex hy hℓ
      have hne' : (rowFinset (reflectX S) y).Nonempty := by
        refine ⟨-(rightEndpointX S y - (ℓ : ℤ) + 1), ?_⟩
        rw [mem_rowFinset, mem_reflectX]
        simp only [reflectXPt, neg_neg]
        rw [← mem_rowFinset, hIcc, Finset.mem_Icc]
        omega
      refine ⟨hne', le_antisymm ?_ ?_⟩
      · have hmem := rightEndpointX_mem_row hne'
        rw [mem_reflectX] at hmem
        simp only [reflectXPt] at hmem
        rw [← mem_rowFinset, hIcc, Finset.mem_Icc] at hmem
        omega
      · refine le_rightEndpointX (S := reflectX S) ?_
        rw [mem_reflectX]
        simp only [reflectXPt, neg_neg]
        rw [← mem_rowFinset, hIcc, Finset.mem_Icc]
        omega
    obtain ⟨hi', hxi⟩ := hRrefl (e i) ((mem_rowsOfLength hℓ).mp (Finset.orderEmbOfFin_mem R rfl i))
    obtain ⟨hj', hxj⟩ := hRrefl (e j) ((mem_rowsOfLength hℓ).mp (Finset.orderEmbOfFin_mem R rfl j))
    obtain ⟨hk', hxk⟩ := hRrefl (e k) ((mem_rowsOfLength hℓ).mp (Finset.orderEmbOfFin_mem R rfl k))
    exact not_rightEndpointX_valley (isHVConvexPolyomino_reflectX hS) hi' hj' hk'
      (e.strictMono hij) (e.strictMono hjk) (by dsimp [f] at h1; omega) (by dsimp [f] at h2; omega)
  rcases monotone_or_antitone_of_no_peak_valley f hno_valley hno_peak with hmono | hanti
  · left
    intro y₁ hy₁ y₂ hy₂ hy12
    have hmem1 : y₁ ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy₁
    have hmem2 : y₂ ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy₂
    obtain ⟨i, rfl⟩ := hmem1
    obtain ⟨j, rfl⟩ := hmem2
    exact hmono (e.le_iff_le.mp hy12)
  · right
    intro y₁ hy₁ y₂ hy₂ hy12
    have hmem1 : y₁ ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy₁
    have hmem2 : y₂ ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy₂
    obtain ⟨i, rfl⟩ := hmem1
    obtain ⟨j, rfl⟩ := hmem2
    exact hanti (e.le_iff_le.mp hy12)

/-- **Lemma 2 (`l:hv_monotonic`, `main.tex:254-256`)** (ordered-sequence form):
indexing the `L = (rowsOfLength S ℓ).card` rows of length `ℓ ≥ 1` in increasing order of
`y`-coordinate via `orderEmbOfFin`, the sequence of right-endpoint `x`-coordinates is either
`Monotone` or `Antitone`. -/
theorem hv_rightEndpoints_monotonic {S : Finset (ℤ × ℤ)} (hS : IsHVConvexPolyomino S)
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Monotone (fun i : Fin (rowsOfLength S ℓ).card ↦
        rightEndpointX S ((rowsOfLength S ℓ).orderEmbOfFin rfl i)) ∨
    Antitone (fun i : Fin (rowsOfLength S ℓ).card ↦
        rightEndpointX S ((rowsOfLength S ℓ).orderEmbOfFin rfl i)) := by
  rcases hv_rightEndpoints_monotonic_pairwise hS hℓ with hinc | hdec
  · left
    intro i j hij
    exact hinc _ (Finset.orderEmbOfFin_mem _ rfl i) _ (Finset.orderEmbOfFin_mem _ rfl j)
      ((rowsOfLength S ℓ).orderEmbOfFin rfl |>.monotone hij)
  · right
    intro i j hij
    exact hdec _ (Finset.orderEmbOfFin_mem _ rfl i) _ (Finset.orderEmbOfFin_mem _ rfl j)
      ((rowsOfLength S ℓ).orderEmbOfFin rfl |>.monotone hij)

/-! ### Claims 1 & 2 (`c:topmost` & `c:bound`, `main.tex:326-354`) -/

/-- A candidate position set `P` is NE-monotone if distinct points lie on distinct rows and their
`x`-coordinates are nondecreasing with `y`. -/
def IsNEMonotone (P : Finset (ℤ × ℤ)) : Prop :=
  (∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q) ∧
  (∀ p ∈ P, ∀ q ∈ P, p.2 ≤ q.2 → p.1 ≤ q.1)

theorem isNEMonotone_iff {P : Finset (ℤ × ℤ)} :
    IsNEMonotone P ↔
      (∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q) ∧
      (∀ p ∈ P, ∀ q ∈ P, p.2 ≤ q.2 → p.1 ≤ q.1) := Iff.rfl

theorem IsNEMonotone.subset {P Q : Finset (ℤ × ℤ)} (hQ : IsNEMonotone Q) (hPQ : P ⊆ Q) :
    IsNEMonotone P :=
  ⟨fun p hp q hq h ↦ hQ.1 p (hPQ hp) q (hPQ hq) h,
   fun p hp q hq h ↦ hQ.2 p (hPQ hp) q (hPQ hq) h⟩

/-- The unique topmost point `pTop ∈ P` (maximizing `y`-coordinate) of a nonempty NE-monotone set
`P`. -/
theorem exists_topmost {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) (hNE : IsNEMonotone P) :
    ∃ pTop ∈ P, ∀ p ∈ P, p ≠ pTop → p.1 ≤ pTop.1 ∧ p.2 < pTop.2 := by
  let ys := P.image Prod.snd
  let yMax := ys.max' (hP.image _)
  obtain ⟨pTop, hpTop, hyTop⟩ := Finset.mem_image.mp (Finset.max'_mem ys (hP.image _))
  refine ⟨pTop, hpTop, fun p hp hne ↦ ?_⟩
  have hle : p.2 ≤ pTop.2 := by
    rw [hyTop]
    exact Finset.le_max' ys p.2 (Finset.mem_image_of_mem _ hp)
  have hlt : p.2 < pTop.2 := lt_of_le_of_ne hle (fun heq ↦ hne (hNE.1 p hp pTop hpTop heq))
  exact ⟨hNE.2 p hp pTop hpTop hle, hlt⟩

/-- **Claim 1 (`c:topmost`, `main.tex:326-329`)**: for an HV-convex polyomino `S`, an NE-monotone
candidate set `P`, and a staircase hit vector `s` (`∀ p ∈ P, p + s ∈ S`), every candidate position
`p ∈ P` other than the topmost point `pTop` obtains a hit on at least one of `s + (1, 0)` or
`s + (0, 1)`. -/
theorem staircase_topmost_unique_double_miss {S P : Finset (ℤ × ℤ)} (hS : IsHVConvexPolyomino S)
    (hNE : IsNEMonotone P) {s pTop : ℤ × ℤ} (hpTop : pTop ∈ P)
    (htop : ∀ p ∈ P, p.2 ≤ pTop.2) (hhit : ∀ p ∈ P, p + s ∈ S) :
    ∀ p ∈ P, p ≠ pTop → p + (s + (1, 0)) ∈ S ∨ p + (s + (0, 1)) ∈ S := by
  intro p hp hne
  have hyle : p.2 ≤ pTop.2 := htop p hp
  have hxle : p.1 ≤ pTop.1 := hNE.2 p hp pTop hpTop hyle
  have hylt : p.2 < pTop.2 := lt_of_le_of_ne hyle (fun heq ↦ hne (hNE.1 p hp pTop hpTop heq))
  have hmem1 : ((p + s).1, (p + s).2) ∈ S := hhit p hp
  have hmem2 : ((pTop + s).1, (pTop + s).2) ∈ S := hhit pTop hpTop
  have hne' : ((p + s).1, (p + s).2) ≠ ((pTop + s).1, (pTop + s).2) := by
    intro heq
    have h2 : (p + s).2 = (pTop + s).2 := congrArg Prod.snd heq
    simp only [Prod.snd_add] at h2
    omega
  have hstep := hv_stair_step hS hmem1 hmem2 hne'
    (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)
  rcases hstep with hR | hU
  · left
    convert hR using 1
    ext <;> simp [add_assoc]
  · right
    convert hU using 1
    ext <;> simp [add_assoc]

/-- **Claim 2 (`c:bound`, `main.tex:341-344`)**: when `|P| ≥ 3`, choosing between `s + (1, 0)` and
`s + (0, 1)` the shot maximizing hits leaves at most `(2 / 3) |P|` positions missing (exact integer
bound `3 * missCard ≤ 2 * P.card`, and real form). -/
theorem staircase_best_shot_miss_bound {S P : Finset (ℤ × ℤ)} (hS : IsHVConvexPolyomino S)
    (hNE : IsNEMonotone P) (hP3 : 3 ≤ P.card) {s : ℤ × ℤ} (hhit : ∀ p ∈ P, p + s ∈ S) :
    ∃ x ∈ ({s + (1, 0), s + (0, 1)} : Finset (ℤ × ℤ)),
      3 * (P.filter (fun p ↦ p + x ∉ S)).card ≤ 2 * P.card ∧
      ((P.filter (fun p ↦ p + x ∉ S)).card : ℝ) ≤ (2 / 3 : ℝ) * (P.card : ℝ) := by
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨pTop, hpTop, htop⟩ := exists_topmost hPne hNE
  let x₁ : ℤ × ℤ := s + (1, 0)
  let x₂ : ℤ × ℤ := s + (0, 1)
  let P₁ := P.filter (fun p ↦ p + x₁ ∈ S)
  let P₂ := P.filter (fun p ↦ p + x₂ ∈ S)
  have hcover : P.erase pTop ⊆ P₁ ∪ P₂ := by
    intro p hp
    obtain ⟨hne, hpP⟩ := Finset.mem_erase.mp hp
    have htop' : ∀ q ∈ P, q.2 ≤ pTop.2 := fun q hq ↦ by
      by_cases hqe : q = pTop
      · subst hqe; exact le_rfl
      · exact (htop q hq hqe).2.le
    rcases staircase_topmost_unique_double_miss hS hNE hpTop htop' hhit p hpP hne with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, h2⟩)
  have hsum_ge : P.card - 1 ≤ P₁.card + P₂.card := by
    calc P.card - 1 = (P.erase pTop).card := (Finset.card_erase_of_mem hpTop).symm
      _ ≤ (P₁ ∪ P₂).card := Finset.card_le_card hcover
      _ ≤ P₁.card + P₂.card := Finset.card_union_le P₁ P₂
  have hpart : ∀ x : ℤ × ℤ,
      (P.filter (fun p ↦ p + x ∈ S)).card + (P.filter (fun p ↦ p + x ∉ S)).card = P.card := by
    intro x
    have hdisj : Disjoint (P.filter (fun p ↦ p + x ∈ S)) (P.filter (fun p ↦ p + x ∉ S)) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  by_cases hle : P₂.card ≤ P₁.card
  · refine ⟨x₁, by simp [x₁], ?_, ?_⟩
    · have hp1 := hpart x₁
      change P₁.card + (P.filter (fun p ↦ p + x₁ ∉ S)).card = P.card at hp1
      omega
    · have hp1 := hpart x₁
      change P₁.card + (P.filter (fun p ↦ p + x₁ ∉ S)).card = P.card at hp1
      have hnat : 3 * (P.filter (fun p ↦ p + x₁ ∉ S)).card ≤ 2 * P.card := by omega
      have hr : (3 : ℝ) * ((P.filter (fun p ↦ p + x₁ ∉ S)).card : ℝ) ≤ (2 : ℝ) * (P.card : ℝ) := by
        exact_mod_cast hnat
      linarith
  · refine ⟨x₂, by simp [x₂], ?_, ?_⟩
    · have hp2 := hpart x₂
      change P₂.card + (P.filter (fun p ↦ p + x₂ ∉ S)).card = P.card at hp2
      omega
    · have hp2 := hpart x₂
      change P₂.card + (P.filter (fun p ↦ p + x₂ ∉ S)).card = P.card at hp2
      have hnat : 3 * (P.filter (fun p ↦ p + x₂ ∉ S)).card ≤ 2 * P.card := by omega
      have hr : (3 : ℝ) * ((P.filter (fun p ↦ p + x₂ ∉ S)).card : ℝ) ≤ (2 : ℝ) * (P.card : ℝ) := by
        exact_mod_cast hnat
      linarith

/-! ### Staircase shooting algorithm (Phase 2) and Theorem 2 (`t:HV`, `main.tex:281-360`) -/

/-- Recurrence bounding Phase-2 misses of the staircase shooting algorithm on `m` candidates:
`stairBound m = 0` for `m ≤ 1`, `1` for `m = 2`, and `1 + stairBound (2 * m / 3)` for `m ≥ 3`. -/
def stairBound : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | m + 3 => 1 + stairBound (2 * (m + 3) / 3)
termination_by m => m
decreasing_by omega

theorem stairBound_mono {a b : ℕ} (h : a ≤ b) : stairBound a ≤ stairBound b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    match a, b with
    | 0, _ => simp [stairBound]
    | 1, _ => simp [stairBound]
    | 2, 2 => simp [stairBound]
    | 2, b' + 3 =>
      rw [stairBound]
      have h2 : 2 ≤ 2 * (b' + 3) / 3 := by omega
      have hsub := ih (2 * (b' + 3) / 3) (by omega) h2
      simp only [stairBound] at hsub ⊢
      omega
    | a' + 3, b' + 3 =>
      rw [stairBound, stairBound]
      have hdiv_le : 2 * (a' + 3) / 3 ≤ 2 * (b' + 3) / 3 := by omega
      have hsub := ih (2 * (b' + 3) / 3) (by omega) hdiv_le
      omega

theorem two_le_stairBound {m : ℕ} (hm : 3 ≤ m) : 2 ≤ stairBound m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [stairBound]
  have h2 : 2 ≤ 2 * (k + 3) / 3 := by omega
  have hmono := stairBound_mono h2
  simp only [stairBound] at hmono
  omega

theorem pow_three_halves_stairBound_le {m : ℕ} (hm : 1 ≤ m) :
    ((3 / 2 : ℝ)) ^ (stairBound m) ≤ 3 * (m : ℝ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => omega
    | 1 => simp [stairBound]
    | 2 =>
      simp only [stairBound, pow_one, Nat.cast_ofNat]
      norm_num
    | k + 3 =>
      rw [stairBound, pow_add, pow_one]
      have hlt : 2 * (k + 3) / 3 < k + 3 := by omega
      have hpos : 1 ≤ 2 * (k + 3) / 3 := by omega
      have hih := ih (2 * (k + 3) / 3) hlt hpos
      have hdiv : ((2 * (k + 3) / 3 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * ((k + 3 : ℕ) : ℝ) := by
        have hnat : 3 * (2 * (k + 3) / 3) ≤ 2 * (k + 3) := Nat.mul_div_le (2 * (k + 3)) 3
        have hr : (3 : ℝ) * ((2 * (k + 3) / 3 : ℕ) : ℝ) ≤ (2 : ℝ) * ((k + 3 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      nlinarith

theorem stairBound_le_log {m : ℕ} (hm : 1 ≤ m) :
    (stairBound m : ℝ) ≤ (Real.log 3 + Real.log (m : ℝ)) / Real.log (3 / 2) := by
  have hpos_base : (0 : ℝ) < 3 / 2 := by norm_num
  have hlog_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hpow := pow_three_halves_stairBound_le hm
  have hlog : Real.log (((3 / 2 : ℝ)) ^ (stairBound m)) ≤ Real.log (3 * (m : ℝ)) :=
    Real.log_le_log (pow_pos hpos_base _) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog
  exact (le_div_iff₀ hlog_pos).mpr hlog

/-- Phase 2 of the staircase shooting algorithm: starting from a nonempty NE-monotone subset
`P ⊆ S` and a common hit vector `s` (`∀ p ∈ P, p + s ∈ S`), produces a decision tree determining
`P` with at most `stairBound P.card` misses. -/
private theorem exists_staircase_phase2_tree {S : Finset (ℤ × ℤ)} (hS : IsHVConvexPolyomino S) :
    ∀ (fuel : ℕ) (P : Finset (ℤ × ℤ)) (s : ℤ × ℤ),
      P ⊆ S → P.Nonempty → IsNEMonotone P → (∀ p ∈ P, p + s ∈ S) →
      (∀ p ∈ P, (S.image (fun q ↦ q.1 + q.2)).max' (hS.nonempty.image _) -
        (p.1 + p.2 + s.1 + s.2) ≤ (fuel : ℤ)) →
      ∃ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ),
        DeterminesOn S P T ∧ treeComplexityOn S P T ≤ stairBound P.card := by
  intro fuel
  induction fuel with
  | zero =>
    intro P s hPS hPne hNE hhit hfuel
    -- Every `p ∈ P` already achieves the maximum coordinate sum in `S`, so `P` has `≤ 1` point!
    -- Wait: two points in `P` with `p ≠ pTop` have `p.1 ≤ pTop.1` and `p.2 < pTop.2`,
    -- so `p.1 + p.2 < pTop.1 + pTop.2`, impossible when both attain the max!
    obtain ⟨pTop, hpTop, htop⟩ := exists_topmost hPne hNE
    have hP1 : P.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hne
      -- At least one of `a, b` differs from `pTop`
      have hstrict : ∃ p ∈ P, p.1 + p.2 < pTop.1 + pTop.2 := by
        by_cases ha' : a = pTop
        · subst ha'
          obtain ⟨h1, h2⟩ := htop b hb (Ne.symm hne)
          exact ⟨b, hb, by omega⟩
        · obtain ⟨h1, h2⟩ := htop a ha ha'
          exact ⟨a, ha, by omega⟩
      obtain ⟨p, hp, hlt⟩ := hstrict
      have hmax_ge : (pTop + s).1 + (pTop + s).2 ≤
          (S.image (fun q ↦ q.1 + q.2)).max' (hS.nonempty.image _) :=
        Finset.le_max' (S.image (fun q : ℤ × ℤ ↦ q.1 + q.2)) _
          (Finset.mem_image_of_mem (fun q : ℤ × ℤ ↦ q.1 + q.2) (hhit pTop hpTop))
      have hfp := hfuel p hp
      simp only [Prod.fst_add, Prod.snd_add, Nat.cast_zero] at hmax_ge hfp
      omega
    obtain ⟨T, hdet, hcomp⟩ := exists_tree_of_subset S P hPS
    exact ⟨T, hdet, by omega⟩
  | succ fuel ih =>
    intro P s hPS hPne hNE hhit hfuel
    by_cases hP2 : P.card ≤ 2
    · obtain ⟨T, hdet, hcomp⟩ := exists_tree_of_subset S P hPS
      refine ⟨T, hdet, hcomp.trans ?_⟩
      have hcases : P.card = 1 ∨ P.card = 2 := by
        have := Finset.card_pos.mpr hPne
        omega
      rcases hcases with h1 | h2
      · rw [h1]; simp [stairBound]
      · rw [h2]; simp [stairBound]
    · have hP3 : 3 ≤ P.card := by omega
      obtain ⟨pTop, hpTop, htop⟩ := exists_topmost hPne hNE
      obtain ⟨x, hxmem, hmiss3, _⟩ := staircase_best_shot_miss_bound hS hNE hP3 hhit
      let x' : ℤ × ℤ := if x = s + (1, 0) then s + (0, 1) else s + (1, 0)
      have hx_step : x.1 + x.2 = s.1 + s.2 + 1 ∧ x'.1 + x'.2 = s.1 + s.2 + 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
        rcases hxmem with rfl | rfl <;> simp [x'] <;> omega
      have hpair : ∀ p ∈ P, p ≠ pTop → p + x ∈ S ∨ p + x' ∈ S := by
        intro p hp hne
        have htop' : ∀ q ∈ P, q.2 ≤ pTop.2 := fun q hq ↦ by
          by_cases hqe : q = pTop
          · subst hqe; exact le_rfl
          · exact (htop q hq hqe).2.le
        have hst := staircase_topmost_unique_double_miss hS hNE hpTop htop' hhit p hp hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
        rcases hxmem with rfl | rfl
        · simpa [x'] using hst
        · have hne_step : s + (0, 1) ≠ s + (1, 0) := by
            intro h
            have h1 := congrArg Prod.fst h
            simp only [Prod.fst_add] at h1
            omega
          simp only [x', hne_step, ↓reduceIte]
          exact hst.symm
      let Phit := P.filter (fun p ↦ p + x ∈ S)
      let Pmiss := P.filter (fun p ↦ p + x ∉ S)
      let PmissHit := Pmiss.filter (fun p ↦ p + x' ∈ S)
      -- Subtree on hit at `x`:
      have htHit_ex : ∃ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ),
          DeterminesOn S Phit T ∧ treeComplexityOn S Phit T ≤ stairBound P.card := by
        rcases Phit.eq_empty_or_nonempty with hpe | hpne
        · refine ⟨.leaf (0, 0), determinesOn_iff.mpr (fun p hp ↦ by simp [hpe] at hp), ?_⟩
          simp [hpe]
        · obtain ⟨T, hdet, hcomp⟩ := ih Phit x
            ((Finset.filter_subset _ P).trans hPS) hpne (hNE.subset (Finset.filter_subset _ P))
            (fun p hp ↦ (Finset.mem_filter.mp hp).2)
            (fun p hp ↦ by
              have := hfuel p (Finset.mem_filter.mp hp).1
              omega)
          exact ⟨T, hdet, hcomp.trans (stairBound_mono (Finset.card_filter_le _ _))⟩
      -- Subtree on miss at `x`, hit at `x'`:
      have htMissHit_ex : ∃ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ),
          DeterminesOn S PmissHit T ∧ treeComplexityOn S PmissHit T + 1 ≤ stairBound P.card := by
        rcases PmissHit.eq_empty_or_nonempty with hpe | hpne
        · refine ⟨.leaf (0, 0), determinesOn_iff.mpr (fun p hp ↦ by simp [hpe] at hp), ?_⟩
          have h2 := two_le_stairBound hP3
          simp [hpe]
          omega
        · have hsubP : PmissHit ⊆ P :=
            (Finset.filter_subset _ Pmiss).trans (Finset.filter_subset _ P)
          obtain ⟨T, hdet, hcomp⟩ := ih PmissHit x'
            (hsubP.trans hPS) hpne (hNE.subset hsubP)
            (fun p hp ↦ (Finset.mem_filter.mp hp).2)
            (fun p hp ↦ by
              have := hfuel p (hsubP hp)
              omega)
          have hcard_le : PmissHit.card ≤ 2 * P.card / 3 := by
            have h1 : PmissHit.card ≤ (P.filter (fun p ↦ p + x ∉ S)).card :=
              Finset.card_filter_le _ _
            omega
          have hbound : stairBound PmissHit.card + 1 ≤ stairBound P.card := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hP3
            have hsb : stairBound P.card = 1 + stairBound (2 * P.card / 3) := by
              rw [hk, stairBound]
            rw [hsb]
            have := stairBound_mono hcard_le
            omega
          exact ⟨T, hdet, by omega⟩
      obtain ⟨tHit, hdetHit, hcompHit⟩ := htHit_ex
      obtain ⟨tMissHit, hdetMissHit, hcompMissHit⟩ := htMissHit_ex
      let T := DecisionTree.node x (DecisionTree.node x' (.leaf pTop) tMissHit) tHit
      refine ⟨T, determinesOn_iff.mpr ?_, ?_⟩
      · intro p hp
        simp only [T, DecisionTree.eval_node]
        by_cases hx1 : p + x ∈ S
        · simp only [(hitOracle_eq_true_iff S p x).mpr hx1, Bool.cond_true]
          exact hdetHit.eval (Finset.mem_filter.mpr ⟨hp, hx1⟩)
        · simp only [(hitOracle_eq_false_iff S p x).mpr hx1, Bool.cond_false]
          by_cases hx2 : p + x' ∈ S
          · simp only [(hitOracle_eq_true_iff S p x').mpr hx2, Bool.cond_true]
            exact hdetMissHit.eval
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp, hx1⟩, hx2⟩)
          · simp only [(hitOracle_eq_false_iff S p x').mpr hx2, Bool.cond_false,
              DecisionTree.eval_leaf]
            by_contra hne
            rcases hpair p hp (Ne.symm hne) with h1 | h2
            · exact hx1 h1
            · exact hx2 h2
      · rw [treeComplexityOn_le_iff]
        intro p hp
        simp only [T, misses_node]
        by_cases hx1 : p + x ∈ S
        · simp only [(hitOracle_eq_true_iff S p x).mpr hx1, Bool.cond_true]
          exact (treeComplexityOn_le_iff.mp hcompHit) p (Finset.mem_filter.mpr ⟨hp, hx1⟩)
        · simp only [(hitOracle_eq_false_iff S p x).mpr hx1, Bool.cond_false]
          by_cases hx2 : p + x' ∈ S
          · simp only [(hitOracle_eq_true_iff S p x').mpr hx2, Bool.cond_true]
            have hmemMH : p ∈ PmissHit :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp, hx1⟩, hx2⟩
            have hle := misses_le_treeComplexityOn (S := S) (T := tMissHit) hmemMH
            omega
          · simp only [(hitOracle_eq_false_iff S p x').mpr hx2, Bool.cond_false, misses_leaf]
            have h2 := two_le_stairBound hP3
            omega

/-- Combining Phase 1 and Phase 2 of the staircase shooting algorithm: for any HV-convex
polyomino `S`, `c(S) ≤ stairBound S.card + 2`. -/
theorem battleshipComplexity_le_stairBound_add_two {S : Finset (ℤ × ℤ)}
    (hS : IsHVConvexPolyomino S) :
    battleshipComplexity S ≤ stairBound S.card + 2 := by
  have hu : ((1 : ℤ), (0 : ℤ)) ≠ 0 := by decide
  obtain ⟨T, hdet, hcomp⟩ := exists_bidirRay_tree (S := S) (P := S) (Finset.Subset.refl S) hu
    (B := stairBound S.card) (fun kPos kNeg hkPos hkNeg ↦ by
      let P := bidirRaySlice S S (1, 0) kPos kNeg
      have hPsub : P ⊆ S := bidirRaySlice_subset S S (1, 0) kPos kNeg
      rcases P.eq_empty_or_nonempty with hpe | hpne
      · refine ⟨.leaf (0, 0), determinesOn_iff.mpr (fun p hp ↦ by
            have : p ∈ P := hp
            rw [hpe] at this
            exact absurd this (Finset.notMem_empty p)), ?_⟩
        change treeComplexityOn S P (.leaf (0, 0)) ≤ stairBound S.card
        rw [hpe, treeComplexityOn_empty]
        exact Nat.zero_le _
      · -- Every `p ∈ P` lies in a row of length `ℓ = kPos + kNeg - 1`, with right endpoint
        -- `p.1 + (kPos - 1)`.
        let ℓ : ℕ := kPos + kNeg - 1
        have hℓ : 0 < ℓ := by omega
        have hP_row : ∀ p ∈ P,
            p.2 ∈ rowsOfLength S ℓ ∧ rightEndpointX S p.2 = p.1 + (kPos : ℤ) - 1 := by
          intro p hp
          obtain ⟨hpS, hhits, hposmiss, hnegmiss⟩ := mem_bidirRaySlice.mp hp
          have hrow_eq : rowFinset S p.2 =
              Finset.Icc (p.1 - (kNeg : ℤ) + 1) (p.1 + (kPos : ℤ) - 1) := by
            ext x
            simp only [mem_rowFinset, Finset.mem_Icc]
            constructor
            · intro hxS
              have hlo : p.1 - (kNeg : ℤ) + 1 ≤ x := by
                by_contra hlt
                have hmem := hS.hConvex.mem_between hxS hpS (x := p.1 - (kNeg : ℤ))
                  (by omega) (by omega)
                have hneg : p + (-(kNeg : ℤ)) • (1, 0) = (p.1 - (kNeg : ℤ), p.2) := by
                  ext
                  · simp; ring
                  · simp
                exact hnegmiss (by rwa [hneg])
              have hhi : x ≤ p.1 + (kPos : ℤ) - 1 := by
                by_contra hgt
                have hmem := hS.hConvex.mem_between hpS hxS (x := p.1 + (kPos : ℤ))
                  (by omega) (by omega)
                have hpos : p + (kPos : ℤ) • (1, 0) = (p.1 + (kPos : ℤ), p.2) := by
                  ext <;> simp
                exact hposmiss (by rwa [hpos])
              exact ⟨hlo, hhi⟩
            · rintro ⟨hlo, hhi⟩
              have hmem := hhits (x - p.1) (by omega) (by omega)
              have heq : p + (x - p.1) • (1, 0) = (x, p.2) := by
                ext <;> simp
              rwa [heq] at hmem
          have hcard : (rowFinset S p.2).card = ℓ := by
            rw [hrow_eq, Int.card_Icc]
            omega
          refine ⟨(mem_rowsOfLength hℓ).mpr hcard, ?_⟩
          have hne_row : (rowFinset S p.2).Nonempty := Finset.card_pos.mp (hcard ▸ hℓ)
          refine le_antisymm ?_ ?_
          · have hmem := rightEndpointX_mem_row hne_row
            rw [← mem_rowFinset, hrow_eq, Finset.mem_Icc] at hmem
            exact hmem.2
          · refine le_rightEndpointX (S := S) ?_
            rw [← mem_rowFinset, hrow_eq, Finset.mem_Icc]
            omega
        have huniq_y : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q := by
          intro p hp q hq hy
          have hp' := (hP_row p hp).2
          have hq' := (hP_row q hq).2
          rw [hy] at hp'
          exact Prod.ext (by omega) hy
        rcases hv_rightEndpoints_monotonic_pairwise hS hℓ with hinc | hdec
        · have hNE : IsNEMonotone P := ⟨huniq_y, fun p hp q hq hy ↦ by
            have h1 := hinc p.2 (hP_row p hp).1 q.2 (hP_row q hq).1 hy
            have h2 := (hP_row p hp).2
            have h3 := (hP_row q hq).2
            omega⟩
          let maxSum := (S.image (fun q ↦ q.1 + q.2)).max' (hS.nonempty.image _)
          let minSum := (S.image (fun q ↦ q.1 + q.2)).min' (hS.nonempty.image _)
          let fuel : ℕ := (maxSum - minSum).toNat
          have hfuel : ∀ p ∈ P, maxSum - (p.1 + p.2 + (0 : ℤ) + 0) ≤ (fuel : ℤ) := by
            intro p hp
            have hpS : p ∈ S := hPsub hp
            have hmin : minSum ≤ p.1 + p.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hpS)
            have hle : maxSum - (p.1 + p.2 + 0 + 0) ≤ maxSum - minSum := by omega
            exact hle.trans (Int.self_le_toNat _)
          obtain ⟨T, hdet, hcomp⟩ := exists_staircase_phase2_tree hS fuel P (0, 0)
            hPsub hpne hNE
            (fun p hp ↦ by
              have h0 : p + ((0 : ℤ), (0 : ℤ)) = p := Prod.ext (add_zero _) (add_zero _)
              rw [h0]
              exact hPsub hp)
            hfuel
          exact ⟨T, hdet, hcomp.trans (stairBound_mono (Finset.card_le_card hPsub))⟩
        · -- Antitone case: reflect `S` horizontally to reduce to the NE-monotone case!
          let S' := reflectX S
          let P' := reflectX P
          have hS' : IsHVConvexPolyomino S' := isHVConvexPolyomino_reflectX hS
          have hP'sub : P' ⊆ S' := Finset.image_subset_image hPsub
          have hP'ne : P'.Nonempty := hpne.image _
          have hNE' : IsNEMonotone P' := by
            refine ⟨?_, ?_⟩
            · intro p hp q hq hy
              have hpP : reflectXPt p ∈ P := mem_reflectX.mp hp
              have hqP : reflectXPt q ∈ P := mem_reflectX.mp hq
              have heq := huniq_y _ hpP _ hqP hy
              have := congrArg reflectXPt heq
              simpa only [reflectXPt_reflectXPt] using this
            · intro p hp q hq hy
              have hpP : reflectXPt p ∈ P := mem_reflectX.mp hp
              have hqP : reflectXPt q ∈ P := mem_reflectX.mp hq
              have h1 := hdec (reflectXPt p).2 (hP_row _ hpP).1 (reflectXPt q).2 (hP_row _ hqP).1 hy
              have h2 := (hP_row _ hpP).2
              have h3 := (hP_row _ hqP).2
              simp only [reflectXPt] at h1 h2 h3
              omega
          let maxSum := (S'.image (fun q ↦ q.1 + q.2)).max' (hS'.nonempty.image _)
          let minSum := (S'.image (fun q ↦ q.1 + q.2)).min' (hS'.nonempty.image _)
          let fuel : ℕ := (maxSum - minSum).toNat
          have hfuel : ∀ p ∈ P', maxSum - (p.1 + p.2 + (0 : ℤ) + 0) ≤ (fuel : ℤ) := by
            intro p hp
            have hpS' : p ∈ S' := hP'sub hp
            have hmin : minSum ≤ p.1 + p.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hpS')
            have hle : maxSum - (p.1 + p.2 + 0 + 0) ≤ maxSum - minSum := by omega
            exact hle.trans (Int.self_le_toNat _)
          obtain ⟨T', hdet', hcomp'⟩ := exists_staircase_phase2_tree hS' fuel P' (0, 0)
            hP'sub hP'ne hNE'
            (fun p hp ↦ by
              have h0 : p + ((0 : ℤ), (0 : ℤ)) = p := Prod.ext (add_zero _) (add_zero _)
              rw [h0]
              exact hP'sub hp)
            hfuel
          -- Pull `T'` back along `reflectXPt`:
          let T := (T'.mapQueries reflectXPt).map reflectXPt
          have horacle : ∀ p x : ℤ × ℤ,
              hitOracle S p (reflectXPt x) = hitOracle S' (reflectXPt p) x := by
            intro p x
            simp only [hitOracle_apply, S', mem_reflectX]
            congr 1
            have : reflectXPt (reflectXPt p + x) = p + reflectXPt x := by
              ext
              · simp [reflectXPt]; ring
              · simp [reflectXPt]
            rw [this]
          have hmisses : ∀ (t : DecisionTree (ℤ × ℤ) (ℤ × ℤ)) (p : ℤ × ℤ),
              misses ((t.mapQueries reflectXPt).map reflectXPt) (hitOracle S p) =
                misses t (hitOracle S' (reflectXPt p)) := by
            intro t p
            induction t with
            | leaf b => rfl
            | node x l r ihl ihr =>
              simp only [DecisionTree.mapQueries, DecisionTree.map, misses_node, horacle p x]
              cases hitOracle S' (reflectXPt p) x <;> simp [ihl, ihr]
          refine ⟨T, determinesOn_iff.mpr fun p hp ↦ ?_, ?_⟩
          · have hpP' : reflectXPt p ∈ P' := by
              rw [mem_reflectX, reflectXPt_reflectXPt]; exact hp
            have hfun : hitOracle S p ∘ reflectXPt = hitOracle S' (reflectXPt p) := by
              funext x; exact horacle p x
            simp only [T, DecisionTree.eval_map, DecisionTree.eval_mapQueries, hfun,
              hdet'.eval hpP', reflectXPt_reflectXPt]
          · rw [treeComplexityOn_le_iff]
            intro p hp
            have hpP' : reflectXPt p ∈ P' := by
              rw [mem_reflectX, reflectXPt_reflectXPt]; exact hp
            rw [hmisses T' p]
            have hle := (treeComplexityOn_le_iff.mp hcomp') (reflectXPt p) hpP'
            have hcard : P'.card ≤ S.card := by
              rw [card_reflectX]
              exact Finset.card_le_card hPsub
            exact hle.trans (stairBound_mono hcard))
  rw [← treeComplexity_eq_treeComplexityOn] at hcomp
  exact battleshipComplexity_le_of_determines (determines_iff_determinesOn.mpr hdet) hcomp

/-- **Theorem 2 (`t:HV`, `main.tex:281-283`)** (explicit bound): for every HV-convex polyomino `S`
of `n = S.card` points, `c(S) ≤ 2 + (log 3 + log n) / log (3 / 2)`. -/
theorem battleshipComplexity_le_hvConvex {S : Finset (ℤ × ℤ)} (hS : IsHVConvexPolyomino S) :
    (battleshipComplexity S : ℝ) ≤
      2 + (Real.log 3 + Real.log (S.card : ℝ)) / Real.log (3 / 2) := by
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS.nonempty
  have hnat := battleshipComplexity_le_stairBound_add_two hS
  have hr : (battleshipComplexity S : ℝ) ≤ (stairBound S.card : ℝ) + 2 := by exact_mod_cast hnat
  have hlog := stairBound_le_log h1
  linarith

/-- **Theorem 2 (`t:HV`, `main.tex:281-283`)** (`O(log n)` uniform bound): there exists an
absolute constant `C > 0` such that every HV-convex polyomino `S` of `n ≥ 2` points satisfies
`c(S) ≤ C * log n` (and `c(S) = 0` when `n = 1`). -/
theorem hvConvex_battleshipComplexity_bigO :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (ℤ × ℤ), IsHVConvexPolyomino S → 2 ≤ S.card →
      (battleshipComplexity S : ℝ) ≤ C * Real.log (S.card : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  let C : ℝ := 2 / Real.log 2 + Real.log 3 / (Real.log 2 * Real.log (3 / 2)) + 1 / Real.log (3 / 2)
  refine ⟨C, by positivity, fun S hS h2 ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log (S.card : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast h2)
  have hbound := battleshipComplexity_le_hvConvex hS
  have hdiv1 : 2 ≤ (2 / Real.log 2) * Real.log (S.card : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    nlinarith
  have hdiv2 : Real.log 3 / Real.log (3 / 2) ≤
      (Real.log 3 / (Real.log 2 * Real.log (3 / 2))) * Real.log (S.card : ℝ) := by
    have hmul : (Real.log 3 / (Real.log 2 * Real.log (3 / 2))) * Real.log (S.card : ℝ) =
        (Real.log 3 / Real.log (3 / 2)) * (Real.log (S.card : ℝ) / Real.log 2) := by ring
    rw [hmul]
    have hge1 : 1 ≤ Real.log (S.card : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
    nlinarith [div_nonneg hlog3 hlog32.le]
  have hdiv3 : Real.log (S.card : ℝ) / Real.log (3 / 2) =
      (1 / Real.log (3 / 2)) * Real.log (S.card : ℝ) := by ring
  have hsplit : (Real.log 3 + Real.log (S.card : ℝ)) / Real.log (3 / 2) =
      Real.log 3 / Real.log (3 / 2) + Real.log (S.card : ℝ) / Real.log (3 / 2) := add_div _ _ _
  dsimp only [C]
  linarith

/-- Worst-case Battleship complexity over all HV-convex polyominoes of size `n`. -/
noncomputable def maxHVConvexComplexity (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (ℤ × ℤ), IsHVConvexPolyomino S ∧ S.card = n ∧
    battleshipComplexity S = k}

/-- **Theorem 2 (`t:HV`, `main.tex:281-283`)** (`Asymptotics.IsBigO` form):
`maxHVConvexComplexity n = O(log n)` as `n → ∞`. -/
theorem hvConvex_maxComplexity_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (maxHVConvexComplexity n : ℝ))
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := hvConvex_battleshipComplexity_bigO
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nn]
  have hbdd : BddAbove {k : ℕ | ∃ S : Finset (ℤ × ℤ), IsHVConvexPolyomino S ∧ S.card = n ∧
      battleshipComplexity S = k} := by
    refine ⟨n, ?_⟩
    rintro k ⟨S, _, rfl, rfl⟩
    exact (battleshipComplexity_le_card_sub_one S).trans (Nat.sub_le _ _)
  by_cases hne : {k : ℕ | ∃ S : Finset (ℤ × ℤ), IsHVConvexPolyomino S ∧ S.card = n ∧
      battleshipComplexity S = k}.Nonempty
  · have hmem : maxHVConvexComplexity n ∈ {k : ℕ | ∃ S : Finset (ℤ × ℤ),
        IsHVConvexPolyomino S ∧ S.card = n ∧ battleshipComplexity S = k} :=
      Nat.sSup_mem hne hbdd
    obtain ⟨S, hS, hcard, heq⟩ := hmem
    rw [← heq, ← hcard]
    exact hC S hS (hcard ▸ hn)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : maxHVConvexComplexity n = 0 := by simp [maxHVConvexComplexity, hne]
    rw [h0, Nat.cast_zero]
    positivity

end Papers.arxiv_2004_07354
