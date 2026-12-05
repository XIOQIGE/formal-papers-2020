module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivakorn Sanguanmoo, "Domination broadcast:
   A case study on a combination of cycle graph and sunlet graph", arXiv:2011.14993,
   https://arxiv.org/abs/2011.14993v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_14993.Broadcast
public import Papers.arxiv_2011_14993.SunletMetric

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Broadcast Domination Numbers of Path and Cycle Graphs

This module formalizes the broadcast domination theory of path graphs `SimpleGraph.pathGraph n` and
cycle graphs `SimpleGraph.cycleGraph n`, together with the infinite-path phantom-vertex property on
`SimpleGraph.hasse ℤ` and a general subpath-projection lower bound, from Sivakorn Sanguanmoo,
*Domination broadcast: A case study on a combination of cycle graph and sunlet graph*
(`arXiv:2011.14993v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_14993.standardPathBroadcast`,
  `Papers.arxiv_2011_14993.IsStandardPathPattern`:
  canonical optimal broadcast on `SimpleGraph.pathGraph n` and the relational predicate capturing
  all standard pattern choices on `P_n` (with the repaired strength-`2` station at `v_3` when
  `n = 3k + 2` for `k ≥ 1`).
- `Papers.arxiv_2011_14993.isDominatingBroadcast_of_isStandardPathPattern`,
  `Papers.arxiv_2011_14993.broadcastCost_of_isStandardPathPattern`,
  `Papers.arxiv_2011_14993.broadcastNumber_pathGraph`,
  `Papers.arxiv_2011_14993.broadcastNumber_pathGraph_eq_div`,
  `Papers.arxiv_2011_14993.isOptimalBroadcast_standardPathBroadcast`,
  `Papers.arxiv_2011_14993.isOptimalBroadcast_of_isStandardPathPattern`:
  domination, exact cost `⌈(n : ℚ) / 3⌉₊`, optimality of all standard path patterns, and the exact
  evaluation `γ_b(P_n) = ⌈n / 3⌉ = (n + 2) / 3` for every natural number `n`.
- `Papers.arxiv_2011_14993.rawBullet5PathBroadcast`,
  `Papers.arxiv_2011_14993.not_receivesSignal_rawBullet5PathBroadcast_four`,
  `Papers.arxiv_2011_14993.not_isDominatingBroadcast_rawBullet5PathBroadcast`:
  the literal `v_2`-based construction on `P_{3k+2}` (`k ≥ 1`) and verification that vertex `v_5`
  (`⟨4, _⟩`) receives no broadcast signal from any vertex.
- `Papers.arxiv_2011_14993.le_val_add_one_of_isStandardPathPattern`,
  `Papers.arxiv_2011_14993.le_sub_of_isStandardPathPattern`,
  `Papers.arxiv_2011_14993.standardPathBroadcast_le_val_add_one`,
  `Papers.arxiv_2011_14993.edist_hasse_int`,
  `Papers.arxiv_2011_14993.dist_hasse_int`,
  `Papers.arxiv_2011_14993.extendPathBroadcastToInt`,
  `Papers.arxiv_2011_14993.neg_one_le_and_le_of_receivesSignal_extendPathBroadcastToInt`:
  endpoint reach bounds for standard path patterns and the infinite-path embedding into
  `SimpleGraph.hasse ℤ`, showing that at most one phantom vertex `-1` on the left and at most one
  phantom vertex `n` on the right receive a signal.
- `Papers.arxiv_2011_14993.ceil_div_three_le_sum_of_subpath_domination`,
  `Papers.arxiv_2011_14993.div_three_le_sum_of_subpath_domination`:
  reusable subpath-projection lower bound `⌈k / 3⌉ ≤ ∑ v ∈ S, f v` whenever a finite set `S` of
  stations dominates an embedded `k`-vertex configuration admitting distance-nonincreasing
  projections onto `Fin k`.
- `Papers.arxiv_2011_14993.cycleOptimalBroadcast`,
  `Papers.arxiv_2011_14993.isDominatingBroadcast_cycleOptimalBroadcast`,
  `Papers.arxiv_2011_14993.broadcastCost_cycleOptimalBroadcast`,
  `Papers.arxiv_2011_14993.broadcastNumber_cycleGraph`,
  `Papers.arxiv_2011_14993.broadcastNumber_cycleGraph_eq_div`:
  explicit three-case optimal broadcasts on `SimpleGraph.cycleGraph n` and the exact evaluation
  `γ_b(C_n) = ⌈n / 3⌉ = (n + 2) / 3` for all `3 ≤ n`.
- `Papers.arxiv_2011_14993.fig9Broadcast`,
  `Papers.arxiv_2011_14993.isOptimalBroadcast_fig9Broadcast`,
  `Papers.arxiv_2011_14993.isEfficientBroadcast_fig9Broadcast`,
  `Papers.arxiv_2011_14993.not_isDominatingBroadcast_cycleGraph_six_single_two`,
  `Papers.arxiv_2011_14993.two_le_card_active_of_isOptimalBroadcast_cycleGraph_six`:
  the two-station efficient optimal broadcast on `C_6`, impossibility of single-station strength-`2`
  domination on `C_6`, and necessity of at least two active broadcast vertices in any optimal
  broadcast on `C_6`.

## Source correspondence

- Section 4, Figure 9 & accompanying analysis on `C_6` (lines 157–163): `fig9Broadcast`,
  `isOptimalBroadcast_fig9Broadcast`, `isEfficientBroadcast_fig9Broadcast`,
  `not_isDominatingBroadcast_cycleGraph_six_single_two`, and
  `two_le_card_active_of_isOptimalBroadcast_cycleGraph_six`.
- Section 4, Corollary 4 (`γ_b(P_n) = ⌈n / 3⌉`, line 201, citing Dunbar et al. 2006):
  `broadcastNumber_pathGraph` and `broadcastNumber_pathGraph_eq_div`.
- Section 4, Definition 10 & Figure 12 (standard patterns of `P_n`, lines 205–222):
  `standardPathBroadcast`, `IsStandardPathPattern`,
  `isStandardPathPattern_standardPathBroadcast`,
  `isDominatingBroadcast_of_isStandardPathPattern`,
  `broadcastCost_of_isStandardPathPattern`, and `isOptimalBroadcast_of_isStandardPathPattern`.
- Section 4, significant phantom-vertex property of standard patterns (line 225):
  `le_val_add_one_of_isStandardPathPattern`, `le_sub_of_isStandardPathPattern`,
  `standardPathBroadcast_le_val_add_one`, `edist_hasse_int`, `extendPathBroadcastToInt`,
  `neg_one_le_and_le_of_receivesSignal_extendPathBroadcastToInt`,
  `phantom_left_eq_neg_one_of_receivesSignal_extendPathBroadcastToInt`, and
  `phantom_right_eq_of_receivesSignal_extendPathBroadcastToInt`.
- Section 5, Theorem 1 & Figures 13–17 (`γ_b(C_n) = ⌈n / 3⌉` for `n ≥ 3`, lines 234–308):
  `cycleOptimalBroadcast`, `isDominatingBroadcast_cycleOptimalBroadcast`,
  `broadcastCost_cycleOptimalBroadcast`, `broadcastNumber_cycleGraph`, and
  `broadcastNumber_cycleGraph_eq_div`.
- Section 5, Theorems 3–4 disconnected-subpath cost bounds (lines 370–398, 538–543):
  `ceil_div_three_le_sum_of_subpath_domination` and `div_three_le_sum_of_subpath_domination`.

## Formalization Notes

In Section 4, Definition 10, fifth bullet (`n = 3k + 2`, line 212 of `arXiv:2011.14993v1`), the text
places a strength-`2` broadcast vertex at `P_2` (`⟨1, _⟩` in 0-indexed `Fin (3 * k + 2)`) together
with strength-`1` broadcast vertices at `P_7, P_{10}, ..., P_{3k+1}` (`⟨6, _⟩, ⟨9, _⟩, ...,
⟨3 * k, _⟩`). Under that literal placement (`rawBullet5PathBroadcast`), for every `k ≥ 1` the fifth
vertex `P_5` (`⟨4, _⟩`) lies at distance `3 > 2` from `P_2` and at distance at least `2 > 1` from
`P_7, P_{10}, ..., P_{3k+1}`, so `P_5` receives no signal from any vertex
(`not_receivesSignal_rawBullet5PathBroadcast_four`,
`not_isDominatingBroadcast_rawBullet5PathBroadcast`). Placing the strength-`2` station at `P_3`
(`⟨2, _⟩`) instead covers `{P_1, P_2, P_3, P_4, P_5}` while `{P_7, P_{10}, ..., P_{3k+1}}` cover
`{P_6, ..., P_{3k+2}}`, yielding an optimal dominating broadcast of cost `k + 1 = ⌈n / 3⌉` that
also satisfies the two-sided phantom-vertex bound (`standardPathBroadcast`, `IsStandardPathPattern`,
`isOptimalBroadcast_of_isStandardPathPattern`).
-/

@[expose] public section

namespace Papers.arxiv_2011_14993

/-! ### Periodic range-sum helpers for broadcast costs -/

section RangeSumHelpers

private theorem broadcastCost_eq_sum_range {n : ℕ} {f : Fin n → ℕ} (g : ℕ → ℕ)
    (hfg : ∀ i : Fin n, f i = g i.val) :
    broadcastCost f = ∑ x ∈ Finset.range n, g x := by
  rw [broadcastCost_def]
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun x hx ↦ ⟨⟨x, Finset.mem_range.mp hx⟩, Finset.mem_univ _, rfl⟩)
    fun i _ ↦ hfg i

private theorem sum_range_mod_three_eq_one (k : ℕ) :
    (∑ x ∈ Finset.range (3 * k), if x % 3 = 1 then 1 else 0) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    split_ifs <;> omega

private theorem sum_range_mod_three_eq_two (k : ℕ) :
    (∑ x ∈ Finset.range (3 * k), if x % 3 = 2 then 1 else 0) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    split_ifs <;> omega

private theorem sum_range_zero_or_mod_three_eq_two (k : ℕ) :
    (∑ x ∈ Finset.range (3 * k + 1), if x = 0 ∨ x % 3 = 2 then 1 else 0) = k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp

private theorem sum_range_one_or_three_le_mod_three_eq_zero (k : ℕ) :
    (∑ x ∈ Finset.range (3 * k + 4), if x = 1 ∨ (3 ≤ x ∧ x % 3 = 0) then 1 else 0) = k + 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3 * (k + 1) + 4 = (3 * k + 4) + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    split_ifs <;> omega

private theorem sum_range_two_or_six_le_mod_three_eq_zero (k : ℕ) :
    (∑ x ∈ Finset.range (3 * k + 5),
      if x = 2 then 2 else if 6 ≤ x ∧ x % 3 = 0 then 1 else 0) = k + 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3 * (k + 1) + 5 = (3 * k + 5) + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    split_ifs <;> omega

end RangeSumHelpers

/-! ### Standard broadcast patterns on path graphs and `γ_b(P_n) = ⌈n / 3⌉` -/

section PathGraphBroadcast

/-- Canonical standard dominating broadcast pattern on `SimpleGraph.pathGraph n` (`Fin n`, where
`0, ..., n - 1` represent vertices `v_1, ..., v_n`):
- `n = 0`: `0`,
- `n = 1`: strength `1` at `0` (`v_1`),
- `n = 2`: strength `1` at `1` (`v_2`),
- `n = 3k` (`k ≥ 1`): strength `1` at indices `i.val % 3 = 1` (`v_2, v_5, ..., v_{3k-1}`),
- `n = 3k + 1` (`k ≥ 1`): strength `1` at `1` (`v_2`) and at `3 ≤ i.val` with `i.val % 3 = 0`
  (`v_4, v_7, ..., v_{3k+1}`),
- `n = 3k + 2` (`k ≥ 1`): strength `2` at `2` (`v_3`) and strength `1` at `6 ≤ i.val` with
  `i.val % 3 = 0` (`v_7, v_{10}, ..., v_{3k+1}`). -/
def standardPathBroadcast : (n : ℕ) → Fin n → ℕ
  | 0 => 0
  | 1 => Pi.single 0 1
  | 2 => Pi.single 1 1
  | m + 3 => fun i ↦
    if (m + 3) % 3 = 0 then
      if i.val % 3 = 1 then 1 else 0
    else if (m + 3) % 3 = 1 then
      if i.val = 1 ∨ (3 ≤ i.val ∧ i.val % 3 = 0) then 1 else 0
    else
      if i.val = 2 then 2 else if 6 ≤ i.val ∧ i.val % 3 = 0 then 1 else 0

@[simp, grind =]
theorem standardPathBroadcast_zero : standardPathBroadcast 0 = 0 :=
  rfl

@[simp, grind =]
theorem standardPathBroadcast_one : standardPathBroadcast 1 = Pi.single 0 1 :=
  rfl

@[simp, grind =]
theorem standardPathBroadcast_two : standardPathBroadcast 2 = Pi.single 1 1 :=
  rfl

/-- Explicit formula for `standardPathBroadcast n` when `3 ≤ n` and `n % 3 = 0`. -/
theorem standardPathBroadcast_of_mod_three_eq_zero {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0)
    (i : Fin n) :
    standardPathBroadcast n i = if i.val % 3 = 1 then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp [standardPathBroadcast]
  split_ifs <;> omega

/-- Explicit formula for `standardPathBroadcast n` when `3 ≤ n` and `n % 3 = 1`. -/
theorem standardPathBroadcast_of_mod_three_eq_one {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 1)
    (i : Fin n) :
    standardPathBroadcast n i =
      if i.val = 1 ∨ (3 ≤ i.val ∧ i.val % 3 = 0) then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp [standardPathBroadcast]
  split_ifs <;> omega

/-- Explicit formula for `standardPathBroadcast n` when `3 ≤ n` and `n % 3 = 2`. -/
theorem standardPathBroadcast_of_mod_three_eq_two {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2)
    (i : Fin n) :
    standardPathBroadcast n i =
      if i.val = 2 then 2 else if 6 ≤ i.val ∧ i.val % 3 = 0 then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp [standardPathBroadcast]
  split_ifs <;> omega

/-- Relational predicate characterizing all standard optimal broadcast patterns on
`SimpleGraph.pathGraph n` (`1 ≤ n`), including both single-vertex options on `P_2`, both
modulo-`3` options on `P_{3k+1}` (`k ≥ 1`), `P_1`, `P_{3k}` (`k ≥ 1`), and the repaired `v_3`
strength-`2` pattern on `P_{3k+2}` (`k ≥ 1`). -/
def IsStandardPathPattern : (n : ℕ) → (Fin n → ℕ) → Prop
  | 0, _ => False
  | 1, f => f = Pi.single 0 1
  | 2, f => f = Pi.single 0 1 ∨ f = Pi.single 1 1
  | m + 3, f =>
    if (m + 3) % 3 = 0 then
      ∀ i : Fin (m + 3), f i = if i.val % 3 = 1 then 1 else 0
    else if (m + 3) % 3 = 1 then
      (∀ i : Fin (m + 3), f i = if i.val = 0 ∨ i.val % 3 = 2 then 1 else 0) ∨
        (∀ i : Fin (m + 3),
          f i = if i.val = 1 ∨ (3 ≤ i.val ∧ i.val % 3 = 0) then 1 else 0)
    else
      ∀ i : Fin (m + 3),
        f i = if i.val = 2 then 2 else if 6 ≤ i.val ∧ i.val % 3 = 0 then 1 else 0

@[simp]
theorem not_isStandardPathPattern_zero (f : Fin 0 → ℕ) : ¬IsStandardPathPattern 0 f :=
  id

@[simp, grind =]
theorem isStandardPathPattern_one_iff {f : Fin 1 → ℕ} :
    IsStandardPathPattern 1 f ↔ f = Pi.single 0 1 :=
  Iff.rfl

@[simp, grind =]
theorem isStandardPathPattern_two_iff {f : Fin 2 → ℕ} :
    IsStandardPathPattern 2 f ↔ f = Pi.single 0 1 ∨ f = Pi.single 1 1 :=
  Iff.rfl

/-- The left endpoint broadcast `Pi.single 0 1` (`v_1` with strength `1`) is a standard path
pattern on `P_2`. -/
theorem isStandardPathPattern_two_single_zero :
    IsStandardPathPattern 2 (Pi.single 0 1) :=
  Or.inl rfl

/-- The right endpoint broadcast `Pi.single 1 1` (`v_2` with strength `1`) is a standard path
pattern on `P_2`. -/
theorem isStandardPathPattern_two_single_one :
    IsStandardPathPattern 2 (Pi.single 1 1) :=
  Or.inr rfl

/-- Characterization of `IsStandardPathPattern n f` when `3 ≤ n` and `n % 3 = 0`. -/
theorem isStandardPathPattern_of_mod_three_eq_zero_iff {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0)
    {f : Fin n → ℕ} :
    IsStandardPathPattern n f ↔ ∀ i : Fin n, f i = if i.val % 3 = 1 then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp [IsStandardPathPattern]
  split_ifs
  rfl

/-- Characterization of `IsStandardPathPattern n f` when `3 ≤ n` and `n % 3 = 1`. -/
theorem isStandardPathPattern_of_mod_three_eq_one_iff {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 1)
    {f : Fin n → ℕ} :
    IsStandardPathPattern n f ↔
      (∀ i : Fin n, f i = if i.val = 0 ∨ i.val % 3 = 2 then 1 else 0) ∨
        (∀ i : Fin n, f i = if i.val = 1 ∨ (3 ≤ i.val ∧ i.val % 3 = 0) then 1 else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp [IsStandardPathPattern]
  split_ifs <;> first | rfl | omega

/-- Characterization of `IsStandardPathPattern n f` when `3 ≤ n` and `n % 3 = 2`. -/
theorem isStandardPathPattern_of_mod_three_eq_two_iff {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2)
    {f : Fin n → ℕ} :
    IsStandardPathPattern n f ↔
      ∀ i : Fin n, f i = if i.val = 2 then 2 else if 6 ≤ i.val ∧ i.val % 3 = 0 then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp [IsStandardPathPattern]
  split_ifs <;> first | rfl | omega

/-- First `P_{3k+1}` standard pattern option (`{v_1} ∪ {v_{3j} | 1 ≤ j ≤ k}` with strength `1`). -/
theorem isStandardPathPattern_three_mul_add_one_left {k : ℕ} (hk : 1 ≤ k) :
    IsStandardPathPattern (3 * k + 1)
      (fun i ↦ if i.val = 0 ∨ i.val % 3 = 2 then 1 else 0) := by
  rw [isStandardPathPattern_of_mod_three_eq_one_iff (by omega) (by omega)]
  exact Or.inl fun _ ↦ rfl

/-- Second `P_{3k+1}` standard pattern option (`{v_2} ∪ {v_{3j+1} | 1 ≤ j ≤ k}` with strength `1`).
-/
theorem isStandardPathPattern_three_mul_add_one_right {k : ℕ} (hk : 1 ≤ k) :
    IsStandardPathPattern (3 * k + 1)
      (fun i ↦ if i.val = 1 ∨ (3 ≤ i.val ∧ i.val % 3 = 0) then 1 else 0) := by
  rw [isStandardPathPattern_of_mod_three_eq_one_iff (by omega) (by omega)]
  exact Or.inr fun _ ↦ rfl

/-- Every standard path pattern lives on a nonempty path (`1 ≤ n`). -/
theorem IsStandardPathPattern.one_le {n : ℕ} {f : Fin n → ℕ} (hf : IsStandardPathPattern n f) :
    1 ≤ n := by
  rcases n with _ | n
  · exact False.elim hf
  · omega

/-- For `1 ≤ n`, `standardPathBroadcast n` satisfies `IsStandardPathPattern n`. -/
theorem isStandardPathPattern_standardPathBroadcast {n : ℕ} (hn : 1 ≤ n) :
    IsStandardPathPattern n (standardPathBroadcast n) := by
  match n with
  | 0 => omega
  | 1 => rfl
  | 2 => exact Or.inr rfl
  | m + 3 =>
    dsimp [IsStandardPathPattern, standardPathBroadcast]
    split_ifs with h0 h1
    · intro i; rfl
    · exact Or.inr fun i ↦ rfl
    · intro i; rfl

/-- Every standard path pattern `f` is a dominating broadcast on `SimpleGraph.pathGraph n`. -/
theorem isDominatingBroadcast_of_isStandardPathPattern {n : ℕ} {f : Fin n → ℕ}
    (hf : IsStandardPathPattern n f) :
    IsDominatingBroadcast (SimpleGraph.pathGraph n) f := by
  rw [isDominatingBroadcast_iff]
  intro u
  have hu := u.isLt
  match n, f with
  | 0, _ => exact False.elim hf
  | 1, f =>
    subst hf
    refine ⟨0, ?_⟩
    rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le, pathDist_def]
    fin_cases u
    simp
  | 2, f =>
    rcases hf with rfl | rfl
    · refine ⟨0, ?_⟩
      rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le, pathDist_def]
      simp only [Pi.single_eq_same, Fin.val_zero, Nat.lt_one_iff, pos_of_gt, true_and]
      omega
    · refine ⟨1, ?_⟩
      rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le, pathDist_def]
      have h1 : (1 : Fin 2).val = 1 := rfl
      rw [Pi.single_eq_same, h1]
      omega
  | m + 3, f =>
    dsimp [IsStandardPathPattern] at hf
    split_ifs at hf with h0 h1
    · let v : Fin (m + 3) := ⟨3 * (u.val / 3) + 1, by omega⟩
      refine ⟨v, ?_⟩
      rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le, pathDist_def, hf v]
      dsimp [v]
      split_ifs <;> omega
    · rcases hf with hf | hf
      · rcases eq_or_ne u.val 0 with hu0 | hu0
        · let v : Fin (m + 3) := ⟨0, by omega⟩
          refine ⟨v, ?_⟩
          rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le, pathDist_def, hf v]
          dsimp [v]
          simp [hu0]
        · let v : Fin (m + 3) := ⟨3 * ((u.val - 1) / 3) + 2, by omega⟩
          refine ⟨v, ?_⟩
          rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le, pathDist_def, hf v]
          dsimp [v]
          split_ifs <;> omega
      · rcases le_or_gt u.val 2 with hu2 | hu2
        · let v : Fin (m + 3) := ⟨1, by omega⟩
          refine ⟨v, ?_⟩
          rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le, pathDist_def, hf v]
          change 0 < 1 ∧ max u.val 1 - min u.val 1 ≤ 1
          omega
        · let v : Fin (m + 3) := ⟨3 * ((u.val + 1) / 3), by omega⟩
          refine ⟨v, ?_⟩
          rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le, pathDist_def, hf v]
          dsimp [v]
          split_ifs <;> omega
    · rcases le_or_gt u.val 4 with hu4 | hu4
      · let v : Fin (m + 3) := ⟨2, by omega⟩
        refine ⟨v, ?_⟩
        rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le, pathDist_def, hf v]
        change 0 < 2 ∧ max u.val 2 - min u.val 2 ≤ 2
        omega
      · let v : Fin (m + 3) := ⟨3 * ((u.val + 1) / 3), by omega⟩
        refine ⟨v, ?_⟩
        rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le, pathDist_def, hf v]
        dsimp [v]
        split_ifs <;> omega

/-- Every standard path pattern `f` on `P_n` has broadcast cost `⌈(n : ℚ) / 3⌉₊`. -/
theorem broadcastCost_of_isStandardPathPattern {n : ℕ} {f : Fin n → ℕ}
    (hf : IsStandardPathPattern n f) :
    broadcastCost f = ⌈(n : ℚ) / 3⌉₊ := by
  rw [ceil_div_three_eq]
  match n, f with
  | 0, _ => exact False.elim hf
  | 1, f =>
    subst hf
    simp
  | 2, f =>
    rcases hf with rfl | rfl <;> simp
  | m + 3, f =>
    dsimp [IsStandardPathPattern] at hf
    split_ifs at hf with h0 h1
    · let k : ℕ := (m + 3) / 3
      have hmk : m + 3 = 3 * k := by omega
      rw [broadcastCost_eq_sum_range (fun x ↦ if x % 3 = 1 then 1 else 0) hf, hmk,
        sum_range_mod_three_eq_one]
      omega
    · rcases hf with hf | hf
      · let k : ℕ := (m + 3) / 3
        have hmk : m + 3 = 3 * k + 1 := by omega
        rw [broadcastCost_eq_sum_range (fun x ↦ if x = 0 ∨ x % 3 = 2 then 1 else 0) hf, hmk,
          sum_range_zero_or_mod_three_eq_two]
        omega
      · let k : ℕ := m / 3
        have hmk : m + 3 = 3 * k + 4 := by omega
        rw [broadcastCost_eq_sum_range
            (fun x ↦ if x = 1 ∨ (3 ≤ x ∧ x % 3 = 0) then 1 else 0) hf,
          hmk, sum_range_one_or_three_le_mod_three_eq_zero]
        omega
    · let k : ℕ := m / 3
      have hmk : m + 3 = 3 * k + 5 := by omega
      rw [broadcastCost_eq_sum_range
          (fun x ↦ if x = 2 then 2 else if 6 ≤ x ∧ x % 3 = 0 then 1 else 0) hf,
        hmk, sum_range_two_or_six_le_mod_three_eq_zero]
      omega

/-- For every natural number `n`, `standardPathBroadcast n` is a dominating broadcast on
`SimpleGraph.pathGraph n` (vacuously so when `n = 0`). -/
theorem isDominatingBroadcast_standardPathBroadcast (n : ℕ) :
    IsDominatingBroadcast (SimpleGraph.pathGraph n) (standardPathBroadcast n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isDominatingBroadcast_iff]
    exact fun u ↦ u.elim0
  · exact isDominatingBroadcast_of_isStandardPathPattern
      (isStandardPathPattern_standardPathBroadcast hn)

/-- For every natural number `n`, `standardPathBroadcast n` has cost `⌈(n : ℚ) / 3⌉₊`. -/
theorem broadcastCost_standardPathBroadcast (n : ℕ) :
    broadcastCost (standardPathBroadcast n) = ⌈(n : ℚ) / 3⌉₊ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [standardPathBroadcast]
  · exact broadcastCost_of_isStandardPathPattern (isStandardPathPattern_standardPathBroadcast hn)

/-- The broadcast domination number of the `n`-vertex path graph `SimpleGraph.pathGraph n` equals
`⌈(n : ℚ) / 3⌉₊` for every natural number `n`. -/
theorem broadcastNumber_pathGraph (n : ℕ) :
    broadcastNumber (SimpleGraph.pathGraph n) = ⌈(n : ℚ) / 3⌉₊ := by
  apply le_antisymm
  · rw [← broadcastCost_standardPathBroadcast n]
    exact broadcastNumber_le_of_isDominatingBroadcast
      (isDominatingBroadcast_standardPathBroadcast n)
  · simpa using ceil_div_three_le_broadcastNumber_of_card_ball_le
      (G := SimpleGraph.pathGraph n) fun v q _ ↦ card_ball_pathGraph_le n v q

/-- Natural-division form of the path broadcast number: `γ_b(P_n) = (n + 2) / 3`. -/
theorem broadcastNumber_pathGraph_eq_div (n : ℕ) :
    broadcastNumber (SimpleGraph.pathGraph n) = (n + 2) / 3 := by
  rw [broadcastNumber_pathGraph, ceil_div_three_eq]

/-- For every natural number `n`, `standardPathBroadcast n` is an optimal (`γ_b`-dominating)
broadcast on `SimpleGraph.pathGraph n`. -/
theorem isOptimalBroadcast_standardPathBroadcast (n : ℕ) :
    IsOptimalBroadcast (SimpleGraph.pathGraph n) (standardPathBroadcast n) := by
  rw [isOptimalBroadcast_iff, broadcastCost_standardPathBroadcast, broadcastNumber_pathGraph]
  exact ⟨isDominatingBroadcast_standardPathBroadcast n, rfl⟩

/-- Every standard path pattern `f` on `SimpleGraph.pathGraph n` is an optimal (`γ_b`-dominating)
broadcast. -/
theorem isOptimalBroadcast_of_isStandardPathPattern {n : ℕ} {f : Fin n → ℕ}
    (hf : IsStandardPathPattern n f) :
    IsOptimalBroadcast (SimpleGraph.pathGraph n) f := by
  rw [isOptimalBroadcast_iff, broadcastCost_of_isStandardPathPattern hf, broadcastNumber_pathGraph]
  exact ⟨isDominatingBroadcast_of_isStandardPathPattern hf, rfl⟩

/-! #### Small-path benchmark evaluations (`P_0` through `P_9`) -/

theorem broadcastNumber_pathGraph_zero : broadcastNumber (SimpleGraph.pathGraph 0) = 0 := by
  rw [broadcastNumber_pathGraph_eq_div]

theorem broadcastNumber_pathGraph_two : broadcastNumber (SimpleGraph.pathGraph 2) = 1 := by
  rw [broadcastNumber_pathGraph_eq_div]

theorem broadcastNumber_pathGraph_three : broadcastNumber (SimpleGraph.pathGraph 3) = 1 := by
  rw [broadcastNumber_pathGraph_eq_div]

theorem broadcastNumber_pathGraph_four : broadcastNumber (SimpleGraph.pathGraph 4) = 2 := by
  rw [broadcastNumber_pathGraph_eq_div]

theorem broadcastNumber_pathGraph_five : broadcastNumber (SimpleGraph.pathGraph 5) = 2 := by
  rw [broadcastNumber_pathGraph_eq_div]

theorem broadcastNumber_pathGraph_six : broadcastNumber (SimpleGraph.pathGraph 6) = 2 := by
  rw [broadcastNumber_pathGraph_eq_div]

theorem broadcastNumber_pathGraph_seven : broadcastNumber (SimpleGraph.pathGraph 7) = 3 := by
  rw [broadcastNumber_pathGraph_eq_div]

theorem broadcastNumber_pathGraph_eight : broadcastNumber (SimpleGraph.pathGraph 8) = 3 := by
  rw [broadcastNumber_pathGraph_eq_div]

theorem broadcastNumber_pathGraph_nine : broadcastNumber (SimpleGraph.pathGraph 9) = 3 := by
  rw [broadcastNumber_pathGraph_eq_div]

end PathGraphBroadcast

/-! ### Unrepaired `v_2` pattern counterexample on `P_{3k+2}` -/

section RawBullet5Counterexample

/-- Literal `P_{3k+2}` broadcast pattern placing strength `2` at `⟨1, _⟩` (`v_2`) and strength `1`
at indices `i` with `6 ≤ i.val ∧ i.val % 3 = 0` (`v_7, v_{10}, ..., v_{3k+1}`). -/
def rawBullet5PathBroadcast (k : ℕ) (i : Fin (3 * k + 2)) : ℕ :=
  if i.val = 1 then 2 else if 6 ≤ i.val ∧ i.val % 3 = 0 then 1 else 0

theorem rawBullet5PathBroadcast_def (k : ℕ) (i : Fin (3 * k + 2)) :
    rawBullet5PathBroadcast k i =
      if i.val = 1 then 2 else if 6 ≤ i.val ∧ i.val % 3 = 0 then 1 else 0 :=
  rfl

/-- For every `1 ≤ k`, vertex `⟨4, _⟩` (`v_5`) in `SimpleGraph.pathGraph (3 * k + 2)` does not
receive a signal from any vertex `v` under `rawBullet5PathBroadcast k`. -/
theorem not_receivesSignal_rawBullet5PathBroadcast_four {k : ℕ} (hk : 1 ≤ k)
    (v : Fin (3 * k + 2)) :
    ¬ReceivesSignal (SimpleGraph.pathGraph (3 * k + 2)) (rawBullet5PathBroadcast k) v
      ⟨4, by omega⟩ := by
  rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le, pathDist_def, rawBullet5PathBroadcast_def]
  dsimp only
  split_ifs <;> omega

/-- For every `1 ≤ k`, `rawBullet5PathBroadcast k` is not a dominating broadcast on
`SimpleGraph.pathGraph (3 * k + 2)`. -/
theorem not_isDominatingBroadcast_rawBullet5PathBroadcast {k : ℕ} (hk : 1 ≤ k) :
    ¬IsDominatingBroadcast (SimpleGraph.pathGraph (3 * k + 2)) (rawBullet5PathBroadcast k) := by
  rw [isDominatingBroadcast_iff]
  push Not
  exact ⟨⟨4, by omega⟩, not_receivesSignal_rawBullet5PathBroadcast_four hk⟩

end RawBullet5Counterexample

/-! ### Endpoint reach bounds and infinite-path phantom-vertex property (`SimpleGraph.hasse ℤ`) -/

section PhantomVertexProperty

/-- Left-endpoint reach bound: in any standard path pattern `f` on `P_n`, every active broadcast
station `i` satisfies `f i ≤ i.val + 1`, so its signal reaches at most one step past `0` (`v_1`). -/
theorem le_val_add_one_of_isStandardPathPattern {n : ℕ} {f : Fin n → ℕ}
    (hf : IsStandardPathPattern n f) {i : Fin n} (hpos : 0 < f i) :
    f i ≤ i.val + 1 := by
  match n, f with
  | 0, _ => exact False.elim hf
  | 1, f =>
    subst hf
    fin_cases i
    simp
  | 2, f =>
    rcases hf with rfl | rfl <;> fin_cases i <;> simp_all
  | m + 3, f =>
    dsimp [IsStandardPathPattern] at hf
    split_ifs at hf with h0 h1
    · rw [hf i] at hpos ⊢
      split_ifs at hpos ⊢ <;> omega
    · rcases hf with hf | hf <;>
      · rw [hf i] at hpos ⊢
        split_ifs at hpos ⊢ <;> omega
    · rw [hf i] at hpos ⊢
      split_ifs at hpos ⊢ <;> omega

/-- Right-endpoint reach bound: in any standard path pattern `f` on `P_n`, every active broadcast
station `i` satisfies `f i ≤ n - i.val`, so its signal reaches at most one step past `n - 1`
(`v_n`). -/
theorem le_sub_of_isStandardPathPattern {n : ℕ} {f : Fin n → ℕ}
    (hf : IsStandardPathPattern n f) {i : Fin n} (hpos : 0 < f i) :
    f i ≤ n - i.val := by
  have hi := i.isLt
  match n, f with
  | 0, _ => exact False.elim hf
  | 1, f =>
    subst hf
    fin_cases i
    simp
  | 2, f =>
    rcases hf with rfl | rfl <;> fin_cases i <;> simp_all
  | m + 3, f =>
    dsimp [IsStandardPathPattern] at hf
    split_ifs at hf with h0 h1
    · rw [hf i] at hpos ⊢
      split_ifs at hpos ⊢ <;> omega
    · rcases hf with hf | hf <;>
      · rw [hf i] at hpos ⊢
        split_ifs at hpos ⊢ <;> omega
    · rw [hf i] at hpos ⊢
      split_ifs at hpos ⊢ <;> omega

/-- Left-endpoint reach bound specialized to `standardPathBroadcast n`. -/
theorem standardPathBroadcast_le_val_add_one {n : ℕ} {i : Fin n}
    (hpos : 0 < standardPathBroadcast n i) :
    standardPathBroadcast n i ≤ i.val + 1 :=
  le_val_add_one_of_isStandardPathPattern
    (isStandardPathPattern_standardPathBroadcast (Nat.one_le_of_lt i.pos)) hpos

/-- Stronger left-endpoint reach bound for `2 ≤ n`: `standardPathBroadcast n i ≤ i.val`, so no
station in `standardPathBroadcast n` (`2 ≤ n`) reaches past index `0` on the left. -/
theorem standardPathBroadcast_le_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    standardPathBroadcast n i ≤ i.val := by
  match n with
  | 0 | 1 => omega
  | 2 =>
    fin_cases i <;> simp [standardPathBroadcast]
  | m + 3 =>
    dsimp [standardPathBroadcast]
    split_ifs <;> omega

/-- Right-endpoint reach bound specialized to `standardPathBroadcast n`. -/
theorem standardPathBroadcast_le_sub {n : ℕ} {i : Fin n}
    (hpos : 0 < standardPathBroadcast n i) :
    standardPathBroadcast n i ≤ n - i.val :=
  le_sub_of_isStandardPathPattern
    (isStandardPathPattern_standardPathBroadcast (Nat.one_le_of_lt i.pos)) hpos

private theorem int_covBy_iff {a b : ℤ} : a ⋖ b ↔ a + 1 = b := by
  constructor
  · rintro ⟨hlt, hcov⟩
    by_contra hne
    exact hcov (by omega : a < a + 1) (by omega : a + 1 < b)
  · rintro rfl
    exact ⟨by omega, fun z haz hzb ↦ by omega⟩

private theorem hasse_int_adj {a b : ℤ} :
    (SimpleGraph.hasse ℤ).Adj a b ↔ a + 1 = b ∨ b + 1 = a := by
  rw [SimpleGraph.hasse_adj, int_covBy_iff, int_covBy_iff]

private theorem natAbs_sub_le_walk_length {u v : ℤ} (p : (SimpleGraph.hasse ℤ).Walk u v) :
    (u - v).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab _ ih =>
    have hadj := hasse_int_adj.mp hab
    rw [SimpleGraph.Walk.length_cons]
    omega

private theorem edist_hasse_int_le_of_add :
    ∀ (k : ℕ) (u v : ℤ), u + k = v → (SimpleGraph.hasse ℤ).edist u v ≤ k
  | 0, u, v, h => by
    obtain rfl : u = v := by omega
    simp
  | k + 1, u, v, h => by
    let w : ℤ := u + k
    have hadj : (SimpleGraph.hasse ℤ).Adj w v := hasse_int_adj.mpr (Or.inl (by omega))
    calc
      (SimpleGraph.hasse ℤ).edist u v
        ≤ (SimpleGraph.hasse ℤ).edist u w + (SimpleGraph.hasse ℤ).edist w v :=
        SimpleGraph.edist_triangle
      _ ≤ (k : ℕ∞) + 1 :=
        add_le_add (edist_hasse_int_le_of_add k u w rfl)
          (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hadj))
      _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast

/-- Extended graph distance on the infinite path `SimpleGraph.hasse ℤ` equals `(z₁ - z₂).natAbs`. -/
@[simp, grind =]
theorem edist_hasse_int (z₁ z₂ : ℤ) :
    (SimpleGraph.hasse ℤ).edist z₁ z₂ = (z₁ - z₂).natAbs := by
  apply le_antisymm
  · rcases le_total z₁ z₂ with hle | hle
    · exact edist_hasse_int_le_of_add (z₁ - z₂).natAbs z₁ z₂ (by omega)
    · rw [SimpleGraph.edist_comm]
      exact edist_hasse_int_le_of_add (z₁ - z₂).natAbs z₂ z₁ (by omega)
  · refine le_iInf fun p ↦ ?_
    exact Nat.cast_le.mpr (natAbs_sub_le_walk_length p)

/-- Metric distance on the infinite path `SimpleGraph.hasse ℤ` equals `(z₁ - z₂).natAbs`. -/
@[simp, grind =]
theorem dist_hasse_int (z₁ z₂ : ℤ) :
    (SimpleGraph.hasse ℤ).dist z₁ z₂ = (z₁ - z₂).natAbs := by
  rw [SimpleGraph.dist, edist_hasse_int, ENat.toNat_natCast]

/-- The canonical inclusion `Fin n → ℤ` (`i ↦ (i.val : ℤ)`) embeds `SimpleGraph.pathGraph n`
isometrically into the infinite path `SimpleGraph.hasse ℤ`. -/
theorem edist_hasse_int_coe (n : ℕ) (u v : Fin n) :
    (SimpleGraph.hasse ℤ).edist (u.val : ℤ) (v.val : ℤ) =
      (SimpleGraph.pathGraph n).edist u v := by
  rw [edist_hasse_int, edist_pathGraph, pathDist_def]
  exact congrArg Nat.cast
    (by omega : ((u.val : ℤ) - v.val).natAbs = max u.val v.val - min u.val v.val)

/-- Zero-extension of a broadcast `f : Fin n → ℕ` on `P_n` to the infinite path `ℤ`, agreeing with
`f` on `{0, ..., n - 1}` and assigning `0` to all phantom vertices outside `{0, ..., n - 1}`. -/
def extendPathBroadcastToInt {n : ℕ} (f : Fin n → ℕ) (z : ℤ) : ℕ :=
  if h : 0 ≤ z ∧ z < n then f ⟨z.toNat, by omega⟩ else 0

theorem extendPathBroadcastToInt_def {n : ℕ} (f : Fin n → ℕ) (z : ℤ) :
    extendPathBroadcastToInt f z = if h : 0 ≤ z ∧ z < n then f ⟨z.toNat, by omega⟩ else 0 :=
  rfl

@[simp, grind =]
theorem extendPathBroadcastToInt_coe {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    extendPathBroadcastToInt f (i.val : ℤ) = f i := by
  have hi : (0 : ℤ) ≤ i.val ∧ (i.val : ℤ) < n := ⟨Nat.cast_nonneg i.val, Nat.cast_lt.mpr i.isLt⟩
  simp [extendPathBroadcastToInt, hi]

theorem extendPathBroadcastToInt_eq_zero_of_lt_zero {n : ℕ} (f : Fin n → ℕ) {z : ℤ} (hz : z < 0) :
    extendPathBroadcastToInt f z = 0 := by
  rw [extendPathBroadcastToInt_def]
  split_ifs with h
  · omega
  · rfl

theorem extendPathBroadcastToInt_eq_zero_of_le {n : ℕ} (f : Fin n → ℕ) {z : ℤ}
    (hz : (n : ℤ) ≤ z) :
    extendPathBroadcastToInt f z = 0 := by
  rw [extendPathBroadcastToInt_def]
  split_ifs with h
  · omega
  · rfl

/-- Signal reception between embedded path vertices `i, j : Fin n` in `SimpleGraph.hasse ℤ` under
`extendPathBroadcastToInt f` coincides with signal reception in `SimpleGraph.pathGraph n`. -/
theorem receivesSignal_hasse_int_extendPathBroadcastToInt_coe_iff {n : ℕ} (f : Fin n → ℕ)
    (i j : Fin n) :
    ReceivesSignal (SimpleGraph.hasse ℤ) (extendPathBroadcastToInt f) (i.val : ℤ) (j.val : ℤ) ↔
      ReceivesSignal (SimpleGraph.pathGraph n) f i j := by
  rw [receivesSignal_iff, receivesSignal_iff, extendPathBroadcastToInt_coe, edist_hasse_int_coe]

/-- Phantom-vertex property on the infinite path `SimpleGraph.hasse ℤ`: for every standard path
pattern `f` on `P_n`, any integer vertex `z : ℤ` receiving a broadcast signal under
`extendPathBroadcastToInt f` satisfies `-1 ≤ z ∧ z ≤ n` (so at most one phantom vertex `-1` on the
left and at most one phantom vertex `n` on the right receive a signal). -/
theorem neg_one_le_and_le_of_receivesSignal_extendPathBroadcastToInt {n : ℕ} {f : Fin n → ℕ}
    (hf : IsStandardPathPattern n f) {w z : ℤ}
    (hrec : ReceivesSignal (SimpleGraph.hasse ℤ) (extendPathBroadcastToInt f) w z) :
    -1 ≤ z ∧ z ≤ n := by
  rw [receivesSignal_iff, edist_hasse_int, Nat.cast_le] at hrec
  rcases hrec with ⟨hpos, hdist⟩
  rw [extendPathBroadcastToInt_def] at hpos hdist
  split_ifs at hpos hdist with hw
  · set i : Fin n := ⟨w.toNat, by omega⟩
    have hin : i.val < n := i.isLt
    have hleft := le_val_add_one_of_isStandardPathPattern hf hpos
    have hright := le_sub_of_isStandardPathPattern hf hpos
    have hiw : (i.val : ℤ) = w := by dsimp [i]; omega
    omega
  · omega

/-- On the left phantom ray `{z : ℤ | z < 0}`, at most the single adjacent phantom vertex `-1` can
receive a signal from `extendPathBroadcastToInt f` for any standard path pattern `f`. -/
theorem phantom_left_eq_neg_one_of_receivesSignal_extendPathBroadcastToInt {n : ℕ} {f : Fin n → ℕ}
    (hf : IsStandardPathPattern n f) {w z : ℤ} (hz : z < 0)
    (hrec : ReceivesSignal (SimpleGraph.hasse ℤ) (extendPathBroadcastToInt f) w z) :
    z = -1 := by
  have h := neg_one_le_and_le_of_receivesSignal_extendPathBroadcastToInt hf hrec
  omega

/-- On the right phantom ray `{z : ℤ | n ≤ z}`, at most the single adjacent phantom vertex `(n : ℤ)`
can receive a signal from `extendPathBroadcastToInt f` for any standard path pattern `f`. -/
theorem phantom_right_eq_of_receivesSignal_extendPathBroadcastToInt {n : ℕ} {f : Fin n → ℕ}
    (hf : IsStandardPathPattern n f) {w z : ℤ} (hz : (n : ℤ) ≤ z)
    (hrec : ReceivesSignal (SimpleGraph.hasse ℤ) (extendPathBroadcastToInt f) w z) :
    z = n := by
  have h := neg_one_le_and_le_of_receivesSignal_extendPathBroadcastToInt hf hrec
  omega

/-- For `2 ≤ n`, `standardPathBroadcast n` sends no signal to any negative phantom vertex `z < 0` in
`SimpleGraph.hasse ℤ`: every vertex receiving a signal satisfies `0 ≤ z ∧ z ≤ n`. -/
theorem nonneg_and_le_of_receivesSignal_extendPathBroadcastToInt_standardPathBroadcast {n : ℕ}
    (hn : 2 ≤ n) {w z : ℤ}
    (hrec :
      ReceivesSignal (SimpleGraph.hasse ℤ) (extendPathBroadcastToInt (standardPathBroadcast n)) w
        z) :
    0 ≤ z ∧ z ≤ n := by
  have hboth := neg_one_le_and_le_of_receivesSignal_extendPathBroadcastToInt
    (isStandardPathPattern_standardPathBroadcast (by omega)) hrec
  rw [receivesSignal_iff, edist_hasse_int, Nat.cast_le] at hrec
  rcases hrec with ⟨hpos, hdist⟩
  rw [extendPathBroadcastToInt_def] at hpos hdist
  split_ifs at hpos hdist with hw
  · set i : Fin n := ⟨w.toNat, by omega⟩
    have hval := standardPathBroadcast_le_val hn i
    have hiw : (i.val : ℤ) = w := by dsimp [i]; omega
    exact ⟨by omega, hboth.2⟩
  · omega

end PhantomVertexProperty

/-! ### Reusable subpath-projection lower bound -/

section SubpathProjectionBound

/-- Subpath-projection lower bound (rational ceiling form): if a finite station set `S` in a simple
graph `G` dominates an embedded `k`-vertex family `emb : Fin k → V` (`hdom`) and every `v ∈ S`
admits a projection index `i₀ : Fin k` with `pathDist j.val i₀.val ≤ G.dist (emb j) v` whenever
`emb j` can reach `v` (`hproj`), then `⌈(k : ℚ) / 3⌉₊ ≤ ∑ v ∈ S, f v`. -/
theorem ceil_div_three_le_sum_of_subpath_domination {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {emb : Fin k → V} {f : V → ℕ} {S : Finset V}
    (hproj : ∀ v ∈ S, ∃ i₀ : Fin k, ∀ j : Fin k,
      G.Reachable (emb j) v → pathDist j.val i₀.val ≤ G.dist (emb j) v)
    (hdom : ∀ j : Fin k, ∃ v ∈ S, ReceivesSignal G f v (emb j)) :
    ⌈(k : ℚ) / 3⌉₊ ≤ ∑ v ∈ S, f v := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · rw [ceil_div_three_eq]
    exact Nat.zero_le _
  · classical
    let φ : {v // v ∈ S} → Fin k := fun v ↦ (hproj v.1 v.2).choose
    have hφ : ∀ (v : {v // v ∈ S}) (j : Fin k),
        G.Reachable (emb j) v.1 → pathDist j.val (φ v).val ≤ G.dist (emb j) v.1 :=
      fun v j hr ↦ (hproj v.1 v.2).choose_spec j hr
    let g : Fin k → ℕ := fun i ↦ ∑ v ∈ S.attach with φ v = i, f v.1
    have hcost : broadcastCost g = ∑ v ∈ S, f v := by
      rw [broadcastCost_def]
      simp_rw [g, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp [Finset.sum_attach]
    have hgdom : IsDominatingBroadcast (SimpleGraph.pathGraph k) g := by
      rw [isDominatingBroadcast_iff]
      intro j
      obtain ⟨v, hvS, hrec⟩ := hdom j
      let v' : {x // x ∈ S} := ⟨v, hvS⟩
      have hfv_le : f v ≤ g (φ v') := by
        change f v'.1 ≤ ∑ w ∈ S.attach with φ w = φ v', f w.1
        exact Finset.single_le_sum (f := fun w : {x // x ∈ S} ↦ f w.1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_attach S v', rfl⟩)
      refine ⟨φ v', ?_⟩
      rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le]
      exact ⟨lt_of_lt_of_le hrec.pos hfv_le,
        (hφ v' j hrec.reachable).trans (hrec.dist_le.trans hfv_le)⟩
    calc
      ⌈(k : ℚ) / 3⌉₊ = broadcastNumber (SimpleGraph.pathGraph k) :=
        (broadcastNumber_pathGraph k).symm
      _ ≤ broadcastCost g := broadcastNumber_le_of_isDominatingBroadcast hgdom
      _ = ∑ v ∈ S, f v := hcost

/-- Subpath-projection lower bound (natural-division form): `(k + 2) / 3 ≤ ∑ v ∈ S, f v`. -/
theorem div_three_le_sum_of_subpath_domination {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {emb : Fin k → V} {f : V → ℕ} {S : Finset V}
    (hproj : ∀ v ∈ S, ∃ i₀ : Fin k, ∀ j : Fin k,
      G.Reachable (emb j) v → pathDist j.val i₀.val ≤ G.dist (emb j) v)
    (hdom : ∀ j : Fin k, ∃ v ∈ S, ReceivesSignal G f v (emb j)) :
    (k + 2) / 3 ≤ ∑ v ∈ S, f v := by
  rw [← ceil_div_three_eq]
  exact ceil_div_three_le_sum_of_subpath_domination hproj hdom

end SubpathProjectionBound

/-! ### Cycle optimal broadcasts, `γ_b(C_n) = ⌈n / 3⌉` (`3 ≤ n`), and `C_6` benchmark -/

section CycleGraphBroadcast

/-- Canonical optimal broadcast on `SimpleGraph.cycleGraph n` (`3 ≤ n`), assigning strength `1` to
indices `i` with `i.val % 3 = 2` (`v_3, v_6, ..., v_{3k}`), together with index `0` (`v_1`) whenever
`n % 3 ≠ 0`. -/
def cycleOptimalBroadcast (n : ℕ) (i : Fin n) : ℕ :=
  if i.val % 3 = 2 ∨ (n % 3 ≠ 0 ∧ i.val = 0) then 1 else 0

theorem cycleOptimalBroadcast_def (n : ℕ) (i : Fin n) :
    cycleOptimalBroadcast n i = if i.val % 3 = 2 ∨ (n % 3 ≠ 0 ∧ i.val = 0) then 1 else 0 :=
  rfl

/-- When `n % 3 = 0`, `cycleOptimalBroadcast n` places strength `1` strictly at `i.val % 3 = 2`. -/
theorem cycleOptimalBroadcast_of_mod_three_eq_zero {n : ℕ} (hmod : n % 3 = 0) (i : Fin n) :
    cycleOptimalBroadcast n i = if i.val % 3 = 2 then 1 else 0 := by
  simp [cycleOptimalBroadcast, hmod]

/-- When `n % 3 ≠ 0`, `cycleOptimalBroadcast n` places strength `1` at `0` and at `i.val % 3 = 2`.
-/
theorem cycleOptimalBroadcast_of_mod_three_ne_zero {n : ℕ} (hmod : n % 3 ≠ 0) (i : Fin n) :
    cycleOptimalBroadcast n i = if i.val = 0 ∨ i.val % 3 = 2 then 1 else 0 := by
  rw [cycleOptimalBroadcast_def]
  split_ifs <;> omega

/-- For `3 ≤ n`, `cycleOptimalBroadcast n` is a dominating broadcast on `SimpleGraph.cycleGraph n`.
-/
theorem isDominatingBroadcast_cycleOptimalBroadcast {n : ℕ} (hn : 3 ≤ n) :
    IsDominatingBroadcast (SimpleGraph.cycleGraph n) (cycleOptimalBroadcast n) := by
  rw [isDominatingBroadcast_iff]
  intro u
  have hu := u.isLt
  rcases eq_or_ne (n % 3) 0 with hmod | hmod
  · rcases eq_or_ne u.val 0 with hu0 | hu0
    · let v : Fin n := ⟨n - 1, by omega⟩
      refine ⟨v, ?_⟩
      rw [receivesSignal_iff, edist_cycleGraph hn, Nat.cast_le, cycleDist_eq_min_pathDist,
        pathDist_def, cycleOptimalBroadcast_of_mod_three_eq_zero hmod]
      dsimp [v]
      split_ifs <;> omega
    · let v : Fin n := ⟨3 * ((u.val - 1) / 3) + 2, by omega⟩
      refine ⟨v, ?_⟩
      rw [receivesSignal_iff, edist_cycleGraph hn, Nat.cast_le, cycleDist_eq_min_pathDist,
        pathDist_def, cycleOptimalBroadcast_of_mod_three_eq_zero hmod]
      dsimp [v]
      split_ifs <;> omega
  · rcases eq_or_ne u.val 0 with hu0 | hu0
    · let v : Fin n := ⟨0, by omega⟩
      refine ⟨v, ?_⟩
      rw [receivesSignal_iff, edist_cycleGraph hn, Nat.cast_le, cycleDist_eq_min_pathDist,
        pathDist_def, cycleOptimalBroadcast_of_mod_three_ne_zero hmod]
      dsimp [v]
      simp [hu0]
    · rcases eq_or_ne u.val (n - 1) with hun | hun
      · let v : Fin n := ⟨0, by omega⟩
        refine ⟨v, ?_⟩
        rw [receivesSignal_iff, edist_cycleGraph hn, Nat.cast_le, cycleDist_eq_min_pathDist,
          pathDist_def, cycleOptimalBroadcast_of_mod_three_ne_zero hmod]
        dsimp [v]
        simp [hun]
        omega
      · let v : Fin n := ⟨3 * ((u.val - 1) / 3) + 2, by omega⟩
        refine ⟨v, ?_⟩
        rw [receivesSignal_iff, edist_cycleGraph hn, Nat.cast_le, cycleDist_eq_min_pathDist,
          pathDist_def, cycleOptimalBroadcast_of_mod_three_ne_zero hmod]
        dsimp [v]
        split_ifs <;> omega

/-- For `3 ≤ n`, `cycleOptimalBroadcast n` has total broadcast cost `⌈(n : ℚ) / 3⌉₊`. -/
theorem broadcastCost_cycleOptimalBroadcast {n : ℕ} (hn : 3 ≤ n) :
    broadcastCost (cycleOptimalBroadcast n) = ⌈(n : ℚ) / 3⌉₊ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ceil_div_three_eq]
  rcases eq_or_ne ((m + 3) % 3) 0 with hmod | hmod
  · let k : ℕ := m / 3 + 1
    have hnk : m + 3 = 3 * k := by omega
    rw [broadcastCost_eq_sum_range (fun x ↦ if x % 3 = 2 then 1 else 0)
        (cycleOptimalBroadcast_of_mod_three_eq_zero hmod),
      hnk, sum_range_mod_three_eq_two]
    omega
  · rcases (by omega : (m + 3) % 3 = 1 ∨ (m + 3) % 3 = 2) with h1 | h2
    · let k : ℕ := m / 3 + 1
      have hnk : m + 3 = 3 * k + 1 := by omega
      rw [broadcastCost_eq_sum_range (fun x ↦ if x = 0 ∨ x % 3 = 2 then 1 else 0)
          (cycleOptimalBroadcast_of_mod_three_ne_zero hmod),
        hnk, sum_range_zero_or_mod_three_eq_two]
      omega
    · let k : ℕ := m / 3 + 1
      have hnk : m + 3 = (3 * k + 1) + 1 := by omega
      rw [broadcastCost_eq_sum_range (fun x ↦ if x = 0 ∨ x % 3 = 2 then 1 else 0)
          (cycleOptimalBroadcast_of_mod_three_ne_zero hmod),
        hnk, Finset.sum_range_succ, sum_range_zero_or_mod_three_eq_two]
      simp
      omega

/-- For every natural number `3 ≤ n`, the broadcast domination number of the cycle graph
`SimpleGraph.cycleGraph n` equals `⌈(n : ℚ) / 3⌉₊`. -/
theorem broadcastNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    broadcastNumber (SimpleGraph.cycleGraph n) = ⌈(n : ℚ) / 3⌉₊ := by
  apply le_antisymm
  · rw [← broadcastCost_cycleOptimalBroadcast hn]
    exact broadcastNumber_le_of_isDominatingBroadcast
      (isDominatingBroadcast_cycleOptimalBroadcast hn)
  · simpa using ceil_div_three_le_broadcastNumber_of_card_ball_le
      (G := SimpleGraph.cycleGraph n) fun v q _ ↦ card_ball_cycleGraph_le hn v q

/-- Natural-division form of the cycle broadcast number (`3 ≤ n`): `γ_b(C_n) = (n + 2) / 3`. -/
theorem broadcastNumber_cycleGraph_eq_div {n : ℕ} (hn : 3 ≤ n) :
    broadcastNumber (SimpleGraph.cycleGraph n) = (n + 2) / 3 := by
  rw [broadcastNumber_cycleGraph hn, ceil_div_three_eq]

/-- For `3 ≤ n`, `cycleOptimalBroadcast n` is an optimal (`γ_b`-dominating) broadcast on
`SimpleGraph.cycleGraph n`. -/
theorem isOptimalBroadcast_cycleOptimalBroadcast {n : ℕ} (hn : 3 ≤ n) :
    IsOptimalBroadcast (SimpleGraph.cycleGraph n) (cycleOptimalBroadcast n) := by
  rw [isOptimalBroadcast_iff, broadcastCost_cycleOptimalBroadcast hn, broadcastNumber_cycleGraph hn]
  exact ⟨isDominatingBroadcast_cycleOptimalBroadcast hn, rfl⟩

/-- When `3 ≤ n` and `n % 3 = 0`, the unit-strength closed balls around `{i | i.val % 3 = 2}`
partition `Fin n`, so `cycleOptimalBroadcast n` is simultaneously efficient and optimal. -/
theorem isEfficientBroadcast_cycleOptimalBroadcast_of_mod_three_eq_zero {n : ℕ} (hn : 3 ≤ n)
    (hmod : n % 3 = 0) :
    IsEfficientBroadcast (SimpleGraph.cycleGraph n) (cycleOptimalBroadcast n) := by
  rw [isEfficientBroadcast_iff_isDominatingBroadcast_and_pairwiseDisjoint]
  refine ⟨isDominatingBroadcast_cycleOptimalBroadcast hn, fun v₁ _ v₂ _ hne ↦ ?_⟩
  refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
  rw [mem_signalBall_iff, receivesSignal_iff, edist_cycleGraph hn, Nat.cast_le,
    cycleDist_eq_min_pathDist, pathDist_def, cycleOptimalBroadcast_of_mod_three_eq_zero hmod]
    at hu₁ hu₂
  have hv₁ := v₁.isLt
  have hv₂ := v₂.isLt
  have hu := u.isLt
  apply Fin.ext
  split_ifs at hu₁ hu₂ <;> omega

/-- On `SimpleGraph.cycleGraph n` (`3 ≤ n`), no single-station broadcast `Pi.single v m` with
strength `m < n / 2` can dominate the cycle. -/
theorem not_isDominatingBroadcast_cycleGraph_single {n m : ℕ} (hn : 3 ≤ n) (hm : m < n / 2)
    (v : Fin n) :
    ¬IsDominatingBroadcast (SimpleGraph.cycleGraph n) (Pi.single v m) := by
  rw [isDominatingBroadcast_single_iff, eccent_cycleGraph hn v, Nat.cast_le]
  omega

/-! #### `C_6` efficient optimal broadcast benchmark and single-station impossibility -/

/-- Antipodal two-station unit-strength broadcast `Pi.single 0 1 + Pi.single 3 1` on
`SimpleGraph.cycleGraph 6`, achieving `γ_b(C_6) = 2` efficiently. -/
def fig9Broadcast : Fin 6 → ℕ :=
  Pi.single 0 1 + Pi.single 3 1

theorem fig9Broadcast_def : fig9Broadcast = Pi.single 0 1 + Pi.single 3 1 :=
  rfl

theorem fig9Broadcast_apply (u : Fin 6) :
    fig9Broadcast u = if u = 0 ∨ u = 3 then 1 else 0 := by
  revert u
  decide

@[simp]
theorem broadcastCost_fig9Broadcast : broadcastCost fig9Broadcast = 2 := by
  simp [fig9Broadcast]

theorem broadcastNumber_cycleGraph_six : broadcastNumber (SimpleGraph.cycleGraph 6) = 2 := by
  rw [broadcastNumber_cycleGraph_eq_div (by decide)]

/-- `fig9Broadcast` is a dominating broadcast on `SimpleGraph.cycleGraph 6`. -/
theorem isDominatingBroadcast_fig9Broadcast :
    IsDominatingBroadcast (SimpleGraph.cycleGraph 6) fig9Broadcast := by
  rw [isDominatingBroadcast_iff]
  intro u
  simp_rw [receivesSignal_iff, edist_cycleGraph (by decide : 3 ≤ 6), Nat.cast_le]
  revert u
  decide

/-- `fig9Broadcast` is an optimal (`γ_b`-dominating) broadcast on `SimpleGraph.cycleGraph 6`. -/
theorem isOptimalBroadcast_fig9Broadcast :
    IsOptimalBroadcast (SimpleGraph.cycleGraph 6) fig9Broadcast := by
  rw [isOptimalBroadcast_iff, broadcastCost_fig9Broadcast, broadcastNumber_cycleGraph_six]
  exact ⟨isDominatingBroadcast_fig9Broadcast, rfl⟩

/-- `fig9Broadcast` is an efficient broadcast on `SimpleGraph.cycleGraph 6`. -/
theorem isEfficientBroadcast_fig9Broadcast :
    IsEfficientBroadcast (SimpleGraph.cycleGraph 6) fig9Broadcast := by
  rw [isEfficientBroadcast_iff]
  intro u
  simp only [ExistsUnique, receivesSignal_iff, edist_cycleGraph (by decide : 3 ≤ 6), Nat.cast_le]
  revert u
  decide

/-- Assigning strength `2` to any single vertex `v` of `SimpleGraph.cycleGraph 6` fails to dominate
all vertices of `C_6`. -/
theorem not_isDominatingBroadcast_cycleGraph_six_single_two (v : Fin 6) :
    ¬IsDominatingBroadcast (SimpleGraph.cycleGraph 6) (Pi.single v 2) :=
  not_isDominatingBroadcast_cycleGraph_single (by decide) (by decide) v

/-- Every optimal (`γ_b`-dominating) broadcast on `SimpleGraph.cycleGraph 6` uses at least two
active broadcast stations. -/
theorem two_le_card_active_of_isOptimalBroadcast_cycleGraph_six {f : Fin 6 → ℕ}
    (hf : IsOptimalBroadcast (SimpleGraph.cycleGraph 6) f) :
    2 ≤ (Finset.univ.filter (fun v : Fin 6 ↦ 0 < f v)).card := by
  set S : Finset (Fin 6) := Finset.univ.filter (fun v : Fin 6 ↦ 0 < f v)
  have hcost : broadcastCost f = 2 := by
    rw [hf.broadcastCost_eq, broadcastNumber_cycleGraph_six]
  by_contra! hlt
  rcases (by omega : S.card = 0 ∨ S.card = 1) with hc0 | hc1
  · rw [Finset.card_eq_zero] at hc0
    have hf0 : ∀ v : Fin 6, f v = 0 := by
      intro v
      by_contra hne
      have hmem : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.pos_of_ne_zero hne⟩
      rw [hc0] at hmem
      exact Finset.notMem_empty v hmem
    have hcz : broadcastCost f = 0 := broadcastCost_eq_zero_iff.mpr hf0
    omega
  · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hc1
    have hother : ∀ v : Fin 6, v ≠ v₀ → f v = 0 := by
      intro v hne
      by_contra hnz
      have hmem : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.pos_of_ne_zero hnz⟩
      rw [hv₀, Finset.mem_singleton] at hmem
      exact hne hmem
    have hfv₀ : f v₀ = 2 := by
      have hsum : broadcastCost f = f v₀ := by
        rw [broadcastCost_def]
        exact Finset.sum_eq_single v₀ (fun v _ hne ↦ hother v hne)
          fun h ↦ False.elim (h (Finset.mem_univ v₀))
      omega
    have hfeq : f = Pi.single v₀ 2 := by
      ext v
      rcases eq_or_ne v v₀ with rfl | hne
      · simp [hfv₀]
      · simp [hne, hother v hne]
    exact not_isDominatingBroadcast_cycleGraph_six_single_two v₀ (hfeq ▸ hf.isDominatingBroadcast)

/-! #### Small-cycle benchmark evaluations (`C_3, C_4, C_5, C_7, C_8, C_{10}`) -/

theorem broadcastNumber_cycleGraph_three : broadcastNumber (SimpleGraph.cycleGraph 3) = 1 := by
  rw [broadcastNumber_cycleGraph_eq_div (by decide)]

theorem broadcastNumber_cycleGraph_four : broadcastNumber (SimpleGraph.cycleGraph 4) = 2 := by
  rw [broadcastNumber_cycleGraph_eq_div (by decide)]

theorem broadcastNumber_cycleGraph_five : broadcastNumber (SimpleGraph.cycleGraph 5) = 2 := by
  rw [broadcastNumber_cycleGraph_eq_div (by decide)]

theorem broadcastNumber_cycleGraph_seven : broadcastNumber (SimpleGraph.cycleGraph 7) = 3 := by
  rw [broadcastNumber_cycleGraph_eq_div (by decide)]

theorem broadcastNumber_cycleGraph_eight : broadcastNumber (SimpleGraph.cycleGraph 8) = 3 := by
  rw [broadcastNumber_cycleGraph_eq_div (by decide)]

theorem broadcastNumber_cycleGraph_ten : broadcastNumber (SimpleGraph.cycleGraph 10) = 4 := by
  rw [broadcastNumber_cycleGraph_eq_div (by decide)]

end CycleGraphBroadcast

end Papers.arxiv_2011_14993
